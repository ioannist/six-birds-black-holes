"""Total fixed-grid prediction kernels; only the entropy coordinate is smoothed."""
from fractions import Fraction

from .information import LogValue, audit, law, point


def grid_index(n, clock, entropy):
    if type(n) is not int or n < 0 or not 0 <= clock <= n or not 0 <= entropy <= n:
        raise ValueError('outside fixed clock/entropy grid')
    return clock*(n+1)+entropy


def kernels(n, future_entropies, m=0, r=1, eta=Fraction(1,4)):
    """future_entropies[t] is the true next-entropy distribution at clock t.

    It is declared on every emission clock, independent of the current entropy
    in the source models here. All terminal rows, including unreached ones,
    absorb. The sampled schedule index stays fixed in the underlying host.
    """
    eta=Fraction(eta)
    if not 0 < eta < 1 or m < 0 or r < 0 or len(future_entropies)!=n:
        raise ValueError('kernel parameters')
    future=tuple(law(p) for p in future_entropies)
    if any(len(p)!=n+1 for p in future): raise ValueError('entropy alphabet')
    size=(n+1)**2
    result={name:[] for name in ('true','hawking','hawking_regularized','island','remnant')}
    for t in range(n+1):
        for s in range(n+1):
            y=grid_index(n,t,s)
            if t==n:
                for matrix in result.values():matrix.append(point(size,y))
                continue
            h=min(s+1,n)
            successors={'hawking':h,'island':min(n,t+1,n-t-1+m),
                        'remnant':h if t<n-r else s}
            for name,target in successors.items():
                result[name].append(point(size,grid_index(n,t+1,target)))
            result['true'].append(law(future[t][z%(n+1)] if z//(n+1)==t+1 else 0
                                      for z in range(size)))
            result['hawking_regularized'].append(law(
                (1-eta)*int(z%(n+1)==h)+eta/(n+1) if z//(n+1)==t+1 else 0
                for z in range(size)))
    return result


def entropy(p):
    value=LogValue()
    for weight in law(p):
        if weight:value+=LogValue.log(weight).scale(-weight)
    return value


def regularized_record(n, eta, weights, observations, micro_rows, result):
    """A.2 expression, restricted to emitting support; terminal losses are zero."""
    eta=Fraction(eta)
    if any(w and y//(n+1)==n for w,y in zip(weights,observations,strict=True)):
        raise ValueError('A.2 requires emission-supported law')
    p=sum(w*(1-row[grid_index(n,y//(n+1)+1,min(y%(n+1)+1,n))])
          for w,y,row in zip(weights,observations,micro_rows,strict=True))
    a=LogValue.log(Fraction(n+1)/eta)
    b=LogValue.log(1-eta+eta/(n+1)).scale(-1)
    conditional=LogValue()
    for w,row in zip(result['marginal'],result['conditional_rows'],strict=True):
        conditional+=entropy(row).scale(Fraction(w))
    expression=a.scale(p)+b.scale(1-p)+conditional.scale(-1)
    if result['misspecification']!=expression.json():raise AssertionError('A.2 failed')
    low=eta/(n+1);high=1-eta+low
    return dict(mismatch_probability=str(p),conditional_entropy=conditional.json(),
                mismatch_cost=a.json(),match_cost=b.json(),expression=expression.json(),
                # Bounds 1-x <= -log(x) <= 1/x-1, proved in Lean.
                mismatch_cost_bounds=[str(1-low),str(1/low-1)],
                match_cost_bounds=[str(1-high),str(1/high-1)],
                gap_bounds=[str(1-low/high),str(high/low-1)])


def fixed_schedule_rows(model,n,trajectories,matrices,eta):
    """One sample index per entire trajectory; no resampling between clocks."""
    count=len(trajectories)
    if not count or any(len(s)!=n+1 for s in trajectories):raise ValueError('host trajectories')
    weights=[Fraction(1,count)]*count
    rows=[]
    for t in range(n+1):
        observations=[grid_index(n,t,s[t]) for s in trajectories]
        micro=[point((n+1)**2,grid_index(n,min(t+1,n),s[min(t+1,n)])) for s in trajectories]
        for name,matrix in matrices.items():
            result=audit(weights,observations,micro,matrix)
            record=dict(model=model,time=t,kernel_name=name,audit=result,
                        schedule_ids=list(range(count)),next_schedule_ids=list(range(count)))
            if name in ('hawking','island','remnant'):
                p=sum(w*(1-v[matrix[y].index(1)])
                      for w,y,v in zip(weights,observations,micro,strict=True))
                record['mismatch_probability']=str(p)
                if result['misspecification']['infinite']!=(p>0):raise AssertionError('support-loss mismatch')
            if name=='hawking_regularized' and t<n:
                record['regularization']=regularized_record(n,eta,weights,observations,micro,result)
            rows.append(record)
    return rows
