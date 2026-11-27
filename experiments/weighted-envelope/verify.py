"""Independent check of saved rational finite-degree certificates (no optimization)."""
import json
from pathlib import Path
from fractions import Fraction as F
import sympy as sp
x=sp.symbols('s'); a=63
results=json.loads(Path(__file__).with_name('results.json').read_text())
for r in results:
    m=r['m']; k=m//2
    q=sp.Poly.from_list([sp.Rational(v) for v in r['coefficients_descending']],x)
    assert q.degree()<=k
    for sign in [1,-1]:
        z=sp.Poly((1+x)**m,x)+sign*q
        assert z.eval(0)>0 and z.eval(a)>0 and z.count_roots(0,a)==0
    assert F(q.eval(a))==F(r['lower_value'])>0
    nodes=[F(v) for v in r['nodes']]; lam=[F(v) for v in r['lagrange']]
    assert len(set(nodes))==k+1 and all(0<=s<=a for s in nodes)
    assert all(sum(c*s**j for c,s in zip(lam,nodes))==a**j for j in range(k+1))
    assert sum(abs(c)*(1+s)**m for c,s in zip(lam,nodes))==F(r['upper_value'])
    assert F(r['lower_value'])<=F(r['upper_value'])
    print(f'm={m}: exact lower/upper checks passed')
