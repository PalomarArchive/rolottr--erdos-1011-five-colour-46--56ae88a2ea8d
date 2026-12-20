"""Generate the order-46 example and finite arithmetic table."""
import json
from pathlib import Path
V = 2
E = {(0,1)}
for _ in range(3):
    E |= {(i,j+V) for i,j in E} | {(j,i+V) for i,j in E}
    E |= {(i+V,2*V) for i in range(V)}
    V = 2*V+1
for original in [22]*14+[21]*9:
    E |= {(v,V) for edge in E if original in edge for v in edge if v != original}
    V += 1
rows = []
for r in (8,9,10):
    k = (r-1)//2
    degree = 2*r*k*(k+1)//(4*k+2-(r-1))
    rows.append([r, (V-r)**2//4, r*(r-4)-1, degree])
data = dict(n=V, edges=sorted(E), rows=rows)
Path('certificate.json').write_text(json.dumps(data, separators=(',',':'))+'\n')
