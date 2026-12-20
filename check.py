"""Standalone finite checks. No generator imports. Python 3.10+."""
from itertools import combinations
from pathlib import Path
import json
import sys
import copy

def need(ok, message):
    if not ok:
        raise ValueError(message)

def colourable(adj, k):
    n = len(adj)
    colours = [-1]*n
    def search(left, used):
        if not left:
            return True
        domain = []
        for v in left:
            blocked = {colours[i] for i in adj[v] if colours[i] >= 0}
            if len(blocked) == k:
                return False
            domain.append((len(blocked),len(adj[v]),v,blocked))
        _,_,v,blocked = max(domain)
        # Permute unused colour names so that the first new one is used.
        for c in range(min(k,used+1)):
            if c in blocked:
                continue
            colours[v] = c
            if search(left-{v}, max(c+1,used)):
                return True
            colours[v] = -1
        return False
    return search(set(range(n)),0)

def edge(x,y):
    # Independent recursive recognition by collapsing each Mycielski layer.
    x,y = [i if i<23 else (22 if i<37 else 21) for i in (x,y)]
    for m in (11,5,2):
        x,y = sorted((x,y))
        if y == 2*m:
            return m <= x < 2*m
        if x >= m:
            return False
        y %= m
    return x != y

def graph(data):
    n = data['n']
    need(n==46,'order')
    E = data['edges']
    need(len(E)==405,'count')
    adj = [set() for _ in range(n)]
    for x,y in E:
        need(type(x)==type(y)==int and 0<=x<y<n and y not in adj[x],'edge')
        adj[x].add(y)
        adj[y].add(x)
    need(all(not adj[x] & adj[y] for x,y in E),'triangle')
    need(not colourable([a & set(range(23)) for a in adj[:23]],4),'four colours')
    need(colourable(adj,5),'five colours')
    need(all((y in adj[x]) == edge(x,y) for x,y in combinations(range(n),2)),'projection')
    # Separate order-46 example for the small-independent-set branch.
    # Take the 23-vertex core disjoint from the 23-cycle distance graph below.
    def alpha(a,S):
        if not S:
            return 0
        x = min(S)
        rest = S-{x}
        return max(alpha(a,rest),1+alpha(a,rest-a[x]))
    vertices = set(range(23))
    other = [{y for y in vertices if 8 <= (x-y)%23 <= 15} for x in range(23)]
    need(all(not other[x] & other[y] for x in vertices for y in other[x]),'other triangle')
    need((alpha(adj,vertices),alpha(other,vertices))==(11,8),'independence')

def bounds(data):
    # Check every integer in the relevant ranges, including the floor operations.
    need([row[0] for row in data['rows']]==[8,9,10],'orders')
    for s,product,charge,internal in data['rows']:
        need(product==max(p*(46-s-p) for p in range(47-s)),'product')
        need(charge==s*(s-4)-1,'charge')
        # Number a of maximal rows, after exchanging sides to dominate b.
        for a in range(20):
            for b in range(a+1):
                if a >= s-5:
                    cost = (s-5)*(s-3)+s*2
                elif a:
                    cost = a*(s-3)+s*(s-4-a)+b
                else:
                    cost = (s-4)+s*(s-5)
                need(cost<=charge,'pricing')
        # Minimum square sum at total D by equalization. Each edge has
        # degree sum at most s-1. Odd D is allowed for this relaxation.
        for D in range(s*(s-1)+1):
            q,r = divmod(D,s)
            low = (s-r)*q*q+r*(q+1)**2
            if 2*low <= (s-1)*D:
                need(D<=internal,'residual')
        need(2*(product+charge)+internal<812,'boundary')
    for m in range(406,46*45//2+1):
        need(4*m>46*35,'global degree sum')
        need(m+20>=426,'extension')

def controls(data):
    def reject(item,reason,check=graph):
        try:
            check(item)
        except ValueError as exc:
            need(str(exc)==reason,'unexpected failure '+str(exc))
            print('rejected',reason)
            return
        raise RuntimeError('invalid certificate accepted: '+reason)
    reject(dict(data,n=45),'order')
    reject(dict(data,edges=data['edges'][:-1]),'count')
    reject(dict(data,edges=data['edges'][:-1]+[data['edges'][0]]),'edge')
    reject(dict(data,edges=[list(x) for x in combinations(range(46),2)][:405]),'triangle')
    reject(dict(data,edges=[[x,y] for x in range(20) for y in range(20,46)][:405]),'four colours')
    for j,key in enumerate(('orders','product','charge','residual')):
        bad = copy.deepcopy(data)
        bad['rows'][0][j] -= 2
        reject(bad,key,bounds)
    for k in (3,4,5):
        clique = [set(range(k))-{v} for v in range(k)]
        need(colourable(clique,k) and not colourable(clique,k-1),'clique control')

if __name__ == '__main__':
    data = json.loads(Path('certificate.json').read_text())
    graph(data)
    bounds(data)
    print('n=46, m=405, triangle-free, chromatic number 5')
    print('arithmetic rows',data['rows'])
    if '--self-test' in sys.argv:
        controls(data)
