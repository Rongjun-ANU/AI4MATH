"""Identify Boozer's W4 from arXiv:2304.07659, Figure 2, and compare edge orbits.
Project by Gemini 4 Neon, GPT 6.3 Astra and Igniz.
The diagram is transcribed below from outside inward. The outer hexagon
starts at its top vertex. Indices increase clockwise on each ring.
"""
from math import pi, cos, sin, atan2
from verify_jflat_theorems import BENCHMARKS,make_web_from_ccw

def diagram():
    xy=[]
    def ring(n,r,start):
        for k in range(n):
            a=pi/2-2*pi*(start+k)/n
            xy.append((r*cos(a),r*sin(a)))
    ring(6,5,0) # 0..5 outer hexagon
    ring(6,3.7,0) # 6..11 ends of inward spokes
    ring(6,3.2,0.5) # 12..17 midpoints on inner 12-gon
    ring(6,2,0.5) # 18..23 ends of next inward spokes
    ring(3,1,0.5) # 24..26 trivalent junctions
    xy.append((0,0)) # center
    adj=[[] for _ in xy]
    def edge(a,b):adj[a].append(b);adj[b].append(a)
    for i in range(6):
        edge(i,(i+1)%6)
        edge(i,6+i)
        edge(6+i,12+i)
        edge(12+i,6+(i+1)%6)
        edge(12+i,18+i)
        edge(18+i,24+i//2)
        if i%2:edge(18+i,18+(i+1)%6)
    for t in range(24,27):edge(t,27)
    for k,(x,y) in enumerate(xy):
        adj[k].sort(key=lambda v:atan2(xy[v][1]-y,xy[v][0]-x))
        assert len(adj[k])==3
    return adj

def maps(a,b):
    for root in range(len(b)):
        for shift in range(3):
            for sign in (1,-1):
                mp={0:root}; start={0:shift}
                todo=[0]
                for u in todo:
                    for k,v in enumerate(a[u]):
                        x=b[mp[u]][(start[u]+sign*k)%3]
                        if v not in mp:
                            mp[v]=x
                            start[v]=(b[x].index(mp[u])-sign*a[v].index(u))%3
                            todo.append(v)
                if len(set(mp.values()))==len(a) and all(
                     mp[v]==b[mp[u]][(start[u]+sign*k)%3]
                     for u in todo for k,v in enumerate(a[u])):
                    yield sign,mp

def main():
    a=diagram()
    g=BENCHMARKS["C28#2(Td)"][-1]
    w,_=make_web_from_ccw(g)
    ids={tuple(sorted(e)):i for i,e in w.endpoints.items()}
    iso=list(maps(a,g))
    assert len(iso)==24
    print("W4 rotation isomorphisms including reflection",len(iso))
    for edge in ((25,20),(25,21),(25,27)):
        for s in (1,-1):
            rows=[(ids[tuple(sorted((mp[edge[0]],mp[edge[1]])))],[mp[i] for i in range(28)])
                   for sign,mp in iso if s==sign]
            print("diagram edge",edge,"sign",s,"IDs",sorted(set(t for t,m in rows)),"sample",min(rows))

if __name__=="__main__":main()
