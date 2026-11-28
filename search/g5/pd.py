# for graph6 input: report min over graphs of path - (2*delta-1), path-(d+1), path-(2d-1), path-(rad+d)
import sys, networkx as nx, subprocess
def lip(G):
    n=G.number_of_nodes(); s=f"{n} {G.number_of_edges()}\n"+"".join(f"{a} {b}\n" for a,b in G.edges())
    o=subprocess.run(['../lbig/lip'],input=s,capture_output=True,text=True).stdout
    return int(o.split(' path ')[1].split()[0].split('(')[0])
mins={}; cnt=0
for line in sys.stdin:
    G=nx.from_graph6_bytes(line.strip().encode()); cnt+=1
    n=G.number_of_nodes(); p=lip(G); dl=min(d for _,d in G.degree); d=2*G.number_of_edges()/n; r=nx.radius(G)
    for k,v in [('2delta-1',p-(2*dl-1)),('d+1',p-(d+1)),('2d-1',p-(2*d-1)),('rad+d',p-(r+d)),('rad+delta+?',p-(r+dl))]:
        if k not in mins or v<mins[k][0]: mins[k]=(round(v,3),line.strip(),p,dl,round(d,2),r)
print('graphs',cnt); [print(k,v) for k,v in mins.items()]
