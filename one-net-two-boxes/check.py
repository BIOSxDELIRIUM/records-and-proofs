# Independent checker, standard library only. Net: "x,y x,y ..." ; boxes "a x b x c". Folds only on grid lines, all touching squares stay glued.
import sys
def fold_ok(net,dim):
    net=set(net);A=[2*d for d in dim]           # box = [0,2a]x[0,2b]x[0,2c]; square centres have one coordinate 0 or max, others odd
    if len(net)!=2*(dim[0]*dim[1]+dim[1]*dim[2]+dim[0]*dim[2]): return None
    start=min(net);E=[(i,s) for i in range(3) for s in(1,-1)]
    def roll(p,out,d):                           # move one square in surface direction d
        q=list(p);q[d[0]]+=2*d[1]
        if 0<q[d[0]]<A[d[0]]: return tuple(q),out,d
        q=list(p);q[d[0]]+=d[1];q[out[0]]-=out[1]
        return tuple(q),d,(out[0],-out[1])
    for out in E:
        u,v=[i for i in range(3) if i!=out[0]]
        for i in range(1,A[u],2):
            for j in range(1,A[v],2):
                p=[0]*3;p[out[0]]=A[out[0]] if out[1]>0 else 0;p[u]=i;p[v]=j
                for e in E:
                    if e[0]==out[0]: continue
                    for n in E:
                        if n[0] in(out[0],e[0]): continue   # both chiralities are allowed (a net may be turned over)
                        S={start:(tuple(p),out,e,n)};todo=[start];good=True
                        while todo and good:
                            x,y=c=todo.pop();P,o,ea,no=S[c]
                            for dx,dy,d in((1,0,ea),(-1,0,(ea[0],-ea[1])),(0,1,no),(0,-1,(no[0],-no[1]))):
                                c2=(x+dx,y+dy)
                                if c2 not in net: continue
                                P2,o2,d2=roll(P,o,d);s=dx+dy
                                D=(d2[0],d2[1]*s); T=(P2,o2,D,no) if dx else (P2,o2,ea,D)
                                if c2 in S:
                                    if S[c2]!=T: good=False;break
                                else: S[c2]=T;todo.append(c2)
                        if good and len(S)==len(net) and len({s[0] for s in S.values()})==len(net): return True
    return False
if __name__=='__main__':
    net=[tuple(map(int,t.split(','))) for t in open(sys.argv[1]).read().split()]
    assert len(set(net))==len(net)
    for b in sys.argv[2:]: print(b,len(net),fold_ok(net,tuple(map(int,b.split('x')))))
