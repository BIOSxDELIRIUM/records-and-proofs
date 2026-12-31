"""Independent integer audit of the paper's inequalities. No solver or paper code.
These are necessary numeric conditions for candidate graphs, not graphs.
"""
import json
def require(cond,msg):
    if not cond: raise ArithmeticError(msg)
def f(k): return k*(k-1)
def n0(m): return 3251-58*m + m*m//2
def excess(s,n,L,a): return (a+s)*(L-n-a)+a+1-L
def chi(i,j,r): return 2*i*(48*r-1)+2*j*(7*r+433)-f(r)-i*(i+1)*(2770-r)-j*(j+1)*473
def first():
    result={}
    for s,e,expected in ((3,7,1678342),(5,5,653196),(7,4,1400),(9,6,56202)):
        d=57-s
        vals=[]
        for n in (n0(s+2),n0(s+2)+1):
            require(n0(s)-n0(s+2)==2*d,'incorrect threshold gap')
            for M in range(3249,3252):
                for L in range(n+2*d+(s==9),n+(100 if s==9 else 116)):
                    t=M-s-L
                    require(min(excess(s,n,L,a) for a in range(d,d+e))>0,'insufficient full-vertex degree')
                    F=(d+1)*(t-1)-(s-1)*L-1
                    delta=(t-1)*f(d+1)+(L-1)*f(d)+F*(f(d+e)-f(d))-f(L)
                    vals.append((delta,L,t,F,n,M))
        x=min(vals)
        require(x[0]==expected>0,'wrong table bound')
        result[s]={'tests':len(vals),'minimum_Delta':x[0],'at':dict(zip(('L','t','F','n','M'),x[1:]))}
    return result
def narrow():
    far=[(M-9-L-1)*f(51)+(L-1)*f(50)-f(L)
         for M in range(3249,3252) for n in (2673,2674) for L in range(n+100,n+116)]
    require(min(far)==202368,'far case')
    tests=0
    tiny=[]
    floors=[]
    rlowest=[]
    for n in (2673,2674):
        L=n+96
        for M in range(n+576,3252):
            t=M-L-9
            F0=49*t-1-8*L
            require(471<=t<=473,'incorrect T interval')
            require(min(excess(9,n,L,a) for a in (47,48,49))>0,'full case fails')
            # r=0,1 cannot use two-member pair-total estimate.
            for r in (0,1):
                q=2352*t-96+2352*(L-r)+98*(F0-r)-f(L)
                tiny.append(q)
                require(q>0,'r=0,1 missed')
            floor=f(L)-2352*(L+t)+190-98*F0
            floors.append(floor)
            require(floor<=-42476,'lost constant')
            possible=[]
            for r in range(2,L+1):
                tests+=1
                # Use the largest permissible F to *minimise* the R to T sum.
                Fhi=min(L-r,(f(L)-(2352*t-96)-2352*(L-r)-(2256*r-94))//98)
                if Fhi<F0: continue
                possible.append(r)
                require(r>=443 and Fhi-F0<=r-433,'bad r or F')
                rt=49*t-1-(8*(L-r)+Fhi)
                require(rt>=7*r+433,'R to T slack')
                i,j=(9,7) if r<=600 else ((15,12) if r<=1200 else (40,25))
                require(2*i*(48*r-1)+2*j*rt > f(r)+i*(i+1)*(L-r)+j*(j+1)*t,'second count failed')
            if possible: rlowest.append(min(possible))
    mins=[]
    for i,j,lo,hi in ((9,7,443,600),(15,12,600,1200),(40,25,1200,2770)):
        mins.append(min(chi(i,j,r) for r in range(lo,hi+1)))
    require(mins==[486,21174,728520],'table mismatch')
    return {'far_cases':len(far),'far_min':min(far),'r_grid':tests,'tiny_min':min(tiny),
            'max_constant':max(floors),'least_possible_r_first_count':min(rlowest),'second_mins':mins}
def thirteen():
    out={}
    for n in (2581,2582):
        margins={0:[],1:[],2:[]}
        full=[]
        for M in (3250,3251):
            for L in range(n+93,n+116):
                t=M-L-11
                # D>=2 implies (46-1)D <= L+1.
                require((L+1)//45 <=59 and L//47 <=57,'degree or disjointness cap')
                x=min(excess(11,n,L,a) for a in (46,47,48))
                full.append(x)
                require(x>0,'full possible')
                if L<=n+95: case,lower=0,48*t-104
                elif L<=n+98: case,lower=1,49*(t-1)
                else: case,lower=2,50*(t-1)
                margins[case].append(lower-(10*L+1))
        mins=[min(v) for v in margins.values()]
        require(min(mins)>0,'last transfer')
        out[n]={'L_M_pairs':sum(map(len,margins.values())),'minimum_full_excess':min(full),'boundary_excess':mins}
    return out
def opposition():
    # Weakening the last transfer from +93 to +92 invalidates the full-vertex exclusion.
    # This local integer assignment is not claimed to come from a graph.
    L=2581+92
    require(excess(11,2581,L,46)==-4,'expected +92 obstruction')
    # Ignoring the low-degree subset at +96 would allow a local numerical configuration.
    # With F minimum, d+2 at full vertices, and d on remaining U, check the old estimate.
    F=49*(471-1)-8*2770-1
    d=48
    naive=470*f(49)+2769*f(48)+F*(f(50)-f(48))-f(2770)
    require(naive<0,'unexpected naive charge')
    require(n0(13)+1+93==2675 and n0(11)+1==2674,'adjacent criterion')
    return {'plus92_full_at_a46_left_minus_right':-4,'naive_plus96_excess':naive,
            'n2582_transfers_to':2675,'last_covered_n11':2674}
if __name__=='__main__':
    print(json.dumps({'first':first(),'eleven':narrow(),'thirteen':thirteen(),'counterchecks':opposition()},indent=2))
