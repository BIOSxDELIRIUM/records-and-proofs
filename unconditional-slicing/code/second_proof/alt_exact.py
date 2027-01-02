# alt_exact.py: exact algebra of the second proof of Theorem 1.1 (Remark 5.4 of paper.tex), sympy.
# Checks (i) the normalisation and closed forms of al, be for the profiles u_{p,h}; (ii) the planar
# identity 4be - be^2 - 3al = (1/16) T h (2-T) [...] used for n = 2; (iii) that
# 30(1+h)^3[(be-1) - (11/5)(al-1)] has non-negative Bernstein coefficients on the admissible box
# (so al - 1 <= (5/11)(be - 1)), and (iv) the one-variable polynomial that gives be > 1.043.
# Exact checks (sympy, rationals): (i) the n=2 identity; (ii) Lemma 6: Bernstein coefficients; (iii) the polynomial in x.
import sympy as sp
T,h,k,s,x=sp.symbols('T h k s x'); R=sp.Rational
def moments(m,p):   # al, be of u_{p,h}^m by exact integration
    t=sp.symbols('t'); u1=1-(1-h)*t/p; r=T-p
    f=lambda w:sp.integrate(sp.expand(w*u1**m),(t,0,p))+sp.integrate(sp.expand(w.subs(t,T-r*t)*(h*t)**m*r),(t,0,1))
    return [sp.simplify(f(w)) for w in (sp.Integer(1)+0*t,2*t,3*t**2)]
t=sp.symbols('t')
one,a,b=moments(1,2-h*T); print('n=2: int=1:',sp.simplify(one-1)==0)
G=T**4*h*(1-h)**2+2*T**3*h*(3+h)*(1-h)+16*(T*h-1)**2; print('n=2 identity:',sp.expand(sp.simplify(4*b-b**2-3*a-T*h*(2-T)*G/16))==0)
p=(3-T*h**2)/(1+h); one,a,b=moments(2,p); print('n=3: int=1:',sp.simplify(one-1)==0)
K=1-h;r=T-p; print('closed forms:',sp.simplify(a-(2*p**2*(R(1,2)-2*K/3+K**2/4)+2*h**2*r*(T/3-r/4)))==0,sp.simplify(b-(3*p**3*(R(1,3)-K/2+K**2/5)+3*h**2*r*(T**2/3-T*r/2+r**2/5)))==0)
Q=sp.cancel(sp.together(30*(1+h)**3*((b-1)-R(11,5)*(a-1)))); P=sp.Poly(sp.expand(Q.subs({T:1+k+s,h:1-k})),k,s); print('polynomial:',sp.denom(Q)==1)
c,d=sp.symbols('c d'); q=sp.Poly(sp.expand(P.as_expr().subs({s:2*d,k:c})),c,d); n,m=q.degree(c),q.degree(d); co=dict(q.terms())
B=[sum(co.get((i,j),0)*sp.binomial(I,i)/sp.binomial(n,i)*sp.binomial(J,j)/sp.binomial(m,j) for i in range(I+1) for j in range(J+1)) for I in range(n+1) for J in range(m+1)]
print('Lemma 6 Bernstein coefficients: number',len(B),'min',min(B))
F=R(24,5)*R(5,11)*x*(1+x)**2+4*(1+x)-(5-3*(1+R(5,11)*x)/(1+x))**2; W=264*x**4+1056*x**3+2068*x**2+908*x-44
print('F identity:',sp.simplify(F-x*W/(121*(1+x)**2))==0,' W(0.043)=',W.subs(x,R(43,1000)).evalf(6))
