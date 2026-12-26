"""Exact checks of the polar formula. Requires only Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from math import factorial as fac, comb
from functools import cache

counts = Counter()


def check(name, left, right):
    if left != right:
        raise ArithmeticError((name, left, right))
    counts[name] += 1


# Gaussian rational pairs. Scale each matrix element by
# pi exp(q^2 + p^2) sqrt(2^(n+m) n! m!) to avoid irrational values.
def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def times(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def scale(k, a):
    return k*a[0], k*a[1]


@cache
def power(a, n):
    return (1, 0) if not n else times(a, power(a, n-1))


def add_all(seq):
    a = (0, 0)
    for z in seq:
        a = plus(a, z)
    return a


@cache
def hermite(n, z, sign):
    # Coefficients of H_n(z + sign*y) from the three-term recurrence.
    if n == 0:
        return [(1, 0)]
    if n == 1:
        return [scale(2, z), (2*sign, 0)]
    a, b = hermite(n-1, z, sign), hermite(n-2, z, sign)
    return [add_all((times(scale(2, z), (a+[(0, 0)])[i]),
                     scale(2*sign, ([(0, 0)]+a)[i]),
                     scale(-2*(n-1), (b+[(0, 0)]*2)[i]))) for i in range(n+1)]


@cache
def moment(i):
    # Integral of y^i exp(-y^2) / sqrt(pi).
    if i < 2:
        return 1-i
    return F(i-1, 2)*moment(i-2)


def position(n, m, q, p):
    # Completing the square in exp(i*p*u-u^2/4) shifts u/2 to y+i*p.
    return add_all(scale(moment(i+j), times(a, b))
                   for i, a in enumerate(hermite(n, (q, -p), -1))
                   for j, b in enumerate(hermite(m, (q, p), 1)) if (i+j) % 2 == 0)



# The recurrence in the formal model, with coefficients in ascending order.
@cache
def P(l, i):
    if i == 0:
        return (1,)
    k = i - 1
    lower = P(l, k)
    down = P(l, k-1) if k else ()
    return tuple(x - (2*k+l+1)*y - k*(k+l)*z
                 for x, y, z in zip((0,)+lower, lower+(0,), down+(0, 0)))


def radial(n, m, q, p):
    if n < m:
        return radial(m, n, q, -p)
    u = 2*(q*q+p*p)
    v = sum(a*u**k for k, a in enumerate(P(n-m, m)))
    return scale(2**n * v, power((q, -p), n-m))


def pair(l, i, j, d):
    return sum(a*b*fac(l+d+r+s)
               for r, a in enumerate(P(l, i)) for s, b in enumerate(P(l, j)))


for n in range(13):
    for m in range(13):
        for q, p in [(0, 0), (1, 0), (0, 1), (F(1, 3), F(-3, 5)), (-2, 3)]:
            check('Hermite integral vs. monic recurrence', position(n, m, q, p),
                  radial(n, m, q, p))

for l in range(13):
    for n in range(17):
        norm = fac(n)*fac(n+l)
        check('monic coefficients', P(l, n),
              tuple((-1)**(n-k)*comb(n+l, n-k)*fac(n)//fac(k) for k in range(n+1)))
        for m in range(17):
            check('orthogonality', pair(l, n, m, 0), norm if m == n else 0)
        mu = 2*n+l+1
        check('centered variance', pair(l, n, n, 2)-2*mu*pair(l, n, n, 1)+mu**2*norm,
              (2*n*(n+l)+2*n+l+1)*norm)
        if not l:
            check('fourth moment', pair(0, n, n, 4),
                  (70*n**4+140*n**3+170*n**2+100*n+24)*norm)

for n in range(1, 513):
    k = F(n+2, 2)
    m = [1]
    for i in range(4):
        m.append(m[-1]*(k+i))
    check('window fourth moment', sum(comb(4,j)*(-k)**(4-j)*m[j] for j in range(5)),
          3*k*k+6*k)
    b, c = 2+8*n, 2+8*(n-1)
    check('touching window endpoints', b*b-8*b, c*c+8*c)

for name, left, right in [
        ('angular average', F(1, 3)+F(3, 8)-(F(3, 8)-F(4, 9)+F(16, 81))/4, F(17, 25)),
        ('off-diagonal', 2*F(17, 25)**2, F(97, 100)**2),
        ('separated', F(97, 100), F(123, 125)*F(1017, 1024)**2),
        ('vacuum diagonal', 1, F(97, 100)*F(51, 50)**2),
        ('perturbed', F(97, 100)*F(129, 128)**2, F(999, 1000)*F(1017, 1024)**2)]:
    check('constant inequalities', left < right, True)
    print(name, 'positive slack', right-left)
for key, count in counts.items():
    print(count, key)
print(sum(counts.values()), 'exact checks passed')
