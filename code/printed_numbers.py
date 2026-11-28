"""Numbers printed in chebyshev2.tex that are not produced by facts.py.

Exact rational interval arithmetic (fractions.Fraction) for every printed
claim; mpmath (shipped with SymPy) for three independent checks.  Writes
results/numbers.txt.
  - Theorem 1.4, the fast series: its terms with n <= 9 enclose c_sin; the
    omitted terms (n >= 11) are below 23 * 11^2 e^{-11 pi}/(1 - (13/11)^2 e^{-2 pi})
    < 1e-11; hence the ten-digit values c_sin = 1.142692179...,
    L(g,2) = pi^2 (c_sin - 1/4)/16 = 0.5506574166... and
    L(g_chi,3) = pi L(g,2) = 1.729941294... (abstract, (1.2), Section 7);
  - Lemma 4.2: F(1/2) >= 308553/262144, pi^2 > 49/5, (49/80) F(1/2)^4 > 7/6;
  - Lemma 5.3 and Theorem 5.4: c_1 = 1 + sqrt3/2 < 15/8, c_2 = (7 + 4 sqrt2)/6 < 19/9,
    the bound w^2 (8/11 - w^2) <= (6/25) w of the proof of Theorem 5.4 and 7/24 - 6/25 > 1/20;
  - checks that do not use Theorem 1.4: c_sin by quadrature of (1.2), L(g,2) by its
    Mellin integral, and both sides of the moment identity of Theorem 1.4.
"""
import sys
from fractions import Fraction as Fr
from math import comb, isqrt
from pathlib import Path

LINES = []
NCHECK = 0


def check(name, cond):
    global NCHECK
    NCHECK += 1
    line = ('OK   ' if cond else 'FAIL ') + name
    print(line, flush=True)
    LINES.append(line)
    if not cond:
        sys.exit('FAILED: ' + name)


def dec(x, n=20):
    """Decimal string of a Fraction with n digits after the point (truncated)."""
    s = '-' if x < 0 else ''
    x = abs(x)
    ip = x.numerator//x.denominator
    fp = (x - ip)*10**n
    return '%s%d.%0*d' % (s, ip, n, fp.numerator//fp.denominator)


def rup(x, D): return Fr(-((-x.numerator*D)//x.denominator), D)
def rdn(x, D): return Fr((x.numerator*D)//x.denominator, D)


# ------------------------------------------------------------- enclosures
def atan_inv(m, n):
    s = Fr(0); lo = hi = None
    for k in range(n):
        s += Fr((-1)**k, (2*k + 1)*m**(2*k + 1))
        if k % 2 == 0: hi = s
        else: lo = s
    return lo, hi


PI_D = 10**12                                   # pi to 12 decimals (11 suffice) certifies the
a5, a239 = atan_inv(5, 12), atan_inv(239, 4)      # ten digits of L(g,2)
PI_LO = rdn(16*a5[0] - 4*a239[1], PI_D)
PI_HI = rup(16*a5[1] - 4*a239[0], PI_D)
assert PI_HI - PI_LO <= Fr(2, PI_D)
EXP_DIG = 12                                    # exponentials rounded outward to 12 significant digits


def rsig(x, up, digits=EXP_DIG):                # round x > 0 outward to `digits` significant digits
    e = len(str(x.numerator//x.denominator)) if x >= 1 else -len(str(x.denominator//x.numerator)) + 1
    D = Fr(10)**(digits - e)
    return rup(x*D, 1)/D if up else rdn(x*D, 1)/D


def exp_bounds(x):
    """x >= 0: e^x in [s, s + 2t], s = sum_{k<N} x^k/k!, t = x^N/N!, x/(N+1) <= 1/2."""
    s, t, k = Fr(0), Fr(1), 0
    while k < 2*x + 2 or t > s/10**(EXP_DIG + 2):
        s += t; t = t*x/(k + 1); k += 1
    return rsig(s, False), rsig(s + 2*t, True)


def emx(x_lo, x_hi):                            # e^{-x} for x in [x_lo, x_hi], x >= 0
    return rsig(1/exp_bounds(x_hi)[1], False), rsig(1/exp_bounds(x_lo)[0], True)


def imul(a, b):
    ps = [a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]]
    return min(ps), max(ps)


# ------------------------------------------------------- the fast series
NMAX = 41
poly = [0]*(NMAX + 1)                           # g(q) = q prod_{m>=1} (1 - q^{2m})^12
poly[0] = 1
for m in range(1, NMAX//2 + 1):
    for _ in range(12):
        for k in range(NMAX, 2*m - 1, -1):
            poly[k] -= poly[k - 2*m]
a = {n: poly[n - 1] for n in range(1, NMAX + 1)}
check('a_1, a_3, a_5, a_7, a_9 = 1, -12, 54, -88, -99; a_n = 0 for even n <= %d' % NMAX,
      [a[1], a[3], a[5], a[7], a[9]] == [1, -12, 54, -88, -99]
      and all(a[n] == 0 for n in range(2, NMAX + 1, 2)))
check('sanity: |a_n| <= 2 n^3 for odd n <= %d (Deligne: |a_n| <= d(n) n^{5/2} <= 2 n^3)' % NMAX,
      all(abs(a[n]) <= 2*n**3 for n in range(1, NMAX + 1, 2)))


def bracket(n, pi_):
    return 1/(2*pi_*n) + 1/(pi_**2*n**2) + Fr(3)/(2*pi_**3*n**3) + Fr(3)/(2*pi_**4*n**4)


S = (Fr(0), Fr(0))
for n in range(1, 10, 2):                       # the terms with n <= 9
    e = emx(PI_LO*n, PI_HI*n)
    b = (bracket(n, PI_HI), bracket(n, PI_LO))  # decreasing in pi
    t = imul((Fr(64*a[n]), Fr(64*a[n])), imul(e, b))
    S = (S[0] + t[0], S[1] + t[1])
S = (Fr(1, 4) + S[0], Fr(1, 4) + S[1])
# tail: n >= 11 odd; bracket <= 11/(20 pi n); |a_n| <= 2n^3
check('for n >= 11 the bracket is at most 11/(20 pi n): 1 + 2/(pi n) + 3/(pi n)^2 + 3/(pi n)^3 '
      '<= 11/10 at n = 11 (and decreases in n)',
      1 + 2/(PI_LO*11) + 3/(PI_LO*11)**2 + 3/(PI_LO*11)**3 <= Fr(11, 10))
check('64 * 2n^3 * 11/(20 pi n) = (352/(5 pi)) n^2 <= 23 n^2', Fr(352, 5)/PI_LO <= 23
      and 64*2*Fr(11, 20) == Fr(352, 5))
e2 = emx(2*PI_LO, 2*PI_HI)[1]
e11 = emx(11*PI_LO, 11*PI_HI)[1]
tail = 23*121*e11/(1 - Fr(13, 11)**2*e2)
check('ratio of consecutive odd terms ((n+2)/n)^2 e^{-2 pi} <= (13/11)^2 e^{-2 pi} < 1 for n >= 11; '
      'omitted terms <= 23 * 11^2 e^{-11 pi}/(1 - (13/11)^2 e^{-2 pi}) < 1e-11  [%.3e]' % tail,
      Fr(13, 11)**2*e2 < 1 and tail < Fr(1, 10**11))
cs = (S[0] - Fr(1, 10**11), S[1] + Fr(1, 10**11))
Lg = imul((PI_LO**2/16, PI_HI**2/16), (cs[0] - Fr(1, 4), cs[1] - Fr(1, 4)))
Lc = imul((PI_LO, PI_HI), Lg)
LINES.append('c_sin       in [%s, %s]' % (dec(cs[0]), dec(cs[1])))
LINES.append('L(g,2)      in [%s, %s]' % (dec(Lg[0]), dec(Lg[1])))
LINES.append('L(g_chi,3)  in [%s, %s]' % (dec(Lc[0]), dec(Lc[1])))
print('\n'.join(LINES[-3:]))


def truncated(x, s):
    """x lies in [s, s + one unit of the last digit of s): s is x truncated."""
    lo = Fr(s); unit = Fr(1, 10**len(s.split('.')[1]))
    return lo <= x[0] and x[1] < lo + unit


check('c_sin = 1.142692179... (ten significant digits, truncated; abstract and (1.2))',
      truncated(cs, '1.142692179'))
check('L(g,2) = pi^2 (c_sin - 1/4)/16 = 0.5506574166... (ten significant digits, truncated)',
      truncated(Lg, '0.5506574166'))
check('L(g_chi,3) = pi L(g,2) = 1.729941294... (ten significant digits, truncated)',
      truncated(Lc, '1.729941294'))

# ------------------------------------------------- Sections 4 and 5
F4 = sum(Fr(comb(2*k, k)**2, 2**(5*k)) for k in range(5))
check('Lemma 4.2: F(1/2) >= sum_{k<=4} binom(2k,k)^2 2^{-5k} = 308553/262144',
      F4 == Fr(308553, 262144))
check('Lemma 4.2: pi^2 > 49/5, so S_*^2 >= pi^2 F(1/2)^4/16 > (49/80) F(1/2)^4 > 7/6',
      PI_LO**2 > Fr(49, 5) and Fr(49, 80)*F4**4 > Fr(7, 6))


def sqrt_hi(x, D=10**12):
    r = Fr(isqrt(x.numerator*D*D//x.denominator) + 1, D)
    assert r*r >= x
    return r


check('Lemma 5.3: c_1 = 1 + sqrt3/2 < 15/8, c_2 = (7 + 4 sqrt2)/6 < 19/9',
      1 + sqrt_hi(Fr(3))/2 < Fr(15, 8) and (7 + 4*sqrt_hi(Fr(2)))/6 < Fr(19, 9))
cw2 = Fr(21, 500)*Fr(15, 8)*6 + Fr(1, 250)*Fr(19, 9)*30          # coefficient of w^2
cw4 = Fr(1, 250)*Fr(19, 9)*30*4                                    # coefficient of -w^4
z = Fr(8, 33)
check('Theorem 5.4: (21/500)(15/8) 6w^2 + (1/250)(19/9) 30 w^2 (1 - 4w^2) <= w^2 (8/11 - w^2): '
      '%s <= 8/11 and %s >= 1; (8/11 - z) sqrt z is maximal at z = 8/33, where it is < 6/25; '
      '19/500 + 1/250 = 21/500; 7/24 - 6/25 > 1/20' % (cw2, cw4),
      cw2 <= Fr(8, 11) and cw4 >= 1 and (Fr(8, 11) - z)**2*z < Fr(6, 25)**2
      and Fr(19, 500) + Fr(1, 250) == Fr(21, 500) and Fr(7, 24) - Fr(6, 25) > Fr(1, 20))

# ------------------------------------------- independent checks (mpmath)
# none of them uses Theorem 1.4 or the functional equation of g.
import mpmath as mp  # noqa: E402

mp.mp.dps = 40
Fm = lambda p: 2*mp.ellipk(p)/mp.pi  # noqa: E731   F = 2F1(1/2,1/2;1;p)
K = mp.ellipk                         # bold K, parameter p
w = lambda p: mp.sqrt(p*(1 - p))      # noqa: E731
csin_quad = 4/mp.pi*mp.quad(lambda p: w(p)*Fm(p)**2*Fm(1 - p)**2, [0, 0.5, 1])


def g_iy(y):
    """g(iy) = eta(2iy)^12; for y < 1/2 through g(i/(4y)) = (2y)^6 g(iy)."""
    if y < 0.5:
        yy = 1/(4*y)
        return (2*yy)**6*g_iy(yy)
    q = mp.exp(-2*mp.pi*y)
    return q*mp.qp(q**2)**12


Lg2_mellin = (2*mp.pi)**2*mp.quad(lambda y: g_iy(y)*y, [0, 0.125, 0.5, 2, mp.inf])
mom_left = 2*mp.quad(lambda p: w(p)*K(p)**2*K(1 - p)**2, [0, 0.5, 1])
mom_right = mp.quad(lambda p: p*K(p)**3*K(1 - p), [0, 0.5, 1])
mid = lambda iv: mp.mpf(((iv[0] + iv[1])/2).numerator)/((iv[0] + iv[1])/2).denominator  # noqa: E731
for name, err in (("c_sin: n <= 9 enclosure vs quadrature of (1.2)", abs(mid(cs) - csin_quad)),
                  ("L(g,2): n <= 9 enclosure vs Mellin integral", abs(mid(Lg) - Lg2_mellin)),
                  ("moment identity: left - right", abs(mom_left - mom_right))):
    bound = mp.mpf(10)**-25 if name.startswith('moment') else mp.mpf(10)**-10
    check('%-50s |diff| = %s < %s' % (name, mp.nstr(err, 3), mp.nstr(bound, 1)), err < bound)
out = Path(__file__).resolve().parent/"results"
out.mkdir(exist_ok=True)
(out/"numbers.txt").write_text("\n".join(LINES) + "\nAll %d checks passed.\n" % NCHECK)
print('All %d checks passed.' % NCHECK)
