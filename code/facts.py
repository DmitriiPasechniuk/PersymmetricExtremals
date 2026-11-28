"""Exact rational checks of Section 6 and Appendix B.5 of chebyshev2.tex.

Every inequality printed in Section 6 and in Appendix B.5 is decided in exact
Fraction arithmetic (Python standard library only), with the least precision
that closes it:

  Part 0  rational enclosures: pi in (3.14, 3.15), log 2 to 1e-7, sqrt 2 to
          1e-5, exponentials by Taylor sums rounded outward to 4 significant
          digits (6 for the location of u_1 in Figure 2);
  Part 1  the q-series of Section 6.3 and their majorants: the printed integer
          coefficients of q^0, q^1, q^2 (Table 2, Appendix B.5);
  Part 2  Appendix B.5, values at q_0 = 1/72 from the closed-form majorants
          s <= 1/(1-q^2), Th3 <= (1+q)/(1-q); the tails T_C, T_E, T_P; the
          bounds (6.10) and (6.11);
  Part 3  Section 6.3: l_B, e^{-l_B} < 1/72, the side u >= u_B, the chain on
          [l_B, oo) (One zero), and the location of l_1, u_1 (Figure 2);
  Part 4  (6.12): the bounds for Pi, r, r_1 and (Th3^4 + Th4^4) Th2^8;
  Part 5  Omega > 0 on [u_B, oo);
  Part 6  (6.8): I_3 < 1/500;
  Part 7  the four integrals pi xi_1, ..., pi xi_4 of Section 6.6, series
          truncated after z^30, enclosed with width < 1e-3: the printed
          two-decimal values are correctly rounded; then, from the PRINTED values
          (each within 1/200), the increments of (5.5) and T_3 < 0.

Every intermediate value is printed.  Lines marked 'sanity' check cited
identities or constructions on many coefficients; they are not part of the
proof.  The closing block reports the sizes of the rationals that a formal
check has to handle.  Run:  python3 facts.py
"""
import sys
import time
from fractions import Fraction as Fr
from math import comb, factorial, gcd, isqrt

T0 = time.time()
NCHECK = 0


def check(name, cond):
    global NCHECK
    NCHECK += 1
    print(('OK   ' if cond else 'FAIL ') + name, flush=True)
    if not cond:
        sys.exit('FAILED: ' + name)


def value(name, x, digits=8):
    print('     [value] %-58s %s' % (name, dec(x, digits)), flush=True)


def dec(x, n=8):
    return '%.*g' % (n, float(x))


def rup(x, D):                                # round up to denominator D
    return Fr(-((-x.numerator*D)//x.denominator), D)


def rdn(x, D):                                # round down to denominator D
    return Fr((x.numerator*D)//x.denominator, D)


F = lambda s: Fr(s)                           # exact decimal literal, F('0.102')
SIZES = {}


def size(tag, *xs):
    """Record the largest numerator/denominator length (decimal digits)."""
    m = max(max(len(str(abs(Fr(x).numerator))), len(str(Fr(x).denominator))) for x in xs)
    SIZES[tag] = max(SIZES.get(tag, 0), m)


# ======================================================================= Part 0
print('--- Part 0  enclosures')
# pi by Machin's formula; the partial sums of an alternating series with
# decreasing terms enclose its sum.


def atan_inv(m, n):
    s = Fr(0); lo = hi = None
    for k in range(n):
        s += Fr((-1)**k, (2*k+1)*m**(2*k+1))
        if k % 2 == 0: hi = s
        else: lo = s
    return lo, hi


a5, a239 = atan_inv(5, 6), atan_inv(239, 2)
PI_LO_X, PI_HI_X = 16*a5[0] - 4*a239[1], 16*a5[1] - 4*a239[0]
PI_LO, PI_HI = rdn(PI_LO_X, 100), rup(PI_HI_X, 100)       # the proof: (3.14, 3.15)
PI4_LO, PI4_HI = rdn(PI_LO_X, 10**4), rup(PI_HI_X, 10**4)  # Figure 2 only
check('pi in (3.14, 3.15) [proof]; pi in (3.1415, 3.1416) [location of u_1, Figure 2 only]',
      PI_LO == F('3.14') and PI_HI == F('3.15')
      and PI4_LO == F('3.1415') and PI4_HI == F('3.1416'))
# log 2 = 2 artanh(1/3); the tail after K terms is below 9/8 of the next term
K2 = 8
L2 = sum(Fr(2, (2*k+1)*3**(2*k+1)) for k in range(K2))
LN2_LO = rdn(L2, 10**7)
LN2_HI = rup(L2 + Fr(2, (2*K2+1)*3**(2*K2+1))*Fr(9, 8), 10**7)
check('log 2 in (0.6931471, 0.6931472)', LN2_LO == F('0.6931471') and LN2_HI == F('0.6931472'))


def sqrt_lo(x, D):                            # lo^2 <= x
    r = Fr(isqrt(x.numerator*D*D//x.denominator), D)
    while r*r > x: r -= Fr(1, D)
    return r


def sqrt_hi(x, D):                            # hi^2 >= x
    r = sqrt_lo(x, D) + Fr(1, D)
    while r*r < x: r += Fr(1, D)
    return r


SQ2_LO, SQ2_HI = sqrt_lo(Fr(2), 10**5), sqrt_hi(Fr(2), 10**5)
check('sqrt 2 in (1.41421, 1.41422)', SQ2_LO == F('1.41421') and SQ2_HI == F('1.41422'))

EXP_DIGITS = 4                                # 4 significant digits suffice for the proof
FIG_DIGITS = 6                                # location of u_1 (Figure 2 caption)


def round_sig(x, up, digits=EXP_DIGITS):
    """Round x > 0 outward to `digits` significant digits."""
    e = len(str(x.numerator//x.denominator)) if x >= 1 else -len(str(x.denominator//x.numerator)) + 1
    D = Fr(10)**(digits - e)
    return rup(x*D, 1)/D if up else rdn(x*D, 1)/D


def exp_bounds(x, digits=EXP_DIGITS):
    """x >= 0 rational: e^x in [s, s + 2t], s = sum_{k<N} x^k/k!, t = x^N/N!,
    valid since x/(k+1) <= 1/2 for k >= N - 1 >= 2x; rounded outward."""
    assert x >= 0
    s, t, k = Fr(0), Fr(1), 0
    while k < 2*x + 2 or t > s*Fr(1, 10**(digits + 2)):
        s += t; t = t*x/(k+1); k += 1
    assert x/(k+1) <= Fr(1, 2)
    return round_sig(s, False, digits), round_sig(s + 2*t, True, digits)


def emx_hi(x, digits=EXP_DIGITS):             # e^{-x} <= emx_hi
    return round_sig(1/exp_bounds(x, digits)[0], True, digits)


def emx_lo(x, digits=EXP_DIGITS):             # e^{-x} >= emx_lo
    return round_sig(1/exp_bounds(x, digits)[1], False, digits)


size('pi, log 2, sqrt 2 enclosures', PI_LO, PI_HI, LN2_LO, LN2_HI, SQ2_LO, SQ2_HI)

# ======================================================================= Part 1
print('--- Part 1  q-series, Table 2 (Appendix B.5)')
D = 40                                        # degree of the exact (sanity) series


def mul(a, b):
    c = [0]*(D + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(D + 1 - i):
                if b[j]: c[i+j] += x*b[j]
    return c


def add(*ss): return [sum(t) for t in zip(*ss)]
def sc(k, a): return [k*x for x in a]
def shift(a): return [0] + a[:-1]             # q * a
def delta(a): return [k*x for k, x in enumerate(a)]   # q d/dq
def pw(a, n):
    r = [1] + [0]*D
    for _ in range(n): r = mul(r, a)
    return r


def lacunary(w, e, n0):
    c = [0]*(D + 1); n = n0
    while e(n) <= D: c[e(n)] += w(n); n += 1
    return c


s_ = lacunary(lambda n: 1, lambda n: n*(n+1), 0)              # frak s
th3 = add([1] + [0]*D, lacunary(lambda n: 2, lambda n: n*n, 1))
th4 = add([1] + [0]*D, lacunary(lambda n: 2*(-1)**n, lambda n: n*n, 1))
t_ = mul(pw(s_, 2), pw(th3, 2))                                # frak t
p_ = add(t_, sc(2, delta(t_)))                                 # frak p
th2_4 = sc(16, shift(pw(s_, 4)))                               # Theta_2^4
th4_8, th3_8, th3_4 = pw(th4, 8), pw(th3, 8), pw(th3, 4)
t2, t3, t4, t5 = pw(t_, 2), pw(t_, 3), pw(t_, 4), pw(t_, 5)
C = add(mul(mul(t3, add(th3_4, th2_4)), th4_8),
        sc(3, mul(p_, add(mul(p_, p_), sc(-1, mul(t2, th4_8))))),
        sc(-256, shift(mul(t4, p_))))
E = add(sc(6, mul(t_, add(sc(3, mul(p_, p_)), sc(-1, mul(t2, th4_8))))),
        sc(-512, shift(t5)))
P = mul(t2, p_)
# majorants: Theta_4 -> Theta_3, every minus sign -> plus
Cb = add(mul(mul(t3, add(th3_4, th2_4)), th3_8),
         sc(3, mul(p_, add(mul(p_, p_), mul(t2, th3_8)))),
         sc(256, shift(mul(t4, p_))))
Eb = add(sc(6, mul(t_, add(sc(3, mul(p_, p_)), mul(t2, th3_8)))),
         sc(512, shift(t5)))
Pb = P

check('t = 1 + 4q + 6q^2, p = 1 + 12q + 30q^2, Th3^4 + Th2^4 = 1 + 24q + 24q^2, '
      'Th4^8 = 1 - 16q + 112q^2',
      t_[:3] == [1, 4, 6] and p_[:3] == [1, 12, 30]
      and add(th3_4, th2_4)[:3] == [1, 24, 24] and th4_8[:3] == [1, -16, 112])
check('C = 1 - 140q - 5526q^2, E = 12 + 16q - 4648q^2, P = 1 + 20q + 154q^2',
      C[:3] == [1, -140, -5526] and E[:3] == [12, 16, -4648] and P[:3] == [1, 20, 154])
check('C-bar = 7 + 524q + 11558q^2, E-bar = 24 + 1184q + 17968q^2, P-bar = P',
      Cb[:3] == [7, 524, 11558] and Eb[:3] == [24, 1184, 17968])
check('sanity: s, Th3, t, p, Th2^4/q, P have nonnegative coefficients; '
      '|C_k| <= C-bar_k, |E_k| <= E-bar_k (k <= %d)' % D,
      all(min(f) >= 0 for f in (s_, th3, t_, p_, th2_4, P))
      and all(abs(C[k]) <= Cb[k] and abs(E[k]) <= Eb[k] for k in range(D + 1))
      and all(abs(th4_8[k]) == th3_8[k] for k in range(D + 1)))
print('     [information] C, E, P beyond q^2:', C[3:6], E[3:6], P[3:6])

# ======================================================================= Part 2
print('--- Part 2  Appendix B.5: values at q_0 = 1/72, (6.10), (6.11)')
R = Fr(1, 72)                                 # q_0


def series_of(num, den_pow, den_base):
    """Coefficients of num(q) * den_base(q)^(-den_pow) up to q^D (exact)."""
    inv = [Fr(0)]*(D + 1); inv[0] = Fr(1)     # 1/den_base
    for k in range(1, D + 1):
        inv[k] = -sum(den_base[j]*inv[k-j] for j in range(1, min(k, len(den_base) - 1) + 1))
    out = [Fr(c) for c in num] + [Fr(0)]*(D + 1 - len(num))
    for _ in range(den_pow):
        out = [sum(out[i]*inv[k-i] for i in range(k + 1)) for k in range(D + 1)]
    return out


geo_s = series_of([1], 1, [1, 0, -1])                    # 1/(1 - q^2)
geo_t3 = series_of([1, 1], 1, [1, -1])                   # (1 + q)/(1 - q)
geo_t = series_of([1], 4, [1, -1])                       # (1 - q)^-4
geo_p = series_of([1, 7], 5, [1, -1])                    # (1 + 7q)(1 - q)^-5
geo_th24 = [Fr(0)] + [16*c for c in series_of([1], 4, [1, 0, -1])][:D]  # 16q(1-q^2)^-4
check('coefficientwise s <= 1/(1-q^2), Th3 <= (1+q)/(1-q) (n(n+1) distinct even, n^2 '
      'distinct positive), hence t <= (1-q)^-4, delta t <= 4q(1-q)^-5, '
      'p <= (1+7q)(1-q)^-5, Th2^4 <= 16q(1-q^2)^-4  [sanity to q^%d]' % D,
      all(s_[k] <= geo_s[k] and th3[k] <= geo_t3[k] and t_[k] <= geo_t[k]
          and p_[k] <= geo_p[k] and th2_4[k] <= geo_th24[k] for k in range(D + 1))
      and all(n*(n+1) % 2 == 0 for n in range(50)))
# value-level majorants at q_0 (exact rationals)
tR = (1 - R)**-4
pR = (1 + 7*R)*(1 - R)**-5
th34R = ((1 + R)/(1 - R))**4
th24R = 16*R*(1 - R**2)**-4
for nm, x in (('t(q0) <= (72/71)^4', tR), ('p(q0) <= (79/72)(72/71)^5', pR),
              ('Th3(q0)^4 <= (73/71)^4', th34R), ('Th2(q0)^4 <= (2/9)(5184/5183)^4', th24R)):
    value(nm, x)


def bars(t, p, th34, th24, r):
    th38 = th34**2
    terms_C = (t**3*(th34 + th24)*th38, 3*p*(p*p + t*t*th38), 256*r*t**4*p)
    terms_E = (6*t*(3*p*p + t*t*th38), 512*r*t**5)
    return terms_C, terms_E, t*t*p


tC, tE, PbR = bars(tR, pR, th34R, th24R, R)   # the majorants increase in each argument
CbR, EbR = sum(tC), sum(tE)
for nm, x in zip(('C-bar_1', 'C-bar_2', 'C-bar_3'), tC): value(nm + '(q0) <=', x)
for nm, x in zip(('E-bar_1', 'E-bar_2'), tE): value(nm + '(q0) <=', x)
size('B.5 values at q0 (exact closed forms)', CbR, EbR, PbR)
CB, EB, PB = F('17.1'), F('44.7'), F('1.32')
check('C-bar(q0) < 17.1, E-bar(q0) < 44.7, P-bar(q0) < 1.32  [%s %s %s]'
      % (dec(CbR), dec(EbR), dec(PbR)), CbR < CB and EbR < EB and PbR < PB)
check('sanity: the exact majorant values at q0 (degree %d) lie below these bounds' % D,
      sum(c*R**k for k, c in enumerate(Cb)) < CbR
      and sum(c*R**k for k, c in enumerate(Eb)) < EbR
      and sum(c*R**k for k, c in enumerate(Pb)) < PbR)
TCx = CB - (7 + 524*R + 11558*R**2)
TEx = EB - (24 + 1184*R + 17968*R**2)
TPx = PB - (1 + 20*R + 154*R**2)
check('T_C < 3/5, T_E < 4/5, T_P < 1/50  [%s %s %s]' % (dec(TCx, 6), dec(TEx, 6), dec(TPx, 6)),
      TCx < Fr(3, 5) and TEx < Fr(4, 5) and TPx < Fr(1, 50))
TC, TE, TP = Fr(3, 5), Fr(4, 5), Fr(1, 50)
# (A): 0 < q <= R
check('(6.10) T_C/q0^2 < 5526, so C <= 1 - 140q - (5526 - T_C/q0^2) q^2 <= 1 - 140 q  [%s]'
      % dec(TC/R**2, 6), TC/R**2 < 5526)
check('(6.10) 4648 q0 + T_E/q0 < 136, so E >= 12 + 16q - 136q = 12 - 120 q  [%s]'
      % dec(4648*R + TE/R, 6), 4648*R + TE/R < 136 and 16 - 136 == -120)
check('(6.10) 154 q0 + T_P/q0 < 5, so P <= 1 + 20q + 5q = 1 + 25 q  [%s]'
      % dec(154*R + TP/R, 6), 154*R + TP/R < 5)
# (B): 0 < q <= R/2, k (q/R)^{k-1} <= k 2^{1-k} <= 1
check('(6.11) k 2^{1-k} <= 1 for k >= 1', all(Fr(k, 2**(k-1)) <= 1 for k in range(1, 200)))
B_C, B_E, B_P = (CB - 7)/R, (EB - 24)/R, (PB - 1)/R
check('(6.11) (C-bar(q0) - 7)/q0, (E-bar(q0) - 24)/q0, (P-bar(q0) - 1)/q0 < 1600'
      '  [%s %s %s]' % (dec(B_C, 6), dec(B_E, 6), dec(B_P, 6)),
      max(B_C, B_E, B_P) < 1600)
size('B.5 printed bounds and q0 powers', CB, EB, PB, TC, TE, TP, R**2, TCx, TEx, TPx)


def ev(f, x): return sum(c*x**k for k, c in enumerate(f))


check('sanity: degree-%d truncations obey (6.10) at q0 and (6.11) at q0/2' % D,
      ev(C, R) <= 1 - 140*R and ev(E, R) >= 12 - 120*R and ev(P, R) <= 1 + 25*R
      and all(abs(ev(f, R/2) - f[0]) <= 1600*R/2 and abs(ev(delta(f), R/2)) <= 1600*R/2
              for f in (C, E, P)))

# ======================================================================= Part 3
print('--- Part 3  Section 6.3: split point and the chain on [l_B, oo)')
# l_B = 1 + sqrt(1 + pi^2), root of l^2 - 2l - pi^2;  l_* = 6 + sqrt(12 + pi^2)
SQD = 10**6
LB_LO = 1 + sqrt_lo(1 + PI_LO**2, SQD); LB_HI = 1 + sqrt_hi(1 + PI_HI**2, SQD)
value('l_B in', LB_LO); value('      ..', LB_HI)
check('l_B = 1 + sqrt(1 + pi^2) > 4.29', LB_LO > F('4.29'))
QB = emx_hi(F('4.29'))
value('e^{-4.29} <=', QB)
check('u <= u_B: q <= e^{-l_B} < e^{-4.29} < 1/72 = q0', QB < R)
check("u >= u_B: l' >= pi^2/l_B = l_B - 2 > 2.29", LB_LO - 2 > F('2.29'))
XB = emx_hi(F('2.29'))
value("q' <= e^{-2.29} <=", XB)
check("q' <= e^{2 - l_B} < e^{-2.29} < 0.102, y = q'^2 < 0.102^2 < 1/96",
      XB < F('0.102') and F('0.102')**2 < Fr(1, 96))
check('s-hat >= s_B = pi/l_B > 1/sqrt 2 (equivalently pi^2 > 2 l_B, i.e. pi^2 > 8)',
      PI_LO*SQ2_LO > LB_HI and PI_LO**2 > 8)
check('Psi_0 = Psi-hat at q = 0: (l^2 - pi^2) - 12 l + 24 = (l - 6)^2 - 12 - pi^2',
      all((L*L - 7) - 12*L + 24 == (L - 6)**2 - 12 - 7 for L in range(-5, 6)))
check('(One zero) l^2 - pi^2 >= 2l on [l_B, oo); Psi-hat - Psi_0 <= q(-280 l + 120 l + 600)'
      ' = 40 q (15 - 4l) < 0 as l_B > 15/4',
      -2*140 + 120 == -160 and 24*25 == 600 and 40*4 == 160 and 40*15 == 600
      and LB_LO > Fr(15, 4))
check('Psi_0(l_B) = 24 - 10 l_B < 0 (convex, Psi_0(l_*) = 0)', 24 - 10*LB_LO < 0)
LS_LO = 6 + sqrt_lo(12 + PI_LO**2, SQD)
check('l_* = 6 + sqrt(12 + pi^2) > 21/2 (pi^2 > 33/4)', LS_LO > Fr(21, 2) and PI_LO**2 > Fr(33, 4))
Q21 = emx_hi(Fr(21, 2))
value('e^{-21/2} <=', Q21)
check('l >= l_*: q < e^{-21/2} < q0/2', Q21 < R/2)
check('(One zero) dPsi-hat/dl >= 2l - 12 - 1600 q (l^2 + 3l + 25): '
      '2l + l^2 + 1 + l + 24 = l^2 + 3l + 25',
      all(2*L + L*L + 1 + L + 24 == L*L + 3*L + 25 for L in range(-5, 6)))
# d/dl [-e^{-l}(l^2 + 3l + 25)] = e^{-l}((l^2 + 3l + 25) - (2l + 3)) = e^{-l}(l^2 + l + 22)
check('(One zero) d/dl e^{-l}(l^2 + 3l + 25) = -e^{-l}(l^2 + l + 22): the middle expression '
      'increases', [25 - 3, 3 - 2, 1] == [22, 1, 1])
m21 = Fr(21, 2)**2 + 3*Fr(21, 2) + 25
check('(One zero) at l = 21/2: (21/2)^2 + 3(21/2) + 25 = 667/4, 1600 * 667/4 = 266800, '
      '2(21/2) - 12 = 9, and 9 - 266800 e^{-21/2} > 1  [%s]' % dec(9 - 266800*Q21, 6),
      m21 == Fr(667, 4) and 1600*m21 == 266800 and 9 - 266800*Q21 > 1)


def psi_hat_bounds(l_lo, l_hi, plo, phi):
    """Enclosure of Psi-hat on [l_lo, l_hi] (l_lo >= l_B) from degree-2 data
    and the tails (q/q0)^3 T."""
    q_lo, q_hi = emx_lo(l_hi, FIG_DIGITS), emx_hi(l_lo, FIG_DIGITS)
    tail = (q_hi/R)**3
    C_hi = 1 - 140*q_lo - 5526*q_lo**2 + tail*TC
    C_lo = 1 - 140*q_hi - 5526*q_hi**2 - tail*TC
    E_hi = 12 + 16*q_hi - 4648*q_lo**2 + tail*TE
    E_lo = 12 + 16*q_lo - 4648*q_hi**2 - tail*TE
    P_hi = 1 + 20*q_hi + 154*q_hi**2 + tail*TP
    P_lo = 1 + 20*q_lo + 154*q_lo**2 - tail*TP
    A_lo, A_hi = l_lo**2 - phi**2, l_hi**2 - plo**2
    up = A_hi*C_hi - l_lo*E_lo + 24*P_hi
    lo = A_lo*C_lo - l_hi*E_hi + 24*P_lo
    return lo, up


L1A, L1B = F('10.7105'), F('10.7115')
check('Figure 2: Psi-hat(10.7105) < 0 < Psi-hat(10.7115), so l_1 = 10.711 (3 decimals; '
      'pi in (3.1415, 3.1416))',
      psi_hat_bounds(L1A, L1A, PI4_LO, PI4_HI)[1] < 0 < psi_hat_bounds(L1B, L1B, PI4_LO, PI4_HI)[0])


def u_bounds(l):
    """u(l) = 2 artanh(z), z = Th2^2/Th3^2 = 4 q^{1/2} s^2/Th3^2, q = e^{-l};
    artanh z in [z, z/(1 - z^2)]."""
    h_lo, h_hi = emx_lo(l/2, FIG_DIGITS), emx_hi(l/2, FIG_DIGITS)   # q^{1/2}
    q_lo, q_hi = h_lo**2, h_hi**2
    z_lo = 4*h_lo*(1 + q_lo**2)**2/(1 + 2*q_hi + 3*q_hi**4)**2
    z_hi = 4*h_hi*(1 + q_hi**2 + 2*q_hi**6)**2/(1 + 2*q_lo)**2
    return 2*z_lo, 2*z_hi/(1 - z_hi**2)


ua, ub = u_bounds(L1B)[0], u_bounds(L1A)[1]          # u decreases in l
check('Figure 2: u_1 = u(l_1) in (%.6f, %.6f) inside [0.03775, 0.03785): u_1 = 0.0378' % (ua, ub),
      F('0.03775') <= ua and ub < F('0.03785'))

# ======================================================================= Part 4
print('--- Part 4  (6.12)')
# Pi = Th3 Th4 = Th4(y)^2  (DLMF (20.7.11), z = 0), r = -4 delta_{q'} Pi
# = -16 Th4(y) delta_y Th4(y), Th2(q')^8 = 256 y s(q')^8, y = q'^2 < 1/96.
YB = Fr(1, 96)
DY = 120                                      # sanity degree in q'
def mulN(a, b, n):
    c = [0]*(n + 1)
    for i, x in enumerate(a[:n+1]):
        if x:
            for j in range(n + 1 - i):
                if b[j]: c[i+j] += x*b[j]
    return c
th3x = [0]*(DY + 1); th4x = [0]*(DY + 1); sx = [0]*(DY + 1)
th3x[0] = th4x[0] = 1
n = 1
while n*n <= DY: th3x[n*n] += 2; th4x[n*n] += 2*(-1)**n; n += 1
n = 0
while n*(n+1) <= DY: sx[n*(n+1)] += 1; n += 1
Pix = mulN(th3x, th4x, DY)
th4y = [0]*(DY + 1)                            # Th4(q'^2) as a series in q'
n = 0
while 2*n*n <= DY: th4y[2*n*n] += 1 if n == 0 else 2*(-1)**n; n += 1
dth4y = [0]*(DY + 1)                           # (delta_y Th4)(q'^2)
n = 1
while 2*n*n <= DY: dth4y[2*n*n] += 2*(-1)**n*n*n; n += 1
rx = [-4*k*c for k, c in enumerate(Pix)]
th34x = mulN(mulN(th3x, th3x, DY), mulN(th3x, th3x, DY), DY)
th44x = mulN(mulN(th4x, th4x, DY), mulN(th4x, th4x, DY), DY)
s4x = mulN(mulN(sx, sx, DY), mulN(sx, sx, DY), DY)
th24x = [0] + [16*c for c in s4x[:DY]]
check('sanity (q\'^%d): Th3 Th4 = Th4(q\'^2)^2 [DLMF (20.7.11)], Th3^4 = Th2^4 + Th4^4 '
      '[(20.7.5)], r = -16 Th4(y) delta_y Th4(y)' % DY,
      Pix == mulN(th4y, th4y, DY)
      and th34x == [a + b for a, b in zip(th24x, th44x)]
      and rx == [-16*c for c in mulN(th4y, dth4y, DY)])
check('sanity: Th3^4 + Th4^4 is even with nonnegative coefficients',
      all(c >= 0 and (k % 2 == 0 or c == 0)
          for k, c in enumerate(a + b for a, b in zip(th34x, th44x))))
check('Th4(y) = 1 - 2y + 2y^4 - ..., -delta Th4(y) = 2y - 8y^4 + ...: terms decrease '
      '(2y < 1, (n+1)^2/n^2 y^{2n+1} <= 4y^3 < 1)', 2*YB < 1 and 4*YB**3 < 1)
value('(1 - 2y)^2 at y = 1/96 >=', (1 - 2*YB)**2)
value('(1 - y)^-8 at y = 1/96 <=', (1 - YB)**-8)
check('y < 1/96: (1 - 2y)^2 > 19/20, so 19/20 <= Pi <= 1', (1 - 2*YB)**2 > Fr(19, 20))
check('0 < r = 16 Th4(y)(-delta Th4(y)) <= 32 y  (2y - 8y^4 > 0)', 2*YB - 8*YB**4 > 0)
check('y < 1/96: (1 - y)^-8 < 9/8, so -r_1 <= 64 y s^8 <= 64 y (1 - y)^-8 < 72 y',
      (1 - YB)**-8 < Fr(9, 8) and 64*Fr(9, 8) == 72)
check('-r_1 >= 64 y ((1 - 2y)^4 - 4y) > 0', (1 - 2*YB)**4 - 4*YB > 0)
X6 = F('0.102')
v = 2*(1 - 2*X6 + 2*X6**4)**4 + 16*X6*(1 - X6**2)**-4
check('(Th3^4 + Th4^4)(0.102) = 2 Th4^4 + Th2^4 <= 2(1 - 2X + 2X^4)^4 + 16X(1 - X^2)^-4'
      ' < 13/5  [%s]' % dec(v, 6), v < Fr(13, 5))
check('(Th3^4 + Th4^4) Th2^8 <= (13/5) 256 (9/8) y = 748.8 y < 750 y',
      Fr(13, 5)*256*Fr(9, 8) < 750)
size('(6.12)', (1 - 2*YB)**2, (1 - YB)**-8, v)

# ======================================================================= Part 5
print('--- Part 5  Omega > 0 on [u_B, oo)')
# Pi^3 a_2 Omega / s >= 48 Pi^3/pi^3 - 3 r |r1| s (s^2-1)_+ - (6/pi)|r1|(2s^2-1)
#                       - (1/4)(Th3^4+Th4^4) Th2^8 s (1-s^2)_+,   y = e^{-2 pi s}.
SO_LO = (1 + sqrt_lo(1 + 2*PI_LO**2, SQD))/(2*PI_HI)    # root of 2 pi s^2 - 2 s - pi
check('s_o = (1 + sqrt(1 + 2 pi^2))/(2 pi) > 7/8 > 1/(2 pi)  [%s]' % dec(SO_LO, 6),
      SO_LO > Fr(7, 8) and 2*PI_LO*Fr(7, 8) > 1)
h78 = Fr(7, 4)/PI_LO*emx_hi(Fr(7, 4)*PI_LO)
check('max e^{-2 pi s}(2 s^2 - 1) = h(s_o) <= h(7/8) = (7/(4 pi)) e^{-7 pi/4} < 1/400'
      '  [%s]' % dec(h78, 6), h78 < Fr(1, 400))
check('s(1 - s^2) decreases on [1/sqrt 2, 1] (3s^2 >= 3/2 > 1), so it is at most '
      '(1/sqrt 2)(1/2) = 1/(2 sqrt 2) on [s_B, 1]', 3*Fr(1, 2) > 1)
E4P = emx_hi(4*PI_LO)
value('e^{-4 pi} <=', E4P)
T0v = 48*Fr(19, 20)**3/PI_HI**3
T1v = 3*32*72*E4P                             # = 6912 e^{-4 pi}
T2v = Fr(6)/PI_LO*72*Fr(1, 400)               # = 27/(25 pi)
T3v = Fr(750, 4)*YB/(2*SQ2_LO)                # = 125/(128 sqrt 2)
for nm, x in (('48 (19/20)^3/pi^3 >=', T0v), ('6912 e^{-4 pi} <=', T1v),
              ('(6/pi) 72/400 = 27/(25 pi) <=', T2v), ('(750/4)(1/96)/(2 sqrt 2) = 125/(128 sqrt 2) <=', T3v)):
    value(nm, x)
check('48 (19/20)^3/pi^3 > 13/10, 6912 e^{-4 pi} < 1/40, 27/(25 pi) < 7/20, '
      '125/(128 sqrt 2) < 7/10',
      T0v > Fr(13, 10) and T1v < Fr(1, 40) and T2v < Fr(7, 20) and T3v < Fr(7, 10)
      and 3*32*72 == 6912 and Fr(6*72, 400) == Fr(27, 25) and Fr(750, 4*96*2) == Fr(125, 128))
check('13/10 - 1/40 - 7/20 - 7/10 = 9/40 > 0',
      Fr(13, 10) - Fr(1, 40) - Fr(7, 20) - Fr(7, 10) == Fr(9, 40))
size('Omega > 0', T0v, T1v, T2v, T3v, h78)

# ======================================================================= Part 6
print('--- Part 6  (6.8): I_3 < 1/500')
# I_3 <= 16^7/(1225*32 pi^4) int_{l'_B}^oo e^{-7l} s^28 Pi^-10 ((r/Pi) l + 4) l^3 dl
check('int_0^oo cosh^{-8}(tau/2) dtau = 2 * 6!!/7!! = 32/35, Q_3 <= (1/16)(32/35) sinh^-4'
      ' = 2/(35 sinh^4), (2/35)^2 = 4/1225',
      2*Fr(6*4*2, 7*5*3) == Fr(32, 35) and Fr(32, 35*16) == Fr(2, 35)
      and Fr(2, 35)**2 == Fr(4, 1225))
SP = (1 - YB)**-28*(1 - 2*YB)**-20
check('s^28 Pi^-10 <= (1 - y)^-28 (1 - 2y)^-20 < 5/2 for y < 1/96  [%s]' % dec(SP, 6),
      SP < Fr(5, 2))
rl = Fr(640, 19)*F('2.29')*emx_hi(F('4.58'))
check("(r/Pi) l' <= (32 y/(19/20)) l' = (640/19) l' e^{-2l'} <= (640/19) 2.29 e^{-4.58} < 1"
      " (l e^{-2l} decreases for l > 1/2, l' > 2.29)  [%s]" % dec(rl, 6), rl < 1)
pref = Fr(16**7, 1225*32)*Fr(5, 2)*(1 + 4)/PI_LO**4
check('16^7/(1225*32) * (5/2) * 5/pi^4 < 900  [%s]' % dec(pref, 6), pref < 900)
check('t^3 <= 8 e^{3(t-2)/2} for t >= 2 (log(t/2) <= t/2 - 1), so int_2^oo t^3 e^{-7t} dt '
      '<= 8 e^{-3} int_2^oo e^{-11t/2} dt = (16/11) e^{-14}',
      Fr(8*2, 11) == Fr(16, 11))
E14 = emx_hi(Fr(14))
J = 900*Fr(16, 11)*E14
check("I_3 <= 900 int_{l'_B}^oo t^3 e^{-7t} dt <= 900 int_2^oo ... <= (14400/11) e^{-14} < 1/500"
      "  [%s]" % dec(J, 6), F('2.29') > 2 and 900*Fr(16, 11) == Fr(14400, 11) and J < Fr(1, 500))
I3 = Fr(1, 500)
size('I_3', SP, rl, pref, J)

# ======================================================================= Part 7
# pi xi_n = sqrt2 nu^2 int_0^1 sqrt z sqrt(1-z/2) F(p)^2 (pi F(1-p))^2
#           [2(-1)^n - 2X sum_i c_ni (i+1/2) J_i] dz        (6.14)
# Polynomials {(k, a, b): integer} over a common denominator, for c z^k L^a l^b,
# L = -log z, l = log 2.  Truncation after z^N; error bound of Section 6.7.
print('--- Part 7  the four integrals of Section 6.6 (N = 30) and their consequences')
N = 30


class Poly:
    def __init__(s, d, den=1):
        s.d = {k: v for k, v in d.items() if v}; s.den = den

    @staticmethod
    def of(frac_dict):
        den = 1
        for v in frac_dict.values(): den = den*v.denominator//gcd(den, v.denominator)
        return Poly({k: v.numerator*(den//v.denominator) for k, v in frac_dict.items()}, den)

    def __add__(s, o):
        g = s.den*o.den//gcd(s.den, o.den); a, b = g//s.den, g//o.den
        d = {k: v*a for k, v in s.d.items()}
        for k, v in o.d.items(): d[k] = d.get(k, 0) + v*b
        return Poly(d, g)

    def __mul__(s, o):
        if not isinstance(o, Poly):
            o = Fr(o); return Poly({k: v*o.numerator for k, v in s.d.items()}, s.den*o.denominator)
        d = {}
        for (k1, a1, b1), v1 in s.d.items():
            for (k2, a2, b2), v2 in o.d.items():
                key = (k1 + k2, a1 + a2, b1 + b2); d[key] = d.get(key, 0) + v1*v2
        return Poly(d, s.den*o.den)
    __rmul__ = __mul__


ak, ek, sk = [Fr(1)], [Fr(0)], [Fr(1)]          # f_k, e_k, |binom(1/2, k)|
for k in range(N + 1):
    ak.append(ak[-1]*Fr((2*k+1)**2, 8*(k+1)**2))
    ek.append(ek[-1] + Fr(2, (k+1)*(2*k+1)))
    sk.append(sk[-1]*Fr(abs(2*k-1), 2*(k+1)))
check('f_{k+1} <= f_k/2, |binom(1/2,k)| decreasing, 0 <= e_k < 4 log 2 (k <= %d)' % (N + 1),
      all(ak[k+1] <= ak[k]/2 for k in range(N + 1))
      and all(sk[k+1] <= sk[k] for k in range(1, N + 1))
      and all(0 <= e < 4*LN2_LO for e in ek))
Fp = Poly.of({(k, 0, 0): ak[k] for k in range(N + 1)})
Fq = Poly.of({**{(k, 0, 1): 5*ak[k] for k in range(N + 1)},
              **{(k, 1, 0): ak[k] for k in range(N + 1)},
              **{(k, 0, 0): -ak[k]*ek[k] for k in range(N + 1)}})
Sq = Poly.of({(k, 0, 0): (1 if k == 0 else -sk[k])*Fr(1, 2**k) for k in range(N + 1)})
lg = Poly.of({(k, 0, 0): -Fr(1, k*2**k) for k in range(1, N + 1)})    # log(1 - z/2)
Xp = Poly({(0, 0, 0): 1, (1, 0, 0): -1}); Yp = Poly({(1, 0, 0): 2, (2, 0, 0): -1})
J = [lg + Poly({(0, 1, 0): 1, (0, 0, 1): 1})]
for i in range(1, 5):
    J.append(Xp*Fr(1, i) + (Yp*J[-1])*Fr(2*i - 1, 2*i))
base = Sq*((Fp*Fp)*(Fq*Fq))
tA = 2*ak[N+1]; Ab = sum(ak[:N+1]) + tA
tS = sk[N+1]*Fr(1, 2**N); tL = Fr(1, 2**N*(N + 1))


def lmul(p, q):
    out = [Fr(0)]*(len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): out[i+j] += a*b
    return out


xlo, xhi = {}, {}
for n in range(1, 5):
    row = [(-1)**i*comb(n, i)*comb(n+i, i) for i in range(n + 1)]
    sm = J[0]*Fr(row[0], 2)
    for i in range(1, n + 1): sm = sm + J[i]*(row[i]*Fr(2*i + 1, 2))
    br = Poly({(0, 0, 0): 2*(-1)**n}) + (Xp*sm)*(-2)
    prod = base*br
    coef = {}
    for (k, a, b), v in prod.d.items():
        coef[b] = coef.get(b, 0) + Fr(v*factorial(a)*2**(a+1), (2*k+3)**(a+1))
    coef = {b: c/prod.den for b, c in coef.items()}
    size('Section 6.6: exact coefficients of the integrated polynomial in log 2', *coef.values())
    size('Section 6.6: common denominator of the truncated product', prod.den)
    vlo = sum(min(c*LN2_LO**b, c*LN2_HI**b) for b, c in coef.items())
    vhi = sum(max(c*LN2_LO**b, c*LN2_HI**b) for b, c in coef.items())
    Pn = sum(abs(c)*Fr(2*i+1, 2) for i, c in enumerate(row))
    f5 = [5*LN2_HI, Fr(1)]; f52 = lmul(f5, f5)
    brb = [2 + 2*Pn*(LN2_HI + tL), 2*Pn]
    err = [Fr(0)]*6
    for tt in ([tS*Ab**4*c for c in lmul(f52, brb)],
               [2*Ab**3*tA*c for c in lmul(f52, brb)],
               [2*Ab**3*tA*c for c in lmul(lmul(f52, f5), brb)],
               [Ab**4*2*Pn*tL*c for c in f52]):
        for a, c in enumerate(tt): err[a] += c
    et = sum(c*factorial(a)/Fr(3, 2)**(a+1) for a, c in enumerate(err))
    nu2 = Fr(2*n+1, 2)**2
    xlo[n] = min(SQ2_LO*nu2*(vlo - et), SQ2_HI*nu2*(vlo - et))
    xhi[n] = max(SQ2_LO*nu2*(vhi + et), SQ2_HI*nu2*(vhi + et))
    value('pi xi_%d in [%s, %s], width' % (n, dec(xlo[n], 9), dec(xhi[n], 9)), xhi[n] - xlo[n], 3)
VAL = {1: F('-2.64'), 2: F('-3.11'), 3: F('-3.06'), 4: F('-2.92')}
half = Fr(1, 200)
check('pi xi_1..pi xi_4 enclosed with width < 1e-3, inside the rounding intervals of the '
      'printed values -2.64, -3.11, -3.06, -2.92 (correctly rounded to the digits shown)',
      all(xhi[n] - xlo[n] < Fr(1, 10**3) and VAL[n] - half < xlo[n] and xhi[n] < VAL[n] + half
          for n in VAL))
# consequences, from the PRINTED values: pi xi_n in [VAL - 1/200, VAL + 1/200]
plo = {n: VAL[n] - half for n in VAL}; phi = {n: VAL[n] + half for n in VAL}
d1lo = plo[1]/27 - Fr(27, 625)*phi[2]; d1hi = phi[1]/27 - Fr(27, 625)*plo[2]
d2lo = Fr(27, 625)*plo[2] - Fr(108, 2401)*phi[3]
d2hi = Fr(27, 625)*phi[2] - Fr(108, 2401)*plo[3]
value('omega_2 - omega_1 >= (from the printed values)', d1lo)
value('omega_2 - omega_1 <=', d1hi)
value('omega_3 - omega_2 >=', d2lo)
value('omega_3 - omega_2 <=', d2hi)
check('kappa_1 = (8/9)^2, kappa_2 = (24/25)^2, kappa_3 = (48/49)^2: '
      '(3/64) kappa_n = 1/27, 27/625, 108/2401',
      Fr(3, 64)*Fr(8, 9)**2 == Fr(1, 27) and Fr(3, 64)*Fr(24, 25)**2 == Fr(27, 625)
      and Fr(3, 64)*Fr(48, 49)**2 == Fr(108, 2401))
check('from the printed values: omega_2 - omega_1 in (1/30, 19/500), '
      'omega_3 - omega_2 in (1/400, 1/250)',
      Fr(1, 30) < d1lo and d1hi < Fr(19, 500) and Fr(1, 400) < d2lo and d2hi < Fr(1, 250))
check('nu_3 = 7/2, nu_4 = 9/2: 1 - 1/(2 nu^2) = 47/49, 79/81',
      1 - 1/(2*Fr(7, 2)**2) == Fr(47, 49) and 1 - 1/(2*Fr(9, 2)**2) == Fr(79, 81))
dJ = (Fr(79, 81)*plo[4] - Fr(47, 49)*phi[3])/PI_HI
value('xi~_4 - xi~_3 >= (from the printed values)', dJ)
check('from the printed values: xi~_4 - xi~_3 > 1/50; T_3 = -(1/2)(xi~_4 - xi~_3) + 2 I_3 '
      '< -1/100 + 2/500 < 0', dJ > Fr(1, 50) and -Fr(1, 100) + 2*I3 < 0)
size('Section 6.5-6.6 conclusions from printed values', d1lo, d1hi, d2lo, d2hi, dJ)

print('     [sizes] largest numerator/denominator length (decimal digits):')
for k, v in SIZES.items():
    print('       %-72s %d' % (k, v))
print('All %d checks passed in %.1f s.' % (NCHECK, time.time() - T0))
