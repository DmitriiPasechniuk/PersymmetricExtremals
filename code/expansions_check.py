#!/usr/bin/env python3
"""Exact check of every number printed in Appendix B of chebyshev2.tex
and in Section 6.3, along the path a reader follows by hand.

Exact rational arithmetic only (fractions.Fraction, Python standard library).
Real constants enter through the coarse rational enclosures that the printed
claims need: pi in (3.14, 3.15) by Machin's formula (alternating partial sums),
sqrt 2 in (1.41421, 1.41422) by integer square roots, exponentials by Taylor
sums with a geometric bound of the remainder, rounded outward to 4 significant
digits.  Every inequality between real numbers is decided with outward rounding.

  Part 1  the q-expansions to order q^2: each factor, each product term of
          C-hat, E-hat, P-hat and of the majorants C-bar, E-bar, both as the
          hand computation (products of printed truncations) and against the
          exact integer series (Appendix B.5, Table 2);
  Part 2  Appendix B.5 at q_0 = 1/72: the closed-form majorants of t, p,
          Th3^4, Th2^4, the printed bounds of C-bar, E-bar, P-bar at q_0, each
          from the printed bounds before it, then T_C, T_E, T_P and the bounds
          (eq:hat-bounds), (eq:hat-deriv);
  Part 3  the split point l_B and the chain on [l_B, oo) (main text);
  Part 4  the q-check side: Pi, r, r_1, (Th3^4 + Th4^4) Th2^8;
  Part 5  Omega > 0 on [u_B, oo);
  Part 6  I_3 < 1/500.
Lines marked 'sanity' compare with long exact series; they are not part of the
hand proof.  Run:  /usr/bin/python3 expansions_check.py   (exit status 0 = pass)
"""
import sys
from fractions import Fraction as Fr
from math import isqrt

NCHECK = 0


def check(name, cond):
    global NCHECK
    NCHECK += 1
    print(('OK   ' if cond else 'FAIL ') + name, flush=True)
    if not cond:
        sys.exit('FAILED: ' + name)


F = Fr                                         # exact decimal literal: F('0.0137')


def dec(x, n=10):
    return '%.*g' % (n, float(x))


# ----------------------------------------------------------------- enclosures
def rup(x, D=10**40):
    return Fr(-((-x.numerator*D)//x.denominator), D)


def rdn(x, D=10**40):
    return Fr((x.numerator*D)//x.denominator, D)


def atan_inv(m, n):                            # alternating partial sums of atan(1/m)
    s = Fr(0); lo = hi = None
    for k in range(n):
        s += Fr((-1)**k, (2*k + 1)*m**(2*k + 1))
        if k % 2 == 0: hi = s
        else: lo = s
    return lo, hi


a5, a239 = atan_inv(5, 6), atan_inv(239, 2)
PI_LO, PI_HI = rdn(16*a5[0] - 4*a239[1], 100), rup(16*a5[1] - 4*a239[0], 100)
check('pi in (3.14, 3.15)', PI_LO == F('3.14') and PI_HI == F('3.15'))
DIG = 4                                        # significant digits of the exponentials


def rsig(x, up):                               # round x > 0 outward to DIG significant digits
    e = len(str(x.numerator//x.denominator)) if x >= 1 else -len(str(x.denominator//x.numerator)) + 1
    Dd = Fr(10)**(DIG - e)
    return rup(x*Dd, 1)/Dd if up else rdn(x*Dd, 1)/Dd


def exp_bounds(x):
    """x >= 0 rational: e^x in [s, s + 2t], s = sum_{k<N} x^k/k!, t = x^N/N!,
    valid once x/(N+1) <= 1/2; rounded outward."""
    s, t, k = Fr(0), Fr(1), 0
    while k < 2*x + 2 or t > s/10**(DIG + 2):
        s += t; t = t*x/(k + 1); k += 1
    return rsig(s, False), rsig(s + 2*t, True)


def emx_hi(x): return rsig(1/exp_bounds(x)[0], True)   # e^{-x} <= emx_hi(x), x >= 0
def emx_lo(x): return rsig(1/exp_bounds(x)[1], False)


def sqrt_lo(x, D=10**5):
    r = Fr(isqrt(x.numerator*D*D//x.denominator), D)
    while r*r > x: r -= Fr(1, D)
    return r


def sqrt_hi(x, D=10**5):
    r = sqrt_lo(x, D) + Fr(1, D)
    while r*r < x: r += Fr(1, D)
    return r


SQ2_LO, SQ2_HI = sqrt_lo(Fr(2)), sqrt_hi(Fr(2))
check('sqrt 2 in (1.41421, 1.41422)', SQ2_LO == F('1.41421') and SQ2_HI == F('1.41422'))


# ====================================================================== Part 1
print('--- Part 1  q-expansions to order q^2')
D = 40                                         # degree of the exact (sanity) series


def mul(a, b, n=D):
    c = [0]*(n + 1)
    for i, x in enumerate(a[:n + 1]):
        if x:
            for j in range(n + 1 - i):
                if j < len(b) and b[j]: c[i + j] += x*b[j]
    return c


def add(*ss): return [sum(t) for t in zip(*ss)]
def sc(k, a): return [k*x for x in a]
def shift(a): return [0] + a[:-1]              # q * a
def delta(a): return [k*x for k, x in enumerate(a)]   # q d/dq


def pw(a, n, deg=D):
    r = [1] + [0]*deg
    for _ in range(n): r = mul(r, a, deg)
    return r


def lacunary(w, e, n0):
    c = [0]*(D + 1); n = n0
    while e(n) <= D: c[e(n)] += w(n); n += 1
    return c


ss = lacunary(lambda n: 1, lambda n: n*(n + 1), 0)                  # frak s
th3 = add([1] + [0]*D, lacunary(lambda n: 2, lambda n: n*n, 1))
th4 = add([1] + [0]*D, lacunary(lambda n: 2*(-1)**n, lambda n: n*n, 1))
th2_4 = sc(16, shift(pw(ss, 4)))                                    # Theta_2^4 = 16 q s^4
t_ = mul(pw(ss, 2), pw(th3, 2))
p_ = add(t_, sc(2, delta(t_)))
th3_4, th4_4 = pw(th3, 4), pw(th4, 4)
th3_8, th4_8 = pw(th3_4, 2), pw(th4_4, 2)
t2, t3, t4, t5 = pw(t_, 2), pw(t_, 3), pw(t_, 4), pw(t_, 5)
p2 = mul(p_, p_)
Cterms = [mul(mul(t3, add(th3_4, th2_4)), th4_8),
          sc(3, mul(p_, add(p2, sc(-1, mul(t2, th4_8))))),
          sc(-256, shift(mul(t4, p_)))]
Eterms = [sc(6, mul(t_, add(sc(3, p2), sc(-1, mul(t2, th4_8))))),
          sc(-512, shift(t5))]
Cbterms = [mul(mul(t3, add(th3_4, th2_4)), th3_8),
           sc(3, mul(p_, add(p2, mul(t2, th3_8)))),
           sc(256, shift(mul(t4, p_)))]
Ebterms = [sc(6, mul(t_, add(sc(3, p2), mul(t2, th3_8)))),
           sc(512, shift(t5))]
Chat, Ehat, Phat = add(*Cterms), add(*Eterms), mul(t2, p_)
Cbar, Ebar = add(*Cbterms), add(*Ebterms)

# The printed truncations (Appendix B, subsection 'Coefficients and majorants');
# 'delta t' is the unprinted step of p = t + 2 delta_q t.
PR = {
    's': [1, 0, 1], 'Th3': [1, 2, 0], 'Th4': [1, -2, 0], 'Th2^4': [0, 16, 0],
    't': [1, 4, 6], 'delta t': [0, 4, 12], 'p': [1, 12, 30],
    'Th3^4+Th2^4': [1, 24, 24],
    'Th4^8': [1, -16, 112], 'Th3^8': [1, 16, 112],
    't^2': [1, 8, 28], 't^3': [1, 12, 66], 'p^2': [1, 24, 204],
    'q t^4 p': [0, 1, 28], 'q t^5': [0, 1, 20],
    '(Th3^4+Th2^4)Th4^8': [1, 8, -248], 't^2 Th4^8': [1, -8, 12],
    'p^2 - t^2 Th4^8': [0, 32, 192], '3p^2 - t^2 Th4^8': [2, 80, 600],
    '(Th3^4+Th2^4)Th3^8': [1, 40, 520], 't^2 Th3^8': [1, 24, 268],
    'p^2 + t^2 Th3^8': [2, 48, 472], '3p^2 + t^2 Th3^8': [4, 96, 880],
    'C1': [1, 20, -86], 'C2': [0, 96, 1728], 'C3': [0, -256, -7168], 'C': [1, -140, -5526],
    'E1': [12, 528, 5592], 'E2': [0, -512, -10240], 'E': [12, 16, -4648],
    'P': [1, 20, 154],
    'Cb1': [1, 52, 1066], 'Cb2': [6, 216, 3324], 'Cb3': [0, 256, 7168], 'Cb': [7, 524, 11558],
    'Eb1': [24, 672, 7728], 'Eb2': [0, 512, 10240], 'Eb': [24, 1184, 17968],
}


def m2(a, b):                                  # product of truncations, mod q^3
    return [a[0]*b[0], a[0]*b[1] + a[1]*b[0], a[0]*b[2] + a[1]*b[1] + a[2]*b[0]]


def a2(*xs): return [sum(t) for t in zip(*xs)]
def s2(k, a): return [k*x for x in a]
def sh2(a): return [0, a[0], a[1]]             # q * a, mod q^3
def d2(a): return [0, a[1], 2*a[2]]            # delta_q


def tpow(a, n):                                # a^n mod q^3
    r = [1, 0, 0]
    for _ in range(n): r = m2(r, a)
    return r


# hand path: every printed line from printed lines above it
hand = {
    't': m2(tpow(PR['s'], 2), tpow(PR['Th3'], 2)),             # t = s^2 Th3^2
    'delta t': d2(PR['t']),
    'p': a2(PR['t'], s2(2, PR['delta t'])),
    'Th3^4+Th2^4': a2(tpow(PR['Th3'], 4), PR['Th2^4']),
    'Th4^8': tpow(PR['Th4'], 8),
    'Th3^8': tpow(PR['Th3'], 8),
    't^2': m2(PR['t'], PR['t']), 't^3': m2(PR['t^2'], PR['t']),
    'p^2': m2(PR['p'], PR['p']),
    'q t^4 p': sh2(m2(m2(PR['t^2'], PR['t^2']), PR['p'])),
    'q t^5': sh2(m2(m2(PR['t^3'], PR['t^2']), [1, 0, 0])),
    '(Th3^4+Th2^4)Th4^8': m2(PR['Th3^4+Th2^4'], PR['Th4^8']),
    't^2 Th4^8': m2(PR['t^2'], PR['Th4^8']),
    'p^2 - t^2 Th4^8': a2(PR['p^2'], s2(-1, PR['t^2 Th4^8'])),
    '3p^2 - t^2 Th4^8': a2(s2(3, PR['p^2']), s2(-1, PR['t^2 Th4^8'])),
    '(Th3^4+Th2^4)Th3^8': m2(PR['Th3^4+Th2^4'], PR['Th3^8']),
    't^2 Th3^8': m2(PR['t^2'], PR['Th3^8']),
    'p^2 + t^2 Th3^8': a2(PR['p^2'], PR['t^2 Th3^8']),
    '3p^2 + t^2 Th3^8': a2(s2(3, PR['p^2']), PR['t^2 Th3^8']),
    'C1': m2(PR['t^3'], PR['(Th3^4+Th2^4)Th4^8']),
    'C2': s2(3, m2(PR['p'], PR['p^2 - t^2 Th4^8'])),
    'C3': s2(-256, PR['q t^4 p']),
    'C': a2(PR['C1'], PR['C2'], PR['C3']),
    'E1': s2(6, m2(PR['t'], PR['3p^2 - t^2 Th4^8'])),
    'E2': s2(-512, PR['q t^5']),
    'E': a2(PR['E1'], PR['E2']),
    'P': m2(PR['t^2'], PR['p']),
    'Cb1': m2(PR['t^3'], PR['(Th3^4+Th2^4)Th3^8']),
    'Cb2': s2(3, m2(PR['p'], PR['p^2 + t^2 Th3^8'])),
    'Cb3': s2(256, PR['q t^4 p']),
    'Cb': a2(PR['Cb1'], PR['Cb2'], PR['Cb3']),
    'Eb1': s2(6, m2(PR['t'], PR['3p^2 + t^2 Th3^8'])),
    'Eb2': s2(512, PR['q t^5']),
    'Eb': a2(PR['Eb1'], PR['Eb2']),
}
# 's', 'Th3', 'Th4', 'Th2^4' are read off the definitions
exact = {
    's': ss, 'Th3': th3, 'Th4': th4, 'Th2^4': th2_4, 't': t_,
    'delta t': delta(t_), 'p': p_,
    'Th3^4+Th2^4': add(th3_4, th2_4), 'Th4^8': th4_8, 'Th3^8': th3_8,
    't^2': t2, 't^3': t3, 'p^2': p2, 'q t^4 p': shift(mul(t4, p_)), 'q t^5': shift(t5),
    '(Th3^4+Th2^4)Th4^8': mul(add(th3_4, th2_4), th4_8), 't^2 Th4^8': mul(t2, th4_8),
    'p^2 - t^2 Th4^8': add(p2, sc(-1, mul(t2, th4_8))),
    '3p^2 - t^2 Th4^8': add(sc(3, p2), sc(-1, mul(t2, th4_8))),
    '(Th3^4+Th2^4)Th3^8': mul(add(th3_4, th2_4), th3_8), 't^2 Th3^8': mul(t2, th3_8),
    'p^2 + t^2 Th3^8': add(p2, mul(t2, th3_8)),
    '3p^2 + t^2 Th3^8': add(sc(3, p2), mul(t2, th3_8)),
    'C1': Cterms[0], 'C2': Cterms[1], 'C3': Cterms[2], 'C': Chat,
    'E1': Eterms[0], 'E2': Eterms[1], 'E': Ehat, 'P': Phat,
    'Cb1': Cbterms[0], 'Cb2': Cbterms[1], 'Cb3': Cbterms[2], 'Cb': Cbar,
    'Eb1': Ebterms[0], 'Eb2': Ebterms[1], 'Eb': Ebar,
}
for k in PR:
    if k in hand:
        check('hand: %-20s = %s  (from the printed lines above it)' % (k, PR[k]),
              hand[k] == PR[k])
check('the printed truncations agree with the exact integer series (%d items)' % len(PR),
      all(exact[k][:3] == PR[k] for k in PR))
check('sanity: s, Th3, t, p, Th2^4/q, P-hat have nonnegative coefficients and '
      '|C-hat_k| <= C-bar_k, |E-hat_k| <= E-bar_k for k <= %d' % D,
      all(min(f) >= 0 for f in (ss, th3, t_, p_, th2_4, Phat))
      and all(abs(Chat[k]) <= Cbar[k] and abs(Ehat[k]) <= Ebar[k] for k in range(D + 1))
      and all(abs(th4_8[k]) == th3_8[k] for k in range(D + 1)))

# ====================================================================== Part 2
print('--- Part 2  Appendix B.5: values at q_0 = 1/72')
q0 = Fr(1, 72)
check('coefficientwise s <= 1/(1-q^2) and Th3 <= (1+q)/(1-q): the exponents n(n+1) are distinct '
      'even numbers, the exponents n^2 distinct positive integers',
      len({n*(n + 1) for n in range(60)}) == 60 and all(n*(n + 1) % 2 == 0 for n in range(60)))
check('hence t = s^2 Th3^2 <= (1-q^2)^-2 (1+q)^2 (1-q)^-2 = (1-q)^-4, '
      'delta_q (1-q)^-4 = 4q(1-q)^-5, p = t + 2 delta_q t <= (1-q)^-4 + 8q(1-q)^-5 = (1+7q)(1-q)^-5 '
      '[identities at 7 rational points]',
      all((1 - x**2)**-2*(1 + x)**2*(1 - x)**-2 == (1 - x)**-4
          and (1 - x)**-4 + 8*x*(1 - x)**-5 == (1 + 7*x)*(1 - x)**-5
          for x in (Fr(1, 72), Fr(1, 3), Fr(2, 5), Fr(1, 7), Fr(3, 11), Fr(1, 2), Fr(5, 9))))
# closed forms at q0, as a reader evaluates them
tB = (1 - q0)**-4
pB = (1 + 7*q0)*(1 - q0)**-5
th34B = ((1 + q0)/(1 - q0))**4
th24B = 16*q0*(1 - q0**2)**-4
th38B = th34B**2
Cb = tB**3*(th34B + th24B)*th38B + 3*pB*(pB**2 + tB**2*th38B) + 256*q0*tB**4*pB
Eb = 6*tB*(3*pB**2 + tB**2*th38B) + 512*q0*tB**5
Pb = tB**2*pB
check('C-bar(q0) <= t^3(Th3^4 + Th2^4)Th3^8 + 3p(p^2 + t^2 Th3^8) + 256 q0 t^4 p < 17.1  [%s]' % dec(Cb, 8),
      Cb < F('17.1'))
check('E-bar(q0) <= 6t(3p^2 + t^2 Th3^8) + 512 q0 t^5 < 44.7  [%s]' % dec(Eb, 8), Eb < F('44.7'))
check('P-bar(q0) <= t^2 p < 1.32  [%s]' % dec(Pb, 8), Pb < F('1.32'))
TC = F('17.1') - 7 - 524*q0 - 11558*q0**2
TE = F('44.7') - 24 - 1184*q0 - 17968*q0**2
TP = F('1.32') - 1 - 20*q0 - 154*q0**2
check('T_C < 3/5, T_E < 4/5, T_P < 1/50 (from the printed bounds)  [%s %s %s]'
      % (dec(TC, 6), dec(TE, 6), dec(TP, 6)),
      TC < Fr(3, 5) and TE < Fr(4, 5) and TP < Fr(1, 50))
TC, TE, TP = Fr(3, 5), Fr(4, 5), Fr(1, 50)
check('(eq:hat-bounds) C: T_C/q0^2 = (3/5) 5184 < 5526  [%s]' % dec(TC/q0**2, 7), TC/q0**2 < 5526)
check('(eq:hat-bounds) E: 4648 q0 + T_E/q0 < 136, so E >= 12 + 16q - 136q = 12 - 120q  [%s]'
      % dec(4648*q0 + TE/q0, 7), 4648*q0 + TE/q0 < 136)
check('(eq:hat-bounds) P: 154 q0 + T_P/q0 < 5, so P <= 1 + 25q  [%s]' % dec(154*q0 + TP/q0, 7),
      154*q0 + TP/q0 < 5)
check('(eq:hat-deriv): k (q/q0)^{k-1} <= k 2^{1-k} <= 1 for 0 < q <= q0/2',
      all(Fr(k, 2**(k - 1)) <= 1 for k in range(1, 200)))
BC, BE, BP = (F('17.1') - 7)/q0, (F('44.7') - 24)/q0, (F('1.32') - 1)/q0
check('(eq:hat-deriv): (C-bar(q0) - 7)/q0, (E-bar(q0) - 24)/q0, (P-bar(q0) - 1)/q0 < 1600'
      '  [%s %s %s]' % (dec(BC, 6), dec(BE, 6), dec(BP, 5)), max(BC, BE, BP) < 1600)


def ev(f, x): return sum(c*x**k for k, c in enumerate(f))


check('sanity: degree-%d truncations obey (eq:hat-bounds) at q0 and (eq:hat-deriv) at q0/2' % D,
      ev(Chat, q0) <= 1 - 140*q0 and ev(Ehat, q0) >= 12 - 120*q0 and ev(Phat, q0) <= 1 + 25*q0
      and all(abs(ev(f, q0/2) - f[0]) <= 1600*q0/2 and abs(ev(delta(f), q0/2)) <= 1600*q0/2
              for f in (Chat, Ehat, Phat)))
check('sanity: exact majorant values at q0 (degree %d) lie below the printed bounds' % D,
      ev(Cbar, q0) < F('17.1') and ev(Ebar, q0) < F('44.7') and ev(Phat, q0) < F('1.32'))

# ====================================================================== Part 3
print('--- Part 3  split point and the chain on [l_B, oo) (main text)')
LB_LO = 1 + sqrt_lo(1 + PI_LO**2, 10**4)
check('l_B = 1 + sqrt(1 + pi^2) > 4.29; e^{-4.29} < 1/72 = q0',
      LB_LO > F('4.29') and emx_hi(F('4.29')) < q0)
check("pi^2/l_B = l_B - 2 > 2.29; e^{-2.29} < 0.102; y < 0.102^2 = 0.010404 < 1/96",
      LB_LO - 2 > F('2.29') and emx_hi(F('2.29')) < F('0.102')
      and F('0.102')**2 == F('0.010404') and F('0.010404') < Fr(1, 96))
check('s_B = pi/l_B > 1/sqrt 2: pi/l_B > 1/sqrt 2 iff pi^2 > 2 l_B iff pi^2 - 2 > 2 sqrt(1 + pi^2) '
      'iff pi^4 > 8 pi^2 iff pi^2 > 8', PI_LO**2 > 8)
check('Psi_0(l_B) = 24 - 10 l_B < 0; Psi-hat - Psi_0 <= q(-280l + 120l + 600) = 40q(15 - 4l) < 0 '
      'for l >= l_B > 15/4', 24 - 10*LB_LO < 0 and LB_LO > Fr(15, 4))
check('l_* = 6 + sqrt(12 + pi^2) > 21/2 (pi^2 > 33/4); q <= e^{-21/2} < q0/2',
      PI_LO**2 > Fr(33, 4) and emx_hi(Fr(21, 2)) < q0/2)
check('at l = 21/2: 2l - 12 - 1600 e^{-l}(l^2 + 3l + 25) = 9 - 266800 e^{-21/2} > 1  [%s]'
      % dec(9 - 266800*emx_hi(Fr(21, 2)), 6),
      1600*(Fr(21, 2)**2 + 3*Fr(21, 2) + 25) == 266800
      and 9 - 266800*emx_hi(Fr(21, 2)) > 1)

# ====================================================================== Part 4
print('--- Part 4  the q-check side')
qc, y = F('0.102'), Fr(1, 96)
check('Th4(y) = 1 - 2y + 2y^4 - ... and -delta Th4(y) = 2y - 8y^4 + ... alternate with '
      'decreasing terms: 2y < 1 and (n+1)^2 y^{2n+1}/n^2 <= 4y^3 < 1', 2*y < 1 and 4*y**3 < 1)
check('(1 - 2y)^2 = (47/48)^2 > 19/20', (1 - 2*y)**2 == Fr(47, 48)**2 and (1 - 2*y)**2 > Fr(19, 20))
check('0 < r = 16 Th4(y)(-delta_y Th4(y)) <= 32y (2y - 8y^4 > 0)', 2*y - 8*y**4 > 0)
check('(1 - y)^-8 = (96/95)^8 < 9/8, so -r_1 <= 64 y (1 - y)^-8 < 72 y  [%s]' % dec((1 - y)**-8, 7),
      (1 - y)**-8 < Fr(9, 8) and 64*Fr(9, 8) == 72)
check('-r_1 >= 64y((1 - 2y)^4 - 4y) > 0', (1 - 2*y)**4 > 4*y)
v = 2*(1 - 2*qc + 2*qc**4)**4 + 16*qc*(1 - qc**2)**-4
check('2(1 - 2qc + 2qc^4)^4 + 16 qc (1 - qc^2)^-4 < 13/5 at qc = 0.102  [%s]' % dec(v, 7), v < Fr(13, 5))
check('(Th3^4 + Th4^4) Th2^8 <= (13/5) 256 (9/8) y = (3744/5) y < 750 y',
      Fr(13, 5)*256*Fr(9, 8) == Fr(3744, 5) and Fr(3744, 5) < 750)

# ====================================================================== Part 5
print('--- Part 5  Omega > 0 on [u_B, oo)')
check('s_o = (1 + sqrt(1 + 2 pi^2))/(2 pi) > 7/8 iff pi < 56/17; 7/8 > 1/(2 pi)',
      PI_HI < Fr(56, 17) and 2*PI_LO*Fr(7, 8) > 1)
check('h(7/8) = (7/(4 pi)) e^{-7 pi/4} < 1/400  [%s]'
      % dec(Fr(7, 4)/PI_LO*emx_hi(Fr(7, 4)*PI_LO), 6),
      Fr(7, 4)/PI_LO*emx_hi(Fr(7, 4)*PI_LO) < Fr(1, 400))
check('48 (19/20)^3/pi^3 > 13/10  [%s]' % dec(48*Fr(19, 20)**3/PI_HI**3, 6),
      48*Fr(19, 20)**3/PI_HI**3 > Fr(13, 10))
check('3 * 32 * 72 = 6912, 6912 e^{-4 pi} < 1/40  [%s]' % dec(6912*emx_hi(4*PI_LO), 6),
      3*32*72 == 6912 and 6912*emx_hi(4*PI_LO) < Fr(1, 40))
check('(6/pi) * 72 * (1/400) = 27/(25 pi) < 7/20  [%s]' % dec(Fr(27, 25)/PI_LO, 6),
      Fr(6*72, 400) == Fr(27, 25) and Fr(27, 25)/PI_LO < Fr(7, 20))
check('(750/4)(1/96)(1/(2 sqrt 2)) = 125/(128 sqrt 2) < 7/10  [%s]' % dec(Fr(125, 128)/SQ2_LO, 6),
      Fr(750, 4*96*2) == Fr(125, 128) and Fr(125, 128)/SQ2_LO < Fr(7, 10))
check('13/10 - 1/40 - 7/20 - 7/10 = 9/40 > 0',
      Fr(13, 10) - Fr(1, 40) - Fr(7, 20) - Fr(7, 10) == Fr(9, 40))

# ====================================================================== Part 6
print('--- Part 6  I_3')
check('int_0^oo cosh^-8(tau/2) d tau = 2 * (6*4*2)/(7*5*3) = 32/35; (1/16)(32/35) = 2/35; '
      '(2/35)^2 = 4/1225', Fr(2*6*4*2, 7*5*3) == Fr(32, 35) and Fr(32, 35*16) == Fr(2, 35)
      and Fr(2, 35)**2 == Fr(4, 1225))
check('(1 - y)^-28 (1 - 2y)^-20 = (96/95)^28 (48/47)^20 < 5/2  [%s]' % dec((1 - y)**-28*(1 - 2*y)**-20, 6),
      (1 - y)**-28*(1 - 2*y)**-20 < Fr(5, 2))
check('(640/19) * 2.29 * e^{-4.58} < 1  [%s]' % dec(Fr(640, 19)*F('2.29')*emx_hi(F('4.58')), 6),
      Fr(640, 19)*F('2.29')*emx_hi(F('4.58')) < 1)
check('16^7 * (5/2) * 5 < 900 * 1225 * 32 * pi^4', 16**7*Fr(5, 2)*5 < 900*1225*32*PI_LO**4)
check('t^3 <= 8 e^{3(t-2)/2} for t >= 2 (log(t/2) <= t/2 - 1); '
      'int_2^oo e^{-7t + 3(t-2)/2} dt = e^{-14}/(11/2)  [spot check]',
      all(F(t)**3 <= 8*exp_bounds(Fr(3, 2)*(F(t) - 2))[0] for t in ('2', '2.5', '3', '4', '6', '10')))
check('I_3 <= 900 * (16/11) e^{-14} = (14400/11) e^{-14} < 1/500  [%s]'
      % dec(Fr(14400, 11)*emx_hi(Fr(14)), 6), Fr(14400, 11)*emx_hi(Fr(14)) < Fr(1, 500))

print()
print('All %d checks passed.' % NCHECK)
