#!/usr/bin/env python3
"""Step-by-step SymPy check of Appendix B of chebyshev2.tex ('Algebra and expansions
of Section 6.3') and of the formulas of Section 6.3 that it feeds.

Each check is one displayed or inline step of the appendix, tagged by the identity
it serves:
  [1] (6.1), the zero-mode equation            B.1, first paragraph (inline steps)
  [2] V a_1 = V a_2 = 0 (Appell's equation)     B.1, display (B.1)
  [3] Omega = -(3/4)(a_1'(a_2'-a_1'))' - cosh u sinh^-3 u R      B.1
  [4] the first integral (B.2)                  B.1
  [5] (eq:psi-u), the u-form of -4 pi^2 a_1 Psi  B.3, (B.4)-(B.6)
  [6] (eq:phi-hat), the q-form of Psi-hat        B.3, first and last paragraphs
  [7] the display (B.7) for Pi^3 a_2 Omega       B.4
  [nome]   nome values, Wronskian, chain rule, the forms of R: B.2, display (B.3)
  [main]   the algebra in the 'One zero' paragraph of Section 6.3
  [bounds], [I3]  the algebra in the proofs of Omega > 0 and of (6.8) (B.4, B.5)
A step is checked in the smallest model that contains exactly the rules the text
names for it:
  * a step 'by the chain rule with l' = -2/a_1' is checked in a differential
    field where a_1, a_1', a_1'', l are independent symbols and the only rule
    is D l = -2/a_1;
  * a step 'by the first integral' substitutes 2 a_1 a_1'' = a_1'^2 - Th4^8;
  * an algebraic regrouping is checked with all its letters independent.
So the chain is certified link by link, and a reader who redoes one link by
hand checks the same statement that this script checks.  Lines tagged
[cross-check] verify a whole identity at once in the full model of Section 6.1
(psi_1, psi_1', psi_2, psi_2', sinh u, cosh u independent; psi'' from (6.1);
the Wronskian -2/pi imposed), as cas_certificate.py does; they are not links.

Python 3.9+ and SymPy (tested with SymPy 1.14).  Run:
    /usr/bin/python3 derivation_check.py        (exit status 0 = all checks pass)
"""
import sys
import sympy as sp

NCHECK = 0
FAILED = []


TAGS = {}


def check(name, cond):
    global NCHECK
    NCHECK += 1
    tag = name[1:name.index(']')] if name.startswith('[') else '?'
    TAGS[tag] = TAGS.get(tag, 0) + 1
    print(('OK   ' if cond else 'FAIL ') + name, flush=True)
    if not cond:
        FAILED.append(name)


def zero(e):
    """Exact zero test for a rational function (sympy.cancel decides it)."""
    return sp.cancel(sp.together(sp.expand(e))) == 0


def derivation(rules):
    """The derivation D with D v = rules[v] on the listed symbols."""
    def D(f):
        return sp.together(sum(sp.diff(f, v)*dv for v, dv in rules.items()))
    return D


pi = sp.Symbol('pi', positive=True)
half, quarter = sp.Rational(1, 2), sp.Rational(1, 4)

# =========================================================================== B.1
print('--- B.1  Equations in u')
# ---- The zero-mode equation (6.1) --------------------------------------------
# delta_m = m d/dm.  Symbols G0, G1, G2 = G, dG/dm, d^2G/dm^2 (independent).
m, G0, G1, G2, G3 = sp.symbols('m G0 G1 G2 G3')
Dm = derivation({m: 1, G0: G1, G1: G2, G2: G3})
dm = lambda f: sp.expand(m*Dm(f))                      # delta_m
hyp = m*(1 - m)*G2 + (1 - 2*m)*G1 - G0/4               # hypergeometric operator
dmG, dm2G = dm(G0), dm(dm(G0))
check('[1] B.1 zero-mode, step 1: m * [m(1-m)G\'\' + (1-2m)G\' - G/4] '
      '= delta_m^2 G - m (delta_m + 1/2)^2 G',
      zero(m*hyp - (dm2G - m*(dm2G + dmG + G0/4))))
# m^(1/4) = r: m = r^4, dr/dm = 1/(4 r^3)
r, H0, H1, H2 = sp.symbols('r H0 H1 H2', positive=True)  # H(m), H', H''
Dr = derivation({r: 1/(4*r**3), H0: H1, H1: H2})
dr = lambda f: sp.expand(r**4*Dr(f))                   # delta_m in the variable r
check('[1] B.1 zero-mode, step 2: delta_m(m^(1/4) G) = m^(1/4)(delta_m + 1/4) G',
      zero(dr(r*H0) - r*(dr(H0) + H0/4)))
psi_r = r*H0                                           # psi / sqrt2
dpsi, d2psi = dr(psi_r), dr(dr(psi_r))
check('[1] B.1 zero-mode, step 3: m^(1/4) delta_m^2 G = (delta_m - 1/4)^2 psi and '
      'm^(1/4)(delta_m + 1/2)^2 G = (delta_m + 1/4)^2 psi  (psi = m^(1/4) G)',
      zero(r*dr(dr(H0)) - (d2psi - dpsi/2 + psi_r/16))
      and zero(r*(dr(dr(H0)) + dr(H0) + H0/4) - (d2psi + dpsi/2 + psi_r/16)))
y0, y1, y2 = sp.symbols('y0 y1 y2')                    # psi, delta psi, delta^2 psi
check('[1] B.1 zero-mode, step 4: (delta-1/4)^2 psi - m(delta+1/4)^2 psi '
      '= (1-m)(delta^2 + 1/16) psi - (1/2)(1+m) delta psi',
      zero((y2 - y1/2 + y0/16) - m*(y2 + y1/2 + y0/16)
           - ((1 - m)*(y2 + y0/16) - half*(1 + m)*y1)))
u = sp.Symbol('u', positive=True)
tq = sp.tanh(u/2)                                      # sqrt m
mq = tq**2


def zero_hyp(e):
    return sp.simplify(sp.expand(e.rewrite(sp.exp))) == 0


check('[1] B.1 zero-mode, step 5: sqrt m = tanh(u/2) gives (sqrt m)\' = (1-m)/2, '
      'sinh u = 2 sqrt m/(1-m), cosh u = (1+m)/(1-m)',
      zero_hyp(sp.diff(tq, u) - (1 - mq)/2)
      and zero_hyp(sp.sinh(u) - 2*tq/(1 - mq)) and zero_hyp(sp.cosh(u) - (1 + mq)/(1 - mq)))
t_ = sp.Symbol('t', positive=True)                     # t = sqrt m
check('[1] B.1 zero-mode, step 6: m\' = 2 sqrt m (sqrt m)\' = 2 m/sinh u, '
      'so delta_m = m/m\' d/du = (1/2) sinh u d/du',
      zero(2*t_*(1 - t_**2)/2 - 2*t_**2/(2*t_/(1 - t_**2)))
      and zero(t_**2/(2*t_*(1 - t_**2)/2) - (2*t_/(1 - t_**2))/2))
S, C = sp.symbols('S C', positive=True)                # sinh u, cosh u
p0_, p1_, p2_ = sp.symbols('psi0 psi1 psi2')           # psi, psi', psi''
Du1 = derivation({S: C, C: S, p0_: p1_, p1_: p2_})
th = lambda f: sp.expand(S/2*Du1(f))                   # delta_m = (1/2) sinh u d/du
check('[1] B.1 zero-mode, step 7: delta_m^2 = (1/4) sinh^2 u d^2/du^2 '
      '+ (1/4) sinh u cosh u d/du (applied to psi)',
      zero(th(th(p0_)) - (S**2*p2_/4 + S*C*p1_/4)))
check('[1] B.1 zero-mode, step 8: step 4 divided by 1-m, with (1+m)/(1-m) = cosh u: '
      '(delta^2 + 1/16) psi - (cosh u/2) delta psi = (1/4) sinh^2 u psi\'\' + psi/16',
      zero(th(th(p0_)) + p0_/16 - C/2*th(p0_) - (S**2*p2_/4 + p0_/16)))
# [cross-check] direct substitution, as in cas_certificate.py Part 0
rr, g0, g1 = sp.symbols('rr g0 g1', positive=True)
sm = rr**4
g2 = (g0/4 - (1 - 2*sm)*g1)/(sm*(1 - sm))
du0 = lambda f: (1 - rr**4)/(4*rr)*(sp.diff(f, rr) + (sp.diff(f, g0)*g1
                                                     + sp.diff(f, g1)*g2)*sp.diff(sm, rr))
psi_d = sp.sqrt(2)*rr*g0
check('[cross-check] psi = sqrt2 m^(1/4) G, G hypergeometric, solves psi\'\' = '
      '-psi/(4 sinh^2 u) (6.1)',
      zero(du0(du0(psi_d)) + psi_d/(4*(2*rr**2/(1 - rr**4))**2)))

# ---- Appell's equation --------------------------------------------------------
Y1, Y1p, Y2, Y2p, Q, Q1, Q2 = sp.symbols('Y1 Y1p Y2 Y2p Q Q1 Q2')
DA = derivation({Y1: Y1p, Y1p: Q*Y1, Y2: Y2p, Y2p: Q*Y2, Q: Q1, Q1: Q2})
P = Y1*Y2
P1, P2, P3 = DA(P), DA(DA(P)), DA(DA(DA(P)))
check('[2] B.1 Appell, step 1: w\'\' = 2gw + 2 y1\' y2\'', zero(P2 - (2*Q*P + 2*Y1p*Y2p)))
check('[2] B.1 Appell, step 2: w\'\'\' = 2g\'w + 2gw\' + 2g(y1 y2\' + y1\' y2)',
      zero(P3 - (2*Q1*P + 2*Q*P1 + 2*Q*(Y1*Y2p + Y1p*Y2))))
check('[2] B.1 Appell (eq:appell): w\'\'\' - 4gw\' - 2g\'w = 0', zero(P3 - 4*Q*P1 - 2*Q1*P))
Pq, Pq1, Pq3, nu = sp.symbols('Pq Pq1 Pq3 nu')
Dsc = derivation({S: C, C: S})
for name, Qv, extra in [('g = -1/(4 sinh^2 u): -4g = sinh^-2 u, -2g\' = -cosh u sinh^-3 u, '
                         'so the left side of (eq:appell) is V w', -1/(4*S**2), 0),
                        ('g = nu^2 - 1/(4 sinh^2 u): left side of (eq:appell) = '
                         'V w - 4 nu^2 w\'', nu**2 - 1/(4*S**2), -4*nu**2*Pq1)]:
    VP = Pq3 + Pq1/S**2 - C/S**3*Pq
    check('[2] B.1 Appell, ' + name,
          zero((Pq3 - 4*Qv*Pq1 - 2*Dsc(Qv)*Pq) - (VP + extra)))

# ---- The formula for Omega -----------------------------------------------------
f0, f1, f2, f3, h0, h1, h2, h3 = sp.symbols('f0 f1 f2 f3 h0 h1 h2 h3')
V = lambda F0, F1, F3: F3 + F1/S**2 - C/S**3*F0        # V from values of F, F', F'''
fg = [f0*h0, f1*h0 + f0*h1, f2*h0 + 2*f1*h1 + f0*h2,
      f3*h0 + 3*f2*h1 + 3*f1*h2 + f0*h3]               # (fg)^(k) by Leibniz
check('[3] B.1 Omega, step 1 (Leibniz): V(fh) = h Vf + f Vh + 3(f\'h\')\' + cosh u sinh^-3 u fh',
      zero(V(fg[0], fg[1], fg[3]) - h0*V(f0, f1, f3) - f0*V(h0, h1, h3)
           - 3*(f2*h1 + f1*h2) - C/S**3*f0*h0))
# f = a1, g = (a2 - a1)/4 with V f = V g = 0: f''' = -f'/S^2 + C f/S^3, same for g
f3v = -f1/S**2 + C*f0/S**3
h3v = -h1/S**2 + C*h0/S**3
VR = V(fg[0], fg[1], fg[3].subs({f3: f3v, h3: h3v}))
check('[3] B.1 Omega, step 2: f = a1, h = (a2-a1)/4, Vf = Vh = 0 give '
      'Omega = -V R = -(3/4)(a1\'(a2\'-a1\'))\' - cosh u sinh^-3 u R  (since 4 f\'h\' = X = a1\'(a2\'-a1\'))',
      zero(VR - (3*(f2*h1 + f1*h2) + C/S**3*f0*h0)))

# ---- First integrals -------------------------------------------------------------
ps, psp = sp.symbols('ps psp')
DF = derivation({ps: psp, psp: -ps/(4*S**2), S: C, C: S})
a = ps**2
check('[4] B.1 first integral, step 1: w = a = psi^2 (y1 = y2 = psi, g = -1/(4 sinh^2 u)): '
      'a\' = 2 psi psi\', a\'\' = 2 g w + 2 psi\'^2 = 2 psi\'^2 - a/(2 sinh^2 u)',
      zero(DF(a) - 2*ps*psp) and zero(DF(DF(a)) - (2*psp**2 - a/(2*S**2)))
      and zero(DF(DF(a)) - (2*(-1/(4*S**2))*a + 2*psp*psp)))
check('[4] B.1 first integral (eq:first-integral): 2 a a\'\' = a\'^2 - a^2/sinh^2 u',
      zero(2*a*DF(DF(a)) - DF(a)**2 + a**2/S**2))

# ---- [cross-check] the full model of Section 6.1 -----------------------------------
Pp, Pp1, Qq, Qq1 = sp.symbols('Pp Pp1 Qq Qq1', positive=True)
DT = derivation({Pp: Pp1, Pp1: -Pp/(4*S**2), Qq: Qq1, Qq1: -Qq/(4*S**2), S: C, C: S})
sig = lambda f: f.subs(Qq1, (Pp1*Qq - 2/pi)/Pp)        # Wronskian psi1 psi2' - psi1' psi2 = -2/pi
VV = lambda f: DT(DT(DT(f))) + DT(f)/S**2 - C*f/S**3
A1f, A2f = Pp**2, Qq**2
Rf = (A1f*A2f - A1f**2)/4
Omf = -VV(Rf)
Psif = Omf + 2*DT(Rf)
Xf = DT(A1f)*(DT(A2f) - DT(A1f))
check('[cross-check] V a1 = V(psi1 psi2) = V a2 = 0 and Omega = -(3/4) X\' - cosh sinh^-3 R '
      'in the full model', all(zero(VV(g)) for g in (A1f, Pp*Qq, A2f))
      and zero(Omf - (-sp.Rational(3, 4)*DT(Xf) - C/S**3*Rf)))

# =========================================================================== B.2
print('--- B.2  Nome coordinates')
T2, T4 = sp.symbols('T2 T4', positive=True)            # Theta_2^2, Theta_4^2 (one argument)
T3 = sp.sqrt(T2**2 + T4**2)                            # Theta_3^2, by (20.7.5)
# argument q: sqrt m = T2/T3, F(m) = T3 (20.9.1-2); then 1 - m = T4^2/T3^2 by (20.7.5)
sq_m = T2/T3
mm = sq_m**2
check('[nome] B.2: (20.7.5) gives sqrt(1-m) = Theta_4^2/Theta_3^2', zero(sp.sqrt(1 - mm) - T4/T3)
      or zero((1 - mm) - (T4/T3)**2))
a1n = 2*sq_m*T3**2
sh_q, ch_q = 2*sq_m/(1 - mm), (1 + mm)/(1 - mm)
check('[nome] B.2 (eq:B-nome), first line (argument q): a1 = 2 sqrt m F(m)^2 = 2 Th2^2 Th3^2, '
      'a1/sinh u = Th4^4, a1 cosh u/sinh u = Th3^4 + Th2^4',
      zero(a1n - 2*T2*T3) and zero(a1n/sh_q - T4**2) and zero(a1n*ch_q/sh_q - (T3**2 + T2**2)))
xq, ss_ = sp.symbols('x s', positive=True)             # x = q^(1/2), s = frak s
check('[nome] B.2: Th2^2 = 4 q^(1/2) s^2 gives a1 = 8 q^(1/2) t, t = s^2 Th3^2',
      zero(2*(4*xq*ss_**2)*T3 - 8*xq*(ss_**2*T3)))
check('[nome] B.3 uses of the first line: a1^2/sinh^2 u = (a1/sinh u)^2 = Th4^8, '
      'a1^3 cosh u/sinh^3 u = (a1/sinh u)^2 (a1 cosh u/sinh u) = (Th3^4 + Th2^4) Th4^8',
      zero(a1n**2/sh_q**2 - T4**4) and zero(a1n**3*ch_q/sh_q**3 - (T3**2 + T2**2)*T4**4))
# argument qc: sqrt(1-m) = T2/T3, F(1-m) = T3, sqrt m = T4/T3
sq_m = T4/T3
mm = sq_m**2
check('[nome] B.2 (argument qc): sqrt(1-m) = Th2^2/Th3^2 gives sqrt m = Th4^2/Th3^2',
      zero((1 - mm) - (T2/T3)**2))
a2n = 2*sq_m*T3**2
sh_c, ch_c = 2*sq_m/(1 - mm), (1 + mm)/(1 - mm)
check('[nome] B.2 (eq:B-nome), second line (argument qc): a2 = 2 sqrt m F(1-m)^2 = 2 Th3^2 Th4^2 '
      '= 2 Pi^2, a2/sinh u = Th2^4, a2 cosh u/sinh u = Th3^4 + Th4^4',
      zero(a2n - 2*T3*T4) and zero(a2n/sh_c - T2**2) and zero(a2n*ch_c/sh_c - (T3**2 + T4**2)))
check('[nome] B.4 uses of the second line: a2^2/sinh^2 u = Th2^8, '
      'a2^3 cosh u/sinh^3 u = (Th3^4 + Th4^4) Th2^8',
      zero(a2n**2/sh_c**2 - T2**4) and zero(a2n**3*ch_c/sh_c**3 - (T3**2 + T4**2)*T2**4))
# Wronskian
ell_f, sh_f = pi*Qq/Pp, Pp/Qq
check('[nome] B.2: Wronskian gives (psi2/psi1)\' = -2/(pi a1), (psi1/psi2)\' = 2/(pi a2)',
      zero(sig(DT(Qq/Pp)) + 2/(pi*A1f)) and zero(sig(DT(Pp/Qq)) - 2/(pi*A2f)))
check('[nome] B.2: l\' = -2/a1, s-hat\' = 2/(pi a2), l-check\' = (pi s-hat)\' = 2/a2',
      zero(sig(DT(ell_f)) + 2/A1f) and zero(sig(DT(sh_f)) - 2/(pi*A2f))
      and zero(sig(DT(pi*sh_f)) - 2/A2f) and zero(pi*sh_f - pi**2/ell_f))
lv, qv = sp.symbols('l q', positive=True)
g = sp.Function('g')
check('[nome] B.2 (eq:B-nome), third line, chain rule: q = e^{-l} gives d/dl g(q) = -delta_q g; '
      'with l\' = -2/a1, '
      'd/du = (2/a1) delta_q (same for l-check, a2, delta_qc with l-check\' = +2/a2)',
      sp.simplify(sp.diff(g(sp.exp(-lv)), lv)
                  + (qv*sp.diff(g(qv), qv)).subs(qv, sp.exp(-lv))) == 0)
check('[nome] B.2 (eq:B-nome), third line: a2 = a1 l^2/pi^2, a1 = a2 s-hat^2, 4R = a1^2(l^2 - pi^2)/pi^2 '
      '= a2^2 s-hat^2(1 - s-hat^2)',
      zero(A2f - A1f*ell_f**2/pi**2) and zero(A1f - A2f*sh_f**2)
      and zero(Rf - A1f**2*(ell_f**2 - pi**2)/(4*pi**2))
      and zero(Rf - A2f**2*sh_f**2*(1 - sh_f**2)/4))

# =========================================================================== B.3
print('--- B.3  The side u <= u_B')
t0, t1 = sp.symbols('t0 t1', positive=True)            # frak t, delta_q frak t
Dq = derivation({xq: xq/2, t0: t1})                    # delta_q, x = q^(1/2)
A1q = 8*xq*t0
fp = t0 + 2*t1                                         # frak p
check('[6] B.3: a1\' = (2/a1) delta_q a1 = 2 delta_q log a1 = 1 + 2 delta_q t/t = p/t',
      zero(2/A1q*Dq(A1q) - (1 + 2*t1/t0)) and zero(1 + 2*t1/t0 - fp/t0))
Th4_8, K1 = sp.symbols('Th4_8 K1', positive=True)      # Theta_4^8, (Th3^4 + Th2^4) Th4^8
Sh_, T44, a1s, a1ps = sp.symbols('Sh T44 a1 a1p', positive=True)   # sinh u, Theta_4^4, a1, a1'
check('[6] B.3: (eq:first-integral) with sinh u = a1/Th4^4 from (eq:B-nome): '
      '2 a1 a1\'\' = a1\'^2 - a1^2/sinh^2 u = a1\'^2 - Th4^8',
      zero((a1ps**2 - a1s**2/Sh_**2).subs(Sh_, a1s/T44) - (a1ps**2 - T44**2)))
# model M5: a, a', a'', l independent; the only rule is l' = -2/a
A, Ap, App, L = sp.symbols('a ap app l', positive=True)
D5 = derivation({A: Ap, Ap: App, L: -2/A})
A2_5 = A*L**2/pi**2
R_5 = A**2*(L**2 - pi**2)/(4*pi**2)
X_5 = Ap*(D5(A2_5) - Ap)
check('[5] B.3 (eq:B-q1), first: d/du of pi^2(a2 - a1) = a1(l^2 - pi^2) (from (eq:B-nome)): '
      'pi^2(a2\' - a1\') = a1\'(l^2 - pi^2) - 4 l',
      zero(pi**2*(A2_5 - A) - A*(L**2 - pi**2))
      and zero(pi**2*(D5(A2_5) - Ap) - (Ap*(L**2 - pi**2) - 4*L)))
check('[5] B.3 (eq:B-q1), second: d/du of 4 pi^2 R = a1^2(l^2 - pi^2): '
      '2 pi^2 R\' = a1(a1\'(l^2 - pi^2) - 2 l)',
      zero(2*pi**2*D5(R_5) - A*(Ap*(L**2 - pi**2) - 2*L)))
check('[5] B.3: (B-q1) times a1\': pi^2 X = a1\'^2(l^2 - pi^2) - 4 l a1\'',
      zero(pi**2*X_5 - (Ap**2*(L**2 - pi**2) - 4*L*Ap)))
check('[5] B.3 (eq:B-q2): a1 d/du of the last line: '
      'pi^2 a1 X\' = 2 a1 a1\' a1\'\'(l^2 - pi^2) - 4 l (a1\'^2 + a1 a1\'\') + 8 a1\'',
      zero(A*D5(Ap**2*(L**2 - pi**2) - 4*L*Ap)
           - (2*A*Ap*App*(L**2 - pi**2) - 4*L*(Ap**2 + A*App) + 8*Ap)))
Xd, Rs, Rd, cs3 = sp.symbols('Xd Rs Rd cs3')           # X', R, R', cosh u/sinh^3 u
Psi_g = -sp.Rational(3, 4)*Xd - cs3*Rs + 2*Rd
check('[5] B.3: Psi = Omega + 2R\' = -(3/4)X\' - cosh sinh^-3 R + 2R\', 4 pi^2 R = a1^2(l^2 - pi^2) '
      'and a1^3 cosh/sinh^3 = (Th3^4 + Th2^4) Th4^8 (eq:B-nome) give '
      '-4 pi^2 a1 Psi = 3 pi^2 a1 X\' + (l^2 - pi^2)(Th3^4 + Th2^4) Th4^8 - 8 pi^2 a1 R\'',
      zero((-4*pi**2*A*Psi_g).subs({Rs: R_5, cs3: K1/A**3})
           - (3*pi**2*A*Xd + (L**2 - pi**2)*K1 - 8*pi**2*A*Rd)))
L2 = L**2 - pi**2
X1d = (2*A*Ap*App*L2 - 4*L*(Ap**2 + A*App) + 8*Ap)/(pi**2*A)    # X' from (B-q2)
R1d = A*(Ap*L2 - 2*L)/(2*pi**2)                                  # R' from (B-q1)
term1 = L2*6*A*Ap*App - 12*L*(Ap**2 + A*App) + 24*Ap
term2 = L2*A**3*cs3
term3 = -L2*4*A**2*Ap + 8*L*A**2
check('[5] B.3: 3 pi^2 a1 X\' is three times (eq:B-q2): (l^2-pi^2) 6 a1 a1\' a1\'\' '
      '- 12 l (a1\'^2 + a1 a1\'\') + 24 a1\'', zero(3*pi**2*A*X1d - term1))
check('[5] B.3: -8 pi^2 a1 R\' = -(l^2-pi^2) 4 a1^2 a1\' + 8 l a1^2  [by (eq:B-q1)]',
      zero(-8*pi**2*A*R1d - term3))
App_fi = (Ap**2 - Th4_8)/(2*A)                         # first integral
check('[5] B.3: 2 a1 a1\'\' = a1\'^2 - Th4^8 turns 6 a1 a1\' a1\'\' into 3 a1\'(a1\'^2 - Th4^8) '
      'and 12(a1\'^2 + a1 a1\'\') into 6(3 a1\'^2 - Th4^8)',
      zero(6*A*Ap*App_fi - 3*Ap*(Ap**2 - Th4_8))
      and zero(12*(Ap**2 + A*App_fi) - 6*(3*Ap**2 - Th4_8)))


def psi_u(a_, ap_, K, T, l_):                          # right side of (eq:psi-u)
    return ((l_**2 - pi**2)*(K + 3*ap_*(ap_**2 - T) - 4*a_**2*ap_)
            - l_*(6*(3*ap_**2 - T) - 8*a_**2) + 24*ap_)


check('[5] B.3 (eq:psi-u): the sum, after the first integral, is the right side of (eq:psi-u)',
      zero((term1 + term2 + term3).subs({App: App_fi, cs3: K1/A**3})
           - psi_u(A, Ap, K1, Th4_8, L)))
qq = sp.Symbol('qq', positive=True)                    # q
amap = {Ap: fp/t0}
a2map = 64*qq*t0**2                                    # a1^2 = 64 q t^2
check('[6] B.3, (eq:psi-u) -> (eq:phi-hat) term by term under multiplication by t^3 '
      '(a1\' = p/t, a1^2 = 64 q t^2): '
      '3 a1\'(a1\'^2 - Th4^8) -> 3p(p^2 - t^2 Th4^8)',
      zero(t0**3*3*(fp/t0)*((fp/t0)**2 - Th4_8) - 3*fp*(fp**2 - t0**2*Th4_8)))
check('[6] B.3, term map: 4 a1^2 a1\' -> 256 q t^4 p', zero(t0**3*4*a2map*fp/t0 - 256*qq*t0**4*fp))
check('[6] B.3, term map: 6(3 a1\'^2 - Th4^8) -> 6t(3p^2 - t^2 Th4^8)',
      zero(t0**3*6*(3*(fp/t0)**2 - Th4_8) - 6*t0*(3*fp**2 - t0**2*Th4_8)))
check('[6] B.3, term map: 8 a1^2 -> 512 q t^5', zero(t0**3*8*a2map - 512*qq*t0**5))
check('[6] B.3, term map: 24 a1\' -> 24 t^2 p', zero(t0**3*24*fp/t0 - 24*t0**2*fp))
Chat = t0**3*K1 + 3*fp*(fp**2 - t0**2*Th4_8) - 256*qq*t0**4*fp
Ehat = 6*t0*(3*fp**2 - t0**2*Th4_8) - 512*qq*t0**5
Phat = t0**2*fp
psi_u_q = ((L**2 - pi**2)*(K1 + 3*(fp/t0)*((fp/t0)**2 - Th4_8) - 4*a2map*fp/t0)
           - L*(6*(3*(fp/t0)**2 - Th4_8) - 8*a2map) + 24*fp/t0)
check('[6] B.3 (eq:phi-hat): t^3 x right side of (eq:psi-u) = (l^2 - pi^2) C-hat - l E-hat + 24 P-hat',
      zero(t0**3*psi_u_q - ((L**2 - pi**2)*Chat - L*Ehat + 24*Phat)))
check('[main] main 6.3: a1\' >= 1 and l^2 - pi^2 >= 2l give 2 pi^2 R\' >= a1(l^2 - pi^2 - 2l): '
      '2 pi^2 R\' - a1(l^2 - pi^2 - 2l) = a1 (a1\' - 1)(l^2 - pi^2)',
      zero(A*(Ap*L2 - 2*L) - A*(L2 - 2*L) - A*(Ap - 1)*L2))
# One zero: d Psi-hat/d l, with d/dl = -delta_q on series in q
Cf, Ef, Pf = sp.Function('Cf'), sp.Function('Ef'), sp.Function('Pf')
PsiHat_l = ((lv**2 - pi**2)*Cf(sp.exp(-lv)) - lv*Ef(sp.exp(-lv)) + 24*Pf(sp.exp(-lv)))
dq_ = lambda F: (qv*sp.diff(F(qv), qv)).subs(qv, sp.exp(-lv))
target = (2*lv*Cf(sp.exp(-lv)) - (lv**2 - pi**2)*dq_(Cf) - Ef(sp.exp(-lv)) + lv*dq_(Ef)
          - 24*dq_(Pf))
check('[main] main 6.3 (One zero): d Psi-hat/dl = 2l C - (l^2-pi^2) delta C - E + l delta E - 24 delta P',
      sp.simplify(sp.diff(PsiHat_l, lv) - target) == 0)
check('[main] main 6.3 (One zero): Psi-hat at q = 0 is Psi_0 = (l - 6)^2 - 12 - pi^2',
      zero((lv**2 - pi**2)*1 - lv*12 + 24 - ((lv - 6)**2 - 12 - pi**2)))
check('[main] main 6.3 (One zero): (eq:hat-bounds) and l^2 - pi^2 >= 2l give '
      'Psi-hat - Psi_0 <= q(2l(-140) + 120 l + 24*25) = 40 q (15 - 4l)',
      zero(2*lv*(-140) + 120*lv + 24*25 - 40*(15 - 4*lv)))
check('[main] main 6.3 (One zero): 2l|C-1| + l^2|dC| + |E-12| + l|dE| + 24|dP| <= 1600q(l^2 + 3l + 25); '
      'd/dl[e^{-l}(l^2+3l+25)] = -e^{-l}(l^2+l+22)',
      zero(2*lv + lv**2 + 1 + lv + 24 - (lv**2 + 3*lv + 25))
      and sp.simplify(sp.diff(sp.exp(-lv)*(lv**2 + 3*lv + 25), lv)
                      + sp.exp(-lv)*(lv**2 + lv + 22)) == 0)
# [cross-check] (eq:psi-u) and (eq:phi-hat) in the full model
L_f = ell_f
d1f = DT(A1f)
check('[cross-check] (eq:psi-u) holds in the full model with Th4^8 = a1^2/sinh^2, '
      '(Th3^4+Th2^4)Th4^8 = a1^3 cosh/sinh^3',
      zero(sig(-4*pi**2*A1f*Psif) - psi_u(A1f, d1f, A1f**3*C/S**3, A1f**2/S**2, L_f)))

# =========================================================================== B.4
print('--- B.4  The side u >= u_B')
yv, P0, P1v = sp.symbols('y Pi0 Pi1', positive=True)    # q-check, Pi, delta Pi
Dc = derivation({yv: yv, P0: P1v})                     # delta_qc
A2c = 2*P0**2
fr = -4*P1v                                            # frak r
Th2_8, K2 = sp.symbols('Th2_8 K2', positive=True)      # Theta_2^8, (Th3^4 + Th4^4) Th2^8
fr1 = (fr**2 - P0**2*Th2_8)/4                          # frak r_1
check('[7] B.4: a2\' = -(2/a2) delta_qc a2 = -2 delta_qc log a2 = -4 delta_qc Pi/Pi = r/Pi',
      zero(-2/A2c*Dc(A2c) - (-4*P1v/P0)) and zero(-4*P1v/P0 - fr/P0))
check('[7] B.4: (eq:first-integral) with a2^2/sinh^2 u = Th2^8, a2\' = r/Pi: '
      '2 a2 a2\'\' = r^2/Pi^2 - Th2^8, i.e. a2\'\' = r_1/Pi^4',
      zero(((fr/P0)**2 - Th2_8)/(2*A2c) - fr1/P0**4))
B, Bp, Bpp, sv = sp.symbols('b bp bpp shat', positive=True)
D6 = derivation({B: Bp, Bp: Bpp, sv: 2/(pi*B)})        # the only rule: s-hat' = 2/(pi a2)
A1_6 = B*sv**2
check('[7] B.4: d/du of a1 = a2 s-hat^2: a1\' = a2\' s-hat^2 + 4 s-hat/pi',
      zero(D6(A1_6) - (Bp*sv**2 + 4*sv/pi)))
X_6 = D6(A1_6)*(Bp - D6(A1_6))
check('[7] B.4: X = a1\'(a2\' - a1\') = a2\'^2 s^2(1-s^2) + (4/pi) a2\'(s - 2s^3) - 16 s^2/pi^2 (inline)',
      zero(X_6 - (Bp**2*sv**2*(1 - sv**2) + 4/pi*Bp*(sv - 2*sv**3) - 16*sv**2/pi**2)))
Xterms = [-64*sv/pi**3, 8/pi**2*Bp*(1 - 6*sv**2), 2/pi*Bp**2*(2*sv - 4*sv**3),
          2*B*Bp*Bpp*sv**2*(1 - sv**2), 4/pi*B*Bpp*(sv - 2*sv**3)]
check('[7] B.4: a2 X\' = -64 s/pi^3 + (8/pi^2) a2\'(1 - 6s^2) + (2/pi) a2\'^2(2s - 4s^3) '
      '+ 2 a2 a2\' a2\'\' s^2(1 - s^2) + (4/pi) a2 a2\'\'(s - 2s^3) (inline)',
      zero(B*D6(Bp**2*sv**2*(1 - sv**2) + 4/pi*Bp*(sv - 2*sv**3) - 16*sv**2/pi**2)
           - sum(Xterms)))
rr_, r1_ = sp.symbols('r r1')
bmap = {B: 2*P0**2, Bp: rr_/P0, Bpp: r1_/P0**4}
bracket = [32*P0**3*sv/pi**3, -4/pi**2*P0**2*rr_*(1 - 6*sv**2),
           -P0*rr_**2/pi*(2*sv - 4*sv**3), -2*rr_*r1_*sv**2*(1 - sv**2),
           -4/pi*P0*r1_*(sv - 2*sv**3)]
for k, (xt, bt) in enumerate(zip(Xterms, bracket), 1):
    check('[7] B.4: -(1/2) Pi^3 x term %d of a2 X\' = term %d of the bracket of (eq:B-omega) '
          '(a2 = 2 Pi^2, a2\' = r/Pi, a2\'\' = r1/Pi^4)' % (k, k),
          zero(-P0**3/2*xt.subs(bmap) - bt))
check('[7] B.4: by (eq:B-nome), Pi^3 a2 R cosh/sinh^3 = (1/4) Pi^3 (Th3^4 + Th4^4) Th2^8 s^2(1 - s^2)  '
      '[4R = a2^2 s^2(1-s^2), a2^3 cosh/sinh^3 = (Th3^4+Th4^4)Th2^8]',
      zero(P0**3*B*(B**2*sv**2*(1 - sv**2)/4)*(K2/B**3)
           - P0**3/4*K2*sv**2*(1 - sv**2)))
check('[7] B.4: Omega = -(3/4)X\' - cosh sinh^-3 R gives '
      'Pi^3 a2 Omega = (3/2)(-(1/2) Pi^3 a2 X\') - Pi^3 a2 R cosh/sinh^3',
      zero(P0**3*B*(-sp.Rational(3, 4)*Xd - cs3*Rs)
           - (sp.Rational(3, 2)*(-P0**3*B*Xd/2) - P0**3*B*Rs*cs3)))
display = sp.Rational(3, 2)*sum(bracket) - P0**3/4*K2*sv**2*(1 - sv**2)
check('[7] B.4 (eq:B-omega): assembled display',
      zero(sp.Rational(3, 2)*(-P0**3/2*B*D6(X_6)).subs(bmap)
           - P0**3/4*K2*sv**2*(1 - sv**2) - display))
R_6 = B**2*sv**2*(1 - sv**2)/4
check('[I3] B.5 (proof of (6.8)): d/du of 4R = a2^2 s^2(1-s^2): '
      '-R\' = (a2/2)[a2\' s^2(s^2-1) + 2s(2s^2-1)/pi]',
      zero(-D6(R_6) - B/2*(Bp*sv**2*(sv**2 - 1) + 2*sv*(2*sv**2 - 1)/pi)))
# Omega bound: dividing (eq:B-omega) by s-hat
check('[bounds] B.5 (Omega > 0): (eq:B-omega)/s-hat = 48 Pi^3/pi^3 + (6/pi^2) Pi^2 r (6s^2-1)/s '
      '+ (3/pi) Pi r^2 (2s^2-1) - 3 r r1 s(1-s^2) - (6/pi) Pi r1 (1-2s^2) '
      '- (1/4) Pi^3 (Th3^4+Th4^4) Th2^8 s(1-s^2)',
      zero(display/sv - (48*P0**3/pi**3 + 6/pi**2*P0**2*rr_*(6*sv**2 - 1)/sv
                         + 3/pi*P0*rr_**2*(2*sv**2 - 1) - 3*rr_*r1_*sv*(1 - sv**2)
                         - 6/pi*P0*r1_*(1 - 2*sv**2) - P0**3/4*K2*sv*(1 - sv**2))))
check('[bounds] B.5 (I_3): -R\' <= (a2/2)[(r/Pi) s^4 + 4 s^3/pi] since s^2(s^2-1) <= s^4, '
      '2s(2s^2-1) <= 4s^3; sinh u = a2/Th2^4, Th2^4 = 16 qc s^4, du = (a2/2) dl-check, '
      'a2 = 2Pi^2, s = l/pi give the integrand 16^7/(1225*32 pi^4) e^{-7l} s^28 Pi^-10 '
      '((r/Pi) l + 4) l^3',
      zero(((B/2*((rr_/P0)*(lv/pi)**4 + 4*(lv/pi)**3/pi))
            * sp.Rational(4, 1225)*(16*qv*ss_**4/B)**7*(B/2)
            - sp.Integer(16)**7/(1225*32*pi**4)*qv**7*ss_**28/P0**10
            * ((rr_/P0)*lv + 4)*lv**3).subs(B, 2*P0**2)))
# [cross-check] (eq:B-omega) and the formula for -R' (proof of (6.8)) in the full model
d2f = DT(A2f)
ddf = DT(d2f)
X2 = sig(DT(Xf))
check('[cross-check] Pi^3 a2 Omega = display in the full model '
      '(Pi = sqrt(a2/2), r = Pi a2\', r1 = Pi^4 a2\'\', Th2^8 = a2^2/sinh^2, '
      '(Th3^4+Th4^4)Th2^8 = a2^3 cosh/sinh^3)',
      zero((sig(A2f*Omf)*(A2f/2)**sp.Rational(3, 2)
            - display.subs({rr_: sp.sqrt(A2f/2)*sig(d2f), r1_: (A2f/2)**2*sig(ddf),
                            P0: sp.sqrt(A2f/2), K2: A2f**3*C/S**3,
                            sv: sh_f}))))
check('[cross-check] -R\' = (a2/2)[a2\' s^2(s^2-1) + 2s(2s^2-1)/pi] (proof of (6.8)) in the full model',
      zero(sig(-DT(Rf)) - A2f/2*(sig(d2f)*sh_f**2*(sh_f**2 - 1)
                                 + 2*sh_f*(2*sh_f**2 - 1)/pi)))

print()
if FAILED:
    print('%d of %d checks FAILED:' % (len(FAILED), NCHECK))
    for f in FAILED:
        print('  ' + f)
    sys.exit(1)
print('All %d checks passed.' % NCHECK)
print('Checks per identity (links; cross-checks separate):')
for k in ['1', '2', '3', '4', '5', '6', '7', 'nome', 'main', 'bounds', 'I3', 'cross-check']:
    print('  %-12s %d' % (k, TAGS.get(k, 0)))
