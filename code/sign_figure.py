# Figure 2 of chebyshev2: the kernel Xi of Section 6 and the ratios D_{n+1}/D_n.
# Xi = Omega + 2 R'_+, Omega = -V R, R = (a_1 a_2 - a_1^2)/4, a_i = psi_i^2 (Section 6.1);
# D_n = W_n - W_{n+1}, W_n = sinh u Q_n(cosh u)^2.  mpmath, 30 digits; writes results/sign_figure.pdf.
import mpmath as mp, numpy as np, matplotlib
matplotlib.use("Agg"); import matplotlib.pyplot as plt
from pathlib import Path
mp.mp.dps = 30
F = lambda m: mp.hyp2f1(.5, .5, 1, m)
def R(u):
    m = mp.tanh(u/2)**2
    a1 = 2*mp.sqrt(m)*F(m)**2; a2 = 2*mp.sqrt(m)*F(1-m)**2
    return (a1*a2 - a1*a1)/4
def kernel(u):
    d = [mp.diff(R, u, k) for k in range(4)]
    s, c = mp.sinh(u), mp.cosh(u)
    Om = -(d[3] + d[1]/s**2 - c/s**3*d[0])
    return float(Om + 2*max(d[1], 0)), float(d[1])
def W(n, u): return mp.sinh(u)*mp.re(mp.legenq(n, 0, mp.cosh(u), type=3))**2
def D(n, u): return W(n, u) - W(n+1, u)
us = np.exp(np.linspace(np.log(0.004), np.log(4), 160))
Xi, Rp = np.array([kernel(mp.mpf(u)) for u in us]).T
u1 = float(mp.findroot(lambda u: kernel(u)[0], 0.0378))
# u_B: q = e^{-l_B} with l_B = 1 + sqrt(1+pi^2); l = pi F(1-m)/F(m), m = tanh^2(u/2)
lB = 1 + mp.sqrt(1 + mp.pi**2)
uB = float(mp.findroot(lambda u: mp.pi*F(1-mp.tanh(u/2)**2)/F(mp.tanh(u/2)**2) - lB, 0.95))
plt.rcParams.update({"font.size": 9, "font.family": "serif", "mathtext.fontset": "cm", "axes.linewidth": .6})
ink, red, blue, grey = "#1f2430", "#b2182b", "#2c5d8f", "#8a8f99"
fig, (ax, bx) = plt.subplots(1, 2, figsize=(6.6, 2.6))
ax.plot(us, np.arcsinh(Xi), color=red, lw=1.3, label=r"$\Xi$")
ax.plot(us, np.arcsinh(Rp), color=blue, lw=1.0, ls="--", label=r"$R'$")
ax.axhline(0, color=grey, lw=.5)
for x, lab in [(u1, r"$u_1$"), (uB, r"$u_B$")]:
    ax.axvline(x, color=grey, lw=.6, ls=":"); ax.text(x*1.08, -5.6, lab, color=ink)
ax.set_xscale("log"); ax.set_xlabel(r"$u$"); ax.set_ylabel("arsinh of the value")
ax.legend(frameon=False, loc="lower right"); ax.set_title("(a)", loc="left", fontsize=9)
for n, col in zip(range(3, 7), [ink, blue, red, grey]):
    r = [float(D(n+1, mp.mpf(u))/D(n, mp.mpf(u))) for u in us]
    bx.plot(us, r, color=col, lw=1.1, label=rf"$n={n}$")
bx.set_xscale("log"); bx.set_xlabel(r"$u$"); bx.set_ylabel(r"$D_{n+1}/D_n$")
bx.legend(frameon=False); bx.set_title("(b)", loc="left", fontsize=9)
fig.tight_layout()
out = Path(__file__).resolve().parent / "results"; out.mkdir(exist_ok=True)
fig.savefig(out / "sign_figure.pdf", bbox_inches="tight")
print(f"u_1 = {u1:.5f}, u_B = {uB:.5f}; Xi changes sign once on the grid: "
      f"{int(np.sum(np.diff(np.sign(Xi)) != 0))} sign change(s)")
