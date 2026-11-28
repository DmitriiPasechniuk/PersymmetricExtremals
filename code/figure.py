# Figure 1 of chebyshev2: Green kernels G(s,t)/n of two Jacobi matrices with the same Chebyshev spectrum.
# Lower triangle: persymmetric J_n^*; upper triangle: semi-iterative (Chebyshev T) matrix. Right: diagonal profiles.
import numpy as np, scipy.special as sp, scipy.linalg as la, matplotlib
matplotlib.use("Agg"); import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
def lanczos(z,w):
    n=len(z);Q=np.zeros((n,n));a=np.zeros(n);b=np.zeros(n-1);q=np.sqrt(w/w.sum());qp=np.zeros(n)
    with np.errstate(all="ignore"):
        for k in range(n):
            Q[:,k]=q;v=z*q;a[k]=q@v;v=v-a[k]*q-(b[k-1]*qp if k>0 else 0)
            for _ in range(2): v-=Q[:,:k+1]@(Q[:,:k+1].T@v)
            if k<n-1:b[k]=np.linalg.norm(v);qp=q;q=v/b[k]
    return np.diag(a)+np.diag(b,1)+np.diag(b,-1)
n=240; th=(2*np.arange(1,n+1)-1)*np.pi/(2*n); z=np.cos(th)
Gp=la.inv(np.eye(n)-lanczos(z,np.sin(th)))/n      # persymmetric
Gs=la.inv(np.eye(n)-lanczos(z,np.ones(n)))/n       # semi-iterative
I,Jx=np.indices((n,n)); M=np.where(I>=Jx,Gp,Gs)    # row index = s (vertical), col = t
F=lambda s: sp.hyp2f1(.5,.5,1,s); t=np.linspace(1e-6,1-1e-6,2001); p=np.sin(np.pi*t/2)**2
phi=np.sin(np.pi*t)*F(p)*F(1-p)
m=30; thm=(2*np.arange(1,m+1)-1)*np.pi/(2*m); dm=np.diag(la.inv(np.eye(m)-lanczos(np.cos(thm),np.sin(thm))))/m

plt.rcParams.update({"font.size":9,"font.family":"serif","mathtext.fontset":"cm","axes.linewidth":.6,
                     "xtick.major.width":.6,"ytick.major.width":.6,"xtick.major.size":2.5,"ytick.major.size":2.5})
ink="#1f2430"; red="#b2182b"; blue="#2c5d8f"; grey="#8a8f99"
cmap=LinearSegmentedColormap.from_list("ink",["#ffffff","#dfe8f1","#9fbad3","#4f7fab","#1f3f66","#0d1b2e"])
fig=plt.figure(figsize=(6.6,3.05))
ax=fig.add_axes([0.055,0.15,0.36,0.78]); cax=fig.add_axes([0.425,0.15,0.012,0.78])
bx=fig.add_axes([0.575,0.15,0.41,0.78])
ext=[0,1,0,1]
im=ax.imshow(M,origin="lower",extent=ext,cmap=cmap,vmin=0,vmax=2,interpolation="bilinear")
g=(np.arange(n)+.5)/n
lev=np.arange(.25,2,.25)
ax.contour(g,g,np.where(I>=Jx,Gp,np.nan),levels=lev,colors="white",linewidths=.45,alpha=.9)
ax.contour(g,g,np.where(I<=Jx,Gs,np.nan),levels=lev,colors="white",linewidths=.45,alpha=.9)
ax.plot([0,1],[0,1],c=ink,lw=.7)
ax.plot([0,.5],[1,.5],c=ink,lw=.6,ls=(0,(3,3)),alpha=.55)
ax.text(.3,.88,r"$J_n^{*}$",color=ink,fontsize=11,ha="center")
ax.text(.8,.12,r"$J_n^{\mathrm{si}}$",color=ink,fontsize=11,ha="center")
ax.set_xlabel(r"$j/n$"); ax.set_ylabel(r"$i/n$",labelpad=1)
ax.set_xticks([0,.5,1]); ax.set_yticks([0,.5,1]); ax.set_xticklabels(["0","½","1"]); ax.set_yticklabels(["0","½","1"])
cb=fig.colorbar(im,cax=cax,ticks=[0,.5,1,1.5,2]); cb.outline.set_linewidth(.5); cb.ax.tick_params(labelsize=7.5,width=.5,length=2)
cax.set_title(r"$G_{ij}/n$",fontsize=8.5,pad=5)
ax.text(-.02,1.03,"(a)",transform=ax.transAxes,fontsize=9,fontweight="bold",va="bottom")
# (b) diagonal profiles
bx.fill_between(t,phi,1,where=phi>1,color=red,alpha=.10,lw=0)
bx.fill_between(t,phi,1,where=phi<1,color=red,alpha=.05,lw=0)
bx.axhline(1,c=grey,lw=.8,ls=(0,(1,2)))
bx.plot(t,2*(1-t),c=blue,lw=1.2); bx.plot(t,2*t,c=blue,lw=1.0,ls=(0,(4,2)))
bx.plot(t,phi,c=red,lw=1.7)
ti=(np.arange(m)+.5)/m; bx.plot(ti,dm,"o",ms=3.2,mfc="white",mec=red,mew=.8,zorder=5)
lab=dict(fontsize=8,color=ink)
bx.annotate(r"$2(1-t)$, energy $4/3$",xy=(.09,1.82),xytext=(.14,1.93),**lab)
bx.annotate(r"$2t$, energy $4/3$",xy=(.9,1.8),xytext=(.6,1.93),**lab)
bx.annotate(r"$\phi_{\sin}$, energy $c_{\sin}=1.1427\ldots$",xy=(.5,1.393),xytext=(.5,1.56),ha="center",**lab)
bx.set_xlim(0,1); bx.set_ylim(0,2.08); bx.set_xticks([0,.5,1]); bx.set_xticklabels(["0","½","1"])
bx.set_yticks([0,.5,1,1.5,2]); bx.set_xlabel(r"$i/n$"); bx.set_ylabel(r"$G_{ii}/n$",labelpad=1)
for s in ("top","right"): bx.spines[s].set_visible(False)
bx.text(-.02,1.03,"(b)",transform=bx.transAxes,fontsize=9,fontweight="bold",va="bottom")
fig.savefig("results/kernel_figure.pdf")
print("persym diag check",np.abs(np.diag(Gp)-np.diag(Gp)[::-1]).max(),"E*",(np.diag(Gp)**2).sum()/n,"Esi",(np.diag(Gs)**2).sum()/n)
