# Independent audit of the scalar comparison

**Scope.** I checked the one-dimensional lemma on p. 2 and both arguments for it in the source manuscript *griffith.tex* (SHA-256 4404f9a6006f810b1bb921984fdb4d7fd5901abbeb12d3dab2ab7ba5a3fec57a). I recomputed the constants and the limiting arguments analytically without using the accompanying verification script. This review concerns the scalar step and its substitution into the angular estimate. It leaves the derivation of the elastic representation and the projection argument to separate verification.

**Finding.** Both routes give the stated inequality. I found no obstruction from disconnected projected cracks, negative length increments or unbounded perturbations. The most delicate points are the order of cutoff and integration by parts, the non-square-integrable translation, and the dependence of the rearrangement on the enclosing interval. The details below record how I checked these points.

## 1. Normalization and target

Set $g(t)=\sqrt{(-t)_+}$ and $k(t)=\mathbf 1_{\{t>0\}}/\sqrt t$, interpreted as zero on the negative axis. For a closed set $P$ equal to the negative half-line outside a bounded interval, put $\delta=|P\cap[-M,M]|-M$ for all sufficiently large $M$. Write

$$
 Q(f,h)=\frac{1}{2\pi}\iint_{\mathbb R^2}
 \frac{(f(t)-f(s))(h(t)-h(s))}{(t-s)^2}\,dt\,ds,
 \qquad Q(h)=Q(h,h).
$$

For real compactly supported $h\in H^{1/2}(\mathbb R)$ satisfying $g+h=0$ almost everywhere off $P$, the claim is

$$
 \mathcal F(h):=Q(h)-\int kh\ \geq\ -\frac{\pi}{4}\delta .
$$

With the unscaled Fourier transform, Plancherel contributes $1/(2\pi)$ and the integration in the lag contributes $\int_{\mathbb R}|e^{i\rho s}-1|^2 s^{-2}\,ds=2\pi|\rho|$. Thus $Q(h)=(2\pi)^{-1}\int |\rho||\widehat h|^2\,d\rho$. The load is continuous on functions with fixed compact support by the $L^4$ embedding and $k\in L^{4/3}_{\rm loc}$.

## 2. Check against the published scalar theorem

I checked [Bonnet and David, *Cracktip is a global Mumford–Shah minimizer*, Astérisque 274 (2001), pp. 1–3](https://www.numdam.org/item/AST_2001__274__R1_0.pdf#page=8), especially (1.2)–(1.5), Definition 1.6 and [the normalization and theorem (1.13)–(1.15)](https://www.numdam.org/item/AST_2001__274__R1_0.pdf#page=10). Their scalar energy has unit coefficients on both terms. Exterior pairs separated by the reference crack must remain separated. The complement of the reference half-line is connected, so no pair triggers this condition. No connectedness or reduction requirement on the competing crack prevents using $P\times\{0\}$.

Let $b=\sqrt{2/\pi}$, $U=b\,{\rm Im}\sqrt{t+iy}$ and $W=b\,{\rm sgn}(y)\,P_{|y|}*h$ with $P_y$ the Poisson kernel. Take the radial cutoff $\eta_N$ on p. 2 with $N$ larger than both the support radius of $h$ and the radius containing the symmetric difference of the two cracks. The competing traces are $\pm b(g+h)$. They agree across every open interval off $P$, so the half-plane Sobolev functions glue locally there. Both bulk and length are finite on bounded disks. Outside $B_{3N}$ the pair agrees with the reference pair and inside it the length change is exactly $\delta$.

For either half-plane the added Dirichlet energy before cutoff is $b^2Q(h)$, since $\int_0^\infty 2\rho^2 e^{-2|\rho|y}\,dy=|\rho|$ almost everywhere. The extension is locally square integrable up to the axis by the $L^2$ contraction of the Poisson kernel. For $r=\sqrt{t^2+y^2}$ large, compact support gives $|W|\le C\|h\|_1/r$. Consequently $\int |W\nabla\eta_N|^2=O(N^{-2})$ and the quadratic energy converges to $2b^2Q(h)$.

Apply Green's formula **at fixed $N$**. The outward normal derivatives on the upper and lower half-planes are $-bk/2$ and $bk/2$, respectively. Multiplication by the two test traces $bh$ and $-bh$, followed by the factor two from polarization, gives

$$
 2\int_{y\ne0}\nabla U\cdot\nabla(\eta_N W)=-2b^2\int kh.
$$

The excised semicircle contributes $O(\sqrt\varepsilon)$ for smooth tests. The identity extends to compactly supported $H^1$ tests on either side by the trace theorem and the load estimate in §1. This order of operations avoids pairing the infinite-energy background with an uncut extension at infinity. The scalar theorem now yields $0\le\delta+2b^2\mathcal F(h)$. Since $2b^2=4/\pi$, the constant and the sign agree.

## 3. Direct proof by translation

The mixed integral $Q(g,f)$ is absolutely convergent for each compactly supported $H^{1/2}$ test. Locally the squared difference quotient of $g$ is bounded by $1/(a+b)$ for distances $a,b$ to the tip, whether the points are on the same side or opposite sides. Apply Cauchy–Schwarz locally. In the far tail use the integrable bound $C|f(t)|\,|s|^{-3/2}$ for $t$ in the support.

Away from zero, symmetrization and integration by parts give the distribution representing $Q(g,\cdot)$ as

$$
 \frac1\pi{\rm pv}\!\int\frac{g(t)-g(s)}{(t-s)^2}\,ds
 =-\frac1{2\pi}{\rm pv}\!\int_0^\infty\frac{dz}{\sqrt z(t+z)}
 =-\tfrac12 k(t).
$$

For $t=-a^2<0$, the substitution $z=y^2$ gives the primitive $a^{-1}\log|(y-a)/(y+a)|$. The two singular endpoints cancel in principal value. For positive $t$ the integral is $\pi/\sqrt t$. Scaling the bilinear integral gives homogeneity degree $-1/2$, excluding a distribution supported at zero, whose possible degrees are $-1,-2,\ldots$. Smooth approximation on common compact support extends this identity to the stated tests.

Write $g_T(t)=g(t-T)$, $k_T(t)=k(t-T)$ and $d_T=g_T-g$. For $T\ne0$ the negative tail of $d_T$ behaves as $T/(2\sqrt{-t})$, so global $L^2$ approximation would fail. Instead let $r_N=(1-\chi_N)d_T$ with the cutoff of Appendix A. Set $L(t)=N+|t|$. Then $|r_N|\le C_T L^{-1/2}$ and $|r'_N|\le C_T L^{-3/2}$ for large $N$. When $|s-t|\le L(t)/2$, the derivative bound along the segment yields an integral in $s$ bounded by $C_T L(t)^{-2}$. Elsewhere use the sum of twice the two squares and $L(s)\le3|s-t|$ to bound the two integrals separately. This gives $Q(r_N)=O_T(N^{-1})$.

Subtract the translated and original distribution identities, test with $\chi_N d_T$, then pass to the limit in the seminorm. The right-hand product vanishes outside the interval between the tips. Direct integration gives

$$
 Q(d_T)=\tfrac12\int(k-k_T)d_T
 =\tfrac12\int_0^{|T|}\sqrt{(|T|-s)/s}\,ds
 =\tfrac\pi4|T|,\qquad \int k d_T=\tfrac\pi2 T_+.
$$

Polarization yields
$$
 \mathcal F(h)=-\tfrac\pi4T+Q(h-d_T)-\int k_T(h-d_T).
$$
The last term vanishes when $g+h$ vanishes to the right of $T$.

**Sharpness test.** For $P=(-\infty,T]$ take $h_N=\chi_N d_T$ with $N>|T|$. This is admissible for each sign of $T$ and gives $\mathcal F(h_N)=-\pi T/4+Q(r_N)$. Thus the inequality is saturated in the limit for extension and for healing. A sign error in either load or signed length would fail this test.

## 4. Disconnected sets and the whole-line limit

Let $A,B$ be disjoint measurable subsets of a finite interval $I$ of lengths $a,b$, with unused length $\ell=|I|-a-b$. The generalized inverse $X$ of $x\mapsto|(A\cup B)\cap(-\infty,x]|$ pushes Lebesgue measure on $(0,a+b)$ onto Lebesgue measure restricted to $A\cup B$. For $u<v$ its increments satisfy
$$
 v-u\le X(v)-X(u)\le v-u+\ell .
$$
The inequalities count occupied and unoccupied lengths between the two quantiles. For any bounded nonnegative decreasing kernel $K$, the interaction of $A,B$ is bounded below by that of their preimages with kernel $K(z+\ell)$. The preimages partition the compressed interval up to null sets. Their total interaction, including both self-interactions, is fixed. Each self-interaction is maximized on an interval by the lower quantile bound applied to that set alone. Adjacent intervals attain both maxima simultaneously. Inserting the gap $\ell$ between them recovers exactly the original kernel with the sets at opposite ends. This reasoning works for arbitrary measurable sets, including ones with no interval components.

For $u>v\ge0$, the region $v<s<t<u$ has area $(u-v)^2/2$. Integrating the two possible orderings of the high and low level sets therefore gives the squared difference with the required factor two. Tonelli followed by monotone convergence with $K_n(z)=\min(n,z^{-2})$ proves the interval energy comparison even at the singular kernel.

For bounded $h$, set $w=|g+h|$. Take $R_0$ enclosing both changes and choose $\sqrt A>\sqrt{R_0}+\|h\|_\infty$. In every interval $[-N,N]$ with $N>A$, the left tail up to $-A$ already contains the largest values in order. The right tail beyond $A$ contains zeros. Hence the sorted function extended by $g$ is a single function $g+\widetilde h$ independent of $N$. The difference $\widetilde h$ is in $H^{1/2}$ on a larger interval by the interval comparison. Its support has positive distance to that interval's endpoints, so extension by zero has finite energy. The positivity set of $w$ has length at most $N+\delta$, putting its sorted endpoint at most at $\delta$.

Subtract the finite interval energy of $g$ from both sides **before** taking limits. The absolute value contracts the difference quotient, the cross terms converge absolutely by §3, and the two perturbation energies converge monotonically. Thus $\mathcal F(h)\ge\mathcal F(\widetilde h)\ge-\pi\delta/4$ by translation with $T=\delta$. Clipping an unbounded $h$ to $[-m,m]$ preserves $h=-g$ off $P$ for $m>\sqrt{R_0}$. The clipping residual is 1-Lipschitz and tends pointwise to zero. Dominated convergence in $H^{1/2}$ and the local load estimate finish the proof.

## 5. Sign in the angular substitution

With $a_\alpha=J\sqrt c>0$ and $h=-F_\alpha/a_\alpha$, multiplication by $a_\alpha^2$ gives $Q(F_\alpha)+a_\alpha\int kF_\alpha\ge-(\pi/4)J^2c\,\delta(P_\alpha)$. The manuscript's prefactor $E_*/(2\pi)$ converts the right-hand coefficient to $-2c/\pi$ using $E_*J^2=16/\pi$. There is no need for a uniform bound on the divided perturbations as $c\to0$. After multiplication the load is bounded by $C_R a_\alpha\|F_\alpha\|_{H^{1/2}}$ for common support in $[-R,R]$, which is integrable under the stated angular square-integrability estimate.
