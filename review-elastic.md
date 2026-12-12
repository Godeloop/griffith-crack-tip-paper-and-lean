# Independent mathematical check of the elastic projection argument

**Document reviewed** — The Chinese working note `griffith.tex`, equations (1)–(15), in the version with a nine-page PDF. The calculations below were made independently of the accompanying verification program. They apply to the stated static problem. This is an internal mathematical review, without external peer review or machine verification.

**Finding.** I found no obstruction to the energy comparison or the asserted equality case in the stated class. In particular, the stress kernel and the opening jump have matching coefficients. I derived the kernel directly from the displacement in a rotated frame, bypassing the distributional Hessian argument in the note. The main proof can use the classical scalar theorem as its only crack-tip minimality input. The separate one-dimensional rearrangement proof is outside the scope of this review.

## 1. Competitors and slices

Use the normalization without a factor $1/2$ in the elastic energy. Write $K_0=(-\infty,0]\times\{0\}$ and take $L$ closed with locally finite $\mathcal H^1$ and $v\in H^1_{\mathrm{loc}}(\mathbb R^2\setminus L;\mathbb R^2)$ with locally finite integrated elastic energy. Assume that the crack and displacement agree with the reference outside a compact subset of the comparison region. Agreement outside an open ball, including equality of the crack sets on its boundary, suffices for ball comparisons by working on a larger ball and cancelling the common part. The sphere has zero area and the prescribed ray has zero length on it. This covers [Labourie, Lemenant and Nahon, Definitions 1–4](https://arxiv.org/html/2611.09562v1). Their separation condition is empty for this reference ray because its planar complement is connected.

For the strain difference $D=e(v)-e(u_*)$ use only the bulk strains, assigning zero on the two area-null crack sets. The identity
\[
  W(D)=2\mu|\operatorname{dev}D|^2+(\mu+\lambda)|\operatorname{tr}D|^2
\]
gives $D\in L^2_c$, also for $-\mu<\lambda<0$. In particular $D\in L^1$. Choose $R$ sufficiently large to include the bounded comparison region strictly inside $B_R$. For $p=(\cos\alpha,\sin\alpha)$, $c=p_1>0$, $q=(-p_2,c)$ and $t=p\cdot x$, set
\[
 F_\alpha(t)=\int_{\mathbb R}q^TD(tp+sq)q\,ds,\qquad P_\alpha=p\cdot L.
\]
One can take a Borel representative of $D$ to ensure joint measurability. Cauchy–Schwarz gives $\|F_\alpha\|_2^2\le 2R\|D\|_2^2$ for each direction. Values of $D$ on a null set are immaterial by Fubini.

For almost every $t\notin P_\alpha$, the component $q\cdot v$ is absolutely continuous on finite segments of the line. A countable basis of rectangles in the $(p,q)$ coordinates with closure away from $L$ suffices to obtain this from local Sobolev regularity. For $t<0$ the reference displacement crosses its cut once, from below to above, at $(t/c,0)$. The integral of its classical directional derivative on the two open subsegments equals the endpoint difference **minus** the upward jump projected onto $q$. The competitor has the same endpoints if the segment is long enough. Subtraction gives
\[
 F_\alpha(t)=Jc\sqrt{-t/c}=J\sqrt c\,\sqrt{-t},\qquad
 J=\frac4{\sqrt{\pi E_*}},\qquad E_*=\frac{4\mu(\lambda+\mu)}{\lambda+2\mu}.
\]
For $t>0$ the result is zero. This argument uses finite endpoints even when $c$ is very small. It avoids evaluating the divergent integrals of the separate far fields. No trace of $v$ across $L$ or integral of its full distributional derivative is required.

## 2. Direct recalculation of the stress

Let $C=\sqrt{E_*}/(2\sqrt\pi)$, $\gamma=\theta/2$, $d=\cos\gamma$, $s=\sin\gamma$, $H=\kappa-\cos\theta$, $\kappa=(\lambda+3\mu)/(\lambda+\mu)$, and let $U$ be rotation by $\gamma$. The displacement is $C\sqrt r\,H Ue_1/(2\mu)$. Its two traces differ by $C(\kappa+1)\sqrt{-x_1}\,e_2/\mu$, giving the coefficient $J$ in Section 1. In the rotating basis, differentiation in polar coordinates gives
\[
 U^T\nabla u_* U=\frac{C}{2\mu\sqrt r}
 \begin{pmatrix}
  (H/2-2s^2)d & (H/2+2d^2)s\\
  -Hs/2 & Hd/2
 \end{pmatrix}.
\]
The trace of the displayed dimensionless matrix is $d(\kappa-1)$. Using $H/2=\mu/(\lambda+\mu)+s^2$ gives
\[
 U^T\sigma_* U=\frac C{\sqrt r}
 \begin{pmatrix}
 d^3 & sd^2\\ sd^2 & d(2-d^2)
 \end{pmatrix}. \tag{A}
\]

Write $k(t)=1/\sqrt t$ for $t>0$, zero otherwise. To integrate $\sqrt c\,k(p\cdot x)\,q\otimes q$ over $I=(-\pi/2,\pi/2)$, put $z=\alpha-\gamma$. The active interval is $|z|<\pi/2-|\gamma|$. On it,
\[
 U^T q=(-\sin z,\cos z)^T,\qquad
 \sqrt c\,k(p\cdot x)=
 \frac{d\cos z-s\sin z}{\sqrt r\sqrt{d^2-\sin^2 z}}.
\]
After dropping odd terms and putting $y=\sin z$, the required moments against $dy/\sqrt{d^2-y^2}$ on $(-d,d)$ are $\pi$ and $\pi d^2/2$ for orders zero and two. The resulting angular matrix in this basis is exactly $\pi/(2\sqrt r)$ times the matrix in (A). Hence, with $a_\alpha=J\sqrt c$,
\[
 \sigma_*=\frac{E_*}{4\pi}\int_I a_\alpha k(p\cdot x)\,q\otimes q\,d\alpha .
\]
This verifies both the coefficient and the sign, including the off-diagonal entry. Each angular contribution is positive semidefinite. Its trace bounds the absolute pairing with $D$ after multiplication by $|D|$. Since $\operatorname{tr}\sigma_*=2Cd/\sqrt r$ belongs to $L^2(B_R)$, the integral exchanging $x$ and $\alpha$ is absolutely convergent, yielding
\[
 2\int \sigma_*:D=\frac{E_*}{2\pi}\int_I a_\alpha \int_{\mathbb R}k(t)F_\alpha(t)\,dt\,d\alpha .
\]

## 3. Signed frequencies and the residual

Use the Fourier transform with exponential $e^{-ix\cdot\xi}$, and
$Q(f)=(2\pi)^{-1}\int|\rho||\widehat f(\rho)|^2\,d\rho$.
The transform of the line integral is $q^T\widehat D(\rho p)q$. A half-circle with signed radius counts almost every frequency once. For $T=\mathbb A D$, $n=\xi/|\xi|$ and $m=n^\perp$, direct expansion gives
\[
 \int W(D)-\frac{E_*}{2\pi}\int_I Q(F_\alpha)\,d\alpha
 =
 \frac1{(2\pi)^2}\int_{\mathbb R^2}
 \left(\frac{|n^T\widehat T n|^2}{\lambda+2\mu}
       +\frac{|m^T\widehat T n|^2}{\mu}\right)\,d\xi
 =:\mathcal D.
\]
Indeed $\widehat T_{mn}=2\mu\widehat D_{mn}$, and the other term is the square of $(\lambda+2\mu)\widehat D_{nn}+\lambda\widehat D_{mm}$ divided by $\lambda+2\mu$. The leftover coefficient of $|\widehat D_{mm}|^2$ is $E_*$. This proves $F_\alpha\in H^{1/2}$ for almost every direction and $\mathcal D=0$ exactly when $\operatorname{div}T=0$ on the whole plane.

## 4. Scalar input and length accounting

For each good direction take $h=-F_\alpha/a_\alpha$ and $g(t)=\sqrt{(-t)_+}$. Then $g+h=0$ almost everywhere off $P_\alpha$. The one-dimensional bound required is
\[
 Q(h)-\int kh\ge -\frac{\pi}{4}\delta(P_\alpha).
\]
The normalization follows from [Bonnet–David, (1.15)](https://www.numdam.org/item/AST_2001__274__R1_0.pdf#page=10), also stated as [Theorem 1.1 in Deangelis, De Lellis and Focardi](https://arxiv.org/pdf/2610.33900#page=1). In the two half-planes the harmonic extensions of $\pm\sqrt{2/\pi}\,h$ contribute a combined $4Q(h)/\pi$. The two outward fluxes on $t>0$ have opposite signs and the traces of the perturbation do too, producing $-4\int kh/\pi$ in the cross term. A compact cutoff equal to one on the trace support leaves this pairing unchanged. The extension decays like $O(1/r)$ at infinity, so the cutoff costs vanish in the bulk norm. Trace matching across intervals outside $P_\alpha$ suffices for the glued competitor. No uniform bound on $h$ as $c\downarrow0$ is needed after multiplication by $a_\alpha^2$.

For $E=L\cap\overline B_R$, the tail gives exactly
\[
 \delta(P_\alpha)=|(p\cdot E)\cup[-R,-Rc]|-R
 \le |p\cdot E|-Rc .
\]
The union is compact and continuous in direction in the Hausdorff metric, so its length is upper semicontinuous. In particular, projection overlap can only decrease the excess. The factor $E_*J^2/8=2/\pi$ multiplies the angular integral of $c\,\delta(P_\alpha)$. The subtracted term integrates to $R$ after weighting, precisely the old length. As an adverse sign test, withdrawing the ray by $b>0$ gives $\delta=-bc$ and a lower bound $+b$ on the bulk increase. The opposite sign would destroy the estimate for deleted cracks.

Decompose $E$ into rectifiable and purely unrectifiable parts. [Lang, Theorem 10.8](https://people.math.ethz.ch/~lang/rect_notes.pdf#page=32) eliminates the latter from the projected length for almost every direction. The area formula applied on rectifiable charts bounds the remaining image length by the integral of $|p\cdot\tau|$ over the rectifiable part, without requiring injectivity of the projection. For a unit tangent $\tau$ the retained length penalty is
\[
 1-\frac2\pi\int_I c\,|p\cdot\tau|\,d\alpha
 =\frac1\pi\int_I(c-|p\cdot\tau|)^2\,d\alpha.
\]
This yields the proposed lower bound with the full unrectifiable length, this tangent penalty and $\mathcal D$.

## 5. Equality, scope and adversarial cases

Equality forces zero unrectifiable length and a horizontal tangent almost everywhere on the rectifiable part. For the particular vertical projection the area formula on that part now gives zero length. The remaining part has zero length already and a Lipschitz map preserves its nullity. This distinction matters because the almost-everywhere projection theorem alone gives no information in a prescribed direction.

The vertical image of the complete union $L\cup K_0$ is closed, being the union of a compact image and $\{0\}$. Its complementary horizontal strips cover almost all of the plane. In each such strip $w=v-u_*$ satisfies the homogeneous Lamé system, since $\mathcal D=0$. Applying the divergence gives $\Delta\operatorname{div} w=0$, hence $\Delta^2 w=0$. Interior analyticity and the vanishing of $w$ on a nonempty exterior portion of every strip force $w=0$ almost everywhere. A missing point of the open negative ray would put a nonzero jump inside an $H^1$ neighborhood, which contradicts equality of the two Sobolev traces across that diameter. Closedness restores the origin. The remaining length vanishes by the energy equality.

Three details delimit the conclusion.

- The reduced-set assumption is necessary for literal uniqueness. Adding a point off the ray and leaving the displacement unchanged costs zero.
- Vertical or almost vertical projection normals create a vanishing normalization factor. The exceptional endpoints are omitted, and all angular integrations use the rescaled inequality. The proof requires no division by zero.
- The proof compares prescribed exterior data. It does not classify other global minimizers or supply an evolution law. Further restrictions on the competitors preserve the comparison whenever the reference remains admissible.

The argument passed these checks within the stated hypothesis set. The conclusion remains subject to independent external review.
