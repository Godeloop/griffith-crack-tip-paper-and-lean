# Fourier and geometric reductions

All declarations below are in `Griffith.Planar`. The Fourier part is proved in
Lean. The geometric part uses two classical theorems, stated explicitly as
hypotheses in `GeometryFacts`.

## Fourier reduction

`fourier_reduction` in `Griffith/FourierBridge.lean` applies to every real
symmetric field $D$ on the plane with $L^2$ components vanishing almost
everywhere off $B\subset B_R(0)$, where $B$ is open and $R\ge0$. For
$\mu>0$ and $l+\mu>0$, it gives `SpectralData` and almost-everywhere
`TraceData` for the actual line integrals, Fourier modes and integrated
quadratic density. Substituting the strain difference gives the two
corresponding fields of `Reduction`.

The auxiliary statement `fourier_bridge` factors the proof through an
interface `FourierFacts`. The theorem `fourierFacts` constructs that
interface with no analytic hypotheses.

1. `frame_preserving` and `slice_transform` prove the Fourier-slice identity
   by rotation invariance and Fubini. `strip_L2` proves square integrability
   for every direction using essential support in a disk.
2. `fourier_coe_ae` tests the integral and $L^2$ transforms against smooth
   compactly supported functions to identify them almost everywhere.
   `plane_plancherel` and `line_plancherel` change Mathlib's frequency
   convention to $e^{-ir t}$. `signed_polar_integral` proves the change of
   variables on an open half circle with signed radius and Jacobian $|r|$.
3. `tensor_plancherel` uses the three Cartesian components and the trace.
   The isotropic quadratic form is invariant under the frequency-dependent
   rotation. The pointwise elastic mode bound gives a finite weighted radial
   integral in almost every direction.
4. `gagliardo_fourier` proves, for $f\in L^1\cap L^2(\mathbb R)$ with
   finite right-hand side,

   $$
   \iint \frac{|f(t)-f(s)|^2}{(t-s)^2}\,ds\,dt
     =\int |r|\,|\widehat f(r)|^2\,dr.
   $$

   Plancherel on the interval with endpoints $0$ and $r$ gives
   $\int |e^{-ihr}-1|^2/h^2\,dh=2\pi|r|$. Plancherel on translated
   differences gives the integrand for a fixed step $h$. The proof
   establishes integrability before swapping the two integrals, then uses
   the measure-preserving shear $(h,t)\mapsto(t,t+h)$.
5. `compact_pairing_integrable` handles $f(t)/\sqrt t$ for $t>0$
   directly. Write $C=\int f^2$ and
   $J(t)=\int |f(t)-f(s)|^2/(t-s)^2\,ds$. Averaging over
   $[t,t+\sqrt t]$ gives, for almost every positive $t$,

   $$
   \frac{|f(t)|}{\sqrt t}
      \le \sqrt{2C}\,t^{-3/4}+t^{-1/2}+J(t).
   $$

   The two powers are locally integrable, $J$ is integrable by the
   Gagliardo identity, and $f$ has essential compact support. This step
   needs no additional Sobolev embedding hypothesis.

## Geometric reduction and its inputs

`Griffith/GeometryBridge.lean` uses one-dimensional Hausdorff measure on
$\mathbb C$ and Lebesgue measure on $\mathbb R$. The normalization is
fixed by `slit_length`, proved using the isometric real-axis embedding.
A curve piece is the image of $[-r,r]$ under a globally Lipschitz map
$\mathbb R\to\mathbb C$. Countably many pieces cover a set in
`CoveredByCurves`. A set is `PurelyUnrectifiable` if its intersection with
each piece has zero length. Testing whole-line maps or all copies of their
bounded parameter intervals gives the same null-intersection criterion.

`split_finite_crack` constructs a measurable countably covered subset $T$
of a finite-length Borel set $E$. It maximizes covered length by a countable
union of a maximizing sequence. Adding any curve piece can contribute no
further length, so $E\setminus T$ is purely unrectifiable.

The following two statements remain assumptions.

* **Besicovitch–Federer projection theorem.** For every purely
  unrectifiable Borel set $N\subset\mathbb C$ of finite length,
  $|\pi_\alpha N|=0$ for Lebesgue-almost every
  $\alpha\in(-\pi/2,\pi/2)$. Here
  $\pi_\alpha(x)=x_1\cos\alpha+x_2\sin\alpha$.
* **Rectifiable area formula for linear projections.** Every finite-length
  Borel set $T$ covered by countably many curve pieces admits a measurable
  angle function $\tau:\mathbb C\to\mathbb R$ for which, for every real
  $\alpha$,

  $$
  \int_{\mathbb R}\#\{x\in T:\pi_\alpha x=t\}\,dt
    =\int_T |\cos(\alpha-\tau(x))|\,d\mathcal H^1(x).
  $$

  The classical choice is a measurable representative of the approximate
  tangent angle, extended off $T$. The Lean input only asks for the displayed
  equality with a common angle function. `fiberCount` uses extended
  cardinality, so an infinite fiber is allowed. The formula counts
  multiplicity on the left.

`image_measure_le` bounds projected length by this counting integral outside
the null projection of the purely unrectifiable part. `surface_change` cancels
the common crack outside $B$ and computes the exact signed surface increment.
`geometry_bridge` chooses the enclosing disk, constructs the two parts, and
proves all seven fields of `GeometryData` under `GeometryFacts`.

## Equality and the exceptional vertical direction

`geometry_with_vertical` in `Griffith/VerticalProjection.lean` retains the
area formula for the angle chosen in `GeometryData`. It also proves that if
the uncovered length vanishes and $|\cos\tau|=1$ almost everywhere on $T$,
then $|\operatorname{Im}(L)|=0$ for the full crack $L$. The exceptional
part now has zero Hausdorff length, so the Lipschitz projection onto the
vertical axis maps it to a null set. The counting integral for $T$ vanishes
at $\alpha=\pi/2$ by the area formula. The exterior slit projects into a
singleton. This argument avoids evaluating an almost-everywhere angular
estimate at a particular endpoint.

`vertical_closed` proves separately that compact exterior agreement and
closedness of the crack imply closedness of its vertical projection. The
subsequent unique-continuation step is outside this module.
