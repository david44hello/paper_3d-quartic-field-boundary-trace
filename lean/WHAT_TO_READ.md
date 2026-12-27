# Boundary traces for the three-dimensional quartic field

Theorem numbers as in version 1 of [the paper](https://doi.org/10.5281/zenodo.25645977).

## Start with the mathematical statements

The field is a random distribution. A test function has compact support and
is smooth. Restriction to an open set records the values on tests supported
there. The local field space is represented by evaluation maps with local
Sobolev order −3. `FieldLaw` requires the measure to come from genuine
distributions. `LocalWeak` tests bounded observables continuous for the local
Sobolev topology. The open sets in the conclusions are locally on the
negative side of a C² defining function whose derivative is nonzero on
the boundary. Box approximations use uncut spins on exhausting cubes and
mixtures of exterior pins almost surely bounded by the reciprocal mesh.
On a fixed torus the representation is the periodic lift.
One can pass from a compact test to its periodization, and back by multiplying
the lifted periodic test by a compact smooth partition with periodization one.
At fixed side and support these operations are bounded in Sobolev order 3.

1. [Definitions.lean](QuarticField/Definitions.lean) contains the finite law,
   test spaces, boundary observations, conclusions and inputs to the main
   comparison. `Parameters` fixes a strictly positive coupling, a real mass and
   a real constant field. `MainResults` requires **one specification for the
   three conclusions at each parameter**.
2. [BoundedPrediction.lean](QuarticField/BoundedPrediction.lean) proves
   `bounded_and_phase_from_estimates` at one parameter. Read its result before
   [Spatial.lean](QuarticField/Spatial.lean), where `main_from_estimates`
   adds the spatial property. The latter takes the parameter-dependent
   hypotheses for every parameter. The former still requires the comparison
   estimates at the auxiliary masses quantified in `PhaseInputs`.
3. [ResultsAt.lean](QuarticField/ResultsAt.lean) gives one simultaneous
   fixed-parameter conclusion with additional statements. Use
   [FixedSide.lean](QuarticField/FixedSide.lean) for consistent kernels at a
   selected limiting law and [RealRadius.lean](QuarticField/RealRadius.lean)
   for both outer limits over real radii. These last two deductions are
   separate theorems.

The comments above the comparison questions name the outer inputs.
The internal guards on individual conclusions appear in `BoundedMarkov`,
`PhaseBoundary` and `UnboundedMarkov`. All other
comments of the library, also those at the head of a file, are short
descriptions. They do not always repeat each hypothesis. What is proved is
the Lean statement below the comment.

## From the lattice to the three conclusions

**Finite volume and comparison, Sections 1 and 2.** In the density the
quartic coefficient is positive. This controls arbitrary quadratic and
linear terms and gives a positive finite normalizing integral. The comparison
includes `LatticeGibbs.Quartic.isProbabilityMeasure_gibbsMeasure` because
`gibbsLaw` needs that proof. The lattice spacing is 2 to the power −(n+1),
and the side is 2(s+1). The free kernel is the infinite-lattice Fourier
integral. `Free.equation`, `Free.green_mass` and `Free.cube_summable` verify
its normalization and the convergence needed for the counterterm.
`Four.product` and `Association.Related.fkg` lead to association and pin
order. `Free.lemma_2_1` controls the cost of the cutoff. The proof in
`Layer.gamma_bound` chooses and then removes a shell mass.
`Comparison.fixed_distance_bounds` and `Buffered.local_comparison` turn
the finite block comparison into local bounds uniform over admissible
boundary mixtures.

**A reference torus, Section 3.** `Infrared.pair_lemma_compact` uses the
estimates at the endpoint masses, monotonicity and a finite bound for the
earlier meshes. This controls every pair, including the diagonal.
`ReferencePair.all_parameters` first uses convergence of smooth modes at
large mass, continuation in the mass and compactness, then an exact
exponential tilt. The side threshold is chosen before the mass and field.
The convergence argument is restricted to dyadic reference sides.
For instance, dividing a reciprocal power of two by 6 does not give a
reciprocal power of two. The argument makes no use of the unrestricted
rescaling in Peroni and Weber, Remark 2.2.

The active layer is the closed Euclidean tube of radius 2a, where a is the
mesh. Each surface element is divided equally among the active sites at
Euclidean distance at most 4a. The nearest projections use the same metric.
`Surface.grid_periodic` and `Surface.PeriodicGrid.masses_eq` identify the
canonical and periodic tests and shares for all sufficiently fine meshes
on a compact nonempty frontier inside the chart. This identification is
local to the layer and its contributors. Far from the surface, different
periodic lifts can have different distances.

`GridSurface.TraceSetup.surface_trace` treats bounded Borel functions
on the frontier continuous there almost everywhere for surface area.
[BorelSmear.lean](QuarticField/BorelSmear.lean) removes the separate
measurability assumption. A Borel envelope agrees at continuity points.
Restore every sampled value on the countable union of projected sites
over all sides and meshes. The result is still Borel and has the original
values and continuity at every relative continuity point. Thus
`TraceSetup.surface_trace_ae` and `TraceSetup.bounded_joint_ae` apply
to the original smears with every grid sum preserved.
The setup uses a compact set lying inside the chart, with the frontier in
its interior and maximum-norm diameter less than half the side. It uses
the heat, Gaussian domination, pair and chart moment estimates and the
zero-field and tilted reference laws. [BoundedSmears.lean](QuarticField/BoundedSmears.lean)
gives joint limits of finite lists with bounded continuous bulk tests.
The sharp trace uses one countable family with approximations from either
side. The empty bounded domain admits constant predictions.

**Prediction, Section 4.** [GridRows.lean](QuarticField/GridRows.lean)
uses a nonempty frontier in a closed maximum-norm ball of radius R about
zero and side greater than 8(R+1). Its Taylor hypothesis concerns the
Euclidean distance in a small tube. The barrier uses an auxiliary
maximum-norm distance. For the same pinned kernel, increasing the capped
radius decreases the negative-power weight and increases the right-hand
side. `Surface.grid_collar_euclidean` gives the bound with the periodic
Euclidean distance plus a, capped at 1. `Surface.grid_rows_euclidean`
gives the row bound (1 + A/√k)/k on this layer for all k above a fixed
threshold and then sufficiently fine mesh depending on k. The lower bound
b/(distance + a) requires distance + a at most η/k. `Surface.grid_rows` also gives the distance moment.

The proof then takes a different route from Proposition 4.1. Disjoint smooth
bumps on a separated net leave gaps. Each site needs a nearby bump with
enough mass, even if the bump vanishes at that site. This gives coercivity on
the subspace of zero weighted bump means. The proof of `NetRisk.risk_estimates`
uses the actual row estimates, conditional variance and independent
projected Gaussian noise. Here the frontier is nonempty and the closed ball
of radius R contains the entire closure of the domain, with side greater
than 8(R+1). It gives the finite prediction required for the
determining ramps. It does not prove the full assertion for hard partitions,
every smooth cylinder, locally uniform predictor convergence and all three
displayed bounds of Proposition 4.1.

**Conditional laws, Sections 5 and 6.** A common bounded continuous
approximation works at the finite mesh and in the limit. The neighborhood
for comparison is fixed before sending the accuracy to zero.
`Prediction.selected_conditional` compares the two tori at the same selected
meshes. Its exterior tests avoid every periodic copy of the closed domain
at the actual side. The enlarged family is used before choosing a version
of the trace. `FixedSideLaws.resampling` gives consistent transitions for
each such limit. `Mesh.growing_dlr` treats growing sides separately.
`Mesh.converse` uses separation in finite lists of expectations and diagonal
approximation by admissible mixtures to recover all locally normal solutions.

The raw space of assignments to every test has an uncountable index set.
Equality of individual conditional probabilities is an eventwise statement.
[KernelVersions.lean](QuarticField/KernelVersions.lean) compares versions
simultaneously via a countable code for genuine restrictions. A competing
version must represent such laws almost everywhere under one sufficiently
large enclosing dyadic reference or one box limit, and satisfy the conditional
identity under a sufficiently large enclosing reference.
Its common exceptional trace set can depend on the domain and the pair of
versions. Measurable changes there that leave a Markov kernel preserve the
conditional equations. The compared uniqueness statement uses genuine
restriction laws at every trace. The more general version is a library result. [Retention.lean](QuarticField/Retention.lean) distinguishes
eventwise retention from simultaneous retention on realizations by actual
distributions. For uniqueness, `BoundaryCost.influence` combines the surface
cost and concentration estimates. `BoundaryCost.unique_of_cost` compares
the approximations through a common inner cube. The lower bound is
`BoundaryCost.gap_nonneg`. The inputs `SurfaceCost` and `Concentration`
to the upper bound are obtained in [SurfaceCost.lean](QuarticField/SurfaceCost.lean)
and [PeriodicMean.lean](QuarticField/PeriodicMean.lean) using the finite comparison,
the response estimates and the uniqueness alternative.

**The phase boundary and endpoints, Sections 7 and 8.** The threshold is
the infimum of a nonempty set bounded below. `Critical.inner_cube` and the
estimates on the remaining small sides give a single fine-mesh threshold
for all even sides. The critical pair inputs are lattice estimates. Passing
to the continuum field at zero applied field, proving uniqueness at the critical mass and proving
divergence of the translation integral are deductions in the library.
Below criticality at zero field an invariant pair supplies the lower bound for the
mean in the greatest state.

`Mesh.deterministic` splits finite convex combinations by a determining
test. A nontrivial limiting split would contradict extremality. A diagonal
selection gives deterministic pins. `Endpoints.invariant` translates
the uncut approximating cubes by lattice vectors representing dyadic shifts,
uses the order in both directions and passes to all shifts.
At zero field `ExtremalApprox.neg` exchanges the signs along the common sequence.
`Endpoints.opposite` uses integrability, order and translation invariance
to identify the opposite nonzero means of those endpoints below the critical
mass at zero field.
`ExtremalApprox.real_radius` uses the actual cut law on the strict open cube
of radius R. It bounds the minus mesh liminf and plus mesh limsup by the corresponding quantities
at integer radii with a buffer
and squeezes as R tends to infinity.

**Unbounded domains, Section 9.** `RoundDomain.completion` gives a bounded
completion on a prescribed ball. `ExtremeScreen` compares the signed
observations on the original domain. On the noisy coordinates the proof
uses the actual projected drift, two cutoff commutator estimates and the
distance moment. `GridEquilibrium.local_averages` bounds the cost of
discarding distant coordinates. For each bounded completion with nonempty frontier and each positive integer
radius R, on sufficiently large dyadic sides each natural M selects a list
of smooth smears before the observable is chosen. For each unit-bounded
sensitive family with sensitivity constant between 0 and M, the squared
error is eventually at most 1/(M+1). The predictors are bounded and Lipschitz
in the observation vector with a constant independent of mesh at fixed M.
This proves localization with smooth retained coordinates near a buffered
cube. It leaves out the literal statement of Lemma 9.2 for hard patches
inside an arbitrary relatively open neighborhood at every sufficiently
large k. The concluding conditional independence is proved separately for
each ordered endpoint.

## Inputs and where they enter

The hypotheses are mathematical propositions, including the fields of
`PhaseInputs` and `NetRisk.Estimates`. The following references explain
their uses. The letter J denotes D. Goel, [Above the Critical Mass, 3D
Quartic Quantum Fields Consist Only of Particles and Obey the Plane Markov
Property](https://doi.org/10.5281/zenodo.25626987), version 1.

- `spin`, `pair`, `four`, `add`, `mean`, `gaussian` and `GHS`. The signed
  covariance comparison is [Bauerschmidt and Dagallier, Proposition 2.4](https://arxiv.org/abs/2202.02295).
  The ferromagnetic comparisons use Griffiths and Ginibre, the continuous
  spin approximation of Simon and Griffiths, the Lebowitz inequality and
  the Griffiths–Hurst–Sherman concavity inequality. The concavity rays are
  nonnegative. Gaussian domination uses the finite periodic infrared
  inequality of Fröhlich, Simon and Spencer, Section 2. Removing bonds
  retains the original site diagonal. In `PairInequalities.four` the lower
  bound uses Griffiths positivity and the upper bound uses the four-point
  inequality, both after spin approximation. See Ginibre (1970, pp. 310–328),
  Simon and Griffiths (1973, Theorems 1–2), Ellis, Monroe and Newman (1976,
  pp. 167–182), Lebowitz (1974, pp. 87–92), and Fröhlich, Simon and Spencer
  (1976, Section 2). DSS and the original Ising GHS paper in the bibliography
  give historical context. For the signed covariance and concavity inputs
  use the quartic versions cited here.
- `small`, `dir`, `corners`, `thin`, `insertion`, `InteriorMean`,
  `Heat.LineEstimate`, `exit`, `skel` and `lower`. J, Lemmas 4.1–4.3,
  Lemma 4.5, Propositions 4.7–4.8, Lemmas 5.2, 6.1, 6.2 and 8.2 supply
  the Green, cube, flux, corner, insertion, response, skeleton and
  Simon–Lieb estimates. The contour bound uses a displacement of the
  reciprocal regularized diffusion length. For every positive time t the
  exponential cost is bounded uniformly because t/(t+a²) ≤ 1 and the
  contour displacement multiplied by a is at most one. For the thin shell choose
  the radius first, then its subscale, then a fine mesh. For
  `InteriorMean` choose any sufficiently small dyadic distance at most
  1/2 in J, Proposition 4.8. It is the lower bound on distance to the
  pins that must be small. The center of this box is 1/2 from its nearest
  pinned face.
- `chart` and `modes`. [Peroni and Weber, version 2](https://arxiv.org/abs/2612.37339v2),
  Lemma 1.11 (1.27) for finite-volume chart moments at both signs,
  every mass and every even side, and
  (1.20) in the proof of Theorem 1.1 for smooth modes, Theorem 1.2 and (2.9)
  for the side condition, (1.3), (2.8) and (2.12) for conventions. Use a single mass
  interval (u+1,u+2) on sufficiently large dyadic reference sides subject
  to the exponential bound in `SmoothModes`. Full convergence at arbitrary
  fixed mass is deduced in `ReferenceTheorem.lean`. The coupling in those
  conventions is four times the quartic coefficient and the mass parameter
  is shifted by one.
- `zhao`, `scales` and `pairs`. [Zhao](https://doi.org/10.5281/zenodo.25449305),
  Proposition 2, (2.3)–(2.5), (3.1)–(3.3), (3.9), (3.12)–(3.13)
  and (6.2). Use q = a^(3/2) times the physical spin and g = 4λ.
  The adjusted critical mass is the bare critical mass minus the
  counterterm minus one. A mass decrement leaves the counterterm unchanged. The phase windows allow a mesh cutoff depending on the
  large fixed side. The differential inequality (2.5) uses a finite grid
  with a ≤ 1 and even side-to-mesh ratio. Its constant is uniform in
  the mass and grid. The squared nonzero-mode sum in (2.4) uses the
  smaller of the susceptibility and the inverse-frequency-squared
  bound. Splitting at the side divided by the square root of susceptibility
  gives the required square-root estimate. If the splitting index is below
  one, the entire nonzero sum is bounded by a constant times the side,
  which suffices. The zero mode gives the spatial second moment.
- `tubes`. The regularity of the nearest-point projection for compact C²
  hypersurfaces gives a C¹ normal along the projection, hence bounded
  second derivatives of signed distance on a smaller closed tube. See
  [Foote, Regularity of the distance function (1984, pp. 153–155)](https://persweb.wabash.edu/facstaff/footer/Papers/RegOfDistFun.pdf).
  On an axis segment of length at most half the distance, the side stays
  fixed. Taylor's estimate then gives `TubularDistanceTaylor` with a
  uniform quadratic remainder. The discrete barrier is proved in Lean.

## Two finite-dimensional reductions used as hypotheses

These paragraphs explain the precise forms assumed in the library. The
reductions themselves have not been formalized.

### Weighted conditional variance, `Inputs.FibreBL`

The starting inequality is Brascamp and Lieb's variance inequality, as
stated in [Carlen, Cordero-Erausquin and Lieb, equation (1.3)](https://arxiv.org/pdf/1106.0709#page=2).
Compare the conditional application in J after Proposition 10.2.

Rescale each coordinate yᵢ to xᵢ = √mᵢ yᵢ. The quadratic norm becomes
Euclidean. The observation matrix has entries √mᵢ bⱼᵢ. Split orthogonally
into the kernel and its complement. On the complement the observation
maps invertibly onto its image, including for dependent rows. The linear
change of variables has constant Jacobian, so Fubini gives the density on
each affine fibre, proportional to the original density in these coordinates.

On the fibre let V be minus the logarithm of that density. In every
nonzero tangent direction its second derivative is bounded below by κ
times the squared length at every point of the line. The first derivative
is assumed to exist. A missing second derivative would have Lean's default
value zero, excluded by strict positivity in such a direction. The mean
value theorem now gives convexity after subtracting κ times half the
squared norm. A supporting affine minorant of this convex remainder gives
an integrable Gaussian majorant for the density. The normalizing integral
is strictly positive.

The difference bound gives Lipschitz constant at most L√(∑mᵢ) in the
rescaled coordinates by Cauchy–Schwarz. Restriction to a fibre preserves
that bound. Smooth the convex remainder with an even compactly supported
approximate identity and put back the quadratic. This preserves the
curvature bound and affine minorant. Smooth the observable preserving
its Lipschitz and absolute bounds. Apply the smooth variance inequality
and pass to normalized integrals by dominated convergence. The resulting
bound is L²(∑mᵢ)/κ. The conditional mean is the ratio of two measurable
parameter integrals on the closed image. Extend it by zero off that image
and integrate the variance bound. A point fibre has zero variance.
With zero observation the predictor is the ordinary mean.

In the application, [FibreVariance.lean](QuarticField/FibreVariance.lean)
restricts to the positive masses, uses noise precision k mᵢ and establishes
curvature on the kernel using the proved row and covering estimates. The
linear-fibre inequality is the background input for all three results.

### Conditional equilibrium, `Inputs.FibreEquilibrium`

Compare the synchronous coupling in J, Lemma 10.4. For the finite-dimensional
diffusion facts see
[Durmus and Moulines, Section 2, H1–H2 and Proposition 1](https://arxiv.org/pdf/1605.01559#page=5).
The following reduction uses the continuous diffusion, with a change of
time. The combined theorem assumes this input for the entire conjunction. It is
used for the spatial deduction. The separate proof of the bounded-domain
and phase results omits it. FibreEquilibrium requires laws satisfying the tested conditional
identity and, for each pair of base points, processes starting at zero
almost surely. They have the stated equilibrium limits and almost-everywhere
strong measurability at each nonnegative time. The difference is almost
surely right-continuous at zero and satisfies the given differential equation
for positive times.

The linear isometry ι has adjoint π, so πι is the identity and Q = I − ιπ
projects orthogonally onto the kernel of π. Push the observation Y forward
first. For x = U⁻¹Y the density is proportional to p(Ux). Write x = ιz + u
with u in that kernel. Constant Jacobians cancel on normalization. The
conditional law at z is the law of u, regarded as a measure on the ambient
space. Integration in these coordinates gives the tested identity even
when the original sample space has no regular conditional probabilities.

The directional derivative assumption at every base point and the
Lipschitz bound on G give a first-order expansion of log p(Ux) with
remainder bounded by (3k/2) times squared displacement. Thus the
gradient is kG. The fibre potential V at z has intrinsic gradient
−kQG(ιz+u). Dissipativity gives strong convexity with constant ka and
the gradient has Lipschitz constant at most 3k. Quadratic growth gives
finite positive fibre mass and finite moments at each z. The normalized
integrals give one measurable choice for bounded continuous tests.

Run the overdamped diffusion with drift −∇V and noise coefficient √2 at
time t/k. The rescaled drift is QG and the noise coefficient is √(2/k).
The invariant law has density proportional to exp(−V). Coupling a zero
start with a stationary start gives convergence by contraction at rate a.
For each pair of base points start both displacements at zero on the same
Wiener space with the same noise. Subtracting the integral equations
cancels the noise. The remaining integrand is continuous, hence the
difference has the stipulated derivative at every positive time almost
surely for that pair. In dimension zero take constant zero displacements.

[GridDynamics.lean](QuarticField/GridDynamics.lean) and
[FibreEquilibrium.lean](QuarticField/FibreEquilibrium.lean) establish the
model-specific projection and drift estimates. The drift comparison,
commutators, distant sensitivity and limiting prediction estimates are
deductions in the library.

## Verification

Mathlib provides the measure and integration theory, topology, functional
analysis, finite-dimensional calculus, probability kernels and tactics.
The library builds with the pinned Lean and Mathlib versions.
`PrintAxioms.lean` prints the types and axiom dependencies of the comparison
targets. The three standard axioms are propositional extensionality,
classical choice and the soundness of quotients. The audit does not
discharge the hypotheses in those types.

`RegistryChallenge.lean` presents the definitions and three comparison
questions independently, with their proof bodies left open.
`comparator.json` names these declarations and the solution module.
Comparator checks the solution against those Lean statements. The standard
run used Lean's default kernel. Separate checks on the same exported
declarations used Lean's paranoid checker, lean4lean, con-leche, con-ron
and the bundled and standalone versions of nanoda. Those two nanoda runs
use different versions of the same checker. Matching
the statements to the paper also requires reading the definitions,
quantifiers and hypotheses.

Copyright (C) Dave Goel 2026–now. All rights reserved.
