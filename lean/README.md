<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator matched the Lean statements.**

All three main theorems are proved given the cited results and explicit inputs listed below. These inputs are not proved here. There are zero custom Lean axioms. The literal hard-partition assertions of Proposition 4.1 and Lemma 9.2 are not formalized.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The kernel checked the proofs against their Lean types. | passed |
| nanoda | An independent checker verified the exported proofs. | passed |
| Comparator | The proved theorems match the stated Lean declarations. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_3d-quartic-field-boundary-trace/
<!-- LIVE-LINKS-END -->

# The Boundary Trace Determines the Interior Law of the 3D Quartic Quantum Field at Every Mass

Theorem numbers as in version 1 of the paper.
The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_3d-quartic-field-boundary-trace).

## What follows from the hypotheses

The field has positive quartic coupling and arbitrary real mass and applied field.
The domains are open with locally C² boundary, lying locally on one side
of the boundary. In Theorem 1.1 they are bounded. Box limits use uncut
spins on exhausting lattice cubes as the mesh a tends to zero. Mixtures
of nearest exterior pins are allowed, with absolute values at most 1/a
almost surely. A locally normal law is locally absolutely continuous with
respect to enclosing reference laws.

For each bounded domain of this class the trace consists of countably many surface
observations, recoverable from either open side. One trace and interior
kernel serve all sufficiently large enclosing dyadic reference tori and all
box limits. Conditioning uses the periodic open exterior on a torus.
The trace is also readable for locally normal laws.

| Paper | Lean conclusion | Scope |
| --- | --- | --- |
| Theorem 1.1 | `BoundedMarkov` | A common interior kernel, uniqueness up to common trace null sets and almost sure consistency for nested domains. Box limits exist and coincide with the locally normal solutions of the conditional equations. The upper and positive lower density bounds relative to a fixed enclosing reference hold uniformly over solutions for each fixed bounded region. Nonzero field or uniformly bounded susceptibility gives uniqueness. |
| Theorem 7.1 | `PhaseBoundary` | Uniform zero-field susceptibility holds exactly above a finite critical mass. At zero field there is uniqueness at and above the threshold and coexistence of invariant states with opposite nonzero means below. At criticality and zero field fix two nonnegative smooth compactly supported tests of integral one. Translate the second by z. For sufficiently large R equal to the maximum norm of z, their covariance is at least c R^(−3/2) and at most C/R, with positive constants. Its integral over translations diverges. |
| Theorem 9.1 | `UnboundedMarkov` | For each such domain, bounded or unbounded, the two restrictions are conditionally independent given the sharp trace under the least and greatest states separately, hence also in the unique state. The conditional laws on an unbounded domain may depend on the state. |

The compared statement uses kernels giving laws of genuine restrictions at
every trace. For each member of the reference and box family, any two such
valid kernels agree almost everywhere under its trace law.
On the raw product of test coordinates the proof distinguishes equality for
each event from simultaneous equality of the kernels. A further library result allows a competing Markov kernel supported on
genuine restrictions almost surely under one sufficiently large enclosing
dyadic reference or one box limit, and satisfying the conditional identity
under a sufficiently large enclosing reference. It gives a single
measurable exception common to the family for that domain and version.
Changing a kernel there must still give a measurable Markov kernel. See [the proof guide](WHAT_TO_READ.md).

## What is assumed

The named external estimates and the two background reductions are explicit
inputs. Lean does not prove them in this package. There are no additional
axiom declarations. The hypothesis types and all fields are in
[Definitions.lean](QuarticField/Definitions.lean).

- `PhaseInputs` includes the signed covariance comparison and Griffiths
  inequalities, Lebowitz's inequality, monotonicity under added bonds and
  source enlargement, Gaussian domination, small-cube pair estimates,
  Dirichlet columns, chart exponential moments, high-mass smooth modes,
  Zhao's critical, susceptibility and phase-window estimates, and the
  corner, insertion and thin-box estimates.
- `GHS` and `InteriorMean` give the concavity and interior magnetization
  bounds. `Heat.LineEstimate` is a one-dimensional heat-kernel bound.
- `NetRisk.Estimates` supplies the tubular distance expansion, Simon–Lieb,
  the first skeleton inequality, a short-distance Green bound and
  `FibreBL`, a weighted conditional form of Brascamp–Lieb. All three main
  results use this package.
- `FibreEquilibrium` supplies a tested conditional-law identity and paired
  trajectories with equilibrium limits and a specified difference equation.
  Synchronous Langevin coupling gives these properties. The combined theorem
  takes this hypothesis and uses it to prove spatial separation. Theorems
  1.1 and 7.1 also have a proof without this hypothesis.

Both fibre hypotheses use standard reductions. The
[guide](WHAT_TO_READ.md) derives their forms from the stated background
results. These reductions are outside the Lean proofs. The sources give the
underlying inequalities and diffusion facts.

## Comparison and further results

`QuarticField.main_from_estimates` proves the combined result with the
parameter-dependent hypotheses supplied for every parameter.
`QuarticField.bounded_and_phase_from_estimates` proves Theorems 1.1 and 7.1
at one parameter. `LatticeGibbs.Quartic.isProbabilityMeasure_gibbsMeasure`
is included solely to normalize the finite law in the definitions.
[CLAIM_MAP.tsv](CLAIM_MAP.tsv) separates these comparison targets from
library results.

The library also treats subsequential limits at other enclosing fixed even
sides, constructs deterministic approximations to every extreme state,
and proves translation invariance of both ordered endpoints. Their means
are opposite and nonzero below the critical mass at zero field. For increasing cylinders the mesh liminf with minus pins and the mesh limsup
with plus pins tend to the cylinder expectations in the least and greatest
states respectively as the real cube radius grows.
The common diagonal mesh sequence for cut and uncut boxes uses integer radii.
The susceptibility
criterion uses every even side. Full reference convergence is used only on
sufficiently large dyadic sides.

**Scope of the auxiliary results.** In Sections 4 and 9 the proof uses determining
cylinders and surface smears against smooth bumps with pairwise disjoint
supports, without division by patch area. The literal hard-partition
statements of Proposition 4.1 and Lemma 9.2, including all their intermediate
predictor limits and rates, are outside this formalization. The trace sampling
estimates use a compact set in the chart of maximum-norm diameter less than
half the side. The collar and row estimates use a nonempty frontier inside
a closed maximum-norm ball about zero of radius R with
side greater than 8(R+1). Selection, sharing and nearest projection use
Euclidean distance. A maximum-norm weight enters an intermediate estimate.

## How to verify

Install Lean 4.37.1 with Elan on Linux. Use the pinned Mathlib dependency and
the sandbox tools required by Lake Comparator. From this directory run

```sh
./scripts/check.sh
```

The script builds the library, inspects the theorem statements and axioms,
and compares the proofs with [RegistryChallenge.lean](RegistryChallenge.lean)
using [comparator.json](comparator.json). Its three open proof bodies are
the comparison questions. All solution proofs are in the library. The
success message from Comparator is `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
