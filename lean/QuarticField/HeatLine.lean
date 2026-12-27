-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import QuarticField.Fourier
public import QuarticField.Resolvent

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology
namespace QuarticField

namespace Heat
open Real

def continuousLine (t x : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ p : ℝ, cos (p * x) * exp (-(t * p^2))

def kernel (n : ℕ) (t : ℝ) (z : Site) := ∏ i, line n t (z i)

def continuum (t : ℝ) (z : Space) := ∏ i, continuousLine t (z i)

def potential (z : Space) := ∫ t in Ioi (0:ℝ), exp (-t) * continuum t z

def images (n s : ℕ) (z k : Site) : Site := z + (period n s) • k
def translate (s : ℕ) (z : Space) (k : Site) : Space :=
  z + (side s : ℝ) • (fun i => (k i : ℝ) : Space)

def periodized (s : ℕ) (z : Space) := ∑' k : Site, potential (translate s z k)

end Heat

end QuarticField
end
