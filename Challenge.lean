module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Operators and exponent ranges in Crmarić–Kovač–Shiraki, arXiv:2507.01359v1.
Binary and ternary coordinates retain their natural values under integer addition. -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace BinaryFourier

abbrev Cube (d : ℕ) := Fin d → Fin 2
abbrev SumCube (d : ℕ) := Fin d → Fin 3
abbrev Torus (d : ℕ) := UnitAddTorus (Fin d)

def embed {d : ℕ} (x : Cube d) : Fin d → ℤ := fun i => ((x i).val : ℤ)

def haar (d : ℕ) : Measure (Torus d) :=
  Measure.pi fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The finite counting-measure norm, with a maximum at infinity. -/
def cubeNorm {α : Type} [Fintype α] [MeasurableSpace α] (p : ℝ≥0∞) (f : α → ℂ) : ℝ≥0∞ :=
  eLpNorm f p Measure.count

def synthesis {d : ℕ} (f : Cube d → ℂ) (ξ : Torus d) : ℂ :=
  ∑ x, f x * UnitAddTorus.mFourier (-(embed x)) ξ

def restriction {d : ℕ} (g : Torus d → ℂ) (x : Cube d) : ℂ :=
  UnitAddTorus.mFourierCoeff g (embed x)

def convolution {d : ℕ} (f g : Cube d → ℂ) (z : SumCube d) : ℂ :=
  ∑ x : Cube d, ∑ y : Cube d,
    if ∀ i, (x i).val + (y i).val = (z i).val then f x * g y else 0

def reciprocal (p : ℝ≥0∞) : ℝ := (p⁻¹).toReal

def conjugateExp (p : ℝ≥0∞) : ℝ≥0∞ := ENNReal.conjExponent p

def centralBinomial (q : ℝ) : ℝ := Real.Gamma (q + 1) / Real.Gamma (q / 2 + 1) ^ 2

def fourierRange (p q : ℝ≥0∞) : Prop :=
  (if q = ⊤ then 1 else if 2 ≤ q then
     Real.logb 2 (centralBinomial q.toReal) / q.toReal else 1 / 2) ≤ reciprocal p

def youngRange (p q : ℝ≥0∞) : Prop :=
  (if q = ⊤ then 1 / 2 else
    Real.logb 2 ((2 : ℝ) ^ q.toReal + 2) / (2 * q.toReal)) ≤ reciprocal p

def HasSynthesis (p q : ℝ≥0∞) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ f : Cube d → ℂ, eLpNorm (synthesis f) q (haar d) ≤ cubeNorm p f

def HasRestriction (p q : ℝ≥0∞) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ g : Torus d → ℂ, MemLp g (conjugateExp q) (haar d) →
    cubeNorm (conjugateExp p) (restriction g) ≤ eLpNorm g (conjugateExp q) (haar d)

def HasYoung (p q : ℝ≥0∞) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ f g : Cube d → ℂ,
    cubeNorm q (convolution f g) ≤ cubeNorm p f * cubeNorm p g

/-- Theorem 1, equivalence of (i), (ii), and (iii). -/
theorem theorem_1 (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (HasSynthesis p q ↔ fourierRange p q) ∧ (HasRestriction p q ↔ fourierRange p q) := by
  sorry

/-- Theorem 6, equivalence of (i) and (ii). -/
theorem theorem_6 (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HasYoung p q ↔ youngRange p q := by
  sorry

end BinaryFourier
