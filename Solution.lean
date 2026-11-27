module

public import BinaryFourier.FourierTheorem
public import BinaryFourier.YoungTheorem

/-! Proof declarations compared against the independent source statements in Challenge. -/

public section
open scoped ENNReal
namespace BinaryFourier

theorem theorem_1 (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (HasSynthesis p q ↔ fourierRange p q) ∧ (HasRestriction p q ↔ fourierRange p q) :=
  fourier_characterization p q hp hq

theorem theorem_6 (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HasYoung p q ↔ youngRange p q := young_characterization p q hp hq

end BinaryFourier
