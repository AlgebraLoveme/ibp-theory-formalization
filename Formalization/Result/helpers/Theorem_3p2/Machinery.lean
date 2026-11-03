module
public import Formalization.Axioms
public import Formalization.Definition
public import Formalization.Result.Lemma_Bp1
public import Mathlib
public import Formalization.ReadableNotation

-- Export-only notation: expands to original projections; no new mathematical declarations.
open scoped
  ReadableNotation.boxEndpoints

public section

namespace Theorem_3p2.Machinery

-- HumanLean:machinery_begin
lemma layer_endpoints {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j) :
    boxEndpoints(Definition.boxes c r (fun z => A.mulVec z)) =
      (A.mulVec c - (A.map abs).mulVec r, A.mulVec c + (A.map abs).mulVec r) := by
  apply Prod.ext
  · funext i
    exact (Lemma_Bp1.Machinery.row_extrema
      (A i) c r hr).left
  · funext i
    exact (Lemma_Bp1.Machinery.row_extrema
      (A i) c r hr).right

lemma endpoint_center {n : ℕ} (c r : Fin n → ℝ) :
    (fun i => ((c + r) i + (c - r) i) / 2) = c := by
  funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma endpoint_radius {n : ℕ} (c r : Fin n → ℝ) :
    (fun i => ((c + r) i - (c - r) i) / 2) = r := by
  funext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

lemma absolute_mulVec_nonneg {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j) : ∀ i, 0 ≤ (A.map abs).mulVec r i := by
  intro i
  change 0 ≤ Finset.univ.sum (fun j => |A i j| * r j)
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (hr j))

-- HumanLean:machinery_end

end Theorem_3p2.Machinery
