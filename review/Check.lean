import Spec.Match

/- Extra type checks for review. No part of the proof imports this file. -/
namespace Review
noncomputable section
open BrownThree

-- Read the closed formula directly from the independently specified matrix.
open PowerSeries in
example :
    X^3 * (PowerSeries.mk (fun k =>
      if k % 2 = 0 then ((BrownSpec.C₃ (k / 2)).rank : ℚ) else 0) : ℚ⟦X⟧) =
      (X^3 * (1-X^2)⁻¹)^3 -
        2 * (X^3 * (1-X^2)⁻¹) * (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹) := by
  have h := BrownSpec.solved
  unfold BrownSpec.Claim at h
  exact h.trans (depth_three_coeff oddSeries cuspSeries)

-- The nested action reverses the rows. The column order stays fixed.
private def colIndex (n : ℕ) : Idx n ≃ BrownSpec.Composition (n+3) :=
  (positiveIndex n).trans (BrownSpec.index (n+3)).symm

private def rowIndex (n : ℕ) : Idx n ≃ BrownSpec.Composition (n+3) :=
  (mirror n).trans (colIndex n)

private theorem entry {n : ℕ} (u v : Idx n) :
    BrownSpec.C₃ (n+3) (rowIndex n u) (colIndex n v) = brownC n u v := by
  rw [BrownSpec.entry]
  simp only [rowIndex, colIndex, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact brown112_entry (mirror n u) v

-- Test the left kernel on row vectors in Brown's own coordinates.
example (n : ℕ) (r : BrownSpec.Composition (n+3) → ℚ) :
    (BrownSpec.C₃ (n+3)).vecMulLinear r = 0 ↔
      (r ∘ rowIndex n) ∈ vp n ⊔ pv n := by
  have eq : (BrownSpec.C₃ (n+3)).vecMulLinear r ∘ colIndex n =
      (brownC n).vecMulLinear (r ∘ rowIndex n) := by
    funext v
    simp only [Function.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    rw [← (rowIndex n).sum_comp (fun i => r i * BrownSpec.C₃ (n+3) i (colIndex n v))]
    simp only [entry]
  rw [← (depth_three_kernel n).1, LinearMap.mem_ker, ← eq]
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    funext i
    obtain ⟨v, rfl⟩ := (colIndex n).surjective i
    exact congrFun h v

end
end Review
