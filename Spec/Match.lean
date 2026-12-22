import Spec.Statement
import BrownComplete

/-! Identify the independent sum over omitted positions with the concrete
    depth-three polynomial, then transfer the rank and series theorems. -/
namespace BrownSpec
noncomputable section
variable {M : ℕ}

def index (M : ℕ) : Composition M ≃ BrownThree.Parts M where
  toFun u :=
    ⟨(u.val 0).val, (u.val 1).val, (u.val 2).val,
      ⟨u.property.1 0, u.property.1 1, u.property.1 2⟩,
      by simpa only [Fin.sum_univ_three] using u.property.2⟩
  invFun u :=
    ⟨![⟨u.a, by have := u.total; omega⟩,
       ⟨u.b, by have := u.total; omega⟩,
       ⟨u.c, by have := u.total; omega⟩],
       by
         constructor
         · intro i
           fin_cases i
           · exact u.pos.1
           · exact u.pos.2.1
           · exact u.pos.2.2
         · rw [Fin.sum_univ_three]
           exact u.total⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private theorem sum_two {R : Type} [CommRing R] {m : ℕ} (h : 0 < m)
    (g : (Fin 1 → R) → R) (x : Fin 2 → R) :
    ihara m g x =
      (x 0 ^ (2*m) - (x 0-x 1) ^ (2*m)) * g (x ∘ (0 : Fin 2).succAbove) +
      (x 1-x 0) ^ (2*m) * g (x ∘ (1 : Fin 2).succAbove) := by
  rw [ihara, Fin.sum_univ_two]
  change ((x 0-0) ^ (2*m) - (x 0-x 1) ^ (2*m)) * _ +
    ((x 1-x 0) ^ (2*m) - (x 1-x 1) ^ (2*m)) * _ = _
  rw [sub_zero,sub_self,zero_pow (by omega : 2*m ≠ 0),sub_zero]

private theorem sum_three {R : Type} [CommRing R] {m : ℕ} (h : 0 < m)
    (g : (Fin 2 → R) → R) (x : Fin 3 → R) :
    ihara m g x =
      (x 0 ^ (2*m) - (x 0-x 1) ^ (2*m)) * g (x ∘ (0 : Fin 3).succAbove) +
      ((x 1-x 0) ^ (2*m) - (x 1-x 2) ^ (2*m)) * g (x ∘ (1 : Fin 3).succAbove) +
      (x 2-x 1) ^ (2*m) * g (x ∘ (2 : Fin 3).succAbove) := by
  rw [ihara, Fin.sum_univ_three]
  change ((x 0-0) ^ (2*m) - (x 0-x 1) ^ (2*m)) * _ +
    ((x 1-x 0) ^ (2*m) - (x 1-x 2) ^ (2*m)) * _ +
    ((x 2-x 1) ^ (2*m) - (x 2-x 2) ^ (2*m)) * _ = _
  rw [sub_zero,sub_self,zero_pow (by omega : 2*m ≠ 0),sub_zero]

theorem polynomial_eq (u : Composition M) :
    polynomial u = BrownThree.nested112 (index M u) := by
  unfold polynomial
  rw [sum_three (u.property.1 2)]
  simp only [sum_two (u.property.1 1)]
  rfl

theorem entry (u v : Composition M) :
    C₃ M u v = BrownThree.brown112 M (index M u) (index M v) := by
  have he : (fun i => 2*(v.val i).val) =
      ![2*(index M v).a, 2*(index M v).b, 2*(index M v).c] := by
    funext i
    fin_cases i <;> rfl
  rw [C₃,Matrix.of_apply,polynomial_eq,he]
  rfl

theorem rank_eq (M : ℕ) : (C₃ M).rank = (BrownThree.brown112 M).rank := by
  have h : C₃ M = (BrownThree.brown112 M).submatrix (index M) (index M) := by
    ext u v
    exact entry u v
  rw [h, Matrix.rank_submatrix]

theorem solved : Claim := by
  unfold Claim depthThree
  simp only [rank_eq]
  exact BrownThree.brown112_depth_three

open PowerSeries

theorem weight (M : ℕ) : ((C₃ M).rank : ℚ) = coeff (2*M+3) depthThree := by
  have t := congrArg (coeff (2*M+3)) (show
      X^3 * (PowerSeries.mk (fun k =>
        if k%2=0 then ((C₃ (k/2)).rank : ℚ) else 0) : ℚ⟦X⟧) = depthThree from solved)
  rw [coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel,coeff_mk,
    ite_eq_left (by omega),show 2*M/2=M by omega] at t
  exact t

theorem rank_explicit (n : ℕ) :
    (C₃ (n+3)).rank + 2 * (∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      if 2*b + 3*c + 3 ≤ n then 1 else 0) = (n+2).choose 2 := by
  rw [rank_eq]
  exact BrownThree.brown112_rank_explicit n

#print ihara
#print polynomial
#print C₃
#print depthThree
#print Claim
#check solved
#check weight
#check rank_explicit
#print axioms BrownSpec.polynomial_eq
#print axioms BrownSpec.entry
#print axioms BrownSpec.rank_eq
#print axioms BrownSpec.solved
#print axioms BrownSpec.weight
#print axioms BrownSpec.rank_explicit

end
end BrownSpec
