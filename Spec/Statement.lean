import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! Independent statement of the matrix problem in Brown, §11.
    This file imports only mathlib. Each action below is one sum over
    positions, with the selected position omitted from the inner tuple. -/
namespace BrownSpec
noncomputable section

/-- Ordered compositions of M into three positive integers. -/
abbrev Composition (M : ℕ) :=
  {u : Fin 3 → Fin (M+1) // (∀ i, 0 < (u i).val) ∧ ∑ i, (u i).val = M}

/-- The action of the monomial of degree 2*m, just above (11.2).
    The left boundary value is 0, the right boundary is the last variable.
    Fin.succAbove enumerates all positions except i, in order. -/
def ihara {R : Type} [CommRing R] {d : ℕ} (m : ℕ)
    (g : (Fin d → R) → R) (x : Fin (d+1) → R) : R :=
  ∑ i : Fin (d+1),
    ((x i - (if i = 0 then 0 else x (i-1))) ^ (2*m) -
     (x i - (if i = Fin.last d then x i else x (i+1))) ^ (2*m)) *
    g (x ∘ i.succAbove)

/-- The right-nested polynomial. Positions 2, 1, 0 correspond to m₃, m₂, m₁. -/
def polynomial {M : ℕ} (u : Composition M) : MvPolynomial (Fin 3) ℚ :=
  ihara (d := 2) (u.val 2).val
    (ihara (d := 1) (u.val 1).val (fun x => x 0 ^ (2*(u.val 0).val))) MvPolynomial.X

/-- The coefficient matrix of (11.2), with both tuples in the original order. -/
def C₃ (M : ℕ) : Matrix (Composition M) (Composition M) ℚ :=
  Matrix.of fun u v =>
    (polynomial u).coeff (Finsupp.equivFunOnFinite.symm (fun i => 2*(v.val i).val))

open PowerSeries

/-- The inner power series variable counts weight, the outer one counts depth. -/
def depthThree : ℚ⟦X⟧ :=
  coeff 3 (invOfUnit (1 - C (X^3 * (1-X^2)⁻¹ : ℚ⟦X⟧) * X +
    C (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹ : ℚ⟦X⟧) * X^2) 1)

/-- Sum over compositions with the weight 2*M+3. -/
def Claim : Prop :=
  X^3 * (PowerSeries.mk (fun k =>
    if k%2=0 then ((C₃ (k/2)).rank : ℚ) else 0) : ℚ⟦X⟧) = depthThree

end
end BrownSpec
