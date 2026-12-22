import BrownComplete

/- The signatures below have no OrdinaryResults argument. The examples
   guard against even implicit mathematical hypotheses being introduced. -/
open BrownThree

example : ∀ n, Module.finrank ℚ (vp n) = countOS n := period_dimension
example : ∀ n, Function.Injective (bracket n) := bracket_injective
example : ∀ n, inner n = LinearMap.range (bracket n) := bracket_exact
example : ∀ n, OrdinaryResults n := ordinary_results
example : ∀ n, (C₃ (2*n+9)).rank + 2 * countOS n = (n+2).choose 2 := depth_three_original

open PowerSeries in
example : (PowerSeries.mk (fun N => ((coefficientMatrix N).rank : ℚ)) : ℚ⟦X⟧) =
    (X^3 * (1-X^2)⁻¹)^3 -
    2 * (X^3 * (1-X^2)⁻¹) * (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹) :=
  brown_ihara_coefficients

example : ∀ n, (brown112 (n+3)).rank + 2 * (∑ b ∈ Finset.range (n+1),
    ∑ c ∈ Finset.range (n+1), if 2*b + 3*c + 3 ≤ n then 1 else 0) =
    (n+2).choose 2 := brown112_rank_explicit

open PowerSeries in
example : X^3 * (PowerSeries.mk (fun k =>
    if k%2=0 then ((brown112 (k/2)).rank : ℚ) else 0) : ℚ⟦X⟧) =
    coeff 3 (invOfUnit (1 - C (X^3 * (1-X^2)⁻¹ : ℚ⟦X⟧) * X +
      C (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹ : ℚ⟦X⟧) * X^2) 1) :=
  brown112_depth_three

#print OrdinaryResults
#check period_dimension
#check bracket_injective
#check bracket_exact
#check ordinary_results
#check depth_three_kernel
#check depth_three_rank_explicit
#check depth_three_original
#check C₃_empty
#check coefficientMatrix_eq
#check brown_conjecture_explicit
#check brown_ihara_coefficients
#print Parts
#print stepTwo
#print nested112
#print exponents
#print brown112
#check brown112_entry
#check brown112_weight
#check brown112_rank_explicit
#check brown112_depth_three

#print axioms BrownThree.four_vanish
#print axioms BrownThree.project_injective
#print axioms BrownThree.Triple.vanish
#print axioms BrownThree.projected_row
#print axioms BrownThree.matrix_as_projection
#print axioms BrownThree.brown_kernel
#print axioms BrownThree.brown_rank
#print axioms BrownThree.mem_vp_iff
#print axioms BrownThree.full_split
#print axioms BrownThree.split_disjoint
#print axioms BrownThree.lie_eq_range
#print axioms BrownThree.full_commutator
#print axioms BrownThree.rank_plus_relations
#print axioms BrownThree.Closed.integrate
#print axioms BrownThree.Quad.decompose
#print axioms BrownThree.nested_plain
#print axioms BrownThree.Kills.defect_zero
#print axioms BrownThree.Y_lower
#print axioms BrownThree.inner_upper
#print axioms BrownThree.six_roots
#print axioms BrownThree.vp_lower
#print axioms BrownThree.bracket_in_inner
#print axioms BrownThree.asForm_homogeneous
#print axioms BrownThree.form_cyclic
#print axioms BrownThree.form_swap
#print axioms BrownThree.form_norm
#print axioms BrownThree.short_of_corr
#print axioms BrownThree.arrange
#print axioms BrownThree.encode_peak
#print axioms BrownThree.short_peak
#print axioms BrownThree.periodic_tensor_zero
#print axioms BrownThree.fixed_step
#print axioms BrownThree.fixed_zero
#print axioms BrownThree.bracket_injective
#print axioms BrownThree.ordinary_results
#print axioms BrownThree.period_dimension
#print axioms BrownThree.bracket_exact
#print axioms BrownThree.depth_three_kernel
#print axioms BrownThree.depth_three_rank
#print axioms BrownThree.depth_three_rank_explicit
#print axioms BrownThree.C₃_eq
#print axioms BrownThree.C₃_empty
#print axioms BrownThree.literal_entries
#print axioms BrownThree.coefficientMatrix_eq
#print axioms BrownThree.depth_three_original
#print axioms BrownThree.brown_conjecture_depth_three
#print axioms BrownThree.brown_conjecture_explicit
#print axioms BrownThree.brown_ihara_coefficients
#print axioms BrownThree.brown112_entry
#print axioms BrownThree.brown112_eq
#print axioms BrownThree.brown112_weight
#print axioms BrownThree.brown112_series
#print axioms BrownThree.depth_den_inverse
#print axioms BrownThree.depth_three_coeff
#print axioms BrownThree.brown112_rank_explicit
#print axioms BrownThree.brown112_depth_three
