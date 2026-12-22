/- Brown's matrix rank conjecture in depth three. Single-file edition.
   Lean 4.35.0-rc3, mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
   This file only imports mathlib. Search for 'theorem ordinary_results',
   'theorem brown112_rank_explicit' or 'theorem brown112_depth_three'.
   The last section checks the public signatures and axiom dependencies.
   One private name from BrownClosed (row) is expanded to difference_row. -/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Complex.AbsMax

/-! ## 01  BrownPoly -/

/- Polynomial functions on four complex variables.
   The inductive description lets us keep all composition lemmas independent
   of monomial ordering. -/
namespace BrownThree
noncomputable section
open Polynomial
abbrev D := Fin 4 → ℂ
abbrev Four := D → ℂ
abbrev Tri := ℂ → ℂ → ℂ → ℂ

inductive Poly : Four → Prop where
  | cn (c : ℂ) : Poly (fun _ => c)
  | add {f g : Four} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mulVar {f : Four} : Poly f → (i : Fin 4) → Poly (fun x => f x * x i)

theorem Poly.var (i : Fin 4) : Poly (fun x => x i) := by
  simpa only [one_mul] using (Poly.cn 1).mulVar i

theorem Poly.mul {f g : Four} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := by
  induction hg with
  | cn c =>
    induction hf with
    | cn a => exact Poly.cn (a*c)
    | add _ _ hi hj => simpa only [add_mul] using hi.add hj
    | mulVar _ i hi =>
      convert hi.mulVar i using 1
      funext x
      ring
  | add _ _ hi hj => simpa only [mul_add] using hi.add hj
  | mulVar _ i hi => simpa only [mul_assoc] using hi.mulVar i

theorem Poly.neg {f : Four} (hf : Poly f) : Poly (fun x => -f x) := by
  simpa only [neg_one_mul] using (Poly.cn (-1)).mul hf

theorem Poly.sub {f g : Four} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Poly.pow {f : Four} (hf : Poly f) (n : ℕ) :
    Poly (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Poly.cn 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Poly.comp {f : Four} (hf : Poly f) {v : D → D}
    (hv : ∀ i, Poly (fun x => v x i)) : Poly (fun x => f (v x)) := by
  induction hf with
  | cn a => exact Poly.cn a
  | add _ _ hi hj => exact hi.add hj
  | mulVar _ i hi => exact hi.mul (hv i)

def Poly3 (f : Tri) : Prop := ∀ x y z : Four, Poly x → Poly y → Poly z →
  Poly (fun a => f (x a) (y a) (z a))

def Poly1 (f : ℂ → ℂ) : Prop := ∃ p : ℂ[X], ∀ t, f t = p.eval t

theorem Poly.line {f : Four} (hf : Poly f) {u : ℂ → D}
    (hu : ∀ i, Poly1 (fun t => u t i)) : Poly1 (fun t => f (u t)) := by
  induction hf with
  | cn c => exact ⟨C c, fun t => (eval_C (x := t)).symm⟩
  | add _ _ hi hj =>
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := hj
    exact ⟨p+q, fun t => by rw [eval_add, ← hp, ← hq]⟩
  | mulVar _ i hi =>
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := hu i
    exact ⟨p*q, fun t => by rw [eval_mul, ← hp, ← hq]⟩

theorem Poly.cancel {f g : Four} (hf : Poly f) (hg : Poly g) (a : D) (ha : f a ≠ 0)
    (h : ∀ x, f x * g x = 0) (b : D) : g b = 0 := by
  let u : ℂ → D := fun s i => a i + s * (b i - a i)
  have hu : ∀ i, Poly1 (fun s => u s i) := fun i =>
    ⟨C (a i) + X * C (b i - a i), fun t => by simp [u]⟩
  obtain ⟨p, hp⟩ := hf.line hu
  obtain ⟨q, hq⟩ := hg.line hu
  have h0 : p*q = 0 := Polynomial.funext fun t => by
    rw [eval_mul, eval_zero, ← hp, ← hq, h]
  have hn : p ≠ 0 := by
    intro he
    apply ha
    have hh := hp 0
    have hz : u 0 = a := by funext i; simp [u]
    change f (u 0) = _ at hh
    rwa [hz, he, eval_zero] at hh
  have he := (mul_eq_zero.mp h0).resolve_left hn
  have ho : u 1 = b := by funext i; simp [u]
  have hh := hq 1
  change g (u 1) = _ at hh
  rwa [ho, he, eval_zero] at hh

theorem Poly1.zeros {f : ℂ → ℂ} (hf : Poly1 f) {s : Set ℂ} (hs : s.Infinite)
    (h : ∀ x ∈ s, f x = 0) (t : ℂ) : f t = 0 := by
  obtain ⟨p, hp⟩ := hf
  have h0 : p = 0 := p.eq_zero_of_infinite_isRoot (hs.mono (by
    intro x hx
    show p.eval x = 0
    exact (hp x).symm.trans (h x hx)))
  rw [hp, h0, eval_zero]

theorem Poly1.naturals {f : ℂ → ℂ} (hf : Poly1 f) (h : ∀ n : ℕ, f n = 0)
    (t : ℂ) : f t = 0 := by
  apply hf.zeros (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))) _ t
  rintro _ ⟨n, rfl⟩
  exact h n

end
end BrownThree

/-! ## 02  BrownFactor -/

/- Divide by the eight signed linear forms. Distinctness is checked at a
   single separating vector, then cancellation is polynomial cancellation. -/
namespace BrownThree
noncomputable section

def repl (t : ℂ) (x : D) : D := ![t, x 1, x 2, x 3]

theorem Poly.replVar {r : Four} (hr : Poly r) (i : Fin 4) :
    Poly (fun x => repl (r x) x i) := by
  fin_cases i
  · exact hr
  · exact Poly.var 1
  · exact Poly.var 2
  · exact Poly.var 3

theorem Poly.repl {f r : Four} (hf : Poly f) (hr : Poly r) :
    Poly (fun x => f (BrownThree.repl (r x) x)) :=
  hf.comp (v := fun x => BrownThree.repl (r x) x) hr.replVar

private theorem repl_sub (x : D) (s : ℂ) (i : Fin 4) :
    x i - repl s x i = (x 0 - s) * (if i = 0 then 1 else 0) := by
  fin_cases i <;> simp [repl]

theorem Poly.split {f r : Four} (hf : Poly f) (hr : Poly r) :
    ∃ q : Four, Poly q ∧ ∀ x, f x - f (BrownThree.repl (r x) x) = (x 0 - r x)*q x := by
  induction hf with
  | cn c => exact ⟨_, Poly.cn 0, fun x => by simp⟩
  | add _ _ ha hb =>
    obtain ⟨a, pa, ea⟩ := ha
    obtain ⟨b, pb, eb⟩ := hb
    refine ⟨_, pa.add pb, fun x => ?_⟩
    dsimp only
    linear_combination ea x + eb x
  | @mulVar f hf i ih =>
    obtain ⟨a, pa, ea⟩ := ih
    let c : ℂ := if i = 0 then 1 else 0
    refine ⟨_, (pa.mulVar i).add ((hf.repl hr).mul (Poly.cn c)), fun x => ?_⟩
    dsimp only [c]
    linear_combination x i * ea x + f (BrownThree.repl (r x) x) * repl_sub x (r x) i

abbrev Signs := ℂ × ℂ × ℂ

def root (s : Signs) (x : D) : ℂ := s.1*x 1 + s.2.1*x 2 + s.2.2*x 3

theorem poly_root (s : Signs) : Poly (root s) :=
  ((Poly.cn s.1).mulVar 1 |>.add ((Poly.cn s.2.1).mulVar 2)).add
    ((Poly.cn s.2.2).mulVar 3)

def factorProduct (l : List Signs) (x : D) : ℂ :=
  (l.map (fun s => x 0 - root s x)).prod

def testPoint : D := ![0,1,2,4]

theorem divide_forms (l : List Signs)
    (hd : (l.map (fun s => root s testPoint)).Nodup)
    {f : Four} (hf : Poly f)
    (hz : ∀ s ∈ l, ∀ x, f (repl (root s x) x) = 0) :
    ∃ q : Four, Poly q ∧ ∀ x, f x = factorProduct l x * q x := by
  induction l generalizing f with
  | nil => exact ⟨f, hf, fun x => by simp [factorProduct]⟩
  | cons s l ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨g, pg, eg⟩ := hf.split (poly_root s)
    have hfg (x : D) : f x = (x 0 - root s x)*g x := by
      simpa only [hz s List.mem_cons_self x, sub_zero] using eg x
    have hg (t) (ht : t ∈ l) (x : D) : g (repl (root t x) x) = 0 := by
      have ne : root t testPoint - root s testPoint ≠ 0 := by
        exact sub_ne_zero.mpr (fun eq => hd.1 (List.mem_map.mpr ⟨t,ht,eq⟩))
      apply Poly.cancel ((poly_root t).sub (poly_root s)) (pg.repl (poly_root t)) testPoint ne _ x
      intro y
      exact (hfg (repl (root t y) y)).symm.trans (hz t (List.mem_cons_of_mem s ht) y)
    obtain ⟨q,pq,eq⟩ := ih hd.2 pg hg
    refine ⟨q,pq,fun x => ?_⟩
    rw [hfg, eq]
    simp only [factorProduct,List.map_cons,List.prod_cons,mul_assoc]

def signs : List Signs :=
  [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),
   (-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]

theorem signs_sep : (signs.map (fun s => root s testPoint)).Nodup := by
  norm_num [signs,root,testPoint,List.nodup_cons]

def coordProd (x : D) : ℂ := x 0*x 1*x 2*x 3
def quartic (x : D) : ℂ :=
  x 0^4+x 1^4+x 2^4+x 3^4 -
  2*(x 0^2*x 1^2+x 0^2*x 2^2+x 0^2*x 3^2+x 1^2*x 2^2+x 1^2*x 3^2+x 2^2*x 3^2)
def discr (x : D) : ℂ := quartic x ^ 2 - 64 * coordProd x ^ 2

set_option maxHeartbeats 2000000 in
theorem product_eq (x : D) : factorProduct signs x = discr x := by
  simp only [factorProduct,signs,root,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,discr,quartic,coordProd]
  ring

def IsEven4 (f : Four) : Prop := ∀ a b c d : ℂ,
  f ![-a,b,c,d] = f ![a,b,c,d] ∧ f ![a,-b,c,d] = f ![a,b,c,d] ∧
  f ![a,b,-c,d] = f ![a,b,c,d] ∧ f ![a,b,c,-d] = f ![a,b,c,d]

theorem eight_factors {f : Four} (hf : Poly f) (he : IsEven4 f)
    (hz : ∀ a b c d : ℂ, a+b+c+d=0 → f ![a,b,c,d]=0) :
    ∃ q : Four, Poly q ∧ ∀ x, f x = discr x * q x := by
  have hm (a b c d : ℂ) := (he a b c d).2.1
  have hn (a b c d : ℂ) := (he a b c d).2.2.1
  have ho (a b c d : ℂ) := (he a b c d).2.2.2
  have hv (b c d : ℂ) := hz (-(b+c+d)) b c d (by ring)
  have hall : ∀ s ∈ signs, ∀ x, f (repl (root s x) x) = 0 := by
    intro s hs x
    simp only [signs,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa only [repl,root,one_mul,neg_add,neg_neg,hm,hn,ho] using hv (-x 1) (-x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hm,hn] using hv (-x 1) (-x 2) (x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hm,ho] using hv (-x 1) (x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hm] using hv (-x 1) (x 2) (x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hn,ho] using hv (x 1) (-x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,hn] using hv (x 1) (-x 2) (x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg,ho] using hv (x 1) (x 2) (-x 3)
    · simpa only [repl,root,one_mul,neg_one_mul,neg_add,neg_neg] using hv (x 1) (x 2) (x 3)
  obtain ⟨q,pq,eq⟩ := divide_forms signs signs_sep hf hall
  exact ⟨q,pq,fun x => by rw [eq,product_eq]⟩

end
end BrownThree

/-! ## 03  BrownAverage -/

/- A finite substitute for Haar integration. A monomial missing one
   coordinate is orthogonal to the conjugate of a multiple of T².
   Composing pairwise averages suffices for any finite sum of such terms. -/
namespace BrownThree
noncomputable section
open scoped ComplexConjugate

def OnUnit (x : D) : Prop := ∀ i, ‖x i‖ = 1

theorem OnUnit.mul {x y : D} (hx : OnUnit x) (hy : OnUnit y) : OnUnit (x*y) := by
  intro i
  simp only [Pi.mul_apply, norm_mul, hx i, hy i, one_mul]

def shift (u : D) (f : Four) : Four := fun x => f (u*x)

structure Avg (A : Four → Four) : Prop where
  add : ∀ f g, A (f+g) = A f + A g
  zero : A 0 = 0
  rot : ∀ u f, A (shift u f) = shift u (A f)
  le : ∀ f, (∀ x, OnUnit x → (f x).re ≤ 0) →
    ∀ x, OnUnit x → (A f x).re ≤ (f x).re

theorem Avg.comp {A B : Four → Four} (ha : Avg A) (hb : Avg B) : Avg (A ∘ B) where
  add f g := by simp only [Function.comp_apply,hb.add,ha.add]
  zero := by simp only [Function.comp_apply,hb.zero,ha.zero]
  rot u f := by simp only [Function.comp_apply,hb.rot,ha.rot]
  le f hf x hx :=
    le_trans (ha.le (B f) (fun y hy => le_trans (hb.le f hf y hy) (hf y hy)) x hx)
      (hb.le f hf x hx)

theorem Avg.pair {u : D} (hu : OnUnit u) : Avg (fun f => f + shift u f) where
  add f g := by
    funext x
    simp only [Pi.add_apply,shift]
    ring
  zero := by funext x; simp [shift]
  rot v f := by
    funext x
    simp only [Pi.add_apply,shift,mul_left_comm v u]
  le f hf x hx := by
    simpa only [Pi.add_apply,shift,Complex.add_re,add_le_iff_nonpos_right] using
      (hf (u*x) (hu.mul hx) : (f (u*x)).re ≤ 0)

def MeanZero (f : Four) : Prop :=
  ∀ A, Avg A → ∃ B, Avg B ∧ B (A f) = 0

theorem MeanZero.add {f g : Four} (hf : MeanZero f) (hg : MeanZero g) :
    MeanZero (fun x => f x + g x) := by
  intro A hA
  obtain ⟨B,hB,eB⟩ := hf A hA
  obtain ⟨C,hC,eC⟩ := hg (B ∘ A) (hB.comp hA)
  refine ⟨C ∘ B, hC.comp hB, ?_⟩
  change C (B (A (f+g))) = 0
  rw [hA.add, hB.add, eB, zero_add]
  exact eC

theorem MeanZero.of_flip {f : Four} {u : D} (hu : OnUnit u)
    (h : ∀ x, f (u*x) = - f x) : MeanZero f := by
  intro A ha
  refine ⟨_, Avg.pair hu, ?_⟩
  have hz : f + shift u f = 0 := by funext x; simp [shift,h]
  rw [← ha.rot, ← ha.add, hz, ha.zero]

theorem MeanZero.vanish {f : Four} (hf : MeanZero f)
    (hle : ∀ x, OnUnit x → (f x).re ≤ 0) (x : D) (hx : OnUnit x) : (f x).re = 0 := by
  have hi : Avg id := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ _ _ => le_rfl⟩
  obtain ⟨B,hB,eq⟩ := hf id hi
  change B f = 0 at eq
  have h := hB.le f hle x hx
  rw [eq, Pi.zero_apply, Complex.zero_re] at h
  exact le_antisymm (hle x hx) h

def dilate (i : Fin 4) (z : ℂ) : D := fun j => if i = j then z else 1

theorem dilate_prod (i : Fin 4) (z : ℂ) (x : D) :
    coordProd (dilate i z * x) = z * coordProd x := by
  fin_cases i <;> simp [dilate, coordProd] <;> ring

def Omits (i : Fin 4) (r : Four) : Prop :=
  ∀ z x, r (dilate i z * x) = r x

theorem sign_root (n : ℕ) (hn : 0 < n) : ∃ z : ℂ, ‖z‖ = 1 ∧ z^n = -1 := by
  have ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨Complex.exp ((Real.pi * Complex.I) / (n : ℂ)), ?_, ?_⟩
  · simp [Complex.norm_exp,Complex.div_natCast_re]
  · rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ ne, Complex.exp_pi_mul_I]

theorem orthogonal {q r : Four} (hq : Poly q) {i : Fin 4} (hr : Omits i r)
    (g : Four) (n : ℕ)
    (hg : ∀ z x, g (dilate i z*x) = z^n * g x) :
    MeanZero (fun x => r x * conj (coordProd x ^ 2 * (g x*q x))) := by
  induction hq generalizing g n with
  | cn c =>
    obtain ⟨z,hz,pz⟩ := sign_root (2+n) (by omega)
    have hd : OnUnit (dilate i z) := by
      intro j
      by_cases h : i=j <;> simp [dilate,h,hz]
    apply MeanZero.of_flip hd
    intro x
    have eq : coordProd (dilate i z*x)^2*(g (dilate i z*x)*c) =
        -(coordProd x ^ 2*(g x*c)) := by
      rw [dilate_prod,hg]
      calc
        _ = z^(2+n)*(coordProd x ^2*(g x*c)) := by rw [pow_add]; ring
        _ = _ := by rw [pz,neg_one_mul]
    dsimp only
    rw [hr, eq, map_neg, mul_neg]
  | @add a b _ _ ha hb =>
    have h := (ha g n hg).add (hb g n hg)
    simpa only [mul_add, map_add] using h
  | @mulVar a _ j ih =>
    let b : ℕ := if i=j then 1 else 0
    have hj (z : ℂ) (x : D) : (dilate i z*x) j = z^b*x j := by
      by_cases h : i=j <;> simp [dilate,h,b]
    have haux (z : ℂ) (x : D) :
        g (dilate i z*x)*(dilate i z*x) j = z^(n+b)*(g x*x j) := by
      rw [hg, hj, pow_add]
      ring
    convert ih (fun x => g x*x j) (n+b) haux using 1
    funext x
    dsimp only
    rw [mul_comm (a x) (x j),mul_assoc (g x) (x j) (a x)]

theorem Omits.meanZero {r q : Four} {i : Fin 4} (hr : Omits i r) (hq : Poly q) :
    MeanZero (fun x => r x * conj (coordProd x ^ 2 * q x)) := by
  simpa only [one_mul] using orthogonal hq hr (fun _ => 1) 0 (by simp)

end
end BrownThree

/-! ## 04  BrownSign -/

/- Strict negativity is needed only when the product of the eight forms
   is nonzero. The bound here then works pointwise on the unit torus. -/
namespace BrownThree
noncomputable section
open scoped ComplexConjugate

private def amp (u v w : ℂ) :=
  u*v*w + u*v⁻¹*w⁻¹ + u⁻¹*v*w⁻¹ + u⁻¹*v⁻¹*w -
    2 * (u+u⁻¹+v+v⁻¹+w+w⁻¹)

private theorem inv_is_conj {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = conj z := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

private theorem amp_re {u v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (amp u v w).re = 4*(u.re*v.re*w.re-u.re-v.re-w.re) := by
  unfold amp
  rw [inv_is_conj hu,inv_is_conj hv,inv_is_conj hw]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

private theorem bound1 (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    0 ≤ 2 + a*b*c-a-b-c := by
  have ab : a*b ≤ 1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h1 := mul_nonneg (sub_nonneg.mpr (abs_le.mp ha).2) (sub_nonneg.mpr (abs_le.mp hb).2)
  have h2 := mul_nonneg (sub_nonneg.mpr (abs_le.mp hc).2) (sub_nonneg.mpr ab)
  linarith

theorem OnUnit.nz {x : D} (hx : OnUnit x) (i : Fin 4) : x i ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hx i]; norm_num)

theorem OnUnit.prod {x : D} (hx : OnUnit x) : ‖coordProd x‖ = 1 := by
  simp only [coordProd, norm_mul, hx 0,hx 1,hx 2,hx 3,one_mul]

set_option maxHeartbeats 1000000 in
private theorem quartic_bound {x : D} (hx : OnUnit x) :
    |(quartic x / coordProd x).re| ≤ 8 := by
  let u := x 0*x 1/(x 2*x 3)
  let v := x 0*x 2/(x 1*x 3)
  let w := x 0*x 3/(x 1*x 2)
  have hu : ‖u‖ = 1 := by simp [u,hx 0,hx 1,hx 2,hx 3]
  have hv : ‖v‖ = 1 := by simp [v,hx 0,hx 1,hx 2,hx 3]
  have hw : ‖w‖ = 1 := by simp [w,hx 0,hx 1,hx 2,hx 3]
  have eq : quartic x / coordProd x = amp u v w := by
    have h0 := hx.nz 0
    have h1 := hx.nz 1
    have h2 := hx.nz 2
    have h3 := hx.nz 3
    unfold quartic coordProd amp u v w
    field_simp
    ring
  rw [eq,amp_re hu hv hw]
  have ha := (Complex.abs_re_le_norm u).trans hu.le
  have hb := (Complex.abs_re_le_norm v).trans hv.le
  have hc := (Complex.abs_re_le_norm w).trans hw.le
  have h := bound1 u.re v.re w.re ha hb hc
  have k := bound1 (-u.re) (-v.re) (-w.re)
    (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem re_negative {z : ℂ} (hb : |z.re| ≤ 8) (hn : z^2 - 64 ≠ 0) :
    (z^2 - 64).re < 0 := by
  have b : z.re ^ 2 ≤ 64 := by
    obtain ⟨h1,h2⟩ := abs_le.mp hb
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ z.re + 8 by linarith)]
  have hz : (z^2 - 64).re = z.re^2 - z.im^2 - 64 := by
    simp only [sq,Complex.sub_re,Complex.mul_re,Complex.re_ofNat]
  rw [hz]
  by_contra! h
  have hi : z.im = 0 := by nlinarith [sq_nonneg z.im]
  apply hn
  apply Complex.ext
  · rw [hz,Complex.zero_re]
    nlinarith [sq_nonneg z.im]
  · simp [sq,Complex.mul_im,hi]

theorem negative {x : D} (hx : OnUnit x) (h : discr x ≠ 0) :
    (discr x * conj (coordProd x ^ 2)).re < 0 := by
  have ht : coordProd x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx.prod]; norm_num)
  have he : discr x * conj (coordProd x ^ 2) =
      (quartic x / coordProd x)^2 - 64 := by
    rw [← inv_is_conj (show ‖coordProd x^2‖ = 1 by rw [norm_pow,hx.prod,one_pow])]
    unfold discr
    field_simp
  rw [he]
  apply re_negative (quartic_bound hx)
  rw [← he]
  exact mul_ne_zero h (by rw [map_ne_zero_iff _ (starRingEnd ℂ).injective];exact pow_ne_zero _ ht)

end
end BrownThree

/-! ## 05  BrownTorus -/

/- The four-variable vanishing lemma, using finite averages rather than an integral. -/
namespace BrownThree
noncomputable section
open scoped ComplexConjugate
open Polynomial

private def phi (n : ℕ) : ℂ := ((n:ℂ)+Complex.I)/((n:ℂ)-Complex.I)

private theorem den_ne (n : ℕ) : (n:ℂ)-Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  norm_num at this

private theorem infinite_circle : Set.Infinite {z : ℂ | ‖z‖ = 1} := by
  have inj : Function.Injective phi := by
    intro m n h
    have he := (div_eq_div_iff (den_ne m) (den_ne n)).mp h
    have hh : ((m:ℂ)-n)*Complex.I = 0 := by linear_combination -he/2
    exact Nat.cast_injective (R := ℂ)
      (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right Complex.I_ne_zero))
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  change ‖phi n‖ = 1
  have hc : (n:ℂ)+Complex.I = conj ((n:ℂ)-Complex.I) := by simp
  rw [phi,norm_div,hc,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (den_ne n))]

theorem Poly.unit_ext {f : Four} (hf : Poly f) (h : ∀ x, OnUnit x → f x = 0) :
    ∀ x, f x = 0 := by
  have extend (i : Fin 4) (x : D)
      (hg : ∀ z : ℂ, ‖z‖ = 1 → f (Function.update x i z) = 0) : f x = 0 := by
    have hline : Poly1 (fun z => f (Function.update x i z)) := by
      apply hf.line (u := fun z => Function.update x i z)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨X, fun z => by simp⟩
      · exact ⟨C (x j), fun z => by simp [he]⟩
    simpa using hline.zeros infinite_circle hg (x i)
  have partialZero (n : ℕ) (x : D) (hx : ∀ i : Fin 4, n ≤ i.val → ‖x i‖ = 1) :
      f x = 0 := by
    induction n generalizing x with
    | zero => exact h x fun i => hx i (Nat.zero_le _)
    | succ n ih =>
      by_cases h4 : n < 4
      · apply extend ⟨n,h4⟩
        intro z hz
        apply ih
        intro i hi
        by_cases he : i = (⟨n,h4⟩ : Fin 4)
        · subst i
          simpa using hz
        · rw [Function.update_of_ne he]
          exact hx i (Nat.lt_of_le_of_ne hi (fun eq => he (Fin.ext eq.symm)))
      · exact ih x (by intro i hi; omega)
  exact fun x => partialZero 4 x (by intro i hi; omega)

private theorem neg_if_ne {x : D} {q r : ℂ} (hx : OnUnit x)
    (hr : r = discr x * q) (hn : r ≠ 0) :
    (r * conj (coordProd x ^ 2 * q)).re < 0 := by
  rw [hr] at hn
  have hd : discr x ≠ 0 := left_ne_zero_of_mul hn
  have hq : q ≠ 0 := right_ne_zero_of_mul hn
  have eq : r * conj (coordProd x ^ 2 * q) =
      discr x * conj (coordProd x ^ 2) * (q * conj q) := by
    rw [hr,map_mul]
    ring
  rw [eq,Complex.mul_conj,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_neg_of_neg_of_pos (negative hx hd) (Complex.normSq_pos.mpr hq)

theorem four_vanish {f : Four} (hf : Poly f) (he : IsEven4 f)
    (hz : ∀ a b c d : ℂ, a+b+c+d=0 → f ![a,b,c,d]=0)
    {p q r s : Four} (hp : Omits 0 p) (hq : Omits 1 q) (hr : Omits 2 r) (hs : Omits 3 s)
    (hdec : ∀ x, f x = p x + q x + r x + s x) :
    ∀ x, f x = 0 := by
  obtain ⟨g,pg,eg⟩ := eight_factors hf he hz
  let a : Four := fun x => f x * conj (coordProd x ^ 2 * g x)
  have ha : MeanZero a := by
    have comb := (((hp.meanZero pg).add (hq.meanZero pg)).add (hr.meanZero pg)).add
      (hs.meanZero pg)
    simpa only [a, hdec, add_mul] using comb
  have hle : ∀ x, OnUnit x → (a x).re ≤ 0 := by
    intro x hx
    by_cases h0 : f x = 0
    · simp [a, h0]
    · exact le_of_lt (neg_if_ne hx (eg x) h0)
  apply hf.unit_ext
  intro x hx
  by_contra hn
  exact (ne_of_lt (neg_if_ne hx (eg x) hn)) (ha.vanish hle x hx)

end
end BrownThree

/-! ## 06  BrownSymmetry -/

/- Reduced linearized double-shuffle symmetries in depth three.
   All equations below are identities of functions on the complex field. -/
namespace BrownThree
noncomputable section

def sharp (f : Tri) : Tri := fun a b c => f a (a+b) (a+b+c)

def Shuff (f : Tri) : Prop :=
  ∀ x y z, f x y z + f y x z + f y z x = 0

theorem Shuff.rev {f : Tri} (h : Shuff f) (x y z : ℂ) : f x y z = f z y x := by
  linear_combination h x y z - h z y x

theorem Shuff.cyc {f : Tri} (h : Shuff f) (x y z : ℂ) :
    f x y z + f y z x + f z x y = 0 := by
  rw [h.rev z x y]
  linear_combination h x y z

def NegAll (f : Tri) : Prop := ∀ a b c, f (-a) (-b) (-c) = f a b c

structure Sym (f : Tri) : Prop where
  flip1 : ∀ x y z, f (-x) y z = f x y z
  flip2 : ∀ x y z, f x (-y) z = f x y z
  flip3 : ∀ x y z, f x y (-z) = f x y z
  front : ∀ x y z, f x y z = f y x z
  cyc : ∀ x y z, f x y z + f y z x + f z x y = 0

def hForm (f : Tri) : Tri := fun a b c =>
  f ((a+b+c)/2) a ((a-b+c)/2)

def gForm (f : Tri) : Tri := fun u v w =>
  hForm f ((u+v)/2) ((u-v)/2) w

theorem fromH (f : Tri) (x y z : ℂ) :
    f x y z = hForm f y (x-z) (x+z-y) := by
  unfold hForm
  congr 1 <;> ring

theorem fromG (f : Tri) (x y z : ℂ) :
    f x y z = gForm f (x+y-z) (-x+y+z) (x-y+z) := by
  unfold gForm hForm
  congr 1 <;> ring

theorem hG (f : Tri) (x y z : ℂ) :
    hForm f x y z = gForm f (x+y) (x-y) z := by
  unfold gForm
  congr 1 <;> ring

private theorem hf2 {f : Tri} (hs : Shuff f) (a b c : ℂ) :
    hForm f a (-b) c = hForm f a b c := by
  unfold hForm
  rw [hs.rev]
  congr 1
  ring

private theorem hfsharp {f : Tri} (hs : Shuff f) (a b c : ℂ) :
    hForm f a b c = sharp f ((a-b+c)/2) ((a+b-c)/2) ((-a+b+c)/2) := by
  rw [← hf2 hs a b c]
  unfold hForm sharp
  congr 1 <;> ring

theorem hsym {f : Tri} (hn : NegAll f) (hs : Shuff f) (ht : Shuff (sharp f)) :
    Sym (hForm f) := by
  have hswap (a b c : ℂ) : hForm f a b c = hForm f b a c := by
    rw [hfsharp hs, hfsharp hs, ht.rev]
    congr 1 <;> ring
  have h1 (a b c : ℂ) : hForm f (-a) b c = hForm f a b c := by
    rw [hswap, hf2 hs, hswap]
  refine ⟨h1, hf2 hs, ?_, hswap, ?_⟩
  · intro a b c
    rw [← h1 a b (-c), ← hf2 hs (-a) b (-c)]
    unfold hForm
    rw [← hn _ a _]
    congr 1 <;> ring
  · intro a b c
    rw [hfsharp hs, hfsharp hs, hfsharp hs]
    convert ht.cyc ((a-b+c)/2) ((a+b-c)/2) ((-a+b+c)/2) using 1
    all_goals congr 3 <;> ring

theorem gsym {f : Tri} (hn : NegAll f) (hs : Shuff f) (ht : Shuff (sharp f)) :
    Sym (gForm f) := by
  have hh := hsym hn hs ht
  constructor
  · intro u v w
    unfold gForm
    rw [← hh.flip1 ((-u+v)/2), ← hh.flip2 _ ((-u-v)/2),hh.front]
    congr 1 <;> ring
  · intro u v w
    unfold gForm
    rw [hh.front]
    congr 1
    ring
  · intro u v w
    exact hh.flip3 _ _ w
  · intro u v w
    unfold gForm
    rw [← hh.flip2 _ ((u-v)/2)]
    congr 1 <;> ring
  · intro u v w
    have eq (a b c : ℂ) :
        gForm f a b c = f ((a+c)/2) ((a+b)/2) ((b+c)/2) := by
      rw [fromG f]
      congr 1 <;> ring
    rw [eq,eq,eq]
    convert hs.cyc ((u+w)/2) ((u+v)/2) ((v+w)/2) using 1
    all_goals congr 3 <;> ring

theorem Poly.half {f : Four} (hf : Poly f) : Poly (fun x => f x / 2) := by
  simpa only [div_eq_mul_inv] using hf.mul (Poly.cn (2:ℂ)⁻¹)

theorem Poly3.hForm {f : Tri} (h : Poly3 f) : Poly3 (BrownThree.hForm f) := by
  intro a b c ha hb hc
  exact h _ _ _ (((ha.add hb).add hc).half) ha (((ha.sub hb).add hc).half)

theorem Poly3.gForm {f : Tri} (h : Poly3 f) : Poly3 (BrownThree.gForm f) := by
  intro a b c ha hb hc
  exact h.hForm _ _ _ (ha.add hb).half (ha.sub hb).half hc

end
end BrownThree

/-! ## 07  BrownBoundary -/

/- Recover the zero-exponent faces.  Here evenSum is four times the
   ordinary even part when the polynomial has even total degree. -/
namespace BrownThree
noncomputable section

def evenSum (f : Tri) : Tri := fun x y z =>
  f x y z + f (-x) (-y) z + f (-x) y (-z) + f x (-y) (-z)

def trim (g : Tri) : Tri := fun x y z =>
  g x y z - g 0 y z - g x 0 z - g x y 0 + g x 0 0 + g 0 y 0 + g 0 0 z - g 0 0 0

def NoPositive (f : Tri) : Prop := ∀ x y z, trim (evenSum f) x y z = 0

variable {f : Tri}
private theorem face (hh : Sym (hForm f)) (x y : ℂ) :
    f 0 x y = hForm f x y (y-x) := by
  rw [fromH f,zero_sub,zero_add,hh.flip2]

private theorem face_swap (hh : Sym (hForm f)) (x y : ℂ) :
    f 0 x y = f 0 y x := by
  rw [face hh,face hh,hh.front,← neg_sub y x,hh.flip3]

private theorem middle (hh : Sym (hForm f)) (hs : Shuff f) (x y : ℂ) :
    f x 0 y = -2*f 0 x y := by
  have hc := hs.cyc 0 x y
  rw [hs.rev x y 0, face_swap hh y x, hs.rev y 0 x] at hc
  linear_combination hc

private theorem axes (hh : Sym (hForm f)) (hs : Shuff f) (x : ℂ) :
    f 0 x 0 = 0 ∧ f x 0 0 = 0 ∧ f 0 0 x = 0 := by
  have he : f x 0 0 = f 0 x 0 := by
    rw [fromH f x, face hh]
    simp only [sub_zero,add_zero,zero_sub,hh.flip3]
    exact hh.front _ _ _
  have hc := middle hh hs x 0
  have ha : f 0 x 0 = 0 := by linear_combination (he - hc) / (-3)
  exact ⟨ha, he.trans ha, (hs.rev 0 0 x).trans (he.trans ha)⟩

private theorem diagonal (hg : Sym (gForm f)) (x y : ℂ) :
    f x y x = -2*hForm f x (y-x) y := by
  have eq : f x y x = gForm f y y (2*x-y) := by
    rw [fromG f]; congr 1 <;> ring
  have he : gForm f y (2*x-y) y = hForm f x (y-x) y := by
    unfold gForm
    congr 1 <;> ring
  have hc := hg.cyc y y (2*x-y)
  rw [hg.front (2*x-y) y,he] at hc
  rw [eq]
  linear_combination hc

private theorem diagonal_pair (hh : Sym (hForm f)) (hg : Sym (gForm f)) (x y : ℂ) :
    f x y x + f y x y = 2*f 0 x y := by
  rw [diagonal hg,diagonal hg, face hh, ← neg_sub y x,hh.flip2,hh.front x (y-x)]
  linear_combination -2 * hh.cyc x y (y-x)

private theorem opposite (hh : Sym (hForm f)) (x y : ℂ) :
    f x y (-x) = hForm f y (2*x) y := by
  rw [fromH f,show x - -x = 2*x by ring,show x + -x - y = -y by ring,hh.flip3]

private theorem oppG (hh : Sym (hForm f)) (x y : ℂ) :
    2*f x y (-x) + gForm f (2*y) 0 (2*x) = 0 := by
  have eq : gForm f (2*y) 0 (2*x) = hForm f y y (2*x) := by
    unfold gForm
    congr 1 <;> ring
  have hc := hh.cyc y y (2*x)
  rw [hh.front (2*x) y] at hc
  rw [opposite hh,eq]
  linear_combination hc

private theorem opposite_pair (hh : Sym (hForm f)) (hg : Sym (gForm f)) (hs : Shuff f)
    (x y : ℂ) :
    f x y (-x) + f y x (-y) = f 0 x y + f 0 x (-y) := by
  have h1 : f x 0 y = hForm f 0 (x-y) (x+y) := by
    rw [fromH f,sub_zero]
  have h2 : f x 0 (-y) = hForm f 0 (x+y) (x-y) := by
    rw [fromH f,sub_neg_eq_add,sub_zero,sub_eq_add_neg x y]
  have h3 : hForm f (x-y) (x+y) 0 = gForm f (2*x) (2*y) 0 := by
    unfold gForm
    rw [hh.front]
    congr 1 <;> ring
  have e := hh.cyc 0 (x-y) (x+y)
  rw [hh.front (x+y) 0,h3,← h1,← h2,middle hh hs,middle hh hs] at e
  have k := hg.cyc (2*x) (2*y) 0
  rw [hg.front 0 (2*x)] at k
  linear_combination (oppG hh x y + oppG hh y x - k + e) / 2

theorem evenSum_diag {f : Tri} (hn : NegAll f) (hs : Shuff f) (ht : Shuff (sharp f))
    (x y : ℂ) : evenSum f x y x + evenSum f y x y = 2*evenSum f 0 x y := by
  have hh := hsym hn hs ht
  have hg := gsym hn hs ht
  have e (a b : ℂ) :
      evenSum f a b a = f a b a + f a (-b) a + 2*f a b (-a) := by
    have t1 := hn a b (-a)
    have t2 := hn a (-b) a
    rw [neg_neg] at t1 t2
    unfold evenSum
    rw [t1,t2,opposite hh a (-b),hh.flip1,hh.flip3,← opposite hh]
    ring
  have d := diagonal_pair hh hg x (-y)
  have l := hn y (-x) y
  rw [neg_neg] at l
  rw [l] at d
  have u := hn 0 x (-y)
  rw [neg_zero,neg_neg] at u
  have v := hn 0 x y
  rw [neg_zero] at v
  rw [e,e]
  unfold evenSum
  rw [neg_zero,u,v]
  linear_combination diagonal_pair hh hg x y + d + 2 * opposite_pair hh hg hs x y

theorem evenSum_zero (hn : NegAll f) (hs : Shuff f) (ht : Shuff (sharp f)) (h : NoPositive f)
    (x y z : ℂ) : evenSum f x y z = 0 := by
  have hh := hsym hn hs ht
  have swap (u v : ℂ) : evenSum f 0 u v = evenSum f 0 v u := by
    unfold evenSum
    simp only [neg_zero]
    linear_combination face_swap hh u v + face_swap hh (-u) v
      + face_swap hh u (-v) + face_swap hh (-u) (-v)
  have eq (u v w : ℂ) : evenSum f u v w =
      evenSum f 0 v w - 2*evenSum f 0 u w + evenSum f 0 u v := by
    have e := h u v w
    unfold trim at e
    have axis (a : ℂ) := axes hh hs a
    have aux (a b : ℂ) : evenSum f a b 0 = evenSum f 0 a b := by
      rw [swap]
      unfold evenSum
      simp only [neg_zero]
      linear_combination hs.rev a b 0 + hs.rev (-a) (-b) 0
        + hs.rev (-a) b 0 + hs.rev a (-b) 0
    have mid (a b : ℂ) : evenSum f a 0 b = -2*evenSum f 0 a b := by
      simp only [evenSum,neg_zero,middle hh hs]
      ring
    have z1 (a : ℂ) : evenSum f a 0 0 = 0 := by
      simp [evenSum,(axis a).2.1,(axis (-a)).2.1]
    have z2 (a : ℂ) : evenSum f 0 a 0 = 0 := by simp [evenSum,(axis a).1,(axis (-a)).1]
    have z3 (a : ℂ) : evenSum f 0 0 a = 0 := by
      simp [evenSum,(axis a).2.2,(axis (-a)).2.2]
    rw [mid,aux,z1,z2,z3,z3] at e
    linear_combination e
  have rel (u v : ℂ) : evenSum f 0 u v = evenSum f 0 u u + evenSum f 0 v v := by
    have e := evenSum_diag hn hs ht u v
    rw [eq u v u,eq v u v,swap v u] at e
    linear_combination e / 2
  have zz (u : ℂ) : evenSum f 0 u u = 0 := by linear_combination -rel u u
  have allz (u v : ℂ) : evenSum f 0 u v = 0 := by rw [rel,zz,zz,add_zero]
  rw [eq,allz,allz,allz]
  ring

end
end BrownThree

/-! ## 08  BrownRest -/

/- Alternative to comparing factorial-normalised coefficients.
   The two-variable remainder is forced to vanish on the integer grid. -/
namespace BrownThree
noncomputable section

abbrev PairFun := ℂ → ℂ → ℂ

structure Rest (k : PairFun) : Prop where
  flip : ∀ x y, k (-x) y = k x y
  anti : ∀ x y, k x y + k y x = 0
  rel : ∀ x y z, k (x+y) z + k (x-y) z + (k (y+z) x + k (y-z) x) +
    (k (z+x) y + k (z-x) y) = 0

variable {k : PairFun}

theorem Rest.zero (hk : Rest k) (x : ℂ) : k x 0 = 0 := by
  have h := hk.rel x 0 0
  simp only [add_zero,sub_zero,zero_add,zero_sub,hk.flip] at h
  linear_combination (h - 2 * hk.anti 0 x) / 2

private theorem Rest.row (hk : Rest k) (s : ℕ)
    (ih : ∀ m n : ℕ, m+n < s+2 → k m n = 0) (a b : ℕ) (hab : a+b=s) :
    k ((a:ℂ)+1) ((b:ℂ)+1) = (a+1:ℂ)*k 1 ((s:ℂ)+1) := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add] at hab
    subst s
    simp
  | succ a ha =>
    have h := hk.rel (a+1) 1 (b+1)
    have hu : k (b-a:ℂ) 1 = 0 := by
      rcases le_total a b with he|he
      · simpa [Nat.cast_sub he] using ih (b-a) 1 (by omega)
      · rw [← neg_sub, hk.flip]
        simpa [Nat.cast_sub he] using ih (a-b) 1 (by omega)
    have h1 : k (a:ℂ) (b+1:ℂ) = 0 := by simpa using ih a (b+1) (by omega)
    have h2 : k (b:ℂ) (a+1:ℂ) = 0 := by simpa using ih b (a+1) (by omega)
    have he : (b:ℂ)+1+(a+1) = (s:ℂ)+1 := by
      rw [← hab]
      push_cast
      ring
    rw [add_sub_cancel_right, show (1:ℂ)+(b+1) = b+1+1 by ring,
      show (1:ℂ)-(b+1) = -b by ring,hk.flip,he,
      show (b:ℂ)+1-(a+1) = b-a by ring,h1,h2,hu] at h
    have hc := ha (b+1) (by omega)
    rw [Nat.cast_add,Nat.cast_one] at hc
    rw [Nat.cast_succ]
    linear_combination h + hc - hk.anti ((b:ℂ)+1+1) (a+1) - hk.anti ((s:ℂ)+1) 1

theorem Rest.grid (hk : Rest k) (m n : ℕ) : k m n = 0 := by
  suffices ∀ d m n : ℕ, m+n=d → k m n = 0 from this (m+n) m n rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a b hab
    cases a with
    | zero =>
      rw [Nat.cast_zero]
      linear_combination hk.anti 0 b - hk.zero b
    | succ a =>
      cases b with
      | zero => rw [Nat.cast_zero]; exact hk.zero _
      | succ b =>
        let s := a+b
        have low (i j : ℕ) (h : i+j<s+2) : k i j = 0 :=
          ih (i+j) (by unfold s at h; omega) i j rfl
        have hc := hk.row s low s 0 (Nat.add_zero s)
        rw [Nat.cast_zero,zero_add] at hc
        have hn : (s:ℂ) + 1 + 1 ≠ 0 := by
          exact_mod_cast (show s+1+1 ≠ 0 by omega)
        have hz : k 1 (s+1:ℂ) = 0 := by
          apply (mul_eq_zero.mp (show ((s:ℂ)+1+1)*k 1 (s+1:ℂ) = 0 by
            linear_combination hk.anti ((s:ℂ)+1) 1 - hc)).resolve_left hn
        rw [Nat.cast_succ,Nat.cast_succ,hk.row s low a b rfl,hz,mul_zero]

theorem Rest.vanish (hk : Rest k)
    (hp : ∀ a b : Four, Poly a → Poly b → Poly (fun x => k (a x) (b x))) :
    ∀ x y, k x y = 0 := by
  have line : ∀ i : Fin 4, Poly1 (fun t => (fun _ : Fin 4 => t) i) :=
    fun _ => ⟨Polynomial.X,fun t => by simp⟩
  intro x y
  have py : Poly1 (fun t => k x t) :=
    (hp _ _ (Poly.cn x) (Poly.var 0)).line (u := fun t _ => t) line
  refine py.naturals (fun n => ?_) y
  have px : Poly1 (fun t => k t n) :=
    (hp _ _ (Poly.var 0) (Poly.cn n)).line (u := fun t _ => t) line
  exact px.naturals (fun m => hk.grid m n) x

end
end BrownThree

/-! ## 09  BrownProjection -/

/- The projection lemma for arbitrary polynomial functions.
   No dimension formula and no motivic hypotheses are used here. -/
namespace BrownThree
noncomputable section

def lift4 (g : Tri) (x : D) : ℂ :=
  g (x 0) (x 1) (x 2) + g (x 0) (x 1) (x 3) +
    g (x 2) (x 3) (x 0) + g (x 2) (x 3) (x 1)

private theorem liftEven {g : Tri} (h : Sym g) : IsEven4 (lift4 g) := by
  intro a b c d
  simp [lift4,h.flip1,h.flip2,h.flip3]

private theorem liftVan {g : Tri} (hp : Poly3 g) (hg : Sym g)
    (hz : ∀ a b c d : ℂ, a+b+c+d=0 → lift4 g ![a,b,c,d]=0) (x : D) :
    lift4 g x = 0 := by
  have hpoly : Poly (lift4 g) :=
    (((hp _ _ _ (.var 0) (.var 1) (.var 2)).add
        (hp _ _ _ (.var 0) (.var 1) (.var 3))).add
          (hp _ _ _ (.var 2) (.var 3) (.var 0))).add
            (hp _ _ _ (.var 2) (.var 3) (.var 1))
  apply four_vanish hpoly (liftEven hg) hz
    (p := fun y => g (y 2) (y 3) (y 1)) (q := fun y => g (y 2) (y 3) (y 0))
    (r := fun y => g (y 0) (y 1) (y 3)) (s := fun y => g (y 0) (y 1) (y 2)) _ _ _ _ _ x
  all_goals first | (intro z y; simp [dilate]) | (intro y; unfold lift4; ring)

private theorem liftPlane {f : Tri} (hg : Sym (gForm f))
    (he : ∀ x y z, evenSum f x y z = 0)
    (a b c d : ℂ) (h : a+b+c+d=0) : lift4 (gForm f) ![a,b,c,d] = 0 := by
  have hd : d = -a-b-c := by linear_combination h
  subst d
  let x := (a+c)/2
  let y := (a+b)/2
  let z := (b+c)/2
  have h1 : f x y z = gForm f a b c := by
    rw [fromG f]
    unfold x y z
    congr 1 <;> ring
  have h2 : f (-x) (-y) z = gForm f c (-a-b-c) b := by
    rw [fromG f,hg.front c]
    unfold x y z
    congr 1 <;> ring
  have h3 : f (-x) y (-z) = gForm f a b (-a-b-c) := by
    rw [fromG f,hg.front a]
    unfold x y z
    congr 1 <;> ring
  have h4 : f x (-y) (-z) = gForm f c (-a-b-c) a := by
    rw [fromG f]
    unfold x y z
    congr 1 <;> ring
  have e := he x y z
  unfold evenSum at e
  rw [h1,h2,h3,h4] at e
  simp [lift4]
  linear_combination e

def remainder (g : Tri) (x y : ℂ) : ℂ := g x 0 y + g y 0 0

private theorem split_g {g : Tri} (hg : Sym g) (h0 : ∀ w, lift4 g w = 0) :
    (∀ u v w, g u v w = remainder g u w + remainder g v w) ∧
    (∀ u v, remainder g u v + remainder g v u = 0) := by
  have r (u v w t : ℂ) : g u v w + g u v t + g w t u + g w t v = 0 :=
    h0 ![u,v,w,t]
  have l (u : ℂ) : g 0 0 u + 2*g u 0 0 = 0 := by
    have e := hg.cyc 0 0 u
    rw [hg.front 0 u] at e
    linear_combination e
  have bk (u v : ℂ) : g u v 0 = g u 0 0 + g v 0 0 := by
    linear_combination (r u v 0 0 - l u - l v) / 2
  constructor
  · intro u v w
    unfold remainder
    linear_combination r u v w 0 - r u 0 w 0 - r v 0 w 0 - bk u v
  · intro u v
    unfold remainder
    linear_combination r u 0 v 0

theorem project_injective {f : Tri} (hp : Poly3 f) (hn : NegAll f)
    (hs : Shuff f) (ht : Shuff (sharp f)) (h : NoPositive f) :
    ∀ x y z, f x y z = 0 := by
  have hh := hsym hn hs ht
  have hg := gsym hn hs ht
  have h0 := liftVan hp.gForm hg (liftPlane hg (evenSum_zero hn hs ht h))
  obtain ⟨dec,anti⟩ := split_g hg h0
  have hk : Rest (remainder (gForm f)) := by
    refine ⟨?_,anti,?_⟩
    · intro a b
      simp only [remainder,hg.flip1]
    · intro a b c
      have e := hh.cyc a b c
      rw [hG f,hG f,hG f,dec,dec,dec] at e
      exact e
  have hpoly : ∀ a b : Four, Poly a → Poly b →
      Poly (fun x => remainder (gForm f) (a x) (b x)) := by
    intro a b ha hb
    exact (hp.gForm _ _ _ ha (.cn 0) hb).add (hp.gForm _ _ _ hb (.cn 0) (.cn 0))
  intro x y z
  rw [fromG f,dec,hk.vanish hpoly,hk.vanish hpoly,add_zero]

end
end BrownThree

/-! ## 10  BrownDouble -/

/- The depth-two reduction for slices of the unshuffle coproduct. -/
namespace BrownThree
noncomputable section
open Polynomial

abbrev Bi := ℂ → ℂ → ℂ

def sym2 (f : Bi) (x y : ℂ) : ℂ := f x y + f y x

def pos2 (f : Bi) : Bi := fun x y =>
  (f x y + f (-x) y)/2 - f 0 y - f x 0 + f 0 0

structure Double (f : Bi) : Prop where
  polynomial : ∀ x y : Four, Poly x → Poly y → Poly (fun a => f (x a) (y a))
  neg : ∀ x y, f (-x) (-y) = f x y
  symEven : ∀ x y, sym2 f (-x) y = sym2 f x y
  symZero : ∀ y, sym2 f 0 y = 0
  dual : ∀ x y, f x y + f (y-x) y = sym2 f x (y-x)

variable {f g : Bi}

theorem Double.add (hf : Double f) (hg : Double g) :
    Double (fun x y => f x y + g x y) := by
  constructor
  · exact fun x y hx hy => (hf.polynomial x y hx hy).add (hg.polynomial x y hx hy)
  · intro x y
    rw [hf.neg, hg.neg]
  · intro x y
    linear_combination (norm := (simp only [sym2]; ring)) hf.symEven x y + hg.symEven x y
  · intro y
    linear_combination (norm := (simp only [sym2]; ring)) hf.symZero y + hg.symZero y
  · intro x y
    linear_combination (norm := (simp only [sym2]; ring)) hf.dual x y + hg.dual x y

theorem Double.scale (hf : Double f) (t : ℂ) :
    Double (fun x y => t * f x y) := by
  constructor
  · exact fun x y hx hy => (Poly.cn t).mul (hf.polynomial x y hx hy)
  · intro x y
    rw [hf.neg]
  · intro x y
    linear_combination (norm := (simp only [sym2]; ring)) t * hf.symEven x y
  · intro y
    linear_combination (norm := (simp only [sym2]; ring)) t * hf.symZero y
  · intro x y
    linear_combination (norm := (simp only [sym2]; ring)) t * hf.dual x y

private theorem Double.skew (hf : Double f) (h : ∀ x y, pos2 f x y = 0)
    (x y : ℂ) : sym2 f x y = 0 := by
  have hx := h x y
  have hy := h y x
  have he := hf.symEven x y
  have hz := hf.symZero x
  have hw := hf.symZero y
  have h0 := hf.symZero 0
  have hn := hf.neg (-y) x
  rw [neg_neg] at hn
  unfold pos2 at hx hy
  unfold sym2 at he hz hw h0 ⊢
  linear_combination hx + hy - he/2 + hz + hw - h0 + hn/2

theorem Double.zero (hf : Double f) (h : ∀ x y, pos2 f x y = 0)
    (x y : ℂ) : f x y = 0 := by
  have sk := hf.skew h
  unfold sym2 at sk
  have h0 (a : ℂ) : f 0 a = 0 := by
    have eq := hf.dual a a
    rw [sub_self,hf.skew h] at eq
    linear_combination eq - sk a a / 2
  have h1 (a : ℂ) : f a 0 = 0 := by linear_combination sk a 0 - h0 a
  have odd (a b : ℂ) : f (-a) b = -f a b := by
    have eq := h a b
    rw [pos2,h0,h1,h0] at eq
    linear_combination 2 * eq
  have per (a b : ℂ) : f (a+b) b = f a b := by
    have eq := hf.dual (a+b) b
    rw [hf.skew h,show b-(a+b) = -a by ring,odd] at eq
    linear_combination eq
  by_cases hy : y=0
  · rw [hy,h1]
  have line : Poly1 (fun t => f (t*y) y) := by
    have hp := hf.polynomial _ _ ((Poly.var 0).mul (.cn y)) (.cn y)
    exact hp.line (u := fun t _ => t) (fun i => ⟨X, fun t => by simp⟩)
  have hh (n : ℕ) : f (n*y) y = 0 := by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,per,ih]
  simpa only [div_mul_cancel₀ x hy] using line.naturals hh (x/y)

def powE (i : ℕ) (x : ℂ) : ℂ := x^(2*(i+1))

@[simp] theorem powE_zero (i : ℕ) : powE i 0 = 0 := zero_pow (by omega)
@[simp] theorem powE_neg (i : ℕ) (x : ℂ) : powE i (-x) = powE i x := by
  simp [powE, pow_mul]

theorem powE_swap (i : ℕ) (x y : ℂ) : powE i (y-x) = powE i (x-y) := by
  rw [← neg_sub, powE_neg]

def two (i j : ℕ) : Bi := fun x y =>
  powE i x * powE j y + powE i (x-y) * (powE j x - powE j y)

theorem sym_two (i j : ℕ) (x y : ℂ) :
    sym2 (two i j) x y = powE i x * powE j y + powE i y * powE j x := by
  unfold sym2 two
  rw [powE_swap i x y]
  ring

theorem double_two (i j : ℕ) : Double (two i j) := by
  constructor
  · intro x y hx hy
    exact ((hx.pow _).mul (hy.pow _)).add (((hx.sub hy).pow _).mul
      ((hx.pow _).sub (hy.pow _)))
  · intro x y
    unfold two
    rw [show -x - -y = -(x-y) by ring]
    simp only [powE_neg]
  · intro x y
    simp [sym_two]
  · intro y
    simp [sym_two]
  · intro x y
    rw [sym_two]
    unfold two
    rw [show y-x-y = -x by ring,powE_neg,powE_swap i x y,powE_swap j x y]
    ring

end
end BrownThree

/-! ## 11  BrownTriple -/

/- Unshuffle the full space of iterated rows before applying the Lie lemma. -/
namespace BrownThree
noncomputable section

def split3 (f : Tri) : Tri := fun x y z => f x y z + f y x z + f y z x

def pos3 (f : Tri) : Tri := fun x y z => trim (evenSum f) x y z / 4

structure Triple (f : Tri) : Prop where
  polynomial : Poly3 f
  neg : NegAll f
  even : ∀ x y z, split3 f (-x) y z = split3 f x y z
  zero : ∀ y z, split3 f 0 y z = 0
  dbl : ∀ x, Double (split3 f x)
  compat : ∀ x y z, split3 (sharp f) x y z = split3 f x y (y+z)

variable {f g : Tri}

theorem Triple.add (hf : Triple f) (hg : Triple g) :
    Triple (fun x y z => f x y z + g x y z) := by
  have h (x y z : ℂ) : split3 (fun a b c => f a b c + g a b c) x y z =
      split3 f x y z + split3 g x y z := by unfold split3;ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    exact (hf.polynomial _ _ _ ha hb hc).add (hg.polynomial _ _ _ ha hb hc)
  · intro x y z
    dsimp only
    rw [hf.neg,hg.neg]
  · intro x y z
    rw [h,h,hf.even,hg.even]
  · intro y z
    rw [h,hf.zero,hg.zero,add_zero]
  · intro x
    rw [show split3 (fun a b c => f a b c + g a b c) x =
        (fun y z => split3 f x y z + split3 g x y z) from funext (fun y => funext (h x y))]
    exact (hf.dbl x).add (hg.dbl x)
  · intro x y z
    linear_combination (norm := (simp only [split3,sharp]; ring)) hf.compat x y z + hg.compat x y z

theorem Triple.scale (hf : Triple f) (t : ℂ) :
    Triple (fun x y z => t * f x y z) := by
  have h (x y z : ℂ) : split3 (fun a b c => t * f a b c) x y z =
      t * split3 f x y z := by unfold split3;ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc
    exact (Poly.cn t).mul (hf.polynomial _ _ _ ha hb hc)
  · intro x y z
    dsimp only
    rw [hf.neg]
  · intro x y z
    rw [h,h,hf.even]
  · intro y z
    rw [h,hf.zero,mul_zero]
  · intro x
    rw [show split3 (fun a b c => t * f a b c) x =
        (fun y z => t * split3 f x y z) from funext (fun y => funext (h x y))]
    exact (hf.dbl x).scale t
  · intro x y z
    linear_combination (norm := (simp only [split3,sharp]; ring)) t * hf.compat x y z

theorem two_neg (i j : ℕ) (x y : ℂ) : two i j (-x) (-y) = two i j x y :=
  (double_two i j).neg x y

def insertOne (i : ℕ) (b : Bi) : Tri := fun x y z =>
  powE i x * b y z + powE i (x-y) * (b x z - b y z) + powE i (y-z) * (b x y - b x z)

def three (i j k : ℕ) : Tri := insertOne i (two j k)

theorem split_three (i j k : ℕ) (x y z : ℂ) :
    split3 (three i j k) x y z =
    powE i x * two j k y z + powE j x * two i k y z + powE k x * two i j y z := by
  unfold split3 three insertOne two
  rw [powE_swap i x y,powE_swap i x z,powE_swap j x y,powE_swap j x z]
  ring

set_option maxHeartbeats 1500000 in
theorem split_sharp (i j k : ℕ) (x y z : ℂ) :
    split3 (sharp (three i j k)) x y z = split3 (three i j k) x y (y+z) := by
  rw [split_three]
  unfold split3 sharp three insertOne two
  rw [show y+x=x+y by ring,show y+z+x=x+y+z by ring]
  simp only [show x-(x+y) = -y by ring,show y-(x+y)= -x by ring,
    show x+y-(x+y+z)= -z by ring,show x-(x+y+z)= -(y+z) by ring,
    show y-(x+y+z)= -(x+z) by ring,show y-(y+z)= -z by ring,
    show y+z-(x+y+z)= -x by ring,powE_neg]
  ring

theorem triple_three (i j k : ℕ) : Triple (three i j k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, split_sharp i j k⟩
  · intro x y z hx hy hz
    have h := (double_two j k).polynomial
    have A := h x y hx hy
    have B := h x z hx hz
    have C := h y z hy hz
    exact (((hx.pow _).mul C).add (((hx.sub hy).pow _).mul (B.sub C))).add
      (((hy.sub hz).pow _).mul (A.sub B))
  · intro x y z
    unfold three insertOne
    rw [show -x - -y = -(x-y) by ring,show -y - -z = -(y-z) by ring]
    simp only [powE_neg,two_neg]
  · intro x y z
    simp only [split_three,powE_neg]
  · intro y z
    simp [split_three]
  · intro x
    rw [show split3 (three i j k) x = (fun y z => powE i x * two j k y z +
        powE j x * two i k y z + powE k x * two i j y z) from
          funext (fun y => funext (split_three i j k x y))]
    exact (((double_two j k).scale _).add ((double_two i k).scale _)).add
      ((double_two i j).scale _)

set_option maxHeartbeats 2000000 in
theorem noPos_split (h : NoPositive f) : NoPositive (split3 f) := by
  intro x y z
  linear_combination (norm := (simp only [split3,trim,evenSum,neg_zero];ring))
    h x y z + h y x z + h y z x

theorem Triple.slice (hf : Triple f) (h : NoPositive f) (x y z : ℂ) :
    pos2 (split3 f x) y z = 0 := by
  have e (a b : ℂ) : evenSum (split3 f) x a b =
      2 * (split3 f x a b + split3 f x (-a) b) := by
    have t1 := (hf.dbl x).neg (-a) b
    rw [neg_neg] at t1
    unfold evenSum
    rw [hf.even,hf.even,t1,(hf.dbl x).neg]
    ring
  have h0 (a b : ℂ) : evenSum (split3 f) 0 a b = 0 := by simp [evenSum,hf.zero]
  have ha := (hf.dbl x).neg y 0
  rw [neg_zero] at ha
  have w := noPos_split h x y z
  unfold trim at w
  simp only [e,h0,neg_zero,ha] at w
  unfold pos2
  linear_combination w / 4

theorem Triple.vanish (hf : Triple f) (h : ∀ x y z, pos3 f x y z = 0) :
    ∀ x y z, f x y z = 0 := by
  have hz : NoPositive f := by
    intro x y z
    have e := h x y z
    unfold pos3 at e
    linear_combination 4 * e
  have hs : Shuff f := fun x => (hf.dbl x).zero (hf.slice hz x)
  have ht : Shuff (sharp f) := by
    intro x y z
    exact (hf.compat x y z).trans (hs x y (y+z))
  exact project_injective hf.polynomial hf.neg hs ht hz

end
end BrownThree

/-! ## 12  BrownBinomial -/

/- Zero-based index i corresponds to the odd index 2(i+1)+1. -/
namespace BrownThree
noncomputable section
open Finset

def beta (i p q : ℕ) : ℚ :=
  (Nat.choose (2*(i+1)) (2*(q+1)) : ℚ) - Nat.choose (2*(i+1)) (2*(p+1))

def evenShift (i : ℕ) (x y : ℂ) : ℂ := (powE i (x+y) + powE i (x-y))/2

def correction (i j : ℕ) (x y : ℂ) : ℂ :=
  powE j x * (evenShift i x y - powE i x) - powE j y * (evenShift i x y - powE i y)

private theorem sum_pairs (a : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ range (2*m+1), a k =
      ∑ j ∈ range (m+1), a (2*j) + ∑ j ∈ range m, a (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ (fun j => a (2*j)) (m+1),sum_range_succ (fun j => a (2*j+1)) m]
    rw [show 2*(m+1) = 2*m+1+1 by omega]
    ring_nf

private theorem shift_expansion (i : ℕ) (x y : ℂ) :
    evenShift i x y =
      ∑ j ∈ range (i+1+1),
        x^(2*j) * y^(2*(i+1)-2*j) * (Nat.choose (2*(i+1)) (2*j) : ℂ) := by
  have e (x : ℂ) : powE i (x+y) =
      ∑ j ∈ range (i+1+1),
        x^(2*j) * y^(2*(i+1)-2*j) * (Nat.choose (2*(i+1)) (2*j) : ℂ)
      + ∑ j ∈ range (i+1),
        x^(2*j+1) * y^(2*(i+1)-(2*j+1)) * (Nat.choose (2*(i+1)) (2*j+1) : ℂ) := by
    rw [powE,add_pow,sum_pairs]
  unfold evenShift
  rw [show x-y = -(-x+y) by ring,powE_neg,e x,e (-x)]
  simp only [pow_succ (-x) (2*_),pow_mul (-x) 2,neg_sq,mul_neg,neg_mul,
    Finset.sum_neg_distrib]
  ring_nf

private theorem half_correction (i j : ℕ) (x y : ℂ) :
    powE j y * (evenShift i x y - powE i y) =
      ∑ p ∈ range (i+j+1),
        (Nat.choose (2*(i+1)) (2*(p+1)) : ℂ) * (powE p x * powE (i+j-p) y) := by
  rw [shift_expansion, sum_range_succ']
  have tz : x^(2*0) * y^(2*(i+1)-2*0) * (Nat.choose (2*(i+1)) (2*0) : ℂ) =
      powE i y := by simp [powE]
  rw [tz,add_sub_cancel_right,Finset.mul_sum]
  let F (p : ℕ) : ℂ :=
    (Nat.choose (2*(i+1)) (2*(p+1)) : ℂ) * (powE p x * powE (i+j-p) y)
  trans ∑ p ∈ range (i+1), F p
  · apply sum_congr rfl
    intro p hp
    rw [mem_range] at hp
    unfold F powE
    rw [show 2*(i+j-p+1) = 2*(j+1) + (2*(i+1)-2*(p+1)) by omega, pow_add]
    ring_nf
  · apply sum_subset (range_mono (by omega))
    intro p _ hp
    rw [mem_range] at hp
    unfold F
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul]

theorem correction_sum (i j : ℕ) (x y : ℂ) :
    correction i j x y = ∑ p ∈ range (i+j+1),
      (beta i p (i+j-p) : ℂ) * (powE p x * powE (i+j-p) y) := by
  have symm : evenShift i y x = evenShift i x y := by
    unfold evenShift
    rw [add_comm y x,powE_swap i x y]
  unfold correction
  rw [half_correction i j x y,← symm,half_correction i j y x]
  rw [← sum_range_reflect _ (i+j+1), ← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [mem_range] at hp
  rw [show i+j+1-1-p = i+j-p by omega,show i+j-(i+j-p) = p by omega]
  unfold beta
  push_cast
  ring_nf

theorem pos2_two (i j : ℕ) (x y : ℂ) :
    pos2 (two i j) x y = powE i x * powE j y + correction i j x y := by
  unfold pos2 two correction evenShift
  rw [show -x-y = -(x+y) by ring]
  simp only [powE_neg,powE_zero,zero_sub,sub_zero]
  ring_nf

end
end BrownThree

/-! ## 13  BrownInsertion -/

namespace BrownThree
noncomputable section
open Finset

def biEven (b : Bi) : Bi := fun x y => (b x y + b (-x) y)/2

def evenInsert (i : ℕ) (b : Bi) : Tri := fun x y z =>
  powE i x * b y z + evenShift i x y * (b x z - b y z) +
    evenShift i y z * (b x y - b x z)

def reduced (i : ℕ) (b : Bi) : Tri := trim (evenInsert i b)

private theorem even_insert (i : ℕ) {b : Bi} (hb : Double b) (x y z : ℂ) :
    evenSum (insertOne i b) x y z = 4 * evenInsert i (biEven b) x y z := by
  have flip (u v : ℂ) : b u (-v) = b (-u) v := by
    simpa only [neg_neg] using hb.neg (-u) v
  have h1 (u v : ℂ) : powE i (-u + v) = powE i (u-v) := by
    rw [show -u + v = -(u-v) by ring,powE_neg]
  have h2 (u v : ℂ) : powE i (-u-v) = powE i (u+v) := by
    rw [show -u-v = -(u+v) by ring, powE_neg]
  simp only [evenSum,insertOne,evenInsert,biEven,evenShift,powE_neg,h1,h2,sub_neg_eq_add,
    hb.neg,flip]
  ring

private theorem reduced_missing (i : ℕ) (a b : ℂ → ℂ) (c : ℂ) (x y z : ℂ) :
    reduced i (fun u v => a u + b v - c) x y z = 0 := by
  unfold reduced trim evenInsert
  ring

theorem reduced_add (i : ℕ) (a b : Bi) (x y z : ℂ) :
    reduced i (fun u v => a u v + b u v) x y z = reduced i a x y z + reduced i b x y z := by
  unfold reduced trim evenInsert
  ring

theorem reduced_scale (i : ℕ) (r : ℂ) (a : Bi) (x y z : ℂ) :
    reduced i (fun u v => r * a u v) x y z = r * reduced i a x y z := by
  unfold reduced trim evenInsert
  ring

theorem reduced_sum {α : Type} (s : Finset α) (i : ℕ)
    (r : α → ℂ) (a : α → Bi) (x y z : ℂ) :
    reduced i (fun u v => ∑ t ∈ s, r t * a t u v) x y z =
      ∑ t ∈ s, r t * reduced i (a t) x y z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduced,trim,evenInsert]
  | @insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    rw [reduced_add, reduced_scale, ih]

theorem pos_insert (i : ℕ) {b : Bi} (hb : Double b) (x y z : ℂ) :
    pos3 (insertOne i b) x y z = reduced i (pos2 b) x y z := by
  have eq : biEven b = fun u v => pos2 b u v + (b u 0 + b 0 v - b 0 0) := by
    funext u v
    unfold biEven pos2
    ring
  calc
    _ = reduced i (biEven b) x y z := by
      simp only [pos3,reduced,trim,even_insert i hb]
      ring
    _ = _ := by
      rw [eq,reduced_add,reduced_missing i (fun u => b u 0) (b 0) (b 0 0),add_zero]

def mon2 (j k : ℕ) : Bi := fun u v => powE j u * powE k v

theorem reduced_mono (i j k : ℕ) (x y z : ℂ) :
    reduced i (mon2 j k) x y z =
      powE i x * (powE j y * powE k z) +
      correction i j x y * powE k z + powE j x * correction i k y z := by
  have a (u : ℂ) : evenShift i 0 u = powE i u := by
    simp only [evenShift,zero_add,zero_sub,powE_neg]
    ring
  have b (u : ℂ) : evenShift i u 0 = powE i u := by
    simp only [evenShift, add_zero, sub_zero]
    ring
  simp only [reduced,trim,evenInsert,mon2,correction,powE_zero,a,b]
  ring

end
end BrownThree

/-! ## 14  BrownIndex -/

/- The weight is 2*n+9.  A triple (a,b,c) labels (2a+3,2b+3,2c+3). -/
namespace BrownThree
noncomputable section
open Finset

@[ext] structure Idx (n : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  total : a + b + c = n
  deriving DecidableEq

variable {n : ℕ}

instance (n : ℕ) : Fintype (Idx n) :=
  Fintype.ofInjective (fun v : Idx n =>
    (⟨v.a, by have := v.total; omega⟩, ⟨v.b, by have := v.total; omega⟩) :
      Idx n → Fin (n+1) × Fin (n+1)) (by
        intro i j h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        have := i.total
        have := j.total
        apply Idx.ext <;> omega)

def U (n : ℕ) : Matrix (Idx n) (Idx n) ℚ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.a = u.a then beta u.b v.b v.c else 0)

def W (n : ℕ) : Matrix (Idx n) (Idx n) ℚ := Matrix.of fun u v =>
  (if u = v then 1 else 0) + (if v.c = u.c then beta u.a v.a v.b else 0) +
    (if v.a = u.b then beta u.a v.b v.c else 0)

def brownC (n : ℕ) : Matrix (Idx n) (Idx n) ℚ := U n * W n

theorem sum_first (a b c : ℕ) (h : a+b+c = n) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ v : Idx n, if v.a = a then F v.a v.b v.c else 0) =
      ∑ p ∈ range (b+c+1), F a p (b+c-p) := by
  rw [← sum_filter]
  refine sum_bij (fun v _ => v.b) ?_ ?_ ?_ ?_
  · intro v hv
    have := (mem_filter.mp hv).2
    have := v.total
    rw [mem_range]
    omega
  · intro v hv w hw eq
    have := (mem_filter.mp hv).2
    have := (mem_filter.mp hw).2
    have := v.total
    have := w.total
    apply Idx.ext <;> omega
  · intro p hp
    rw [mem_range] at hp
    exact ⟨⟨a,p,b+c-p,by omega⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro v hv
    have va := (mem_filter.mp hv).2
    have := v.total
    rw [va,show b+c-v.b = v.c by omega]

theorem sum_last (a b c : ℕ) (h : a+b+c = n) (F : ℕ → ℕ → ℕ → ℂ) :
    (∑ v : Idx n, if v.c = c then F v.a v.b v.c else 0) =
      ∑ p ∈ range (a+b+1), F p (a+b-p) c := by
  rw [← sum_filter]
  refine sum_bij (fun v _ => v.a) ?_ ?_ ?_ ?_
  · intro v hv
    have := (mem_filter.mp hv).2
    have := v.total
    rw [mem_range]
    omega
  · intro v hv w hw eq
    have := (mem_filter.mp hv).2
    have := (mem_filter.mp hw).2
    have := v.total
    have := w.total
    apply Idx.ext <;> omega
  · intro p hp
    rw [mem_range] at hp
    exact ⟨⟨p,a+b-p,c,by omega⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  · intro v hv
    have vc := (mem_filter.mp hv).2
    have := v.total
    rw [vc,show a+b-v.a = v.b by omega]

end
end BrownThree

/-! ## 15  BrownRows -/

/- Coefficient-by-coefficient comparison with the two factors in Brown's matrix. -/
namespace BrownThree
noncomputable section
open Finset
variable {n : ℕ}

def mon (v : Idx n) : Tri := fun x y z => powE v.a x * (powE v.b y * powE v.c z)
def row (u : Idx n) : Tri := three u.a u.b u.c

private theorem cast_cond (p : Prop) [Decidable p] (q : ℚ) :
    ((if p then q else 0 : ℚ) : ℂ) = if p then (q : ℂ) else 0 := by
  split <;> simp

theorem u_expand (u : Idx n) (x y : ℂ) :
    pos2 (two u.b u.c) x y =
      ∑ v : Idx n, (U n u v : ℂ) * mon2 v.b v.c x y := by
  rw [pos2_two,correction_sum]
  simp only [U,Matrix.of_apply,Rat.cast_add,cast_cond,Rat.cast_one,add_mul,ite_mul,
    zero_mul,one_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
  rw [sum_first _ _ _ u.total (fun _ b c => (beta u.b b c : ℂ) * mon2 b c x y)]
  rfl

theorem w_expand (u : Idx n) (x y z : ℂ) :
    reduced u.a (mon2 u.b u.c) x y z =
      ∑ v : Idx n, (W n u v : ℂ) * mon v x y z := by
  rw [reduced_mono,correction_sum,correction_sum,sum_mul,mul_sum]
  simp only [W,Matrix.of_apply,Rat.cast_add,cast_cond,Rat.cast_one,add_mul,ite_mul,
    zero_mul,one_mul,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,mon]
  have hh : u.b + u.a + u.c = n := by rw [add_comm u.b]; exact u.total
  rw [sum_last _ _ _ u.total
        (fun a b c => (beta u.a a b : ℂ) * (powE a x * (powE b y * powE c z))),
      sum_first _ _ _ hh
        (fun a b c => (beta u.a b c : ℂ) * (powE a x * (powE b y * powE c z)))]
  simp only [mul_assoc,mul_left_comm]

theorem projected_row (u : Idx n) (x y z : ℂ) :
    pos3 (row u) x y z =
      ∑ v : Idx n, (brownC n u v : ℂ) * mon v x y z := by
  have e : pos2 (two u.b u.c) =
      (fun s t => ∑ v : Idx n, (U n u v : ℂ) * mon2 v.b v.c s t) :=
    funext fun s => funext (u_expand u s)
  unfold row three
  rw [pos_insert u.a (double_two u.b u.c),e,
      reduced_sum univ u.a (fun v => (U n u v : ℂ)) (fun v => mon2 v.b v.c)]
  simp only [brownC,Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul,sum_mul]
  rw [sum_comm (s := univ) (t := univ)]
  apply sum_congr rfl
  intro v _
  by_cases h : v.a = u.a
  · rw [← h,w_expand,mul_sum]
    simp only [mul_assoc]
  · have ne : u ≠ v := fun e => h (congrArg Idx.a e.symm)
    have zero : U n u v = 0 := by simp [U,ne,h]
    simp [zero]

end
end BrownThree

/-! ## 16  BrownRank -/

/- Unconditional kernel and rank comparison, for every n. -/
namespace BrownThree
noncomputable section
open Finset
variable {n : ℕ}

abbrev Coeff (n : ℕ) := Idx n → ℚ

def combine (b : Idx n → Tri) : Coeff n →ₗ[ℚ] Tri where
  toFun r x y z := ∑ u, (r u : ℂ) * b u x y z
  map_add' r s := by
    funext x y z
    simp only [Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]
  map_smul' t r := by
    funext x y z
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Rat.smul_def,Rat.cast_mul,
      mul_sum,mul_assoc]

def full (n : ℕ) : Coeff n →ₗ[ℚ] Tri := combine row
def encode (n : ℕ) : Coeff n →ₗ[ℚ] Tri := combine mon

theorem combine_eval (b : Idx n → Tri) (r : Coeff n) (x y z : ℂ) :
    combine b r x y z = ∑ u, (r u : ℂ) * b u x y z := rfl

theorem triple_full (r : Coeff n) : Triple (full n r) := by
  suffices ∀ s : Finset (Idx n), Triple (fun x y z => ∑ u ∈ s, (r u : ℂ) * row u x y z) from
    this univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty,zero_mul] using (triple_three 0 0 0).scale 0
  | @insert u s h ih =>
    simp only [sum_insert h]
    exact ((triple_three u.a u.b u.c).scale (r u : ℂ)).add ih

private theorem pos_combine (b : Idx n → Tri) (r : Coeff n) (x y z : ℂ) :
    pos3 (combine b r) x y z = ∑ u, (r u : ℂ) * pos3 (b u) x y z := by
  simp only [pos3,trim,evenSum,combine_eval,← sum_add_distrib,← sum_sub_distrib,
    div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro u _
  ring

theorem matrix_as_projection (r : Coeff n) :
    pos3 (full n r) = encode n ((brownC n).vecMulLinear r) := by
  funext x y z
  rw [full,encode,pos_combine,combine_eval,Matrix.vecMulLinear_apply]
  simp only [projected_row,Matrix.vecMul,dotProduct,Rat.cast_sum,Rat.cast_mul,
    mul_sum,sum_mul,mul_assoc]
  exact Finset.sum_comm

def place (u : Idx n) := 2*(u.a+1) + (n+1)*(2*(u.b+1))

private theorem place_inj : Function.Injective (@place n) := by
  intro u v h
  unfold place at h
  have e : u.a + (n+1)*u.b = v.a + (n+1)*v.b := by nlinarith
  have ua := u.total
  have va := v.total
  have a := congrArg (· % (n+1)) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show u.a < n+1 by omega),
    Nat.mod_eq_of_lt (show v.a < n+1 by omega)] at a
  rw [a] at e
  have b := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) (Nat.add_left_cancel e)
  apply Idx.ext <;> omega

open Polynomial in
theorem encode_inj : Function.Injective (encode n) := by
  suffices ∀ r : Coeff n, encode n r = 0 → r = 0 by
    intro r s h
    exact sub_eq_zero.mp (this (r-s) (by rw [map_sub,h,sub_self]))
  intro r h
  have hp : (∑ u, C (r u : ℂ) * X^(place u) : ℂ[X]) = 0 := by
    apply Polynomial.funext
    intro t
    have hh := congrFun (congrFun (congrFun h t) (t^(n+1))) 1
    simp only [encode,combine_eval,mon,powE,Pi.zero_apply,one_pow,mul_one] at hh
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,place,pow_add,
      pow_mul t (n+1)] using hh
  funext u
  have e := congrArg (fun p : ℂ[X] => p.coeff (place u)) hp
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,place_inj.eq_iff,coeff_zero,
    sum_ite_eq,mem_univ,ite_true] at e
  exact_mod_cast e

theorem brown_kernel (n : ℕ) :
    LinearMap.ker (brownC n).vecMulLinear = LinearMap.ker (full n) := by
  ext r
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    have hp := matrix_as_projection r
    rw [h,map_zero] at hp
    funext x y z
    exact (triple_full r).vanish (by rw [hp]; exact fun _ _ _ => rfl) x y z
  · intro h
    apply encode_inj
    rw [map_zero,← matrix_as_projection,h]
    funext x y z
    simp [pos3,trim,evenSum]

theorem brown_rank (n : ℕ) :
    (brownC n).rank = Module.finrank ℚ (LinearMap.range (full n)) := by
  rw [← Matrix.rank_transpose,Matrix.rank,Matrix.mulVecLin_transpose]
  have h := (brownC n).vecMulLinear.finrank_range_add_finrank_ker
  rw [brown_kernel] at h
  exact Nat.add_right_cancel (h.trans (full n).finrank_range_add_finrank_ker.symm)

end
end BrownThree

/-! ## 17  BrownSplit -/

/- Split the unprojected kernel using the (1,2)-unshuffle. -/
namespace BrownThree
noncomputable section
open Finset LinearMap
variable {n : ℕ}

def exchange (n : ℕ) : Idx n ≃ Idx n where
  toFun u := ⟨u.b,u.a,u.c,by have := u.total; omega⟩
  invFun u := ⟨u.b,u.a,u.c,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def rotate (n : ℕ) : Idx n ≃ Idx n where
  toFun u := ⟨u.b,u.c,u.a,by have := u.total; omega⟩
  invFun u := ⟨u.c,u.a,u.b,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def delta (n : ℕ) : Coeff n →ₗ[ℚ] Coeff n where
  toFun r u := r u + r (exchange n u) + r (rotate n u)
  map_add' r s := by funext u; simp only [Pi.add_apply]; ring
  map_smul' t r := by
    funext u
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_add]

def pairRow (u : Idx n) : Tri := fun x y z => powE u.a x * two u.b u.c y z
def pair (n : ℕ) : Coeff n →ₗ[ℚ] Tri := combine pairRow
def vp (n : ℕ) := ker (pair n)
def lie (n : ℕ) := ker (delta n)
def inner (n : ℕ) := ker (full n) ⊓ lie n

private theorem combine_delta (r : Coeff n) (b : Idx n → Tri) (x y z : ℂ) :
    combine b (delta n r) x y z =
      ∑ u : Idx n, (r u : ℂ) *
        (b u x y z + b ((exchange n).symm u) x y z + b ((rotate n).symm u) x y z) := by
  have reindex (e : Idx n ≃ Idx n) :
      (∑ u, (r (e u) : ℂ) * b u x y z) =
        ∑ u, (r u : ℂ) * b (e.symm u) x y z := by
    simpa only [e.symm_apply_apply] using
      e.sum_comp (fun u => (r u : ℂ) * b (e.symm u) x y z)
  simp only [combine_eval,delta,LinearMap.coe_mk,AddHom.coe_mk,
    Rat.cast_add,add_mul,mul_add,sum_add_distrib,reindex]

theorem split_full (r : Coeff n) :
    split3 (full n r) = pair n (delta n r) := by
  funext x y z
  rw [pair,combine_delta]
  simp only [split3,full,combine_eval,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  intro u _
  exact congrArg (fun t => (r u : ℂ) * t) (split_three u.a u.b u.c x y z)

theorem split_encode (r : Coeff n) :
    split3 (encode n r) = encode n (delta n r) := by
  funext x y z
  rw [encode,combine_delta]
  simp only [split3,combine_eval,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  intro u _
  change (r u : ℂ) * (powE u.a x * (powE u.b y * powE u.c z) +
    powE u.a y * (powE u.b x * powE u.c z) + powE u.a y * (powE u.b z * powE u.c x)) =
    (r u : ℂ) * (powE u.a x * (powE u.b y * powE u.c z) +
    powE u.b x * (powE u.a y * powE u.c z) + powE u.c x * (powE u.a y * powE u.b z))
  ring

theorem pair_eval (r : Coeff n) (x y z : ℂ) :
    pair n r x y z = encode n r x y z + encode n r x (y-z) y - encode n r x (y-z) z := by
  simp only [pair,encode,combine_eval,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  unfold pairRow two mon
  ring

theorem skew_of_vp {r : Coeff n} (h : r ∈ vp n) (x y z : ℂ) :
    encode n r x y z + encode n r x z y = 0 := by
  have hh : pair n r = 0 := h
  have eq (a : ℂ) : encode n r x (z-y) a = encode n r x (y-z) a := by
    simp only [encode,combine_eval,mon,powE_swap _ y z]
  have t := pair_eval r x y z
  have s := pair_eval r x z y
  rw [hh,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply] at t
  rw [hh,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,eq,eq] at s
  linear_combination -t - s

theorem mem_vp_iff (r : Coeff n) :
    r ∈ vp n ↔
      (∀ x y z, encode n r x y z + encode n r x z y = 0) ∧
      (∀ x y z, encode n r x y z + encode n r x (z-y) y + encode n r x z (y-z) = 0) := by
  have eq (x y z : ℂ) : encode n r x (z-y) y = encode n r x (y-z) y := by
    simp only [encode,combine_eval,mon,powE_swap _ y z]
  constructor
  · intro h
    refine ⟨skew_of_vp h, ?_⟩
    intro x y z
    have hh : pair n r = 0 := h
    have t := pair_eval r x y z
    rw [hh,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply] at t
    rw [eq]
    linear_combination -t + skew_of_vp h x (y-z) z
  · rintro ⟨hs,hp⟩
    change pair n r = 0
    funext x y z
    have t := hp x y z
    rw [eq] at t
    rw [pair_eval,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply]
    linear_combination t - hs x (y-z) z

theorem delta_vp {r : Coeff n} (h : r ∈ vp n) : delta n r = r := by
  apply encode_inj
  rw [← split_encode]
  funext x y z
  unfold split3
  linear_combination skew_of_vp h y x z

theorem full_vp (n : ℕ) : vp n ≤ ker (full n) := by
  intro r h
  have hp : pair n r = 0 := h
  change full n r = 0
  funext x y z
  have eval : full n r x y z =
      pair n r x y z + (pair n r (x-y) x z - pair n r (x-y) y z) +
        (pair n r (y-z) x y - pair n r (y-z) x z) := by
    simp only [full,pair,combine_eval,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    unfold row three insertOne pairRow
    ring
  rw [eval,hp]
  simp

theorem full_split (n : ℕ) : ker (full n) = vp n ⊔ inner n := by
  apply le_antisymm
  · intro r hr
    have hd : delta n r ∈ vp n := by
      change pair n (delta n r) = 0
      rw [← split_full, show full n r = 0 from hr]
      funext x y z
      simp [split3]
    refine Submodule.mem_sup.mpr ⟨delta n r,hd,r - delta n r,?_,by abel⟩
    refine ⟨(ker (full n)).sub_mem hr (full_vp n hd),?_⟩
    change delta n (r - delta n r) = 0
    rw [map_sub,delta_vp hd,sub_self]
  · exact sup_le (full_vp n) inf_le_left

theorem split_disjoint (n : ℕ) : Disjoint (vp n) (inner n) := by
  rw [Submodule.disjoint_def]
  intro r h g
  exact (delta_vp h).symm.trans (show delta n r = 0 from g.2)

end
end BrownThree

/-! ## 18  BrownDimension -/

namespace BrownThree
noncomputable section
open LinearMap Module

/- Counting all positive odd triples of weight 2*n+9. -/
private def triEquiv (n : ℕ) : Idx n ≃ Σ i : Fin (n+1), Fin (i.val+1) where
  toFun u := ⟨⟨u.a+u.b,by have := u.total; omega⟩,⟨u.a,by simp⟩⟩
  invFun v := ⟨v.2.val,v.1.val-v.2.val,n-v.1.val,by omega⟩
  left_inv u := by
    have := u.total
    apply Idx.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    change j < i+1 at hj
    have eq (p q k : ℕ) (hp : p < n+1) (hq : q < n+1) (a : k < p+1)
        (b : k < q+1) (h : p = q) :
        (⟨⟨p,hp⟩,⟨k,a⟩⟩ : Σ i : Fin (n+1), Fin (i.val+1)) =
          ⟨⟨q,hq⟩,⟨k,b⟩⟩ := by subst q; rfl
    apply eq (j+(i-j)) i j
    omega

theorem count_triples (n : ℕ) : finrank ℚ (Coeff n) = (n+2).choose 2 := by
  unfold Coeff
  rw [finrank_pi,Fintype.card_congr (triEquiv n),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),Nat.choose_two_right,
    ← Finset.sum_range_id,Finset.sum_range_succ' (fun i => i) (n+1),add_zero]

/-- Coefficient of O(t) S(t) at weight 2*n+9, counting a+2b+3c+3=n. -/
def countOS (n : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
    if 2*b + 3*c + 3 ≤ n then 1 else 0

/-- Cyclically move the first tensor factor to the end. -/
def move (n : ℕ) : Coeff n →ₗ[ℚ] Coeff n where
  toFun r u := r ((rotate n).symm u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- On V ⊗ P, this sends v ⊗ p to the commutator [v,p]. -/
def bracket (n : ℕ) : vp n →ₗ[ℚ] Coeff n :=
  (LinearMap.id - move n).domRestrict (vp n)

def pv (n : ℕ) := Submodule.map (move n) (vp n)

theorem bracket_apply {n : ℕ} (p : vp n) :
    bracket n p = p.val - move n p.val := rfl

/-- The ordinary relations corresponding to Brown, (7.4), (7.7), (7.10).
    This record is an intermediate result. BrownComplete.lean constructs
    all three fields for every n in the theorem ordinary_results. -/
structure OrdinaryResults (n : ℕ) : Prop where
  period_dimension : finrank ℚ (vp n) = countOS n
  bracket_injective : Function.Injective (bracket n)
  bracket_exact : inner n = range (bracket n)

theorem rank_plus_relations (n : ℕ) :
    (brownC n).rank + (finrank ℚ (vp n) + finrank ℚ (inner n)) = (n+2).choose 2 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (vp n) (inner n)
  rw [(split_disjoint n).eq_bot,← full_split] at he
  simp only [finrank_bot,add_zero] at he
  rw [brown_rank,← he,finrank_range_add_finrank_ker,count_triples]

theorem brown_formula {n : ℕ} (h : OrdinaryResults n) :
    (brownC n).rank + 2 * countOS n = (n+2).choose 2 := by
  have e := rank_plus_relations n
  rw [h.bracket_exact,finrank_range_of_inj h.bracket_injective,
    h.period_dimension,← two_mul] at e
  exact e

theorem brown_period_kernel {n : ℕ} (h : OrdinaryResults n) :
    ker (brownC n).vecMulLinear = vp n ⊔ pv n ∧ Disjoint (vp n) (pv n) := by
  have eq : ker (brownC n).vecMulLinear = vp n ⊔ pv n := by
    rw [brown_kernel,full_split,h.bracket_exact]
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rintro _ ⟨p,rfl⟩
      rw [bracket_apply]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left p.property)
        (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨p.val,p.property,rfl⟩))
    · refine sup_le le_sup_left ?_
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
      let p : vp n := ⟨y,hy⟩
      rw [show move n y = y - bracket n p from (sub_sub_cancel y _).symm]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hy)
        (Submodule.mem_sup_right (LinearMap.mem_range_self _ p))
  refine ⟨eq,Submodule.disjoint_def.mpr ?_⟩
  intro x hx hx'
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx'
  let p : vp n := ⟨y,hy⟩
  have t : bracket n p ∈ inner n := by rw [h.bracket_exact]; exact mem_range_self _ _
  have s : bracket n p ∈ vp n := (vp n).sub_mem hy hx
  have b0 := Submodule.disjoint_def.mp (split_disjoint n) _ s t
  have yp : p = 0 := h.bracket_injective (b0.trans (map_zero _).symm)
  have yz : y = 0 := congrArg Subtype.val yp
  rw [yz,map_zero]

end
end BrownThree

/-! ## 19  BrownIhara -/

/- Coordinate check of the comparison with (6.3), (6.4) and (7.10)
   of Brown's paper, including the reversal in the final insertion. -/
namespace BrownThree
noncomputable section
open Finset
variable {n : ℕ}

def back (n : ℕ) : Idx n ≃ Idx n where
  toFun u := ⟨u.a,u.c,u.b,by have := u.total; omega⟩
  invFun u := ⟨u.a,u.c,u.b,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

def mirror (n : ℕ) : Idx n ≃ Idx n where
  toFun u := ⟨u.c,u.b,u.a,by have := u.total; omega⟩
  invFun u := ⟨u.c,u.b,u.a,by have := u.total; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Linear extension of abc ↦ [a,[b,c]] = abc - acb - bca + cba. -/
def commutator (n : ℕ) : Coeff n →ₗ[ℚ] Coeff n where
  toFun r u := r u - r (back n u) - r ((rotate n).symm u) + r (mirror n u)
  map_add' _ _ := by funext u; simp only [Pi.add_apply]; ring
  map_smul' t r := by
    funext u
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add]

theorem commutator_fixed {r : Coeff n} (h : r ∈ lie n) :
    commutator n r = (3 : ℚ) • r := by
  have e : ∀ u : Idx n, r u + r (exchange n u) + r (rotate n u) = 0 :=
    fun u => congrFun (show delta n r = 0 from h) u
  funext u
  have a := e u
  have b : r (mirror n u) + r (rotate n u) + r (exchange n u) = 0 := e (mirror n u)
  have c : r (back n u) + r ((rotate n).symm u) + r (mirror n u) = 0 := e (back n u)
  change r u - r (back n u) - r ((rotate n).symm u) + r (mirror n u) = 3 * r u
  linear_combination 2*b - 2*a - c

theorem lie_eq_range (n : ℕ) : lie n = LinearMap.range (commutator n) := by
  apply le_antisymm
  · intro r h
    refine ⟨(3:ℚ)⁻¹ • r, ?_⟩
    rw [map_smul,commutator_fixed h,inv_smul_smul₀ (by norm_num : (3:ℚ) ≠ 0)]
  · rintro _ ⟨r,rfl⟩
    change delta n (commutator n r) = 0
    funext u
    change r u - r (back n u) - r ((rotate n).symm u) + r (mirror n u) +
      (r (exchange n u) - r (rotate n u) - r (mirror n u) + r ((rotate n).symm u)) +
      (r (rotate n u) - r (exchange n u) - r u + r (back n u)) = 0
    ring

def iharaTwo (j k : ℕ) : Bi := fun x y => two j k x y - two k j x y

def insertTwo (b : Bi) (i : ℕ) : Tri := fun x y z =>
  b x y * powE i z + b (y-x) (z-x) * powE i x + b (y-z) (x-z) * powE i z

def iharaThree (i j k : ℕ) : Tri := fun x y z =>
  insertOne i (iharaTwo j k) x y z - insertTwo (iharaTwo j k) i x y z

set_option maxHeartbeats 1500000 in
theorem outer_insert (i j k : ℕ) (x y z : ℂ) :
    three j k i x y z - three k j i x y z = insertTwo (iharaTwo j k) i x y z := by
  unfold three insertOne insertTwo iharaTwo two
  simp only [show y-x-(z-x) = y-z by ring,show y-z-(x-z) = y-x by ring,
    powE_swap _ x y,powE_swap _ x z]
  ring

theorem ihara_action (i j k : ℕ) (x y z : ℂ) :
    three i j k x y z - three i k j x y z - three j k i x y z + three k j i x y z =
      iharaThree i j k x y z := by
  rw [iharaThree,← outer_insert]
  unfold three insertOne iharaTwo
  ring

theorem full_commutator (r : Coeff n) :
    full n (commutator n r) = combine (fun u => iharaThree u.a u.b u.c) r := by
  funext x y z
  have reindex (e : Idx n ≃ Idx n) :
      (∑ u, (r (e u) : ℂ) * row u x y z) =
        ∑ u, (r u : ℂ) * row (e.symm u) x y z := by
    simpa only [e.symm_apply_apply] using
      e.sum_comp (fun u => (r u : ℂ) * row (e.symm u) x y z)
  simp only [full,combine_eval,commutator,LinearMap.coe_mk,AddHom.coe_mk,
    Rat.cast_add,Rat.cast_sub,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    reindex]
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [← mul_sub,← mul_sub,← mul_add]
  exact congrArg (fun t => (r u : ℂ) * t) (ihara_action u.a u.b u.c x y z)

end
end BrownThree

/-! ## 20  BrownHom -/

/- Homogeneous rational polynomial functions. The grading is an explicit index.
   Keeping functions in the statements makes changes of variables transparent. -/
namespace BrownThree
noncomputable section
open Finset
abbrev Q3 := ℚ → ℚ → ℚ → ℚ

inductive H (d : ℕ) : Q3 → Prop where
  | zero : H d (fun _ _ _ => 0)
  | atom (a b c : ℕ) (t : ℚ) (h : a+b+c=d) :
      H d (fun x y z => t * (x^a * (y^b * z^c)))
  | add {f g : Q3} : H d f → H d g → H d (fun x y z => f x y z + g x y z)

namespace H
variable {d e : ℕ} {f g : Q3}

theorem scale (hf : H d f) (r : ℚ) : H d (fun x y z => r * f x y z) := by
  induction hf with
  | zero => simpa only [mul_zero] using H.zero (d := d)
  | atom a b c t h => simpa only [mul_assoc] using H.atom a b c (r*t) h
  | add _ _ ha hb => simp only [mul_add]; exact ha.add hb

theorem neg (hf : H d f) : H d (fun x y z => -f x y z) := by
  simpa only [neg_one_mul] using hf.scale (-1)

theorem sub (hf : H d f) (hg : H d g) : H d (fun x y z => f x y z - g x y z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mono (a b c : ℕ) (h : a+b+c=d) : H d (fun x y z => x^a * (y^b * z^c)) := by
  simpa only [one_mul] using H.atom a b c 1 h

theorem mul (hf : H d f) (hg : H e g) : H (d+e) (fun x y z => f x y z * g x y z) := by
  induction hf with
  | zero => simp only [zero_mul]; exact H.zero
  | add _ _ ha hb => simp only [add_mul]; exact ha.add hb
  | atom a b c t h =>
    induction hg with
    | zero => simp only [mul_zero]; exact H.zero
    | add _ _ ha hb => simp only [mul_add]; exact ha.add hb
    | atom i j k r u =>
      convert H.atom (a+i) (b+j) (c+k) (t*r) (show a+i+(b+j)+(c+k)=d+e by omega) using 1
      funext x y z
      simp only [pow_add]
      ring

theorem cn (t : ℚ) : H 0 (fun _ _ _ => t) := by simpa using H.atom 0 0 0 t rfl
theorem xx : H 1 (fun x _ _ => x) := by simpa using H.mono 1 0 0 rfl
theorem yy : H 1 (fun _ y _ => y) := by simpa using H.mono 0 1 0 rfl
theorem zz : H 1 (fun _ _ z => z) := by simpa using H.mono 0 0 1 rfl

theorem pow (hf : H 1 f) (n : ℕ) : H n (fun x y z => (f x y z)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact cn 1
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

theorem comp (hf : H d f) {a b c : Q3} (ha : H 1 a) (hb : H 1 b) (hc : H 1 c) :
    H d (fun x y z => f (a x y z) (b x y z) (c x y z)) := by
  induction hf with
  | zero => exact H.zero
  | add _ _ h k => exact h.add k
  | atom i j k r h =>
    rw [← h,add_assoc]
    exact ((ha.pow i).mul ((hb.pow j).mul (hc.pow k))).scale r

theorem sum {ι : Type} (s : Finset ι) (F : ι → Q3) (h : ∀ i ∈ s, H d (F i)) :
    H d (fun x y z => ∑ i ∈ s, F i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact H.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem homog (hf : H d f) (t x y z : ℚ) :
    f (t*x) (t*y) (t*z) = t^d * f x y z := by
  induction hf with
  | zero => exact (mul_zero _).symm
  | add _ _ h k => dsimp only; rw [h,k,mul_add]
  | atom a b c r e => rw [← e]; simp only [mul_pow,pow_add]; ring

open Polynomial in
theorem line (hf : H d f) (x y z u v w : ℚ) :
    ∃ p : ℚ[X], ∀ t : ℚ, p.eval t = f (x+t*u) (y+t*v) (z+t*w) := by
  induction hf with
  | zero => exact ⟨0,fun _ => eval_zero⟩
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun t => by rw [eval_add,hp,hq]⟩
  | atom a b c r _ =>
    exact ⟨C r * ((C x+X*C u)^a * ((C y+X*C v)^b * (C z+X*C w)^c)),fun t => by
      simp only [eval_mul,eval_pow,eval_C,eval_add,eval_X]⟩

open Polynomial in
theorem specialize (hf : H d f) (x y z u v w : ℚ)
    (h : ∀ n : ℕ, f (x+n*u) (y+n*v) (z+n*w) = 0) (t : ℚ) :
    f (x+t*u) (y+t*v) (z+t*w) = 0 := by
  obtain ⟨p,hp⟩ := hf.line x y z u v w
  have pz : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨n,rfl⟩
    exact (hp n).trans (h n)
  rw [← hp,pz,eval_zero]

end H

end
end BrownThree

/-! ## 21  BrownDifference -/

/- Polynomial antiderivatives for translations in one variable. -/
namespace BrownThree
noncomputable section
open Finset
variable {d : ℕ} {f g : Q3}

def diffY (f : Q3) : Q3 := fun x y z => f x y z - f (x+y) y z

def Primitive (d : ℕ) (f : Q3) : Prop := ∃ g, H d g ∧ diffY g = f

theorem Primitive.add (hf : Primitive d f) (hg : Primitive d g) :
    Primitive d (fun x y z => f x y z + g x y z) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hg
  refine ⟨_,ha.add hb,?_⟩
  funext x y z
  unfold diffY
  ring

theorem Primitive.scale (hf : Primitive d f) (t : ℚ) :
    Primitive d (fun x y z => t * f x y z) := by
  obtain ⟨a,ha,rfl⟩ := hf
  refine ⟨_,ha.scale t,?_⟩
  funext x y z
  exact (mul_sub _ _ _).symm

theorem Primitive.zero (d : ℕ) : Primitive d (fun _ _ _ => 0) :=
  ⟨_,H.zero,by funext x y z; simp [diffY]⟩

theorem Primitive.sum {ι : Type} (s : Finset ι) (F : ι → Q3)
    (h : ∀ i ∈ s, Primitive d (F i)) :
    Primitive d (fun x y z => ∑ i ∈ s, F i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Primitive.zero d
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Primitive.monomial (a b c : ℕ) (hb : 0 < b) (h : a+b+c=d) :
    Primitive d (fun x y z => x^a * (y^b * z^c)) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    let t (i : ℕ) : Q3 := fun x y z =>
      (Nat.choose (a+1) i : ℚ) * (x^i * (y^(a+b-i) * z^c))
    have lo : Primitive d (fun x y z => ∑ i ∈ range a, t i x y z) := by
      apply Primitive.sum
      intro i hi
      rw [mem_range] at hi
      exact (ih i hi (a+b-i) (by omega) (by omega)).scale _
    have tot : Primitive d (fun x y z => ∑ i ∈ range (a+1), t i x y z) := by
      refine ⟨_,(H.mono (a+1) (b-1) c (show a+1+(b-1)+c=d by omega)).neg,?_⟩
      funext x y z
      unfold diffY
      dsimp only
      rw [add_pow,sum_range_succ]
      simp only [Nat.choose_self, Nat.sub_self,pow_zero,mul_one,Nat.cast_one]
      rw [add_mul, sum_mul]
      have eq : (∑ i ∈ range (a+1),
            x^i * y^(a+1-i) * ((a+1).choose i : ℚ) * (y^(b-1) * z^c)) =
          ∑ i ∈ range (a+1), t i x y z := by
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        unfold t
        rw [show a+b-i = a+1-i+(b-1) by omega,pow_add]
        ring
      rw [eq]
      ring
    have top := (tot.add (lo.scale (-1))).scale ((a:ℚ)+1)⁻¹
    convert top using 1
    funext x y z
    rw [sum_range_succ]
    unfold t
    rw [Nat.choose_succ_self_right,show a+b-a=b by omega,Nat.cast_succ]
    have hne : (a:ℚ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem H.primitive (hf : H d f) (h0 : ∀ x z, f x 0 z = 0) : Primitive d f := by
  suffices Primitive d (fun x y z => f x y z - f x 0 z) by
    simpa only [h0,sub_zero] using this
  clear h0
  induction hf with
  | zero => simpa only [sub_zero] using Primitive.zero d
  | add _ _ ha hb =>
    convert ha.add hb using 1
    funext x y z
    ring
  | atom a b c r h =>
    by_cases hb : b=0
    · subst b
      simpa only [pow_zero,sub_self] using Primitive.zero d
    · simp only [zero_pow hb,zero_mul,mul_zero,sub_zero]
      exact (Primitive.monomial a b c (Nat.pos_of_ne_zero hb) h).scale r

theorem H.period (hf : H d f) (h : ∀ x y z, f (x+y) y z = f x y z)
    (x y z : ℚ) : f x y z = f 0 y z := by
  have hl : ∀ b : ℚ, b ≠ 0 → f x b z = f 0 b z := by
    intro b hb
    have g := hf.sub (hf.comp H.zero H.yy H.zz)
    have hz (n : ℕ) : f ((n:ℚ)*b) b z = f 0 b z := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,h,ih]
    have e := g.specialize 0 b z b 0 0 (by
      intro n
      simp only [zero_add,mul_zero,add_zero,hz n,sub_self]) (x/b)
    simpa only [zero_add,mul_zero,add_zero,div_mul_cancel₀ _ hb,sub_eq_zero] using e
  have g := hf.sub (hf.comp H.zero H.yy H.zz)
  have e := g.specialize x 1 z 0 1 0 (by
    intro n
    simp only [mul_zero,add_zero,mul_one,sub_eq_zero]
    exact hl _ (by positivity)) (y-1)
  simpa only [mul_zero,add_zero,mul_one,add_sub_cancel,sub_eq_zero,show 1+(y-1)=y by ring] using e

end
end BrownThree

/-! ## 22  BrownIntegrate -/

/- Integrating the two commutation identities attached to a quadrilateral.
   All functions are homogeneous of a fixed degree over ℚ. -/
namespace BrownThree
noncomputable section
variable {d : ℕ} {p g h : Q3}

def step (h : Q3) : Q3 := fun x y z => h x z y - h x (z-y) (-y)

structure Closed (h : Q3) : Prop where
  r : ∀ x y z, h (y-x) y z = -h x y z
  s : ∀ x y z, h x y (y-z) = -h x y z
  n : ∀ x y z, h (-x) (-y) (-z) = h x y z
  row : ∀ x y z, step h x y z - step h (x+z) y z =
    step h x z y - step h (x+y) z y
  col : ∀ x y z, step h x y z - step h x y (z+y) =
    step h z y x - step h z y (x+y)

theorem Closed.diagonal (hc : Closed h) (x y z : ℚ) :
    h (x-y) (z-y) (-y) = h (x-z) (y-z) (-z) := by
  rw [show x-y = z-y-(z-x) by ring,hc.r,
    show -y = (z-y)-z by ring,hc.s,neg_neg]
  simpa only [neg_sub,neg_neg] using hc.n (x-z) (y-z) (-z)

private theorem reflection (hp : H d p) (hc : Closed h)
    (e : ∀ x y z, p x y z - p (x+y) y z = step h x y z)
    (hh : H d h) (x y z : ℚ) :
    p x y z - p (z-x) y z = h x z y := by
  have hg := (hp.sub (hp.comp (H.zz.sub H.xx) H.yy H.zz)).sub (hh.comp H.xx H.zz H.yy)
  have p0 : ∀ u v w, p (u+v) v w - p (w-(u+v)) v w - h (u+v) w v =
      p u v w - p (w-u) v w - h u w v := by
    intro u v w
    have a := e u v w
    have b := e (w-(u+v)) v w
    unfold step at a b
    rw [show w-(u+v)+v=w-u by ring,hc.r,
      show w-(u+v)=w-v-u by ring,hc.r] at b
    rw [show w-(u+v)=w-v-u by ring]
    linear_combination -a - b
  have eq := (hg.period p0 x y z).trans (hg.period p0 (z-x) y z).symm
  rw [hc.r,show z-(z-x)=x by ring] at eq
  linear_combination eq/2

private theorem reflection_sum (hp : H d p) (hc : Closed h)
    (e : ∀ x y z, p x y z - p (x+y) y z = step h x y z)
    (hh : H d h) (x y z : ℚ) :
    p x y z - p (y+z-x) y z = h (x-y) (z-y) (-y) := by
  have a := reflection hp hc e hh (x-y) y z
  have b := e (x-y) y z
  unfold step at b
  rw [show z-(x-y)=y+z-x by ring] at a
  rw [sub_add_cancel] at b
  linear_combination a - b

private theorem step_symm (hp : H d p) (hc : Closed h)
    (e : ∀ x y z, p x y z - p (x+y) y z = step h x y z)
    (hh : H d h) (pz : ∀ y z, p 0 y z = 0) (x y z : ℚ) :
    p x y z = p x z y := by
  let g : Q3 := fun a b c => p a b c - p a c b
  have hg : H d g := hp.sub (hp.comp H.xx H.zz H.yy)
  have gs (a b c : ℚ) : g (b+c-a) b c = g a b c := by
    unfold g
    have t := reflection_sum hp hc e hh a b c
    rw [hc.diagonal] at t
    have u := reflection_sum hp hc e hh a c b
    rw [add_comm c b] at u
    linear_combination u - t
  let f : Q3 := fun a b c => g a b c - g (a+c) b c
  have hf : H d f := hg.sub (hg.comp (H.xx.add H.zz) H.yy H.zz)
  have fp (a b c : ℚ) : f (a+b) b c = f a b c := by
    unfold f g
    have r := hc.row a b c
    rw [← e,← e,← e,← e,show a+c+b=a+b+c by ring] at r
    linear_combination -r
  have gz (a b c : ℚ) : g (a+c) b c = g a b c := by
    have u := (hf.period fp a b c).trans (hf.period fp (b-a) b c).symm
    change g a b c - g (a+c) b c = g (b-a) b c - g (b-a+c) b c at u
    rw [show b-a=b+c-(a+c) by ring,gs,show b+c-(a+c)+c=b+c-a by ring,gs] at u
    linear_combination -u/2
  have t := (hg.comp H.xx H.zz H.yy).period (fun a b c => gz a c b) x z y
  change p x y z - p x z y = p 0 y z - p 0 z y at t
  rw [pz,pz,sub_self] at t
  exact sub_eq_zero.mp t

private theorem glue (hp : H d p) (hc : Closed h)
    (e : ∀ x y z, p x y z - p (x+y) y z = step h x y z)
    (pz : ∀ y z, p 0 y z = 0) (x y z : ℚ) :
    p x y z + p z y 0 = p z y x + p x y 0 := by
  let g : Q3 := fun a b c => p a b c - p c b a
  have hg : H d g := hp.sub (hp.comp H.zz H.yy H.xx)
  let f : Q3 := fun a b c => g a b c - g a b (c+b)
  have hf : H d f := hg.sub (hg.comp H.xx H.yy (H.zz.add H.yy))
  have fp (a b c : ℚ) : f (a+b) b c = f a b c := by
    unfold f g
    have r := hc.col a b c
    rw [← e,← e,← e,← e] at r
    linear_combination -r
  let k : Q3 := fun a b c => g c b a - g 0 b a
  have hk : H d k := (hg.comp H.zz H.yy H.xx).sub (hg.comp H.zero H.yy H.xx)
  have kp (a b c : ℚ) : k (a+b) b c = k a b c := by
    unfold k
    have u := hf.period fp c b a
    unfold f at u
    linear_combination -u
  have t := hk.period kp z y x
  unfold k g at t
  simp only [pz] at t
  linear_combination t

theorem Closed.integrate (hc : Closed h) (hh : H d h) :
    ∃ s, H d s ∧ (∀ x y z, s x y z = s z y x) ∧
      (∀ x y z, s x y z = s x z y) ∧
      ∀ x y z, s x y z - s (y-x) y z = h x y z := by
  have hs : H d (step h) :=
    (hh.comp H.xx H.zz H.yy).sub (hh.comp H.xx (H.zz.sub H.yy) H.yy.neg)
  obtain ⟨q,hq,e⟩ := hs.primitive (by simp [step])
  let p : Q3 := fun a b c => q a b c - q 0 b c
  have hp : H d p := hq.sub (hq.comp H.zero H.yy H.zz)
  have ep (a b c : ℚ) : p a b c - p (a+b) b c = step h a b c := by
    unfold p
    rw [← e,diffY]
    ring
  have pz (b c : ℚ) : p 0 b c = 0 := sub_self _
  have sy := step_symm hp hc ep hh pz
  have gl := glue hp hc ep pz
  have hsp := (hp.add (hp.comp H.zz H.yy H.zero)).add (hp.comp H.yy H.zero H.zero)
  refine ⟨_,hsp,?_,?_,?_⟩
  · intro x y z
    rw [gl]
  · intro x y z
    have t := gl z 0 y
    rw [sy z 0 y,sy y 0 z] at t
    rw [sy x y z]
    linear_combination t
  · intro x y z
    have a := reflection hp hc ep hh x z y
    rw [sy x z y,sy (y-x) z y] at a
    linear_combination a

end
end BrownThree

/-! ## 23  BrownQuad -/

/- Two copies of the signed permutation group. In the coordinates (a,b,c)
   of a quadrilateral with first vertex 0, one permutes vertices and one
   permutes the increments around the four sides. -/
namespace BrownThree
noncomputable section
variable {p q s : Q3} {d : ℕ}

structure Front (p : Q3) : Prop where
  fst : ∀ x y z, p (-x) y z = p x y z
  snd : ∀ x y z, p x (-y) z = p x y z
  trd : ∀ x y z, p x y (-z) = p x y z
  exch : ∀ x y z, p x y z = p y x z

structure Total (p : Q3) : Prop extends Front p where
  last : ∀ x y z, p x y z = p x z y

structure Quad (q : Q3) : Prop where
  neg : ∀ x y z, q (-x) (-y) (-z) = q x y z
  rev : ∀ x y z, q x y z = q z y x
  rot : ∀ x y z, q x y z = q (y-x) (z-x) (-x)

def edge (p : Q3) : Q3 := fun a b c => p b (a-c) (a-b+c)
def vertex (p : Q3) : Q3 := fun a b c => p (a+b-c) (-a+b+c) (a-b+c)
def unedge (q : Q3) : Q3 := fun x y z => q ((x+y+z)/2) x ((x-y+z)/2)
def unvertex (q : Q3) : Q3 := fun x y z => q ((x+z)/2) ((x+y)/2) ((y+z)/2)
def corner (q : Q3) : Q3 := fun x y z => q x y z - q (y-x) y z

theorem edge_unedge (q : Q3) : edge (unedge q) = q := by
  funext a b c
  unfold edge unedge
  congr 1 <;> ring

theorem vertex_unvertex (q : Q3) : vertex (unvertex q) = q := by
  funext a b c
  unfold vertex unvertex
  congr 1 <;> ring

theorem unedge_edge (q : Q3) : unedge (edge q) = q := by
  funext a b c
  unfold edge unedge
  dsimp only
  rw [show (a+b+c)/2 - (a-b+c)/2 = b by ring, show (a+b+c)/2-a+(a-b+c)/2 = c by ring]

theorem H.edge (hp : H d p) : H d (BrownThree.edge p) :=
  hp.comp H.yy (H.xx.sub H.zz) ((H.xx.sub H.yy).add H.zz)

theorem H.vertex (hp : H d p) : H d (BrownThree.vertex p) :=
  hp.comp ((H.xx.add H.yy).sub H.zz) ((H.xx.neg.add H.yy).add H.zz)
    ((H.xx.sub H.yy).add H.zz)

theorem H.half (hp : H d p) : H d (fun x y z => p x y z / 2) := by
  simpa only [div_eq_inv_mul] using hp.scale (2:ℚ)⁻¹

theorem H.unedge (hp : H d p) : H d (BrownThree.unedge p) :=
  hp.comp ((H.xx.add H.yy).add H.zz).half H.xx ((H.xx.sub H.yy).add H.zz).half

theorem H.unvertex (hp : H d p) : H d (BrownThree.unvertex p) :=
  hp.comp (H.xx.add H.zz).half (H.xx.add H.yy).half (H.yy.add H.zz).half

theorem H.corner (hp : H d p) : H d (BrownThree.corner p) :=
  hp.sub (hp.comp (H.yy.sub H.xx) H.yy H.zz)

theorem H.simultaneous (hp : H (2*d) p) (x y z : ℚ) :
    p (-x) (-y) (-z) = p x y z := by
  simpa only [neg_one_mul,pow_mul,neg_one_sq,one_pow,one_mul] using hp.homog (-1) x y z

theorem Front.edge (hp : Front p) : Quad (BrownThree.edge p) := by
  constructor
  · intro x y z
    unfold BrownThree.edge
    rw [show -x- -z=-(x-z) by ring,show -x- -y+ -z=-(x-y+z) by ring,hp.fst,hp.snd,hp.trd]
  · intro x y z
    unfold BrownThree.edge
    rw [show z-x=-(x-z) by ring,hp.snd,show z-y+x=x-y+z by ring]
  · intro x y z
    unfold BrownThree.edge
    rw [show z-x=-(x-z) by ring,show y-x- -x=y by ring,
      show y-x- -(x-z)+ -x=-(x-y+z) by ring,hp.fst,hp.trd,hp.exch]

theorem Quad.sub (hq : Quad q) (hs : Quad s) : Quad (fun a b c => q a b c - s a b c) := by
  constructor
  · intro x y z; simp only [hq.neg,hs.neg]
  · intro x y z; rw [hq.rev x,hs.rev x]
  · intro x y z; rw [hq.rot x,hs.rot x]

theorem Quad.pivot (hq : Quad q) (x y z : ℚ) : q (y-x) y (y-z) = q x y z := by
  calc
    _ = q (z-y) (-y) (x-y) := by
      rw [hq.rev,← hq.neg (y-z) y (y-x),neg_sub,neg_sub]
    _ = q (y-x) (z-x) (-x) := by
      rw [hq.rot (y-x) (z-x) (-x)]
      congr 1 <;> ring
    _ = q x y z := (hq.rot _ _ _).symm

theorem Quad.unedge (hq : Quad q) : Front (BrownThree.unedge q) := by
  have y' (x y z : ℚ) : BrownThree.unedge q x (-y) z = BrownThree.unedge q x y z := by
    unfold BrownThree.unedge
    rw [hq.rev]
    congr 1 <;> ring
  have z' (x y z : ℚ) : BrownThree.unedge q x y (-z) = BrownThree.unedge q x y z := by
    unfold BrownThree.unedge
    rw [← hq.pivot ((x+y+z)/2) x ((x-y+z)/2),hq.rev]
    congr 1 <;> ring
  refine ⟨?_,y',z',?_⟩
  · intro x y z
    rw [← y' (-x) y z,← z' (-x) (-y) z]
    unfold BrownThree.unedge
    rw [← hq.neg ((x+y+z)/2) x ((x-y+z)/2)]
    congr 1 <;> ring
  · intro x y z
    rw [← y' y x z]
    unfold BrownThree.unedge
    rw [hq.rot ((x+y+z)/2) x ((x-y+z)/2)]
    rw [← hq.neg ((y+ -x+z)/2) y ((y- -x+z)/2)]
    congr 1 <;> ring

theorem Quad.corner_r (_hq : Quad q) (x y z : ℚ) :
    corner q (y-x) y z = -corner q x y z := by
  unfold corner
  rw [show y-(y-x)=x by ring]
  ring

theorem Quad.corner_s (hq : Quad q) (x y z : ℚ) :
    corner q x y (y-z) = -corner q x y z := by
  unfold corner
  rw [hq.pivot,show q x y (y-z)=q (y-x) y z by
    simpa only [sub_sub_cancel] using (hq.pivot (y-x) y z)]
  ring

theorem Quad.corner_n (hq : Quad q) (x y z : ℚ) :
    corner q (-x) (-y) (-z) = corner q x y z := by
  unfold corner
  rw [show -y - -x = -(y-x) by ring,hq.neg,hq.neg]

end
end BrownThree

/-! ## 24  BrownClosed -/

/- The dihedral identities converting the annihilator condition to
   the two commuting finite differences. -/
namespace BrownThree
noncomputable section
variable {q : Q3}

def cycQ (q : Q3) : Q3 := fun x y z =>
  q x y z - q x z y + (q x (z-y) (-y) - q x (-y) (z-y)) +
    (q x (-z) (y-z) - q x (y-z) (-z))

def defect (q : Q3) : Q3 := fun x y z => cycQ q x y z + cycQ q (-x) y z

def hookQ (q : Q3) : Q3 := fun x y z =>
  corner q x y z - corner q x z y + corner q x (z-y) (-y)

theorem Quad.bend (hq : Quad q) (x y z : ℚ) :
    q (y-x) y z = q (-x) (-y) (z-y) := by
  rw [show z-y=-(y-z) by ring,hq.neg,← hq.pivot x y (y-z),sub_sub_cancel]

theorem Quad.defect_eq (hq : Quad q) (x y z : ℚ) :
    BrownThree.defect q x y z = hookQ q x y z + hookQ q (-x) y z := by
  unfold BrownThree.defect cycQ hookQ corner
  simp only [hq.bend x y z,hq.bend x z y,hq.bend x (z-y) (-y),hq.bend (-x) y z,
    hq.bend (-x) z y,hq.bend (-x) (z-y) (-y),neg_neg,neg_sub,
    show -y-(z-y) = -z by ring]
  ring

theorem Quad.corner_rev (hq : Quad q) (x y z : ℚ) :
    corner q x y z = corner q z y x := by
  unfold corner
  rw [hq.rev x,hq.rev (y-x),← hq.pivot z y (y-x),sub_sub_cancel]

theorem Quad.triangle (hq : Quad q) (x y z : ℚ) :
    corner q x (z-y) (-y) = corner q z (x+y) y + corner q y (z-x) (-x) := by
  have a : q x (z-y) (-y) = q z (x+y) y := by
    rw [hq.rev,hq.rot]
    congr 1 <;> ring
  have b : q (z-y-x) (z-y) (-y) = q (z-x-y) (z-x) (-x) := by
    rw [hq.rot,hq.rev,← hq.neg (z-x-y) (z-x) (-x)]
    congr 1 <;> ring
  have c : q (x+y-z) (x+y) y = q y (z-x) (-x) := by
    rw [hq.rev,hq.rot,hq.rev,← hq.neg y (z-x) (-x)]
    congr 1 <;> ring
  unfold corner
  rw [a,b,c]
  ring

private theorem difference_row (hq : Quad q) (x y z : ℚ) :
    step (corner q) x y z - step (corner q) (x+z) y z -
    (step (corner q) x z y - step (corner q) (x+y) z y) = -defect q x y z := by
  have a (u v : ℚ) : corner q (x+u) u v = -corner q (-x) u v := by
    rw [show x+u = u- -x by ring,hq.corner_r]
  have b (u : ℚ) : corner q u (y-z) (-z) = -corner q (-u) (z-y) (-y) := by
    rw [← hq.corner_n u (y-z) (-z),neg_sub,neg_neg]
    simpa only [show z-y- -y=z by ring] using hq.corner_s (-u) (z-y) (-y)
  have c : corner q (x+z) (z-y) (-y) = corner q (x+y) (y-z) (-z) := by
    rw [b,show x+z = z-y- -(x+y) by ring,hq.corner_r]
  rw [hq.defect_eq]
  unfold step hookQ
  rw [a z y,a y z,c,b x]
  ring

private theorem col (hq : Quad q) (x y z : ℚ) :
    step (corner q) x y z - step (corner q) x y (z+y) -
    (step (corner q) z y x - step (corner q) z y (x+y)) = -defect q y x z := by
  have t := hq.triangle x (-y) z
  simp only [sub_neg_eq_add,neg_neg,← sub_eq_add_neg] at t
  rw [hq.defect_eq]
  unfold step hookQ
  rw [add_sub_cancel_right,add_sub_cancel_right,hq.corner_rev x z y,
    hq.corner_rev x z (-y),hq.corner_rev z x y,hq.corner_rev z x (-y),
    hq.triangle x y z,t]
  ring

theorem Quad.closed (hq : Quad q) (e : defect q = 0) : Closed (corner q) := by
  refine ⟨hq.corner_r,hq.corner_s,hq.corner_n,?_,?_⟩
  · intro x y z
    apply sub_eq_zero.mp
    simpa only [e,Pi.zero_apply,neg_zero] using difference_row hq x y z
  · intro x y z
    apply sub_eq_zero.mp
    simpa only [e,Pi.zero_apply,neg_zero] using col hq x y z

end
end BrownThree

/-! ## 25  BrownDecompose -/

/- The two fully symmetric summands of the annihilator. -/
namespace BrownThree
noncomputable section
variable {q s : Q3} {d : ℕ}

private theorem in_vertices (hs : Quad s) (st : ∀ x y z, s x y z = s y x z) :
    Total (unvertex s) := by
  have h := hs.unedge
  have t (x y z : ℚ) : unvertex s x y z =
      unedge s ((x+y)/2) ((x-y)/2) z := by
    unfold unvertex unedge
    congr 1 <;> ring
  constructor
  · constructor
    · intro x y z
      rw [t,t,show (-x+y)/2 = -((x-y)/2) by ring,show (-x-y)/2 = -((x+y)/2) by ring,
        h.fst,h.snd,h.exch]
    · intro x y z
      rw [t,t,show (x+ -y)/2=(x-y)/2 by ring,show (x- -y)/2=(x+y)/2 by ring,h.exch]
    · intro x y z
      rw [t,t,h.trd]
    · intro x y z
      rw [t,t,add_comm y x,show (y-x)/2 = -((x-y)/2) by ring,h.snd]
  · intro x y z
    unfold unvertex
    rw [st,add_comm y z]

private theorem in_edges (hq : Quad q) (hc : ∀ x y z, q x y z = q (y-x) y z) :
    Total (unedge q) := by
  refine ⟨hq.unedge,?_⟩
  intro x y z
  rw [← hq.unedge.snd x z y,← hq.unedge.trd x (-z) y]
  unfold unedge
  rw [hc]
  congr 1 <;> ring

theorem Quad.decompose (hq : Quad q) (hp : H (2*d) q) (hd : defect q = 0) :
    ∃ a b : Q3, H (2*d) a ∧ Total a ∧ H (2*d) b ∧ Total b ∧ q = vertex a + edge b := by
  obtain ⟨s,hs,hr,ht,hc⟩ := (hq.closed hd).integrate hp.corner
  have st (x y z : ℚ) : s x y z = s y x z := by
    rw [hr x y z,ht z y x,hr z x y]
  have pivot (x y z : ℚ) : s (y-x) y (y-z) = s x y z := by
    have a := hc (y-x) y z
    have b := hc z y (y-x)
    rw [sub_sub_cancel,hq.corner_r] at a
    rw [hr z y (y-x),hr (y-z) y (y-x),hq.corner_rev,hq.corner_r] at b
    linear_combination a - b
  have sq : Quad s := by
    refine ⟨hs.simultaneous,hr,?_⟩
    intro x y z
    rw [ht (y-x) (z-x) (-x),← hs.simultaneous (y-x) (-x) (z-x),
      neg_sub,neg_neg,neg_sub,pivot,st x y z]
  have ct (x y z : ℚ) : q x y z - s x y z = q (y-x) y z - s (y-x) y z := by
    have v := hc x y z
    unfold corner at v
    linear_combination -v
  refine ⟨unvertex s,BrownThree.unedge (fun x y z => q x y z - s x y z),hs.unvertex,
    in_vertices sq st,(hp.sub hs).unedge,in_edges (hq.sub sq) ct,?_⟩
  rw [vertex_unvertex,edge_unedge]
  funext x y z
  simp only [Pi.add_apply]
  ring

end
end BrownThree

/-! ## 26  BrownOrbit -/

/- Write the nested Ihara bracket in the four side coordinates
   a, b, c, -(a+b+c). The two zero-exponent cases matter for polarization. -/
namespace BrownThree
noncomputable section
open LinearMap

def toSides : Tri →ₗ[ℚ] Tri where
  toFun := sharp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def turn : Tri →ₗ[ℚ] Tri where
  toFun v a b c := v b c (-(a+b+c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def skip : Tri →ₗ[ℚ] Tri where
  toFun v a b c := v a c (-(a+b+c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orbitSum : Tri →ₗ[ℚ] Tri :=
  LinearMap.id + turn + turn.comp turn + turn.comp (turn.comp turn)

def orbitDiff : Tri →ₗ[ℚ] Tri := orbitSum - orbitSum.comp skip

def altSides : Tri →ₗ[ℚ] Tri where
  toFun v a b c := v a b c - v a c b + (v a c (-(b+c)) - v a (-(b+c)) c) +
    (v a (-(b+c)) b - v a b (-(b+c)))
  map_add' _ _ := by
    funext a b c
    simp only [Pi.add_apply]
    ring
  map_smul' _ _ := by
    funext a b c
    simp only [RingHom.id_apply,Pi.smul_apply,smul_sub,smul_add]

def nested : Tri →ₗ[ℚ] Tri := orbitDiff.comp altSides

def plain (i j k : ℕ) : Tri := fun x y z => x^i * (y^j * z^k)

theorem orbitDiff_apply (v : Tri) (a b c : ℂ) :
    orbitDiff v a b c = (v a b c + v b c (-(a+b+c)) + v c (-(a+b+c)) a +
      v (-(a+b+c)) a b) - (v a c (-(a+b+c)) + v b (-(a+b+c)) a + v c a b +
      v (-(a+b+c)) b c) := by
  simp only [orbitDiff,orbitSum,comp_apply,id_apply,LinearMap.add_apply,LinearMap.sub_apply,
    Pi.sub_apply,Pi.add_apply,turn,skip,LinearMap.coe_mk,AddHom.coe_mk,
    show -(b+c+ -(a+b+c))=a by ring,show -(c+ -(a+b+c)+a)=b by ring,
    show -(-(a+b+c)+a+b)=c by ring]

theorem nested_boundary {i j k : ℕ} (h : i=0 ∨ j=0 ∨ k=0) : nested (plain i j k) = 0 := by
  rcases h with rfl|rfl|rfl
  · funext x y z
    rw [nested,comp_apply,orbitDiff_apply]
    simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,plain,pow_zero,one_mul,Pi.zero_apply]
    ring
  · have h0 : altSides (plain i 0 k) = 0 := by
      funext x y z
      simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,plain,pow_zero,one_mul,Pi.zero_apply]
      ring
    rw [nested,comp_apply,h0,map_zero]
  · have h0 : altSides (plain i j 0) = 0 := by
      funext x y z
      simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,plain,pow_zero,mul_one,Pi.zero_apply]
      ring
    rw [nested,comp_apply,h0,map_zero]

theorem altSides_plain (i j k : ℕ) (a b c : ℂ) :
    altSides (plain (2*(i+1)) (2*(j+1)) (2*(k+1))) a b c =
      -(powE i a * iharaTwo j k b (b+c)) := by
  change altSides (fun x y z => powE i x * (powE j y * powE k z)) a b c = _
  simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,iharaTwo,two,
    show b-(b+c) = -c by ring,powE_neg]
  ring

theorem ihara_cycle (j k : ℕ) (x y : ℂ) :
    iharaTwo j k x y = iharaTwo j k y (y-x) := by
  unfold iharaTwo two
  simp only [sub_sub_cancel,powE_swap j x y,powE_swap k x y]
  ring

theorem ihara_turn (j k : ℕ) (x y : ℂ) :
    iharaTwo j k x y = iharaTwo j k (x-y) x := by
  unfold iharaTwo two
  simp only [show x-y-x= -y by ring,powE_neg]
  ring

theorem ihara_neg (j k : ℕ) (x y : ℂ) :
    iharaTwo j k (-x) (-y) = iharaTwo j k x y := by
  unfold iharaTwo
  rw [two_neg,two_neg]

theorem ihara_swap (j k : ℕ) (x y : ℂ) :
    iharaTwo j k (y-x) y = -iharaTwo j k x y := by
  unfold iharaTwo two
  simp only [show y-x-y= -x by ring,powE_swap j x y,powE_swap k x y,powE_neg]
  ring

set_option maxHeartbeats 900000 in
theorem nested_plain (i j k : ℕ) :
    nested (plain (2*(i+1)) (2*(j+1)) (2*(k+1))) = toSides (iharaThree i j k) := by
  funext a b c
  have e : iharaTwo j k c (c+ -(a+b+c)) = iharaTwo j k (a+b) (a+b+c) := by
    rw [ihara_cycle,show c+ -(a+b+c)-c= -(a+b+c) by ring,
      show c+ -(a+b+c)= -(a+b) by ring,ihara_neg]
  have f : iharaTwo j k (-(a+b+c)) (-(a+b+c)+a) = iharaTwo j k a (a+b+c) := by
    rw [ihara_turn,show -(a+b+c)-(-(a+b+c)+a) = -a by ring,ihara_neg]
  have g : iharaTwo j k (-c) (-(b+c)) = -iharaTwo j k b (b+c) := by
    rw [ihara_neg]
    simpa only [add_sub_cancel_left] using ihara_swap j k b (b+c)
  change nested _ a b c = sharp (iharaThree i j k) a b c
  rw [nested,comp_apply,orbitDiff_apply]
  simp only [altSides_plain,e,f,sharp,iharaThree,insertOne,insertTwo,
    show a-(a+b)= -b by ring,show a+b-(a+b+c)= -c by ring,
    show a+b+c-a=b+c by ring,show a-(a+b+c)= -(b+c) by ring,
    add_sub_cancel_left,powE_neg,g]
  ring

end
end BrownThree

/-! ## 27  BrownMultinomial -/

/- Coefficients of powers of linear forms. All scalar multiples of our
   complex-valued functions are by rational numbers. -/
namespace BrownThree
noncomputable section
open Finset
variable {d : ℕ}

def plainMap (d : ℕ) : Coeff d →ₗ[ℚ] Tri := combine (fun u => plain u.a u.b u.c)
def slot (u : Idx d) : ℕ := u.a + (d+1)*u.b

theorem slot_inj : Function.Injective (@slot d) := by
  intro u v e
  unfold slot at e
  have ua := u.total
  have va := v.total
  have a := congrArg (· % (d+1)) e
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show u.a < d+1 by omega),
    Nat.mod_eq_of_lt (show v.a < d+1 by omega)] at a
  rw [a] at e
  have b := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) (Nat.add_left_cancel e)
  apply Idx.ext <;> omega

open Polynomial in
theorem plainMap_inj : Function.Injective (plainMap d) := by
  suffices ∀ r : Coeff d, plainMap d r = 0 → r = 0 by
    intro r s h
    exact sub_eq_zero.mp (this (r-s) (by rw [map_sub,h,sub_self]))
  intro r h
  have hp : (∑ u, C (r u : ℂ) * X^(slot u) : ℂ[X]) = 0 := by
    apply Polynomial.funext
    intro t
    have hh := congrFun (congrFun (congrFun h t) (t^(d+1))) 1
    simp only [plainMap,combine_eval,plain,Pi.zero_apply,one_pow,mul_one] at hh
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,slot,pow_add,
      pow_mul t (d+1)] using hh
  funext u
  have e := congrArg (fun p : ℂ[X] => p.coeff (slot u)) hp
  simp only [finsetSum_coeff,coeff_C_mul_X_pow,slot_inj.eq_iff,coeff_zero,
    sum_ite_eq,mem_univ,ite_true] at e
  exact_mod_cast e

def radical (d : ℕ) (x y z : ℚ) : Tri := fun a b c =>
  ((x : ℂ)*a + ((y : ℂ)*b + (z : ℂ)*c))^d

def multi (u : Idx d) : ℚ := (d.choose u.a : ℚ) * ((d-u.a).choose u.b : ℚ)
def expCoeffs (d : ℕ) (x y z : ℚ) : Coeff d := fun u =>
  multi u * (x^u.a * (y^u.b * z^u.c))

theorem multi_ne (u : Idx d) : multi u ≠ 0 := by
  have := u.total
  have a := Nat.choose_pos (show u.a ≤ d by omega)
  have b := Nat.choose_pos (show u.b ≤ d-u.a by omega)
  unfold multi
  positivity

theorem sum_triples (d : ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    (∑ u : Idx d, f u.a u.b u.c) =
      ∑ a ∈ range (d+1), ∑ b ∈ range (d-a+1), f a b (d-a-b) := by
  calc
    _ = ∑ u : Idx d, ∑ a ∈ range (d+1), if u.a=a then f u.a u.b u.c else 0 := by
      apply sum_congr rfl
      intro u _
      simp only [sum_ite_eq,mem_range,ite_eq_left (show u.a < d+1 by have := u.total; omega)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [mem_range] at ha
      simpa only [zero_add] using sum_first a 0 (d-a) (show a+0+(d-a)=d by omega) f

theorem radical_eq (d : ℕ) (x y z : ℚ) :
    radical d x y z = plainMap d (expCoeffs d x y z) := by
  funext a b c
  rw [radical,plainMap,combine_eval,add_pow]
  unfold expCoeffs multi plain
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_pow]
  rw [sum_triples d (fun i j k => (d.choose i : ℂ) * (((d-i).choose j : ℂ)) *
    ((x : ℂ)^i * ((y : ℂ)^j * (z : ℂ)^k)) * (a^i * (b^j*c^k)))]
  apply sum_congr rfl
  intro i _
  rw [add_pow,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [mul_pow]
  ring

theorem plainMap_sum (r : Coeff d) :
    plainMap d r = ∑ u : Idx d, r u • plain u.a u.b u.c := by
  funext a b c
  simp only [plainMap,combine_eval,Finset.sum_apply,Pi.smul_apply,Rat.smul_def]

end
end BrownThree

/-! ## 28  BrownPolar -/

/- Linear polarizations on the (possibly infinite dimensional) ambient
   space of functions, obtained by extending coefficient extraction. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {d : ℕ} {p : Q3}

def polar (d : ℕ) : Dual ℚ Tri →ₗ[ℚ] Q3 where
  toFun l x y z := l (radical d x y z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem H.polarize (hp : H d p) : ∃ l, polar d l = p := by
  obtain ⟨g,hg⟩ := (plainMap d).exists_leftInverse_of_injective
    (ker_eq_bot.mpr plainMap_inj)
  have inv (r : Coeff d) : g (plainMap d r) = r :=
    DFunLike.congr_fun hg r
  induction hp with
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ ha hb =>
    obtain ⟨l,rfl⟩ := ha
    obtain ⟨m,rfl⟩ := hb
    exact ⟨l+m,map_add _ _ _⟩
  | atom a b c t h =>
    let u : Idx d := ⟨a,b,c,h⟩
    let f : Dual ℚ (Coeff d) := LinearMap.proj u
    refine ⟨(t / multi u) • (f.comp g),?_⟩
    funext x y z
    change t / multi u * g (radical d x y z) u = t * (x^a * (y^b * z^c))
    rw [radical_eq,inv]
    change t / multi u * (multi u * (x^a * (y^b * z^c))) = _
    rw [← mul_assoc,div_mul_cancel₀ t (multi_ne u)]

theorem polar_lift {V : Type} [AddCommGroup V] [Module ℚ V] (m : V →ₗ[ℚ] Q3)
    (hm : ∀ r, H d (m r)) : ∃ g : V →ₗ[ℚ] Dual ℚ Tri, ∀ r, polar d (g r) = m r := by
  let f := (polar d).rangeRestrict
  have hs : Function.Surjective f := by
    rintro ⟨v,g,rfl⟩
    exact ⟨g,rfl⟩
  obtain ⟨s,hs'⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr hs)
  let b := m.codRestrict (range (polar d)) (fun r => (hm r).polarize)
  refine ⟨s.comp b,fun r => ?_⟩
  have h : f (s (b r)) = b r := DFunLike.congr_fun hs' (b r)
  exact congrArg Subtype.val h

end
end BrownThree

/-! ## 29  BrownTest -/

/- Dual action of the nested bracket on a pure power. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {d : ℕ} {q : Q3} {l : Dual ℚ Tri}

theorem turn_radical (d : ℕ) (x y z : ℚ) :
    turn (radical d x y z) = radical d (-z) (x-z) (y-z) := by
  funext a b c
  simp only [turn,LinearMap.coe_mk,AddHom.coe_mk,radical,Rat.cast_neg,Rat.cast_sub]
  congr 1
  ring

theorem skip_radical (d : ℕ) (x y z : ℚ) :
    skip (radical d x y z) = radical d (x-z) (-z) (y-z) := by
  funext a b c
  simp only [skip,LinearMap.coe_mk,AddHom.coe_mk,radical,Rat.cast_neg,Rat.cast_sub]
  congr 1
  ring

theorem altSides_radical (d : ℕ) (x y z : ℚ) :
    altSides (radical d x y z) =
      radical d x y z - radical d x z y +
        (radical d x (-z) (y-z) - radical d x (-y) (z-y)) +
        (radical d x (z-y) (-y) - radical d x (y-z) (-z)) := by
  funext a b c
  simp only [altSides,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.sub_apply,radical,
    Rat.cast_neg,Rat.cast_sub]
  ring_nf

theorem polar_sum (e : polar d l = q) (hq : Quad q) (x y z : ℚ) :
    l (orbitSum (radical d x y z)) = 4 * q x y z := by
  have a (u v w : ℚ) : l (radical d u v w) = q u v w := by rw [← e]; rfl
  have b (u v w : ℚ) : q (-w) (u-w) (v-w) = q u v w := by
    rw [hq.rot]
    congr 1 <;> ring
  simp only [orbitSum,LinearMap.add_apply,comp_apply,id_apply,turn_radical,map_add,a,b]
  ring

theorem polar_diff (e : polar d l = q) (hq : Quad q) (x y z : ℚ) :
    l (orbitDiff (radical d x y z)) = 4 * (q x y z - q x z y) := by
  have a : q (x-z) (-z) (y-z) = q x z y := by
    rw [← hq.pivot (x-z) (-z) (y-z),← hq.neg x z y]
    congr 1 <;> ring
  rw [orbitDiff,LinearMap.sub_apply,comp_apply,skip_radical,map_sub,
    polar_sum e hq,polar_sum e hq,a,mul_sub]

theorem polar_nested (e : polar d l = q) (hq : Quad q) (x y z : ℚ) :
    l (nested (radical d x y z)) = 8 * cycQ q x y z := by
  rw [nested,comp_apply,altSides_radical]
  simp only [map_add,map_sub,polar_diff e hq,cycQ]
  ring

end
end BrownThree

/-! ## 30  BrownDetect -/

/- Passing from the even, positive coefficient tests to all variables.
   The missing signs give a polynomial with a nonzero period, hence a
   constant; oddness then kills the constant. -/
namespace BrownThree
noncomputable section
open Module Finset
variable {d n : ℕ} {q : Q3} {l : Dual ℚ Tri}

def Kills (n : ℕ) (l : Dual ℚ Tri) : Prop :=
  ∀ i j k : ℕ, i+j+k=n → l (toSides (iharaThree i j k)) = 0

theorem Kills.even (h : Kills n l) (u : Idx (2*(n+3))) (ha : Even u.a) (hb : Even u.b) :
    l (nested (plain u.a u.b u.c)) = 0 := by
  by_cases e : u.a=0 ∨ u.b=0 ∨ u.c=0
  · rw [nested_boundary e,map_zero]
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have := u.total
  have k : u.c = 2*(u.c/2-1+1) := by omega
  have t := h (i-1) (j-1) (u.c/2-1) (by omega)
  rw [← nested_plain,← k,show 2*(i-1+1)=u.a by omega,show 2*(j-1+1)=u.b by omega] at t
  exact t

theorem Kills.test (h : Kills n l) (x y z : ℚ) :
    l (nested (radical (2*(n+3)) x y z)) + l (nested (radical (2*(n+3)) (-x) y z)) +
    (l (nested (radical (2*(n+3)) x (-y) z)) +
      l (nested (radical (2*(n+3)) (-x) (-y) z))) = 0 := by
  simp only [radical_eq,plainMap_sum,map_sum,map_smul,smul_eq_mul,← sum_add_distrib]
  apply sum_eq_zero
  intro u _
  rcases Nat.even_or_odd u.a with ha|ha
  · rcases Nat.even_or_odd u.b with hb|hb
    · simp only [h.even u ha hb,mul_zero,add_zero]
    · simp only [expCoeffs,hb.neg_pow]
      ring
  · simp only [expCoeffs,ha.neg_pow]
    ring

theorem homogeneous_defect (hp : H d q) : H d (defect q) := by
  have a := hp.sub (hp.comp H.xx H.zz H.yy)
  have b : H d (cycQ q) :=
    (a.add (a.comp H.xx (H.zz.sub H.yy) H.yy.neg)).add (a.comp H.xx H.zz.neg (H.yy.sub H.zz))
  exact b.add (b.comp H.xx.neg H.yy H.zz)

theorem defect_zero (hp : H d q) (ho : ∀ x y z, defect q x (-y) z = -defect q x y z) :
    defect q = 0 := by
  have per (x y z : ℚ) : defect q x (y+z) z = defect q x y z := by
    have c : defect q x (y+z) z = defect q x (-z) y := by
      unfold defect cycQ
      ring_nf
    rw [c,ho]
    unfold defect cycQ
    ring
  funext x y z
  have h := ((homogeneous_defect hp).comp H.zz H.xx H.yy).period
    (fun a b c => per c a b) y z x
  change defect q x y z = defect q x 0 z at h
  have h0 := ho x 0 z
  rw [neg_zero] at h0
  change defect q x y z = 0
  linear_combination h + h0/2

theorem Kills.defect_zero (h : Kills n l) (e : polar (2*(n+3)) l = q)
    (hq : Quad q) (hp : H (2*(n+3)) q) : defect q = 0 := by
  apply BrownThree.defect_zero hp
  intro x y z
  have t := h.test x y z
  simp only [polar_nested e hq] at t
  unfold defect
  linear_combination t/8

end
end BrownThree

/-! ## 31  BrownEval -/

/- The homogeneous polynomials in three squares, including zero powers.
   Front symmetry and total symmetry are rational subspaces. -/
namespace BrownThree
noncomputable section
open Finset
variable {d : ℕ}

def invariant (e : Idx d ≃ Idx d) : Submodule ℚ (Coeff d) where
  carrier := { r | ∀ u, r u = r (e u) }
  zero_mem' _ := rfl
  add_mem' := by
    intro r s hr hs u
    change r u + s u = r (e u) + s (e u)
    rw [hr u,hs u]
  smul_mem' := by
    intro c r hr u
    change c * r u = c * r (e u)
    rw [hr u]

def front (d : ℕ) := invariant (exchange d)
def symmetric (d : ℕ) := front d ⊓ invariant (back d)

def ev0 (d : ℕ) : Coeff d →ₗ[ℚ] Q3 where
  toFun r x y z := ∑ u, r u * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c)))
  map_add' _ _ := by
    funext x y z
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' _ _ := by
    funext x y z
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem ev0_apply (r : Coeff d) (x y z : ℚ) :
    ev0 d r x y z = ∑ u, r u * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c))) := rfl

theorem ev0_H (r : Coeff d) : H (2*d) (ev0 d r) :=
  H.sum univ (fun u x y z => r u * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c))))
    (fun u _ => H.atom _ _ _ _ (by have := u.total; omega))

open Polynomial in
theorem ev0_inj : Function.Injective (ev0 d) := by
  suffices ∀ r : Coeff d, ev0 d r = 0 → r = 0 by
    intro r s h
    exact sub_eq_zero.mp (this (r-s) (by rw [map_sub,h,sub_self]))
  intro r h
  have hp : (∑ u, C (r u) * X^(2*slot u) : ℚ[X]) = 0 := by
    apply Polynomial.funext
    intro t
    have hh := congrFun (congrFun (congrFun h t) (t^(d+1))) 1
    simp only [ev0_apply,Pi.zero_apply,one_pow,mul_one] at hh
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero,slot,mul_add,
      show ∀ b, 2*((d+1)*b)=(d+1)*(2*b) by intro b; ring,pow_add,pow_mul t (d+1)] using hh
  funext u
  have e := congrArg (fun p : ℚ[X] => p.coeff (2*slot u)) hp
  have eq (v : Idx d) : 2*slot u=2*slot v ↔ u=v := by
    rw [← (show slot u = slot v ↔ u=v from slot_inj.eq_iff)]
    omega
  change r u = 0
  simpa only [finsetSum_coeff,coeff_C_mul_X_pow,eq,coeff_zero,
    sum_ite_eq,mem_univ,ite_true] using e

theorem ev0_exchange (r : Coeff d) (x y z : ℚ) :
    ev0 d (r ∘ exchange d) x y z = ev0 d r y x z := by
  rw [ev0_apply,ev0_apply,← (exchange d).sum_comp
    (fun u => r u * (y^(2*u.a) * (x^(2*u.b)*z^(2*u.c))))]
  apply sum_congr rfl
  intro u _
  change r (exchange d u) * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c))) =
    r (exchange d u) * (y^(2*u.b) * (x^(2*u.a) * z^(2*u.c)))
  ring

theorem ev0_back (r : Coeff d) (x y z : ℚ) :
    ev0 d (r ∘ back d) x y z = ev0 d r x z y := by
  rw [ev0_apply,ev0_apply,← (back d).sum_comp
    (fun u => r u * (x^(2*u.a) * (z^(2*u.b)*y^(2*u.c))))]
  apply sum_congr rfl
  intro u _
  change r (back d u) * (x^(2*u.a) * (y^(2*u.b) * z^(2*u.c))) =
    r (back d u) * (x^(2*u.a) * (z^(2*u.c) * y^(2*u.b)))
  ring

theorem ev0_front {r : Coeff d} (hr : r ∈ front d) : Front (ev0 d r) := by
  constructor
  · intro x y z; simp only [ev0_apply,pow_mul,neg_sq]
  · intro x y z; simp only [ev0_apply,pow_mul,neg_sq]
  · intro x y z; simp only [ev0_apply,pow_mul,neg_sq]
  · intro x y z
    rw [← ev0_exchange,show r ∘ exchange d = r from (funext hr).symm]

theorem symmetric_of_ev0 {r : Coeff d} (h : Total (ev0 d r)) : r ∈ symmetric d := by
  have a : r = r ∘ exchange d := by
    apply ev0_inj
    funext x y z
    rw [ev0_exchange,h.exch]
  have b : r = r ∘ back d := by
    apply ev0_inj
    funext x y z
    rw [ev0_back,h.last]
  exact ⟨congrFun a,congrFun b⟩

end
end BrownThree

/-! ## 32  BrownRepresent -/

/- Recover an even polynomial from its rational array, by averaging
   two independent signs in even total degree. -/
namespace BrownThree
noncomputable section
variable {d : ℕ} {p : Q3}

def averageXY (q : Q3) : Q3 := fun x y z =>
  (q x y z + q (-x) y z + (q x (-y) z + q (-x) (-y) z)) / 4

theorem H.array (hp : H (2*d) p) : ∃ r : Coeff d, ev0 d r = averageXY p := by
  induction hp with
  | zero =>
    refine ⟨0,?_⟩
    rw [map_zero]
    funext x y z
    simp [averageXY]
  | @add f g _ _ a b =>
    obtain ⟨r,hr⟩ := a
    obtain ⟨s,hs⟩ := b
    refine ⟨r+s,?_⟩
    rw [map_add,hr,hs]
    funext x y z
    simp only [Pi.add_apply,averageXY]
    ring
  | atom a b c t h =>
    rcases Nat.even_or_odd a with ha|ha
    · rcases Nat.even_or_odd b with hb|hb
      · have ha' := ha.neg_pow (α := ℚ)
        have hb' := hb.neg_pow (α := ℚ)
        obtain ⟨i,hi⟩ := ha
        obtain ⟨j,hj⟩ := hb
        let u : Idx d := ⟨i,j,c/2,by omega⟩
        refine ⟨Pi.single u t,?_⟩
        funext x y z
        simp only [ev0_apply,Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
          Finset.mem_univ,ite_true,averageXY,ha',hb']
        rw [show 2*u.a=a by change 2*i=a; omega,show 2*u.b=b by change 2*j=b; omega,
          show 2*u.c=c by change 2*(c/2)=c; omega]
        ring
      · refine ⟨0,?_⟩
        rw [map_zero]
        funext x y z
        simp only [averageXY,hb.neg_pow,Pi.zero_apply]
        ring
    · refine ⟨0,?_⟩
      rw [map_zero]
      funext x y z
      simp only [averageXY,ha.neg_pow,Pi.zero_apply]
      ring

theorem Total.array (ht : Total p) (hp : H (2*d) p) :
    ∃ r : symmetric d, ev0 d r.val = p := by
  have h : averageXY p = p := by
    funext x y z
    simp only [averageXY,ht.fst,ht.snd]
    ring
  obtain ⟨r,hr⟩ := hp.array
  rw [h] at hr
  subst p
  exact ⟨⟨r,symmetric_of_ev0 ht⟩,rfl⟩

end
end BrownThree

/-! ## 33  BrownBound -/

/- The dimension bound for the unprojected depth-three relations.
   The proof uses the decomposition obtained from commuting differences. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {n d : ℕ}

def Y (n : ℕ) := (full n).domRestrict (lie n)

theorem ihara_mem (i j k : ℕ) (h : i+j+k=n) :
    iharaThree i j k ∈ range (Y n) := by
  let u : Idx n := ⟨i,j,k,h⟩
  let r : Coeff n := Pi.single u 1
  have t : commutator n r ∈ lie n := by
    rw [lie_eq_range]
    exact ⟨r,rfl⟩
  refine ⟨⟨_,t⟩,?_⟩
  change full n (commutator n r) = _
  rw [full_commutator]
  funext x y z
  simp [combine_eval,r,Pi.single_apply,apply_ite Rat.cast,ite_mul,u]

def frontQ (d : ℕ) : front d →ₗ[ℚ] Q3 where
  toFun r := edge (ev0 d r.val)
  map_add' r s := by
    change edge (ev0 d (r.val+s.val)) = _
    rw [map_add]
    rfl
  map_smul' t r := by
    change edge (ev0 d (t • r.val)) = _
    rw [map_smul]
    rfl

theorem frontQ_inj : Function.Injective (frontQ d) := by
  intro u v h
  apply Subtype.ext
  apply ev0_inj
  change edge (ev0 d u.val) = edge (ev0 d v.val) at h
  simpa only [unedge_edge] using congrArg unedge h

theorem frontQ_H (r : front d) : H (2*d) (frontQ d r) := (ev0_H r.val).edge

def bothQ (d : ℕ) : (symmetric d × symmetric d) →ₗ[ℚ] Q3 where
  toFun r := vertex (ev0 d r.1.val) + edge (ev0 d r.2.val)
  map_add' r s := by
    change vertex (ev0 d (r.1.val+s.1.val)) + edge (ev0 d (r.2.val+s.2.val)) = _
    rw [map_add,map_add]
    funext x y z
    simp only [vertex,edge,Pi.add_apply]
    ring
  map_smul' t r := by
    change vertex (ev0 d (t • r.1.val)) + edge (ev0 d (t • r.2.val)) = _
    rw [map_smul,map_smul]
    funext x y z
    simp only [vertex,edge,Pi.add_apply,Pi.smul_apply,RingHom.id_apply,smul_add]

def pairing (n : ℕ) (g : front (n+3) →ₗ[ℚ] Dual ℚ Tri) :
    front (n+3) →ₗ[ℚ] Dual ℚ (range (Y n)) where
  toFun r := (g r).comp (toSides.comp (range (Y n)).subtype)
  map_add' r s := by rw [map_add]; rfl
  map_smul' t r := by rw [map_smul]; rfl

theorem pairing_kernel (g : front (n+3) →ₗ[ℚ] Dual ℚ Tri)
    (hg : ∀ r, polar (2*(n+3)) (g r) = frontQ (n+3) r) :
    range ((frontQ (n+3)).comp (ker (pairing n g)).subtype) ≤ range (bothQ (n+3)) := by
  rintro _ ⟨⟨r,hr⟩,rfl⟩
  have h : Kills n (g r) := by
    intro i j k t
    have ht : pairing n g r = 0 := hr
    exact DFunLike.congr_fun ht ⟨_,ihara_mem i j k t⟩
  have hq : Quad (frontQ (n+3) r) := (ev0_front r.property).edge
  have hp := frontQ_H r
  obtain ⟨a,b,ha,ta,hb,tb,eq⟩ := hq.decompose hp (h.defect_zero (hg r) hq hp)
  obtain ⟨u,rfl⟩ := ta.array ha
  obtain ⟨v,rfl⟩ := tb.array hb
  exact ⟨(u,v),eq.symm⟩

theorem Y_lower (n : ℕ) :
    finrank ℚ (front (n+3)) ≤ finrank ℚ (range (Y n)) +
      2 * finrank ℚ (symmetric (n+3)) := by
  obtain ⟨g,hg⟩ := polar_lift (frontQ (n+3)) (fun r => frontQ_H r)
  have h := Submodule.finrank_mono (pairing_kernel g hg)
  have a : Function.Injective ((frontQ (n+3)).comp (ker (pairing n g)).subtype) :=
    frontQ_inj.comp Subtype.val_injective
  rw [finrank_range_of_inj a] at h
  have b := h.trans (bothQ (n+3)).finrank_range_le
  rw [finrank_prod] at b
  have c := (range (pairing n g)).finrank_le
  rw [Subspace.dual_finrank_eq] at c
  have t := (pairing n g).finrank_range_add_finrank_ker
  omega

theorem restrict_nullity {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W) (p : Submodule ℚ V) :
    finrank ℚ (ker (f.domRestrict p)) = finrank ℚ (ker f ⊓ p : Submodule ℚ V) := by
  have e : (ker (f.domRestrict p)).map p.subtype = ker f ⊓ p := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,y.property⟩
    · rintro ⟨hx,hp⟩
      exact ⟨⟨x,hp⟩,hx,rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq]

theorem Y_nullity (n : ℕ) :
    finrank ℚ (range (Y n)) + finrank ℚ (inner n) = finrank ℚ (lie n) := by
  rw [inner,← restrict_nullity]
  exact (Y n).finrank_range_add_finrank_ker

end
end BrownThree

/-! ## 34  BrownCount -/

/- Elementary counts. A(n) counts a ≤ b, B(n) counts a ≤ b ≤ c
   among triples summing to n. L(n) counts the evaluations used in depth two. -/
namespace BrownThree
noncomputable section
open Finset

def countFront (n : ℕ) := ∑ i ∈ range (n+1), (i/2+1)
def countSym (n : ℕ) := ∑ i ∈ range (n/3+1), ((n-3*i)/2+1)
def countTests (n : ℕ) := ∑ i ∈ range (n+1), ((i+2)/3)

theorem countOS_shift (n : ℕ) : countOS (n+3) = countSym n := by
  unfold countOS countSym
  rw [sum_comm]
  let g (c : ℕ) := ∑ b ∈ range (n+3+1), if 2*b+3*c+3 ≤ n+3 then 1 else 0
  change (∑ c ∈ range (n+3+1), g c) = _
  calc
    _ = ∑ c ∈ range (n/3+1), g c := by
      symm
      apply sum_subset (range_mono (by omega))
      intro c _ hc
      rw [mem_range] at hc
      apply sum_eq_zero
      intro b _
      exact ite_eq_right (by omega)
    _ = _ := by
      apply sum_congr rfl
      intro c hc
      rw [mem_range] at hc
      unfold g
      rw [← sum_filter]
      have s : (range (n+3+1)).filter (fun b => 2*b+3*c+3 ≤ n+3) = range ((n-3*c)/2+1) := by
        ext b
        simp only [mem_filter,mem_range]
        omega
      rw [s]
      simp

theorem countSym_shift (n : ℕ) : countSym (n+3) = countSym n + ((n+3)/2+1) := by
  unfold countSym
  rw [show (n+3)/3+1=n/3+1+1 by omega,sum_range_succ']
  simp only [mul_zero,tsub_zero,show ∀ i : ℕ, n+3-3*(i+1) = n-3*i by intro i; omega]

theorem countSym_OS (n : ℕ) : countSym n = countOS n + (n/2+1) := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 => rw [countOS_shift,countSym_shift]

theorem countFront_shift (n : ℕ) :
    countFront (n+3) = countFront n + (n/2+1) + 2*((n+3)/2+1) := by
  unfold countFront
  rw [sum_range_succ,sum_range_succ _ (n+2),sum_range_succ _ (n+1)]
  omega

theorem countTests_shift (n : ℕ) : countTests (n+3) = countTests n + (n+3) := by
  unfold countTests
  rw [sum_range_succ,sum_range_succ _ (n+2),sum_range_succ _ (n+1)]
  omega

theorem count_relation (n : ℕ) :
    (n+2).choose 2 = countFront n + countTests n + countOS n := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    have a (i : ℕ) : (i+1).choose 2 = i + i.choose 2 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [countFront_shift,countTests_shift,countOS_shift,countSym_OS,
      a (n+4),a (n+3),a (n+2),count_relation n]
    omega

theorem count_depth_three (n : ℕ) :
    countFront n + 2*countSym (n+3) = countFront (n+3) + countOS n + countSym n := by
  rw [countFront_shift,countSym_shift,countSym_OS]
  omega

end
end BrownThree

/-! ## 35  BrownSort -/

/- Count fixed arrays by unique sorted representatives, with no division
   by orbit sizes at points having repeated entries. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {n : ℕ}

private theorem fixed_count {I : Type} [Fintype I] (p : Submodule ℚ (Coeff n))
    (idx : Idx n → I) (rep : I → Idx n) (e : ∀ i, idx (rep i) = i)
    (mem : ∀ a : I → ℚ, a ∘ idx ∈ p)
    (const : ∀ r ∈ p, ∀ u, r u = r (rep (idx u))) : finrank ℚ p = Fintype.card I := by
  let f : (I → ℚ) →ₗ[ℚ] Coeff n :=
    { toFun := fun a => a ∘ idx
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro a b h
    funext i
    have t : a (idx (rep i)) = b (idx (rep i)) := congrFun h (rep i)
    rwa [e] at t
  have h : range f = p := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      exact mem a
    · intro r hr
      exact ⟨r ∘ rep,funext (fun u => (const r hr u).symm)⟩
  rw [← h,finrank_range_of_inj inj,finrank_pi]

private theorem shape_ext {m : ℕ} {k : Fin m → ℕ} {u v : Σ i : Fin m, Fin (k i)}
    (h : u.1.val=v.1.val) (t : u.2.val=v.2.val) : u = v := by
  rcases u with ⟨i,a⟩
  rcases v with ⟨j,b⟩
  have h' : i=j := Fin.ext h
  subst j
  have t' : a=b := Fin.ext t
  subst b
  rfl

private abbrev A (n : ℕ) := Σ i : Fin (n+1), Fin (i.val/2+1)
private def keyA (u : Idx n) : A n :=
  ⟨⟨u.a+u.b,by have := u.total; omega⟩,⟨min u.a u.b,by dsimp; omega⟩⟩

private def repA (v : A n) : Idx n :=
  ⟨v.2.val,v.1.val-v.2.val,n-v.1.val,by omega⟩

theorem front_dim (n : ℕ) : finrank ℚ (front n) = countFront n := by
  have e (v : A n) : keyA (repA v) = v := by
    apply shape_ext <;> simp only [keyA,repA] <;> omega
  have a (r : A n → ℚ) : r ∘ keyA ∈ front n := by
    intro u
    apply congrArg r
    apply shape_ext <;> simp [keyA,exchange,add_comm,min_comm]
  have b (r : Coeff n) (hr : r ∈ front n) (u : Idx n) : r u = r (repA (keyA u)) := by
    have := u.total
    rcases le_total u.a u.b with h|h
    · apply congrArg r
      apply Idx.ext <;> simp only [repA,keyA] <;> omega
    · refine (hr u).trans (congrArg r ?_)
      apply Idx.ext <;> simp [repA,keyA,exchange] <;> omega
  rw [fixed_count _ keyA repA e a b,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => i/2+1) (n+1)

private abbrev B (n : ℕ) := Σ i : Fin (n/3+1), Fin ((n-3*i.val)/2+1)

private def keyB (u : Idx n) : B n :=
  let a := min u.a (min u.b u.c)
  let c := max u.a (max u.b u.c)
  ⟨⟨a,by have := u.total; unfold a; omega⟩,
    ⟨n-c-2*a,by have := u.total; dsimp [a,c]; omega⟩⟩

private def repB (v : B n) : Idx n :=
  ⟨v.1.val,v.1.val+v.2.val,n-2*v.1.val-v.2.val,by omega⟩

private theorem sym_const (r : Coeff n) (hr : r ∈ symmetric n) (u : Idx n) :
    r u = r (repB (keyB u)) := by
  have e : ∀ v, r v = r (exchange n v) := hr.1
  have b : ∀ v, r v = r (back n v) := hr.2
  have := u.total
  have ord : u.a ≤ u.b ∧ u.b ≤ u.c ∨ u.a ≤ u.c ∧ u.c ≤ u.b ∨
      u.b ≤ u.a ∧ u.a ≤ u.c ∨ u.b ≤ u.c ∧ u.c ≤ u.a ∨
      u.c ≤ u.a ∧ u.a ≤ u.b ∨ u.c ≤ u.b ∧ u.b ≤ u.a := by omega
  rcases ord with h|h|h|h|h|h
  · apply congrArg r
    apply Idx.ext <;> simp only [repB,keyB] <;> omega
  · rw [b u]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,back] <;> omega
  · rw [e u]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,exchange] <;> omega
  · rw [e u,b (exchange n u)]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,exchange,back] <;> omega
  · rw [b u,e (back n u)]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,exchange,back] <;> omega
  · rw [b u,e (back n u),b (exchange n (back n u))]
    apply congrArg r
    apply Idx.ext <;> simp [repB,keyB,exchange,back] <;> omega

theorem symmetric_dim (n : ℕ) : finrank ℚ (symmetric n) = countSym n := by
  have e (v : B n) : keyB (repB v) = v := by
    apply shape_ext <;> simp only [keyB,repB] <;> omega
  have a (r : B n → ℚ) : r ∘ keyB ∈ symmetric n := by
    constructor
    · intro u
      apply congrArg r
      apply shape_ext <;> simp [keyB,exchange,min_left_comm,max_left_comm]
    · intro u
      apply congrArg r
      apply shape_ext <;> simp [keyB,back,min_comm,max_comm]
  rw [fixed_count _ keyB repB e a sym_const,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => (n-3*i)/2+1) (n/3+1)

end
end BrownThree

/-! ## 36  BrownLie -/

/- Symmetrization, reversal, and the Lie subspace of the tensor cube. -/
namespace BrownThree
noncomputable section
open LinearMap Module
variable {n : ℕ}

def frontMirror (n : ℕ) : front n ≃ₗ[ℚ] invariant (mirror n) where
  toFun r := ⟨r.val ∘ back n,fun u => r.property (back n u)⟩
  invFun r := ⟨r.val ∘ back n,fun u => r.property (back n u)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frontBack (n : ℕ) : front n ≃ₗ[ℚ] invariant (back n) where
  toFun r := ⟨r.val ∘ mirror n,fun u => r.property (mirror n u)⟩
  invFun r := ⟨r.val ∘ mirror n,fun u => r.property (mirror n u)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lie_mirror (n : ℕ) : lie n ≤ invariant (mirror n) := by
  intro r hr u
  have e : ∀ v, r v + r (exchange n v) + r (rotate n v) = 0 :=
    fun v => congrFun (show delta n r = 0 from hr) v
  have h : r (mirror n u) + r (rotate n u) + r (exchange n u) = 0 := e (mirror n u)
  linear_combination e u - h

theorem delta_mirror (n : ℕ) :
    range ((delta n).domRestrict (invariant (mirror n))) = symmetric n := by
  apply le_antisymm
  · rintro _ ⟨⟨r,hr⟩,rfl⟩
    have h : ∀ v, r v = r (mirror n v) := hr
    constructor
    · intro u
      change r u + r (exchange n u) + r (rotate n u) =
        r (exchange n u) + r u + r (mirror n (rotate n u))
      rw [← h]
      ring
    · intro u
      change r u + r (exchange n u) + r (rotate n u) =
        r (mirror n (rotate n u)) + r (mirror n (exchange n u)) + r (mirror n u)
      rw [← h,← h,← h]
      ring
  · intro r hr
    have a : ∀ v, r v = r (exchange n v) := hr.1
    have b : ∀ v, r v = r (back n v) := hr.2
    have m : r ∈ invariant (mirror n) :=
      fun v => (a v).trans ((b (exchange n v)).trans (a (rotate n v)))
    refine ⟨⟨(3:ℚ)⁻¹ • r,(invariant (mirror n)).smul_mem _ m⟩,?_⟩
    change delta n ((3:ℚ)⁻¹ • r) = r
    rw [map_smul]
    funext u
    have t : r u = r (rotate n u) := (a u).trans (b (exchange n u))
    change (3:ℚ)⁻¹ * (r u + r (exchange n u) + r (rotate n u)) = r u
    rw [← t,← a u]
    ring

theorem lie_dim (n : ℕ) : countSym n + finrank ℚ (lie n) = countFront n := by
  have h := ((delta n).domRestrict (invariant (mirror n))).finrank_range_add_finrank_ker
  rw [delta_mirror,symmetric_dim,restrict_nullity,← lie,inf_eq_left.mpr (lie_mirror n),
    ← (frontMirror n).finrank_eq,front_dim] at h
  exact h

theorem inner_upper (n : ℕ) : finrank ℚ (inner n) ≤ countOS n := by
  have a := Y_lower n
  rw [front_dim,symmetric_dim] at a
  have b := Y_nullity n
  have c := lie_dim n
  have d := count_depth_three n
  omega

def symTail (n : ℕ) : Coeff n →ₗ[ℚ] Coeff n where
  toFun r u := r u + r (back n u)
  map_add' _ _ := by funext u; simp only [Pi.add_apply]; ring
  map_smul' _ _ := by funext u; simp only [Pi.smul_apply,smul_add,RingHom.id_apply]

def skewTail (n : ℕ) := ker (symTail n)

theorem symTail_range (n : ℕ) : range (symTail n) = invariant (back n) := by
  apply le_antisymm
  · rintro _ ⟨r,rfl⟩ u
    exact add_comm (r u) (r (back n u))
  · intro r hr
    refine ⟨(2:ℚ)⁻¹ • r,?_⟩
    rw [map_smul]
    funext u
    change (2:ℚ)⁻¹ * (r u + r (back n u)) = r u
    rw [← hr u]
    ring

theorem skewTail_dim (n : ℕ) : finrank ℚ (skewTail n) = countTests n + countOS n := by
  have h := (symTail n).finrank_range_add_finrank_ker
  rw [symTail_range,← (frontBack n).finrank_eq,front_dim,← skewTail,count_triples,
    count_relation] at h
  omega

end
end BrownThree

/-! ## 37  BrownRoots -/

/- Rational interpolation for alternating binary forms. Each additional
   test at an integer > 2 supplies a six-element orbit. -/
namespace BrownThree
noncomputable section
open Finset

private theorem joinAt (x : ℚ) (s t : Finset ℚ) (a : ∀ y ∈ s, x < y)
    (b : ∀ y ∈ t, y < x) :
    (insert x (s ∪ t)).card = s.card + t.card + 1 := by
  have e : Disjoint s t := by
    apply disjoint_left.mpr
    intro y hy ht
    exact (a y hy).not_ge (b y ht).le
  have h : x ∉ s ∪ t := by
    rw [mem_union]
    exact not_or.mpr ⟨fun hs => (a x hs).false,fun ht => (b x ht).false⟩
  rw [card_insert_of_notMem h,card_union_of_disjoint e]

private theorem reflect_set (s : Finset ℚ) (P : ℚ → Prop)
    (hr : ∀ x, P x → P (1-x)) (hh : P (1/2))
    (hs : ∀ x ∈ s, 1/2 < x ∧ P x) :
    ∃ t : Finset ℚ, t.card = s.card + s.card + 1 ∧ ∀ x ∈ t, P x := by
  let r : ℚ → ℚ := fun x => 1-x
  have ri : Function.Injective r := by intro x y h; unfold r at h; linarith
  refine ⟨insert (1/2) (s ∪ s.image r),?_,?_⟩
  · rw [joinAt _ _ _ (fun x hx => (hs x hx).1),card_image_of_injective _ ri]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold r
    linarith [(hs x hx).1]
  · intro y hy
    simp only [mem_insert,mem_union,mem_image] at hy
    rcases hy with rfl|hy|⟨x,hx,rfl⟩
    · exact hh
    · exact (hs y hy).2
    · exact hr x (hs x hx).2

theorem six_roots (m : ℕ) (P : ℚ → Prop) (h1 : P 1) (hh : P (1/2))
    (hr : ∀ x, P x → P (1-x)) (hi : ∀ x, 0 < x → P x → P x⁻¹)
    (ht : ∀ j : Fin m, P ((j.val : ℚ)+3)) :
    ∃ t : Finset ℚ, t.card = 6*m+5 ∧ ∀ x ∈ t, P x := by
  let f : Fin m → ℚ := fun j => (j.val : ℚ)+3
  let s := univ.image f
  have fi : Function.Injective f := by
    intro i j e
    apply Fin.ext
    unfold f at e
    exact_mod_cast add_right_cancel e
  have hs : s.card = m := by simp only [s,card_image_of_injective _ fi,card_univ,Fintype.card_fin]
  have ps (x : ℚ) (hx : x ∈ s) : 2 < x ∧ P x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨by unfold f; linarith [Nat.cast_nonneg (α := ℚ) i.val],ht i⟩
  let g : ℚ → ℚ := fun x => 1-x⁻¹
  let a := s.image g
  have gi : Function.Injective g := by intro x y e; unfold g at e; apply inv_inj.mp; linarith
  have ha : a.card = m := (card_image_of_injective _ gi).trans hs
  have pa (y : ℚ) (hy : y ∈ a) : 1/2 < y ∧ y < 1 ∧ P y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h,hp⟩ := ps x hx
    have hx' : 0 < x := by linarith
    have u := (inv_lt_inv₀ hx' (show (0:ℚ)<2 by norm_num)).mpr h
    unfold g
    exact ⟨by norm_num at u; linarith,by linarith [inv_pos.mpr hx'],hr _ (hi _ hx' hp)⟩
  let b := a.image Inv.inv
  have hb : b.card = m := (card_image_of_injective _ inv_injective).trans ha
  have pb (y : ℚ) (hy : y ∈ b) : 1 < y ∧ y < 2 ∧ P y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h,t,hp⟩ := pa x hx
    have hx' : 0 < x := by linarith
    have u := (inv_lt_inv₀ hx' (show (0:ℚ)<1/2 by norm_num)).mpr h
    have v := (inv_lt_inv₀ (show (0:ℚ)<1 by norm_num) hx').mpr t
    exact ⟨by simpa using v,by norm_num at u; exact u,hi _ hx' hp⟩
  let c := insert (2:ℚ) (s ∪ b)
  have hc : c.card = m+m+1 := by
    unfold c
    rw [joinAt _ _ _ (fun x hx => (ps x hx).1) (fun x hx => (pb x hx).2.1),hs,hb]
  have pc (x : ℚ) (hx : x ∈ c) : 1 < x ∧ P x := by
    simp only [c,mem_insert,mem_union] at hx
    rcases hx with rfl|h|h
    · exact ⟨by norm_num,by simpa using hi _ (by norm_num) hh⟩
    · exact ⟨by linarith [(ps x h).1],(ps x h).2⟩
    · exact ⟨(pb x h).1,(pb x h).2.2⟩
  let d := insert (1:ℚ) (c ∪ a)
  have hd : d.card = m+m+1+m+1 := by
    unfold d
    rw [joinAt _ _ _ (fun x hx => (pc x hx).1) (fun x hx => (pa x hx).2.1),hc,ha]
  have pd (x : ℚ) (hx : x ∈ d) : 1/2 < x ∧ P x := by
    simp only [d,mem_insert,mem_union] at hx
    rcases hx with rfl|h|h
    · exact ⟨by norm_num,h1⟩
    · exact ⟨by linarith [(pc x h).1],(pc x h).2⟩
    · exact ⟨(pa x h).1,(pa x h).2.2⟩
  obtain ⟨t,ht',pt⟩ := reflect_set d P hr hh pd
  exact ⟨t,by omega,pt⟩

end
end BrownThree

/-! ## 38  BrownAlternate -/

/- A degree bound and the six-point orbits give a small detecting set. -/
namespace BrownThree
noncomputable section
open Polynomial Finset
variable {k : ℕ} {g : Bi}

structure Alternates (k : ℕ) (g : Bi) : Prop where
  swap : ∀ x y, g y x = -g x y
  flip : ∀ x y, g (y-x) y = -g x y
  scale : ∀ a x y, g (a*x) (a*y) = a^(2*k) * g x y
  degree : ∃ p : ℂ[X], p.natDegree ≤ 2*k ∧ ∀ x, p.eval x = g x 1

theorem Alternates.detect (h : Alternates k g)
    (ht : ∀ i : Fin (k/3), g (↑((i.val : ℚ)+3)) 1 = 0) : g = 0 := by
  let P : ℚ → Prop := fun x => g (x : ℂ) 1 = 0
  have p1 : P 1 := by
    unfold P
    rw [Rat.cast_one]
    linear_combination h.swap 1 1 / 2
  have ph : P (1/2) := by
    unfold P
    have t := h.flip (1/2) 1
    rw [show (1:ℂ)-1/2=1/2 by ring] at t
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    linear_combination t/2
  have pr (x : ℚ) (hx : P x) : P (1-x) := by
    unfold P at hx ⊢
    rw [Rat.cast_sub,Rat.cast_one,h.flip,hx,neg_zero]
  have pi' (x : ℚ) (hx : 0 < x) (t : P x) : P x⁻¹ := by
    unfold P at t ⊢
    have e : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have u := h.scale (x : ℂ)⁻¹ 1 (x : ℂ)
    rw [mul_one,inv_mul_cancel₀ e,h.swap (x : ℂ) 1,t,neg_zero,mul_zero] at u
    rwa [Rat.cast_inv]
  obtain ⟨s,hs,hp⟩ := six_roots (k/3) P p1 ph pr pi' ht
  obtain ⟨p,deg,ep⟩ := h.degree
  have e : p = 0 := by
    apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
      (s.image (Rat.cast : ℚ → ℂ))
    · intro x hx
      obtain ⟨t,ht',rfl⟩ := mem_image.mp hx
      rw [ep]
      exact hp t ht'
    · rw [card_image_of_injective _ Rat.cast_injective,hs]
      omega
  have a (x y : ℂ) (hy : y ≠ 0) : g x y = 0 := by
    have t := h.scale y (x/y) 1
    rw [mul_div_cancel₀ x hy,mul_one,← ep,e,eval_zero,mul_zero] at t
    exact t
  funext x y
  change g x y = 0
  by_cases hy : y=0
  · subst y
    by_cases hx : x=0
    · subst x
      linear_combination h.swap 0 0 / 2
    rw [h.swap,a 0 x hx,neg_zero]
  exact a x y hy

def twoPoly (i j : ℕ) : ℂ[X] :=
  X^(2*(i+1)) + (X-1)^(2*(i+1)) * (X^(2*(j+1))-1)

theorem twoPoly_degree (i j k : ℕ) (h : i+j+2=k) : (twoPoly i j).natDegree ≤ 2*k := by
  unfold twoPoly
  apply le_trans (natDegree_add_le _ _)
  apply max_le
  · rw [natDegree_pow,natDegree_X,mul_one]
    omega
  · apply le_trans natDegree_mul_le
    have ht : (X - 1 : ℂ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℂ)
    rw [natDegree_pow,ht,mul_one]
    have hn := natDegree_sub_le (X^(2*(j+1)) : ℂ[X]) 1
    rw [natDegree_pow,natDegree_X,natDegree_one] at hn
    omega

theorem twoPoly_eval (i j : ℕ) (x : ℂ) : (twoPoly i j).eval x = two i j x 1 := by
  simp only [twoPoly,two,powE,eval_add,eval_sub,eval_pow,eval_one,eval_X,eval_mul,
    one_pow,mul_one]

theorem two_scale (i j k : ℕ) (h : i+j+2=k) (a x y : ℂ) :
    two i j (a*x) (a*y) = a^(2*k) * two i j x y := by
  unfold two powE
  rw [← mul_sub a x y,show 2*k=2*(i+1)+2*(j+1) by omega,pow_add]
  simp only [mul_pow]
  ring

theorem alternating_ihara (i j k : ℕ) (h : i+j+2=k) : Alternates k (iharaTwo i j) := by
  constructor
  · intro x y
    have s := sym_two i j x y
    have t := sym_two j i x y
    unfold sym2 at s t
    unfold iharaTwo
    linear_combination s - t
  · exact ihara_swap i j
  · intro a x y
    unfold iharaTwo
    rw [two_scale i j k h,two_scale j i k (by omega),mul_sub]
  · refine ⟨twoPoly i j - twoPoly j i,?_,fun x => ?_⟩
    · exact (natDegree_sub_le _ _).trans (max_le (twoPoly_degree i j k h)
        (twoPoly_degree j i k (by omega)))
    · rw [eval_sub,twoPoly_eval,twoPoly_eval,iharaTwo]

end
end BrownThree

/-! ## 39  BrownSlice -/

/- Group the rows of the depth-two bracket by weight. -/
namespace BrownThree
noncomputable section
open Finset Polynomial
variable {n k : ℕ}

theorem Alternates.sum {ι : Type} (s : Finset ι) (a : ι → ℂ) (f : ι → Bi)
    (h : ∀ i ∈ s, Alternates k (f i)) :
    Alternates k (fun x y => ∑ i ∈ s, a i * f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨fun _ _ => (neg_zero).symm,fun _ _ => (neg_zero).symm,
      fun _ _ _ => (mul_zero _).symm,0,by simp,fun x => eval_zero⟩
  | @insert i s hi ih =>
    have g := h i (mem_insert_self _ _)
    have b := ih (fun j hj => h j (mem_insert_of_mem hj))
    simp only [sum_insert hi]
    constructor
    · intro x y
      rw [g.swap,b.swap]
      ring
    · intro x y
      rw [g.flip,b.flip]
      ring
    · intro t x y
      rw [g.scale,b.scale]
      ring
    · obtain ⟨p,hp,ep⟩ := g.degree
      obtain ⟨q,hq,eq⟩ := b.degree
      refine ⟨C (a i)*p+q,?_,?_⟩
      · apply (natDegree_add_le _ _).trans
        refine max_le (natDegree_mul_le.trans ?_) hq
        rwa [natDegree_C,zero_add]
      · intro x
        rw [eval_add,eval_mul,eval_C,ep,eq]

def sliceSet (n k : ℕ) := univ.filter (fun u : Idx n => u.b+u.c=k)
def piece (r : Coeff n) (k : ℕ) : Bi := fun y z =>
  ∑ u ∈ sliceSet n k, (r u : ℂ) * iharaTwo u.b u.c y z

theorem piece_alt (r : Coeff n) (k : ℕ) : Alternates (k+2) (piece r k) :=
  Alternates.sum (sliceSet n k) (fun u => r u) (fun u => iharaTwo u.b u.c)
    (fun u hu => alternating_ihara _ _ _ (by rw [(mem_filter.mp hu).2]))

theorem piece_sum (r : Coeff n) (x y z : ℂ) :
    pair n r x y z - pair n (r ∘ back n) x y z =
      ∑ k ∈ range (n+1), powE (n-k) x * piece r k y z := by
  have m : ∀ u ∈ (univ : Finset (Idx n)), u.b+u.c ∈ range (n+1) := by
    intro u _
    rw [mem_range]
    have := u.total
    omega
  have t := sum_fiberwise_of_maps_to (g := fun u : Idx n => u.b+u.c) m
    (fun u => (r u : ℂ) * (powE u.a x * iharaTwo u.b u.c y z))
  calc
    _ = ∑ u, (r u : ℂ) * (powE u.a x * iharaTwo u.b u.c y z) := by
      rw [pair,combine_eval,combine_eval,← (back n).sum_comp
        (fun u => ((r ∘ back n) u : ℂ) * pairRow u x y z),← sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      change (r u : ℂ) * (powE u.a x * two u.b u.c y z) -
        (r u : ℂ) * (powE u.a x * two u.c u.b y z) = _
      rw [iharaTwo,mul_sub,mul_sub]
    _ = _ := by
      rw [← t]
      apply sum_congr rfl
      intro k _
      rw [piece,mul_sum]
      apply sum_congr rfl
      intro u hu
      have := (mem_filter.mp hu).2
      have := u.total
      rw [show n-k=u.a by omega]
      ring

theorem skewTail_iff (r : Coeff n) :
    r ∈ skewTail n ↔ ∀ u, r (back n u) = -r u := by
  change symTail n r = 0 ↔ _
  constructor
  · intro h u
    have a : r u + r (back n u) = 0 := congrFun h u
    linear_combination a
  · intro h
    funext u
    exact (congrArg (r u + ·) (h u)).trans (add_neg_cancel _)

theorem vp_of_piece {r : Coeff n} (hs : r ∈ skewTail n)
    (h : ∀ k ∈ range (n+1), piece r k = 0) : r ∈ vp n := by
  have e : r ∘ back n = -r := funext ((skewTail_iff r).mp hs)
  change pair n r = 0
  funext x y z
  have a := piece_sum r x y z
  rw [e,map_neg,sum_eq_zero (fun k hk => by rw [h k hk]; exact mul_zero _)] at a
  simp only [Pi.neg_apply] at a
  change pair n r x y z = 0
  linear_combination a/2

end
end BrownThree

/-! ## 40  BrownLower -/

/- The interpolation tests are rational linear forms. Rank-nullity on
   the skew tensors yields the period-space dimension lower bound. -/
namespace BrownThree
noncomputable section
open Module LinearMap
open Finset hiding range
variable {n : ℕ}

abbrev Tests (n : ℕ) := Σ k : Fin (n+1), Fin ((k.val+2)/3)

theorem tests_card (n : ℕ) : Fintype.card (Tests n) = countTests n := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => (i+2)/3) (n+1)

def ratTwo (i j : ℕ) (x : ℚ) : ℚ :=
  x^(2*(i+1)) + (x-1)^(2*(i+1)) * (x^(2*(j+1))-1)

theorem cast_ratTwo (i j : ℕ) (x : ℚ) : (ratTwo i j x : ℂ) = two i j x 1 := by
  simp only [ratTwo,two,powE,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_one,one_pow,mul_one]

def samples (n : ℕ) : Coeff n →ₗ[ℚ] (Tests n → ℚ) where
  toFun r v :=
    ∑ u ∈ sliceSet n v.1.val, r u *
      (ratTwo u.b u.c ((v.2.val : ℚ)+3) - ratTwo u.c u.b ((v.2.val : ℚ)+3))
  map_add' _ _ := by
    funext v
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' _ _ := by
    funext v
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

theorem samples_eval (r : Coeff n) (v : Tests n) :
    (samples n r v : ℂ) = piece r v.1.val ↑((v.2.val : ℚ)+3) 1 := by
  simp only [samples,LinearMap.coe_mk,AddHom.coe_mk,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_sub,cast_ratTwo,piece,iharaTwo]

theorem samples_in_vp (n : ℕ) : ker (samples n) ⊓ skewTail n ≤ vp n := by
  rintro r ⟨hr,hs⟩
  apply vp_of_piece hs
  intro k hk
  apply (piece_alt r k).detect
  intro i
  let v : Tests n := ⟨⟨k,mem_range.mp hk⟩,i⟩
  have e : samples n r v = 0 := congrFun (show samples n r = 0 from hr) v
  have t := samples_eval r v
  rw [e,Rat.cast_zero] at t
  exact t.symm

theorem vp_lower (n : ℕ) : countOS n ≤ finrank ℚ (vp n) := by
  have a := ((samples n).domRestrict (skewTail n)).finrank_range_add_finrank_ker
  rw [restrict_nullity,skewTail_dim] at a
  have b := (LinearMap.range ((samples n).domRestrict (skewTail n))).finrank_le
  rw [finrank_pi,tests_card] at b
  have c := Submodule.finrank_mono (samples_in_vp n)
  omega

end
end BrownThree

/-! ## 41  BrownInclude -/

/- The commutator with a period relation lies in the unprojected kernel.
   The order of the last two entries in the third summand is essential. -/
namespace BrownThree
noncomputable section
open Finset
variable {n : ℕ}

theorem encode_back (r : Coeff n) (x y z : ℂ) :
    encode n (r ∘ back n) x y z = encode n r x z y := by
  rw [encode,combine_eval,combine_eval,← (back n).sum_comp
    (fun u => (r u : ℂ) * mon u x z y)]
  apply sum_congr rfl
  intro u _
  change (r (back n u) : ℂ) * (powE u.a x * (powE u.b y * powE u.c z)) =
    (r (back n u) : ℂ) * (powE u.a x * (powE u.c z * powE u.b y))
  ring

theorem encode_move (r : Coeff n) (x y z : ℂ) :
    encode n (move n r) x y z = encode n r z x y := by
  rw [encode,combine_eval,combine_eval,← (rotate n).sum_comp
    (fun u => (move n r u : ℂ) * mon u x y z)]
  apply sum_congr rfl
  intro u _
  change (r u : ℂ) * (powE u.b x * (powE u.c y * powE u.a z)) =
    (r u : ℂ) * (powE u.a z * (powE u.b x * powE u.c y))
  ring

theorem vp_skew (n : ℕ) : vp n ≤ skewTail n := by
  intro r hr
  have e : r ∘ back n = -r := by
    apply encode_inj
    rw [map_neg]
    funext x y z
    rw [encode_back]
    exact eq_neg_of_add_eq_zero_left (skew_of_vp hr x z y)
  exact (skewTail_iff r).mpr (congrFun e)

private def residual (x y z : ℂ) (u : Idx n) :=
  three u.b u.c u.a x y z - (powE u.a z * two u.b u.c x y +
    powE u.a x * two u.b u.c (y-x) (z-x) + powE u.a z * two u.b u.c (y-z) (x-z))

private theorem residual_back (x y z : ℂ) (u : Idx n) :
    residual x y z (back n u) = residual x y z u := by
  have t := outer_insert u.a u.b u.c x y z
  unfold insertTwo iharaTwo at t
  simp only [residual,back,Equiv.coe_fn_mk]
  linear_combination -t

theorem full_move {r : Coeff n} (hr : r ∈ skewTail n) (x y z : ℂ) :
    full n (move n r) x y z = pair n r z x y + pair n r x (y-x) (z-x) +
      pair n r z (y-z) (x-z) := by
  have h := (back n).sum_comp (fun u => (r u : ℂ) * residual x y z u)
  simp only [residual_back,(skewTail_iff r).mp hr,Rat.cast_neg,neg_mul,sum_neg_distrib] at h
  have t : ∑ u, (r u : ℂ) * residual x y z u = 0 := by linear_combination -h/2
  rw [full,combine_eval,← (rotate n).sum_comp (fun u => (move n r u : ℂ) * row u x y z)]
  apply sub_eq_zero.mp
  simp only [pair,combine_eval,← sum_add_distrib,← sum_sub_distrib]
  rw [← t]
  apply sum_congr rfl
  intro u _
  change (r u : ℂ) * three u.b u.c u.a x y z - _ = _
  unfold residual pairRow
  ring

theorem pv_full (p : vp n) : full n (move n p.val) = 0 := by
  funext x y z
  rw [full_move (vp_skew _ p.property),show pair n p.val = 0 from p.property]
  simp

theorem bracket_lie (p : vp n) : bracket n p ∈ lie n := by
  have a := (skewTail_iff p.val).mp (vp_skew _ p.property)
  have t : bracket n p = commutator n ((2:ℚ)⁻¹ • p.val) := by
    rw [map_smul]
    funext u
    have e : p.val (mirror n u) = -p.val ((rotate n).symm u) := a ((rotate n).symm u)
    change p.val u - p.val ((rotate n).symm u) =
      (2:ℚ)⁻¹ * (p.val u - p.val (back n u) - p.val ((rotate n).symm u) + p.val (mirror n u))
    rw [a,e]
    ring
  rw [lie_eq_range,t]
  exact ⟨_,rfl⟩

theorem bracket_in_inner (n : ℕ) : LinearMap.range (bracket n) ≤ inner n := by
  rintro _ ⟨p,rfl⟩
  refine ⟨?_,bracket_lie p⟩
  change full n (bracket n p) = 0
  rw [bracket_apply,map_sub,show full n p.val = 0 from full_vp n p.property,pv_full,sub_self]

end
end BrownThree

/-! ## 42  BrownSqueeze -/

namespace BrownThree
noncomputable section
open LinearMap Module

/-- Both dimension assertions follow from injectivity and the two
    unconditional dimension bounds. -/
theorem ordinary_of_injective {n : ℕ} (h : Function.Injective (bracket n)) :
    OrdinaryResults n := by
  have a := vp_lower n
  have b := inner_upper n
  have c := Submodule.finrank_mono (bracket_in_inner n)
  have d := finrank_range_of_inj h
  refine ⟨by omega,h,?_⟩
  exact (Submodule.eq_of_le_of_finrank_eq (bracket_in_inner n) (by omega)).symm

end
end BrownThree

/-! ## 43  BrownTranslate -/

/- Realize a tensor as a rational ternary form. Its support is strictly
   inside the positive octant. The coefficients can be read back directly. -/
namespace BrownThree
noncomputable section
open MvPolynomial Finset
variable {n : ℕ}

abbrev Form3 := MvPolynomial (Fin 3) ℚ

def powers3 (u : Idx n) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![2*(u.a+1),2*(u.b+1),2*(u.c+1)]

def asForm (r : Coeff n) : Form3 := ∑ u, monomial (powers3 u) (r u)

theorem powers3_pos (u : Idx n) (i : Fin 3) : 0 < powers3 u i := by
  fin_cases i <;> simp [powers3]

theorem powers3_inj : Function.Injective (@powers3 n) := by
  intro u v h
  have a := DFunLike.congr_fun h 0
  have b := DFunLike.congr_fun h 1
  have c := DFunLike.congr_fun h 2
  simp [powers3] at a b c
  exact Idx.ext a b c

theorem asForm_homogeneous (r : Coeff n) : (asForm r).IsHomogeneous (2*(n+3)) := by
  apply IsHomogeneous.sum
  intro u _
  apply isHomogeneous_monomial
  have e : (powers3 u).support = univ := by
    ext i
    simp only [Finsupp.mem_support_iff,mem_univ,iff_true]
    exact (powers3_pos _ _).ne'
  rw [Finsupp.degree_apply,e,Fin.sum_univ_three]
  change 2*(u.a+1)+2*(u.b+1)+2*(u.c+1)=2*(n+3)
  have := u.total
  omega

theorem asForm_coeff (r : Coeff n) (u : Idx n) : (asForm r).coeff (powers3 u) = r u := by
  simp only [asForm,coeff_sum,coeff_monomial,powers3_inj.eq_iff,sum_ite_eq',
    mem_univ,ite_true]

theorem asForm_eval (r : Coeff n) (x : Fin 3 → ℚ) :
    (aeval x (asForm r) : ℂ) = encode n r (x 0) (x 1) (x 2) := by
  rw [aeval_eq_eval,asForm,map_sum,Rat.cast_sum,encode,combine_eval]
  apply sum_congr rfl
  intro u _
  rw [eval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
    Fin.prod_univ_three]
  simp only [Rat.cast_mul,Rat.cast_pow,mon,powE,mul_assoc]
  rfl

theorem asForm_bind (r : Coeff n) (x : Fin 3 → ℚ) (g : Fin 3 → Form3) :
    (aeval x (bind₁ g (asForm r)) : ℂ) = encode n r
      (aeval x (g 0) : ℚ) (aeval x (g 1) : ℚ) (aeval x (g 2) : ℚ) := by
  rw [aeval_bind₁,asForm_eval]

theorem form_ext {f g : Form3}
    (h : ∀ x : Fin 3 → ℚ, (aeval x f : ℂ) = (aeval x g : ℂ)) : f = g := by
  apply MvPolynomial.funext
  intro x
  apply Rat.cast_injective (α := ℂ)
  simpa only [aeval_eq_eval] using h x

end
end BrownThree

/-! ## 44  BrownEquations -/

/- A fixed tensor in V ⊗ P is cyclic and alternating. Record the symmetries
   and the period relation both as functions and as rational polynomials. -/
namespace BrownThree
noncomputable section
open MvPolynomial
variable {n : ℕ} {p : vp n}

theorem fixed_cyclic (h : bracket n p = 0) (x y z : ℂ) :
    encode n p.val x y z = encode n p.val z x y := by
  rw [bracket_apply,sub_eq_zero] at h
  exact (congrArg (fun r => encode n r x y z) h).trans (encode_move p.val x y z)

theorem fixed_swap (h : bracket n p = 0) (x y z : ℂ) :
    encode n p.val y x z = -encode n p.val x y z := by
  rw [fixed_cyclic h y x z,fixed_cyclic h x y z]
  exact eq_neg_of_add_eq_zero_left (skew_of_vp p.property z y x)

theorem fixed_norm (h : bracket n p = 0) (x y z : ℂ) :
    encode n p.val x y z + encode n p.val (-y) (x-y) z +
      encode n p.val (y-x) (-x) z = 0 := by
  rw [fixed_cyclic h x y z,fixed_cyclic h (-y) (x-y) z,fixed_cyclic h (y-x) (-x) z]
  have t := ((mem_vp_iff p.val).mp p.property).2 z x y
  rw [add_right_comm]
  simpa only [encode,combine_eval,mon,powE_neg] using t

theorem form_cyclic (h : bracket n p = 0) :
    bind₁ ![X 1,X 2,X 0] (asForm p.val) = asForm p.val := by
  apply form_ext
  intro x
  rw [asForm_bind,asForm_eval]
  simpa using fixed_cyclic h (x 1) (x 2) (x 0)

theorem form_swap (h : bracket n p = 0) :
    bind₁ ![X 1,X 0,X 2] (asForm p.val) = -asForm p.val := by
  apply form_ext
  intro x
  rw [asForm_bind,map_neg,Rat.cast_neg,asForm_eval]
  simpa using fixed_swap h (x 0) (x 1) (x 2)

theorem form_norm (h : bracket n p = 0) :
    asForm p.val + bind₁ ![-X 1,X 0-X 1,X 2] (asForm p.val) +
      bind₁ ![X 1-X 0,-X 0,X 2] (asForm p.val) = 0 := by
  apply form_ext
  intro x
  rw [map_add,map_add,map_zero,Rat.cast_add,Rat.cast_add,Rat.cast_zero,
    asForm_eval,asForm_bind,asForm_bind]
  simpa using fixed_norm h (x 0) (x 1) (x 2)

end
end BrownThree

/-! ## 45  BrownWeights -/

/- Matrix in the original odd indices. The second exponent of -1 is an
   integer difference, so that negative differences have their usual sign.
   See Dietze--Manai--Nöbel--Wagner, (2.3) and Definitions 2.2 and 2.3. -/
namespace BrownThree
noncomputable section

@[ext] structure OddTriple (N : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  lower : 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c
  odd : a%2 = 1 ∧ b%2 = 1 ∧ c%2 = 1
  total : a+b+c=N
  deriving DecidableEq

instance (N : ℕ) : Fintype (OddTriple N) :=
  Fintype.ofInjective (fun u : OddTriple N =>
    (⟨u.a,by have := u.total; omega⟩,⟨u.b,by have := u.total; omega⟩) :
      OddTriple N → Fin (N+1) × Fin (N+1)) (by
        intro u v h
        simp only [Prod.mk.injEq,Fin.mk.injEq] at h
        have := u.total
        have := v.total
        apply OddTriple.ext <;> omega)

def signedBinomial (m i j : ℕ) : ℚ :=
  (-1 : ℚ)^i * ((m-1).choose (i-1) : ℚ) +
    (-1 : ℚ)^((m : ℤ) - j) * ((m-1).choose (j-1) : ℚ)

def E₂ (N : ℕ) : Matrix (OddTriple N) (OddTriple N) ℚ := Matrix.of fun u v =>
  if u.a = v.a then
    (if u.b=v.b ∧ u.c=v.c then 1 else 0) + signedBinomial u.b v.b v.c
  else 0

def E₃ (N : ℕ) : Matrix (OddTriple N) (OddTriple N) ℚ := Matrix.of fun u v =>
  (if u=v then 1 else 0) + (if u.c=v.c then signedBinomial u.a v.a v.b else 0) +
    (if u.b=v.a then signedBinomial u.a v.b v.c else 0)

def C₃ (N : ℕ) : Matrix (OddTriple N) (OddTriple N) ℚ := E₂ N * E₃ N

def oddIndex (n : ℕ) : Idx n ≃ OddTriple (2*n+9) where
  toFun u := ⟨2*u.a+3,2*u.b+3,2*u.c+3,by omega,by omega,by have := u.total; omega⟩
  invFun v := ⟨(v.a-3)/2,(v.b-3)/2,(v.c-3)/2,by
    have := v.lower
    have := v.odd
    have := v.total
    omega⟩
  left_inv u := by apply Idx.ext <;> dsimp <;> omega
  right_inv v := by
    have := v.lower
    have := v.odd
    apply OddTriple.ext <;> dsimp <;> omega

theorem signed_eq_beta (i j k : ℕ) :
    signedBinomial (2*i+3) (2*j+3) (2*k+3) = beta i j k := by
  have s (m : ℕ) : (-1:ℚ)^(2*m+3) = -1 := Odd.neg_one_pow ⟨m+1,by omega⟩
  rw [signedBinomial,zpow_sub₀ (by norm_num : (-1:ℚ) ≠ 0),zpow_natCast,zpow_natCast,s,s,s,
    show 2*i+3-1=2*(i+1) by omega,show 2*j+3-1=2*(j+1) by omega,
    show 2*k+3-1=2*(k+1) by omega,beta]
  ring

theorem E₂_eq {n : ℕ} (u v : Idx n) :
    E₂ (2*n+9) (oddIndex n u) (oddIndex n v) = U n u v := by
  have e : u=v ↔ u.a=v.a ∧ u.b=v.b ∧ u.c=v.c := by
    constructor
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
    · rintro ⟨a,b,c⟩; exact Idx.ext a b c
  simp only [E₂,U,Matrix.of_apply,oddIndex,Equiv.coe_fn_mk,signed_eq_beta,
    Nat.add_right_cancel_iff,Nat.mul_right_inj (by decide : (2:ℕ) ≠ 0),e]
  by_cases h : u.a=v.a
  · simp [h]
  · simp [h,Ne.symm h]

theorem E₃_eq {n : ℕ} (u v : Idx n) :
    E₃ (2*n+9) (oddIndex n u) (oddIndex n v) = W n u v := by
  simp only [E₃,W,Matrix.of_apply,(oddIndex n).injective.eq_iff]
  simp [oddIndex,signed_eq_beta,eq_comm]

theorem C₃_eq (n : ℕ) :
    (C₃ (2*n+9)).submatrix (oddIndex n) (oddIndex n) = brownC n := by
  ext u v
  rw [Matrix.submatrix_apply,C₃,brownC,Matrix.mul_apply,Matrix.mul_apply,
    ← (oddIndex n).sum_comp
      (fun w => E₂ _ (oddIndex n u) w * E₃ _ w (oddIndex n v))]
  simp only [E₂_eq,E₃_eq]

theorem C₃_rank (n : ℕ) : (C₃ (2*n+9)).rank = (brownC n).rank := by
  rw [← C₃_eq,Matrix.rank_submatrix]

theorem C₃_empty (N : ℕ) (h : N < 9 ∨ N%2 = 0) : (C₃ N).rank = 0 := by
  have hi : IsEmpty (OddTriple N) := by
    constructor
    intro u
    have := u.total
    have := u.lower
    have := u.odd
    omega
  exact Nat.eq_zero_of_le_zero ((C₃ N).rank_le_card_width.trans_eq Fintype.card_eq_zero)

end
end BrownThree

/-! ## 46  BrownSeries -/

/- The two rational generating series, computed from recurrences.
   These are formal series over ℚ, with no analytic convergence condition. -/
namespace BrownThree
noncomputable section
open PowerSeries

def evenSeq (f : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n%2=0 then (f (n/2) : ℚ) else 0

theorem evenSeq_coeff (f : ℕ → ℕ) (n : ℕ) :
    coeff n (evenSeq f) = if n%2=0 then (f (n/2) : ℚ) else 0 := coeff_mk _ _

theorem evenSeq_add (f g : ℕ → ℕ) :
    evenSeq (fun n => f n + g n) = evenSeq f + evenSeq g := by
  apply PowerSeries.ext
  intro n
  rw [map_add,evenSeq_coeff,evenSeq_coeff,evenSeq_coeff]
  split <;> simp

theorem evenSeq_shift (k : ℕ) (f : ℕ → ℕ) :
    evenSeq (fun n => if k ≤ n then f (n-k) else 0) = X^(2*k) * evenSeq f := by
  apply PowerSeries.ext
  intro n
  rw [evenSeq_coeff,coeff_X_pow_mul',evenSeq_coeff]
  by_cases h : 2*k ≤ n
  · rw [ite_eq_left h,ite_eq_left (show k ≤ n/2 by omega),
      show (n-2*k)/2=n/2-k by omega,show (n-2*k)%2=n%2 by omega]
  · rw [ite_eq_right h,ite_eq_right (show ¬ k ≤ n/2 by omega),Nat.cast_zero,ite_self]

theorem evenSeq_rec (k : ℕ) (hk : 0 < k) (f g : ℕ → ℕ)
    (base : ∀ n < k, f n = g n)
    (step : ∀ n, f (n+k) = g (n+k) + f n) :
    evenSeq f = evenSeq g * (1 - X^(2*k))⁻¹ := by
  have e : f = (fun n => g n + if k ≤ n then f (n-k) else 0) := by
    funext n
    split
    · simpa only [Nat.sub_add_cancel (by omega : k ≤ n)] using step (n-k)
    · rw [add_zero,base n (by omega)]
  have a : evenSeq f = evenSeq g + X^(2*k) * evenSeq f := by
    rw [← evenSeq_shift,← evenSeq_add]
    exact congrArg evenSeq e
  have b : evenSeq f * (1-X^(2*k)) = evenSeq g := by
    rw [mul_sub,mul_one,mul_comm (evenSeq f),sub_eq_iff_eq_add]
    exact a
  have c : constantCoeff (1-X^(2*k) : ℚ⟦X⟧) ≠ 0 := by
    rw [map_sub,map_one,map_pow,constantCoeff_X,zero_pow (by omega : 2*k ≠ 0),sub_zero]
    exact one_ne_zero
  rw [← b,mul_assoc,PowerSeries.mul_inv_cancel _ c,mul_one]

theorem evenSeq_unit : evenSeq (fun n => if n=0 then 1 else 0) = 1 := by
  apply PowerSeries.ext
  intro n
  rw [evenSeq_coeff,coeff_one]
  split_ifs <;> norm_num <;> omega

theorem evenSeq_ones : evenSeq (fun _ => 1) = (1 - X^2)⁻¹ := by
  rw [evenSeq_rec 1 (by decide) _ (fun n => if n=0 then 1 else 0)
    (by intro n hn; have : n=0 := (by omega); subst n; rfl)
    (by intro n; simp),evenSeq_unit,one_mul]

theorem evenSeq_pairs : evenSeq (fun n => n+1) = ((1-X^2)⁻¹)^2 := by
  rw [evenSeq_rec 1 (by decide) _ (fun _ => 1) (by intro n hn; omega)
    (by intro n; omega),evenSeq_ones]
  ring

theorem evenSeq_triples :
    evenSeq (fun n => (n+2).choose 2) = ((1-X^2)⁻¹)^3 := by
  rw [evenSeq_rec 1 (by decide) _ (fun n => n+1)
    (by intro n hn; have : n=0 := (by omega); subst n; decide)
    (by
      intro n
      change (n+2+1).choose 2 = n+2 + (n+2).choose 2
      rw [Nat.choose_succ_succ,Nat.choose_one_right]),evenSeq_pairs]
  ring

theorem evenSeq_halves :
    evenSeq (fun n => n/2+1) = (1-X^2)⁻¹ * (1-X^4)⁻¹ := by
  rw [evenSeq_rec 2 (by decide) _ (fun _ => 1)
    (by intro n hn; omega) (by intro n; omega),evenSeq_ones]

theorem evenSeq_sym :
    evenSeq countSym = (1-X^2)⁻¹ * (1-X^4)⁻¹ * (1-X^6)⁻¹ := by
  have b : ∀ n < 3, countSym n = n/2+1 := by
    intro n hn
    have : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases this with rfl|rfl|rfl <;> decide
  rw [evenSeq_rec 3 (by decide) _ (fun n => n/2+1) b
    (by intro n; rw [countSym_shift,add_comm]),evenSeq_halves]

theorem evenSeq_OS : evenSeq countOS =
    X^6 * ((1-X^2)⁻¹ * (1-X^4)⁻¹ * (1-X^6)⁻¹) := by
  have e : countOS = fun n => if 3 ≤ n then countSym (n-3) else 0 := by
    funext n
    match n with
    | 0 | 1 | 2 => decide
    | n+3 => rw [countOS_shift,ite_eq_left (by omega : 3 ≤ n+3),Nat.add_sub_cancel]
  rw [e,evenSeq_shift,evenSeq_sym]

end
end BrownThree

/-! ## 47  BrownGenerating -/

/- The rank series of the actual odd-index matrix in all weights. -/
namespace BrownThree
noncomputable section
open PowerSeries

def rankSeries : ℚ⟦X⟧ := PowerSeries.mk fun N => ((C₃ N).rank : ℚ)
def oddSeries : ℚ⟦X⟧ := X^3 * (1-X^2)⁻¹
def cuspSeries : ℚ⟦X⟧ := X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹

theorem rankSeries_eq : rankSeries = X^9 * evenSeq (fun n => (brownC n).rank) := by
  apply PowerSeries.ext
  intro N
  rw [rankSeries,coeff_mk,coeff_X_pow_mul',evenSeq_coeff]
  by_cases h : 9 ≤ N
  · rw [ite_eq_left h]
    by_cases e : (N-9)%2 = 0
    · rw [ite_eq_left e,← C₃_rank,show 2*((N-9)/2)+9=N by omega]
    · rw [ite_eq_right e,C₃_empty N (by omega),Nat.cast_zero]
  · rw [ite_eq_right h,C₃_empty N (by omega),Nat.cast_zero]

theorem generating_of_ranks
    (h : ∀ n : ℕ, (brownC n).rank + 2 * countOS n = (n+2).choose 2) :
    rankSeries = oddSeries^3 - 2 * oddSeries * cuspSeries := by
  let r (n : ℕ) := (brownC n).rank
  have eq : (fun n => (n+2).choose 2) = (fun n => r n + (countOS n + countOS n)) := by
    funext n
    rw [← h,two_mul]
  have t := evenSeq_triples
  rw [eq,evenSeq_add,evenSeq_add,evenSeq_OS] at t
  rw [rankSeries_eq,oddSeries,cuspSeries]
  change X^9 * evenSeq r = _
  linear_combination X^9 * t

end
end BrownThree

/-! ## 48  BrownCoefficients -/

/- Connect the function-level projection to literal MvPolynomial coefficients.
   On an arbitrary polynomial the four signs retain equal parities. All
   strictly positive even triples are retained with coefficient unchanged. -/
namespace BrownThree
noncomputable section
open MvPolynomial Finset
variable {n : ℕ}

def asTri (f : Form3) : Tri := fun x y z => aeval ![x,y,z] f

theorem asTri_mono (d : Fin 3 →₀ ℕ) (r : ℚ) (x y z : ℂ) :
    asTri (monomial d r) x y z = (r:ℂ) * (x^(d 0) * (y^(d 1)*z^(d 2))) := by
  rw [asTri,aeval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
    Fin.prod_univ_three,mul_assoc]
  rfl

theorem asTri_inj : Function.Injective asTri := by
  have e (f : Form3) (u : Fin 3 → ℚ) :
      (aeval u f : ℂ) = asTri f (u 0) (u 1) (u 2) := by
    rw [← support_sum_monomial_coeff f,asTri,map_sum,map_sum,Rat.cast_sum]
    apply sum_congr rfl
    intro d _
    rw [aeval_eq_eval,eval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
      Fin.prod_univ_three]
    simp only [Rat.cast_mul,Rat.cast_pow]
    rw [aeval_monomial,Finsupp.prod_fintype _ _ (by intro; rw [pow_zero]),
      Fin.prod_univ_three]
    rfl
  intro f g h
  apply form_ext
  intro u
  rw [e,e,h]

theorem asTri_form (r : Coeff n) : asTri (asForm r) = encode n r := by
  funext x y z
  rw [asTri,asForm,map_sum,encode,combine_eval]
  apply sum_congr rfl
  intro u _
  exact asTri_mono (powers3 u) (r u) x y z

private def parity (a b c : ℕ) : ℚ :=
  (1 + (-1:ℚ)^a * (-1:ℚ)^b + (-1:ℚ)^a * (-1:ℚ)^c + (-1:ℚ)^b * (-1:ℚ)^c) / 4

private def retain (d : Fin 3 →₀ ℕ) : ℚ :=
  if d 0 = 0 ∨ d 1 = 0 ∨ d 2 = 0 then 0 else parity (d 0) (d 1) (d 2)

private theorem retain_even (u : Idx n) : retain (powers3 u) = 1 := by
  rw [retain,ite_eq_right (by
    have a := powers3_pos u 0
    have b := powers3_pos u 1
    have c := powers3_pos u 2
    omega)]
  change parity (2*(u.a+1)) (2*(u.b+1)) (2*(u.c+1)) = 1
  norm_num [parity,pow_mul]

private theorem pos3_term (d : Fin 3 →₀ ℕ) (r : ℚ) (x y z : ℂ) :
    pos3 (asTri (monomial d r)) x y z = asTri (monomial d (r*retain d)) x y z := by
  have e (a b c : ℂ) : evenSum (asTri (monomial d r)) a b c =
      4 * ((r:ℂ) * (parity (d 0) (d 1) (d 2) : ℂ)) * (a^(d 0)*(b^(d 1)*c^(d 2))) := by
    simp only [evenSum,asTri_mono,parity,Rat.cast_div,Rat.cast_add,Rat.cast_mul,
      Rat.cast_neg,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,neg_pow a,neg_pow b,neg_pow c]
    ring
  rw [pos3,trim,asTri_mono,Rat.cast_mul,retain]
  simp only [e]
  split
  · rename_i h
    rcases h with h|h|h <;> simp only [h,pow_zero,Rat.cast_zero] <;> ring
  · rename_i h
    push Not at h
    simp only [zero_pow h.1,zero_pow h.2.1,zero_pow h.2.2,zero_mul,mul_zero]
    ring

private def projected (f : Form3) : Form3 :=
  ∑ d ∈ f.support, monomial d (f.coeff d * retain d)

private theorem projected_eval (f : Form3) : asTri (projected f) = pos3 (asTri f) := by
  funext x y z
  calc
    _ = ∑ d ∈ f.support, pos3 (asTri (monomial d (f.coeff d))) x y z := by
      simp only [pos3_term,projected,asTri,map_sum]
    _ = _ := by
      conv => rhs; rw [← support_sum_monomial_coeff f]
      simp only [pos3,trim,evenSum,asTri,map_sum,← sum_add_distrib,← sum_sub_distrib,
        div_eq_mul_inv,← sum_mul]

theorem read_coeff (f : Form3) (r : Coeff n) (h : pos3 (asTri f) = encode n r)
    (v : Idx n) : f.coeff (powers3 v) = r v := by
  have e : projected f = asForm r := by
    apply asTri_inj
    rw [projected_eval,asTri_form,h]
  rw [← asForm_coeff r v,← e,projected,coeff_sum]
  simp only [coeff_monomial,sum_ite_eq',retain_even,mul_one,mem_support_iff]
  split <;> simp_all only [not_not]

end
end BrownThree

/-! ## 49  BrownOriginal -/

/- Read the defining Ihara-action coefficients first, with no binomial
   formula in the definitions, then prove equality to each signed factor. -/
namespace BrownThree
noncomputable section
open MvPolynomial Finset
variable {N n : ℕ}

def literalPowers (v : OddTriple N) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![v.a-1,v.b-1,v.c-1]

/-- Insert the last two entries and retain the first monomial. -/
def literalTwo (u : OddTriple N) : Form3 :=
  X 0^(u.a-1) * (X 1^(u.b-1) * X 2^(u.c-1) +
    ((X 2-X 1)^(u.b-1) * X 1^(u.c-1) - (X 1-X 2)^(u.b-1) * X 2^(u.c-1)))

/-- The insertion x^(m₁-1) ◦ (x^(m₂-1) y^(m₃-1)) at odd indices. -/
def literalThree (u : OddTriple N) : Form3 :=
  X 0^(u.a-1) * (X 1^(u.b-1) * X 2^(u.c-1)) +
    ((X 1-X 0)^(u.a-1) * (X 0^(u.b-1) * X 2^(u.c-1)) -
     (X 0-X 1)^(u.a-1) * (X 1^(u.b-1) * X 2^(u.c-1))) +
    ((X 2-X 1)^(u.a-1) * (X 0^(u.b-1) * X 1^(u.c-1)) -
     (X 1-X 2)^(u.a-1) * (X 0^(u.b-1) * X 2^(u.c-1)))

def fromCoeffs (F : OddTriple N → Form3) : Matrix (OddTriple N) (OddTriple N) ℚ :=
  Matrix.of fun u v => (F u).coeff (literalPowers v)

def coefficientMatrix (N : ℕ) : Matrix (OddTriple N) (OddTriple N) ℚ :=
  fromCoeffs literalTwo * fromCoeffs literalThree

theorem literalPowers_eq (v : Idx n) : literalPowers (oddIndex n v) = powers3 v := by
  simp only [literalPowers,oddIndex,Equiv.coe_fn_mk,powers3,
    show ∀ i : ℕ, 2*i+3-1=2*(i+1) by intro i; omega]

theorem literalTwo_eval (u : Idx n) : asTri (literalTwo (oddIndex n u)) = pairRow u := by
  funext x y z
  simp [asTri,literalTwo,oddIndex,show ∀ i : ℕ, 2*i+3-1=2*(i+1) by intro i; omega]
  change powE u.a x * (powE u.b y * powE u.c z +
    (powE u.b (z-y) * powE u.c y - powE u.b (y-z) * powE u.c z)) = _
  rw [powE_swap _ y z,pairRow,two,mul_sub]

theorem literalThree_eval (u : Idx n) :
    asTri (literalThree (oddIndex n u)) = insertOne u.a (mon2 u.b u.c) := by
  funext x y z
  simp [asTri,literalThree,oddIndex,show ∀ i : ℕ, 2*i+3-1=2*(i+1) by intro i; omega]
  change powE u.a x * mon2 u.b u.c y z +
    (powE u.a (y-x) * mon2 u.b u.c x z - powE u.a (x-y) * mon2 u.b u.c y z) +
    (powE u.a (z-y) * mon2 u.b u.c x y - powE u.a (y-z) * mon2 u.b u.c x z) = _
  rw [powE_swap _ x y,powE_swap _ y z,insertOne,mul_sub,mul_sub]

theorem pos_pairRow (u : Idx n) : pos3 (pairRow u) = encode n (U n u) := by
  funext x y z
  have flip (a b : ℂ) : two u.b u.c a (-b) = two u.b u.c (-a) b := by
    simpa only [neg_neg] using two_neg u.b u.c (-a) b
  have e : pos3 (pairRow u) x y z = powE u.a x * pos2 (two u.b u.c) y z := by
    have z0 : two u.b u.c (-y) 0 = two u.b u.c y 0 := by
      simpa only [neg_zero] using two_neg u.b u.c y 0
    simp only [pos3,trim,evenSum,pairRow,powE_zero,powE_neg,zero_mul,neg_neg,flip,
      neg_zero,z0,pos2]
    ring
  rw [e,u_expand,mul_sum,encode,combine_eval]
  apply sum_congr rfl
  intro v _
  by_cases h : v.a=u.a
  · rw [mon2,mon,h]
    ring
  · have ne : u ≠ v := fun t => h (congrArg Idx.a t.symm)
    simp [U,ne,h]

theorem pos_insert_mono (u : Idx n) :
    pos3 (insertOne u.a (mon2 u.b u.c)) = encode n (W n u) := by
  have e (x y z : ℂ) : evenSum (insertOne u.a (mon2 u.b u.c)) x y z =
      4 * evenInsert u.a (mon2 u.b u.c) x y z := by
    have t (a b : ℂ) : powE u.a (-a+b) = powE u.a (a-b) := by
      rw [show -a+b= -(a-b) by ring,powE_neg]
    simp only [evenSum,insertOne,mon2,evenInsert,evenShift,sub_neg_eq_add]
    simp only [t,powE_neg,
      show ∀ a b : ℂ, -a-b= -(a+b) by intros; ring]
    ring
  funext x y z
  change pos3 _ x y z = ∑ v, (W n u v : ℂ)*mon v x y z
  rw [← w_expand]
  simp only [pos3,trim,e,reduced]
  ring

theorem literal_entries (u v : OddTriple N) :
    (literalTwo u).coeff (literalPowers v) = E₂ N u v ∧
    (literalThree u).coeff (literalPowers v) = E₃ N u v := by
  obtain ⟨n,rfl⟩ : ∃ n, N = 2*n+9 := by
    have := u.total
    have := u.lower
    have := u.odd
    exact ⟨(N-9)/2,by omega⟩
  obtain ⟨a,rfl⟩ := (oddIndex n).surjective u
  obtain ⟨b,rfl⟩ := (oddIndex n).surjective v
  rw [literalPowers_eq,E₂_eq,E₃_eq]
  exact ⟨read_coeff _ _ (by rw [literalTwo_eval,pos_pairRow]) b,
    read_coeff _ _ (by rw [literalThree_eval,pos_insert_mono]) b⟩

theorem coefficientMatrix_eq (N : ℕ) : coefficientMatrix N = C₃ N := by
  have a : fromCoeffs literalTwo = E₂ N := Matrix.ext fun u v => (literal_entries u v).1
  have b : fromCoeffs literalThree = E₃ N := Matrix.ext fun u v => (literal_entries u v).2
  rw [coefficientMatrix,a,b,C₃]

end
end BrownThree

/-! ## 50  BrownNested -/

/- Brown, Depth-graded motivic multiple zeta values, §11, (11.2).
   M is the sum of the three positive parts. The actual weight is 2*M+3.
   The outermost exponent is 2*m₃ in Brown's ordering. -/
namespace BrownThree
noncomputable section
open MvPolynomial
variable {M n : ℕ}

@[ext] structure Parts (M : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  pos : 0 < a ∧ 0 < b ∧ 0 < c
  total : a+b+c=M
  deriving DecidableEq

instance (M : ℕ) : Fintype (Parts M) :=
  Fintype.ofInjective (fun u : Parts M => (⟨u.a,u.b,u.c,u.total⟩ : Idx M)) (by
    intro u v h
    exact Parts.ext (congrArg Idx.a h) (congrArg Idx.b h) (congrArg Idx.c h))

def positiveIndex (n : ℕ) : Idx n ≃ Parts (n+3) where
  toFun u := ⟨u.a+1,u.b+1,u.c+1,by omega,by have := u.total; omega⟩
  invFun v := ⟨v.a-1,v.b-1,v.c-1,by have := v.pos; have := v.total; omega⟩
  left_inv u := by rfl
  right_inv v := by have := v.pos; apply Parts.ext <;> dsimp <;> omega

def stepTwo {R : Type} [CommRing R] (m₂ m₁ : ℕ) (x y : R) : R :=
  (x^(2*m₂) - (x-y)^(2*m₂)) * y^(2*m₁) + (y-x)^(2*m₂) * x^(2*m₁)

/-- The nested polynomial x₁^(2*m₃) ◦ (x₂^(2*m₂) ◦ x₃^(2*m₁)).
    No intermediate projection and no binomial coefficients occur here. -/
def nested112 (u : Parts M) : Form3 :=
  (X 0^(2*u.c) - (X 0-X 1)^(2*u.c)) * stepTwo u.b u.a (X 1) (X 2) +
  ((X 1-X 0)^(2*u.c) - (X 1-X 2)^(2*u.c)) * stepTwo u.b u.a (X 0) (X 2) +
  (X 2-X 1)^(2*u.c) * stepTwo u.b u.a (X 0) (X 1)

def exponents (v : Parts M) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![2*v.a,2*v.b,2*v.c]

def brown112 (M : ℕ) : Matrix (Parts M) (Parts M) ℚ := Matrix.of fun u v =>
  (nested112 u).coeff (exponents v)

theorem stepTwo_eval (j i : ℕ) (x y : ℂ) :
    stepTwo (j+1) (i+1) x y = two j i x y := by
  change (powE j x - powE j (x-y)) * powE i y + powE j (y-x) * powE i x = _
  rw [powE_swap j x y,two]
  ring

theorem nested_eval (u : Idx n) :
    asTri (nested112 (positiveIndex n u)) = row (mirror n u) := by
  funext x y z
  simp [asTri,nested112,positiveIndex,stepTwo]
  change (powE u.c x - powE u.c (x-y)) * stepTwo (u.b+1) (u.a+1) y z +
    (powE u.c (y-x) - powE u.c (y-z)) * stepTwo (u.b+1) (u.a+1) x z +
    powE u.c (z-y) * stepTwo (u.b+1) (u.a+1) x y = three u.c u.b u.a x y z
  rw [powE_swap _ x y,powE_swap _ y z,stepTwo_eval,stepTwo_eval,stepTwo_eval,three,insertOne]
  ring

theorem brown112_entry (u v : Idx n) :
    brown112 (n+3) (positiveIndex n u) (positiveIndex n v) =
      brownC n (mirror n u) v := by
  apply read_coeff (nested112 (positiveIndex n u)) (brownC n (mirror n u)) _ v
  rw [nested_eval]
  funext x y z
  exact projected_row _ _ _ _

theorem brown112_eq (n : ℕ) :
    (brown112 (n+3)).submatrix ((mirror n).trans (positiveIndex n)) (positiveIndex n) =
      brownC n := by
  ext u v
  exact brown112_entry (mirror n u) v

theorem brown112_rank (n : ℕ) : (brown112 (n+3)).rank = (brownC n).rank := by
  rw [← brown112_eq,Matrix.rank_submatrix]

theorem brown112_weight (M : ℕ) : (brown112 M).rank = (C₃ (2*M+3)).rank := by
  by_cases h : 3 ≤ M
  · obtain ⟨n,rfl⟩ : ∃ n, M = n+3 := ⟨M-3,by omega⟩
    rw [brown112_rank,show 2*(n+3)+3=2*n+9 by omega,C₃_rank]
  · have hi : IsEmpty (Parts M) := by
      constructor
      intro u
      have := u.pos
      have := u.total
      omega
    rw [C₃_empty _ (by omega)]
    exact Nat.eq_zero_of_le_zero ((brown112 M).rank_le_card_width.trans_eq Fintype.card_eq_zero)

end
end BrownThree

namespace BrownThree
noncomputable section
open PowerSeries

theorem brown112_series :
    X^3 * evenSeq (fun M => (brown112 M).rank) = rankSeries := by
  apply PowerSeries.ext
  intro N
  rw [rankSeries,coeff_mk,coeff_X_pow_mul',evenSeq_coeff]
  by_cases h : 3 ≤ N
  · rw [ite_eq_left h]
    by_cases e : (N-3)%2 = 0
    · rw [ite_eq_left e,brown112_weight,show 2*((N-3)/2)+3=N by omega]
    · rw [ite_eq_right e,C₃_empty N (by omega),Nat.cast_zero]
  · rw [ite_eq_right h,C₃_empty N (by omega),Nat.cast_zero]

end
end BrownThree

/-! ## 51  BrownDepth -/

/- Extract depth three from the two-variable generating function. The
   outer variable records depth, the coefficient ring will record weight. -/
namespace BrownThree
noncomputable section
open PowerSeries

section
variable {R : Type*} [CommRing R]

def depthDen (o s : R) : R⟦X⟧ := 1 - C o * X + C s * X^2

def depthInv (o s : R) : R⟦X⟧ := invOfUnit (depthDen o s) 1

theorem depthInv_eq (o s : R) : depthDen o s * depthInv o s = 1 := by
  apply mul_invOfUnit
  simp [depthDen]

theorem depth_three_coeff (o s : R) : coeff 3 (depthInv o s) = o^3 - 2*o*s := by
  let f := depthInv o s
  have h (k : ℕ) :
      coeff k f - o * (if 1 ≤ k then coeff (k-1) f else 0) +
        s * (if 2 ≤ k then coeff (k-2) f else 0) = if k=0 then 1 else 0 := by
    have t := congrArg (coeff k) (depthInv_eq o s)
    rw [depthDen,add_mul,sub_mul,one_mul,mul_assoc,mul_assoc,map_add,map_sub,coeff_C_mul,
      coeff_C_mul,coeff_one,coeff_X_pow_mul',← pow_one (X : R⟦X⟧),coeff_X_pow_mul'] at t
    exact t
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  norm_num at a b c d
  change coeff 3 f = o^3 - 2*o*s
  linear_combination (o^3 - 2*o*s) * a + (o^2-s) * b + o * c + d

end

theorem depth_den_inverse :
    (1 - C oddSeries * X + C cuspSeries * X^2) * depthInv oddSeries cuspSeries = 1 :=
  depthInv_eq _ _

end
end BrownThree

/-! ## 52  BrownCircle -/

/- Geometry of three points of the unit circle, up to independent signs.
   If x and y are closest modulo sign, x-y is short. It is also close to
   one of z or -z by the rank-two Gram determinant identity. -/
namespace BrownThree
noncomputable section

def corr (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

theorem corr_comm (x y : ℂ) : corr x y = corr y x := by unfold corr; ring
theorem corr_neg_left (x y : ℂ) : corr (-x) y = -corr x y := by
  simp only [corr,Complex.neg_re,Complex.neg_im]
  ring
theorem corr_neg_right (x y : ℂ) : corr x (-y) = -corr x y := by
  rw [corr_comm,corr_neg_left,corr_comm]
theorem corr_sub (x y z : ℂ) : corr (x-y) z = corr x z - corr y z := by
  simp only [corr,Complex.sub_re,Complex.sub_im]
  ring

theorem diff_sq (x y : ℂ) : ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*corr x y := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,corr]
  ring

private theorem gram (x y z : ℂ) :
    ‖x‖^2 * ‖y‖^2 * ‖z‖^2 + 2*corr x y*corr y z*corr x z =
      ‖z‖^2 * corr x y^2 + ‖x‖^2 * corr y z^2 + ‖y‖^2 * corr x z^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,corr]
  ring

private theorem dot_bounds {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : |b| ≤ a) (hc : |c| ≤ a) (hbc : b ≤ c)
    (hg : 1 + 2*a*b*c = a^2 + b^2 + c^2) :
    1 ≤ 2*a ∧ (1-a)*(1+2*a) ≤ c-b := by
  have bl := (abs_le.mp hb).1
  have bh := (abs_le.mp hb).2
  have cl := (abs_le.mp hc).1
  have ch := (abs_le.mp hc).2
  constructor
  · have t : -(a*a) ≤ b*c := by
      have b1 : |b*c| ≤ a*a := by
        rw [abs_mul]
        exact mul_le_mul hb hc (abs_nonneg _) ha
      exact (abs_le.mp b1).1
    have k : 0 ≤ (2*a-1)*(a+1)^2 := by
      nlinarith only [hg,mul_le_mul_of_nonneg_left t ha,
        mul_nonneg (sub_nonneg.mpr bh) (sub_nonneg.mpr bl),
        mul_nonneg (sub_nonneg.mpr ch) (sub_nonneg.mpr cl)]
    by_contra! h
    exact (not_lt_of_ge k) (mul_neg_of_neg_of_pos (by linarith) (by positivity))
  · have aux : 0 ≤ (a-c)*(a+b) :=
      mul_nonneg (sub_nonneg.mpr ch) (by linarith)
    have k : 0 ≤ (c-b-(1-a)*(1+2*a))*(c-b+1-a) := by
      nlinarith only [hg,mul_nonneg (sub_nonneg.mpr ha') aux]
    rcases ha'.eq_or_lt with e|e
    · subst a
      linarith
    · by_contra! h
      exact (not_lt_of_ge k) (mul_neg_of_neg_of_pos (by linarith) (by linarith))

def Short (x y z : ℂ) : Prop :=
  ‖x-y‖^2 ≤ 1 ∧ ‖x-y-z‖^2 ≤ (1-‖x-y‖^2)^2

theorem short_of_corr {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (ha : 0 ≤ corr x y) (hb : |corr y z| ≤ corr x y) (hc : |corr x z| ≤ corr x y)
    (hbc : corr y z ≤ corr x z) : Short x y z := by
  have h := gram x y z
  simp only [hx,hy,hz,one_pow,mul_one,one_mul] at h
  have s : ‖x-y‖^2 = 2-2*corr x y := by rw [diff_sq,hx,hy]; ring
  have ha' : corr x y ≤ 1 := by linarith [sq_nonneg ‖x-y‖]
  obtain ⟨m,n⟩ := dot_bounds ha ha' hb hc hbc h
  constructor
  · linarith
  · rw [diff_sq (x-y) z,corr_sub,hz,s]
    nlinarith only [n]

end
end BrownThree

/-! ## 53  BrownArrange -/

namespace BrownThree
noncomputable section
variable {f : Tri} {x y z : ℂ}

def Unit3 (x y z : ℂ) : Prop := ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1

private theorem set_third (hz' : ∀ a b c, f a b (-c) = f a b c)
    (h : Unit3 x y z) (ha : 0 ≤ corr x y)
    (hb : |corr y z| ≤ corr x y) (hc : |corr x z| ≤ corr x y) :
    ∃ X Y Z, Unit3 X Y Z ∧ Short X Y Z ∧ f X Y Z = f x y z := by
  rcases h with ⟨hx,hy,hz⟩
  rcases le_total (corr y z) (corr x z) with e|e
  · exact ⟨x,y,z,⟨hx,hy,hz⟩,short_of_corr hx hy hz ha hb hc e,rfl⟩
  · have hn : ‖-z‖ = 1 := by rw [norm_neg,hz]
    refine ⟨x,y,-z,⟨hx,hy,hn⟩,short_of_corr hx hy hn ha ?_ ?_ ?_,hz' x y z⟩
    · rwa [corr_neg_right,abs_neg]
    · rwa [corr_neg_right,abs_neg]
    · rwa [corr_neg_right,corr_neg_right,neg_le_neg_iff]

private theorem set_first (hx' : ∀ a b c, f (-a) b c = f a b c)
    (hz' : ∀ a b c, f a b (-c) = f a b c) (h : Unit3 x y z)
    (hb : |corr y z| ≤ |corr x y|) (hc : |corr z x| ≤ |corr x y|) :
    ∃ X Y Z, Unit3 X Y Z ∧ Short X Y Z ∧ f X Y Z = f x y z := by
  rw [corr_comm z x] at hc
  rcases le_total 0 (corr x y) with ha|ha
  · rw [abs_of_nonneg ha] at hb hc
    exact set_third hz' h ha hb hc
  · rw [abs_of_nonpos ha] at hb hc
    have hn : Unit3 (-x) y z := ⟨by rw [norm_neg,h.1], h.2⟩
    rw [← hx' x y z]
    apply set_third hz' hn
    · rw [corr_neg_left]
      exact neg_nonneg.mpr ha
    · rwa [corr_neg_left]
    · rwa [corr_neg_left,corr_neg_left,abs_neg]

/-- Cyclically permute and change signs without changing the value. -/
theorem arrange (hcyc : ∀ a b c, f a b c = f c a b)
    (hx' : ∀ a b c, f (-a) b c = f a b c)
    (hz' : ∀ a b c, f a b (-c) = f a b c) (h : Unit3 x y z) :
    ∃ X Y Z, Unit3 X Y Z ∧ Short X Y Z ∧ f X Y Z = f x y z := by
  rcases le_total |corr y z| |corr x y| with e|e
  · rcases le_total |corr z x| |corr x y| with a|a
    · exact set_first hx' hz' h e a
    · rw [hcyc x y z]
      exact set_first hx' hz' ⟨h.2.2,h.1,h.2.1⟩ a (e.trans a)
  · rcases le_total |corr z x| |corr y z| with a|a
    · rw [← hcyc y z x]
      exact set_first hx' hz' ⟨h.2.1,h.2.2,h.1⟩ a e
    · rw [hcyc x y z]
      exact set_first hx' hz' ⟨h.2.2,h.1,h.2.1⟩ (e.trans a) a

end
end BrownThree

/-! ## 54  BrownMaximum -/

/- A tensor has a factor x²y²z². Apply the one-variable maximum modulus
   principle three times to the polynomial that remains. -/
namespace BrownThree
noncomputable section
open Metric Finset
variable {n : ℕ}

private theorem disk {g : ℂ → ℂ} (hd : Differentiable ℂ g) {M : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖g z‖ ≤ M) (t : ℂ) (ht : ‖t‖ ≤ 1) : ‖g t‖ ≤ M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x := (0:ℂ)) (r := 1)) hd.diffContOnCl
  · rw [frontier_closedBall _ one_ne_zero]
    intro z hz
    exact hb z (by simpa only [mem_sphere,dist_zero_right] using hz)
  · exact subset_closure (by simpa only [mem_closedBall,dist_zero_right] using ht)

def strip (r : Coeff n) : Tri := fun x y z =>
  ∑ u : Idx n, (r u : ℂ) * (x^(2*u.a) * (y^(2*u.b)*z^(2*u.c)))

theorem encode_strip (r : Coeff n) (x y z : ℂ) :
    ‖encode n r x y z‖ = ‖x‖^2 * ‖y‖^2 * ‖z‖^2 * ‖strip r x y z‖ := by
  have eq : encode n r x y z = x^2 * y^2 * z^2 * strip r x y z := by
    rw [encode,combine_eval,strip,mul_sum]
    apply sum_congr rfl
    intro u _
    simp only [mon,powE,Nat.mul_add,mul_one,pow_add]
    ring
  simp only [eq,norm_mul,norm_pow]

private theorem strip_bound (r : Coeff n) {M : ℝ}
    (hm : ∀ x y z, Unit3 x y z → ‖strip r x y z‖ ≤ M)
    {x y z : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖strip r x y z‖ ≤ M := by
  refine disk (g := fun a => strip r a y z) (by unfold strip; fun_prop) ?_ x hx
  intro a ha
  refine disk (g := fun b => strip r a b z) (by unfold strip; fun_prop) ?_ y hy
  intro b hb
  refine disk (g := fun c => strip r a b c) (by unfold strip; fun_prop) ?_ z hz
  intro c hc
  exact hm a b c ⟨ha,hb,hc⟩

def Major (f : Tri) (M : ℝ) : Prop :=
  ∀ x y z : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖z‖ ≤ 1 →
    ‖f x y z‖ ≤ ‖x‖^2 * ‖y‖^2 * ‖z‖^2 * M

theorem encode_peak (r : Coeff n) :
    ∃ x y z, Unit3 x y z ∧ Major (encode n r) ‖encode n r x y z‖ := by
  let K := sphere (0:ℂ) 1
  let F : ℂ × ℂ × ℂ → ℝ := fun t => ‖strip r t.1 t.2.1 t.2.2‖
  have hf : Continuous F := by unfold F strip; fun_prop
  have hc : IsCompact K := isCompact_sphere _ _
  have he : (K ×ˢ K ×ˢ K).Nonempty :=
    ⟨(1,1,1),by simp [K]⟩
  obtain ⟨⟨x,y,z⟩,hx,hm⟩ := (hc.prod (hc.prod hc)).exists_isMaxOn he hf.continuousOn
  have hu : Unit3 x y z := by
    simpa only [K,Set.mem_prod,mem_sphere,dist_zero_right,Unit3] using hx
  refine ⟨x,y,z,hu,?_⟩
  intro a b c ha hb hcz
  rw [encode_strip,encode_strip r x y z,hu.1,hu.2.1,hu.2.2]
  simp only [one_pow,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine strip_bound r ?_ ha hb hcz
  intro u v w hw
  apply hm (a := (u,v,w))
  simpa only [K,Set.mem_prod,mem_sphere,dist_zero_right,Unit3] using hw

theorem encode_poly3 (r : Coeff n) : Poly3 (encode n r) := by
  intro x y z hx hy hz
  suffices ∀ s : Finset (Idx n), Poly (fun a =>
      ∑ u ∈ s, (r u : ℂ) * mon u (x a) (y a) (z a)) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Poly.cn 0
  | @insert u s h ih =>
    simp only [sum_insert h]
    exact ((Poly.cn _).mul ((hx.pow _).mul ((hy.pow _).mul (hz.pow _)))).add ih

theorem encode_zero_of_major {r : Coeff n} (h : Major (encode n r) 0) : r = 0 := by
  apply encode_inj
  rw [map_zero]
  funext x y z
  have hf : Poly (fun d => encode n r (d 0) (d 1) (d 2)) :=
    encode_poly3 r _ _ _ (Poly.var 0) (Poly.var 1) (Poly.var 2)
  refine hf.unit_ext ?_ ![x,y,z,0]
  intro d hd
  have t := h (d 0) (d 1) (d 2) (hd 0).le (hd 1).le (hd 2).le
  rw [mul_zero,norm_le_zero_iff] at t
  exact t

end
end BrownThree

/-! ## 55  BrownContract -/

/- At a maximum, one period expansion gives 1 ≤ 2s. A second expansion
   gives 1 ≤ 2(1+s)(1-s)² ≤ 3/4. Here s = ‖x-y‖². -/
namespace BrownThree
noncomputable section
variable {f : Tri} {n : ℕ}

def PeriodStep (f : Tri) : Prop :=
  ∀ x y z, f x y z = f (x-y) y z + f x (x-y) z

private theorem collapse {M s t : ℝ} (hM : 0 ≤ M) (hs : s ≤ 1)
    (ht : t ≤ (1-s)^2) (h1 : M ≤ s*M+s*M)
    (h2 : M ≤ t*s*M+t*M+(t*M+s*t*M)) : M = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne hM (Ne.symm hn)
  have a : 1 ≤ 2*s := (mul_le_mul_iff_of_pos_right hp).mp (by linarith)
  have b : 1 ≤ 2*(1+s)*t :=
    (mul_le_mul_iff_of_pos_right hp).mp (by linarith)
  have c : 2*(1+s)*t ≤ 2*(1-s)*(1-s^2) := by
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+s by linarith)]
  have d := mul_le_mul_of_nonneg_right (show 1-s^2 ≤ 3/4 by nlinarith)
    (show 0 ≤ 2*(1-s) by linarith)
  linarith

theorem short_peak {x y z : ℂ} (cyc : ∀ a b c, f a b c = f c a b)
    (step : PeriodStep f) (h : Unit3 x y z) (hd : Short x y z)
    (hm : Major f ‖f x y z‖) : ‖f x y z‖ = 0 := by
  obtain ⟨hx,hy,hz⟩ := h
  let u := x-y
  have s : ‖u‖^2 ≤ 1 := hd.1
  have hu : ‖u‖ ≤ 1 := le_of_sq_le_sq (by simpa using s) zero_le_one
  have hv : ‖u-z‖ ≤ 1 := by
    have h2 : ‖u-z‖^2 ≤ (1-‖u‖^2)^2 := hd.2
    have hl := le_of_sq_le_sq h2 (sub_nonneg.mpr s)
    linarith [sq_nonneg ‖u‖]
  have hv' : ‖z-u‖ ≤ 1 := by rwa [norm_sub_rev]
  have t : ‖f x y z‖ ≤ ‖f u y z‖ + ‖f x u z‖ :=
    (congrArg norm (step x y z)).le.trans (norm_add_le _ _)
  apply collapse (norm_nonneg _) s hd.2
  · have a := hm u y z hu hy.le hz.le
    have b := hm x u z hx.le hu hz.le
    simp only [hx,hy,hz,one_pow,one_mul,mul_one] at a b
    exact t.trans (add_le_add a b)
  · have a := hm (z-u) u y hv' hu hy.le
    have b := hm z (z-u) y hz.le hv' hy.le
    have c := hm (u-z) z x hv hz.le hx.le
    have d := hm u (u-z) x hu hv hx.le
    simp only [hx,hy,hz,norm_sub_rev z u,one_pow,one_mul,mul_one] at a b c d
    rw [cyc u y z,← cyc u z x,step z u y,step u z x] at t
    exact t.trans (add_le_add ((norm_add_le _ _).trans (add_le_add a b))
      ((norm_add_le _ _).trans (add_le_add c d)))

theorem periodic_tensor_zero (r : Coeff n)
    (cyc : ∀ a b c, encode n r a b c = encode n r c a b)
    (step : PeriodStep (encode n r)) : r = 0 := by
  have hx : ∀ a b c, encode n r (-a) b c = encode n r a b c := by
    intro a b c
    simp only [encode,combine_eval,mon,powE_neg]
  have hz : ∀ a b c, encode n r a b (-c) = encode n r a b c := by
    intro a b c
    simp only [encode,combine_eval,mon,powE_neg]
  obtain ⟨x,y,z,h,hm⟩ := encode_peak r
  obtain ⟨a,b,c,hu,hd,he⟩ := arrange cyc hx hz h
  rw [← he] at hm
  have e := short_peak cyc step hu hd hm
  rw [e] at hm
  exact encode_zero_of_major hm

end
end BrownThree

/-! ## 56  BrownInjection -/

/- A fixed tensor for the cyclic shift satisfies the period step in every
   pair. The estimate on the unit polydisk excludes a nonzero tensor. -/
namespace BrownThree
noncomputable section
variable {n : ℕ}

theorem fixed_step {p : vp n} (h : bracket n p = 0) : PeriodStep (encode n p.val) := by
  intro x y z
  have a : encode n p.val (-y) (x-y) z = -encode n p.val (x-y) y z := by
    simpa only [encode,combine_eval,mon,powE_neg] using fixed_swap h (x-y) y z
  have b : encode n p.val (y-x) (-x) z = -encode n p.val x (x-y) z := by
    rw [show y-x= -(x-y) by ring]
    simpa only [encode,combine_eval,mon,powE_neg] using fixed_swap h x (x-y) z
  have t := fixed_norm h x y z
  rw [a,b] at t
  linear_combination t

theorem fixed_zero {p : vp n} (h : bracket n p = 0) : p = 0 := by
  apply Subtype.ext
  exact periodic_tensor_zero p.val (fixed_cyclic h) (fixed_step h)

theorem bracket_injective (n : ℕ) : Function.Injective (bracket n) := by
  intro p q h
  exact sub_eq_zero.mp (fixed_zero (p := p-q) (by rw [map_sub,h,sub_self]))

end
end BrownThree

/-! ## 57  BrownComplete -/

/- No mathematical input hypotheses. The rank is over ℚ, and all weights
   2*n+9, n ≥ 0, are covered by a single theorem. -/
namespace BrownThree
noncomputable section
open LinearMap Module

theorem ordinary_results (n : ℕ) : OrdinaryResults n :=
  ordinary_of_injective (bracket_injective n)

theorem period_dimension (n : ℕ) : finrank ℚ (vp n) = countOS n :=
  (ordinary_results n).period_dimension

theorem bracket_exact (n : ℕ) : inner n = range (bracket n) :=
  (ordinary_results n).bracket_exact

theorem depth_three_kernel (n : ℕ) :
    ker (brownC n).vecMulLinear = vp n ⊔ pv n ∧ Disjoint (vp n) (pv n) :=
  brown_period_kernel (ordinary_results n)

theorem depth_three_rank (n : ℕ) :
    (brownC n).rank + 2 * countOS n = (n+2).choose 2 :=
  brown_formula (ordinary_results n)

theorem depth_three_rank_explicit (n : ℕ) :
    (brownC n).rank + 2 * (∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      if 2*b + 3*c + 3 ≤ n then 1 else 0) = (n+2).choose 2 :=
  depth_three_rank n

theorem depth_three_original (n : ℕ) :
    (C₃ (2*n+9)).rank + 2 * countOS n = (n+2).choose 2 := by
  rw [C₃_rank,depth_three_rank]

/-- Brown's matrix rank conjecture in depth three, as a power series
    for the literal odd-index matrix, including the empty weights. -/
theorem brown_conjecture_depth_three :
    rankSeries = oddSeries^3 - 2 * oddSeries * cuspSeries :=
  generating_of_ranks depth_three_rank

open PowerSeries in
theorem brown_conjecture_explicit :
    (PowerSeries.mk (fun N => ((C₃ N).rank : ℚ)) : ℚ⟦X⟧) =
      (X^3 * (1-X^2)⁻¹)^3 -
      2 * (X^3 * (1-X^2)⁻¹) * (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹) :=
  brown_conjecture_depth_three

/- Same identity when the entries are defined directly by coefficient
    extraction from the two Ihara insertions. -/
open PowerSeries in
theorem brown_ihara_coefficients :
    (PowerSeries.mk (fun N => ((coefficientMatrix N).rank : ℚ)) : ℚ⟦X⟧) =
      (X^3 * (1-X^2)⁻¹)^3 -
      2 * (X^3 * (1-X^2)⁻¹) * (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹) := by
  simp only [coefficientMatrix_eq]
  exact brown_conjecture_explicit

/-- Rank at the weight 2*(n+3)+3, for the actual nested coefficient matrix (11.2). -/
theorem brown112_rank_explicit (n : ℕ) :
    (brown112 (n+3)).rank + 2 * (∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
      if 2*b + 3*c + 3 ≤ n then 1 else 0) = (n+2).choose 2 := by
  rw [brown112_rank]
  exact depth_three_rank_explicit n

open PowerSeries in
/-- The weight series computed directly from (11.2) is the coefficient
    of depth three in 1/(1 - O(t)y + S(t)y²). The outer X stands for y. -/
theorem brown112_depth_three :
    X^3 * evenSeq (fun M => (brown112 M).rank) =
      coeff 3 (invOfUnit (1 - C (X^3 * (1-X^2)⁻¹ : ℚ⟦X⟧) * X +
        C (X^12 * (1-X^4)⁻¹ * (1-X^6)⁻¹ : ℚ⟦X⟧) * X^2) 1) := by
  rw [brown112_series]
  exact brown_conjecture_depth_three.trans (depth_three_coeff oddSeries cuspSeries).symm

end
end BrownThree

/-! ## 58  BrownAudit -/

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
