module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard F. Bartels, "Generalized Loewy
   length of Cohen-Macaulay local and graded rings", arXiv:2308.14932v3,
   https://arxiv.org/abs/2308.14932, DOI: https://doi.org/10.1016/j.jalgebra.2024.05.003.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.NumberTheory.NumericalSemigroup.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import PaperLib.RingTheory.GradedAlgebra.Noetherian
import PaperLib.RingTheory.UnimodularRow.MonomialSubalgebra
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Generalized Loewy Length and Generalized Graded Length of Graded Algebras

This module formalizes Section 4 of Richard F. Bartels, *Generalized Loewy length of
Cohen-Macaulay local and graded rings* (`arXiv:2308.14932v3`), under standard Lean axioms on
canonical graded-algebra, bivariate polynomial quotient, and numerical semigroup subalgebra
carriers:

1. **Connected positively-graded algebras and degree-cutoff ideals**: `IsConnectedGraded`, tail
   ideals $\mathfrak{m}_n = \bigoplus_{i \ge n} R_i$ (`gradedTailIdeal`), homogeneous systems of
   parameters (`IsHomogeneousSOP`, `exists_isHomogeneousSOP`), $\mathbf{ggl}(R)$ (`gradedGgl`), and
   $\mathrm{g}\ell\ell(R)$ (`gradedGll`).
2. **Standard-graded plane curve hypersurfaces**: $\mathrm{g}\ell\ell(k[x, y]/(f)) = t + e - 1$ for
   any nonzero homogeneous $f$ of degree $e \ge 1$ and homogeneous witness $z$ of degree $t$
   (`gradedGll_quotient_form_eq`, `exists_isGradedGllWitness_quotient_form`).
3. **Generator-degree comparison bounds**: $a \cdot \mathrm{g}\ell\ell(R) - (a - 1)^2 \le
   \mathbf{ggl}(R) \le b \cdot \mathrm{g}\ell\ell(R) - b + 1$ (`gradedGgl_bounds_of_adjoin`), and
   equality when $a = b = 1$ (`gradedGgl_eq_gradedGll_of_standard`).
4. **Numerical semigroup rings $k[H] \subseteq k[t]$ and graded reductions**:
   $\mathbf{ggl}(k[H]) = C + a_1$ (`gradedGgl_semigroupRing_eq`,
   `gradedGgl_semigroupRing_closure_eq`), $\mathbf{ggl}(k[t^a, t^b]) = ba - b + 1$
   (`gradedGgl_twoGenSemigroupRing_eq`), characterization of $\mathbf{ggl}$ witnesses
   (`span_eq_span_minGen_of_isGradedGglWitness`, `exists_span_eq_pow_of_isGradedGglWitness_twoGen`),
   and graded reductions (`IsGradedReduction`, `isGradedReduction_semigroupRing_minGen`).

## Main declarations

- `IsConnectedGraded`, `gradedTailIdeal`, `IsHomogeneousSOP`, `exists_isHomogeneousSOP`.
- `IsGradedGglWitnessAt`, `gradedGgl`, `IsGradedGglWitness`, `IsGradedGllWitnessAt`, `gradedGll`,
  `IsGradedGllWitness`, `one_le_gradedGgl`, `one_le_gradedGll`, `gradedGll_le_gradedGgl`.
- `formHomogeneousIdeal`, `formQuotientGrading`, `gradedGll_quotient_form_eq`,
  `exists_isGradedGllWitness_quotient_form`.
- `gradedGgl_bounds_of_adjoin`, `gradedGgl_eq_gradedGll_of_standard`.
- `semigroupSubalgebra`, `SemigroupRing`, `semigroupGrading`, `semigroupMonomial`,
  `gradedGgl_semigroupRing_eq`, `gradedGgl_semigroupRing_closure_eq`,
  `gradedGgl_twoGenSemigroupRing_eq`, `span_eq_span_minGen_of_isGradedGglWitness`,
  `exists_span_eq_pow_of_isGradedGglWitness_twoGen`, `IsGradedReduction`,
  `isGradedReduction_semigroupRing_minGen`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 246–321):
Definition 4.1, Proposition 4.2, Proposition 4.3, Proposition 4.4, Corollary 4.5, Proposition 4.6,
and Definition 4.7.
-/

@[expose] public section

namespace Papers.arxiv_2308_14932

/-! ### 1. Connected Graded Algebras, Tail Ideals, Homogeneous SOPs, `gradedGgl`, and `gradedGll` -/

section ConnectedAndTail
open HomogeneousIdeal hiding pow_zero pow_succ eq_top_iff

section Semiring
variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]

/-- Connectedness of an `ℕ`-graded `k`-algebra `(R, 𝒜)`: `𝒜 0` lies in the scalar subalgebra. -/
def IsConnectedGraded (𝒜 : ℕ → Submodule k R) : Prop := ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k R)
/-- Unfolding lemma for `IsConnectedGraded`. -/
theorem isConnectedGraded_def (𝒜 : ℕ → Submodule k R) :
    IsConnectedGraded 𝒜 ↔ ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k R) := Iff.rfl
/-- `IsConnectedGraded 𝒜` holds iff `𝒜 0` equals `LinearMap.range (Algebra.linearMap k R)`. -/
@[simp, grind =]
theorem isConnectedGraded_iff_gradeZero_eq_range (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] :
    IsConnectedGraded 𝒜 ↔ 𝒜 0 = LinearMap.range (Algebra.linearMap k R) := by
  refine ⟨fun h ↦ le_antisymm (fun x hx ↦ ?_) ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp (h x hx); exact ⟨c, rfl⟩
  · rintro _ ⟨c, rfl⟩; exact SetLike.algebraMap_mem_graded 𝒜 c
  · rw [h] at hx; obtain ⟨c, rfl⟩ := hx; exact Algebra.mem_bot.mpr ⟨c, rfl⟩
/-- In a connected `ℕ`-graded `k`-algebra, `𝒜 0 = LinearMap.range (Algebra.linearMap k R)`. -/
theorem IsConnectedGraded.gradeZero_eq_range {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜]
    (h : IsConnectedGraded 𝒜) : 𝒜 0 = LinearMap.range (Algebra.linearMap k R) :=
  (isConnectedGraded_iff_gradeZero_eq_range 𝒜).mp h
/-- The `n`-th degree-cutoff tail ideal `𝔪_n = ⨁_{i ≥ n} R_i` spanned by pieces of degree `≥ n`. -/
def gradedTailIdeal (𝒜 : ℕ → Submodule k R) (n : ℕ) : Ideal R := Ideal.span (⋃ i ≥ n, (𝒜 i : Set R))
/-- Unfolding lemma for `gradedTailIdeal`. -/
theorem gradedTailIdeal_def (𝒜 : ℕ → Submodule k R) (n : ℕ) :
    gradedTailIdeal 𝒜 n = Ideal.span (⋃ i ≥ n, (𝒜 i : Set R)) := by rfl
/-- A homogeneous element of degree `i ≥ n` lies in `gradedTailIdeal 𝒜 n`. -/
theorem mem_gradedTailIdeal_of_mem (𝒜 : ℕ → Submodule k R) {i n : ℕ} (hin : n ≤ i) {x : R} (hx : x ∈
    𝒜 i) : x ∈ gradedTailIdeal 𝒜 n := Ideal.subset_span (Set.mem_iUnion₂.mpr ⟨i, hin, hx⟩)
/-- Membership in `gradedTailIdeal 𝒜 n` iff all homogeneous projections below degree `n` vanish. -/
@[simp, grind =]
theorem mem_gradedTailIdeal_iff (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] {n : ℕ} {x : R} :
    x ∈ gradedTailIdeal 𝒜 n ↔ ∀ i < n, GradedAlgebra.proj 𝒜 i x = 0 := by
  classical
  refine ⟨fun hx ↦ ?_, fun h0 ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy i hi; simp only [Set.mem_iUnion, SetLike.mem_coe] at hy; obtain ⟨j, _, hyj⟩ := hy
      rw [GradedAlgebra.proj_apply]; exact DirectSum.decompose_of_mem_ne 𝒜 hyj (by omega)
    · intro _ _; exact map_zero _
    · intro _ _ _ _ hy hz i hi; rw [map_add, hy i hi, hz i hi, add_zero]
    · intro r y _ hy i hi
      rw [smul_eq_mul, ← DirectSum.sum_support_decompose 𝒜 r, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← DirectSum.sum_support_decompose 𝒜 y, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbn : b < n
      · have hyb : (DirectSum.decompose 𝒜 y b : R) = 0 := by
          simpa only [GradedAlgebra.proj_apply] using hy b hbn
        rw [hyb, mul_zero, map_zero]
      · rw [GradedAlgebra.proj_apply]; exact DirectSum.decompose_of_mem_ne 𝒜
          (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)) (by omega)
  · rw [← DirectSum.sum_support_decompose 𝒜 x]; refine Ideal.sum_mem _ fun i _ ↦ ?_
    by_cases hin : i < n
    · have hxi : (DirectSum.decompose 𝒜 x i : R) = 0 := by
        simpa only [GradedAlgebra.proj_apply] using h0 i hin
      rw [hxi]; exact Ideal.zero_mem _
    · exact mem_gradedTailIdeal_of_mem 𝒜 (Nat.le_of_not_lt hin) (SetLike.coe_mem _)
/-- At cutoff `0`, `gradedTailIdeal 𝒜 0 = ⊤`. -/
@[simp, grind =] theorem gradedTailIdeal_zero (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] :
    gradedTailIdeal 𝒜 0 = ⊤ := by ext x; simp [mem_gradedTailIdeal_iff]
/-- At cutoff `1`, `gradedTailIdeal 𝒜 1` equals the irrelevant ideal. -/
@[simp, grind =] theorem gradedTailIdeal_one (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] :
    gradedTailIdeal 𝒜 1 = 𝒜₊.toIdeal := by
  ext x; rw [mem_gradedTailIdeal_iff, mem_iff, mem_irrelevant_iff]
  refine ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · simpa only [GradedRing.proj_apply, GradedAlgebra.proj_apply] using h 0 Nat.one_pos
  · obtain rfl : i = 0 := by omega
    simpa only [GradedAlgebra.proj_apply, GradedRing.proj_apply] using h
/-- The filtration `gradedTailIdeal 𝒜` is antitone. -/
theorem gradedTailIdeal_anti (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] {m n : ℕ} (hmn : m ≤ n) :
    gradedTailIdeal 𝒜 n ≤ gradedTailIdeal 𝒜 m := fun _ hx ↦
  (mem_gradedTailIdeal_iff 𝒜).mpr fun i hi ↦ (mem_gradedTailIdeal_iff 𝒜).mp hx i (by omega)

end Semiring
/-- In a nontrivial connected `ℕ`-graded algebra over a field `k`, the irrelevant ideal is maximal.
-/
theorem IsConnectedGraded.isMaximal_irrelevant {k R : Type*} [Field k] [CommRing R] [Nontrivial R]
    [Algebra k R] {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜] (h : IsConnectedGraded 𝒜) :
    𝒜₊.toIdeal.IsMaximal := TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 h
/-- Every proper homogeneous ideal in a connected `ℕ`-graded `k`-algebra lies in the irrelevant
ideal. -/
theorem IsConnectedGraded.le_irrelevant_of_isHomogeneous_of_ne_top {k R : Type*} [Field k]
    [CommRing R] [Algebra k R] {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜]
    (hconn : IsConnectedGraded 𝒜) {J : Ideal R} (hJ : J.IsHomogeneous 𝒜) (hne : J ≠ ⊤) :
    J ≤ 𝒜₊.toIdeal := by
  intro x hx; rw [mem_iff, mem_irrelevant_iff, GradedRing.proj_apply]
  have hx0_mem : (DirectSum.decompose 𝒜 x 0 : R) ∈ J := hJ 0 hx
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn _ (DirectSum.decompose 𝒜 x 0).2)
  rw [← hc] at hx0_mem ⊢
  by_cases hc0 : c = 0
  · rw [hc0, map_zero]
  · exact (hne (J.eq_top_of_isUnit_mem hx0_mem ((IsUnit.mk0 c hc0).map (algebraMap k R)))).elim
/-- Every degree-cutoff tail ideal `gradedTailIdeal 𝒜 n` is homogeneous. -/
theorem isHomogeneous_gradedTailIdeal {k R : Type*} [CommSemiring k] [CommSemiring R]
    [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (n : ℕ) :
    (gradedTailIdeal 𝒜 n).IsHomogeneous 𝒜 := by
  refine Ideal.homogeneous_span 𝒜 _ fun x hx ↦ ?_
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hx; rcases hx with ⟨i, _, hxi⟩; exact ⟨i, hxi⟩
/-- Multiplying two tail ideals shifts the degree cutoff additively. -/
theorem gradedTailIdeal_mul_le {k R : Type*} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (m n : ℕ) :
    gradedTailIdeal 𝒜 m * gradedTailIdeal 𝒜 n ≤ gradedTailIdeal 𝒜 (m + n) := by
  rw [gradedTailIdeal_def, gradedTailIdeal_def, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩; simp only [Set.mem_iUnion, SetLike.mem_coe] at hx hy
  rcases hx with ⟨i, hi, hxi⟩; rcases hy with ⟨j, hj, hyj⟩
  exact mem_gradedTailIdeal_of_mem 𝒜 (Nat.add_le_add hi hj) (SetLike.GradedMul.mul_mem hxi hyj)
/-- Every `n`-th power of the irrelevant ideal is contained in `gradedTailIdeal 𝒜 n`. -/
theorem irrelevant_pow_le_gradedTailIdeal {k R : Type*} [CommSemiring k] [CommSemiring R]
    [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (n : ℕ) :
    𝒜₊.toIdeal ^ n ≤ gradedTailIdeal 𝒜 n := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top, gradedTailIdeal_zero]
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih (gradedTailIdeal_one 𝒜).symm.le).trans (gradedTailIdeal_mul_le 𝒜 n 1)

end ConnectedAndTail

section HomogeneousSOP
open HomogeneousIdeal hiding pow_zero pow_succ eq_top_iff
open TauCeti.GradedAlgebra

/-- `zs : List R` is a homogeneous system of parameters of `(R, 𝒜)`. -/
def IsHomogeneousSOP {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (zs : List R) : Prop :=
  IsNoetherianRing R ∧ (∀ z ∈ zs, z ∈ 𝒜₊.toIdeal ∧ SetLike.IsHomogeneousElem 𝒜 z) ∧
    (Ideal.ofList zs).radical = 𝒜₊.toIdeal ∧ (zs.length : WithBot ℕ∞) = ringKrullDim R
/-- Unfolding lemma for `IsHomogeneousSOP`. -/
theorem isHomogeneousSOP_def {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R] (𝒜 : ℕ →
    Submodule k R) [GradedAlgebra 𝒜] (zs : List R) : IsHomogeneousSOP 𝒜 zs ↔ IsNoetherianRing R ∧ (∀
    z ∈ zs, z ∈ 𝒜₊.toIdeal ∧ SetLike.IsHomogeneousElem 𝒜 z) ∧ (Ideal.ofList zs).radical = 𝒜₊.toIdeal
    ∧ (zs.length : WithBot ℕ∞) = ringKrullDim R := Iff.rfl
private theorem finiteType_of_isNoetherian_of_connected {k R : Type*} [Field k] [CommRing R]
    [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] [IsNoetherianRing R]
    (hconn : IsConnectedGraded 𝒜) : Algebra.FiniteType k R := by
  have hft0 := ((GradedRing.isNoetherianRing_iff_gradeZero_and_finiteType 𝒜).mp inferInstance).2
  have hsurj0 : Function.Surjective (algebraMap k (𝒜 0)) := fun x ↦ by
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn x.1 x.2); exact ⟨c, Subtype.ext hc⟩
  exact Algebra.FiniteType.trans (Algebra.FiniteType.of_surjective (Algebra.ofId k (𝒜 0)) hsurj0)
    hft0
private theorem inf_ideal_isHomogeneous {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] {s : Finset (Ideal R)}
    (hs : ∀ p ∈ s, p.IsHomogeneous 𝒜) : (s.inf id).IsHomogeneous 𝒜 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.IsHomogeneous.top]
  | insert p s _ ih =>
    rw [Finset.inf_insert]; exact (hs p (Finset.mem_insert_self p s)).inf
      (ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
private theorem exists_mem_of_inf_le_isPrime {R : Type*} [CommRing R] {s : Finset (Ideal R)}
    {P : Ideal R} (hP : P.IsPrime) (hle : s.inf id ≤ P) : ∃ q ∈ s, q ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, top_le_iff] at hle; exact (hP.ne_top hle).elim
  | insert q s _ ih =>
    rw [Finset.inf_insert] at hle
    exact (hP.inf_le.mp hle).elim (fun h ↦ ⟨q, Finset.mem_insert_self q s, h⟩)
      (fun h ↦ let ⟨q', hq's, hq'P⟩ := ih h; ⟨q', Finset.mem_insert_of_mem hq's, hq'P⟩)
private theorem exists_mem_grade_pos_notMem_finset {k R : Type*} [CommSemiring k] [CommRing R]
    [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (s : Finset (Ideal R))
    (hprime : ∀ p ∈ s, p.IsPrime) (hhom : ∀ p ∈ s, p.IsHomogeneous 𝒜)
    (hle_irr : ∀ p ∈ s, p ≤ 𝒜₊.toIdeal) (hnot_le : ∀ p ∈ s, ¬ 𝒜₊.toIdeal ≤ p)
    (hinc : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → p = q) :
    ∃ D : ℕ, 1 ≤ D ∧ ∃ z ∈ 𝒜 D, ∀ p ∈ s, z ∉ p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, 0, Submodule.zero_mem _, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
  | insert p₀ s hp₀s ih =>
    have hp₀_mem := Finset.mem_insert_self p₀ s; have hp₀_prime := hprime p₀ hp₀_mem
    by_cases hs_empty : s = ∅
    · subst hs_empty
      have hex : ∃ E ≥ 1, ∃ v ∈ 𝒜 E, v ∉ p₀ := by
        by_contra! hall; apply hnot_le p₀ hp₀_mem
        rw [← gradedTailIdeal_one 𝒜, gradedTailIdeal_def, Ideal.span_le]
        rintro v hv; simp only [Set.mem_iUnion, SetLike.mem_coe] at hv
        rcases hv with ⟨E, hE, hvE⟩; exact hall E hE v hvE
      rcases hex with ⟨E, hE, v, hvE, hvp₀⟩
      exact ⟨E, hE, v, hvE, fun p hp ↦ by simpa [Finset.mem_singleton.mp hp] using hvp₀⟩
    · obtain ⟨p₁, hp₁s⟩ := Finset.nonempty_iff_ne_empty.mpr hs_empty
      obtain ⟨D, hD, u, huD, hu_avoid⟩ := ih (fun p hp ↦ hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp ↦ hhom p (Finset.mem_insert_of_mem hp)) (fun p hp ↦ hle_irr p
        (Finset.mem_insert_of_mem hp)) (fun p hp ↦ hnot_le p (Finset.mem_insert_of_mem hp)) (fun p
        hp q hq ↦ hinc p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
      by_cases hup₀ : u ∈ p₀
      · let J : Ideal R := s.inf id
        have hJ_hom := inf_ideal_isHomogeneous 𝒜 fun p hp ↦ hhom p (Finset.mem_insert_of_mem hp)
        have hJ_not_le : ¬ J ≤ p₀ := fun hle ↦ by
          obtain ⟨q, hqs, hqp₀⟩ := exists_mem_of_inf_le_isPrime hp₀_prime hle
          exact hp₀s (hinc q (Finset.mem_insert_of_mem hqs) p₀ hp₀_mem hqp₀ ▸ hqs)
        obtain ⟨w, hwJ, hwp₀⟩ : ∃ w ∈ J, w ∉ p₀ := by by_contra! hall; exact hJ_not_le hall
        obtain ⟨E, hv_notMem⟩ : ∃ E : ℕ, (DirectSum.decompose 𝒜 w E : R) ∉ p₀ := by
          by_contra! hall; rw [← DirectSum.sum_support_decompose 𝒜 w] at hwp₀
          exact hwp₀ (p₀.sum_mem fun E _ ↦ hall E)
        let v : R := DirectSum.decompose 𝒜 w E; have hvE : v ∈ 𝒜 E := SetLike.coe_mem _
        have hvs : ∀ p ∈ s, v ∈ p := fun p hps ↦ (Finset.inf_le hps : J ≤ p) (hJ_hom E hwJ)
        have hv_irr := hle_irr p₁ (Finset.mem_insert_of_mem hp₁s) (hvs p₁ hp₁s)
        have hE_pos : 1 ≤ E := by
          rcases Nat.eq_zero_or_pos E with rfl | hpos
          · exfalso; have h0 := (mem_irrelevant_iff 𝒜 v).mp hv_irr
            rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hvE] at h0
            change v ∉ p₀ at hv_notMem; exact hv_notMem (h0 ▸ p₀.zero_mem)
          · exact hpos
        have huE_deg : u ^ E ∈ 𝒜 (E * D) := by
          simpa only [smul_eq_mul] using SetLike.pow_mem_graded E huD
        have hvD_deg : v ^ D ∈ 𝒜 (E * D) := by
          simpa only [smul_eq_mul, mul_comm D E] using SetLike.pow_mem_graded D hvE
        refine ⟨E * D, Nat.mul_le_mul hE_pos hD, u ^ E + v ^ D,
          Submodule.add_mem _ huE_deg hvD_deg, fun p hp ↦ ?_⟩
        rcases Finset.mem_insert.mp hp with rfl | hps
        · intro hmem
          have hvD_p := (add_sub_cancel_left (u ^ E) (v ^ D)) ▸
            p.sub_mem hmem (p.pow_mem_of_mem hup₀ E (by omega))
          exact hv_notMem (hp₀_prime.mem_of_pow_mem D hvD_p)
        · intro hmem
          have huE_p := (add_sub_cancel_right (u ^ E) (v ^ D)) ▸
            p.sub_mem hmem (p.pow_mem_of_mem (hvs p hps) D (by omega))
          exact hu_avoid p hps ((hprime p (Finset.mem_insert_of_mem hps)).mem_of_pow_mem E huE_p)
      · exact ⟨D, hD, u, huD, fun p hp ↦
          (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ hup₀) (hu_avoid p)⟩
private theorem lift_sop_of_quotient {k R : Type*} [Field k] [CommRing R] [Nontrivial R]
    [Algebra k R] {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜] [IsNoetherianRing R]
    (hconn : IsConnectedGraded 𝒜) {D d : ℕ} (hD : 1 ≤ D) {z : R} (hzD : z ∈ 𝒜 D)
    {𝒜_Q : ℕ → Submodule k (R ⧸ Ideal.span {z})} [GradedAlgebra 𝒜_Q]
    (hQ_eq : 𝒜_Q = quotientPiece 𝒜 (Ideal.span {z}))
    (hd : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞))
    (hdim_Q : ringKrullDim (R ⧸ Ideal.span {z}) = (d : WithBot ℕ∞))
    {ws_bar : List (R ⧸ Ideal.span {z})} (hws : IsHomogeneousSOP 𝒜_Q ws_bar) :
    ∃ zs : List R, IsHomogeneousSOP 𝒜 zs := by
  classical
  obtain ⟨_, hws_hom, hws_rad, hws_len⟩ := hws
  have h𝔪_max := hconn.isMaximal_irrelevant; have hz_irr := mem_irrelevant_of_mem 𝒜 hD hzD
  have hlift : ∀ wb ∈ ws_bar, ∃ w : R, w ∈ 𝒜₊.toIdeal ∧ SetLike.IsHomogeneousElem 𝒜 w ∧
      Ideal.Quotient.mk (Ideal.span {z}) w = wb := fun wb hwb ↦ by
    obtain ⟨hwb_irr, ⟨deg_w, hwb_deg⟩⟩ := hws_hom wb hwb
    rcases Nat.eq_zero_or_pos deg_w with rfl | hpos
    · have h0 := (mem_irrelevant_iff 𝒜_Q wb).mp hwb_irr
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜_Q hwb_deg] at h0
      exact ⟨0, Submodule.zero_mem _, ⟨1, Submodule.zero_mem _⟩, by simp [h0]⟩
    · rw [hQ_eq] at hwb_deg
      obtain ⟨w, hw_deg, rfl⟩ := (mem_quotientPiece_iff 𝒜 (Ideal.span {z})).mp hwb_deg
      exact ⟨w, mem_irrelevant_of_mem 𝒜 hpos hw_deg, ⟨deg_w, hw_deg⟩, rfl⟩
  choose! liftFn hlift_irr hlift_hom hlift_mk using hlift
  let ws : List R := ws_bar.map liftFn
  have hws_map : ws.map (Ideal.Quotient.mk (Ideal.span {z})) = ws_bar := by
    rw [List.map_map, Function.comp_def]; exact (List.map_congr_left hlift_mk).trans (by simp)
  refine ⟨z :: ws, inferInstance, ?_, ?_, ?_⟩
  · intro w hw; rcases List.mem_cons.mp hw with rfl | hws_mem
    · exact ⟨hz_irr, ⟨D, hzD⟩⟩
    · obtain ⟨wb, hwb, rfl⟩ := List.mem_map.mp hws_mem; exact ⟨hlift_irr wb hwb, hlift_hom wb hwb⟩
  · refine le_antisymm ?_ ?_
    · refine h𝔪_max.isPrime.isRadical.radical_le_iff.mpr ?_
      rw [Ideal.ofList_cons]; refine sup_le (Ideal.span_singleton_le_iff_mem _ |>.mpr hz_irr) ?_
      rw [Ideal.ofList, Ideal.span_le]; intro w hw
      obtain ⟨wb, hwb, rfl⟩ := List.mem_map.mp hw; exact hlift_irr wb hwb
    · intro x hx
      have hx_irr_Q : Ideal.Quotient.mk (Ideal.span {z}) x ∈ 𝒜_Q₊.toIdeal := by
        rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum]; refine Ideal.sum_mem _ fun i hi ↦ ?_
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · exact (DFinsupp.mem_support_iff.mp hi (Subtype.ext hx)).elim
        · refine mem_irrelevant_of_mem 𝒜_Q hi_pos ?_
          rw [hQ_eq]; exact mk_mem_quotientPiece 𝒜 (Ideal.span {z}) (SetLike.coe_mem _)
      obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (hws_rad ▸ hx_irr_Q)
      have hmap_span : Ideal.ofList ws_bar =
          (Ideal.ofList ws).map (Ideal.Quotient.mk (Ideal.span {z})) := by
        rw [← hws_map, Ideal.ofList, Ideal.ofList, Ideal.map_span]; congr 1; ext y; simp
      rw [← map_pow, hmap_span] at hm; have hcomap := Ideal.mem_comap.mpr hm
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm] at hcomap
      exact Ideal.mem_radical_iff.mpr ⟨m, by rwa [Ideal.ofList_cons]⟩
  · simp only [List.length_cons, ws, List.length_map, Nat.cast_add, Nat.cast_one]
    rw [hws_len, hdim_Q, hd]; norm_cast
/-- Every nontrivial Noetherian connected `ℕ`-graded `k`-algebra over a field `k` admits a
homogeneous system of parameters. -/
theorem exists_isHomogeneousSOP {k R : Type*} [Field k] [CommRing R] [Nontrivial R]
    [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] [IsNoetherianRing R]
    (hconn : IsConnectedGraded 𝒜) : ∃ zs : List R, IsHomogeneousSOP 𝒜 zs := by
  have hft := finiteType_of_isNoetherian_of_connected 𝒜 hconn
  have hfin_dim := TauCeti.finiteRingKrullDim_of_finiteType k R
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
    obtain ⟨hne_bot, hne_top⟩ := finiteRingKrullDim_iff_ne_bot_and_top.mp hfin_dim
    generalize ringKrullDim R = x at hne_bot hne_top
    cases x with
    | bot => exact (hne_bot rfl).elim
    | coe m =>
      cases m using ENat.recTopCoe with
      | top => exact (hne_top rfl).elim
      | coe d => exact ⟨d, rfl⟩
  induction d generalizing R with
  | zero =>
    refine ⟨[], inferInstance, by simp, ?_, by simpa using hd.symm⟩
    have h𝔪_max := hconn.isMaximal_irrelevant; rw [Ideal.ofList_nil]
    refine le_antisymm (h𝔪_max.isPrime.isRadical.radical_le_iff.mpr bot_le) ?_
    rw [Ideal.radical_eq_sInf]; refine le_sInf fun P ⟨_, _⟩ ↦ ?_
    obtain ⟨q, hq_min, hqP⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ P)
    have hq_hom := (Ideal.IsHomogeneous.bot 𝒜).isHomogeneous_of_mem_minimalPrimes hq_min
    rcases eq_or_lt_of_le
        (hconn.le_irrelevant_of_isHomogeneous_of_ne_top hq_hom hq_min.isPrime.ne_top) with rfl | hlt
    · exact hqP
    · exfalso
      let ser : LTSeries (PrimeSpectrum R) :=
        RelSeries.cons (RelSeries.singleton _ ⟨_, h𝔪_max.isPrime⟩) ⟨q, hq_min.isPrime⟩ hlt
      have hlen : (1 : WithBot ℕ∞) ≤ ringKrullDim R := Order.LTSeries.length_le_krullDim ser
      rw [hd] at hlen; norm_cast at hlen
  | succ d ih =>
    have h𝔪_max := hconn.isMaximal_irrelevant
    have hmin_hom : ∀ p ∈ minimalPrimes R, p.IsHomogeneous 𝒜 := fun p hp ↦
      (Ideal.IsHomogeneous.bot 𝒜).isHomogeneous_of_mem_minimalPrimes hp
    have hmin_le : ∀ p ∈ minimalPrimes R, p ≤ 𝒜₊.toIdeal := fun p hp ↦
      hconn.le_irrelevant_of_isHomogeneous_of_ne_top (hmin_hom p hp) hp.isPrime.ne_top
    have hmin_not_ge : ∀ p ∈ minimalPrimes R, ¬ 𝒜₊.toIdeal ≤ p := fun p hp hmp ↦ by
      have hp_eq := le_antisymm (hmin_le p hp) hmp
      have hsub : Subsingleton (PrimeSpectrum R) := ⟨fun P₁ P₂ ↦ by
        have heq : ∀ Q : PrimeSpectrum R, Q.asIdeal = p := fun Q ↦ by
          obtain ⟨q, hq_min, hqQ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Q.asIdeal)
          have hq_p : q = p := le_antisymm (hp_eq ▸ hmin_le q hq_min)
            (hp.2 ⟨hq_min.isPrime, bot_le⟩ (hp_eq ▸ hmin_le q hq_min))
          exact (h𝔪_max.eq_of_le Q.2.ne_top (hp_eq ▸ hq_p ▸ hqQ)).symm.trans hp_eq.symm
        exact PrimeSpectrum.ext ((heq P₁).trans (heq P₂).symm)⟩
      have hdim0 : ringKrullDim R ≤ (0 : WithBot ℕ∞) := iSup_le fun l ↦ by
        have hlen0 : l.length = 0 := by
          by_contra hne0
          have h01 : (0 : Fin (l.length + 1)) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
          exact (l.strictMono h01).ne (Subsingleton.elim _ _)
        simp [hlen0]
      rw [hd] at hdim0; norm_cast at hdim0
    have hfin_min := minimalPrimes.finite_of_isNoetherianRing R
    obtain ⟨D, hD, z, hzD, hz_avoid⟩ := exists_mem_grade_pos_notMem_finset 𝒜 hfin_min.toFinset (fun
      p hp ↦ (hfin_min.mem_toFinset.mp hp).isPrime) (fun p hp ↦ hmin_hom p (hfin_min.mem_toFinset.mp
      hp)) (fun p hp ↦ hmin_le p (hfin_min.mem_toFinset.mp hp)) (fun p hp ↦ hmin_not_ge p
      (hfin_min.mem_toFinset.mp hp)) (fun p hp q hq hpq ↦ le_antisymm hpq ((hfin_min.mem_toFinset.mp
      hq).2 ⟨(hfin_min.mem_toFinset.mp hp).isPrime, bot_le⟩ hpq))
    have hz_avoid_min : ∀ p ∈ minimalPrimes R, z ∉ p := fun p hp ↦
      hz_avoid p (hfin_min.mem_toFinset.mpr hp)
    have hz_irr := mem_irrelevant_of_mem 𝒜 hD hzD
    let J : HomogeneousIdeal 𝒜 := ⟨Ideal.span {z}, Ideal.isHomogeneous_span_singleton 𝒜 ⟨D, hzD⟩⟩
    have hJ_le_𝔪 : J.toIdeal ≤ 𝒜₊.toIdeal := Ideal.span_singleton_le_iff_mem _ |>.mpr hz_irr
    have : Nontrivial (R ⧸ J.toIdeal) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top h𝔪_max.ne_top hJ_le_𝔪)
    have hdim_quot_le : ringKrullDim (R ⧸ J.toIdeal) ≤ (d : WithBot ℕ∞) := iSup_le fun l ↦ by
      let l₁ := l.map (PrimeSpectrum.comap (Ideal.Quotient.mk J.toIdeal))
        (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
      have hz_head : z ∈ l₁.head.asIdeal := by
        change Ideal.Quotient.mk J.toIdeal z ∈ l.head.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self z)]
        exact l.head.asIdeal.zero_mem
      obtain ⟨m_min, hm_min, hm_le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ l₁.head.asIdeal)
      have hlt : (⟨m_min, hm_min.isPrime⟩ : PrimeSpectrum R) < l₁.head :=
        lt_of_le_of_ne hm_le fun heq ↦ by
          have heq' : m_min = l₁.head.asIdeal := congr_arg PrimeSpectrum.asIdeal heq
          exact hz_avoid_min m_min hm_min (heq' ▸ hz_head)
      let l' := l₁.cons ⟨m_min, hm_min.isPrime⟩ hlt
      have hlen_le : (l'.length : WithBot ℕ∞) ≤ ringKrullDim R :=
        Order.LTSeries.length_le_krullDim l'
      rw [show l'.length = l.length + 1 by simp [l', l₁], hd] at hlen_le
      have hnat : l.length + 1 ≤ d + 1 := by exact_mod_cast WithBot.coe_le_coe.mp hlen_le
      exact_mod_cast Nat.le_of_succ_le_succ hnat
    have hdim_quot_ge : (d : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J.toIdeal) := by
      obtain ⟨l, hl⟩ : ∃ l : LTSeries (PrimeSpectrum R), d + 1 ≤ l.length := by
        by_contra! hlt
        have hle : ringKrullDim R ≤ (d : WithBot ℕ∞) := iSup_le fun l ↦ by
          have := hlt l; exact_mod_cast (by omega : l.length ≤ d)
        rw [hd] at hle; have hbad : d + 1 ≤ d := by exact_mod_cast WithBot.coe_le_coe.mp hle
        omega
      obtain ⟨p, hp_min, hp_head⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ l.head.asIdeal)
      have : p.IsPrime := hp_min.isPrime
      have : IsDomain (R ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr hp_min.isPrime
      have : Algebra.FiniteType k (R ⧸ p) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective
      have hdim_p : ringKrullDim (R ⧸ p) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
        refine le_antisymm (hd ▸ Order.krullDim_le_of_strictMono _
          (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)) ?_
        let l_zero : LTSeries (PrimeSpectrum.zeroLocus (p : Set R)) :=
          RelSeries.mk l.length (fun i ↦ ⟨l i, (PrimeSpectrum.mem_zeroLocus _ _).mpr
            (SetLike.coe_subset_coe.mpr (hp_head.trans (l.head_le i)))⟩) (fun i ↦ l.step i)
        exact (show ((d + 1 : ℕ) : WithBot ℕ∞) ≤ l_zero.length by exact_mod_cast hl).trans
          ((Order.LTSeries.length_le_krullDim l_zero).trans (ringKrullDim_quotient p).symm.le)
      let 𝔪_bar : Ideal (R ⧸ p) := 𝒜₊.toIdeal.map (Ideal.Quotient.mk p)
      have : 𝔪_bar.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
        Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hmin_le p hp_min)
      have hht_𝔪 : 𝔪_bar.height = ((d + 1 : ℕ) : ℕ∞) := by
        have h := TauCeti.height_eq_ringKrullDim_of_isMaximal k 𝔪_bar
        rw [hdim_p] at h; exact WithBot.coe_inj.mp h
      let z_bar : R ⧸ p := Ideal.Quotient.mk p z
      have hz_bar_ne : z_bar ≠ 0 := Ideal.Quotient.eq_zero_iff_mem.not.mpr (hz_avoid_min p hp_min)
      have hz_bar_mem : z_bar ∈ 𝔪_bar := Ideal.mem_map_of_mem _ hz_irr
      have hd_le_ht : (d : ℕ∞) ≤ (𝔪_bar.map (Ideal.Quotient.mk (Ideal.span {z_bar}))).height := by
        have hstep := Ideal.height_map_quotientMk_span_singleton_add_one
          (mem_nonZeroDivisors_of_ne_zero hz_bar_ne) 𝔪_bar hz_bar_mem
        rw [hht_𝔪, Nat.cast_add, Nat.cast_one] at hstep
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hstep.ge
      have hmax_quot : (𝔪_bar.map (Ideal.Quotient.mk (Ideal.span {z_bar}))).IsMaximal :=
        Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
          (by simpa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem] using hz_bar_mem)
      have hle1 : (d : WithBot ℕ∞) ≤ ringKrullDim ((R ⧸ p) ⧸ Ideal.span {z_bar}) :=
        (WithBot.coe_le_coe.mpr hd_le_ht).trans
          (Ideal.height_le_ringKrullDim_of_ne_top hmax_quot.ne_top)
      have hspan : Ideal.span {z_bar} = J.toIdeal.map (Ideal.Quotient.mk p) := by
        change Ideal.span {Ideal.Quotient.mk p z} = (Ideal.span {z}).map (Ideal.Quotient.mk p)
        rw [Ideal.map_span, Set.image_singleton]
      have hequiv := (Ideal.quotEquivOfEq hspan).trans (DoubleQuot.quotQuotEquivQuotSup p J.toIdeal)
      have hle2 : ringKrullDim (R ⧸ (p ⊔ J.toIdeal)) ≤ ringKrullDim (R ⧸ J.toIdeal) :=
        Order.krullDim_le_of_strictMono _
          (RingHom.strictMono_comap_of_surjective (Ideal.Quotient.factor_surjective le_sup_right))
      exact hle1.trans ((ringKrullDim_eq_of_ringEquiv hequiv).le.trans hle2)
    let instGA := gradedAlgebraQuotientPiece 𝒜 J.toIdeal J.isHomogeneous
    have hconn_J : IsConnectedGraded (quotientPiece 𝒜 J.toIdeal) := fun y hy ↦ by
      obtain ⟨x, hx0, rfl⟩ := (mem_quotientPiece_iff 𝒜 J.toIdeal).mp hy
      obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp (hconn x hx0); exact Algebra.mem_bot.mpr ⟨c, rfl⟩
    have hft_J := Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J.toIdeal)
      Ideal.Quotient.mk_surjective
    have hdim_Q := le_antisymm hdim_quot_le hdim_quot_ge
    obtain ⟨ws_bar, hws⟩ := @ih (R ⧸ J.toIdeal) _ _ _ (quotientPiece 𝒜 J.toIdeal) instGA _
      hconn_J hft_J (TauCeti.finiteRingKrullDim_of_finiteType k (R ⧸ J.toIdeal)) hdim_Q
    exact @lift_sop_of_quotient k R _ _ _ _ 𝒜 _ _ hconn D d hD z hzD
      (quotientPiece 𝒜 (Ideal.span {z})) instGA rfl hd hdim_Q ws_bar hws

end HomogeneousSOP

section GradedGglAndGll
open HomogeneousIdeal hiding pow_zero pow_succ eq_top_iff

section Defs
variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]

/-- `zs` witnesses `gradedGgl` at cutoff `n`. -/
def IsGradedGglWitnessAt (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (n : ℕ) (zs : List R) : Prop :=
  IsHomogeneousSOP 𝒜 zs ∧ gradedTailIdeal 𝒜 n ≤ Ideal.ofList zs
/-- Unfolding lemma for `IsGradedGglWitnessAt`. -/
theorem isGradedGglWitnessAt_def (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (n : ℕ) (zs : List R) :
    IsGradedGglWitnessAt 𝒜 n zs ↔ IsHomogeneousSOP 𝒜 zs ∧ gradedTailIdeal 𝒜 n ≤ Ideal.ofList zs :=
  Iff.rfl
/-- Generalized graded length `ggl(R)` of an `ℕ`-graded `k`-algebra. -/
noncomputable def gradedGgl (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∃ zs, IsGradedGglWitnessAt 𝒜 n zs}
/-- Unfolding lemma for `gradedGgl`. -/
theorem gradedGgl_def (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] :
    gradedGgl 𝒜 = sInf {n : ℕ | 1 ≤ n ∧ ∃ zs, IsGradedGglWitnessAt 𝒜 n zs} := by rfl
/-- `zs` is a witness to `gradedGgl 𝒜`. -/
def IsGradedGglWitness (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (zs : List R) : Prop :=
  IsGradedGglWitnessAt 𝒜 (gradedGgl 𝒜) zs
/-- Unfolding lemma for `IsGradedGglWitness`. -/
theorem isGradedGglWitness_def (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (zs : List R) :
    IsGradedGglWitness 𝒜 zs ↔ IsGradedGglWitnessAt 𝒜 (gradedGgl 𝒜) zs := Iff.rfl
/-- `zs` witnesses `gradedGll` at exponent `n`. -/
def IsGradedGllWitnessAt (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (n : ℕ) (zs : List R) : Prop :=
  IsHomogeneousSOP 𝒜 zs ∧ 𝒜₊.toIdeal ^ n ≤ Ideal.ofList zs
/-- Unfolding lemma for `IsGradedGllWitnessAt`. -/
theorem isGradedGllWitnessAt_def (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (n : ℕ) (zs : List R) :
    IsGradedGllWitnessAt 𝒜 n zs ↔ IsHomogeneousSOP 𝒜 zs ∧ 𝒜₊.toIdeal ^ n ≤ Ideal.ofList zs :=
  Iff.rfl
/-- Graded generalized Loewy length `gll(R)` of an `ℕ`-graded `k`-algebra. -/
noncomputable def gradedGll (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ ∃ zs, IsGradedGllWitnessAt 𝒜 n zs}
/-- Unfolding lemma for `gradedGll`. -/
theorem gradedGll_def (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] :
    gradedGll 𝒜 = sInf {n : ℕ | 1 ≤ n ∧ ∃ zs, IsGradedGllWitnessAt 𝒜 n zs} := by rfl
/-- `zs` is a witness to `gradedGll 𝒜`. -/
def IsGradedGllWitness (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (zs : List R) : Prop :=
  IsGradedGllWitnessAt 𝒜 (gradedGll 𝒜) zs
/-- Unfolding lemma for `IsGradedGllWitness`. -/
theorem isGradedGllWitness_def (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (zs : List R) :
    IsGradedGllWitness 𝒜 zs ↔ IsGradedGllWitnessAt 𝒜 (gradedGll 𝒜) zs := Iff.rfl
/-- Any witness at cutoff `n ≥ 1` bounds `gradedGgl 𝒜` from above. -/
theorem gradedGgl_le_of_isGradedGglWitnessAt {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜] {n : ℕ}
    {zs : List R} (hn : 1 ≤ n) (hw : IsGradedGglWitnessAt 𝒜 n zs) : gradedGgl 𝒜 ≤ n :=
  Nat.sInf_le ⟨hn, zs, hw⟩
/-- Any witness at exponent `n ≥ 1` bounds `gradedGll 𝒜` from above. -/
theorem gradedGll_le_of_isGradedGllWitnessAt {𝒜 : ℕ → Submodule k R} [GradedAlgebra 𝒜] {n : ℕ}
    {zs : List R} (hn : 1 ≤ n) (hw : IsGradedGllWitnessAt 𝒜 n zs) : gradedGll 𝒜 ≤ n :=
  Nat.sInf_le ⟨hn, zs, hw⟩

end Defs
private theorem gradedTailIdeal_le_irrelevant_pow_of_adjoin {k R ι : Type*} [CommSemiring k]
    [CommRing R] [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] [Finite ι]
    (x : ι → R) (deg : ι → ℕ) (hdeg_pos : ∀ i, 1 ≤ deg i) (hx_deg : ∀ i, x i ∈ 𝒜 (deg i))
    (hadj : Algebra.adjoin k (Set.range x) = ⊤) {b : ℕ} (hb : ∀ i, deg i ≤ b) (m : ℕ) :
    gradedTailIdeal 𝒜 (m * b + 1) ≤ 𝒜₊.toIdeal ^ (m + 1) := by
  classical
  cases nonempty_fintype ι
  let φ : MvPolynomial ι k →ₐ[k] R := MvPolynomial.aeval x
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, hadj]
  have hmon : ∀ (e : ι →₀ ℕ) (c : k),
      φ (MvPolynomial.monomial e c) ∈ 𝒜 (∑ i : ι, e i * deg i) ∧
        φ (MvPolynomial.monomial e c) ∈ 𝒜₊.toIdeal ^ (∑ i : ι, e i) := fun e c ↦ by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod_pow, map_prod]
    have hterm : ∀ i : ι, φ (MvPolynomial.X i ^ e i) ∈ 𝒜 (e i * deg i) ∧
        φ (MvPolynomial.X i ^ e i) ∈ 𝒜₊.toIdeal ^ e i := fun i ↦ by
      rw [map_pow, MvPolynomial.aeval_X]
      exact ⟨by simpa only [smul_eq_mul] using SetLike.pow_mem_graded (e i) (hx_deg i),
        Ideal.pow_mem_pow (mem_irrelevant_of_mem 𝒜 (hdeg_pos i) (hx_deg i)) _⟩
    have hprod : ∀ u : Finset ι,
        (∏ i ∈ u, φ (MvPolynomial.X i ^ e i)) ∈ 𝒜 (∑ i ∈ u, e i * deg i) ∧
          (∏ i ∈ u, φ (MvPolynomial.X i ^ e i)) ∈ 𝒜₊.toIdeal ^ (∑ i ∈ u, e i) := fun u ↦ by
      induction u using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.sum_empty, pow_zero, Ideal.one_eq_top]
        exact ⟨SetLike.GradedOne.one_mem, Submodule.mem_top⟩
      | insert i u hiu ih =>
        rw [Finset.prod_insert hiu, Finset.sum_insert hiu, Finset.sum_insert hiu, pow_add]
        exact ⟨SetLike.GradedMul.mul_mem (hterm i).1 ih.1, Ideal.mul_mem_mul (hterm i).2 ih.2⟩
    refine ⟨?_, Ideal.mul_mem_left _ _ (hprod Finset.univ).2⟩
    simpa only [zero_add] using
      SetLike.GradedMul.mul_mem (SetLike.algebraMap_mem_graded 𝒜 c) (hprod Finset.univ).1
  rw [gradedTailIdeal_def, Ideal.span_le]; rintro y hy
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hy
  obtain ⟨d, hd, hyd⟩ := hy; obtain ⟨P, rfl⟩ := hsurj y
  rw [← DirectSum.decompose_of_mem_same 𝒜 hyd, ← GradedAlgebra.proj_apply, P.as_sum, map_sum,
    map_sum]
  refine Ideal.sum_mem _ fun e _ ↦ ?_
  obtain ⟨he_deg, he_pow⟩ := hmon e (P.coeff e); rw [GradedAlgebra.proj_apply]
  by_cases hed : (∑ i : ι, e i * deg i) = d
  · rw [DirectSum.decompose_of_mem_same 𝒜 (hed ▸ he_deg)]
    have hsum_le : m * b + 1 ≤ (∑ i : ι, e i) * b := hd.trans ((hed.symm.le.trans (Finset.sum_le_sum
      fun i _ ↦ Nat.mul_le_mul_left (e i) (hb i))).trans (Finset.sum_mul Finset.univ e b).symm.le)
    have hm_lt : m + 1 ≤ ∑ i : ι, e i := by
      by_contra hlt; have := Nat.mul_le_mul_right b (by omega : ∑ i : ι, e i ≤ m); omega
    exact Ideal.pow_le_pow_right hm_lt he_pow
  · rw [DirectSum.decompose_of_mem_ne 𝒜 he_deg hed]; exact Submodule.zero_mem _

section Exists
variable {k R : Type*} [Field k] [CommRing R] [Nontrivial R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] [IsNoetherianRing R]
private theorem nonempty_gradedGll_set (hconn : IsConnectedGraded 𝒜) :
    {n : ℕ | 1 ≤ n ∧ ∃ zs, IsGradedGllWitnessAt 𝒜 n zs}.Nonempty := by
  obtain ⟨zs, hzs⟩ := exists_isHomogeneousSOP 𝒜 hconn
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hzs.2.2.1.ge (IsNoetherian.noetherian _)
  exact ⟨max m 1, le_max_right m 1, zs, hzs, (Ideal.pow_le_pow_right (le_max_left m 1)).trans hm⟩
private theorem nonempty_gradedGgl_set (hconn : IsConnectedGraded 𝒜) :
    {n : ℕ | 1 ≤ n ∧ ∃ zs, IsGradedGglWitnessAt 𝒜 n zs}.Nonempty := by
  classical
  obtain ⟨m, hm1, zs, hzs, hm_pow⟩ := nonempty_gradedGll_set 𝒜 hconn
  have : Algebra.FiniteType (𝒜 0) R :=
    ((GradedRing.isNoetherianRing_iff_gradeZero_and_finiteType 𝒜).mp inferInstance).2
  obtain ⟨s, hadj0, hs⟩ := TauCeti.GradedAlgebra.exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  choose deg hdeg_ne hdeg_mem using fun x : s ↦ hs x.1 x.2
  have hadj_k : Algebra.adjoin k (Set.range (Subtype.val : s → R)) = ⊤ := by
    rw [eq_top_iff]; rintro y -; have hy : y ∈ Algebra.adjoin (𝒜 0) (s : Set R) := hadj0 ▸ trivial
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨⟨x, hx⟩, rfl⟩
    | algebraMap r =>
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn r.1 r.2)
      change (r : R) ∈ _; rw [← hc]; exact Subalgebra.algebraMap_mem _ c
    | add _ _ _ _ hu hv => exact Subalgebra.add_mem _ hu hv
    | mul _ _ _ _ hu hv => exact Subalgebra.mul_mem _ hu hv
  let b : ℕ := max 1 (Finset.univ.sup deg)
  have hle : gradedTailIdeal 𝒜 ((m - 1) * b + 1) ≤ 𝒜₊.toIdeal ^ m := by
    have h := gradedTailIdeal_le_irrelevant_pow_of_adjoin 𝒜 (Subtype.val : s → R) deg
      (fun i ↦ Nat.pos_of_ne_zero (hdeg_ne i)) hdeg_mem hadj_k
      (fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right 1 _)) (m - 1)
    rwa [Nat.sub_add_cancel hm1] at h
  exact ⟨(m - 1) * b + 1, by omega, zs, hzs, hle.trans hm_pow⟩
/-- Over a nontrivial Noetherian connected `ℕ`-graded `k`-algebra, `1 ≤ gradedGll 𝒜`. -/
theorem one_le_gradedGll (hconn : IsConnectedGraded 𝒜) : 1 ≤ gradedGll 𝒜 :=
  (Nat.sInf_mem (nonempty_gradedGll_set 𝒜 hconn)).1
/-- Over a nontrivial Noetherian connected `ℕ`-graded `k`-algebra, `gradedGll 𝒜` admits a witness.
-/
theorem exists_isGradedGllWitness (hconn : IsConnectedGraded 𝒜) : ∃ zs : List R, IsGradedGllWitness
    𝒜 zs := (Nat.sInf_mem (nonempty_gradedGll_set 𝒜 hconn)).2
/-- Over a nontrivial Noetherian connected `ℕ`-graded `k`-algebra, `1 ≤ gradedGgl 𝒜`. -/
theorem one_le_gradedGgl (hconn : IsConnectedGraded 𝒜) : 1 ≤ gradedGgl 𝒜 :=
  (Nat.sInf_mem (nonempty_gradedGgl_set 𝒜 hconn)).1
/-- Over a nontrivial Noetherian connected `ℕ`-graded `k`-algebra, `gradedGgl 𝒜` admits a witness.
-/
theorem exists_isGradedGglWitness (hconn : IsConnectedGraded 𝒜) : ∃ zs : List R, IsGradedGglWitness
    𝒜 zs := (Nat.sInf_mem (nonempty_gradedGgl_set 𝒜 hconn)).2
/-- Over a nontrivial Noetherian connected `ℕ`-graded `k`-algebra, `gradedGll 𝒜 ≤ gradedGgl 𝒜`. -/
theorem gradedGll_le_gradedGgl (hconn : IsConnectedGraded 𝒜) : gradedGll 𝒜 ≤ gradedGgl 𝒜 := by
  obtain ⟨zs, hzs, htail⟩ := exists_isGradedGglWitness 𝒜 hconn
  exact gradedGll_le_of_isGradedGllWitnessAt (one_le_gradedGgl 𝒜 hconn)
    ⟨hzs, (irrelevant_pow_le_gradedTailIdeal 𝒜 (gradedGgl 𝒜)).trans htail⟩

end Exists
end GradedGglAndGll

/-! ### 2. Standard-Graded Plane Curve Hypersurfaces (`gradedGll_quotient_form_eq`) -/

section PlaneCurveHypersurface
open MvPolynomial TauCeti.GradedAlgebra RingTheory.Sequence
open HomogeneousIdeal hiding pow_zero pow_succ eq_top_iff
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type*} [Field k]

/-- Bundled homogeneous principal ideal `(f)` of `k[X₀, X₁]` generated by a form `f` of degree `e`.
-/
noncomputable def formHomogeneousIdeal {f : MvPolynomial (Fin 2) k} {e : ℕ}
    (hf : f.IsHomogeneous e) : HomogeneousIdeal (homogeneousSubmodule (Fin 2) k) where
  toSubmodule := Ideal.span {f}
  is_homogeneous' := by
    exact Ideal.isHomogeneous_span_singleton _ ⟨e, (mem_homogeneousSubmodule e f).mpr hf⟩
/-- Unfolding lemma for `formHomogeneousIdeal`. -/
theorem formHomogeneousIdeal_def {f : MvPolynomial (Fin 2) k} {e : ℕ} (hf : f.IsHomogeneous e) :
    (formHomogeneousIdeal hf).toIdeal = Ideal.span {f} := by rfl
/-- Canonical standard `ℕ`-grading on `k[X₀, X₁] ⧸ Ideal.span {f}` for homogeneous `f`. -/
noncomputable def formQuotientGrading {f : MvPolynomial (Fin 2) k} {e : ℕ}
    (_hf : f.IsHomogeneous e) : ℕ → Submodule k (MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) :=
  quotientPiece (homogeneousSubmodule (Fin 2) k) (Ideal.span {f})
/-- Unfolding lemma for `formQuotientGrading`. -/
theorem formQuotientGrading_def {f : MvPolynomial (Fin 2) k} {e : ℕ} (hf : f.IsHomogeneous e) :
    formQuotientGrading hf = quotientPiece (homogeneousSubmodule (Fin 2) k) (Ideal.span {f}) := by
  rfl
/-- Membership characterization for `formQuotientGrading hf`. -/
@[simp, grind =] theorem mem_formQuotientGrading_iff {f : MvPolynomial (Fin 2) k} {e n : ℕ} (hf :
    f.IsHomogeneous e) {x : MvPolynomial (Fin 2) k ⧸ Ideal.span {f}} : x ∈ formQuotientGrading hf n
    ↔ ∃ p : MvPolynomial (Fin 2) k, p.IsHomogeneous n ∧ Ideal.Quotient.mk (Ideal.span {f}) p = x :=
    mem_quotientPiece_iff _ _
/-- `GradedAlgebra` instance on `k[X₀, X₁] ⧸ Ideal.span {f}` for homogeneous `f`. -/
noncomputable instance instGradedAlgebraFormQuotientGrading {f : MvPolynomial (Fin 2) k} {e : ℕ}
    (hf : f.IsHomogeneous e) : GradedAlgebra (formQuotientGrading hf) :=
  gradedAlgebraQuotientPiece (homogeneousSubmodule (Fin 2) k) (Ideal.span {f})
    (by exact (formHomogeneousIdeal hf).isHomogeneous)
private theorem isConnectedGraded_formQuotientGrading {f : MvPolynomial (Fin 2) k} {e : ℕ}
    (hf : f.IsHomogeneous e) : IsConnectedGraded (formQuotientGrading hf) := by
  intro y hy; obtain ⟨p, hp0, rfl⟩ := (mem_formQuotientGrading_iff hf).mp hy
  have hpC : p = C (p.coeff 0) := by
    by_cases hp_ne : p = 0
    · simp [hp_ne]
    · exact totalDegree_eq_zero_iff_eq_C.mp (hp0.totalDegree hp_ne)
  rw [hpC]; exact Algebra.mem_bot.mpr ⟨p.coeff 0, rfl⟩
private theorem mem_ker_constantCoeff_of_pos {f : MvPolynomial (Fin 2) k} {e : ℕ}
    (hf : f.IsHomogeneous e) (he : 1 ≤ e) : f ∈ RingHom.ker (constantCoeff (R := k)) := by
  rw [RingHom.mem_ker, constantCoeff_eq]
  by_cases h0 : (0 : Fin 2 →₀ ℕ) ∈ f.support
  · have hdeg := hf (mem_support_iff.mp h0); simp at hdeg; omega
  · exact notMem_support_iff.mp h0
private theorem nontrivial_quotient_of_isHomogeneous_pos {f : MvPolynomial (Fin 2) k} {e : ℕ}
    (hf : f.IsHomogeneous e) (he : 1 ≤ e) :
    Nontrivial (MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
  have h1 : (1 : MvPolynomial (Fin 2) k) ∈ RingHom.ker constantCoeff :=
    (Ideal.span_singleton_le_iff_mem _ |>.mpr (mem_ker_constantCoeff_of_pos hf he))
      (htop ▸ Submodule.mem_top)
  simp at h1
private theorem isRelPrime_X0_X1 : IsRelPrime (X 0 : MvPolynomial (Fin 2) k) (X 1) := by
  intro d ⟨u, hu⟩ ⟨v, hv⟩
  have hd_ne : d ≠ 0 := fun h0 ↦ X_ne_zero (R := k) 0 (hu.trans (by rw [h0, zero_mul]))
  have hu_ne : u ≠ 0 := fun h0 ↦ X_ne_zero (R := k) 0 (hu.trans (by rw [h0, mul_zero]))
  have hdeg : 1 = d.totalDegree + u.totalDegree := by
    rw [← totalDegree_X (R := k) (0 : Fin 2), hu, totalDegree_mul_of_isDomain hd_ne hu_ne]
  rcases Nat.eq_zero_or_pos d.totalDegree with hd0_deg | _
  · have hdC := totalDegree_eq_zero_iff_eq_C.mp hd0_deg
    exact hdC ▸ (IsUnit.mk0 _ fun hc0 ↦ hd_ne (by rw [hdC, hc0, map_zero])).map C
  · exfalso
    have huC := totalDegree_eq_zero_iff_eq_C.mp (by omega : u.totalDegree = 0)
    have huc_ne : u.coeff 0 ≠ 0 := fun hc0 ↦ hu_ne (by rw [huC, hc0, map_zero])
    have hev := congr_arg (aeval (![0, 1] : Fin 2 → k)) hv
    have hev0 := congr_arg (aeval (![0, 1] : Fin 2 → k)) hu
    rw [aeval_X, Matrix.cons_val_zero, map_mul, huC, aeval_C] at hev0
    rw [aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul,
      (mul_eq_zero.mp hev0.symm).resolve_right huc_ne, zero_mul] at hev
    exact one_ne_zero hev
/-- For a nonzero homogeneous polynomial `f ∈ k[X₀, X₁]` of degree `e ≥ 1` and any homogeneous
witness `z` of degree `t` to `gradedGll` on `R = k[X₀, X₁] ⧸ (f)`, `gradedGll = t + e - 1`. -/
theorem gradedGll_quotient_form_eq {f : MvPolynomial (Fin 2) k} {e : ℕ}
    (hf_hom : f.IsHomogeneous e) (hf_ne : f ≠ 0) (he : 1 ≤ e)
    {z : MvPolynomial (Fin 2) k ⧸ Ideal.span {f}} {t : ℕ}
    (hz_wit : IsGradedGllWitness (formQuotientGrading hf_hom) [z])
    (hz_deg : z ∈ formQuotientGrading hf_hom t) :
    gradedGll (formQuotientGrading hf_hom) = t + e - 1 := by
  let P := MvPolynomial (Fin 2) k; let 𝒜_P := homogeneousSubmodule (Fin 2) k
  let 𝒜 := formQuotientGrading hf_hom
  have : Nontrivial (P ⧸ Ideal.span {f}) := nontrivial_quotient_of_isHomogeneous_pos hf_hom he
  have hconn : IsConnectedGraded 𝒜 := isConnectedGraded_formQuotientGrading hf_hom
  obtain ⟨hsop, hpow_le⟩ := hz_wit; have hz_irr : z ∈ 𝒜₊.toIdeal := (hsop.2.1 z (by simp)).1
  obtain ⟨Z, hZ_hom, hZ_mk⟩ := (mem_formQuotientGrading_iff hf_hom).mp hz_deg
  have hx_irr : ∀ i : Fin 2, Ideal.Quotient.mk (Ideal.span {f}) (X i) ∈ 𝒜₊.toIdeal := fun i ↦
    mem_irrelevant_of_mem 𝒜 Nat.one_pos
      ((mem_formQuotientGrading_iff hf_hom).mpr ⟨X i, isHomogeneous_X k i, rfl⟩)
  have hx_pow_mem : ∀ i : Fin 2, ∃ m : ℕ, (X i : P) ^ m ∈ Ideal.span {f} ⊔ Ideal.span {Z} :=
    fun i ↦ by
      obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp (hsop.2.2.1 ▸ hx_irr i)
      rw [Ideal.ofList_singleton, ← hZ_mk, ← map_pow] at hm
      have hm_map : Ideal.Quotient.mk (Ideal.span {f}) ((X i) ^ m) ∈
          (Ideal.span {Z}).map (Ideal.Quotient.mk (Ideal.span {f})) := by
        rwa [Ideal.map_span, Set.image_singleton]
      have hcomap := Ideal.mem_comap.mpr hm_map
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm] at hcomap
      exact ⟨m, hcomap⟩
  obtain ⟨m₀, hm₀⟩ := hx_pow_mem 0; obtain ⟨m₁, hm₁⟩ := hx_pow_mem 1
  have hrel_fZ : IsRelPrime f Z := fun d hdf hdZ ↦ by
    have hle_d : Ideal.span {f} ⊔ Ideal.span {Z} ≤ Ideal.span {d} :=
      sup_le (Ideal.span_singleton_le_iff_mem _ |>.mpr (Ideal.mem_span_singleton.mpr hdf))
        (Ideal.span_singleton_le_iff_mem _ |>.mpr (Ideal.mem_span_singleton.mpr hdZ))
    exact isRelPrime_X0_X1.pow (Ideal.mem_span_singleton.mp (hle_d hm₀))
      (Ideal.mem_span_singleton.mp (hle_d hm₁))
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have hZ_in_f : Z ∈ Ideal.span {f} := by rw [← Ideal.Quotient.eq_zero_iff_mem, hZ_mk, hz0]
    exact not_subsingleton (P ⧸ Ideal.span {f}) (Ideal.Quotient.subsingleton_iff.mpr
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self f)
        (hrel_fZ dvd_rfl (Ideal.mem_span_singleton.mp hZ_in_f))))
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exfalso; have h0 := (mem_irrelevant_iff 𝒜 z).mp hz_irr
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hz_deg] at h0; exact hz_ne h0
    · exact hpos
  let seqF : Fin 2 → P := ![f, Z]; let seqDeg : Fin 2 → ℕ := ![e, t]
  have hseq_ideal : Ideal.ofList (List.ofFn seqF) = Ideal.span {f} ⊔ Ideal.span {Z} := by
    rw [show List.ofFn seqF = [f, Z] by simp [seqF], Ideal.ofList_cons, Ideal.ofList_singleton]
  have hseq_reg : IsWeaklyRegular P (List.ofFn seqF) := by
    rw [show List.ofFn seqF = [f] ++ [Z] by simp [seqF], isWeaklyRegular_append_iff,
      isWeaklyRegular_singleton_iff, isWeaklyRegular_singleton_iff, Ideal.ofList_singleton,
      Ideal.smul_eq_mul, Ideal.mul_top]
    refine ⟨fun _ _ h ↦ mul_left_cancel₀ hf_ne h, ?_⟩
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]; intro q hq
    exact Ideal.mem_span_singleton.mpr
      (hrel_fZ.dvd_of_dvd_mul_left (Ideal.mem_span_singleton.mp hq))
  have hseq_hom : ∀ i : Fin 2, (seqF i).IsHomogeneous (seqDeg i) := fun i ↦ by
    fin_cases i <;> [exact hf_hom; exact hZ_hom]
  have hseq_pos : ∀ i : Fin 2, 1 ≤ seqDeg i := fun i ↦ by fin_cases i <;> [exact he; exact ht]
  have htail_le : gradedTailIdeal 𝒜 (t + e - 1) ≤ Ideal.ofList [z] := by
    rw [gradedTailIdeal_def, Ideal.span_le]; rintro y hy
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hy; obtain ⟨m, hm, hym⟩ := hy
    obtain ⟨q, hq_hom, rfl⟩ := (mem_formQuotientGrading_iff hf_hom).mp hym
    have hbot : quotientPiece 𝒜_P (Ideal.ofList (List.ofFn seqF)) m = ⊥ := by
      apply Submodule.finrank_eq_zero.mp; rw [← hilbertFun_eq_finrank_quotientPiece]
      exact hilbertFun_completeIntersection_artinian_eq_zero hseq_reg hseq_hom hseq_pos
        (by simp [seqDeg, Fin.sum_univ_two]; omega)
    have hq_mem : q ∈ Ideal.span {f} ⊔ Ideal.span {Z} :=
      hseq_ideal ▸ (quotientPiece_eq_bot_iff 𝒜_P _).mp hbot q hq_hom
    rw [Submodule.mem_sup] at hq_mem; obtain ⟨u_f, hu_f, v_Z, hv_Z, rfl⟩ := hq_mem
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu_f, zero_add, Ideal.ofList_singleton]
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv_Z
    rw [map_mul, hZ_mk]; exact Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk _ w, rfl⟩
  refine le_antisymm (gradedGll_le_of_isGradedGllWitnessAt (by omega)
    ⟨hsop, (irrelevant_pow_le_gradedTailIdeal 𝒜 (t + e - 1)).trans htail_le⟩) ?_
  by_cases hsum2 : t + e ≤ 2
  · rw [show t + e - 1 = 1 by omega]; exact one_le_gradedGll 𝒜 hconn
  · by_contra hlt
    let m : ℕ := t + e - 2
    have hm_pow_le : 𝒜₊.toIdeal ^ m ≤ Ideal.ofList [z] :=
      (Ideal.pow_le_pow_right (by omega : gradedGll _ ≤ m)).trans hpow_le
    have hpiece_bot : quotientPiece 𝒜_P (Ideal.ofList (List.ofFn seqF)) m = ⊥ := by
      rw [quotientPiece_eq_bot_iff]; intro q hq_hom
      have hq_vars : q ∈ (idealOfVars (Fin 2) k) ^ m := by
        rw [mem_pow_idealOfVars_iff]; intro d hd
        have hd_eq : (Finsupp.weight 1) d = m := hq_hom (mem_support_iff.mp hd)
        have hdeg : (Finsupp.weight 1) d = d.degree := by
          simp [Finsupp.weight_apply, Finsupp.degree]; rfl
        omega
      have hvars_le : (idealOfVars (Fin 2) k).map (Ideal.Quotient.mk (Ideal.span {f})) ≤
          𝒜₊.toIdeal := by
        rw [idealOfVars, Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hx_irr i
      have hmk_z : Ideal.Quotient.mk (Ideal.span {f}) q ∈ Ideal.ofList [z] :=
        hm_pow_le ((Ideal.pow_right_mono hvars_le m)
          (Ideal.map_pow (Ideal.Quotient.mk (Ideal.span {f})) _ m ▸ Ideal.mem_map_of_mem _ hq_vars))
      rw [Ideal.ofList_singleton, ← hZ_mk] at hmk_z
      obtain ⟨w_bar, hw_bar⟩ := Ideal.mem_span_singleton.mp hmk_z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w_bar; rw [← map_mul] at hw_bar
      have hsub : q - Z * w ∈ Ideal.span {f} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hw_bar, sub_self])
      rw [hseq_ideal]; exact (sub_add_cancel q (Z * w)) ▸ add_mem (Ideal.mem_sup_left hsub)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩))
    have hfin0 : hilbertFun k 1 (Ideal.ofList (List.ofFn seqF)) m = 0 := by
      rw [hilbertFun_eq_finrank_quotientPiece, hpiece_bot, finrank_bot]
    have hser := hilbertSeries_completeIntersection hseq_reg hseq_hom
    let gPoly : Polynomial ℤ := (∑ i ∈ Finset.range e, (Polynomial.X : Polynomial ℤ) ^ i) * (∑ j ∈
      Finset.range t, (Polynomial.X : Polynomial ℤ) ^ j)
    have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2) :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow 2
    have hser_eq : PowerSeries.mk (fun d ↦
        (hilbertFun k 1 (Ideal.ofList (List.ofFn seqF)) d : ℤ)) = (gPoly : PowerSeries ℤ) := by
      apply hunit.mul_right_cancel; rw [hser, Fin.prod_univ_two]
      simp only [seqDeg, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := (geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) e).symm
      have h2 := (geom_sum_mul_neg (PowerSeries.X : PowerSeries ℤ) t).symm
      have hcoe : (gPoly : PowerSeries ℤ) =
          (∑ i ∈ Finset.range e, (PowerSeries.X : PowerSeries ℤ) ^ i) *
            (∑ j ∈ Finset.range t, (PowerSeries.X : PowerSeries ℤ) ^ j) := by
        change Polynomial.coeToPowerSeries.ringHom gPoly = _
        simp [gPoly, map_mul, map_sum, map_pow]
      rw [h1, h2, hcoe]; ring
    have hcoeff_m : gPoly.coeff m = 1 := by
      rw [show m = (e - 1) + (t - 1) by omega, Polynomial.coeff_mul,
        Finset.sum_eq_single (e - 1, t - 1)]
      · simp [Finset.mem_range, show e - 1 < e by omega, show t - 1 < t by omega]
      · rintro ⟨i, j⟩ hij hne; rw [Finset.mem_antidiagonal] at hij
        have : i ≠ e - 1 ∨ j ≠ t - 1 := by grind
        by_cases hie : i < e
        · simp [Finset.mem_range, show ¬ j < t by omega]
        · simp [Finset.mem_range, hie]
      · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    have hc := congr_arg (PowerSeries.coeff m) hser_eq
    rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, hfin0, Nat.cast_zero, hcoeff_m] at hc
    exact zero_ne_one hc
/-- Every nonzero homogeneous polynomial `f ∈ k[X₀, X₁]` of degree `e ≥ 1` admits a homogeneous
witness `z` of degree `t` satisfying all hypotheses of `gradedGll_quotient_form_eq`. -/
theorem exists_isGradedGllWitness_quotient_form {f : MvPolynomial (Fin 2) k} {e : ℕ}
    (hf_hom : f.IsHomogeneous e) (hf_ne : f ≠ 0) (he : 1 ≤ e) :
    ∃ (z : MvPolynomial (Fin 2) k ⧸ Ideal.span {f}) (t : ℕ),
      IsGradedGllWitness (formQuotientGrading hf_hom) [z] ∧ z ∈ formQuotientGrading hf_hom t ∧
        gradedGll (formQuotientGrading hf_hom) = t + e - 1 := by
  let P := MvPolynomial (Fin 2) k
  have : Nontrivial (P ⧸ Ideal.span {f}) := nontrivial_quotient_of_isHomogeneous_pos hf_hom he
  have hdimP : ringKrullDim P = 2 := by
    rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]; simp
  have hle1 : ringKrullDim (P ⧸ Ideal.span {f}) ≤ 1 := by
    have hlt : (⊥ : Ideal P) < Ideal.span {f} :=
      lt_of_le_of_ne bot_le fun h ↦ hf_ne (Ideal.span_singleton_eq_bot.mp h.symm)
    have hstep := TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot P), hdimP] at hstep
    generalize ringKrullDim (P ⧸ Ideal.span {f}) = x at hstep
    cases x with
    | bot => exact bot_le
    | coe m =>
      cases m using ENat.recTopCoe with
      | top => exact absurd (WithBot.coe_le_coe.mp hstep) (by simp)
      | coe d =>
        change ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) at hstep
        have hd : d + 1 ≤ 2 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hstep)
        exact_mod_cast (by omega : d ≤ 1)
  let 𝔪P : Ideal P := RingHom.ker (constantCoeff (R := k) (σ := Fin 2))
  have : 𝔪P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, constantCoeff_C _ c⟩
  have hf_𝔪P : f ∈ 𝔪P := mem_ker_constantCoeff_of_pos hf_hom he
  have hht2 : 𝔪P.height = 2 := by
    have h := TauCeti.height_eq_ringKrullDim_of_isMaximal k 𝔪P
    rw [hdimP] at h; exact WithBot.coe_inj.mp h
  have hge1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (P ⧸ Ideal.span {f}) := by
    have hstep := Ideal.height_map_quotientMk_span_singleton_add_one
      (mem_nonZeroDivisors_of_ne_zero hf_ne) 𝔪P hf_𝔪P
    rw [hht2] at hstep
    have h1 : (1 : ℕ∞) ≤ (𝔪P.map (Ideal.Quotient.mk (Ideal.span {f}))).height :=
      (ENat.add_le_add_iff_right ENat.one_ne_top).mp
        (by simpa [(by norm_num : (1 : ℕ∞) + 1 = 2)] using hstep.ge)
    have hmax_q : (𝔪P.map (Ideal.Quotient.mk (Ideal.span {f}))).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by simpa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem] using hf_𝔪P)
    exact (WithBot.coe_le_coe.mpr h1).trans (Ideal.height_le_ringKrullDim_of_ne_top hmax_q.ne_top)
  obtain ⟨zs, hzs⟩ := exists_isGradedGllWitness (formQuotientGrading hf_hom)
    (isConnectedGraded_formQuotientGrading hf_hom)
  have hlen1 : zs.length = 1 := by
    have h := hzs.1.2.2.2; rw [le_antisymm hle1 hge1] at h; exact_mod_cast h
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hlen1; obtain ⟨_, ⟨t, ht⟩⟩ := hzs.1.2.1 z (by simp)
  exact ⟨z, t, hzs, ht, gradedGll_quotient_form_eq hf_hom hf_ne he hzs ht⟩

end PlaneCurveHypersurface

/-! ### 3. Degree-Generator Comparison Bounds for `gradedGgl` and `gradedGll` -/

section GeneratorBounds
open HomogeneousIdeal hiding pow_zero pow_succ eq_top_iff
open MvPolynomial

private theorem irrelevant_pow_add_le_gradedTailIdeal_of_adjoin {k R ι : Type*} [CommRing k]
    [CommRing R] [Algebra k R] (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (x : ι → R)
    (deg : ι → ℕ) (hdeg_pos : ∀ i, 1 ≤ deg i) (hx_deg : ∀ i, x i ∈ 𝒜 (deg i))
    (hadj : Algebra.adjoin k (Set.range x) = ⊤) {a : ℕ} (ha : ∀ i, a ≤ deg i) (i j : ℕ) :
    𝒜₊.toIdeal ^ (i + j) ≤ gradedTailIdeal 𝒜 (i * a + j) := by
  have h𝔪_le_a : 𝒜₊.toIdeal ≤ gradedTailIdeal 𝒜 a := fun y hy ↦ by
    let φ : MvPolynomial ι k →ₐ[k] R := aeval x
    have hsurj : Function.Surjective φ := by rw [← AlgHom.range_eq_top, aeval_range, hadj]
    obtain ⟨P, rfl⟩ := hsurj y; let Q : MvPolynomial ι k := P - C (P.coeff 0)
    have hQ_vars : Q ∈ idealOfVars ι k := by
      rw [← pow_one (idealOfVars ι k), mem_pow_idealOfVars_iff']; intro d hd
      by_cases hd0 : d = 0
      · subst hd0; simp [Q]
      · obtain ⟨idx, hidx⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hi_pos : 1 ≤ d idx := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hidx)
        have hge : d idx ≤ d.degree :=
          Finset.single_le_sum (f := fun l ↦ d l) (fun _ _ ↦ Nat.zero_le _) hidx
        omega
    have hmap_le : (idealOfVars ι k).map φ.toRingHom ≤ Ideal.span (Set.range x) := by
      rw [idealOfVars, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨idx, rfl⟩, rfl⟩; exact Ideal.subset_span ⟨idx, (aeval_X x _).symm⟩
    have hφQ_span := hmap_le (Ideal.mem_map_of_mem _ hQ_vars)
    have hφQ_irr : φ Q ∈ 𝒜₊.toIdeal := (Ideal.span_le.mpr fun z hz ↦ by
      rcases hz with ⟨idx, rfl⟩; exact mem_irrelevant_of_mem 𝒜 (hdeg_pos idx) (hx_deg idx)) hφQ_span
    have hc₀_irr : algebraMap k R (P.coeff 0) ∈ 𝒜₊.toIdeal :=
      (show algebraMap k R (P.coeff 0) = φ P - φ Q by rw [← map_sub]; simp [Q, φ]) ▸
        Submodule.sub_mem _ hy hφQ_irr
    have hc₀_zero : algebraMap k R (P.coeff 0) = 0 := by
      have h0 := (mem_irrelevant_iff 𝒜 _).mp hc₀_irr
      rwa [GradedRing.proj_apply,
        DirectSum.decompose_of_mem_same 𝒜 (SetLike.algebraMap_mem_graded 𝒜 _)] at h0
    have hy_eq : φ P = φ Q := by simp [Q, φ, hc₀_zero]
    exact hy_eq ▸ (Ideal.span_le.mpr fun z hz ↦ by
      rcases hz with ⟨idx, rfl⟩; exact mem_gradedTailIdeal_of_mem 𝒜 (ha idx) (hx_deg idx)) hφQ_span
  have hpow_a : 𝒜₊.toIdeal ^ i ≤ gradedTailIdeal 𝒜 (i * a) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Nat.succ_mul]
      exact (Ideal.mul_mono ih h𝔪_le_a).trans (gradedTailIdeal_mul_le 𝒜 (i * a) a)
  rw [pow_add]
  exact (Ideal.mul_mono hpow_a (irrelevant_pow_le_gradedTailIdeal 𝒜 j)).trans
    (gradedTailIdeal_mul_le 𝒜 (i * a) j)

variable {k R : Type*} [Field k] [CommRing R] [Nontrivial R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] [IsNoetherianRing R]
/-- Integer lower and upper bounds on `gradedGgl 𝒜` in terms of `gradedGll 𝒜` and the minimum and
maximum homogeneous generator degrees `a ≤ b`. -/
theorem gradedGgl_bounds_of_adjoin (hconn : IsConnectedGraded 𝒜) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → R) (deg : Fin n → ℕ) (hdeg_pos : ∀ i, 1 ≤ deg i)
    (hx_deg : ∀ i, x i ∈ 𝒜 (deg i)) (hadj : Algebra.adjoin k (Set.range x) = ⊤) :
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let a : ℕ := Finset.univ.inf' hne deg; let b : ℕ := Finset.univ.sup' hne deg
    (a : ℤ) * (gradedGll 𝒜 : ℤ) - ((a : ℤ) - 1) ^ 2 ≤ (gradedGgl 𝒜 : ℤ) ∧
      (gradedGgl 𝒜 : ℤ) ≤ (b : ℤ) * (gradedGll 𝒜 : ℤ) - (b : ℤ) + 1 := by
  intro hne a b; have ha_le : ∀ i, a ≤ deg i := fun i ↦ Finset.inf'_le deg (Finset.mem_univ i)
  have hb_ge : ∀ i, deg i ≤ b := fun i ↦ Finset.le_sup' deg (Finset.mem_univ i)
  have ha_pos : 1 ≤ a := (Finset.le_inf'_iff hne deg).mpr fun i _ ↦ hdeg_pos i
  have hgll_pos := one_le_gradedGll 𝒜 hconn; have hggl_pos := one_le_gradedGgl 𝒜 hconn
  refine ⟨?_, ?_⟩
  · obtain ⟨zs, hzs, htail_zs⟩ := exists_isGradedGglWitness 𝒜 hconn
    let m : ℕ := gradedGgl 𝒜; let c : ℕ := m / a; let l : ℕ := m % a
    have hm_eq : c * a + l = m := by rw [mul_comm]; exact Nat.div_add_mod m a
    have hl_lt : l < a := Nat.mod_lt m (by omega)
    have hcl_pos : 1 ≤ c + l := by
      rcases Nat.eq_zero_or_pos c with hc0 | _
      · rcases Nat.eq_zero_or_pos l with hl0 | _
        · exfalso; have hm0 : m = 0 := by rw [← hm_eq, hc0, hl0]; simp
          exact Nat.ne_of_gt hggl_pos hm0
        · omega
      · omega
    have hpow_le := (hm_eq ▸ irrelevant_pow_add_le_gradedTailIdeal_of_adjoin 𝒜 x deg hdeg_pos
      hx_deg hadj ha_le c l).trans htail_zs
    have hgll_int : (gradedGll 𝒜 : ℤ) ≤ (c : ℤ) + (l : ℤ) := by
      exact_mod_cast gradedGll_le_of_isGradedGllWitnessAt hcl_pos ⟨hzs, hpow_le⟩
    have hm_int : (m : ℤ) = (a : ℤ) * (c : ℤ) + (l : ℤ) := by
      have := congr_arg (Nat.cast (R := ℤ)) hm_eq; push_cast at this; linarith
    have hl_int : (0 : ℤ) ≤ (l : ℤ) ∧ (l : ℤ) ≤ (a : ℤ) - 1 := ⟨by positivity, by omega⟩
    have ha_int : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha_pos
    change (a : ℤ) * (gradedGll 𝒜 : ℤ) - ((a : ℤ) - 1) ^ 2 ≤ (m : ℤ); nlinarith
  · obtain ⟨zs, hzs, hpow_zs⟩ := exists_isGradedGllWitness 𝒜 hconn
    let g : ℕ := gradedGll 𝒜
    have htail_le : gradedTailIdeal 𝒜 ((g - 1) * b + 1) ≤ Ideal.ofList zs := by
      have h1 := gradedTailIdeal_le_irrelevant_pow_of_adjoin 𝒜 x deg hdeg_pos hx_deg hadj hb_ge
        (g - 1)
      rw [Nat.sub_add_cancel hgll_pos] at h1; exact h1.trans hpow_zs
    have hggl_int : (gradedGgl 𝒜 : ℤ) ≤ (((g - 1) * b + 1 : ℕ) : ℤ) := by
      exact_mod_cast gradedGgl_le_of_isGradedGglWitnessAt (by omega) ⟨hzs, htail_le⟩
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hgll_pos, Nat.cast_one] at hggl_int
    change (gradedGgl 𝒜 : ℤ) ≤ (b : ℤ) * (g : ℤ) - (b : ℤ) + 1; linarith
/-- In the standard-graded case `a = b = 1`, `gradedGgl 𝒜 = gradedGll 𝒜`. -/
theorem gradedGgl_eq_gradedGll_of_standard (hconn : IsConnectedGraded 𝒜) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → R) (deg : Fin n → ℕ) (hdeg_pos : ∀ i, 1 ≤ deg i) (hx_deg : ∀ i, x i ∈ 𝒜 (deg i))
    (hadj : Algebra.adjoin k (Set.range x) = ⊤)
    (ha : Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ deg = 1)
    (hb : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ deg = 1) :
    gradedGgl 𝒜 = gradedGll 𝒜 := by
  have hbounds := gradedGgl_bounds_of_adjoin 𝒜 hconn hn x deg hdeg_pos hx_deg hadj
  dsimp only at hbounds; rw [ha, hb] at hbounds; omega

end GeneratorBounds

/-! ### 4. Numerical Semigroup Rings `k[H]`, Exact `gradedGgl`, Witnesses, and Graded Reductions -/

section NumericalSemigroupRings
open Polynomial
open AddSubmonoid hiding closure subset_closure closure_induction
open HomogeneousIdeal hiding pow_zero pow_succ eq_top_iff

/-- Monomial `k`-subalgebra `k[H] = k[X^m : m ∈ H] ≤ k[X]` attached to `H : AddSubmonoid ℕ`. -/
noncomputable def semigroupSubalgebra (k : Type*) [Field k] (H : AddSubmonoid ℕ) : Subalgebra k
    (Polynomial k) := Algebra.adjoin k ((fun m : ℕ ↦ (X : Polynomial k) ^ m) '' (H : Set ℕ))
/-- Unfolding lemma for `semigroupSubalgebra`. -/
theorem semigroupSubalgebra_def (k : Type*) [Field k] (H : AddSubmonoid ℕ) :
    semigroupSubalgebra k H =
      Algebra.adjoin k ((fun m : ℕ ↦ (X : Polynomial k) ^ m) '' (H : Set ℕ)) := by rfl
/-- Underlying carrier type of the numerical semigroup ring `k[H]`. -/
abbrev SemigroupRing (k : Type*) [Field k] (H : AddSubmonoid ℕ) : Type _ :=
  ↥(semigroupSubalgebra k H)
private theorem coe_algebraMap_semigroupRing {k : Type*} [Field k] {H : AddSubmonoid ℕ} (c : k) :
    ((algebraMap k (SemigroupRing k H) c : SemigroupRing k H) : Polynomial k) = C c := by rfl
/-- A polynomial belongs to `semigroupSubalgebra k H` iff all exponents in its support lie in `H`.
-/
@[simp, grind =] theorem mem_semigroupSubalgebra_iff {k : Type*} [Field k] {H : AddSubmonoid ℕ}
    {p : Polynomial k} : p ∈ semigroupSubalgebra k H ↔ ∀ m ∈ p.support, m ∈ H := by
  let S : Subalgebra k (Polynomial k) :=
    { carrier := {q : Polynomial k | ∀ m ∈ q.support, m ∈ H}
      mul_mem' := fun {f g} hf hg m hm ↦ by
        rw [mem_support_iff, coeff_mul] at hm
        obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
        exact Finset.mem_antidiagonal.mp hij ▸ H.add_mem (hf i (mem_support_iff.mpr
          (left_ne_zero_of_mul hne))) (hg j (mem_support_iff.mpr (right_ne_zero_of_mul hne)))
      one_mem' := fun m hm ↦ by
        rw [mem_support_iff, coeff_one] at hm
        split_ifs at hm with h0; exacts [h0 ▸ H.zero_mem, (hm rfl).elim]
      add_mem' := fun {f g} hf hg m hm ↦ (Finset.mem_union.mp (support_add hm)).elim (hf m) (hg m)
      zero_mem' := fun m hm ↦ by simp at hm
      algebraMap_mem' := fun c m hm ↦ by
        rw [algebraMap_eq, mem_support_iff, coeff_C] at hm
        split_ifs at hm with h0; exacts [h0 ▸ H.zero_mem, (hm rfl).elim] }
  have heq : semigroupSubalgebra k H = S := le_antisymm
    (Algebra.adjoin_le fun _ ⟨m, hmH, h⟩ j hj ↦ by
      subst h; rw [mem_support_iff, coeff_X_pow] at hj
      split_ifs at hj with hjm; exacts [hjm ▸ hmH, (hj rfl).elim])
    fun q hq ↦ q.as_sum_support_C_mul_X_pow ▸ Subalgebra.sum_mem _ fun m hm ↦ Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem _ (q.coeff m)) (Algebra.subset_adjoin ⟨m, hq m hm, rfl⟩)
  change p ∈ semigroupSubalgebra k H ↔ p ∈ S; rw [heq]
/-- A monomial power `X ^ m` belongs to `semigroupSubalgebra k H` iff `m ∈ H`. -/
@[grind =]
theorem X_pow_mem_semigroupSubalgebra_iff {k : Type*} [Field k] {H : AddSubmonoid ℕ} {m : ℕ} :
    (X : Polynomial k) ^ m ∈ semigroupSubalgebra k H ↔ m ∈ H := by
  simp [mem_semigroupSubalgebra_iff]
/-- Canonical monomial element `t^m ∈ SemigroupRing k H` for `m ∈ H`. -/
noncomputable def semigroupMonomial (k : Type*) [Field k] {H : AddSubmonoid ℕ} (m : ℕ) (hm : m ∈ H)
    : SemigroupRing k H := ⟨(X : Polynomial k) ^ m, X_pow_mem_semigroupSubalgebra_iff.mpr hm⟩
/-- Unfolding lemma for `semigroupMonomial`. -/
@[simp, grind =]
theorem coe_semigroupMonomial (k : Type*) [Field k] {H : AddSubmonoid ℕ} (m : ℕ) (hm : m ∈ H) :
    ((semigroupMonomial k m hm : SemigroupRing k H) : Polynomial k) = (X : Polynomial k) ^ m := by
  rfl
/-- Induced positive `ℕ`-grading on `SemigroupRing k H` where `deg(t^a) = a`. -/
noncomputable def semigroupGrading (k : Type*) [Field k] (H : AddSubmonoid ℕ) : ℕ → Submodule k
    (SemigroupRing k H) := (semigroupSubalgebra k H).grading (homogeneousSubmodule k)
/-- Unfolding lemma for `semigroupGrading`. -/
theorem semigroupGrading_def (k : Type*) [Field k] (H : AddSubmonoid ℕ) :
    semigroupGrading k H = (semigroupSubalgebra k H).grading (homogeneousSubmodule k) := by rfl
/-- `GradedAlgebra` instance on `SemigroupRing k H` via `semigroupGrading k H`. -/
noncomputable instance instGradedAlgebraSemigroupGrading (k : Type*) [Field k]
    (H : AddSubmonoid ℕ) : GradedAlgebra (semigroupGrading k H) :=
  (semigroupSubalgebra k H).gradedAlgebra (by
    intro i p hp; rw [coe_decompose_homogeneousSubmodule, mem_semigroupSubalgebra_iff]; intro m hm
    rw [mem_support_iff, coeff_monomial] at hm
    rcases eq_or_ne i m with rfl | him
    · rw [Finsupp.single_eq_same] at hm
      exact (mem_semigroupSubalgebra_iff.mp hp) i (mem_support_iff.mpr hm)
    · rw [Finsupp.single_apply] at hm
      split_ifs at hm
      · omega
      · exact (hm rfl).elim)
/-- `x ∈ semigroupGrading k H n` iff `(x : Polynomial k) = Polynomial.monomial n c`. -/
@[simp, grind =] theorem mem_semigroupGrading_iff {k : Type*} [Field k] {H : AddSubmonoid ℕ} {n : ℕ}
    {x : SemigroupRing k H} :
    x ∈ semigroupGrading k H n ↔ ∃ c : k, monomial n c = (x : Polynomial k) := by
  rw [semigroupGrading_def, Subalgebra.mem_grading_iff, mem_homogeneousSubmodule_iff]
/-- `semigroupMonomial k m hm` is homogeneous of degree `m` in `semigroupGrading k H`. -/
theorem semigroupMonomial_mem_semigroupGrading (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (m : ℕ) (hm : m ∈ H) : semigroupMonomial k m hm ∈ semigroupGrading k H m :=
  mem_semigroupGrading_iff.mpr ⟨1, monomial_one_right_eq_X_pow m⟩
/-- Every semigroup ring `SemigroupRing k H` is connected (`R₀ = k`). -/
theorem isConnectedGraded_semigroupGrading (k : Type*) [Field k] (H : AddSubmonoid ℕ) :
    IsConnectedGraded (semigroupGrading k H) := fun x hx ↦ by
  obtain ⟨c, hc⟩ := mem_semigroupGrading_iff.mp hx
  exact Algebra.mem_bot.mpr ⟨c, Subtype.ext (by simpa [monomial_zero_left] using hc)⟩
/-- Coercing the homogeneous projection in `SemigroupRing k H` extracts the degree-`i` monomial. -/
theorem coe_proj_semigroupGrading (k : Type*) [Field k] (H : AddSubmonoid ℕ) (i : ℕ)
    (x : SemigroupRing k H) :
    ((GradedAlgebra.proj (semigroupGrading k H) i x : SemigroupRing k H) : Polynomial k) =
      monomial i ((x : Polynomial k).coeff i) := by
  induction x using DirectSum.Decomposition.inductionOn (semigroupGrading k H) with
  | zero => simp
  | @homogeneous j y =>
    obtain ⟨y, hy⟩ := y; obtain ⟨c, hc⟩ := mem_semigroupGrading_iff.mp hy
    rw [GradedAlgebra.proj_apply]
    by_cases hji : j = i
    · subst hji; rw [DirectSum.decompose_of_mem_same _ hy, ← hc, coeff_monomial_same]
    · rw [DirectSum.decompose_of_mem_ne _ hy hji, ZeroMemClass.coe_zero, ← hc,
        coeff_monomial_of_ne _ (Ne.symm hji), map_zero]
  | add u v hu hv =>
    rw [map_add, AddMemClass.coe_add, AddMemClass.coe_add, coeff_add, map_add, hu, hv]
/-- Membership in `gradedTailIdeal (semigroupGrading k H) n` via polynomial coefficients. -/
theorem mem_gradedTailIdeal_semigroupGrading_iff {k : Type*} [Field k] {H : AddSubmonoid ℕ}
    {n : ℕ} {x : SemigroupRing k H} :
    x ∈ gradedTailIdeal (semigroupGrading k H) n ↔ ∀ i < n, (x : Polynomial k).coeff i = 0 := by
  rw [mem_gradedTailIdeal_iff]; refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ Subtype.ext ?_⟩
  · simpa using congr_arg (fun p : Polynomial k ↦ p.coeff i)
      ((coe_proj_semigroupGrading k H i x).symm.trans (congr_arg Subtype.val (h i hi)))
  · rw [coe_proj_semigroupGrading, h i hi, map_zero, ZeroMemClass.coe_zero]
/-- For a numerical semigroup `H`, `SemigroupRing k H` is a Noetherian ring. -/
theorem isNoetherianRing_semigroupRing (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : IsNoetherianRing (SemigroupRing k H) :=
  isNoetherianRing_subalgebra_of_X_pow_mem (numericalMultiplicity_pos hH)
    (X_pow_mem_semigroupSubalgebra_iff.mpr (numericalMultiplicity_mem hH))
/-- For a numerical semigroup `H`, `k[X]` is integral over `SemigroupRing k H`. -/
theorem isIntegral_polynomial_semigroupRing (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : Algebra.IsIntegral (SemigroupRing k H) (Polynomial k) :=
  isIntegral_of_X_pow_mem_subalgebra (numericalMultiplicity_pos hH)
    (X_pow_mem_semigroupSubalgebra_iff.mpr (numericalMultiplicity_mem hH))
/-- For any numerical semigroup `H`, `SemigroupRing k H` has Krull dimension `1`. -/
theorem ringKrullDim_semigroupRing (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : ringKrullDim (SemigroupRing k H) = 1 := by
  have := isIntegral_polynomial_semigroupRing k hH
  have : FaithfulSMul (SemigroupRing k H) (Polynomial k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := SemigroupRing k H)
    (S := Polynomial k), ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]
/-- Every positive monomial `t^d` (`d ∈ H`, `1 ≤ d`) forms a singleton homogeneous SOP `[t^d]`. -/
theorem isHomogeneousSOP_semigroupMonomial (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) {d : ℕ} (hd : d ∈ H) (hd_pos : 1 ≤ d) :
    IsHomogeneousSOP (semigroupGrading k H) [semigroupMonomial k d hd] := by
  have hnoeth := isNoetherianRing_semigroupRing k hH
  have h𝔪_max := (isConnectedGraded_semigroupGrading k H).isMaximal_irrelevant
  have hzd_irr := mem_irrelevant_of_mem (semigroupGrading k H) hd_pos
    (semigroupMonomial_mem_semigroupGrading k d hd)
  refine ⟨hnoeth, ?_, ?_, by simp [ringKrullDim_semigroupRing k hH]⟩
  · intro z hz; rw [List.mem_singleton] at hz; subst hz
    exact ⟨hzd_irr, ⟨d, semigroupMonomial_mem_semigroupGrading k d hd⟩⟩
  · refine le_antisymm (h𝔪_max.isPrime.isRadical.radical_le_iff.mpr ?_) fun x hx ↦ ?_
    · rw [Ideal.ofList_singleton, Ideal.span_singleton_le_iff_mem]; exact hzd_irr
    have hx1 : x ∈ gradedTailIdeal (semigroupGrading k H) 1 := by
      rwa [gradedTailIdeal_one (semigroupGrading k H)]
    have hx0 := (mem_gradedTailIdeal_semigroupGrading_iff.mp hx1) 0 Nat.one_pos
    have hx_sum : x = ∑ m ∈ (x : Polynomial k).support.attach,
        algebraMap k (SemigroupRing k H) ((x : Polynomial k).coeff m.1) *
          semigroupMonomial k m.1 ((mem_semigroupSubalgebra_iff.mp x.2) m.1 m.2) := by
      apply Subtype.ext; conv_lhs => rw [(x : Polynomial k).as_sum_support_C_mul_X_pow]
      rw [AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Submonoid.coe_mul, coe_algebraMap_semigroupRing, coe_semigroupMonomial]
    rw [hx_sum]; refine Ideal.sum_mem _ fun m _ ↦ Ideal.mul_mem_left _ _ ?_
    have hm_pos : 1 ≤ m.1 := (Nat.eq_zero_or_pos m.1).resolve_left fun hm0 ↦
      mem_support_iff.mp m.2 (hm0 ▸ hx0)
    let N : ℕ := (H.numericalConductor + 1) * d
    have hNd : H.numericalConductor + d ≤ N := by dsimp [N]; nlinarith
    have hNm : N ≤ N * m.1 := Nat.le_mul_of_pos_right N hm_pos
    have hsub_mem : N * m.1 - d ∈ H := mem_of_numericalConductor_le hH (by omega)
    refine Ideal.mem_radical_iff.mpr ⟨N, ?_⟩
    rw [Ideal.ofList_singleton, Ideal.mem_span_singleton]
    refine ⟨semigroupMonomial k (N * m.1 - d) hsub_mem, Subtype.ext ?_⟩
    have hcoe_pow : ((semigroupMonomial k m.1
        ((mem_semigroupSubalgebra_iff.mp x.2) m.1 m.2) ^ N : SemigroupRing k H) : Polynomial k) =
        ((X : Polynomial k) ^ m.1) ^ N := map_pow (semigroupSubalgebra k H).val _ N
    rw [hcoe_pow, Submonoid.coe_mul, coe_semigroupMonomial, coe_semigroupMonomial,
      ← pow_mul, ← pow_add, Nat.add_sub_of_le (by omega), mul_comm]
private theorem exists_degree_of_isHomogeneousSOP_semigroupRing {k : Type*} [Field k]
    {H : AddSubmonoid ℕ} (hH : H.IsNumericalSemigroup) {zs : List (SemigroupRing k H)}
    (hsop : IsHomogeneousSOP (semigroupGrading k H) zs) :
    ∃ z : SemigroupRing k H, zs = [z] ∧
      ∃ d : ℕ, 1 ≤ d ∧ ∃ hd : d ∈ H, Ideal.span {z} = Ideal.span {semigroupMonomial k d hd} := by
  have hlen1 : zs.length = 1 := by
    have h := hsop.2.2.2; rw [ringKrullDim_semigroupRing k hH] at h; exact_mod_cast h
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hlen1
  obtain ⟨hz_irr, ⟨d, hz_deg⟩⟩ := hsop.2.1 z (by simp)
  obtain ⟨c, hc⟩ := mem_semigroupGrading_iff.mp hz_deg
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have hrad := hsop.2.2.1
    rw [hz0, Ideal.ofList_singleton, Ideal.span_singleton_zero, Ideal.isPrime_bot.radical] at hrad
    have hmon_irr : semigroupMonomial k H.numericalMultiplicity (numericalMultiplicity_mem hH) ∈
        (semigroupGrading k H)₊.toIdeal :=
      mem_irrelevant_of_mem (semigroupGrading k H) (numericalMultiplicity_pos hH)
        (semigroupMonomial_mem_semigroupGrading k _ (numericalMultiplicity_mem hH))
    rw [← hrad, Ideal.mem_bot] at hmon_irr
    exact pow_ne_zero _ (X_ne_zero (R := k)) (congr_arg Subtype.val hmon_irr)
  have hc_ne : c ≠ 0 := fun hc0 ↦ hz_ne (Subtype.ext (by simpa [hc0] using hc.symm))
  have hd_pos : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · exfalso; have h0 := (mem_irrelevant_iff _ z).mp hz_irr
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hz_deg] at h0; exact hz_ne h0
    · exact hpos
  have hd_mem : d ∈ H := (mem_semigroupSubalgebra_iff.mp z.2) d (by
    rw [← hc, mem_support_iff, coeff_monomial_same]; exact hc_ne)
  have hz_eq : z = algebraMap k (SemigroupRing k H) c * semigroupMonomial k d hd_mem := Subtype.ext
    (by rw [← hc, Submonoid.coe_mul, coe_semigroupMonomial, coe_algebraMap_semigroupRing,
    C_mul_X_pow_eq_monomial])
  exact ⟨z, rfl, d, hd_pos, hd_mem,
    hz_eq ▸ Ideal.span_singleton_mul_left_unit ((IsUnit.mk0 c hc_ne).map _) _⟩
private theorem conductor_add_le_of_gradedTailIdeal_le_span {k : Type*} [Field k]
    {H : AddSubmonoid ℕ} (hH : H.IsNumericalSemigroup) {g d : ℕ} (hd_pos : 1 ≤ d) (hd : d ∈ H)
    (hle : gradedTailIdeal (semigroupGrading k H) g ≤ Ideal.span {semigroupMonomial k d hd}) :
    H.numericalConductor + d ≤ g := by
  have hdiv_mem : ∀ m : ℕ, g ≤ m → (hm : m ∈ H) → d ≤ m ∧ m - d ∈ H := fun m hgm hm ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp
      (hle (mem_gradedTailIdeal_of_mem _ hgm (semigroupMonomial_mem_semigroupGrading k m hm)))
    have hq_poly : (X : Polynomial k) ^ m = (X : Polynomial k) ^ d * (q : Polynomial k) :=
      congr_arg Subtype.val hq
    have hq_ne : (q : Polynomial k) ≠ 0 := fun hq0 ↦
      pow_ne_zero m (X_ne_zero (R := k)) (by rw [hq_poly, hq0, mul_zero])
    have hdeg_eq : m = d + (q : Polynomial k).natDegree := by
      have h1 := congr_arg natDegree hq_poly
      rwa [natDegree_X_pow, natDegree_mul (pow_ne_zero d X_ne_zero) hq_ne, natDegree_X_pow] at h1
    have hd_le_m : d ≤ m := by omega
    have hq_eq : (q : Polynomial k) = (X : Polynomial k) ^ (m - d) := mul_left_cancel₀ (pow_ne_zero
      d (X_ne_zero (R := k))) (by rw [← hq_poly, ← pow_add, Nat.add_sub_of_le hd_le_m])
    exact ⟨hd_le_m, X_pow_mem_semigroupSubalgebra_iff.mp (hq_eq ▸ q.2)⟩
  rcases Nat.eq_zero_or_pos H.numericalConductor with hC0 | _
  · rw [hC0, zero_add]; have htop := (numericalConductor_eq_zero_iff hH).mp hC0
    exact (hdiv_mem g le_rfl (htop ▸ trivial)).1
  · by_contra hlt
    let m : ℕ := H.numericalConductor - 1 + d
    have hm_in_H : m ∈ H := mem_of_numericalConductor_le hH (by omega)
    have hsub_in_H : H.numericalConductor - 1 ∈ H := by
      simpa [show m - d = H.numericalConductor - 1 by omega] using (hdiv_mem m (by omega) hm_in_H).2
    have hC_le : H.numericalConductor ≤ H.numericalConductor - 1 := (numericalConductor_le_iff
      hH).mpr fun n hn ↦ (eq_or_lt_of_le hn).elim (fun h ↦ h ▸ hsub_in_H) (fun _ ↦
      mem_of_numericalConductor_le hH (by omega))
    omega
/-- For any numerical semigroup `H`, `gradedGgl (semigroupGrading k H)` equals `H.numericalConductor
+ H.numericalMultiplicity`. -/
theorem gradedGgl_semigroupRing_eq (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) :
    gradedGgl (semigroupGrading k H) = H.numericalConductor + H.numericalMultiplicity := by
  have := isNoetherianRing_semigroupRing k hH; have hconn := isConnectedGraded_semigroupGrading k H
  have ha₁_pos := numericalMultiplicity_pos hH; have ha₁_mem := numericalMultiplicity_mem hH
  refine le_antisymm ?_ ?_
  · refine gradedGgl_le_of_isGradedGglWitnessAt (by omega)
      ⟨isHomogeneousSOP_semigroupMonomial k hH ha₁_mem ha₁_pos, ?_⟩
    rw [Ideal.ofList_singleton, gradedTailIdeal_def, Ideal.span_le]
    rintro y hy; simp only [Set.mem_iUnion, SetLike.mem_coe] at hy
    obtain ⟨m, hm, hym⟩ := hy; obtain ⟨c, hc⟩ := mem_semigroupGrading_iff.mp hym
    have hsub_mem : m - H.numericalMultiplicity ∈ H := mem_of_numericalConductor_le hH (by omega)
    refine Ideal.mem_span_singleton.mpr
      ⟨algebraMap k (SemigroupRing k H) c * semigroupMonomial k _ hsub_mem, Subtype.ext ?_⟩
    rw [← hc, Submonoid.coe_mul, Submonoid.coe_mul, coe_semigroupMonomial, coe_semigroupMonomial,
      coe_algebraMap_semigroupRing, ← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
      Nat.add_sub_of_le (by omega)]
  · obtain ⟨zs, hzs, htail⟩ := exists_isGradedGglWitness (semigroupGrading k H) hconn
    obtain ⟨z, rfl, d, hd_pos, hd_mem, hspan_eq⟩ :=
      exists_degree_of_isHomogeneousSOP_semigroupRing hH hzs
    rw [Ideal.ofList_singleton, hspan_eq] at htail
    have hCd := conductor_add_le_of_gradedTailIdeal_le_span hH hd_pos hd_mem htail
    have ha₁_le_d := numericalMultiplicity_le hd_mem hd_pos; omega
/-- For `0 < a₀ ≤ a₁ ≤ ...` (`n ≥ 1`) with `setGcd = 1`, the multiplicity of `AddSubmonoid.closure
(Set.range a)` is `a 0`. -/
theorem numericalMultiplicity_closure_range_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ)
    (hpos : 0 < a ⟨0, hn⟩) (hmono : Monotone a) (hgcd : Nat.setGcd (Set.range a) = 1) :
    (AddSubmonoid.closure (Set.range a)).numericalMultiplicity = a ⟨0, hn⟩ := by
  have : NeZero n := ⟨by omega⟩
  have hH := (isNumericalSemigroup_closure_iff (Set.range a)).mpr hgcd
  refine le_antisymm (numericalMultiplicity_le (AddSubmonoid.subset_closure ⟨⟨0, hn⟩, rfl⟩) hpos) ?_
  have hbound : ∀ m ∈ AddSubmonoid.closure (Set.range a), m = 0 ∨ a ⟨0, hn⟩ ≤ m := fun m hm ↦
    AddSubmonoid.closure_induction (fun _ ⟨i, hi⟩ ↦ Or.inr (hi ▸ hmono (Fin.zero_le i)))
      (Or.inl rfl) (fun _ _ _ _ hx hy ↦
        hx.elim (fun h0 ↦ by rw [h0, zero_add]; exact hy) (fun _ ↦ Or.inr (by omega))) hm
  exact (hbound _ (numericalMultiplicity_mem hH)).resolve_left
    (Nat.ne_of_gt (numericalMultiplicity_pos hH))
/-- Explicit generator-list formula: for `0 < a₀ < ... < a_{n-1}` (`n ≥ 1`) with `setGcd = 1`,
`gradedGgl` of `k[H]` equals `H.numericalConductor + a₀`. -/
theorem gradedGgl_semigroupRing_closure_eq (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → ℕ) (hpos : 0 < a ⟨0, hn⟩) (hmono : StrictMono a)
    (hgcd : Nat.setGcd (Set.range a) = 1) :
    let H := AddSubmonoid.closure (Set.range a)
    gradedGgl (semigroupGrading k H) = H.numericalConductor + a ⟨0, hn⟩ := by
  intro H; rw [gradedGgl_semigroupRing_eq k ((isNumericalSemigroup_closure_iff _).mpr hgcd),
    numericalMultiplicity_closure_range_eq hn a hpos hmono.monotone hgcd]
/-- For coprime integers `1 ≤ a < b`, `AddSubmonoid.closure {a, b}` has multiplicity `a`. -/
theorem numericalMultiplicity_closure_pair_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalMultiplicity = a := by
  have hrange : Set.range (![a, b] : Fin 2 → ℕ) = {a, b} := by ext x; simp [eq_comm, or_comm]
  rw [← hrange]
  refine numericalMultiplicity_closure_range_eq (Nat.le_add_left 1 1) ![a, b]
    (Nat.lt_of_lt_of_le Nat.zero_lt_one ha) (fun i j hij ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp_all [hab.le]
  · rw [hrange]; exact (isNumericalSemigroup_closure_iff _).mp
      ((isNumericalSemigroup_closure_pair_iff a b).mpr hcop)
/-- For coprime integers `1 ≤ a < b`, the conductor of `AddSubmonoid.closure {a, b}` equals `(a - 1)
* (b - 1)`. -/
theorem numericalConductor_closure_pair_eq {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalConductor = (a - 1) * (b - 1) := by
  let H := AddSubmonoid.closure ({a, b} : Set ℕ); rcases eq_or_lt_of_le ha with rfl | ha_gt
  · have htop : H = ⊤ := top_unique fun m _ ↦ by
      simpa using H.nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert 1 {b})) m
    change H.numericalConductor = (1 - 1) * (b - 1); rw [htop, numericalConductor_top]; simp
  · have hfb := frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha_gt (ha_gt.trans hab))
    have hfrob : H.numericalFrobenius = ((a * b - a - b : ℕ) : ℤ) :=
      (numericalFrobenius_eq_natCast_iff H (a * b - a - b)).mpr hfb
    have hcond := numericalFrobenius_add_one H; rw [hfrob] at hcond
    have hle : a + b ≤ a * b := Nat.add_le_mul ha_gt (ha_gt.trans hab)
    have hint : (H.numericalConductor : ℤ) = (((a - 1) * (b - 1) : ℕ) : ℤ) := by
      rw [← hcond, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub (by omega : 1 ≤ b),
        Nat.cast_sub (by omega : b ≤ a * b - a), Nat.cast_sub (by omega : a ≤ a * b),
        Nat.cast_mul, Nat.cast_one]; ring
    exact_mod_cast hint
/-- For coprime integers `1 < a < b`, the conductor of `AddSubmonoid.closure {a, b}` equals `b * a -
a - b + 1`. -/
theorem numericalConductor_closure_pair_of_one_lt {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : Nat.Coprime a b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalConductor = b * a - a - b + 1 := by
  rw [numericalConductor_closure_pair_eq ha.le hab hcop]
  have hle : a + b ≤ b * a := mul_comm a b ▸ Nat.add_le_mul ha (ha.trans hab)
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega, show b ≤ b * a - a by omega,
    show a ≤ b * a by omega]; ring
/-- For coprime integers `1 ≤ a < b`, `gradedGgl` of `k[t^a, t^b]` equals `b * a - b + 1`. -/
theorem gradedGgl_twoGenSemigroupRing_eq (k : Type*) [Field k] {a b : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (hcop : Nat.Coprime a b) :
    gradedGgl (semigroupGrading k (AddSubmonoid.closure ({a, b} : Set ℕ))) = b * a - b + 1 := by
  rw [gradedGgl_semigroupRing_eq k ((isNumericalSemigroup_closure_pair_iff a b).mpr hcop),
    numericalConductor_closure_pair_eq ha hab hcop,
    numericalMultiplicity_closure_pair_eq ha hab hcop]
  have hb_le : b ≤ b * a := Nat.le_mul_of_pos_right b ha
  zify [ha, show 1 ≤ b by omega, hb_le]; ring
/-- Sharp characterization of `gradedGgl` witnesses in `k[H]`: if `[z]` witnesses `gradedGgl`, then
`(z)` is generated by the minimal positive generator monomial of `H`. -/
theorem span_eq_span_minGen_of_isGradedGglWitness (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) {z : SemigroupRing k H}
    (hz : IsGradedGglWitness (semigroupGrading k H) [z]) :
    Ideal.span {z} = Ideal.span (Set.singleton (semigroupMonomial k H.numericalMultiplicity
      (numericalMultiplicity_mem hH))) := by
  obtain ⟨hsop, htail⟩ := hz
  obtain ⟨z', hz_eq, d, hd_pos, hd_mem, hspan_eq⟩ :=
    exists_degree_of_isHomogeneousSOP_semigroupRing hH hsop
  have hzz' : z = z' := (List.cons.inj hz_eq).1; subst hzz'
  rw [Ideal.ofList_singleton, hspan_eq] at htail
  have hCd := conductor_add_le_of_gradedTailIdeal_le_span hH hd_pos hd_mem htail
  rw [gradedGgl_semigroupRing_eq k hH] at hCd
  have ha₁_le_d := numericalMultiplicity_le hd_mem hd_pos
  have hd_eq : d = H.numericalMultiplicity := by omega
  subst hd_eq; exact hspan_eq
/-- For coprime integers `1 ≤ a < b` and `H = AddSubmonoid.closure {a, b}`, every witness `z` to
`gradedGgl` on `k[t^a, t^b]` satisfies `(z) = (t^a)` and hence `(z) = (t^{i * a})` for some `1 ≤ i ≤
1 + b - a`. -/
theorem exists_span_eq_pow_of_isGradedGglWitness_twoGen (k : Type*) [Field k] {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hcop : Nat.Coprime a b)
    {z : SemigroupRing k (AddSubmonoid.closure ({a, b} : Set ℕ))}
    (hz : IsGradedGglWitness (semigroupGrading k (AddSubmonoid.closure ({a, b} : Set ℕ))) [z]) :
    Ideal.span {z} =
        Ideal.span {semigroupMonomial k a (AddSubmonoid.subset_closure (Set.mem_insert a {b}))} ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ 1 + b - a ∧ ∃ hia : i * a ∈ AddSubmonoid.closure ({a, b} : Set ℕ),
        Ideal.span {z} = Ideal.span {semigroupMonomial k (i * a) hia} := by
  have hH := (isNumericalSemigroup_closure_pair_iff a b).mpr hcop
  have hsharp := span_eq_span_minGen_of_isGradedGglWitness k hH hz
  have hmon_eq : semigroupMonomial k (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalMultiplicity
    (numericalMultiplicity_mem hH) = semigroupMonomial k a (AddSubmonoid.subset_closure
    (Set.mem_insert a {b})) := Subtype.ext (by rw [coe_semigroupMonomial, coe_semigroupMonomial,
    numericalMultiplicity_closure_pair_eq ha hab hcop])
  have hsharp' : Ideal.span {z} =
      Ideal.span {semigroupMonomial k a (AddSubmonoid.subset_closure (Set.mem_insert a {b}))} := by
    rw [hsharp, hmon_eq]; rfl
  refine ⟨hsharp', 1, le_rfl, by omega,
    by simpa using AddSubmonoid.subset_closure (Set.mem_insert a {b}), ?_⟩
  rw [hsharp']; congr 1; congr 1; exact Subtype.ext (by simp)
/-- A homogeneous ideal `I` of `(R, 𝒜)` is a graded reduction of the irrelevant ideal of degree `d`
if `I * gradedTailIdeal 𝒜 i = gradedTailIdeal 𝒜 (i + d)` for some `i ≥ 1`. -/
def IsGradedReduction {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]
    (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] (I : Ideal R) (d : ℕ) : Prop :=
  I.IsHomogeneous 𝒜 ∧ ∃ i : ℕ, 1 ≤ i ∧ I * gradedTailIdeal 𝒜 i = gradedTailIdeal 𝒜 (i + d)
/-- Unfolding lemma for `IsGradedReduction`. -/
theorem isGradedReduction_def {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R] (𝒜 : ℕ →
    Submodule k R) [GradedAlgebra 𝒜] (I : Ideal R) (d : ℕ) : IsGradedReduction 𝒜 I d ↔
    I.IsHomogeneous 𝒜 ∧ ∃ i : ℕ, 1 ≤ i ∧ I * gradedTailIdeal 𝒜 i = gradedTailIdeal 𝒜 (i + d) :=
    Iff.rfl
/-- In `SemigroupRing k H` (`H.IsNumericalSemigroup`), `(t^{a₁})` (`a₁ = H.numericalMultiplicity`)
is a graded reduction of the irrelevant ideal of degree `a₁`. -/
theorem isGradedReduction_semigroupRing_minGen (k : Type*) [Field k] {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) :
    let a₁ := H.numericalMultiplicity
    IsGradedReduction (semigroupGrading k H)
      (Ideal.span {semigroupMonomial k a₁ (numericalMultiplicity_mem hH)}) a₁ := by
  intro a₁; let z₁ := semigroupMonomial k a₁ (numericalMultiplicity_mem hH)
  have hz₁_deg := semigroupMonomial_mem_semigroupGrading k a₁ (numericalMultiplicity_mem hH)
  refine ⟨Ideal.isHomogeneous_span_singleton (semigroupGrading k H) ⟨a₁, hz₁_deg⟩,
    max H.numericalConductor 1, le_max_right _ _, le_antisymm ?_ ?_⟩
  · have hI_le := Ideal.span_singleton_le_iff_mem _ |>.mpr
      (mem_gradedTailIdeal_of_mem _ le_rfl hz₁_deg)
    exact (Ideal.mul_mono hI_le le_rfl).trans
      (by simpa [add_comm] using
        gradedTailIdeal_mul_le (semigroupGrading k H) a₁ (max H.numericalConductor 1))
  · rw [gradedTailIdeal_def, Ideal.span_le]; rintro y hy
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hy
    obtain ⟨m, hm, hym⟩ := hy; obtain ⟨c, hc⟩ := mem_semigroupGrading_iff.mp hym
    have hsub_ge : max H.numericalConductor 1 ≤ m - a₁ := by omega
    have hsub_mem : m - a₁ ∈ H := mem_of_numericalConductor_le hH ((le_max_left _ _).trans hsub_ge)
    let w : SemigroupRing k H :=
      algebraMap k (SemigroupRing k H) c * semigroupMonomial k (m - a₁) hsub_mem
    have hw_deg : w ∈ semigroupGrading k H (m - a₁) := mem_semigroupGrading_iff.mpr ⟨c, by
      rw [Submonoid.coe_mul, coe_algebraMap_semigroupRing, coe_semigroupMonomial,
        C_mul_X_pow_eq_monomial]⟩
    have hy_eq : y = z₁ * w := Subtype.ext (by rw [← hc, Submonoid.coe_mul, Submonoid.coe_mul,
      coe_semigroupMonomial, coe_semigroupMonomial, coe_algebraMap_semigroupRing, ←
      C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)])
    exact hy_eq ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self z₁)
      (mem_gradedTailIdeal_of_mem (semigroupGrading k H) hsub_ge hw_deg)

/-! ### 5. Concrete Examples -/
/-- Concrete example: on `ℚ[t³, t⁵]`, `gradedGgl` equals `5 * 3 - 5 + 1 = 11`. -/
theorem gradedGgl_semigroupRing_three_five_rat :
    gradedGgl (semigroupGrading ℚ (AddSubmonoid.closure ({3, 5} : Set ℕ))) = 11 := by
  simpa using gradedGgl_twoGenSemigroupRing_eq ℚ (a := 3) (b := 5) (by decide) (by decide)
    (by decide)

end NumericalSemigroupRings

end Papers.arxiv_2308_14932
