module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "A
   Gr\"{o}bner Basis Approach to Combinatorial Nullstellensatz", arXiv:2304.07701,
   https://arxiv.org/abs/2304.07701. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor

/-!
# Preliminaries for Gröbner Basis Combinatorial Nullstellensatz (`arXiv:2304.07701`)

This module formalizes the degree API `orderDeg`, Taylor shift kernel `taylorShiftKernel`
(Lemma 2.2), minimum generator rank `minGenRank`, Conditions (F) and (D) (Definition 2.2), and
positive multisets and `r`-hyperplanes (Definitions 2.4–2.5) from Section 2 of Yang Xu, Haibin Kan,
and Guangyue Han, *A Gröbner Basis Approach to Combinatorial Nullstellensatz*.

## Main declarations

* `Papers.arxiv_2304_07701.orderDeg`: ordered total degree in `WithBot ℕ`, sending `0` to `⊥`
  and nonzero `f` to `f.totalDegree`.
* `Papers.arxiv_2304_07701.taylorShiftKernel`: the Taylor shift kernel `Φ((u, α), γ)`.
* `Papers.arxiv_2304_07701.coeff_taylor_eq_sum_taylorShiftKernel`: Taylor shift coefficient
  formula (`Lemma 2.2`).
* `Papers.arxiv_2304_07701.minGenRank`,
  `Papers.arxiv_2304_07701.minGenRank_eq_card_of_linearEquiv`: minimum number of generators of
  an `R`-module.
* `Papers.arxiv_2304_07701.SatisfiesConditionF`,
  `Papers.arxiv_2304_07701.SatisfiesConditionD`,
  `Papers.arxiv_2304_07701.SatisfiesConditionD.image_algebraMap_localization`: Conditions (F)
  and (D) and localization transfer.
* `Papers.arxiv_2304_07701.IsPosMultiset`, `Papers.arxiv_2304_07701.IsRHyperplane`,
  `Papers.arxiv_2304_07701.IsHyperplane`: positive multisets and `r`-hyperplanes / hyperplanes.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`, lines 126–246) of
`main.tex` (`arXiv:2304.07701`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07701

open MvPolynomial Finsupp
open scoped nonZeroDivisors

/-! ### Ordered total degree `orderDeg` -/

section OrderDeg

variable {σ R : Type*} [CommSemiring R]

/-- The ordered total degree of a multivariate polynomial taking values in `WithBot ℕ`,
sending `0` to `⊥` and each nonzero polynomial `f` to `f.totalDegree`. -/
noncomputable def orderDeg (f : MvPolynomial σ R) : WithBot ℕ :=
  f.support.sup fun s ↦ ((s.sum fun _ e ↦ e : ℕ) : WithBot ℕ)

/-- Definitional unfolding of `orderDeg`. -/
theorem orderDeg_def (f : MvPolynomial σ R) :
    orderDeg f = f.support.sup fun s ↦ ((s.sum fun _ e ↦ e : ℕ) : WithBot ℕ) := by
  rw [orderDeg]

@[simp, grind =]
theorem orderDeg_zero : orderDeg (0 : MvPolynomial σ R) = ⊥ := by
  simp [orderDeg_def]

@[simp, grind =]
theorem orderDeg_eq_bot_iff {f : MvPolynomial σ R} : orderDeg f = ⊥ ↔ f = 0 := by
  rw [orderDeg_def, Finset.sup_eq_bot_iff, ← MvPolynomial.support_eq_empty,
    Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun s ↦ ⟨fun h hs ↦ WithBot.coe_ne_bot (h hs), fun h hs ↦ (h hs).elim⟩

/-- For a nonzero polynomial `f`, `orderDeg f` equals `(f.totalDegree : WithBot ℕ)`. -/
theorem orderDeg_eq_coe {f : MvPolynomial σ R} (hf : f ≠ 0) :
    orderDeg f = (f.totalDegree : WithBot ℕ) := by
  have hne : f.support.Nonempty := support_nonempty.mpr hf
  rw [orderDeg_def, totalDegree]
  exact (Finset.coe_sup_of_nonempty hne (fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e)).symm

@[simp, grind =]
theorem orderDeg_C [DecidableEq R] (a : R) :
    orderDeg (C a : MvPolynomial σ R) = if a = 0 then ⊥ else 0 := by
  split_ifs with ha
  · subst ha; simp
  · rw [orderDeg_eq_coe (C_ne_zero.mpr ha), totalDegree_C, Nat.cast_zero]

@[simp, grind =]
theorem orderDeg_monomial [DecidableEq R] (s : σ →₀ ℕ) (a : R) :
    orderDeg (monomial s a : MvPolynomial σ R) =
      if a = 0 then ⊥ else ((s.sum fun _ e ↦ e : ℕ) : WithBot ℕ) := by
  split_ifs with ha
  · subst ha; simp
  · rw [orderDeg_eq_coe (mt monomial_eq_zero.mp ha), totalDegree_monomial s ha]

/-- Over a nontrivial ring, `orderDeg 1 = 0`. -/
theorem orderDeg_one [Nontrivial R] : orderDeg (1 : MvPolynomial σ R) = 0 := by
  classical
  simpa using orderDeg_C (σ := σ) (1 : R)

@[simp]
theorem orderDeg_le_coe_iff {f : MvPolynomial σ R} {n : ℕ} :
    orderDeg f ≤ (n : WithBot ℕ) ↔ f.totalDegree ≤ n := by
  by_cases hf : f = 0
  · simp [hf]
  · rw [orderDeg_eq_coe hf, Nat.cast_le]

/-- Every exponent in `f.support` has coordinate sum at most `orderDeg f`. -/
theorem le_orderDeg_of_mem_support {f : MvPolynomial σ R} {s : σ →₀ ℕ} (hs : s ∈ f.support) :
    ((s.sum fun _ e ↦ e : ℕ) : WithBot ℕ) ≤ orderDeg f :=
  Finset.le_sup (f := fun t : σ →₀ ℕ ↦ ((t.sum fun _ e ↦ e : ℕ) : WithBot ℕ)) hs

/-- Triangle inequality for `orderDeg` under addition. -/
theorem orderDeg_add_le (f g : MvPolynomial σ R) :
    orderDeg (f + g) ≤ orderDeg f ⊔ orderDeg g := by
  classical
  refine (Finset.sup_mono MvPolynomial.support_add).trans_eq Finset.sup_union

/-- Bound on `orderDeg` of a finite sum. -/
theorem orderDeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    orderDeg (∑ i ∈ s, f i) ≤ s.sup fun i ↦ orderDeg (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sup_cons]
    exact (orderDeg_add_le _ _).trans (sup_le_sup_left ih _)

/-- Submultiplicativity of `orderDeg`. -/
theorem orderDeg_mul_le (f g : MvPolynomial σ R) :
    orderDeg (f * g) ≤ orderDeg f + orderDeg g := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  by_cases hfg : f * g = 0
  · simp [hfg]
  rw [orderDeg_eq_coe hfg, orderDeg_eq_coe hf, orderDeg_eq_coe hg, ← Nat.cast_add, Nat.cast_le]
  exact totalDegree_mul f g

/-- Submultiplicativity of `orderDeg` over finite products. -/
theorem orderDeg_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    orderDeg (∏ i ∈ s, f i) ≤ ∑ i ∈ s, orderDeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    cases subsingleton_or_nontrivial R
    · simp [Subsingleton.elim (1 : MvPolynomial σ R) 0]
    · simp [orderDeg_one]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has]
    exact (orderDeg_mul_le _ _).trans (add_le_add_right ih _)

/-- Submultiplicativity of `orderDeg` for powers. -/
theorem orderDeg_pow_le (f : MvPolynomial σ R) (n : ℕ) :
    orderDeg (f ^ n) ≤ n • orderDeg f := by
  simpa using orderDeg_prod_le (Finset.range n) (fun _ ↦ f)

end OrderDeg

section OrderDegRing

variable {σ R : Type*} [CommRing R]

@[simp, grind =]
theorem orderDeg_neg (f : MvPolynomial σ R) : orderDeg (-f) = orderDeg f := by
  have hsupp : (-f).support = f.support := by ext s; simp
  rw [orderDeg_def, orderDeg_def, hsupp]

end OrderDegRing

/-! ### Taylor shift kernel and coefficient formula -/

section TaylorKernel

variable {σ R : Type*} [CommSemiring R]

/-- The Taylor shift kernel `Φ((u, α), γ) = (∏ k, (γ k).choose (α k)) * ∏ k, u k ^ (γ k - α k)`
when `α ≤ γ`, and `0` otherwise. -/
noncomputable def taylorShiftKernel [Fintype σ] (u : σ → R) (α γ : σ →₀ ℕ) : R := by
  classical
  exact if α ≤ γ then ((∏ k : σ, (γ k).choose (α k) : ℕ) : R) * ∏ k : σ, u k ^ (γ k - α k)
    else 0

/-- Definitional unfolding of `taylorShiftKernel`. -/
theorem taylorShiftKernel_def [Fintype σ] (u : σ → R) (α γ : σ →₀ ℕ)
    [Decidable (α ≤ γ)] :
    taylorShiftKernel u α γ =
      if α ≤ γ then ((∏ k : σ, (γ k).choose (α k) : ℕ) : R) * ∏ k : σ, u k ^ (γ k - α k)
      else 0 := by
  classical
  rw [taylorShiftKernel]
  split_ifs <;> rfl

/-- `taylorShiftKernel u α γ` equals `(hasseDeriv α (monomial γ 1)).eval u`. -/
theorem taylorShiftKernel_eq_eval_hasseDeriv [Fintype σ] (u : σ → R) (α γ : σ →₀ ℕ) :
    taylorShiftKernel u α γ = eval u (hasseDeriv α (monomial γ (1 : R))) := by
  classical
  rw [taylorShiftKernel_def, hasseDeriv_monomial, mul_one, eval_monomial]
  have hprod : (α.prod fun j k ↦ (γ j).choose k) = ∏ k : σ, (γ k).choose (α k) := by
    refine Finsupp.prod_of_support_subset α (Finset.subset_univ _) _ (fun k _ ↦ ?_)
    simp
  by_cases hle : α ≤ γ
  · split_ifs
    rw [hprod]
    congr 1
    rw [Finsupp.prod_of_support_subset (γ - α) (Finset.subset_univ _)
      (fun k e ↦ u k ^ e) (fun k _ ↦ pow_zero (u k))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [tsub_apply]
  · split_ifs
    rw [Finsupp.prod_choose_eq_zero hle, Nat.cast_zero, zero_mul]

/-- The `α`-coefficient of the Taylor shift `taylor u f` equals
`∑ γ ∈ f.support, taylorShiftKernel u α γ * f.coeff γ`. -/
theorem coeff_taylor_eq_sum_taylorShiftKernel [Fintype σ] (u : σ → R) (α : σ →₀ ℕ)
    (f : MvPolynomial σ R) :
    (taylor u f).coeff α = ∑ γ ∈ f.support, taylorShiftKernel u α γ * f.coeff γ := by
  rw [coeff_taylor]
  conv_lhs => rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hmon : monomial γ (f.coeff γ) = f.coeff γ • monomial γ (1 : R) := by
    simp [smul_monomial]
  rw [hmon, map_smul, smul_eq_C_mul, eval_mul, eval_C, mul_comm,
    taylorShiftKernel_eq_eval_hasseDeriv]

end TaylorKernel

/-! ### Minimum generator rank `minGenRank` -/

section MinGenRank

/-- The minimum number of generators of an `R`-module `M`. -/
noncomputable def minGenRank (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] : ℕ :=
  sInf { k : ℕ | ∃ s : Finset M, s.card = k ∧ Submodule.span R (s : Set M) = ⊤ }

/-- Definitional unfolding of `minGenRank`. -/
theorem minGenRank_def (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    minGenRank R M =
      sInf { k : ℕ | ∃ s : Finset M, s.card = k ∧ Submodule.span R (s : Set M) = ⊤ } := by
  rw [minGenRank]

/-- Any finite spanning set of `M` bounds `minGenRank R M` from above. -/
theorem minGenRank_le_of_span_eq_top {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {s : Finset M} (hs : Submodule.span R (s : Set M) = ⊤) :
    minGenRank R M ≤ s.card :=
  Nat.sInf_le ⟨s, rfl, hs⟩

/-- Over a nontrivial commutative ring, a free module isomorphic to `Fin k → R` has minimum
generator rank `k`. -/
theorem minGenRank_eq_card_of_linearEquiv {R M : Type*} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] {k : ℕ} (e : M ≃ₗ[R] (Fin k → R)) :
    minGenRank R M = k := by
  classical
  have hmem : k ∈ { n : ℕ | ∃ s : Finset M, s.card = n ∧ Submodule.span R (s : Set M) = ⊤ } := by
    let b : Fin k → M := fun i ↦ e.symm (Pi.single i (1 : R))
    have hb_inj : Function.Injective b := by
      intro i j hij
      have h1 : Pi.single i (1 : R) = Pi.single j (1 : R) := e.symm.injective hij
      have h2 := congrFun h1 i
      by_contra hne
      simp [hne] at h2
    refine ⟨Finset.univ.image b, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
      intro m _
      have hm : m = ∑ i : Fin k, (e m i) • b i := by
        apply e.injective
        ext j
        simp [b, Finset.sum_apply, Pi.single_apply]
      rw [hm]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨k, hmem⟩ ?_)
  rintro n ⟨s, rfl, hs⟩
  let s' : Finset (Fin k → R) := s.image e
  have hs' : Submodule.span R (s' : Set (Fin k → R)) = ⊤ := by
    have hmap := congrArg (Submodule.map e.toLinearMap) hs
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.coe_toLinearMap,
      LinearMap.range_eq_top.mpr e.surjective] at hmap
    simpa [s', Finset.coe_image] using hmap
  have hle := Basis.le_span'' (Pi.basisFun R (Fin k)) (w := (s' : Set (Fin k → R))) hs'
  rw [Fintype.card_fin] at hle
  calc k ≤ Fintype.card (s' : Set (Fin k → R)) := hle
    _ = s'.card := Fintype.card_coe s'
    _ ≤ s.card := Finset.card_image_le

end MinGenRank

/-! ### Conditions (F) and (D) -/

section ConditionsFD

variable {R : Type*} [CommRing R]

/-- A subset `X ⊆ R` satisfies Condition (F) in `R` if `b - a` is a unit in `R` for all
distinct `a, b ∈ X`. -/
def SatisfiesConditionF (X : Set R) : Prop :=
  ∀ ⦃a b : R⦄, a ∈ X → b ∈ X → a ≠ b → IsUnit (b - a)

/-- A subset `X ⊆ R` satisfies Condition (D) in `R` if `b - a` is not a zero divisor in `R`
(i.e. `b - a ∈ R⁰`) for all distinct `a, b ∈ X`. -/
def SatisfiesConditionD (X : Set R) : Prop :=
  ∀ ⦃a b : R⦄, a ∈ X → b ∈ X → a ≠ b → b - a ∈ R⁰

/-- Definitional unfolding of `SatisfiesConditionF`. -/
theorem satisfiesConditionF_def (X : Set R) :
    SatisfiesConditionF X ↔ ∀ ⦃a b : R⦄, a ∈ X → b ∈ X → a ≠ b → IsUnit (b - a) :=
  Iff.rfl

/-- Definitional unfolding of `SatisfiesConditionD`. -/
theorem satisfiesConditionD_def (X : Set R) :
    SatisfiesConditionD X ↔ ∀ ⦃a b : R⦄, a ∈ X → b ∈ X → a ≠ b → b - a ∈ R⁰ :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesConditionF_iff {X : Set R} :
    SatisfiesConditionF X ↔ ∀ ⦃a b : R⦄, a ∈ X → b ∈ X → a ≠ b → IsUnit (b - a) :=
  Iff.rfl

@[simp, grind =]
theorem satisfiesConditionD_iff {X : Set R} :
    SatisfiesConditionD X ↔ ∀ ⦃a b : R⦄, a ∈ X → b ∈ X → a ≠ b → b - a ∈ R⁰ :=
  Iff.rfl

/-- Condition (F) implies Condition (D). -/
theorem SatisfiesConditionF.satisfiesConditionD {X : Set R} (hX : SatisfiesConditionF X) :
    SatisfiesConditionD X :=
  fun _ _ ha hb hab ↦ (hX ha hb hab).mem_nonZeroDivisors

/-- Every subset of a field satisfies Condition (F). -/
theorem satisfiesConditionF_of_field {K : Type*} [Field K] (X : Set K) :
    SatisfiesConditionF X :=
  fun _ _ _ _ hab ↦ (sub_ne_zero.mpr hab.symm).isUnit

/-- Every subset of an integral domain satisfies Condition (D). -/
theorem satisfiesConditionD_of_isDomain [IsDomain R] (X : Set R) :
    SatisfiesConditionD X :=
  fun _ _ _ _ hab ↦ mem_nonZeroDivisors_iff_ne_zero.mpr (sub_ne_zero.mpr hab.symm)

/-- Condition (F) is downward closed under set inclusion. -/
theorem SatisfiesConditionF.subset {X Y : Set R} (hY : SatisfiesConditionF Y) (hXY : X ⊆ Y) :
    SatisfiesConditionF X :=
  fun _ _ ha hb hab ↦ hY (hXY ha) (hXY hb) hab

/-- Condition (D) is downward closed under set inclusion. -/
theorem SatisfiesConditionD.subset {X Y : Set R} (hY : SatisfiesConditionD Y) (hXY : X ⊆ Y) :
    SatisfiesConditionD X :=
  fun _ _ ha hb hab ↦ hY (hXY ha) (hXY hb) hab

/-- If `X ⊆ R` satisfies Condition (D), then its image in the total ring of fractions
`Localization R⁰` satisfies Condition (F), and the localization map `R → Localization R⁰`
is injective. -/
theorem SatisfiesConditionD.image_algebraMap_localization {X : Set R}
    (hX : SatisfiesConditionD X) :
    SatisfiesConditionF (algebraMap R (Localization R⁰) '' X) ∧
      Function.Injective (algebraMap R (Localization R⁰)) := by
  refine ⟨?_, IsLocalization.injective (Localization R⁰) le_rfl⟩
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hab
  have hne : a ≠ b := fun h ↦ hab (by rw [h])
  rw [← map_sub]
  exact IsLocalization.map_units (Localization R⁰) ⟨b - a, hX ha hb hne⟩

end ConditionsFD

/-! ### Multisets and `r`-hyperplanes -/

section MultisetHyperplane

/-- A pair `(X, ψ)` with `ψ : R → ℕ` is a positive multiset if `0 < ψ u` for all `u ∈ X`. -/
def IsPosMultiset {R : Type*} (X : Set R) (ψ : R → ℕ) : Prop :=
  ∀ u ∈ X, 0 < ψ u

/-- Definitional unfolding of `IsPosMultiset`. -/
theorem isPosMultiset_def {R : Type*} (X : Set R) (ψ : R → ℕ) :
    IsPosMultiset X ψ ↔ ∀ u ∈ X, 0 < ψ u :=
  Iff.rfl

@[simp, grind =]
theorem isPosMultiset_iff {R : Type*} {X : Set R} {ψ : R → ℕ} :
    IsPosMultiset X ψ ↔ ∀ u ∈ X, 0 < ψ u :=
  Iff.rfl

/-- A subset `H ⊆ (Fin n → R)` is an `r`-hyperplane if there exists `h ∈ R[x₁, ..., xₙ]` with
`orderDeg h = r` such that `H = {u | h.eval u = 0}`. -/
def IsRHyperplane {R : Type*} [CommSemiring R] {n : ℕ} (H : Set (Fin n → R)) (r : ℕ) : Prop :=
  ∃ h : MvPolynomial (Fin n) R, H = {u | h.eval u = 0} ∧ orderDeg h = (r : WithBot ℕ)

/-- Definitional unfolding of `IsRHyperplane`. -/
theorem isRHyperplane_def {R : Type*} [CommSemiring R] {n : ℕ} (H : Set (Fin n → R)) (r : ℕ) :
    IsRHyperplane H r ↔
      ∃ h : MvPolynomial (Fin n) R, H = {u | h.eval u = 0} ∧ orderDeg h = (r : WithBot ℕ) :=
  Iff.rfl

@[simp, grind =]
theorem isRHyperplane_iff {R : Type*} [CommSemiring R] {n : ℕ} {H : Set (Fin n → R)} {r : ℕ} :
    IsRHyperplane H r ↔
      ∃ h : MvPolynomial (Fin n) R, H = {u | h.eval u = 0} ∧ orderDeg h = (r : WithBot ℕ) :=
  Iff.rfl

/-- A hyperplane in `Rⁿ` is a `1`-hyperplane. -/
def IsHyperplane {R : Type*} [CommSemiring R] {n : ℕ} (H : Set (Fin n → R)) : Prop :=
  IsRHyperplane H 1

/-- Definitional unfolding of `IsHyperplane`. -/
theorem isHyperplane_def {R : Type*} [CommSemiring R] {n : ℕ} (H : Set (Fin n → R)) :
    IsHyperplane H ↔ IsRHyperplane H 1 :=
  Iff.rfl

@[simp, grind =]
theorem isHyperplane_iff {R : Type*} [CommSemiring R] {n : ℕ} {H : Set (Fin n → R)} :
    IsHyperplane H ↔ IsRHyperplane H 1 :=
  Iff.rfl

end MultisetHyperplane

end Papers.arxiv_2304_07701
