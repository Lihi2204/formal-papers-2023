module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Błaszczyk, Anna Petiurenko, "Euler's
   Series for Sine and Cosine. An Interpretation in Nonstandard Analysis", arXiv:2304.01353
   (v1), https://arxiv.org/abs/2304.01353. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.ReverseMathematics.ElementaryCut
public import Mathlib.Analysis.Real.Hyperreal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_01353.OrderedFieldInfinitesimals

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperreal Numbers, Hyperfinite Binomials, Star Maps, and Hyperfinite Geometric Sums

This module formalizes Sections 4.2–4.3 and 5.4–5.8 of Piotr Błaszczyk and Anna Petiurenko,
*"Euler's Series for Sine and Cosine. An Interpretation in Nonstandard Analysis"*
(`arXiv:2304.01353v1`), developing ultrafilter characterizations on `Hyperreal` (`ℝ*`) and canonical
nonstandard natural numbers `HyperNat` ($\mathbb{N}^*$), canonical infinitesimals and infinite
naturals, hyperreal binomial coefficients and their asymptotic equivalences, `*`-extensions of real
trigonometric and exponential functions, infinitesimal trigonometry, and hyperfinite geometric sums.

## Main declarations

* **Ultraproducts, `ℝ*`, and `HyperNat` (Section 5.4)**: `cofinite_filter_axioms`,
  `ultrafilter_axioms`, `exists_ultrafilter_le_cofinite`, `ultrafilter_Ici_mem_of_le_cofinite`,
  `hyperreal_ofSeq_eq_iff`, `hyperreal_ofSeq_ne_iff`, `hyperreal_ofSeq_inv`,
  `hyperreal_ofSeq_add`, `hyperreal_ofSeq_mul`, `hyperreal_ofSeq_lt_iff`,
  `hyperreal_not_archimedean`, `hyperNatSub`, `hyperNatSub_eq_subM`, `hyperNatToHyperreal` (and
  `ofSeq`, `natCast`, `injective`, `strictMono`, `nonneg`, `sub_of_le`), and `hypernat_range_eq`.
* **Canonical infinitesimals and infinite naturals (Sections 4.2 and 5.5)**: `hyperFactorial`,
  `eulerEps`, `eulerN`, `eulerN_eq_omega_add_one`, `eulerEps_pos`,
  `tendsto_zero_ofSeq_mem_infinitesimalSet`, `eulerEps_mem_nonzeroInfinitesimalSet`,
  `eulerEps_sq_mem_nonzeroInfinitesimalSet`, `eulerEps_inv_eq_eulerN`, `eulerN_mem_infiniteSet`,
  `eulerN_examples_mem_infiniteSet`, `hyperNat_infinite_iff_tendsto_atTop`,
  `hyperNat_infinite_iff_forall_nat_lt`, `exists_infinite_hyperNat_mul_assignable`, and
  `exists_infinite_hyperNat_mul_finite`.
* **Hyperreal binomials and asymptotic identities (Section 5.6)**: `hyperChoose`, `hyperNatPow`,
  `hyperChoose_symm`, `hyperChoose_eq_zero_of_lt`, `hyper_sub_div_mul_infinitelyClose`, and
  `hyperChoose_div_pow_infinitelyClose`.
* **`*`-Maps and infinitesimal trigonometry (Section 5.7)**: `starMap`, `starSin`, `starCos`,
  `starExp`, `hyperPow`, `starSin_sq_add_starCos_sq`, `abs_starSin_le_one`, `abs_starCos_le_one`,
  `starExp_pos`, `starExp_add`, `hyperPow_mul`, `hyperPow_add`,
  `starMap_infinitelyClose_of_continuousAt`, `starSin_infinitesimal`,
  `starSin_notMem_assignableSet`, `starCos_infinitelyClose_one`, `starSin_infinitelyClose_self`,
  and `starSin_div_infinitelyClose_one`.
* **Hyperfinite geometric sums (Sections 4.3 and 5.8)**: `hyperGeomSum`, `hyperGeomSum_zero`,
  `hyperGeomSum_eq_one_sub_div`, `hyperGeomSum_error_eq`,
  `hyperGeomSum_error_mem_infiniteSet_of_one_lt`,
  `hyperGeomSum_infinitelyClose_of_assignable_gap`, `hyperGeomSum_infinitelyClose_of_real`, and
  `hyperGeomSum_half_infinitelyClose_two`.

## Source correspondence

* Ultrafilter axioms and construction of `ℝ*` and `ℕ*` (`euler.tex:643-695`, eq. `694`):
  `cofinite_filter_axioms`, `ultrafilter_axioms`, `exists_ultrafilter_le_cofinite`,
  `ultrafilter_Ici_mem_of_le_cofinite`, `hyperreal_ofSeq_eq_iff`, `hyperreal_ofSeq_ne_iff`,
  `hyperreal_ofSeq_inv`, `hyperreal_ofSeq_add`, `hyperreal_ofSeq_mul`, `hyperreal_ofSeq_lt_iff`,
  `hyperNatSub`, `hyperNatToHyperreal`, and `hypernat_range_eq`.
* Canonical infinitesimal $\varepsilon = [(1, 1/2, 1/3, \dots)]$, null sequences, infinite
  naturals $N, N+1, N^2, N!$, and assignable/finite scaling (`euler.tex:438, 442, 696-718`):
  `hyperreal_not_archimedean`, `eulerEps`, `eulerN`, `eulerN_eq_omega_add_one`,
  `tendsto_zero_ofSeq_mem_infinitesimalSet`, `eulerEps_mem_nonzeroInfinitesimalSet`,
  `eulerEps_sq_mem_nonzeroInfinitesimalSet`, `eulerEps_inv_eq_eulerN`, `eulerN_mem_infiniteSet`,
  `eulerN_examples_mem_infiniteSet`, `hyperNat_infinite_iff_tendsto_atTop`,
  `hyperNat_infinite_iff_forall_nat_lt`, `exists_infinite_hyperNat_mul_assignable`, and
  `exists_infinite_hyperNat_mul_finite`.
* Hyperreal binomials $\binom{N}{K}$ (`euler.tex:721-734`): `hyperChoose`, `hyperFactorial`,
  `hyperNatPow`, `hyperChoose_symm`, `hyperChoose_eq_zero_of_lt`,
  `hyper_sub_div_mul_infinitelyClose`, and `hyperChoose_div_pow_infinitelyClose`.
* `*`-Maps, powers, and infinitesimal trigonometry (`euler.tex:440-442, 734-768`): `starMap`,
  `starSin`, `starCos`, `starExp`, `hyperPow`, `starSin_sq_add_starCos_sq`, `hyperPow_mul`,
  `hyperPow_add`, `starMap_infinitelyClose_of_continuousAt`, `starSin_infinitesimal`,
  `starSin_notMem_assignableSet`, `starCos_infinitelyClose_one`, `starSin_infinitelyClose_self`,
  and `starSin_div_infinitelyClose_one`.
* Hyperfinite geometric sums (`euler.tex:458-462, 483-498, 769-798`): `hyperGeomSum`,
  `hyperGeomSum_eq_one_sub_div`, `hyperGeomSum_error_eq`,
  `hyperGeomSum_error_mem_infiniteSet_of_one_lt`,
  `hyperGeomSum_infinitelyClose_of_assignable_gap`, `hyperGeomSum_infinitelyClose_of_real`, and
  `hyperGeomSum_half_infinitelyClose_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_01353

open scoped Hyperreal

noncomputable section

private theorem mem_infinitesimalSet_of_abs_le {F : Type*} [Field F] [LinearOrder F]
    {x y : F} (hy : y ∈ infinitesimalSet F) (hxy : |x| ≤ |y|) :
    x ∈ infinitesimalSet F := by
  rw [mem_infinitesimalSet_iff] at hy ⊢
  exact fun n hn ↦ hxy.trans_lt (hy n hn)

private theorem mem_infiniteSet_of_abs_le {F : Type*} [Field F] [LinearOrder F]
    {x y : F} (hx : x ∈ infiniteSet F) (hxy : |x| ≤ |y|) :
    y ∈ infiniteSet F := by
  rw [mem_infiniteSet_iff] at hx ⊢
  exact fun n ↦ (hx n).trans_le hxy

private theorem coe_mem_finiteSet (c : ℝ) : (c : ℝ*) ∈ finiteSet ℝ* := by
  obtain ⟨n, hn⟩ := exists_nat_gt |c|
  rw [mem_finiteSet_iff]
  refine ⟨n, ?_⟩
  rw [← Hyperreal.coe_abs]
  exact Hyperreal.coe_lt_coe.2 hn

section HyperrealsAndHypernaturals

/-- The cofinite filter on `ℕ` satisfies the three proper-filter axioms (`euler.tex:648-651`). -/
theorem cofinite_filter_axioms :
    (∅ : Set ℕ) ∉ (Filter.cofinite : Filter ℕ) ∧
    (∀ A B : Set ℕ, A ∈ (Filter.cofinite : Filter ℕ) → B ∈ (Filter.cofinite : Filter ℕ) →
      A ∩ B ∈ (Filter.cofinite : Filter ℕ)) ∧
    (∀ A B : Set ℕ, A ∈ (Filter.cofinite : Filter ℕ) → A ⊆ B →
      B ∈ (Filter.cofinite : Filter ℕ)) :=
  ⟨Filter.empty_notMem (Filter.cofinite : Filter ℕ), fun _ _ hA hB ↦ Filter.inter_mem hA hB,
    fun _ _ hA hAB ↦ Filter.mem_of_superset hA hAB⟩

/-- Every ultrafilter `U` on `ℕ` satisfies all four ultrafilter axioms (`euler.tex:648`). -/
theorem ultrafilter_axioms (U : Ultrafilter ℕ) :
    (∅ : Set ℕ) ∉ (U : Filter ℕ) ∧
    (∀ A B : Set ℕ, A ∈ (U : Filter ℕ) → B ∈ (U : Filter ℕ) → A ∩ B ∈ (U : Filter ℕ)) ∧
    (∀ A B : Set ℕ, A ∈ (U : Filter ℕ) → A ⊆ B → B ∈ (U : Filter ℕ)) ∧
    (∀ A : Set ℕ, A ∈ (U : Filter ℕ) ∨ Aᶜ ∈ (U : Filter ℕ)) :=
  ⟨U.empty_notMem, fun _ _ hA hB ↦ U.inter_mem hA hB,
    fun _ _ hA hAB ↦ U.mem_of_superset hA hAB, fun A ↦ U.mem_or_compl_mem A⟩

/-- Existence of an ultrafilter on `ℕ` extending the cofinite filter (`euler.tex:651`). -/
theorem exists_ultrafilter_le_cofinite :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ Filter.cofinite :=
  ⟨Filter.hyperfilter ℕ, Filter.hyperfilter_le_cofinite⟩

/-- For an ultrafilter `U` on `ℕ` extending the cofinite filter, every tail `{n : ℕ | k ≤ n}`
belongs to `U` (`euler.tex:655`). -/
theorem ultrafilter_Ici_mem_of_le_cofinite {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (k : ℕ) :
    {n : ℕ | k ≤ n} ∈ (U : Filter ℕ) := by
  have hcof : {n : ℕ | k ≤ n} ∈ (Filter.cofinite : Filter ℕ) := by
    rw [Nat.cofinite_eq_atTop]
    exact Filter.Ici_mem_atTop k
  exact hU hcof

/-- Equality of germs in `Filter.Germ (U : Filter ℕ) ℝ` (`euler.tex:665`). -/
private theorem germ_ofSeq_eq_iff {U : Ultrafilter ℕ} (r s : ℕ → ℝ) :
    (r : Filter.Germ (U : Filter ℕ) ℝ) = s ↔ {n : ℕ | r n = s n} ∈ (U : Filter ℕ) :=
  Filter.Germ.coe_eq

/-- Inequality of germs in `Filter.Germ (U : Filter ℕ) ℝ` (`euler.tex:668`). -/
private theorem germ_ofSeq_ne_iff {U : Ultrafilter ℕ} (r s : ℕ → ℝ) :
    (r : Filter.Germ (U : Filter ℕ) ℝ) ≠ s ↔ {n : ℕ | r n ≠ s n} ∈ (U : Filter ℕ) := by
  rw [ne_eq, germ_ofSeq_eq_iff]
  exact Ultrafilter.compl_mem_iff_notMem.symm

/-- Pointwise multiplicative inverse in `Filter.Germ (U : Filter ℕ) ℝ` (`euler.tex:671`). -/
private theorem germ_ofSeq_inv {U : Ultrafilter ℕ} (r : ℕ → ℝ) :
    (r : Filter.Germ (U : Filter ℕ) ℝ)⁻¹ =
      ((fun n ↦ (r n)⁻¹ : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- Pointwise addition in `Filter.Germ (U : Filter ℕ) ℝ` (`euler.tex:680`). -/
private theorem germ_ofSeq_add {U : Ultrafilter ℕ} (r s : ℕ → ℝ) :
    (r : Filter.Germ (U : Filter ℕ) ℝ) + s =
      ((fun n ↦ r n + s n : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- Pointwise multiplication in `Filter.Germ (U : Filter ℕ) ℝ` (`euler.tex:680`). -/
private theorem germ_ofSeq_mul {U : Ultrafilter ℕ} (r s : ℕ → ℝ) :
    (r : Filter.Germ (U : Filter ℕ) ℝ) * s =
      ((fun n ↦ r n * s n : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) := rfl

/-- Strict order on `Filter.Germ (U : Filter ℕ) ℝ` (`euler.tex:683`). -/
private theorem germ_ofSeq_lt_iff {U : Ultrafilter ℕ} (r s : ℕ → ℝ) :
    (r : Filter.Germ (U : Filter ℕ) ℝ) < s ↔ {n : ℕ | r n < s n} ∈ (U : Filter ℕ) :=
  Filter.Germ.coe_lt

/-- Equality of hyperreal sequences via the hyperfilter (`euler.tex:665`). -/
theorem hyperreal_ofSeq_eq_iff (r s : ℕ → ℝ) :
    Hyperreal.ofSeq r = Hyperreal.ofSeq s ↔
      {n : ℕ | r n = s n} ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
  Filter.Germ.coe_eq

/-- Inequality of hyperreal sequences via the hyperfilter (`euler.tex:668`). -/
theorem hyperreal_ofSeq_ne_iff (r s : ℕ → ℝ) :
    Hyperreal.ofSeq r ≠ Hyperreal.ofSeq s ↔
      {n : ℕ | r n ≠ s n} ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
  germ_ofSeq_ne_iff r s

/-- Pointwise multiplicative inverse on `ℝ*` (`euler.tex:671`). -/
theorem hyperreal_ofSeq_inv (r : ℕ → ℝ) :
    (Hyperreal.ofSeq r)⁻¹ = Hyperreal.ofSeq (fun n ↦ (r n)⁻¹) := rfl

/-- Pointwise addition on `ℝ*` (`euler.tex:680`). -/
theorem hyperreal_ofSeq_add (r s : ℕ → ℝ) :
    Hyperreal.ofSeq r + Hyperreal.ofSeq s = Hyperreal.ofSeq (fun n ↦ r n + s n) := rfl

/-- Pointwise multiplication on `ℝ*` (`euler.tex:680`). -/
theorem hyperreal_ofSeq_mul (r s : ℕ → ℝ) :
    Hyperreal.ofSeq r * Hyperreal.ofSeq s = Hyperreal.ofSeq (fun n ↦ r n * s n) := rfl

/-- Strict order on `ℝ*` via the hyperfilter (`euler.tex:683`). -/
theorem hyperreal_ofSeq_lt_iff (r s : ℕ → ℝ) :
    Hyperreal.ofSeq r < Hyperreal.ofSeq s ↔
      {n : ℕ | r n < s n} ∈ (Filter.hyperfilter ℕ : Filter ℕ) :=
  Hyperreal.ofSeq_lt_ofSeq

/-- The hyperreal field `ℝ*` is not Archimedean (`euler.tex:698-711`). -/
theorem hyperreal_not_archimedean : ¬ Archimedean ℝ* := by
  intro harch
  have htriv : InfinitesimalTrivialProp ℝ* := (archimedean_tfae ℝ*).out 1 4 |>.1 harch
  rw [infinitesimalTrivialProp_iff] at htriv
  have heps : Hyperreal.epsilon ∈ infinitesimalSet ℝ* :=
    mem_infinitesimalSet_iff_archimedeanClass_pos.2 Hyperreal.archimedeanClassMk_epsilon_pos
  rw [htriv, Set.mem_singleton_iff] at heps
  exact Hyperreal.epsilon_ne_zero heps

/-- Pointwise truncated subtraction `N - K` on canonical `HyperNat` (`euler.tex:694`). -/
def hyperNatSub (N K : HyperNat) : HyperNat := Filter.Germ.map₂ (· - ·) N K

theorem hyperNatSub_def (N K : HyperNat) :
    hyperNatSub N K = Filter.Germ.map₂ (· - ·) N K := rfl

@[simp, grind =]
theorem hyperNatSub_ofSeq (n k : ℕ → ℕ) :
    hyperNatSub (HyperNat.ofSeq n) (HyperNat.ofSeq k) =
      HyperNat.ofSeq (fun j ↦ n j - k j) := rfl

@[simp, grind =]
theorem hyperNatSub_coe (n k : ℕ) :
    hyperNatSub (n : HyperNat) (k : HyperNat) = ((n - k : ℕ) : HyperNat) := rfl

/-- `hyperNatSub` agrees with `ExpArith.subM` on `HyperNat`. -/
theorem hyperNatSub_eq_subM (N K : HyperNat) :
    hyperNatSub N K = ExpArith.subM N K := by
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  rcases le_total (HyperNat.ofSeq k) (HyperNat.ofSeq n) with hkn | hnk
  · refine ((ExpArith.subM_eq_iff hkn).2 ?_).symm
    rw [hyperNatSub_ofSeq, HyperNat.ofSeq_add, HyperNat.ofSeq_eq_iff]
    exact (HyperNat.ofSeq_le_iff.1 hkn).mono fun j hj ↦ Nat.add_sub_of_le hj
  · rw [ExpArith.subM_eq_zero_of_le hnk, hyperNatSub_ofSeq, ← HyperNat.ofSeq_zero,
      HyperNat.ofSeq_eq_iff]
    exact (HyperNat.ofSeq_le_iff.1 hnk).mono fun j hj ↦ Nat.sub_eq_zero_of_le hj

/-- Canonical order-preserving semiring embedding `HyperNat →+*o ℝ*` lifting `Nat.cast`
(`euler.tex:694`). -/
def hyperNatToHyperreal : HyperNat →+*o ℝ* where
  toFun x := Quot.lift (fun n ↦ Hyperreal.ofSeq (fun j ↦ (n j : ℝ)))
    (fun _ _ hmn ↦ (hyperreal_ofSeq_eq_iff _ _).2
      (Filter.Eventually.mono hmn fun _ hj ↦ congrArg Nat.cast hj)) x
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ ↦ Nat.cast_zero)
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ ↦ Nat.cast_one)
  map_add' x y := by
    obtain ⟨m, rfl⟩ := HyperNat.ofSeq_surjective x
    obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective y
    exact congrArg Filter.Germ.ofFun (funext fun j ↦ Nat.cast_add (m j) (n j))
  map_mul' x y := by
    obtain ⟨m, rfl⟩ := HyperNat.ofSeq_surjective x
    obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective y
    exact congrArg Filter.Germ.ofFun (funext fun j ↦ Nat.cast_mul (m j) (n j))
  monotone' x y h := by
    obtain ⟨m, rfl⟩ := HyperNat.ofSeq_surjective x
    obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective y
    exact Filter.Germ.coe_le.2
      ((HyperNat.ofSeq_le_iff.1 h).mono fun _ hj ↦ Nat.cast_le.2 hj)

@[simp, grind =]
theorem hyperNatToHyperreal_ofSeq (n : ℕ → ℕ) :
    hyperNatToHyperreal (HyperNat.ofSeq n) = Hyperreal.ofSeq (fun j ↦ (n j : ℝ)) :=
  rfl

/-- Compatibility of `hyperNatToHyperreal` with natural-number casts. -/
theorem hyperNatToHyperreal_natCast (k : ℕ) :
    hyperNatToHyperreal (k : HyperNat) = (k : ℝ*) := by
  rw [HyperNat.ofSeq_natCast, hyperNatToHyperreal_ofSeq]
  rfl

/-- `hyperNatToHyperreal` is injective. -/
theorem hyperNatToHyperreal_injective : Function.Injective hyperNatToHyperreal := by
  intro x y h
  obtain ⟨m, rfl⟩ := HyperNat.ofSeq_surjective x
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective y
  rw [HyperNat.ofSeq_eq_iff]
  rw [hyperNatToHyperreal_ofSeq, hyperNatToHyperreal_ofSeq, hyperreal_ofSeq_eq_iff] at h
  exact Filter.Eventually.mono h fun _ hj ↦ Nat.cast_injective hj

/-- `hyperNatToHyperreal` is strictly monotone. -/
theorem hyperNatToHyperreal_strictMono : StrictMono hyperNatToHyperreal :=
  fun _ _ h ↦ lt_of_le_of_ne (hyperNatToHyperreal.monotone' h.le)
    (hyperNatToHyperreal_injective.ne h.ne)

/-- Every embedded nonstandard natural number is non-negative in `ℝ*`. -/
theorem hyperNatToHyperreal_nonneg (N : HyperNat) : 0 ≤ hyperNatToHyperreal N := by
  simpa using hyperNatToHyperreal.monotone' (zero_le (a := N))

/-- For `K ≤ N` in `HyperNat`,
`hyperNatToHyperreal (hyperNatSub N K) = hyperNatToHyperreal N - hyperNatToHyperreal K`. -/
theorem hyperNatToHyperreal_sub_of_le {K N : HyperNat} (hKN : K ≤ N) :
    hyperNatToHyperreal (hyperNatSub N K) =
      hyperNatToHyperreal N - hyperNatToHyperreal K := by
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  rw [hyperNatSub_ofSeq, hyperNatToHyperreal_ofSeq, hyperNatToHyperreal_ofSeq,
    hyperNatToHyperreal_ofSeq]
  exact (hyperreal_ofSeq_eq_iff _ _).2
    ((HyperNat.ofSeq_le_iff.1 hKN).mono fun _ hj ↦ Nat.cast_sub hj)

/-- Characterization of `Set.range hyperNatToHyperreal` as classes of `ℕ`-valued sequences
(`euler.tex:694`). -/
theorem hypernat_range_eq :
    Set.range hyperNatToHyperreal =
      {x : ℝ* | ∃ n : ℕ → ℕ, x = Hyperreal.ofSeq (fun j ↦ (n j : ℝ))} := by
  ext x
  constructor
  · rintro ⟨N, rfl⟩
    obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
    exact ⟨n, hyperNatToHyperreal_ofSeq n⟩
  · rintro ⟨n, rfl⟩
    exact ⟨HyperNat.ofSeq n, hyperNatToHyperreal_ofSeq n⟩

end HyperrealsAndHypernaturals

section CanonicalInfinitesimalsAndNaturals

private theorem hyperNat_mem_infiniteSet_of_le {N M : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (hNM : N ≤ M) :
    hyperNatToHyperreal M ∈ infiniteSet ℝ* :=
  mem_infiniteSet_of_abs_le hN
    ((abs_of_nonneg (hyperNatToHyperreal_nonneg N)).le.trans
      ((hyperNatToHyperreal.monotone' hNM).trans (le_abs_self _)))

/-- Hyperreal factorial `K!` for `K : HyperNat`. -/
def hyperFactorial (K : HyperNat) : HyperNat := Filter.Germ.map Nat.factorial K

theorem hyperFactorial_def (K : HyperNat) :
    hyperFactorial K = Filter.Germ.map Nat.factorial K := rfl

@[simp, grind =]
theorem hyperFactorial_ofSeq (k : ℕ → ℕ) :
    hyperFactorial (HyperNat.ofSeq k) = HyperNat.ofSeq (fun j ↦ Nat.factorial (k j)) := rfl

@[simp, grind =]
theorem hyperFactorial_coe (k : ℕ) :
    hyperFactorial (k : HyperNat) = (Nat.factorial k : HyperNat) := rfl

/-- Canonical positive infinitesimal `ε = [(1, 1/2, 1/3, ...)]` (`euler.tex:700`). -/
def eulerEps : ℝ* := Hyperreal.ofSeq (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ))

theorem eulerEps_def : eulerEps = Hyperreal.ofSeq (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := rfl

/-- Canonical infinite nonstandard natural number `N = [(1, 2, 3, ...)]` (`euler.tex:715`). -/
def eulerN : HyperNat := HyperNat.ofSeq (fun n : ℕ ↦ n + 1)

theorem eulerN_def : eulerN = HyperNat.ofSeq (fun n : ℕ ↦ n + 1) := rfl

/-- `eulerN` equals `HyperNat.omega + 1` (`euler.tex:715`). -/
theorem eulerN_eq_omega_add_one : eulerN = HyperNat.omega + 1 := by
  rw [eulerN_def, HyperNat.omega_def, ← HyperNat.ofSeq_one, HyperNat.ofSeq_add]; rfl

/-- `eulerEps` is strictly positive (`euler.tex:700`). -/
theorem eulerEps_pos : 0 < eulerEps := by
  rw [eulerEps_def, ← Hyperreal.coe_zero]
  exact Hyperreal.ofSeq_lt_ofSeq.2 (Filter.Eventually.of_forall fun n ↦ by positivity)

/-- If `(r_n)` converges to `0` in `ℝ`, then `Hyperreal.ofSeq r` is infinitesimal
(`euler.tex:713`). -/
theorem tendsto_zero_ofSeq_mem_infinitesimalSet {r : ℕ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhds 0)) :
    Hyperreal.ofSeq r ∈ infinitesimalSet ℝ* := by
  rw [mem_infinitesimalSet_iff_archimedeanClass_pos]
  exact Hyperreal.archimedeanClassMk_pos_of_tendsto (hr.mono_left Nat.hyperfilter_le_atTop)

/-- `eulerEps` is a nonzero infinitesimal (`euler.tex:700-711`). -/
theorem eulerEps_mem_nonzeroInfinitesimalSet : eulerEps ∈ nonzeroInfinitesimalSet ℝ* := by
  rw [mem_nonzeroInfinitesimalSet_iff_mem_infinitesimalSet]
  refine ⟨?_, eulerEps_pos.ne'⟩
  rw [eulerEps_def]
  have htend : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0))
  exact tendsto_zero_ofSeq_mem_infinitesimalSet htend

/-- `eulerEps ^ 2` is a nonzero infinitesimal (`euler.tex:711-712`). -/
theorem eulerEps_sq_mem_nonzeroInfinitesimalSet : eulerEps ^ 2 ∈ nonzeroInfinitesimalSet ℝ* := by
  rw [mem_nonzeroInfinitesimalSet_iff_mem_infinitesimalSet]
  have heps := (mem_nonzeroInfinitesimalSet_iff_mem_infinitesimalSet).1
    eulerEps_mem_nonzeroInfinitesimalSet
  exact ⟨by rw [sq]; exact infinitesimalSet_mul_mem heps.1 heps.1, pow_ne_zero 2 heps.2⟩

/-- The reciprocal of `eulerEps` is `eulerN` (`euler.tex:715`). -/
theorem eulerEps_inv_eq_eulerN : eulerEps⁻¹ = hyperNatToHyperreal eulerN := by
  rw [eulerEps_def, hyperreal_ofSeq_inv, eulerN_def, hyperNatToHyperreal_ofSeq]
  simp only [one_div, inv_inv]

/-- `eulerN` is infinitely large (`euler.tex:715`). -/
theorem eulerN_mem_infiniteSet : hyperNatToHyperreal eulerN ∈ infiniteSet ℝ* := by
  rw [← eulerEps_inv_eq_eulerN]
  exact inv_mem_infiniteSet_of_mem_nonzeroInfinitesimalSet eulerEps_mem_nonzeroInfinitesimalSet

/-- `eulerN`, `eulerN + 1`, `eulerN ^ 2`, and `hyperFactorial eulerN` are all infinitely large
(`euler.tex:715-716`). -/
theorem eulerN_examples_mem_infiniteSet :
    hyperNatToHyperreal eulerN ∈ infiniteSet ℝ* ∧
    hyperNatToHyperreal (eulerN + 1) ∈ infiniteSet ℝ* ∧
    hyperNatToHyperreal (eulerN ^ 2) ∈ infiniteSet ℝ* ∧
    hyperNatToHyperreal (hyperFactorial eulerN) ∈ infiniteSet ℝ* := by
  have hN : hyperNatToHyperreal eulerN ∈ infiniteSet ℝ* := eulerN_mem_infiniteSet
  have h1 : eulerN ≤ eulerN + 1 := le_add_of_nonneg_right zero_le_one
  have h2 : eulerN ≤ eulerN ^ 2 := by
    rw [eulerN_def, sq, HyperNat.ofSeq_mul, HyperNat.ofSeq_le_iff]
    exact Filter.Eventually.of_forall fun j ↦ Nat.le_mul_self (j + 1)
  have h3 : eulerN ≤ hyperFactorial eulerN := by
    rw [eulerN_def, hyperFactorial_ofSeq, HyperNat.ofSeq_le_iff]
    exact Filter.Eventually.of_forall fun j ↦ Nat.self_le_factorial (j + 1)
  exact ⟨hN, hyperNat_mem_infiniteSet_of_le hN h1, hyperNat_mem_infiniteSet_of_le hN h2,
    hyperNat_mem_infiniteSet_of_le hN h3⟩

/-- A nonstandard natural number `HyperNat.ofSeq n` is infinite iff `{j | M < n j}` lies in the
hyperfilter for every `M : ℕ`. -/
theorem hyperNat_infinite_iff_tendsto_atTop (n : ℕ → ℕ) :
    hyperNatToHyperreal (HyperNat.ofSeq n) ∈ infiniteSet ℝ* ↔
      ∀ M : ℕ, {j : ℕ | M < n j} ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
  rw [mem_infiniteSet_iff, abs_of_nonneg (hyperNatToHyperreal_nonneg _), hyperNatToHyperreal_ofSeq]
  refine forall_congr' fun M ↦ ?_
  rw [show (M : ℝ*) = Hyperreal.ofSeq (fun _ ↦ (M : ℝ)) from rfl, hyperreal_ofSeq_lt_iff]
  simp only [Nat.cast_lt]

/-- A nonstandard natural number `N : HyperNat` is infinite iff `(M : HyperNat) < N` for every
standard natural number `M : ℕ`. -/
theorem hyperNat_infinite_iff_forall_nat_lt (N : HyperNat) :
    hyperNatToHyperreal N ∈ infiniteSet ℝ* ↔ ∀ M : ℕ, (M : HyperNat) < N := by
  rw [mem_infiniteSet_iff, abs_of_nonneg (hyperNatToHyperreal_nonneg N)]
  refine forall_congr' fun M ↦ ?_
  rw [← hyperNatToHyperreal_natCast M, hyperNatToHyperreal_strictMono.lt_iff_lt]

/-- For every nonzero infinitesimal `z`, there exists an infinite `N : HyperNat` such that
`N * z` is assignable (`euler.tex:438, 442`). -/
theorem exists_infinite_hyperNat_mul_assignable {z : ℝ*}
    (hz : z ∈ nonzeroInfinitesimalSet ℝ*) :
    ∃ N : HyperNat,
      hyperNatToHyperreal N ∈ infiniteSet ℝ* ∧
      hyperNatToHyperreal N * z ∈ assignableSet ℝ* := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective z
  have hr_pos : ∀ᶠ j in Filter.hyperfilter ℕ, 0 < |r j| :=
    Hyperreal.ofSeq_lt_ofSeq.1 (abs_pos.mpr hz.2)
  have hr_lt : ∀ m : ℕ, 0 < m → ∀ᶠ j in Filter.hyperfilter ℕ, |r j| < (m : ℝ)⁻¹ :=
    fun m hm ↦ Hyperreal.ofSeq_lt_ofSeq.1 (mem_infinitesimalSet_iff.1 hz.1 m hm)
  refine ⟨HyperNat.ofSeq (fun j ↦ Nat.floor |r j|⁻¹), ?_, ?_⟩
  · rw [hyperNat_infinite_iff_tendsto_atTop]
    intro M
    exact (hr_pos.and (hr_lt (M + 1) (Nat.succ_pos M))).mono fun j ⟨hj_pos, hj_lt⟩ ↦ by
      have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
      have hlt_floor := ((lt_inv_comm₀ hj_pos hM1_pos).1 hj_lt).trans
        (Nat.lt_floor_add_one |r j|⁻¹)
      have hcast : (M : ℝ) + 1 < ((Nat.floor |r j|⁻¹ : ℕ) : ℝ) + 1 := by
        simpa [Nat.cast_add, Nat.cast_one] using hlt_floor
      exact Nat.cast_lt (α := ℝ).1 (by linarith)
  · refine (mem_assignableSet_iff).2 ⟨2, by decide, ?_, ?_⟩
    · rw [show ((2 : ℕ) : ℝ*)⁻¹ = Hyperreal.ofSeq (fun _ ↦ ((2 : ℕ) : ℝ)⁻¹) from rfl,
        show |hyperNatToHyperreal (HyperNat.ofSeq (fun j ↦ Nat.floor |r j|⁻¹)) *
            Hyperreal.ofSeq r| =
          Hyperreal.ofSeq (fun j ↦ |(Nat.floor |r j|⁻¹ : ℝ) * r j|) from rfl,
        hyperreal_ofSeq_lt_iff]
      exact (hr_pos.and (hr_lt 2 (by decide))).mono fun j ⟨hj_pos, hj_half⟩ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hfl : |r j|⁻¹ - 1 < (Nat.floor |r j|⁻¹ : ℝ) := by
          linarith [Nat.lt_floor_add_one |r j|⁻¹]
        have hmul_lt := mul_lt_mul_of_pos_right hfl hj_pos
        have hne : |r j| ≠ 0 := hj_pos.ne'
        have hid : (|r j|⁻¹ - 1) * |r j| = 1 - |r j| := by field_simp
        rw [hid] at hmul_lt
        have h2 : ((2 : ℕ) : ℝ)⁻¹ ≤ 1 - |r j| := by norm_num at hj_half ⊢; linarith
        exact h2.trans_lt hmul_lt
    · rw [show |hyperNatToHyperreal (HyperNat.ofSeq (fun j ↦ Nat.floor |r j|⁻¹)) *
            Hyperreal.ofSeq r| =
          Hyperreal.ofSeq (fun j ↦ |(Nat.floor |r j|⁻¹ : ℝ) * r j|) from rfl,
        show ((2 : ℕ) : ℝ*) = Hyperreal.ofSeq (fun _ ↦ ((2 : ℕ) : ℝ)) from rfl,
        hyperreal_ofSeq_lt_iff]
      refine Filter.Eventually.of_forall fun j ↦ ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      rcases eq_or_ne (r j) 0 with hj0 | hj0
      · simp [hj0]
      · have hj_pos : 0 < |r j| := abs_pos.mpr hj0
        have hmul_le := mul_le_mul_of_nonneg_right
          (Nat.floor_le (inv_nonneg.mpr hj_pos.le)) hj_pos.le
        rw [inv_mul_cancel₀ hj_pos.ne'] at hmul_le
        exact hmul_le.trans_lt (by norm_num)

/-- For every infinitesimal `z`, there exists an infinite `N : HyperNat` such that
`N * z` is finite (`euler.tex:442`). -/
theorem exists_infinite_hyperNat_mul_finite {z : ℝ*}
    (hz : z ∈ infinitesimalSet ℝ*) :
    ∃ N : HyperNat,
      hyperNatToHyperreal N ∈ infiniteSet ℝ* ∧
      hyperNatToHyperreal N * z ∈ finiteSet ℝ* := by
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨eulerN, eulerN_mem_infiniteSet, ?_⟩
    rw [mul_zero]
    exact zero_mem_finiteSet ℝ*
  · obtain ⟨N, hN_inf, hN_ass⟩ := exists_infinite_hyperNat_mul_assignable ⟨hz, hz0⟩
    exact ⟨N, hN_inf, assignableSet_subset_finiteSet ℝ* hN_ass⟩

end CanonicalInfinitesimalsAndNaturals

section HyperrealBinomials

/-- Hyperreal binomial coefficient `hyperChoose N K` for `N K : HyperNat` (`euler.tex:725-728`). -/
def hyperChoose (N K : HyperNat) : HyperNat := Filter.Germ.map₂ Nat.choose N K

theorem hyperChoose_def (N K : HyperNat) :
    hyperChoose N K = Filter.Germ.map₂ Nat.choose N K := rfl

@[simp, grind =]
theorem hyperChoose_ofSeq (n k : ℕ → ℕ) :
    hyperChoose (HyperNat.ofSeq n) (HyperNat.ofSeq k) =
      HyperNat.ofSeq (fun j ↦ Nat.choose (n j) (k j)) := rfl

@[simp, grind =]
theorem hyperChoose_coe (n k : ℕ) :
    hyperChoose (n : HyperNat) (k : HyperNat) = (Nat.choose n k : HyperNat) := rfl

/-- Hyperreal power `x ^ K` with hypernatural exponent `K : HyperNat`. -/
def hyperNatPow (x : ℝ*) (K : HyperNat) : ℝ* := Filter.Germ.map₂ (· ^ ·) x K

theorem hyperNatPow_def (x : ℝ*) (K : HyperNat) :
    hyperNatPow x K = Filter.Germ.map₂ (· ^ ·) x K := rfl

@[simp, grind =]
theorem hyperNatPow_ofSeq (r : ℕ → ℝ) (k : ℕ → ℕ) :
    hyperNatPow (Hyperreal.ofSeq r) (HyperNat.ofSeq k) = Hyperreal.ofSeq (fun j ↦ r j ^ k j) := rfl

theorem hyperNatPow_coe (r : ℝ) (k : ℕ) :
    hyperNatPow (r : ℝ*) (k : HyperNat) = ((r ^ k : ℝ) : ℝ*) := rfl

theorem hyperNatPow_natCast (x : ℝ*) (k : ℕ) : hyperNatPow x (k : HyperNat) = x ^ k := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x; rfl

@[simp, grind =]
theorem hyperNatPow_zero (x : ℝ*) : hyperNatPow x 0 = 1 := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ pow_zero (r j))

@[simp, grind =]
theorem hyperNatPow_one (x : ℝ*) : hyperNatPow x 1 = x := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ pow_one (r j))

/-- Exponent addition rule for `hyperNatPow`. -/
theorem hyperNatPow_add (x : ℝ*) (K L : HyperNat) :
    hyperNatPow x (K + L) = hyperNatPow x K * hyperNatPow x L := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  obtain ⟨l, rfl⟩ := HyperNat.ofSeq_surjective L
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ pow_add (r j) (k j) (l j))

/-- Exponent multiplication rule for `hyperNatPow`. -/
theorem hyperNatPow_mul (x : ℝ*) (K L : HyperNat) :
    hyperNatPow x (K * L) = hyperNatPow (hyperNatPow x K) L := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  obtain ⟨l, rfl⟩ := HyperNat.ofSeq_surjective L
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ pow_mul (r j) (k j) (l j))

/-- Non-negativity of `hyperNatPow` for non-negative bases. -/
theorem hyperNatPow_nonneg {x : ℝ*} (hx : 0 ≤ x) (K : HyperNat) : 0 ≤ hyperNatPow x K := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  rw [hyperNatPow_ofSeq, ← Hyperreal.coe_zero]
  exact Hyperreal.ofSeq_le_ofSeq.2
    ((Hyperreal.ofSeq_le_ofSeq.1 hx).mono fun j hj ↦ pow_nonneg hj (k j))

/-- Strict positivity of `hyperNatPow` for strictly positive bases. -/
theorem hyperNatPow_pos {x : ℝ*} (hx : 0 < x) (K : HyperNat) : 0 < hyperNatPow x K := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  rw [hyperNatPow_ofSeq, ← Hyperreal.coe_zero]
  exact Hyperreal.ofSeq_lt_ofSeq.2
    ((Hyperreal.ofSeq_lt_ofSeq.1 hx).mono fun j hj ↦ pow_pos hj (k j))

/-- Absolute value commutes with `hyperNatPow`. -/
theorem abs_hyperNatPow (x : ℝ*) (K : HyperNat) : |hyperNatPow x K| = hyperNatPow |x| K := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  rw [show |hyperNatPow (Hyperreal.ofSeq r) (HyperNat.ofSeq k)| =
      Hyperreal.ofSeq (fun j ↦ |r j ^ k j|) from rfl,
    show |Hyperreal.ofSeq r| = Hyperreal.ofSeq (fun j ↦ |r j|) from rfl,
    hyperNatPow_ofSeq, hyperreal_ofSeq_eq_iff]
  exact Filter.Eventually.of_forall fun j ↦ abs_pow (r j) (k j)

/-- Symmetry of hyperreal binomial coefficients (`euler.tex:730`). -/
theorem hyperChoose_symm {N K : HyperNat} (hKN : K ≤ N) :
    hyperChoose N K = hyperChoose N (hyperNatSub N K) := by
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  rw [hyperNatSub_ofSeq, hyperChoose_ofSeq, hyperChoose_ofSeq, HyperNat.ofSeq_eq_iff]
  exact (HyperNat.ofSeq_le_iff.1 hKN).mono fun j hj ↦ (Nat.choose_symm hj).symm

/-- Hyperreal binomial coefficients vanish when `N < K`. -/
theorem hyperChoose_eq_zero_of_lt {N K : HyperNat} (hNK : N < K) : hyperChoose N K = 0 := by
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
  rw [hyperChoose_ofSeq, ← HyperNat.ofSeq_zero, HyperNat.ofSeq_eq_iff]
  exact (HyperNat.ofSeq_lt_iff.1 hNK).mono fun j hj ↦ Nat.choose_eq_zero_of_lt hj

/-- For infinite `N : HyperNat` and any `1 ≤ K`, `(N - K) / (K * N) ≈ 1 / K` (`euler.tex:733`). -/
theorem hyper_sub_div_mul_infinitelyClose {N K : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (hK : 1 ≤ K) :
    infinitelyClose
      ((hyperNatToHyperreal N - hyperNatToHyperreal K) /
        (hyperNatToHyperreal K * hyperNatToHyperreal N))
      (1 / hyperNatToHyperreal K) := by
  have hN_ne : hyperNatToHyperreal N ≠ 0 := ne_zero_of_mem_infiniteSet hN
  have hK_ne : hyperNatToHyperreal K ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (by simpa using hyperNatToHyperreal.monotone' hK)).ne'
  rw [infinitelyClose_def,
    show (hyperNatToHyperreal N - hyperNatToHyperreal K) /
        (hyperNatToHyperreal K * hyperNatToHyperreal N) -
      1 / hyperNatToHyperreal K = -(hyperNatToHyperreal N)⁻¹ by field_simp; ring]
  exact neg_mem_infinitesimalSet (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hN).1

private theorem hypernat_eq_natCast_of_lt :
    ∀ (m : ℕ) (K : HyperNat), K < (m : HyperNat) → ∃ k : ℕ, K = (k : HyperNat)
  | 0, K, hK => False.elim ((zero_le (a := K)).not_gt hK)
  | m + 1, K, hK => by
      obtain ⟨s, rfl⟩ := HyperNat.ofSeq_surjective K
      have hlt : ∀ᶠ j in Filter.hyperfilter ℕ, s j < m ∨ s j = m := by
        rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff] at hK
        exact hK.mono fun j hj ↦ Nat.lt_succ_iff_lt_or_eq.1 hj
      rcases (Filter.hyperfilter ℕ).eventually_or.1 hlt with hm | hm
      · exact hypernat_eq_natCast_of_lt m (HyperNat.ofSeq s)
          (by rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_lt_iff]; exact hm)
      · exact ⟨m, by rw [HyperNat.ofSeq_natCast, HyperNat.ofSeq_eq_iff]; exact hm⟩

private theorem nat_choose_div_pow_eq {n k : ℕ} (hkn : k ≤ n) (hn : 1 ≤ n) :
    ((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k =
      (Nat.factorial k : ℝ)⁻¹ * ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hprod :
      ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) =
        ((Nat.descFactorial n k : ℕ) : ℝ) / (n : ℝ) ^ k := by
    have hcongr :
        ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n : ℝ)) =
          ∏ i ∈ Finset.range k, (((n - i : ℕ) : ℝ) / (n : ℝ)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [Nat.cast_sub (hi.le.trans hkn), one_sub_div hn_ne]
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range n k]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose n k, Nat.cast_mul]
  field_simp

private theorem nat_choose_div_pow_le {n k : ℕ} (hn : 1 ≤ n) :
    ((Nat.choose n k : ℕ) : ℝ) / (n : ℝ) ^ k ≤ (Nat.factorial k : ℝ)⁻¹ := by
  rcases lt_or_ge n k with hnk | hkn
  · rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_div]
    positivity
  · have hdesc_le : Nat.descFactorial n k ≤ n ^ k := by
      rw [Nat.descFactorial_eq_prod_range]
      calc ∏ i ∈ Finset.range k, (n - i) ≤ ∏ _ ∈ Finset.range k, n :=
            Finset.prod_le_prod fun i _ ↦ Nat.sub_le n i
        _ = n ^ k := by simp
    have hmul : (Nat.factorial k : ℝ) * ((Nat.choose n k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k ▸ hdesc_le)
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have hk_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
    rw [div_le_iff₀ hn_pos]
    calc
      ((Nat.choose n k : ℕ) : ℝ) =
          (Nat.factorial k : ℝ)⁻¹ * ((Nat.factorial k : ℝ) * ((Nat.choose n k : ℕ) : ℝ)) := by
        field_simp
      _ ≤ (Nat.factorial k : ℝ)⁻¹ * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hk_pos.le)

private theorem prod_one_sub_nat_div_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) :
    ∀ m : ℕ,
      infinitelyClose
        (∏ i ∈ Finset.range m, (1 - (i : ℝ*) / hyperNatToHyperreal N)) 1
  | 0 => by simp
  | m + 1 => by
      rw [Finset.prod_range_succ]
      have hih := prod_one_sub_nat_div_infinitelyClose hN m
      have hih_fin :
          (∏ i ∈ Finset.range m, (1 - (i : ℝ*) / hyperNatToHyperreal N)) ∈ finiteSet ℝ* := by
        rw [show (∏ i ∈ Finset.range m, (1 - (i : ℝ*) / hyperNatToHyperreal N)) =
            1 + ((∏ i ∈ Finset.range m, (1 - (i : ℝ*) / hyperNatToHyperreal N)) - 1) by ring]
        exact finiteSet_add_mem (one_mem_finiteSet ℝ*)
          (infinitesimalSet_subset_finiteSet ℝ* hih)
      have hterm_inf : (m : ℝ*) / hyperNatToHyperreal N ∈ infinitesimalSet ℝ* := by
        rw [div_eq_mul_inv, mul_comm]
        exact infinitesimalSet_mul_finite_mem
          (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hN).1
          (natCast_mem_finiteSet ℝ* m)
      have hterm_close : infinitelyClose (1 - (m : ℝ*) / hyperNatToHyperreal N) 1 := by
        rw [infinitelyClose_def, show (1 - (m : ℝ*) / hyperNatToHyperreal N) - 1 =
          -((m : ℝ*) / hyperNatToHyperreal N) by ring]
        exact neg_mem_infinitesimalSet hterm_inf
      have hterm_fin : (1 - (m : ℝ*) / hyperNatToHyperreal N) ∈ finiteSet ℝ* :=
        finiteSet_sub_mem (one_mem_finiteSet ℝ*)
          (infinitesimalSet_subset_finiteSet ℝ* hterm_inf)
      simpa using infinitelyClose_mul_of_finite hih hterm_close hih_fin hterm_fin

private theorem ofSeq_prod_one_sub_div_eq (n : ℕ → ℕ) :
    ∀ k : ℕ,
      Hyperreal.ofSeq (fun j ↦ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n j : ℝ))) =
        ∏ i ∈ Finset.range k,
          (1 - (i : ℝ*) / hyperNatToHyperreal (HyperNat.ofSeq n))
  | 0 => by simp; rfl
  | k + 1 => by
      simp_rw [Finset.prod_range_succ]
      rw [← hyperreal_ofSeq_mul, ofSeq_prod_one_sub_div_eq n k]
      rfl

private theorem hyperChoose_div_pow_infinitelyClose_nat {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (k : ℕ) :
    infinitelyClose
      ((hyperNatToHyperreal (hyperChoose N (k : HyperNat))) /
        hyperNatPow (hyperNatToHyperreal N) (k : HyperNat))
      (1 / hyperNatToHyperreal (hyperFactorial (k : HyperNat))) := by
  rw [hyperNatPow_natCast, hyperFactorial_coe, hyperNatToHyperreal_natCast]
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  have hlt : ∀ᶠ j in Filter.hyperfilter ℕ, max k 1 < n j :=
    (hyperNat_infinite_iff_tendsto_atTop n).1 hN (max k 1)
  have hprod_eq :
      (Hyperreal.ofSeq (fun j ↦ (Nat.choose (n j) k : ℝ))) /
          (hyperNatToHyperreal (HyperNat.ofSeq n)) ^ k =
        ((Nat.factorial k : ℝ) : ℝ*)⁻¹ *
          ∏ i ∈ Finset.range k,
            (1 - (i : ℝ*) / hyperNatToHyperreal (HyperNat.ofSeq n)) := by
    rw [← ofSeq_prod_one_sub_div_eq n k,
      show (Hyperreal.ofSeq (fun j ↦ (Nat.choose (n j) k : ℝ))) /
          (hyperNatToHyperreal (HyperNat.ofSeq n)) ^ k =
        Hyperreal.ofSeq (fun j ↦ ((Nat.choose (n j) k : ℕ) : ℝ) / (n j : ℝ) ^ k) from rfl,
      show ((Nat.factorial k : ℝ) : ℝ*)⁻¹ *
          Hyperreal.ofSeq (fun j ↦ ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n j : ℝ))) =
        Hyperreal.ofSeq (fun j ↦ (Nat.factorial k : ℝ)⁻¹ *
          ∏ i ∈ Finset.range k, (1 - (i : ℝ) / (n j : ℝ))) from rfl,
      hyperreal_ofSeq_eq_iff]
    exact Filter.Eventually.mono hlt fun _ hj ↦
      nat_choose_div_pow_eq ((le_max_left k 1).trans hj.le) ((le_max_right k 1).trans hj.le)
  have hchoose_eq :
      hyperNatToHyperreal (hyperChoose (HyperNat.ofSeq n) (k : HyperNat)) =
        Hyperreal.ofSeq (fun j ↦ (Nat.choose (n j) k : ℝ)) := by
    rw [HyperNat.ofSeq_natCast k, hyperChoose_ofSeq, hyperNatToHyperreal_ofSeq]
  rw [hchoose_eq, hprod_eq]
  have hk_ass : ((Nat.factorial k : ℝ) : ℝ*)⁻¹ ∈ assignableSet ℝ* :=
    assignableSet_inv_mem (pos_natCast_mem_assignableSet ℝ* (Nat.factorial_pos k))
  have hprod_close := prod_one_sub_nat_div_infinitelyClose hN k
  have hprod_fin :
      (∏ i ∈ Finset.range k, (1 - (i : ℝ*) / hyperNatToHyperreal (HyperNat.ofSeq n))) ∈
        finiteSet ℝ* := by
    rw [show (∏ i ∈ Finset.range k, (1 - (i : ℝ*) / hyperNatToHyperreal (HyperNat.ofSeq n))) =
        1 + ((∏ i ∈ Finset.range k,
          (1 - (i : ℝ*) / hyperNatToHyperreal (HyperNat.ofSeq n))) - 1) by ring]
    exact finiteSet_add_mem (one_mem_finiteSet ℝ*)
      (infinitesimalSet_subset_finiteSet ℝ* hprod_close)
  have hmul := infinitelyClose_mul_of_finite
    (infinitelyClose_refl ((Nat.factorial k : ℝ) : ℝ*)⁻¹)
    hprod_close (assignableSet_subset_finiteSet ℝ* hk_ass) hprod_fin
  have hrhs : ((Nat.factorial k : ℝ) : ℝ*)⁻¹ * 1 = 1 / ((Nat.factorial k : ℕ) : ℝ*) := by
    simp [one_div]
    rfl
  rwa [hrhs] at hmul

/-- For infinite `N : HyperNat` and any `K : HyperNat` (finite or infinite),
`choose N K / N ^ K ≈ 1 / K!` (`euler.tex:733`). -/
theorem hyperChoose_div_pow_infinitelyClose {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (K : HyperNat) :
    infinitelyClose
      ((hyperNatToHyperreal (hyperChoose N K)) / hyperNatPow (hyperNatToHyperreal N) K)
      (1 / hyperNatToHyperreal (hyperFactorial K)) := by
  rcases trichotomy_orderedField (hyperNatToHyperreal K) with hK | hK | hK
  · obtain ⟨m, hm⟩ := mem_finiteSet_iff.1 (infinitesimalSet_subset_finiteSet ℝ* hK)
    rw [abs_of_nonneg (hyperNatToHyperreal_nonneg K), ← hyperNatToHyperreal_natCast m,
      hyperNatToHyperreal_strictMono.lt_iff_lt] at hm
    obtain ⟨k, rfl⟩ := hypernat_eq_natCast_of_lt m K hm
    exact hyperChoose_div_pow_infinitelyClose_nat hN k
  · obtain ⟨m, hm⟩ := mem_finiteSet_iff.1 (assignableSet_subset_finiteSet ℝ* hK)
    rw [abs_of_nonneg (hyperNatToHyperreal_nonneg K), ← hyperNatToHyperreal_natCast m,
      hyperNatToHyperreal_strictMono.lt_iff_lt] at hm
    obtain ⟨k, rfl⟩ := hypernat_eq_natCast_of_lt m K hm
    exact hyperChoose_div_pow_infinitelyClose_nat hN k
  · obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
    obtain ⟨k, rfl⟩ := HyperNat.ofSeq_surjective K
    set X : ℝ* :=
      (hyperNatToHyperreal (hyperChoose (HyperNat.ofSeq n) (HyperNat.ofSeq k))) /
        hyperNatPow (hyperNatToHyperreal (HyperNat.ofSeq n)) (HyperNat.ofSeq k)
    set Y : ℝ* := 1 / hyperNatToHyperreal (hyperFactorial (HyperNat.ofSeq k))
    have hn1 : ∀ᶠ j in Filter.hyperfilter ℕ, 1 ≤ n j :=
      Filter.Eventually.mono ((hyperNat_infinite_iff_tendsto_atTop n).1 hN 0) fun _ hj ↦ hj
    have hX_eq :
        X = Hyperreal.ofSeq (fun j ↦ ((Nat.choose (n j) (k j) : ℕ) : ℝ) / (n j : ℝ) ^ k j) :=
      rfl
    have hY_eq :
        Y = Hyperreal.ofSeq (fun j ↦ (Nat.factorial (k j) : ℝ)⁻¹) := by
      dsimp only [Y]
      rw [hyperFactorial_ofSeq, hyperNatToHyperreal_ofSeq, one_div]
      rfl
    have hX_nonneg : 0 ≤ X := by
      rw [hX_eq, show (0 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ 0) from rfl, Hyperreal.ofSeq_le_ofSeq]
      exact Filter.Eventually.of_forall fun j ↦ by positivity
    have hXY : X ≤ Y := by
      rw [hX_eq, hY_eq, Hyperreal.ofSeq_le_ofSeq]
      exact Filter.Eventually.mono hn1 fun _ hj ↦ nat_choose_div_pow_le hj
    have habs : |X - Y| ≤ |Y| := by
      rw [abs_of_nonpos (sub_nonpos.mpr hXY), abs_of_nonneg (hX_nonneg.trans hXY), neg_sub]
      linarith
    have hK_le_fact : HyperNat.ofSeq k ≤ hyperFactorial (HyperNat.ofSeq k) := by
      rw [hyperFactorial_ofSeq, HyperNat.ofSeq_le_iff]
      exact Filter.Eventually.of_forall fun j ↦ Nat.self_le_factorial (k j)
    have hfact_inf := hyperNat_mem_infiniteSet_of_le hK hK_le_fact
    have hY_inf : Y ∈ infinitesimalSet ℝ* := by
      rw [show Y = (hyperNatToHyperreal (hyperFactorial (HyperNat.ofSeq k)))⁻¹ from one_div _]
      exact (inv_mem_nonzeroInfinitesimalSet_of_mem_infiniteSet hfact_inf).1
    exact mem_infinitesimalSet_of_abs_le hY_inf habs

end HyperrealBinomials

section StarMapsAndTrig

/-- Nonstandard `*`-extension `f* : ℝ* → ℝ*` of a real function `f : ℝ → ℝ`
(`euler.tex:735-737`). -/
def starMap (f : ℝ → ℝ) : ℝ* → ℝ* := Filter.Germ.map f

theorem starMap_def (f : ℝ → ℝ) : starMap f = Filter.Germ.map f := rfl

@[simp, grind =]
theorem starMap_ofSeq (f : ℝ → ℝ) (r : ℕ → ℝ) :
    starMap f (Hyperreal.ofSeq r) = Hyperreal.ofSeq (fun j ↦ f (r j)) := rfl

@[simp, grind =]
theorem starMap_coe (f : ℝ → ℝ) (r : ℝ) : starMap f (r : ℝ*) = (f r : ℝ*) := rfl

/-- Nonstandard sine `sin* : ℝ* → ℝ*` (`euler.tex:743`). -/
def starSin : ℝ* → ℝ* := starMap Real.sin

theorem starSin_def : starSin = starMap Real.sin := rfl

@[simp, grind =]
theorem starSin_ofSeq (r : ℕ → ℝ) :
    starSin (Hyperreal.ofSeq r) = Hyperreal.ofSeq (fun j ↦ Real.sin (r j)) := rfl

@[simp, grind =]
theorem starSin_coe (r : ℝ) : starSin (r : ℝ*) = (Real.sin r : ℝ*) := rfl

/-- Nonstandard cosine `cos* : ℝ* → ℝ*` (`euler.tex:743`). -/
def starCos : ℝ* → ℝ* := starMap Real.cos

theorem starCos_def : starCos = starMap Real.cos := rfl

@[simp, grind =]
theorem starCos_ofSeq (r : ℕ → ℝ) :
    starCos (Hyperreal.ofSeq r) = Hyperreal.ofSeq (fun j ↦ Real.cos (r j)) := rfl

@[simp, grind =]
theorem starCos_coe (r : ℝ) : starCos (r : ℝ*) = (Real.cos r : ℝ*) := rfl

/-- Nonstandard exponential `exp* : ℝ* → ℝ*`. -/
def starExp : ℝ* → ℝ* := starMap Real.exp

theorem starExp_def : starExp = starMap Real.exp := rfl

@[simp, grind =]
theorem starExp_ofSeq (r : ℕ → ℝ) :
    starExp (Hyperreal.ofSeq r) = Hyperreal.ofSeq (fun j ↦ Real.exp (r j)) := rfl

@[simp, grind =]
theorem starExp_coe (r : ℝ) : starExp (r : ℝ*) = (Real.exp r : ℝ*) := rfl

/-- Hyperreal power `a ^ x` for `a x : ℝ*` (`euler.tex:750-754`). -/
def hyperPow (a x : ℝ*) : ℝ* := Filter.Germ.map₂ (· ^ ·) a x

theorem hyperPow_def (a x : ℝ*) : hyperPow a x = Filter.Germ.map₂ (· ^ ·) a x := rfl

@[simp, grind =]
theorem hyperPow_ofSeq (a r : ℕ → ℝ) :
    hyperPow (Hyperreal.ofSeq a) (Hyperreal.ofSeq r) = Hyperreal.ofSeq (fun j ↦ a j ^ r j) := rfl

@[simp, grind =]
theorem hyperPow_coe (a r : ℝ) : hyperPow (a : ℝ*) (r : ℝ*) = ((a ^ r : ℝ) : ℝ*) := rfl

/-- Oddness of `starSin`. -/
theorem starSin_neg (x : ℝ*) : starSin (-x) = -starSin x := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ Real.sin_neg (r j))

/-- Evenness of `starCos`. -/
theorem starCos_neg (x : ℝ*) : starCos (-x) = starCos x := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ Real.cos_neg (r j))

/-- Hyperreal Pythagorean identity `(sin* x)^2 + (cos* x)^2 = 1` (`euler.tex:746`). -/
theorem starSin_sq_add_starCos_sq (x : ℝ*) : (starSin x) ^ 2 + (starCos x) ^ 2 = 1 := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ Real.sin_sq_add_cos_sq (r j))

/-- Universal bound `|sin* x| ≤ 1` (`euler.tex:759`). -/
theorem abs_starSin_le_one (x : ℝ*) : |starSin x| ≤ 1 := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun j ↦ Real.abs_sin_le_one (r j))

private theorem abs_starSin_le_abs (x : ℝ*) : |starSin x| ≤ |x| := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun _ ↦ Real.abs_sin_le_abs)

/-- Universal bound `|cos* x| ≤ 1`. -/
theorem abs_starCos_le_one (x : ℝ*) : |starCos x| ≤ 1 := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun j ↦ Real.abs_cos_le_one (r j))

/-- Strict positivity of `starExp x`. -/
theorem starExp_pos (x : ℝ*) : 0 < starExp x := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  exact Filter.Germ.coe_lt.2 (Filter.Eventually.of_forall fun j ↦ Real.exp_pos (r j))

/-- Multiplicativity of `starExp`. -/
theorem starExp_add (x y : ℝ*) : starExp (x + y) = starExp x * starExp y := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective y
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ Real.exp_add (r j) (s j))

/-- Product-base identity `(a * b) ^ x = a ^ x * b ^ x` for positive `a, b : ℝ*`
(`euler.tex:756`). -/
theorem hyperPow_mul {a b : ℝ*} (ha : 0 < a) (hb : 0 < b) (x : ℝ*) :
    hyperPow (a * b) x = hyperPow a x * hyperPow b x := by
  obtain ⟨sa, rfl⟩ := Hyperreal.ofSeq_surjective a
  obtain ⟨sb, rfl⟩ := Hyperreal.ofSeq_surjective b
  obtain ⟨sx, rfl⟩ := Hyperreal.ofSeq_surjective x
  rw [hyperreal_ofSeq_mul, hyperPow_ofSeq, hyperPow_ofSeq, hyperPow_ofSeq,
    hyperreal_ofSeq_mul, hyperreal_ofSeq_eq_iff]
  have ha' : ∀ᶠ j in Filter.hyperfilter ℕ, 0 < sa j := Hyperreal.ofSeq_lt_ofSeq.1 ha
  have hb' : ∀ᶠ j in Filter.hyperfilter ℕ, 0 < sb j := Hyperreal.ofSeq_lt_ofSeq.1 hb
  exact (ha'.and hb').mono fun _ ⟨haj, hbj⟩ ↦ Real.mul_rpow haj.le hbj.le

/-- Exponent-addition identity `a ^ (x + y) = a ^ x * a ^ y` for positive `a : ℝ*`
(`euler.tex:756`). -/
theorem hyperPow_add {a : ℝ*} (ha : 0 < a) (x y : ℝ*) :
    hyperPow a (x + y) = hyperPow a x * hyperPow a y := by
  obtain ⟨sa, rfl⟩ := Hyperreal.ofSeq_surjective a
  obtain ⟨sx, rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨sy, rfl⟩ := Hyperreal.ofSeq_surjective y
  rw [hyperreal_ofSeq_add, hyperPow_ofSeq, hyperPow_ofSeq, hyperPow_ofSeq,
    hyperreal_ofSeq_mul, hyperreal_ofSeq_eq_iff]
  have ha' : ∀ᶠ j in Filter.hyperfilter ℕ, 0 < sa j := Hyperreal.ofSeq_lt_ofSeq.1 ha
  exact ha'.mono fun j haj ↦ Real.rpow_add haj (sx j) (sy j)

private theorem infinitelyClose_real_iff_tendsto {x : ℝ*} {r : ℝ} :
    infinitelyClose x (r : ℝ*) ↔ x.Tendsto (nhds r) := by
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective x
  rw [Hyperreal.tendsto_ofSeq, Metric.tendsto_nhds]
  constructor
  · intro hx δ hδ
    obtain ⟨n, hnδ⟩ := exists_nat_one_div_lt hδ
    have hlt' : ∀ᶠ j in Filter.hyperfilter ℕ, |s j - r| < ((n + 1 : ℕ) : ℝ)⁻¹ :=
      Hyperreal.ofSeq_lt_ofSeq.1 (infinitelyClose_iff.1 hx (n + 1) (Nat.succ_pos n))
    exact hlt'.mono fun j hj ↦ by rw [Real.dist_eq]; exact hj.trans (by simpa [one_div] using hnδ)
  · intro h
    rw [infinitelyClose_def, mem_infinitesimalSet_iff_archimedeanClass_pos]
    refine Hyperreal.archimedeanClassMk_pos_of_tendsto ?_
    rw [show Hyperreal.ofSeq s - (r : ℝ*) = Hyperreal.ofSeq (fun j ↦ s j - r) from rfl,
      Hyperreal.tendsto_ofSeq, Metric.tendsto_nhds]
    intro δ hδ
    exact (h δ hδ).mono fun j hj ↦ by simpa [Real.dist_eq] using hj

/-- Continuity transfer: if `f : ℝ → ℝ` is continuous at `r` and `x ≈ r`, then `f* x ≈ f r`
(`euler.tex:764`). -/
theorem starMap_infinitelyClose_of_continuousAt {f : ℝ → ℝ} {r : ℝ} {x : ℝ*}
    (hf : ContinuousAt f r) (hx : infinitelyClose x (r : ℝ*)) :
    infinitelyClose (starMap f x) (f r : ℝ*) := by
  rw [infinitelyClose_real_iff_tendsto] at hx ⊢
  exact Hyperreal.stdPart_map hf hx

/-- For any infinitesimal `z : ℝ*`, `sin* z` is infinitesimal (`euler.tex:764`). -/
theorem starSin_infinitesimal {z : ℝ*} (hz : z ∈ infinitesimalSet ℝ*) :
    starSin z ∈ infinitesimalSet ℝ* := by
  have hz' : infinitelyClose z (0 : ℝ*) := by rw [infinitelyClose_def, sub_zero]; exact hz
  have hsin := starMap_infinitelyClose_of_continuousAt Real.continuous_sin.continuousAt hz'
  rwa [infinitelyClose_def, Real.sin_zero, Hyperreal.coe_zero, sub_zero] at hsin

private theorem starSin_surjOn_Icc {y : ℝ*} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ x : ℝ*, 0 ≤ x ∧ x ≤ ((Real.pi / 2 : ℝ) : ℝ*) ∧ starSin x = y := by
  refine ⟨starMap Real.arcsin y, ?_, ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective y
    exact Hyperreal.ofSeq_le_ofSeq.2
      ((Hyperreal.ofSeq_le_ofSeq.1 hy0).mono fun _ hj ↦ Real.arcsin_nonneg.2 hj)
  · obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective y
    exact Hyperreal.ofSeq_le_ofSeq.2
      (Filter.Eventually.of_forall fun j ↦ Real.arcsin_le_pi_div_two (r j))
  · obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective y
    rw [starMap_ofSeq, starSin_ofSeq, hyperreal_ofSeq_eq_iff]
    exact ((Hyperreal.ofSeq_le_ofSeq.1 hy0).and (Hyperreal.ofSeq_le_ofSeq.1 hy1)).mono
      fun _ ⟨h0, h1⟩ ↦ Real.sin_arcsin (by linarith) h1

private theorem starSin_injOn_Icc {x₁ x₂ : ℝ*}
    (hx₁_lo : (-(Real.pi / 2 : ℝ) : ℝ*) ≤ x₁) (hx₁_hi : x₁ ≤ ((Real.pi / 2 : ℝ) : ℝ*))
    (hx₂_lo : (-(Real.pi / 2 : ℝ) : ℝ*) ≤ x₂) (hx₂_hi : x₂ ≤ ((Real.pi / 2 : ℝ) : ℝ*))
    (hsin : starSin x₁ = starSin x₂) : x₁ = x₂ := by
  obtain ⟨r₁, rfl⟩ := Hyperreal.ofSeq_surjective x₁
  obtain ⟨r₂, rfl⟩ := Hyperreal.ofSeq_surjective x₂
  have hsin' : ∀ᶠ j in Filter.hyperfilter ℕ, Real.sin (r₁ j) = Real.sin (r₂ j) :=
    Filter.Germ.coe_eq.1 hsin
  rw [hyperreal_ofSeq_eq_iff]
  exact (((Hyperreal.ofSeq_le_ofSeq.1 hx₁_lo).and (Hyperreal.ofSeq_le_ofSeq.1 hx₁_hi)).and
    (((Hyperreal.ofSeq_le_ofSeq.1 hx₂_lo).and (Hyperreal.ofSeq_le_ofSeq.1 hx₂_hi)).and
      hsin')).mono fun _ ⟨h1, h2, hs⟩ ↦ Real.injOn_sin h1 h2 hs

private theorem starSin_notMem_assignableSet_of_nonneg {z : ℝ*}
    (hz : z ∈ infinitesimalSet ℝ*) (hzsin : 0 ≤ starSin z) :
    starSin z ∉ assignableSet ℝ* := by
  intro hassign
  obtain ⟨x, hx0, hx_hi, hsin⟩ := starSin_surjOn_Icc hzsin (abs_le.1 (abs_starSin_le_one z)).2
  have hz_pi : |z| < ((Real.pi / 2 : ℝ) : ℝ*) :=
    (mem_infinitesimalSet_iff.1 hz 2 (by decide)).trans_le
      ((by norm_num : ((2 : ℕ) : ℝ*)⁻¹ ≤ (1 : ℝ*)).trans
        (Hyperreal.coe_le_coe.2 Real.one_le_pi_div_two))
  have hz_bounds := abs_lt.1 hz_pi
  have hx_lo : (-(Real.pi / 2 : ℝ) : ℝ*) ≤ x :=
    (Hyperreal.coe_le_coe.2 (neg_nonpos.2 Real.pi_div_two_pos.le)).trans hx0
  have hx_fin : x ∈ finiteSet ℝ* := by
    refine (mem_finiteSet_iff).2 ⟨3, ?_⟩
    rw [abs_of_nonneg hx0]
    exact hx_hi.trans_lt ((Hyperreal.coe_le_coe.2 Real.pi_div_two_le_two).trans_lt
      (by norm_num : ((2 : ℝ) : ℝ*) < ((3 : ℕ) : ℝ*)))
  have hx_not_inf : x ∉ infinitesimalSet ℝ* := by
    intro hx_inf
    have hsin_inf := mem_infinitesimalSet_of_abs_le hx_inf (abs_starSin_le_abs x)
    rw [hsin] at hsin_inf
    rw [assignableSet_eq_finiteSet_sdiff_infinitesimalSet ℝ*] at hassign
    exact hassign.2 hsin_inf
  have hzx : z = x := starSin_injOn_Icc hz_bounds.1.le hz_bounds.2.le hx_lo hx_hi hsin.symm
  rw [hzx] at hz
  exact hx_not_inf hz

/-- For any infinitesimal `z : ℝ*`, `sin* z` is not assignable (`euler.tex:759-762`). -/
theorem starSin_notMem_assignableSet {z : ℝ*} (hz : z ∈ infinitesimalSet ℝ*) :
    starSin z ∉ assignableSet ℝ* := by
  rcases le_total 0 (starSin z) with hnonneg | hnonpos
  · exact starSin_notMem_assignableSet_of_nonneg hz hnonneg
  · intro hassign
    exact starSin_notMem_assignableSet_of_nonneg (neg_mem_infinitesimalSet hz)
      (by rw [starSin_neg]; exact neg_nonneg.2 hnonpos)
      (by rw [starSin_neg]; exact neg_mem_assignableSet hassign)

/-- For any infinitesimal `z : ℝ*`, `cos* z ≈ 1` (`euler.tex:766`). -/
theorem starCos_infinitelyClose_one {z : ℝ*} (hz : z ∈ infinitesimalSet ℝ*) :
    infinitelyClose (starCos z) 1 := by
  have hz_pi : |z| < ((Real.pi / 2 : ℝ) : ℝ*) :=
    (mem_infinitesimalSet_iff.1 hz 2 (by decide)).trans_le
      ((by norm_num : ((2 : ℕ) : ℝ*)⁻¹ ≤ (1 : ℝ*)).trans
        (Hyperreal.coe_le_coe.2 Real.one_le_pi_div_two))
  have hcos_pos : 0 < starCos z := by
    obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective z
    have hr := Hyperreal.ofSeq_lt_ofSeq.1 hz_pi
    rw [starCos_ofSeq, show (0 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ 0) from rfl,
      Hyperreal.ofSeq_lt_ofSeq]
    exact hr.mono fun _ hj ↦ Real.cos_pos_of_mem_Ioo (abs_lt.1 hj)
  have hadd_ass : starCos z + 1 ∈ assignableSet ℝ* := by
    refine (mem_assignableSet_iff).2 ⟨3, by decide, ?_, ?_⟩
    · rw [abs_of_pos (by positivity)]; linarith [(by norm_num : ((3 : ℕ) : ℝ*)⁻¹ < 1)]
    · rw [abs_of_pos (by positivity)]
      linarith [(abs_le.1 (abs_starCos_le_one z)).2, (by norm_num : (2 : ℝ*) < ((3 : ℕ) : ℝ*))]
  have hadd_ne : starCos z + 1 ≠ 0 := ne_zero_of_mem_assignableSet hadd_ass
  have hpyth : (starSin z) ^ 2 + (starCos z) ^ 2 = 1 := starSin_sq_add_starCos_sq z
  have heq : starCos z - 1 = (-(starSin z) ^ 2) * (starCos z + 1)⁻¹ := by
    have hdiff : (starCos z - 1) * (starCos z + 1) = -(starSin z) ^ 2 := by
      calc (starCos z - 1) * (starCos z + 1) = (starCos z) ^ 2 - 1 := by ring
        _ = -(starSin z) ^ 2 := by rw [← hpyth]; ring
    field_simp
    exact hdiff
  rw [infinitelyClose_def, heq]
  have hsin_inf : starSin z ∈ infinitesimalSet ℝ* := starSin_infinitesimal hz
  exact infinitesimalSet_mul_assignable_mem
    (neg_mem_infinitesimalSet (by rw [sq]; exact infinitesimalSet_mul_mem hsin_inf hsin_inf))
    (assignableSet_inv_mem hadd_ass)

private theorem abs_sub_starSin_le (z : ℝ*) : |z - starSin z| ≤ |z| ^ 3 / 6 := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective z
  exact Filter.Germ.coe_le.2 (Filter.Eventually.of_forall fun j ↦ Real.abs_sub_sin_le (r j))

/-- For any infinitesimal `z : ℝ*`, `sin* z ≈ z` (`euler.tex:441`). -/
theorem starSin_infinitelyClose_self {z : ℝ*} (hz : z ∈ infinitesimalSet ℝ*) :
    infinitelyClose (starSin z) z := by
  rw [infinitelyClose_def]
  have habs_inf : |z| ∈ infinitesimalSet ℝ* := abs_mem_infinitesimalSet hz
  have hsixth_fin : (6 : ℝ*)⁻¹ ∈ finiteSet ℝ* := by simpa using coe_mem_finiteSet (6⁻¹)
  have hcube_inf : |z| ^ 3 / 6 ∈ infinitesimalSet ℝ* := by
    rw [div_eq_mul_inv, pow_three]
    exact infinitesimalSet_mul_finite_mem
      (infinitesimalSet_mul_mem habs_inf (infinitesimalSet_mul_mem habs_inf habs_inf)) hsixth_fin
  exact mem_infinitesimalSet_of_abs_le hcube_inf
    (by rw [abs_sub_comm]; exact (abs_sub_starSin_le z).trans (le_abs_self _))

/-- For any nonzero infinitesimal `z : ℝ*`, `sin* z / z ≈ 1`. -/
theorem starSin_div_infinitelyClose_one {z : ℝ*} (hz : z ∈ nonzeroInfinitesimalSet ℝ*) :
    infinitelyClose (starSin z / z) 1 := by
  have hz' := (mem_nonzeroInfinitesimalSet_iff_mem_infinitesimalSet).1 hz
  have hz_abs_pos : 0 < |z| := abs_pos.mpr hz'.2
  have hz0 : z ≠ 0 := hz'.2
  rw [infinitelyClose_def, show starSin z / z - 1 = (starSin z - z) / z by field_simp]
  have hle : |z - starSin z| / |z| ≤ |z| ^ 2 / 6 := by
    rw [div_le_iff₀ hz_abs_pos]
    calc |z - starSin z| ≤ |z| ^ 3 / 6 := abs_sub_starSin_le z
      _ = (|z| ^ 2 / 6) * |z| := by ring
  have hsixth_fin : (6 : ℝ*)⁻¹ ∈ finiteSet ℝ* := by simpa using coe_mem_finiteSet (6⁻¹)
  have hsq_inf : |z| ^ 2 / 6 ∈ infinitesimalSet ℝ* := by
    rw [div_eq_mul_inv, sq]
    have habs_inf : |z| ∈ infinitesimalSet ℝ* := abs_mem_infinitesimalSet hz'.1
    exact infinitesimalSet_mul_finite_mem (infinitesimalSet_mul_mem habs_inf habs_inf) hsixth_fin
  refine mem_infinitesimalSet_of_abs_le hsq_inf ?_
  rw [abs_div, abs_sub_comm]
  exact hle.trans (le_abs_self _)

end StarMapsAndTrig

section HyperfiniteGeometricSums

/-- Hyperfinite geometric sum `∑_{i=0}^N a^i` for `a : ℝ*` and `N : HyperNat`
(`euler.tex:772, 794`). -/
def hyperGeomSum (a : ℝ*) (N : HyperNat) : ℝ* :=
  Filter.Germ.map₂ (fun (r : ℝ) (n : ℕ) ↦ ∑ i ∈ Finset.range (n + 1), r ^ i) a N

theorem hyperGeomSum_def (a : ℝ*) (N : HyperNat) :
    hyperGeomSum a N =
      Filter.Germ.map₂ (fun (r : ℝ) (n : ℕ) ↦ ∑ i ∈ Finset.range (n + 1), r ^ i) a N := rfl

@[simp, grind =]
theorem hyperGeomSum_ofSeq (r : ℕ → ℝ) (n : ℕ → ℕ) :
    hyperGeomSum (Hyperreal.ofSeq r) (HyperNat.ofSeq n) =
      Hyperreal.ofSeq (fun j ↦ ∑ i ∈ Finset.range (n j + 1), r j ^ i) := rfl

theorem hyperGeomSum_coe (r : ℝ) (n : ℕ) :
    hyperGeomSum (r : ℝ*) (n : HyperNat) =
      ((∑ i ∈ Finset.range (n + 1), r ^ i : ℝ) : ℝ*) := rfl

@[simp, grind =]
theorem hyperGeomSum_zero (a : ℝ*) : hyperGeomSum a 0 = 1 := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective a
  exact congrArg Filter.Germ.ofFun (funext fun j ↦ by simp)

/-- Closed form for hyperfinite geometric sums when `a ≠ 1` (`euler.tex:484, 796`). -/
theorem hyperGeomSum_eq_one_sub_div {a : ℝ*} (ha : a ≠ 1) (N : HyperNat) :
    hyperGeomSum a N = (1 - hyperNatPow a (N + 1)) / (1 - a) := by
  obtain ⟨r, rfl⟩ := Hyperreal.ofSeq_surjective a
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  have ha' : ∀ᶠ j in Filter.hyperfilter ℕ, r j ≠ 1 := by
    rw [show (1 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ 1) from rfl, hyperreal_ofSeq_ne_iff] at ha
    exact ha
  rw [hyperGeomSum_ofSeq,
    show (1 - hyperNatPow (Hyperreal.ofSeq r) (HyperNat.ofSeq n + 1)) / (1 - Hyperreal.ofSeq r) =
      Hyperreal.ofSeq (fun j ↦ (1 - r j ^ (n j + 1)) / (1 - r j)) from rfl,
    hyperreal_ofSeq_eq_iff]
  exact ha'.mono fun j hj ↦ by
    rw [geom_sum_eq hj (n j + 1)]
    have h1 : r j - 1 ≠ 0 := sub_ne_zero.mpr hj
    have h2 : 1 - r j ≠ 0 := sub_ne_zero.mpr hj.symm
    field_simp; ring

private theorem hyperNatPow_real_succ_infinitesimal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {N : HyperNat} (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) :
    hyperNatPow (r : ℝ*) (N + 1) ∈ infinitesimalSet ℝ* := by
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  rw [mem_infinitesimalSet_iff_archimedeanClass_pos]
  refine Hyperreal.archimedeanClassMk_pos_of_tendsto ?_
  rw [show hyperNatPow (r : ℝ*) (HyperNat.ofSeq n + 1) =
      Hyperreal.ofSeq (fun j ↦ r ^ (n j + 1)) from rfl,
    Hyperreal.tendsto_ofSeq, Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1) δ hδ
  have hnM : ∀ᶠ j in Filter.hyperfilter ℕ, M < n j :=
    (hyperNat_infinite_iff_tendsto_atTop n).1 hN M
  exact hnM.mono fun j hj ↦ hM (n j + 1) (by omega)

/-- General hyperreal geometric series limit: for infinite `N : HyperNat` and `x : ℝ*` with
`|x| < 1` and assignable gap `1 - |x|`, `hyperGeomSum x N ≈ 1 / (1 - x)` (`euler.tex:487`). -/
theorem hyperGeomSum_infinitelyClose_of_assignable_gap {x : ℝ*} {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (hx : |x| < 1)
    (h1x : 1 - |x| ∈ assignableSet ℝ*) :
    infinitelyClose (hyperGeomSum x N) (1 / (1 - x)) := by
  obtain ⟨n, hn, hlow, _⟩ := (mem_assignableSet_iff).1 h1x
  rw [abs_of_pos (sub_pos.mpr hx)] at hlow
  let r : ℝ := 1 - (n : ℝ)⁻¹
  have hxr : |x| ≤ (r : ℝ*) := by
    have hnat : ((n : ℝ) : ℝ*) = (n : ℝ*) := rfl
    rw [show (r : ℝ*) = 1 - ((n : ℝ) : ℝ*)⁻¹ from by
      rw [Hyperreal.coe_sub, Hyperreal.coe_one, Hyperreal.coe_inv], hnat]
    linarith
  have hr : r < 1 := by linarith [inv_pos.mpr (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  have hr0 : 0 ≤ r := Hyperreal.coe_nonneg.1 ((abs_nonneg x).trans hxr)
  have hx_lt_one : x < 1 := (le_abs_self x).trans_lt hx
  rw [hyperGeomSum_eq_one_sub_div hx_lt_one.ne N, infinitelyClose_def,
    show (1 - hyperNatPow x (N + 1)) / (1 - x) - 1 / (1 - x) =
      -(hyperNatPow x (N + 1) / (1 - x)) from by field_simp; ring]
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt_one
  have h1r_le : ((1 - r : ℝ) : ℝ*) ≤ 1 - x := by
    rw [Hyperreal.coe_sub, Hyperreal.coe_one]
    linarith [(le_abs_self x).trans hxr]
  have hpow_le : |hyperNatPow x (N + 1)| ≤ hyperNatPow (r : ℝ*) (N + 1) := by
    rw [abs_hyperNatPow]
    obtain ⟨sx, rfl⟩ := Hyperreal.ofSeq_surjective x
    obtain ⟨m, rfl⟩ := HyperNat.ofSeq_surjective N
    exact Hyperreal.ofSeq_le_ofSeq.2
      ((Hyperreal.ofSeq_le_ofSeq.1 hxr).mono fun _ hj ↦ pow_le_pow_left₀ (abs_nonneg _) hj _)
  have hinv_le : (1 - x)⁻¹ ≤ ((1 - r : ℝ) : ℝ*)⁻¹ :=
    inv_anti₀ (Hyperreal.coe_pos.2 (sub_pos.mpr hr)) h1r_le
  have hbound : |hyperNatPow x (N + 1) / (1 - x)| ≤
      hyperNatPow (r : ℝ*) (N + 1) * ((1 - r : ℝ) : ℝ*)⁻¹ := by
    rw [abs_div, abs_of_pos h1x_pos, div_eq_mul_inv]
    exact mul_le_mul hpow_le hinv_le (inv_nonneg.mpr h1x_pos.le)
      (hyperNatPow_nonneg (Hyperreal.coe_nonneg.2 hr0) (N + 1))
  have hrhs_inf :
      hyperNatPow (r : ℝ*) (N + 1) * ((1 - r : ℝ) : ℝ*)⁻¹ ∈ infinitesimalSet ℝ* :=
    infinitesimalSet_mul_finite_mem (hyperNatPow_real_succ_infinitesimal hr0 hr hN)
      (by rw [← Hyperreal.coe_inv]; exact coe_mem_finiteSet ((1 - r)⁻¹))
  exact mem_infinitesimalSet_of_abs_le hrhs_inf
    (by rw [abs_neg]; exact hbound.trans (le_abs_self _))

/-- For infinite `N : HyperNat` and real `a` with `|a| < 1`, `hyperGeomSum (a : ℝ*) N ≈ 1 / (1 - a)`
(`euler.tex:487`). -/
theorem hyperGeomSum_infinitelyClose_of_real {a : ℝ} {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) (ha : |a| < 1) :
    infinitelyClose (hyperGeomSum (a : ℝ*) N) ((1 / (1 - a) : ℝ) : ℝ*) := by
  have hx : |(a : ℝ*)| < 1 := by
    rw [← Hyperreal.coe_abs, ← Hyperreal.coe_one]
    exact Hyperreal.coe_lt_coe.2 ha
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
  have h1x : 1 - |(a : ℝ*)| ∈ assignableSet ℝ* := by
    refine (mem_assignableSet_iff).2 ⟨n + 2, Nat.succ_pos (n + 1), ?_, ?_⟩
    · rw [abs_of_pos (sub_pos.mpr hx), ← Hyperreal.coe_abs, ← Hyperreal.coe_one,
        ← Hyperreal.coe_sub,
        show (((n + 2 : ℕ) : ℝ*)⁻¹) = ((1 / ((n : ℝ) + 2) : ℝ) : ℝ*) from by
          push_cast; rw [one_div]; rfl,
        Hyperreal.coe_lt_coe]
      exact (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans hn
    · rw [abs_of_pos (sub_pos.mpr hx)]
      exact (sub_le_self 1 (abs_nonneg _)).trans_lt (by exact_mod_cast (by omega : 1 < n + 2))
  simpa [Hyperreal.coe_div, Hyperreal.coe_sub, Hyperreal.coe_one] using
    hyperGeomSum_infinitelyClose_of_assignable_gap hN hx h1x

/-- Euler's hyperfinite series `1 + 1/2 + 1/4 + ... + 1/2^N ≈ 2` for infinite `N : HyperNat`
(`euler.tex:497`). -/
theorem hyperGeomSum_half_infinitelyClose_two {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) :
    infinitelyClose (hyperGeomSum ((1 / 2 : ℝ) : ℝ*) N) 2 := by
  have h := hyperGeomSum_infinitelyClose_of_real hN (by norm_num : |(1 / 2 : ℝ)| < 1)
  have htwo : ((1 / (1 - (1 / 2 : ℝ)) : ℝ) : ℝ*) = (2 : ℝ*) := by norm_num
  rwa [htwo] at h

/-- Error formula from Euler (1755, § 107) for approximating `1 + a + ... + a^N` by
`1 / (1 - a)` when `a ≠ 1`: the remainder is `a ^ (N + 1) / (1 - a)` (`euler.tex:458-462`). -/
theorem hyperGeomSum_error_eq {a : ℝ*} (ha : a ≠ 1) (N : HyperNat) :
    1 / (1 - a) - hyperGeomSum a N = hyperNatPow a (N + 1) / (1 - a) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
  rw [hyperGeomSum_eq_one_sub_div ha N]
  field_simp
  ring

/-- For `x > 1` and infinite `N : HyperNat`, the geometric-series error `x ^ (N + 1) / (1 - x)`
in Euler's `1 + x + ... + x^N` formula is infinitely large (Euler 1755, § 107;
`euler.tex:458-462`). -/
theorem hyperGeomSum_error_mem_infiniteSet_of_one_lt {x : ℝ*} (hx : 1 < x) {N : HyperNat}
    (hN : hyperNatToHyperreal N ∈ infiniteSet ℝ*) :
    hyperNatPow x (N + 1) / (1 - x) ∈ infiniteSet ℝ* := by
  obtain ⟨s, rfl⟩ := Hyperreal.ofSeq_surjective x
  obtain ⟨n, rfl⟩ := HyperNat.ofSeq_surjective N
  have hs : ∀ᶠ j in Filter.hyperfilter ℕ, 1 < s j := by
    rw [show (1 : ℝ*) = Hyperreal.ofSeq (fun _ ↦ 1) from rfl] at hx
    exact Hyperreal.ofSeq_lt_ofSeq.1 hx
  have hle :
      hyperNatToHyperreal (HyperNat.ofSeq n + 1) ≤
        |hyperNatPow (Hyperreal.ofSeq s) (HyperNat.ofSeq n + 1) /
          (1 - Hyperreal.ofSeq s)| := by
    rw [← HyperNat.ofSeq_one, HyperNat.ofSeq_add, hyperNatToHyperreal_ofSeq, hyperNatPow_ofSeq,
      show |Hyperreal.ofSeq (fun j ↦ s j ^ (n j + 1)) / (1 - Hyperreal.ofSeq s)| =
        Hyperreal.ofSeq (fun j ↦ |s j ^ (n j + 1) / (1 - s j)|) from rfl,
      Hyperreal.ofSeq_le_ofSeq]
    exact hs.mono fun j hj ↦ by
      have hbern := one_add_mul_le_pow (a := s j - 1) (by linarith) (n j + 1)
      rw [add_sub_cancel] at hbern
      have hmul : ((n j + 1 : ℕ) : ℝ) * (s j - 1) < s j ^ (n j + 1) := by linarith
      have hs1 : 0 < s j - 1 := sub_pos.mpr hj
      have hs_pow : 0 < s j ^ (n j + 1) := by positivity
      have habs : |s j ^ (n j + 1) / (1 - s j)| = s j ^ (n j + 1) / (s j - 1) := by
        rw [abs_div, abs_of_pos hs_pow, abs_of_neg (sub_neg.mpr hj), neg_sub]
      rw [habs, le_div_iff₀ hs1]
      exact hmul.le
  have hN1_inf : hyperNatToHyperreal (HyperNat.ofSeq n + 1) ∈ infiniteSet ℝ* :=
    hyperNat_mem_infiniteSet_of_le hN (le_add_of_nonneg_right zero_le_one)
  refine mem_infiniteSet_of_abs_le hN1_inf ?_
  rw [abs_of_nonneg (hyperNatToHyperreal_nonneg _)]
  exact hle

end HyperfiniteGeometricSums

end

end Papers.arxiv_2304_01353
