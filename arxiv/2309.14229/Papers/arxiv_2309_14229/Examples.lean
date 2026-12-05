module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2309_14229.Proximity

import PaperLib.Combinatorics.BooleanFunction.LinearForms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Counterexamples and Separation Constructions on the Boolean Cube

Formalization of the separation constructions and counterexamples for distributions of mod-$p$
linear forms on dense subsets of the Boolean hypercube $\{0, 1\}^n$ from Section 1.3 of Thomas
Karam's preprint `arXiv:2309.14229v1`:

1. **Mod-`2` hyperplane separation**: zero sets `linearFormZeroSet φ` of distinct
   nonzero linear forms over `ZMod 2` are pairwise distinct linear hyperplanes of density `1 / 2`
   and pairwise intersection size `2 ^ (|ι| - 2)`, giving total variation distance `1` under `φ`.
2. **Exponential family without close distributions**: for every prime `p` and `n : ℕ`, there is
   an explicit family of `t ≥ p ^ (⌊n / (2 * p)⌋ - 1)` subsets `A i = linearFormZeroSet (φ i)` of
   density at least `2 ^ (-(p - 1))` such that every pair `i ≠ j` satisfies
   `subsetProb (A i) _ (φ i = 0) - subsetProb (A j) _ (φ i = 0) ≥ 2 ^ (-2 * (p - 1))` and
   `subsetTV (A i) _ (A j) _ (φ i) ≥ 2 ^ (-2 * (p - 1))`.
3. **Bounded-support zero-subcube separation and density scope**: for equal-sized distinct subsets
   `I ≠ J` of size `k`, the subcubes `zeroSubcube I` and `zeroSubcube J`
   separate `coordSumForm p I` by at least `1 / 2` in probability and `1` in total
   variation, while the density lower bound `2 ^ (-(p - 1)) ≤ subsetDensity (zeroSubcube I)` holds
   for `k ≤ p - 1` and fails for `p ≤ k` (for example `p = 3`, `k = 3`, `I = {0, 1, 2} ⊆ Fin 4`).
4. **Negative correlation for odd primes `p ≥ 3`**: for disjoint subsets `Z₁, Z₂` of size
   `(p - 1) / 2`, the form `diffCoordSumForm p Z₁ Z₂` has exact negative correlation
   `2 ^ (-(p - 1)) - 1 / p < 0` on `(zeroSubcube Z₁, zeroSubcube Z₂)`, yielding a family of
   `⌊n / p⌋` sets on `Fin n` with pairwise negative correlation.

## Main declarations

- `linearFormZeroSet`, `card_linearFormZeroSet_zmod_two`,
  `subsetDensity_linearFormZeroSet_zmod_two`,
  `linearIndependent_pair_zmod_two`,
  `card_inter_linearFormZeroSet_zmod_two`,
  `subsetProb_linearFormZeroSet_self`,
  `subsetProb_linearFormZeroSet_eq_half_zmod_two`,
  `subsetTV_linearFormZeroSet_zmod_two`,
  `exists_exp_family_zmod_two_hyperplanes`.
- `exists_exp_family_no_close_distributions`.
- `zeroSubcube`, `coordSumForm`, `card_zeroSubcube`,
  `subsetDensity_zeroSubcube`,
  `inv_two_pow_pred_le_subsetDensity_zeroSubcube`,
  `half_le_subsetProb_zeroSubcube_sub`, `one_le_subsetTV_zeroSubcube`,
  `not_inv_two_pow_pred_le_subsetDensity_zeroSubcube`,
  `not_inv_two_pow_pred_le_subsetDensity_zeroSubcube_fin_four`.
- `diffCoordSumForm`, `subsetCor_pair_zeroSubcube_diffCoordSumForm`,
  `subsetCor_pair_zeroSubcube_diffCoordSumForm_neg`,
  `exists_disjoint_zeroSubcube_family_neg_cor`.
- `linearIndependent_conditioning_drop`,
  `linearIndependent_conditioning_drop_zmod_three`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Sections 1.1 and 1.3):
  - Section 1.1 probabilistic dependence of linearly independent mod-`p` forms (`x₁` and
    `x₁ + x₂` under conditioning on `x₁ = 0`): `linearIndependent_conditioning_drop`,
    `linearIndependent_conditioning_drop_zmod_three`.
  - Mod-`2` hyperplane construction: `linearFormZeroSet` through
    `exists_exp_family_zmod_two_hyperplanes`.
  - `\label{No close distributions}`: `exists_exp_family_no_close_distributions`.
  - Bounded-support zero-subcube counterexample: `zeroSubcube`,
    `coordSumForm`, `half_le_subsetProb_zeroSubcube_sub`,
    `one_le_subsetTV_zeroSubcube`.
  - Odd-prime negative-correlation example: `diffCoordSumForm`,
    `subsetCor_pair_zeroSubcube_diffCoordSumForm`,
    `subsetCor_pair_zeroSubcube_diffCoordSumForm_neg`,
    `exists_disjoint_zeroSubcube_family_neg_cor`.

## Formalization Notes

- In the bounded-support zero-subcube example (`k` coordinates fixed to `0` modulo a prime `p`),
  the source text states `subsetDensity (zeroSubcube I) ≥ 2 ^ (-(p - 1))` for arbitrary `k ≥ 1`.
  Since `zeroSubcube I` has exact density `2 ^ (-k)`, this lower bound holds when `k ≤ p - 1`
  (`inv_two_pow_pred_le_subsetDensity_zeroSubcube`) and fails whenever `p ≤ k`
  (`not_inv_two_pow_pred_le_subsetDensity_zeroSubcube`), with explicit witness
  `p = 3`, `k = 3`, `I = {0, 1, 2} ⊆ Fin 4` giving density `1 / 8 < 1 / 4`
  (`not_inv_two_pow_pred_le_subsetDensity_zeroSubcube_fin_four`).
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2309_14229

open BooleanCube
/-! ### 1. Mod-`2` Hyperplane Separation -/

section ModTwoHyperplanes

/-- The Boolean-cube zero set $\{x \in \{0, 1\}^\iota : \varphi(x) = 0\}$ of a mod-`p` linear
form `φ`. -/
noncomputable def linearFormZeroSet {p : ℕ} {ι : Type*} [Fintype ι]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) : Finset (ι → Bool) :=
  by classical exact Finset.univ.filter fun x ↦ φ (cubeVec p x) = 0

/-- Definitional unfolding of `linearFormZeroSet`. -/
lemma linearFormZeroSet_def {p : ℕ} {ι : Type*} [Fintype ι]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    linearFormZeroSet φ =
      (by classical exact Finset.univ.filter fun x ↦ φ (cubeVec p x) = 0) :=
  rfl

/-- Membership characterization for `linearFormZeroSet`. -/
@[simp, grind =]
lemma mem_linearFormZeroSet_iff {p : ℕ} {ι : Type*} [Fintype ι]
    {φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p} {x : ι → Bool} :
    x ∈ linearFormZeroSet φ ↔ φ (cubeVec p x) = 0 := by
  classical
  simp [linearFormZeroSet_def]

/-- The all-`false` point belongs to `linearFormZeroSet φ`. -/
lemma zero_mem_linearFormZeroSet {p : ℕ} {ι : Type*} [Fintype ι]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    (fun _ : ι ↦ false) ∈ linearFormZeroSet φ := by
  rw [mem_linearFormZeroSet_iff, cubeVec_false, map_zero]

/-- Every `linearFormZeroSet φ` is nonempty. -/
lemma linearFormZeroSet_nonempty {p : ℕ} {ι : Type*} [Fintype ι]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    (linearFormZeroSet φ).Nonempty :=
  ⟨fun _ ↦ false, zero_mem_linearFormZeroSet φ⟩

/-- On `linearFormZeroSet φ`, the event `φ (cubeVec p x) = 0` holds with probability `1`. -/
lemma subsetProb_linearFormZeroSet_self {p : ℕ} {ι : Type*} [Fintype ι]
    (φ : (ι → ZMod p) →ₗ[ZMod p] ZMod p) :
    subsetProb (linearFormZeroSet φ) (linearFormZeroSet_nonempty φ)
      (fun x ↦ φ (cubeVec p x) = 0) = 1 := by
  classical
  rw [subsetProb_eq_card_filter_div,
    Finset.filter_true_of_mem fun x hx ↦ mem_linearFormZeroSet_iff.mp hx,
    div_self (Nat.cast_ne_zero.mpr (linearFormZeroSet_nonempty φ).card_pos.ne')]

private noncomputable def flipOn {ι : Type*} (S : Finset ι) (x : ι → Bool) (i : ι) : Bool :=
  by classical exact if i ∈ S then !x i else x i

private lemma flipOn_flipOn {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    flipOn S (flipOn S x) = x := by
  classical
  ext i
  by_cases hi : i ∈ S <;> simp [flipOn, hi]

private lemma linearForm_cubeVec_flipOn_zmod_two {ι : Type*} [Finite ι]
    (χ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) (S : Finset ι) (x : ι → Bool) :
    χ (cubeVec 2 (flipOn S x)) =
      χ (cubeVec 2 x) + by classical exact ∑ i ∈ S, χ (Pi.single i 1) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [linearForm_apply_cubeVec, linearForm_apply_cubeVec]
  have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
  have hterm : ∀ i : ι,
      (if flipOn S x i then χ (Pi.single i 1) else 0) =
        (if x i then χ (Pi.single i 1) else 0) +
          (if i ∈ S then χ (Pi.single i 1) else 0) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [flipOn, hi, ↓reduceIte]
      cases x i
      · simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact (htwo _).symm
    · simp [flipOn, hi]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

private lemma card_eq_of_invol {α : Type*} (A B : Finset α)
    (σ : α → α) (hσ_invol : ∀ x, σ (σ x) = x) (hAB : ∀ x, x ∈ A ↔ σ x ∈ B) :
    #A = #B :=
  Finset.card_bij (fun x _ ↦ σ x) (fun x hx ↦ (hAB x).mp hx)
    (fun x₁ _ x₂ _ h ↦ by have := congrArg σ h; rwa [hσ_invol, hσ_invol] at this)
    fun y hy ↦ ⟨σ y, (hAB (σ y)).mpr (by rwa [hσ_invol]), hσ_invol y⟩

private lemma exists_single_one_of_ne_zero_zmod_two {ι : Type*} [Finite ι]
    {φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    ∃ i : ι, by classical exact φ (Pi.single i 1) = 1 := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr fun h0 ↦
    hφ (linearFormSupport_eq_empty_iff.mp h0)
  rw [mem_linearFormSupport_iff] at hi
  have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact ⟨i, hz _ hi⟩

private lemma exists_flipSet_zmod_two {ι : Type*} [Fintype ι]
    {φ ψ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ) :
    2 ≤ Fintype.card ι ∧
      ∃ S : Finset ι,
        (by classical exact ∑ i ∈ S, ψ (Pi.single i 1) = 0) ∧
        (by classical exact ∑ i ∈ S, φ (Pi.single i 1) = 1) := by
  classical
  have hex_diff : ∃ k : ι, φ (Pi.single k 1) ≠ ψ (Pi.single k 1) := by
    by_contra! hsame
    apply hne ((linearFormEquivPi 2).injective _)
    ext k
    rw [linearFormEquivPi_apply, linearFormEquivPi_apply]
    exact hsame k
  obtain ⟨k, hk⟩ := hex_diff
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2 (ψ (Pi.single k 1)) with hψk | hψk
  · have hφk : φ (Pi.single k 1) = 1 :=
      (hz2 _).resolve_left fun h0 ↦ hk (h0.trans hψk.symm)
    obtain ⟨j, hj⟩ := exists_single_one_of_ne_zero_zmod_two hψ
    have hkj : k ≠ j := by rintro rfl; rw [hψk] at hj; exact absurd hj (by decide)
    have hcard2 : 2 ≤ Fintype.card ι := by
      simpa [Finset.card_pair hkj] using Finset.card_le_univ ({k, j} : Finset ι)
    exact ⟨hcard2, {k}, by simp [hψk], by simp [hφk]⟩
  · have hφk : φ (Pi.single k 1) = 0 :=
      (hz2 _).resolve_right fun h1 ↦ hk (h1.trans hψk.symm)
    obtain ⟨i₀, hi₀⟩ := exists_single_one_of_ne_zero_zmod_two hφ
    have hi₀k : i₀ ≠ k := by rintro rfl; rw [hφk] at hi₀; exact absurd hi₀ (by decide)
    have hcard2 : 2 ≤ Fintype.card ι := by
      simpa [Finset.card_pair hi₀k] using Finset.card_le_univ ({i₀, k} : Finset ι)
    rcases hz2 (ψ (Pi.single i₀ 1)) with hψi₀ | hψi₀
    · exact ⟨hcard2, {i₀}, by simp [hψi₀], by simp [hi₀]⟩
    · refine ⟨hcard2, {i₀, k}, ?_, ?_⟩
      · rw [Finset.sum_pair hi₀k, hψi₀, hψk]; decide
      · rw [Finset.sum_pair hi₀k, hi₀, hφk]; decide

/-- Every nonzero linear form `φ` over `ZMod 2` has zero set of cardinality
`2 ^ (Fintype.card ι - 1)`. -/
theorem card_linearFormZeroSet_zmod_two {ι : Type*} [Fintype ι]
    {φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    #(linearFormZeroSet φ) = 2 ^ (Fintype.card ι - 1) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_single_one_of_ne_zero_zmod_two hφ
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hflip_iff : ∀ x : ι → Bool,
      x ∈ linearFormZeroSet φ ↔ flipOn {i₀} x ∈ Finset.univ \ linearFormZeroSet φ := by
    intro x
    rw [Finset.mem_sdiff, mem_linearFormZeroSet_iff, mem_linearFormZeroSet_iff,
      linearForm_cubeVec_flipOn_zmod_two]
    simp only [Finset.mem_univ, true_and, Finset.sum_singleton, hi₀]
    exact (by decide : ∀ a : ZMod 2, a = 0 ↔ a + 1 ≠ 0) _
  have heq : #(linearFormZeroSet φ) = #(Finset.univ \ linearFormZeroSet φ) :=
    card_eq_of_invol (linearFormZeroSet φ) (Finset.univ \ linearFormZeroSet φ)
      (flipOn {i₀}) (flipOn_flipOn {i₀}) hflip_iff
  have hsum : #(linearFormZeroSet φ) + #(Finset.univ \ linearFormZeroSet φ) =
      2 ^ Fintype.card ι := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool]
  have hpow : 2 ^ Fintype.card ι = 2 * 2 ^ (Fintype.card ι - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcard_pos]
  omega

/-- Every nonzero linear form `φ` over `ZMod 2` has zero set of density `1 / 2`. -/
theorem subsetDensity_linearFormZeroSet_zmod_two {ι : Type*} [Fintype ι]
    {φ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) :
    subsetDensity (linearFormZeroSet φ) = 1 / 2 := by
  obtain ⟨i₀, _⟩ := exists_single_one_of_ne_zero_zmod_two hφ
  have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  rw [subsetDensity_def, card_linearFormZeroSet_zmod_two hφ,
    show (2 : ℝ) ^ Fintype.card ι = 2 * (2 : ℝ) ^ (Fintype.card ι - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hcard_pos]]
  push_cast
  have hne : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  field_simp [hne]

/-- Any two distinct nonzero linear forms `φ` and `ψ` over `ZMod 2` are linearly independent
over `ZMod 2`. -/
theorem linearIndependent_pair_zmod_two {ι : Type*}
    {φ ψ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ) :
    LinearIndependent (ZMod 2) ![φ, ψ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have htwo : ∀ a : ZMod 2, a + a = 0 := by decide
  rcases hz2 (c 0) with h0 | h0 <;> rcases hz2 (c 1) with h1 | h1
  · fin_cases i <;> assumption
  · rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1,
      zero_smul, one_smul, zero_add] at hc
    exact absurd hc hψ
  · rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1,
      one_smul, zero_smul, add_zero] at hc
    exact absurd hc hφ
  · rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1,
      one_smul, one_smul] at hc
    exact absurd (LinearMap.ext fun v ↦ by
      have hv := LinearMap.congr_fun hc v
      rw [LinearMap.add_apply, LinearMap.zero_apply] at hv
      calc φ v = φ v + (φ v + ψ v) := by rw [hv, add_zero]
        _ = (φ v + φ v) + ψ v := (add_assoc _ _ _).symm
        _ = ψ v := by rw [htwo, zero_add]) hne

private lemma card_filter_linearFormZeroSet_eq_zmod_two {ι : Type*} [Fintype ι]
    {φ ψ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ)
    (b : ZMod 2) :
    #((linearFormZeroSet ψ).filter fun x ↦ φ (cubeVec 2 x) = b) =
      2 ^ (Fintype.card ι - 2) := by
  classical
  obtain ⟨hcard2, S, hSψ, hSφ⟩ := exists_flipSet_zmod_two hφ hψ hne
  let A₀ := (linearFormZeroSet ψ).filter fun x ↦ φ (cubeVec 2 x) = 0
  let A₁ := (linearFormZeroSet ψ).filter fun x ↦ φ (cubeVec 2 x) = 1
  have hflip_iff : ∀ x : ι → Bool, x ∈ A₀ ↔ flipOn S x ∈ A₁ := fun x ↦ by
    simp only [A₀, A₁, Finset.mem_filter, mem_linearFormZeroSet_iff,
      linearForm_cubeVec_flipOn_zmod_two, hSψ, hSφ, add_zero]
    exact and_congr Iff.rfl ((by decide : ∀ a : ZMod 2, a = 0 ↔ a + 1 = 1) _)
  have heq : #A₀ = #A₁ := card_eq_of_invol A₀ A₁ (flipOn S) (flipOn_flipOn S) hflip_iff
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun x hx0 hx1 ↦
    absurd ((Finset.mem_filter.mp hx0).2.symm.trans (Finset.mem_filter.mp hx1).2) (by decide)
  have hunion : A₀ ∪ A₁ = linearFormZeroSet ψ := by
    ext x
    simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (φ (cubeVec 2 x)) with h0 | h1
      · exact Or.inl ⟨hx, h0⟩
      · exact Or.inr ⟨hx, h1⟩
  have hsum : #A₀ + #A₁ = 2 * 2 ^ (Fintype.card ι - 2) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_linearFormZeroSet_zmod_two hψ,
      ← pow_succ', show Fintype.card ι - 2 + 1 = Fintype.card ι - 1 by omega]
  have hA₀ : #A₀ = 2 ^ (Fintype.card ι - 2) := by omega
  have hA₁ : #A₁ = 2 ^ (Fintype.card ι - 2) := by omega
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl
  · exact hA₀
  · exact hA₁

/-- For two distinct nonzero mod-`2` linear forms `φ` and `ψ`, their zero sets intersect in
exactly `2 ^ (Fintype.card ι - 2)` points. -/
theorem card_inter_linearFormZeroSet_zmod_two {ι : Type*} [Fintype ι]
    {φ ψ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ) :
    #(linearFormZeroSet φ ∩ linearFormZeroSet ψ) = 2 ^ (Fintype.card ι - 2) := by
  classical
  have hinter : linearFormZeroSet φ ∩ linearFormZeroSet ψ =
      (linearFormZeroSet ψ).filter fun x ↦ φ (cubeVec 2 x) = 0 := by
    ext x; simp [and_comm]
  rw [hinter]
  exact card_filter_linearFormZeroSet_eq_zmod_two hφ hψ hne 0

/-- For distinct nonzero mod-`2` linear forms `φ` and `ψ`, `φ` takes each value `b : ZMod 2` with
probability `1 / 2` on `linearFormZeroSet ψ`. -/
theorem subsetProb_linearFormZeroSet_eq_half_zmod_two {ι : Type*} [Fintype ι]
    {φ ψ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ)
    (b : ZMod 2) :
    subsetProb (linearFormZeroSet ψ) (linearFormZeroSet_nonempty ψ)
      (fun x ↦ φ (cubeVec 2 x) = b) = 1 / 2 := by
  classical
  obtain ⟨hcard2, _⟩ := exists_flipSet_zmod_two hφ hψ hne
  rw [subsetProb_eq_card_filter_div, card_filter_linearFormZeroSet_eq_zmod_two hφ hψ hne b,
    card_linearFormZeroSet_zmod_two hψ]
  push_cast
  rw [show (2 : ℝ) ^ (Fintype.card ι - 1) = 2 * (2 : ℝ) ^ (Fintype.card ι - 2) by
    rw [← pow_succ', show Fintype.card ι - 2 + 1 = Fintype.card ι - 1 by omega]]
  have hne2 : (2 : ℝ) ^ (Fintype.card ι - 2) ≠ 0 := by positivity
  field_simp [hne2]

/-- For distinct nonzero mod-`2` linear forms `φ` and `ψ`, the total variation distance between the
distributions of `φ` on `linearFormZeroSet φ` and `linearFormZeroSet ψ` equals `1`. -/
theorem subsetTV_linearFormZeroSet_zmod_two {ι : Type*} [Fintype ι]
    {φ ψ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) (hne : φ ≠ ψ) :
    subsetTV (linearFormZeroSet φ) (linearFormZeroSet_nonempty φ)
      (linearFormZeroSet ψ) (linearFormZeroSet_nonempty ψ)
      (fun x ↦ φ (cubeVec 2 x)) = 1 := by
  classical
  rw [subsetTV_eq_sum_abs]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)) := by decide
  rw [huniv, Finset.sum_insert h01, Finset.sum_singleton]
  have hφ1 : subsetProb (linearFormZeroSet φ) (linearFormZeroSet_nonempty φ)
      (fun x ↦ φ (cubeVec 2 x) = 1) = 0 := by
    rw [subsetProb_eq_card_filter_div]
    have hemp : (linearFormZeroSet φ).filter (fun x ↦ φ (cubeVec 2 x) = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx h1
      rw [mem_linearFormZeroSet_iff.mp hx] at h1
      exact absurd h1 (by decide)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [subsetProb_linearFormZeroSet_self, hφ1,
    subsetProb_linearFormZeroSet_eq_half_zmod_two hφ hψ hne 0,
    subsetProb_linearFormZeroSet_eq_half_zmod_two hφ hψ hne 1]
  norm_num

/-- Distinct nonzero mod-`2` linear forms have distinct zero sets. -/
theorem linearFormZeroSet_injective_zmod_two {ι : Type*} [Fintype ι]
    {φ ψ : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2} (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (heq : linearFormZeroSet φ = linearFormZeroSet ψ) : φ = ψ := by
  by_contra hne
  obtain ⟨hcard2, _⟩ := exists_flipSet_zmod_two hφ hψ hne
  have hinter := card_inter_linearFormZeroSet_zmod_two hφ hψ hne
  rw [heq, Finset.inter_self, card_linearFormZeroSet_zmod_two hψ] at hinter
  have hlt : 2 ^ (Fintype.card ι - 2) < 2 ^ (Fintype.card ι - 1) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- Packaged mod-`2` hyperplane separation family on `Fin n`: all `2 ^ n - 1` nonzero mod-`2`
linear forms have pairwise distinct zero sets of density `1 / 2`, pairwise intersection
`2 ^ (n - 2)`, and pairwise total variation distance `1` under `φ i`. -/
theorem exists_exp_family_zmod_two_hyperplanes (n : ℕ) :
    ∃ (φ : Fin (2 ^ n - 1) → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
      (A : Fin (2 ^ n - 1) → Finset (Fin n → Bool)) (hA : ∀ i, (A i).Nonempty),
      Function.Injective φ ∧
      Function.Injective A ∧
      (∀ i, φ i ≠ 0) ∧
      (∀ i, A i = linearFormZeroSet (φ i)) ∧
      (∀ i, subsetDensity (A i) = 1 / 2) ∧
      (∀ i j, i ≠ j →
        #(A i ∩ A j) = 2 ^ (n - 2) ∧
        subsetProb (A i) (hA i) (fun x ↦ φ i (cubeVec 2 x) = 0) = 1 ∧
        (∀ b : ZMod 2, subsetProb (A j) (hA j) (fun x ↦ φ i (cubeVec 2 x) = b) = 1 / 2) ∧
        subsetTV (A i) (hA i) (A j) (hA j) (fun x ↦ φ i (cubeVec 2 x)) = 1) := by
  classical
  let nz : Finset (Fin n → ZMod 2) := Finset.univ.erase 0
  have hnz_card : #nz = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n → ZMod 2)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  let e : Fin (2 ^ n - 1) ≃ nz :=
    (Fin.castOrderIso hnz_card.symm).toEquiv.trans (Finset.equivFin nz).symm
  let φ : Fin (2 ^ n - 1) → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun i ↦ (linearFormEquivPi 2).symm (e i).1
  let A : Fin (2 ^ n - 1) → Finset (Fin n → Bool) := fun i ↦ linearFormZeroSet (φ i)
  let hA : ∀ i, (A i).Nonempty := fun i ↦ linearFormZeroSet_nonempty (φ i)
  have hφ_inj : Function.Injective φ := fun i j hij ↦
    e.injective (Subtype.ext ((linearFormEquivPi 2).symm.injective hij))
  have hφ_nz : ∀ i, φ i ≠ 0 := fun i h0 ↦
    (Finset.mem_erase.mp (e i).2).1 ((linearFormEquivPi 2).symm.injective (by simpa [φ] using h0))
  have hA_inj : Function.Injective A := fun i j hij ↦
    hφ_inj (linearFormZeroSet_injective_zmod_two (hφ_nz i) (hφ_nz j) hij)
  refine ⟨φ, A, hA, hφ_inj, hA_inj, hφ_nz, fun _ ↦ rfl,
    fun i ↦ subsetDensity_linearFormZeroSet_zmod_two (hφ_nz i), fun i j hij ↦ ?_⟩
  have hne : φ i ≠ φ j := fun h ↦ hij (hφ_inj h)
  exact ⟨by simpa only [A, Fintype.card_fin] using
      card_inter_linearFormZeroSet_zmod_two (hφ_nz i) (hφ_nz j) hne,
    subsetProb_linearFormZeroSet_self (φ i),
    fun b ↦ subsetProb_linearFormZeroSet_eq_half_zmod_two (hφ_nz i) (hφ_nz j) hne b,
    subsetTV_linearFormZeroSet_zmod_two (hφ_nz i) (hφ_nz j) hne⟩

end ModTwoHyperplanes

/-! ### 2. Exponential Family Without Close Distributions -/

section NoCloseDistributions

private noncomputable def noCloseBlockCoeff {p n d : ℕ}
    (w : Fin (d - 1) → ZMod p) (z : Fin n) : ZMod p :=
  if hz : z.1 < 2 * d * p then
    let u : ℕ := z.1 / (2 * p)
    if hu0 : u = 0 then 1 else w ⟨u - 1, by
      have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ by simp [hp0] at hz
      have hp0 : 0 < 2 * p := Nat.mul_pos (by decide) hp_pos
      have hu : u < d := Nat.div_lt_of_lt_mul (by linarith [show 2 * d * p = d * (2 * p) by ring])
      exact Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hu0) hu⟩
  else 0

private noncomputable def noCloseForm {p n d : ℕ}
    (w : Fin (d - 1) → ZMod p) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
  (linearFormEquivPi p).symm (noCloseBlockCoeff w)

private lemma noCloseIdx_lt_bound {p d : ℕ} (u : Fin d) (b : Fin 2) (k : Fin p) :
    (2 * u.1 + b.1) * p + k.1 < 2 * d * p := by
  have hu : u.1 + 1 ≤ d := u.isLt
  have hb : b.1 ≤ 1 := Nat.lt_succ_iff.mp b.isLt
  have hk : k.1 < p := k.isLt
  have hmul : (2 * u.1 + b.1 + 1) * p ≤ 2 * d * p := by
    calc (2 * u.1 + b.1 + 1) * p ≤ (2 * u.1 + 2) * p := Nat.mul_le_mul_right p (by omega)
      _ = 2 * (u.1 + 1) * p := by ring
      _ ≤ 2 * d * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hu)
  nlinarith

private def noCloseIdx {p n d : ℕ} (hbd : 2 * d * p ≤ n)
    (u : Fin d) (b : Fin 2) (k : Fin p) : Fin n :=
  ⟨(2 * u.1 + b.1) * p + k.1, lt_of_lt_of_le (noCloseIdx_lt_bound u b k) hbd⟩

private lemma noCloseIdx_div_p {p n d : ℕ} (hp : 0 < p) (hbd : 2 * d * p ≤ n)
    (u : Fin d) (b : Fin 2) (k : Fin p) :
    (noCloseIdx hbd u b k).1 / p = 2 * u.1 + b.1 := by
  simp only [noCloseIdx]
  rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt k.isLt, zero_add]

private lemma noCloseIdx_inj {p n d : ℕ} (hbd : 2 * d * p ≤ n) :
    ∀ (t₁ t₂ : (Fin d × Fin 2) × Fin p),
      noCloseIdx hbd t₁.1.1 t₁.1.2 t₁.2 = noCloseIdx hbd t₂.1.1 t₂.1.2 t₂.2 → t₁ = t₂ := by
  rintro ⟨⟨u₁, b₁⟩, k₁⟩ ⟨⟨u₂, b₂⟩, k₂⟩ h
  have hv := congrArg Fin.val h
  simp only [noCloseIdx] at hv
  have hk₁ : k₁.1 < p := k₁.isLt
  have hk₂ : k₂.1 < p := k₂.isLt
  have hqb : 2 * u₁.1 + b₁.1 = 2 * u₂.1 + b₂.1 ∧ k₁.1 = k₂.1 := by
    rcases lt_trichotomy (2 * u₁.1 + b₁.1) (2 * u₂.1 + b₂.1) with hlt | heq | hgt
    · have : (2 * u₁.1 + b₁.1 + 1) * p ≤ (2 * u₂.1 + b₂.1) * p := Nat.mul_le_mul_right p hlt
      nlinarith
    · exact ⟨heq, by nlinarith⟩
    · have : (2 * u₂.1 + b₂.1 + 1) * p ≤ (2 * u₁.1 + b₁.1) * p := Nat.mul_le_mul_right p hgt
      nlinarith
  have hb₁ : b₁.1 < 2 := b₁.isLt
  have hb₂ : b₂.1 < 2 := b₂.isLt
  have hu_eq : u₁ = u₂ := Fin.ext (by omega)
  have hb_eq : b₁ = b₂ := Fin.ext (by omega)
  have hk_eq : k₁ = k₂ := Fin.ext hqb.2
  subst hu_eq; subst hb_eq; subst hk_eq; rfl

private lemma noCloseForm_apply_cubeVec {p n d : ℕ} [Fact p.Prime]
    (hbd : 2 * d * p ≤ n) (w : Fin (d - 1) → ZMod p) (x : Fin n → Bool) :
    noCloseForm w (cubeVec p x) =
      ∑ u : Fin d, ∑ b : Fin 2, ∑ k : Fin p,
        (if hu : u.1 = 0 then (1 : ZMod p) else w ⟨u.1 - 1, by have := u.isLt; omega⟩) *
          boolToZMod p (x (noCloseIdx hbd u b k)) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [noCloseForm, linearFormEquivPi_symm_apply]
  have hfilt :
      (∑ z : Fin n, noCloseBlockCoeff w z * cubeVec p x z) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n ↦ z.1 < 2 * d * p),
          noCloseBlockCoeff w z * boolToZMod p (x z) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hz
    · rfl
    · simp only [noCloseBlockCoeff, hz, ↓reduceDIte, zero_mul]
  rw [hfilt, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine (Finset.sum_bij (s := (Finset.univ : Finset ((Fin d × Fin 2) × Fin p)))
    (t := Finset.univ.filter fun z : Fin n ↦ z.1 < 2 * d * p)
    (fun t _ ↦ noCloseIdx hbd t.1.1 t.1.2 t.2)
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, noCloseIdx_lt_bound t.1.1 t.1.2 t.2⟩)
    (fun t₁ _ t₂ _ h ↦ noCloseIdx_inj hbd t₁ t₂ h)
    (fun z hz ↦ by
      have hz_lt : z.1 < 2 * d * p := (Finset.mem_filter.mp hz).2
      have h2p_pos : 0 < 2 * p := by omega
      let u : Fin d := ⟨z.1 / (2 * p),
        Nat.div_lt_of_lt_mul (by linarith [show 2 * d * p = d * (2 * p) by ring])⟩
      let b : Fin 2 := ⟨(z.1 / p) % 2, Nat.mod_lt _ (by decide)⟩
      let k : Fin p := ⟨z.1 % p, Nat.mod_lt _ hp_pos⟩
      refine ⟨((u, b), k), Finset.mem_univ _, Fin.ext ?_⟩
      simp only [noCloseIdx, u, b, k]
      have hdiv : z.1 / (2 * p) = (z.1 / p) / 2 := by
        rw [Nat.div_div_eq_div_mul, mul_comm p 2]
      have h1 : (z.1 / p) / 2 * 2 + (z.1 / p) % 2 = z.1 / p := Nat.div_add_mod' _ 2
      have h2 : (z.1 / p) * p + z.1 % p = z.1 := Nat.div_add_mod' _ p
      rw [hdiv, mul_comm 2 ((z.1 / p) / 2), h1, h2])
    fun t _ ↦ ?_).symm
  rcases t with ⟨⟨u, b⟩, k⟩
  have hlt : (noCloseIdx hbd u b k).1 < 2 * d * p := noCloseIdx_lt_bound u b k
  have hdiv_u : (noCloseIdx hbd u b k).1 / (2 * p) = u.1 := by
    have hnum : (noCloseIdx hbd u b k).1 = (b.1 * p + k.1) + u.1 * (2 * p) := by
      simp only [noCloseIdx]; ring
    have hrem : b.1 * p + k.1 < 2 * p := by
      have hb : b.1 ≤ 1 := Nat.lt_succ_iff.mp b.isLt
      have hk : k.1 < p := k.isLt
      nlinarith
    rw [hnum, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hrem, zero_add]
  simp only [noCloseBlockCoeff, hlt, ↓reduceDIte, hdiv_u]

private def noCloseBasePoint (p n d : ℕ) : Fin n → Bool :=
  fun z ↦ decide (z.1 < 2 * d * p ∧ (z.1 / p) % 2 = 1)

private lemma noCloseBasePoint_apply_idx {p n d : ℕ} [Fact p.Prime] (hbd : 2 * d * p ≤ n)
    (u : Fin d) (b : Fin 2) (k : Fin p) :
    noCloseBasePoint p n d (noCloseIdx hbd u b k) = decide (b.1 = 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hlt : (noCloseIdx hbd u b k).1 < 2 * d * p := noCloseIdx_lt_bound u b k
  have hdiv : (noCloseIdx hbd u b k).1 / p = 2 * u.1 + b.1 := noCloseIdx_div_p hp_pos hbd u b k
  have hmod : (2 * u.1 + b.1) % 2 = b.1 := by have hb := b.isLt; omega
  simp [noCloseBasePoint, hlt, hdiv, hmod]

private lemma noCloseForm_basePoint_eq_zero {p n d : ℕ} [Fact p.Prime]
    (hbd : 2 * d * p ≤ n) (w : Fin (d - 1) → ZMod p) :
    noCloseForm w (cubeVec p (noCloseBasePoint p n d)) = 0 := by
  rw [noCloseForm_apply_cubeVec hbd w]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  simp_rw [noCloseBasePoint_apply_idx hbd]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_add, Fin.val_one, decide_true, boolToZMod_true, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ZMod.natCast_self,
    zero_mul]

private def noCloseSepPoint (p n d : ℕ) (v : Fin (d - 1)) (m : ℕ) (z : Fin n) : Bool :=
  if z.1 < p then decide (z.1 < m)
  else if z.1 / p = 2 * (v.1 + 1) + 1 ∧ z.1 % p = 0 then false
  else noCloseBasePoint p n d z

private lemma noCloseForm_sepPoint_eval {p n d : ℕ} [Fact p.Prime] (hd : 2 ≤ d)
    (hbd : 2 * d * p ≤ n) (v : Fin (d - 1)) (c : ZMod p) (w : Fin (d - 1) → ZMod p) :
    noCloseForm w (cubeVec p (noCloseSepPoint p n d v c.val)) = c - w v := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hm_lt : c.val < p := ZMod.val_lt c
  let u₀ : Fin d := ⟨0, by omega⟩
  let u₁ : Fin d := ⟨v.1 + 1, by omega⟩
  have hu₀₁ : u₀ ≠ u₁ := by simp [Fin.ext_iff, u₀, u₁]
  have hge_p : ∀ (u : Fin d) (b : Fin 2) (k : Fin p), u.1 ≠ 0 →
      ¬ (noCloseIdx hbd u b k).1 < p := fun u b k hu0 ↦ by
    simp only [noCloseIdx]
    have hmul : 1 * p ≤ (2 * u.1 + b.1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hterm_other : ∀ u : Fin d, u.1 ≠ 0 → u.1 ≠ v.1 + 1 →
      ∑ b : Fin 2, ∑ k : Fin p,
        (if hu : u.1 = 0 then (1 : ZMod p) else w ⟨u.1 - 1, by have := u.isLt; omega⟩) *
          boolToZMod p (noCloseSepPoint p n d v c.val (noCloseIdx hbd u b k)) = 0 := by
    intro u hu0 huv
    have heq : ∀ (b : Fin 2) (k : Fin p),
        noCloseSepPoint p n d v c.val (noCloseIdx hbd u b k) =
          noCloseBasePoint p n d (noCloseIdx hbd u b k) := fun b k ↦ by
      have hdiv_ne : (noCloseIdx hbd u b k).1 / p ≠ 2 * (v.1 + 1) + 1 := by
        rw [noCloseIdx_div_p hp_pos hbd]; have hb := b.isLt; omega
      simp [noCloseSepPoint, hge_p u b k hu0, hdiv_ne]
    simp_rw [heq, noCloseBasePoint_apply_idx hbd]
    rw [Fin.sum_univ_two]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hu₀_term :
      (∑ b : Fin 2, ∑ k : Fin p,
        (if hu : u₀.1 = 0 then (1 : ZMod p) else w ⟨u₀.1 - 1, by have := u₀.isLt; omega⟩) *
          boolToZMod p (noCloseSepPoint p n d v c.val (noCloseIdx hbd u₀ b k))) = c := by
    rw [Fin.sum_univ_two]
    have hb0 : ∀ k : Fin p, noCloseSepPoint p n d v c.val (noCloseIdx hbd u₀ 0 k) =
        decide (k.1 < c.val) := fun k ↦ by
      have hk : (noCloseIdx hbd u₀ 0 k).1 = k.1 := by simp [noCloseIdx, u₀]
      simp [noCloseSepPoint, hk, k.isLt]
    have hb1 : ∀ k : Fin p, noCloseSepPoint p n d v c.val (noCloseIdx hbd u₀ 1 k) = true :=
      fun k ↦ by
        have hk : (noCloseIdx hbd u₀ 1 k).1 = p + k.1 := by simp [noCloseIdx, u₀]
        have hge : ¬ (noCloseIdx hbd u₀ 1 k).1 < p := by omega
        have hdiv : (noCloseIdx hbd u₀ 1 k).1 / p = 1 := noCloseIdx_div_p hp_pos hbd u₀ 1 k
        have hbase := noCloseBasePoint_apply_idx hbd u₀ 1 k
        simp only [Fin.val_one, decide_true] at hbase
        simp [noCloseSepPoint, hge, hdiv, hbase]
    simp only [u₀, ↓reduceDIte, one_mul, hb0, hb1, boolToZMod_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ZMod.natCast_self, add_zero]
    have hite : ∀ k : Fin p, boolToZMod p (decide (k.1 < c.val)) =
        if k.1 < c.val then (1 : ZMod p) else 0 := fun k ↦ by
      by_cases hk : k.1 < c.val <;> simp [hk]
    simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : #(Finset.univ.filter fun k : Fin p ↦ k.1 < c.val) = c.val := by
      trans #(Finset.univ : Finset (Fin c.val))
      · refine Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin c.val → ℕ) h))
          fun m _ ↦ ⟨⟨m.1, lt_trans m.isLt hm_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩
      · simp
    rw [hcard, ZMod.natCast_zmod_val]
  have hu₁_term :
      (∑ b : Fin 2, ∑ k : Fin p,
        (if hu : u₁.1 = 0 then (1 : ZMod p) else w ⟨u₁.1 - 1, by have := u₁.isLt; omega⟩) *
          boolToZMod p (noCloseSepPoint p n d v c.val (noCloseIdx hbd u₁ b k))) = -w v := by
    rw [Fin.sum_univ_two]
    have hb0 : ∀ k : Fin p, noCloseSepPoint p n d v c.val (noCloseIdx hbd u₁ 0 k) = false :=
      fun k ↦ by
        have hdiv : (noCloseIdx hbd u₁ 0 k).1 / p = 2 * (v.1 + 1) :=
          noCloseIdx_div_p hp_pos hbd u₁ 0 k
        have hbase := noCloseBasePoint_apply_idx hbd u₁ 0 k
        simp only [Fin.val_zero] at hbase
        simp [noCloseSepPoint, hge_p u₁ 0 k (by simp [u₁]), hdiv, hbase]
    have hb1 : ∀ k : Fin p, noCloseSepPoint p n d v c.val (noCloseIdx hbd u₁ 1 k) =
        decide (k.1 ≠ 0) := fun k ↦ by
      have hdiv : (noCloseIdx hbd u₁ 1 k).1 / p = 2 * (v.1 + 1) + 1 :=
        noCloseIdx_div_p hp_pos hbd u₁ 1 k
      have hmod : (noCloseIdx hbd u₁ 1 k).1 % p = k.1 := by
        simp only [noCloseIdx, u₁]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
      have hbase := noCloseBasePoint_apply_idx hbd u₁ 1 k
      simp only [Fin.val_one, decide_true] at hbase
      have hge1 : ¬ (noCloseIdx hbd u₁ 1 k).1 < p := hge_p u₁ 1 k (by simp [u₁])
      by_cases hk0 : k.1 = 0
      · simp only [noCloseSepPoint, hge1, ↓reduceIte, hdiv, hmod, hk0, and_self]
        decide
      · simp only [noCloseSepPoint, hge1, ↓reduceIte, hdiv, hmod, hk0, and_false, ne_eq,
          not_false_eq_true, decide_true, hbase]
    have hw_eq : (if hu : u₁.1 = 0 then (1 : ZMod p)
        else w ⟨u₁.1 - 1, by have := u₁.isLt; omega⟩) = w v := by
      simp [u₁]
    simp_rw [hb0, hb1, hw_eq, boolToZMod_false, mul_zero, Finset.sum_const_zero, zero_add]
    have hite : ∀ k : Fin p, boolToZMod p (decide (k.1 ≠ 0)) =
        if k.1 ≠ 0 then (1 : ZMod p) else 0 := fun k ↦ by
      by_cases hk : k.1 = 0 <;> simp [hk]
    simp_rw [← Finset.mul_sum, hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun k : Fin p ↦ k.1 ≠ 0) =
        Finset.univ.erase ⟨0, hp_pos⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt hp_pos), Nat.cast_one, ZMod.natCast_self, zero_sub,
      mul_neg_one]
  rw [noCloseForm_apply_cubeVec hbd w, ← Finset.add_sum_erase _ _ (Finset.mem_univ u₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu₀₁.symm, Finset.mem_univ u₁⟩)]
  have hrest : ∑ u ∈ (Finset.univ.erase u₀).erase u₁, ∑ b : Fin 2, ∑ k : Fin p,
      (if hu : u.1 = 0 then (1 : ZMod p) else w ⟨u.1 - 1, by have := u.isLt; omega⟩) *
        boolToZMod p (noCloseSepPoint p n d v c.val (noCloseIdx hbd u b k)) = 0 :=
    Finset.sum_eq_zero fun u hu ↦
      hterm_other u (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Fin.ext h))
        (fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h))
  rw [hu₀_term, hu₁_term, hrest, add_zero, sub_eq_add_neg]

/-- **Exponential family without close distributions**: for every prime `p` and `n : ℕ`, there
exist `t ≥ 1` (`t ≥ p ^ (⌊n / (2 * p)⌋ - 1)`), pairwise non-proportional mod-`p` linear forms
`φ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p`, and subsets `A i = linearFormZeroSet (φ i)`
each of density at least `2 ^ (-(p - 1))` such that for all `i ≠ j`,
`subsetTV (A i) _ (A j) _ (φ i) ≥ subsetProb (A i) _ (φ i = 0) - subsetProb (A j) _ (φ i = 0) ≥
2 ^ (-2 * (p - 1))`. -/
theorem exists_exp_family_no_close_distributions (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ∃ (t : ℕ) (φ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
      (A : Fin t → Finset (Fin n → Bool)) (hA : ∀ i, (A i).Nonempty),
      1 ≤ t ∧
      (∀ i, A i = linearFormZeroSet (φ i)) ∧
      (p : ℝ) ^ ((n / (2 * p) : ℤ) - 1) ≤ (t : ℝ) ∧
      (2 * p ≤ n → p ^ (n / (2 * p) - 1) ≤ t) ∧
      (∀ i j : Fin t, i ≠ j → ∀ c : ZMod p, φ i ≠ c • φ j) ∧
      (∀ i : Fin t, (2 : ℝ)⁻¹ ^ (p - 1) ≤ subsetDensity (A i)) ∧
      (∀ i j : Fin t, i ≠ j →
        (2 : ℝ)⁻¹ ^ (2 * (p - 1)) ≤
          subsetProb (A i) (hA i) (fun x ↦ φ i (cubeVec p x) = 0) -
            subsetProb (A j) (hA j) (fun x ↦ φ i (cubeVec p x) = 0) ∧
        subsetProb (A i) (hA i) (fun x ↦ φ i (cubeVec p x) = 0) -
            subsetProb (A j) (hA j) (fun x ↦ φ i (cubeVec p x) = 0) ≤
          subsetTV (A i) (hA i) (A j) (hA j) (fun x ↦ φ i (cubeVec p x)) ∧
        (2 : ℝ)⁻¹ ^ (2 * (p - 1)) ≤
          subsetTV (A i) (hA i) (A j) (hA j) (fun x ↦ φ i (cubeVec p x))) := by
  classical
  have hp_prime : p.Prime := Fact.out
  let d : ℕ := n / (2 * p)
  by_cases hd : d ≤ 1
  · let φ : Fin 1 → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun _ ↦ 0
    let A : Fin 1 → Finset (Fin n → Bool) := fun i ↦ linearFormZeroSet (φ i)
    let hA : ∀ i, (A i).Nonempty := fun i ↦ linearFormZeroSet_nonempty (φ i)
    refine ⟨1, φ, A, hA, le_rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_lt.le
      have hexp : ((d : ℤ) - 1) ≤ 0 := by omega
      rw [show ((n / (2 * p) : ℤ) - 1) = (d : ℤ) - 1 by norm_cast]
      simpa only [Nat.cast_one] using zpow_le_one_of_nonpos₀ hp1 hexp
    · intro h2pn
      have hd1 : 1 ≤ d := Nat.div_pos h2pn (Nat.mul_pos (by decide) hp_prime.pos)
      have hd_eq : d = 1 := Nat.le_antisymm hd hd1
      change p ^ (d - 1) ≤ 1
      rw [hd_eq, Nat.sub_self, pow_zero]
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
    · intro i
      have hAu : A i = Finset.univ := by ext x; simp [A, φ]
      rw [hAu, subsetDensity_univ]
      exact pow_le_one₀ (by positivity) (by norm_num)
    · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · have hd2 : 2 ≤ d := by omega
    have hbd : 2 * d * p ≤ n := by
      rw [show 2 * d * p = d * (2 * p) by ring]
      exact Nat.div_mul_le_self n (2 * p)
    let t : ℕ := p ^ (d - 1)
    have ht1 : 1 ≤ t := Nat.one_le_pow _ _ hp_prime.pos
    have hcard_w : Fintype.card (Fin (d - 1) → ZMod p) = t := by simp [t, ZMod.card]
    let e : Fin t ≃ (Fin (d - 1) → ZMod p) :=
      (Fin.castOrderIso hcard_w.symm).toEquiv.trans (Fintype.equivFin (Fin (d - 1) → ZMod p)).symm
    let φ : Fin t → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p := fun i ↦ noCloseForm (e i)
    let A : Fin t → Finset (Fin n → Bool) := fun i ↦ linearFormZeroSet (φ i)
    let hA : ∀ i, (A i).Nonempty := fun i ↦ linearFormZeroSet_nonempty (φ i)
    refine ⟨t, φ, A, hA, ht1, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show ((n / (2 * p) : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; norm_cast,
        zpow_natCast]
      exact_mod_cast le_rfl
    · intro _; exact le_rfl
    · intro i j hij c hc
      have hene : e i ≠ e j := fun h ↦ hij (e.injective h)
      have hn_pos : 0 < n := by have := hp_prime.pos; nlinarith
      let z₀ : Fin n := ⟨0, hn_pos⟩
      have hz : z₀.1 < 2 * d * p := by simp only [z₀]; have := hp_prime.pos; nlinarith
      have hc1 : noCloseBlockCoeff (e i) z₀ = c * noCloseBlockCoeff (e j) z₀ := by
        have hsing := LinearMap.congr_fun hc (Pi.single z₀ 1)
        simp only [φ, noCloseForm, LinearMap.smul_apply, smul_eq_mul] at hsing
        rwa [← linearFormEquivPi_apply p ((linearFormEquivPi p).symm (noCloseBlockCoeff (e i))),
          (linearFormEquivPi p).apply_symm_apply,
          ← linearFormEquivPi_apply p ((linearFormEquivPi p).symm (noCloseBlockCoeff (e j))),
          (linearFormEquivPi p).apply_symm_apply] at hsing
      have h0i : noCloseBlockCoeff (e i) z₀ = 1 := by
        simp only [noCloseBlockCoeff, hz, ↓reduceDIte, z₀, Nat.zero_div]
      have h0j : noCloseBlockCoeff (e j) z₀ = 1 := by
        simp only [noCloseBlockCoeff, hz, ↓reduceDIte, z₀, Nat.zero_div]
      rw [h0i, h0j, mul_one] at hc1
      subst hc1
      rw [one_smul] at hc
      have hcoeff_eq : noCloseBlockCoeff (e i) = noCloseBlockCoeff (e j) :=
        (linearFormEquivPi p).symm.injective hc
      apply hene
      ext v
      have hv_idx : (noCloseIdx hbd ⟨v.1 + 1, by omega⟩ 0 ⟨0, hp_prime.pos⟩).1 < 2 * d * p :=
        noCloseIdx_lt_bound ⟨v.1 + 1, by omega⟩ 0 ⟨0, hp_prime.pos⟩
      have hdiv : (noCloseIdx hbd ⟨v.1 + 1, by omega⟩ 0 ⟨0, hp_prime.pos⟩).1 / (2 * p) =
          v.1 + 1 := by
        have hnum : (noCloseIdx hbd ⟨v.1 + 1, by omega⟩ 0 ⟨0, hp_prime.pos⟩).1 =
            0 + (v.1 + 1) * (2 * p) := by
          change (2 * (v.1 + 1) + 0) * p + 0 = 0 + (v.1 + 1) * (2 * p)
          ring
        have h2p_pos : 0 < 2 * p := Nat.mul_pos (by decide) hp_prime.pos
        rw [hnum, Nat.add_mul_div_right _ _ h2p_pos, Nat.div_eq_of_lt h2p_pos, zero_add]
      have hval := congrFun hcoeff_eq (noCloseIdx hbd ⟨v.1 + 1, by omega⟩ 0 ⟨0, hp_prime.pos⟩)
      simp only [noCloseBlockCoeff, hv_idx, ↓reduceDIte, hdiv, Nat.succ_ne_zero,
        Nat.add_sub_cancel, Fin.eta] at hval
      exact hval
    · intro i
      have hne0 : cubeProb (fun x ↦ φ i (cubeVec p x) = 0) ≠ 0 :=
        cubeProb_ne_zero_iff.mpr ⟨noCloseBasePoint p n d, noCloseForm_basePoint_eq_zero hbd (e i)⟩
      have hlb := (inv_two_pow_le_cubeProb_linearForm_of_ne_zero (φ i) 0).resolve_left hne0
      have hdens : subsetDensity (A i) = cubeProb (fun x ↦ φ i (cubeVec p x) = 0) := by
        rw [subsetDensity_eq_cubeProb]
        exact cubeProb_congr fun x ↦ by simp [A]
      rwa [hdens]
    · intro i j hij
      obtain ⟨v, hv⟩ : ∃ v : Fin (d - 1), e i v ≠ e j v := by
        by_contra! hall
        exact hij (e.injective (funext hall))
      let c₀ : ZMod p := e j v - e i v
      have hc₀ : c₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
      let y : Fin n → Bool := noCloseSepPoint p n d v (e j v).val
      have hyj : φ j (cubeVec p y) = 0 := by
        simp [φ, y, noCloseForm_sepPoint_eval hd2 hbd v (e j v) (e j)]
      have hyi : φ i (cubeVec p y) = c₀ := noCloseForm_sepPoint_eval hd2 hbd v (e j v) (e i)
      have hne_pair : cubeProb (fun x ↦ ∀ l : Fin 2, ![φ j, φ i] l (cubeVec p x) = ![0, c₀] l) ≠
          0 := cubeProb_ne_zero_iff.mpr ⟨y, fun l ↦ by fin_cases l <;> assumption⟩
      have hlb_pair := (inv_two_pow_le_cubeProb_of_ne_zero ![φ j, φ i] ![0, c₀]).resolve_left
        hne_pair
      have hprob_mono :
          cubeProb (fun x ↦ ∀ l : Fin 2, ![φ j, φ i] l (cubeVec p x) = ![0, c₀] l) ≤
            cubeProb (fun x ↦ x ∈ A j ∧ φ i (cubeVec p x) ≠ 0) :=
        cubeProb_mono fun x hx ↦
          ⟨mem_linearFormZeroSet_iff.mpr (by simpa using hx 0),
           by rw [show φ i (cubeVec p x) = c₀ by simpa using hx 1]; exact hc₀⟩
      have hAj_dens_pos : 0 < subsetDensity (A j) := subsetDensity_pos_iff.mpr (hA j)
      have hsub_ge : (2 : ℝ)⁻¹ ^ (2 * (p - 1)) ≤
          subsetProb (A i) (hA i) (fun x ↦ φ i (cubeVec p x) = 0) -
            subsetProb (A j) (hA j) (fun x ↦ φ i (cubeVec p x) = 0) := by
        rw [subsetProb_linearFormZeroSet_self (φ i),
          ← subsetProb_not (A j) (hA j) (fun x ↦ φ i (cubeVec p x) = 0),
          subsetProb_eq_cubeProb_div_subsetDensity]
        exact (hlb_pair.trans hprob_mono).trans
          ((le_div_iff₀ hAj_dens_pos).mpr
            (mul_le_of_le_one_right (cubeProb_nonneg _) (subsetDensity_le_one (A j))))
      have hsub_le_tv :
          subsetProb (A i) (hA i) (fun x ↦ φ i (cubeVec p x) = 0) -
              subsetProb (A j) (hA j) (fun x ↦ φ i (cubeVec p x) = 0) ≤
            subsetTV (A i) (hA i) (A j) (hA j) (fun x ↦ φ i (cubeVec p x)) :=
        (le_abs_self _).trans
          (abs_subsetProb_sub_le_subsetTV (A i) (hA i) (A j) (hA j) (fun x ↦ φ i (cubeVec p x)) 0)
      exact ⟨hsub_ge, hsub_le_tv, hsub_ge.trans hsub_le_tv⟩

end NoCloseDistributions

/-! ### 3. Bounded-Support Zero-Subcube Separation and Density Discrepancy -/

section BoundedSupportSubcubes

/-- The Boolean subcube $\{x \in \{0, 1\}^\iota : \forall i \in I,\, x_i = \mathrm{false}\}$ of
points vanishing on a coordinate subset `I : Finset ι`. -/
noncomputable def zeroSubcube {ι : Type*} [Fintype ι] (I : Finset ι) : Finset (ι → Bool) :=
  by classical exact Finset.univ.filter fun x ↦ ∀ i ∈ I, x i = false

/-- Definitional unfolding of `zeroSubcube`. -/
lemma zeroSubcube_def {ι : Type*} [Fintype ι] (I : Finset ι) :
    zeroSubcube I =
      (by classical exact Finset.univ.filter fun x ↦ ∀ i ∈ I, x i = false) :=
  rfl

/-- Membership characterization for `zeroSubcube`. -/
@[simp, grind =]
lemma mem_zeroSubcube_iff {ι : Type*} [Fintype ι] {I : Finset ι} {x : ι → Bool} :
    x ∈ zeroSubcube I ↔ ∀ i ∈ I, x i = false := by
  classical
  simp [zeroSubcube_def]

/-- Every `zeroSubcube I` is nonempty (it contains `fun _ ↦ false`). -/
lemma zeroSubcube_nonempty {ι : Type*} [Fintype ι] (I : Finset ι) :
    (zeroSubcube I).Nonempty :=
  ⟨fun _ ↦ false, mem_zeroSubcube_iff.mpr fun _ _ ↦ rfl⟩

/-- The mod-`p` linear form $\sum_{i \in I} x_i$ summing the coordinates in `I : Finset ι`. -/
def coordSumForm (p : ℕ) {ι : Type*} (I : Finset ι) : (ι → ZMod p) →ₗ[ZMod p] ZMod p :=
  ∑ i ∈ I, coordForm p i

/-- Definitional unfolding of `coordSumForm`. -/
lemma coordSumForm_def (p : ℕ) {ι : Type*} (I : Finset ι) :
    coordSumForm p I = ∑ i ∈ I, coordForm p i :=
  rfl

/-- Pointwise evaluation of `coordSumForm`. -/
@[simp, grind =]
lemma coordSumForm_apply (p : ℕ) {ι : Type*} (I : Finset ι) (v : ι → ZMod p) :
    coordSumForm p I v = ∑ i ∈ I, v i := by
  simp [coordSumForm_def]

/-- Evaluation of `coordSumForm` on a Boolean cube vector `cubeVec p x`. -/
lemma coordSumForm_apply_cubeVec (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → Bool) :
    coordSumForm p I (cubeVec p x) = ∑ i ∈ I, boolToZMod p (x i) := by
  simp

/-- Coordinate support of `coordSumForm p I` over nontrivial `ZMod p`. -/
@[simp]
lemma linearFormSupport_coordSumForm (p : ℕ) [Nontrivial (ZMod p)] {ι : Type*} [Fintype ι]
    (I : Finset ι) :
    linearFormSupport (coordSumForm p I) = I := by
  classical
  ext j
  rw [mem_linearFormSupport_iff, coordSumForm_apply]
  have hsum : (∑ i ∈ I, (Pi.single j (1 : ZMod p) : ι → ZMod p) i) =
      if j ∈ I then (1 : ZMod p) else 0 := by
    simp only [Pi.single_apply, Finset.sum_ite_eq']
  rw [hsum]
  by_cases hj : j ∈ I <;> simp [hj]

/-- Exact cardinality `#(zeroSubcube I) = 2 ^ (Fintype.card ι - #I)`. -/
theorem card_zeroSubcube {ι : Type*} [Fintype ι] (I : Finset ι) :
    #(zeroSubcube I) = 2 ^ (Fintype.card ι - #I) := by
  classical
  trans #(Finset.univ : Finset ({i : ι // i ∉ I} → Bool))
  · refine Finset.card_bij (fun x _ i ↦ x i.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ h
      ext i
      by_cases hi : i ∈ I
      · exact (mem_zeroSubcube_iff.mp hx₁ i hi).trans (mem_zeroSubcube_iff.mp hx₂ i hi).symm
      · exact congrFun h ⟨i, hi⟩
    · intro f _
      refine ⟨fun i ↦ if hi : i ∈ I then false else f ⟨i, hi⟩,
        mem_zeroSubcube_iff.mpr fun i hi ↦ by simp [hi], ?_⟩
      ext ⟨i, hi⟩
      simp [hi]
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_coe]

/-- Exact density `subsetDensity (zeroSubcube I) = (2 : ℝ)⁻¹ ^ #I`. -/
theorem subsetDensity_zeroSubcube {ι : Type*} [Fintype ι] (I : Finset ι) :
    subsetDensity (zeroSubcube I) = (2 : ℝ)⁻¹ ^ #I := by
  rw [subsetDensity_def, card_zeroSubcube,
    show (2 : ℝ) ^ Fintype.card ι = (2 : ℝ) ^ #I * (2 : ℝ) ^ (Fintype.card ι - #I) by
      rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ I)]]
  push_cast
  have hne : (2 : ℝ) ^ (Fintype.card ι - #I) ≠ 0 := by positivity
  rw [inv_pow]
  field_simp [hne]

/-- Under `#I ≤ p - 1`, `zeroSubcube I` satisfies the density lower bound
`(2 : ℝ)⁻¹ ^ (p - 1) ≤ subsetDensity (zeroSubcube I)`. -/
theorem inv_two_pow_pred_le_subsetDensity_zeroSubcube {ι : Type*} [Fintype ι] {p : ℕ}
    (I : Finset ι) (hI : #I ≤ p - 1) :
    (2 : ℝ)⁻¹ ^ (p - 1) ≤ subsetDensity (zeroSubcube I) := by
  rw [subsetDensity_zeroSubcube]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hI

private lemma subsetProb_zeroSubcube_self (p : ℕ) {ι : Type*} [Fintype ι] (I : Finset ι) :
    subsetProb (zeroSubcube I) (zeroSubcube_nonempty I)
      (fun x ↦ coordSumForm p I (cubeVec p x) = 0) = 1 := by
  classical
  rw [subsetProb_eq_card_filter_div]
  have hfilt : (zeroSubcube I).filter (fun x ↦ coordSumForm p I (cubeVec p x) = 0) =
      zeroSubcube I := Finset.filter_true_of_mem fun x hx ↦ by
    rw [coordSumForm_apply_cubeVec]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [mem_zeroSubcube_iff.mp hx i hi, boolToZMod_false]
  rw [hfilt, div_self (Nat.cast_ne_zero.mpr (zeroSubcube_nonempty I).card_pos.ne')]

private lemma subsetProb_zeroSubcube_le_half_of_not_subset {p : ℕ} [Nontrivial (ZMod p)]
    {ι : Type*} [Fintype ι] {I J : Finset ι} (hnsub : ¬ I ⊆ J) :
    subsetProb (zeroSubcube J) (zeroSubcube_nonempty J)
      (fun x ↦ coordSumForm p I (cubeVec p x) = 0) ≤ 1 / 2 := by
  classical
  obtain ⟨i₀, hi₀I, hi₀J⟩ := Finset.not_subset.mp hnsub
  let σ : (ι → Bool) → (ι → Bool) := fun x ↦ Function.update x i₀ (!x i₀)
  have hσ_invol : ∀ x, σ (σ x) = x := fun x ↦ by
    ext j; by_cases hj : j = i₀ <;> simp [σ, hj]
  have hσ_memJ : ∀ x, x ∈ zeroSubcube J ↔ σ x ∈ zeroSubcube J := fun x ↦ by
    simp only [mem_zeroSubcube_iff, σ]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hne : i ≠ i₀ := by rintro rfl; exact hi₀J hi
      rw [Function.update_of_ne hne]; exact h i hi
    · have hne : i ≠ i₀ := by rintro rfl; exact hi₀J hi
      have hupd := h i hi
      rwa [Function.update_of_ne hne] at hupd
  have hσ_shift : ∀ x, coordSumForm p I (cubeVec p (σ x)) =
      coordSumForm p I (cubeVec p x) + (if x i₀ then (-1 : ZMod p) else 1) := fun x ↦ by
    have hrest : ∑ i ∈ I.erase i₀, boolToZMod p (σ x i) =
        ∑ i ∈ I.erase i₀, boolToZMod p (x i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [σ, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [coordSumForm_apply_cubeVec, coordSumForm_apply_cubeVec,
      ← Finset.add_sum_erase I _ hi₀I, ← Finset.add_sum_erase I _ hi₀I, hrest]
    cases hx : x i₀
    · simp [σ, hx, add_comm]
    · simp [σ, hx]
  let A₀ := (zeroSubcube J).filter fun x ↦ coordSumForm p I (cubeVec p x) = 0
  let A₁ := (zeroSubcube J).filter fun x ↦ coordSumForm p I (cubeVec p x) ≠ 0
  have hle : #A₀ ≤ #A₁ := by
    refine Finset.card_le_card_of_injOn σ (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ by have := congrArg σ h; rwa [hσ_invol, hσ_invol] at this)
    rcases Finset.mem_filter.mp hx with ⟨hxJ, hx0⟩
    refine Finset.mem_filter.mpr ⟨(hσ_memJ x).mp hxJ, ?_⟩
    rw [hσ_shift, hx0, zero_add]
    cases x i₀
    · simp [one_ne_zero]
    · simp [neg_ne_zero.mpr one_ne_zero]
  have hsum : #A₀ + #A₁ = #(zeroSubcube J) := Finset.card_filter_add_card_filter_not _
  have h2le : (2 * (#A₀ : ℝ)) ≤ (#(zeroSubcube J) : ℝ) := by
    exact_mod_cast (by omega : 2 * #A₀ ≤ #(zeroSubcube J))
  have hJpos : (0 : ℝ) < (#(zeroSubcube J) : ℝ) :=
    Nat.cast_pos.mpr (zeroSubcube_nonempty J).card_pos
  rw [subsetProb_eq_card_filter_div]
  change (#A₀ : ℝ) / (#(zeroSubcube J) : ℝ) ≤ 1 / 2
  rw [div_le_div_iff₀ hJpos (by norm_num)]
  linarith

/-- For distinct equal-sized subsets `I ≠ J` of `ι` (`#I = k`, `#J = k`) and nontrivial `ZMod p`,
`coordSumForm p I` separates `zeroSubcube I` and `zeroSubcube J` by at least `1 / 2` in
probability. -/
theorem half_le_subsetProb_zeroSubcube_sub {p : ℕ} [Nontrivial (ZMod p)] {ι : Type*}
    [Fintype ι] {k : ℕ} {I J : Finset ι} (hI : #I = k) (hJ : #J = k) (hne : I ≠ J) :
    1 / 2 ≤
      subsetProb (zeroSubcube I) (zeroSubcube_nonempty I)
          (fun x ↦ coordSumForm p I (cubeVec p x) = 0) -
        subsetProb (zeroSubcube J) (zeroSubcube_nonempty J)
          (fun x ↦ coordSumForm p I (cubeVec p x) = 0) := by
  have hnsub : ¬ I ⊆ J := fun hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hI, hJ]))
  rw [subsetProb_zeroSubcube_self]
  linarith [subsetProb_zeroSubcube_le_half_of_not_subset (p := p) hnsub]

/-- For distinct equal-sized subsets `I ≠ J` of `ι` (`#I = k`, `#J = k`) and finite nontrivial
`ZMod p` (`[NeZero p] [Nontrivial (ZMod p)]`),
`subsetTV (zeroSubcube I) _ (zeroSubcube J) _ (fun x ↦ coordSumForm p I (cubeVec p x)) ≥ 1`. -/
theorem one_le_subsetTV_zeroSubcube {p : ℕ} [NeZero p] [Nontrivial (ZMod p)] {ι : Type*}
    [Fintype ι] {k : ℕ} {I J : Finset ι} (hI : #I = k) (hJ : #J = k) (hne : I ≠ J) :
    1 ≤ subsetTV (zeroSubcube I) (zeroSubcube_nonempty I)
      (zeroSubcube J) (zeroSubcube_nonempty J)
      (fun x ↦ coordSumForm p I (cubeVec p x)) := by
  have hsub := half_le_subsetProb_zeroSubcube_sub (p := p) hI hJ hne
  have htv := two_mul_abs_subsetProb_sub_le_subsetTV
    (zeroSubcube I) (zeroSubcube_nonempty I) (zeroSubcube J) (zeroSubcube_nonempty J)
    (fun x ↦ coordSumForm p I (cubeVec p x)) 0
  linarith [hsub.trans (le_abs_self _)]

/-- Whenever `1 ≤ p` and `p ≤ #I`, the density lower bound `(2 : ℝ)⁻¹ ^ (p - 1) ≤
subsetDensity (zeroSubcube I)` fails. -/
theorem not_inv_two_pow_pred_le_subsetDensity_zeroSubcube {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : 1 ≤ p) (I : Finset ι) (hI : p ≤ #I) :
    ¬ ((2 : ℝ)⁻¹ ^ (p - 1) ≤ subsetDensity (zeroSubcube I)) := by
  rw [subsetDensity_zeroSubcube, not_le]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-- Concrete counterexample showing that the `2 ^ (-(p - 1))` density lower bound fails for
`zeroSubcube` when `k ≥ p`: for `p = 3`, `ι = Fin 4`, `k = 3`, and `I = {0, 1, 2}`, we have
`#I = 3` and `subsetDensity (zeroSubcube I) = 1 / 8 < 1 / 4 = 2 ^ (-(3 - 1))`. -/
theorem not_inv_two_pow_pred_le_subsetDensity_zeroSubcube_fin_four :
    let I : Finset (Fin 4) := {0, 1, 2}
    Fact (Nat.Prime 3) ∧
      #I = 3 ∧
      subsetDensity (zeroSubcube I) = 1 / 8 ∧
      ¬ ((2 : ℝ)⁻¹ ^ (3 - 1) ≤ subsetDensity (zeroSubcube I)) := by
  dsimp only
  let I : Finset (Fin 4) := {0, 1, 2}
  have hcard : #I = 3 := by decide
  refine ⟨⟨by decide⟩, hcard, ?_, ?_⟩
  · rw [subsetDensity_zeroSubcube, hcard]; norm_num
  · exact not_inv_two_pow_pred_le_subsetDensity_zeroSubcube (by decide) I (by omega)

end BoundedSupportSubcubes

/-! ### 4. Negative-Correlation Example for Odd Primes -/

section NegativeCorrelation

/-- The mod-`p` linear form $\sum_{i \in Z_1} x_i - \sum_{i \in Z_2} x_i$ comparing two
coordinate subsets `Z₁` and `Z₂`. -/
def diffCoordSumForm (p : ℕ) {ι : Type*} (Z₁ Z₂ : Finset ι) :
    (ι → ZMod p) →ₗ[ZMod p] ZMod p :=
  coordSumForm p Z₁ - coordSumForm p Z₂

/-- Definitional unfolding of `diffCoordSumForm`. -/
lemma diffCoordSumForm_def (p : ℕ) {ι : Type*} (Z₁ Z₂ : Finset ι) :
    diffCoordSumForm p Z₁ Z₂ = coordSumForm p Z₁ - coordSumForm p Z₂ :=
  rfl

/-- Evaluation of `diffCoordSumForm` on a Boolean cube vector `cubeVec p x`. -/
lemma diffCoordSumForm_apply_cubeVec (p : ℕ) {ι : Type*} (Z₁ Z₂ : Finset ι) (x : ι → Bool) :
    diffCoordSumForm p Z₁ Z₂ (cubeVec p x) =
      (∑ i ∈ Z₁, boolToZMod p (x i)) - ∑ i ∈ Z₂, boolToZMod p (x i) := by
  rw [diffCoordSumForm_def, LinearMap.sub_apply, coordSumForm_apply_cubeVec,
    coordSumForm_apply_cubeVec]

private lemma sum_boolToZMod_eq_card_filter (p : ℕ) {ι : Type*} (Z : Finset ι) (x : ι → Bool) :
    (∑ i ∈ Z, boolToZMod p (x i)) = ((Z.filter fun i ↦ x i = true).card : ZMod p) := by
  classical
  have hite : ∀ i : ι, boolToZMod p (x i) = if x i = true then (1 : ZMod p) else 0 := fun i ↦ by
    cases x i <;> simp
  simp_rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma odd_prime_two_mul_half {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    2 * ((p - 1) / 2) = p - 1 := by
  rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | _ <;> omega

private lemma zero_subcube_sum_eq_zero {p : ℕ} {ι : Type*} [Fintype ι] {Z : Finset ι}
    {x : ι → Bool} (hx : x ∈ zeroSubcube Z) :
    (∑ i ∈ Z, boolToZMod p (x i)) = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by rw [mem_zeroSubcube_iff.mp hx i hi, boolToZMod_false]

private lemma filter_zeroSubcube_diff_eq_zero {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (Z₁ Z₂ : Finset ι) (hZ₁ : #Z₁ = (p - 1) / 2)
    (hZ₂ : #Z₂ = (p - 1) / 2) :
    (zeroSubcube Z₁).filter (fun x ↦ diffCoordSumForm p Z₁ Z₂ (cubeVec p x) = 0) =
        zeroSubcube (Z₁ ∪ Z₂) ∧
      (zeroSubcube Z₂).filter (fun x ↦ diffCoordSumForm p Z₁ Z₂ (cubeVec p x) = 0) =
        zeroSubcube (Z₁ ∪ Z₂) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have h1 : ∀ {A B : Finset ι} {x : ι → Bool},
      (∀ i ∈ A, x i = false) → #B = (p - 1) / 2 →
      ((B.filter fun i ↦ x i = true).card : ZMod p) = 0 → ∀ i ∈ B, x i = false := by
    intro A B x _ hB hcast i hiB
    rw [ZMod.natCast_eq_zero_iff] at hcast
    have hlt : (B.filter fun j ↦ x j = true).card < p := by
      have := Finset.card_filter_le B (fun j ↦ x j = true)
      omega
    have hcard0 := Nat.eq_zero_of_dvd_of_lt hcast hlt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard0
    cases hxi : x i
    · rfl
    · exact absurd hxi (hcard0 hiB)
  constructor
  · ext x
    simp only [Finset.mem_filter, mem_zeroSubcube_iff, Finset.mem_union]
    refine ⟨?_, fun hx ↦ ⟨fun i hi ↦ hx i (Or.inl hi), ?_⟩⟩
    · rintro ⟨hx1, hFx0⟩ i (hi1 | hi2)
      · exact hx1 i hi1
      · have hs1 : (∑ j ∈ Z₁, boolToZMod p (x j)) = 0 :=
          zero_subcube_sum_eq_zero (mem_zeroSubcube_iff.mpr hx1)
        rw [diffCoordSumForm_apply_cubeVec, hs1, zero_sub,
          sum_boolToZMod_eq_card_filter, neg_eq_zero] at hFx0
        exact h1 hx1 hZ₂ hFx0 i hi2
    · have s1 : (∑ i ∈ Z₁, boolToZMod p (x i)) = 0 :=
        zero_subcube_sum_eq_zero (mem_zeroSubcube_iff.mpr fun i hi ↦ hx i (Or.inl hi))
      have s2 : (∑ i ∈ Z₂, boolToZMod p (x i)) = 0 :=
        zero_subcube_sum_eq_zero (mem_zeroSubcube_iff.mpr fun i hi ↦ hx i (Or.inr hi))
      rw [diffCoordSumForm_apply_cubeVec, s1, s2, sub_zero]
  · ext x
    simp only [Finset.mem_filter, mem_zeroSubcube_iff, Finset.mem_union]
    refine ⟨?_, fun hx ↦ ⟨fun i hi ↦ hx i (Or.inr hi), ?_⟩⟩
    · rintro ⟨hx2, hFx0⟩ i (hi1 | hi2)
      · have hs2 : (∑ j ∈ Z₂, boolToZMod p (x j)) = 0 :=
          zero_subcube_sum_eq_zero (mem_zeroSubcube_iff.mpr hx2)
        rw [diffCoordSumForm_apply_cubeVec, hs2, sub_zero,
          sum_boolToZMod_eq_card_filter] at hFx0
        exact h1 hx2 hZ₁ hFx0 i hi1
      · exact hx2 i hi2
    · have s1 : (∑ i ∈ Z₁, boolToZMod p (x i)) = 0 :=
        zero_subcube_sum_eq_zero (mem_zeroSubcube_iff.mpr fun i hi ↦ hx i (Or.inl hi))
      have s2 : (∑ i ∈ Z₂, boolToZMod p (x i)) = 0 :=
        zero_subcube_sum_eq_zero (mem_zeroSubcube_iff.mpr fun i hi ↦ hx i (Or.inr hi))
      rw [diffCoordSumForm_apply_cubeVec, s1, s2, sub_zero]

/-- For an odd prime `p ≥ 3` and disjoint subsets `Z₁, Z₂` of size `(p - 1) / 2`, the
correlation of `diffCoordSumForm p Z₁ Z₂` on `(zeroSubcube Z₁, zeroSubcube Z₂)` equals
`(2 : ℝ)⁻¹ ^ (p - 1) - 1 / (p : ℝ)`. -/
theorem subsetCor_pair_zeroSubcube_diffCoordSumForm {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {ι : Type*} [Fintype ι] {Z₁ Z₂ : Finset ι} (hdisj : Disjoint Z₁ Z₂)
    (hZ₁ : #Z₁ = (p - 1) / 2) (hZ₂ : #Z₂ = (p - 1) / 2)
    (hA : ∀ i : Fin 2, (![zeroSubcube Z₁, zeroSubcube Z₂] i).Nonempty) :
    subsetCor ![zeroSubcube Z₁, zeroSubcube Z₂] hA
        (fun x ↦ diffCoordSumForm p Z₁ Z₂ (cubeVec p x)) =
      (2 : ℝ)⁻¹ ^ (p - 1) - 1 / (p : ℝ) := by
  classical
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hhalf2 : 2 * ((p - 1) / 2) = p - 1 := odd_prime_two_mul_half hp
  let F : (ι → Bool) → ZMod p := fun x ↦ diffCoordSumForm p Z₁ Z₂ (cubeVec p x)
  let hA₀ : (zeroSubcube Z₁).Nonempty := zeroSubcube_nonempty Z₁
  let hA₁ : (zeroSubcube Z₂).Nonempty := zeroSubcube_nonempty Z₂
  have hprod_zero_of_ne : ∀ d : ZMod p, d ≠ 0 →
      subsetProb (zeroSubcube Z₁) hA₀ (fun x ↦ F x = d) *
        subsetProb (zeroSubcube Z₂) hA₁ (fun x ↦ F x = d) = 0 := by
    intro d hd
    have hsum_val : d.val + (-d).val = p := by
      have hdv_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦
        hd (by rw [← ZMod.natCast_zmod_val d, h0, Nat.cast_zero])
      have hndv_pos : 0 < (-d).val := Nat.pos_of_ne_zero fun h0 ↦
        (neg_ne_zero.mpr hd) (by rw [← ZMod.natCast_zmod_val (-d), h0, Nat.cast_zero])
      have hdv_lt : d.val < p := ZMod.val_lt d
      have hndv_lt : (-d).val < p := ZMod.val_lt (-d)
      have hdvd : p ∣ d.val + (-d).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : q = 1 := by nlinarith
      rw [hq, hq1, mul_one]
    by_cases hd_le : d.val ≤ (p - 1) / 2
    · have hnd_gt : (p - 1) / 2 < (-d).val := by omega
      have hprob1 : subsetProb (zeroSubcube Z₁) hA₀ (fun x ↦ F x = d) = 0 := by
        rw [subsetProb_eq_card_filter_div]
        have hemp : (zeroSubcube Z₁).filter (fun x ↦ F x = d) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hFx
          have hFd : F x = -((Z₂.filter fun i ↦ x i = true).card : ZMod p) := by
            rw [show F x = diffCoordSumForm p Z₁ Z₂ (cubeVec p x) from rfl,
              diffCoordSumForm_apply_cubeVec, zero_subcube_sum_eq_zero hx, zero_sub,
              sum_boolToZMod_eq_card_filter]
          have hneg : ((Z₂.filter fun i ↦ x i = true).card : ZMod p) = -d := by
            simpa only [neg_neg] using congrArg Neg.neg (hFd.symm.trans hFx)
          have hle2 : (Z₂.filter fun i ↦ x i = true).card ≤ (p - 1) / 2 := by
            rw [← hZ₂]; exact Finset.card_filter_le _ _
          have hval_eq : (Z₂.filter fun i ↦ x i = true).card = (-d).val := by
            rw [← hneg, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [hprob1, zero_mul]
    · have hprob2 : subsetProb (zeroSubcube Z₂) hA₁ (fun x ↦ F x = d) = 0 := by
        rw [subsetProb_eq_card_filter_div]
        have hemp : (zeroSubcube Z₂).filter (fun x ↦ F x = d) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hFx
          have hFd : F x = ((Z₁.filter fun i ↦ x i = true).card : ZMod p) := by
            rw [show F x = diffCoordSumForm p Z₁ Z₂ (cubeVec p x) from rfl,
              diffCoordSumForm_apply_cubeVec, zero_subcube_sum_eq_zero hx, sub_zero,
              sum_boolToZMod_eq_card_filter]
          have hle1 : (Z₁.filter fun i ↦ x i = true).card ≤ (p - 1) / 2 := by
            rw [← hZ₁]; exact Finset.card_filter_le _ _
          have hval_eq : (Z₁.filter fun i ↦ x i = true).card = d.val := by
            rw [← hFx, hFd, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      rw [hprob2, mul_zero]
  obtain ⟨hfilt1, hfilt2⟩ := filter_zeroSubcube_diff_eq_zero hp Z₁ Z₂ hZ₁ hZ₂
  have hunion_card : #(Z₁ ∪ Z₂) = p - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hZ₁, hZ₂]; omega
  have hle_univ1 : #(Z₁ ∪ Z₂) ≤ Fintype.card ι := Finset.card_le_univ _
  have hprob_0 : ∀ {Z : Finset ι} (hZ : #Z = (p - 1) / 2)
      (hfilt : (zeroSubcube Z).filter (fun x ↦ F x = 0) = zeroSubcube (Z₁ ∪ Z₂)),
      subsetProb (zeroSubcube Z) (zeroSubcube_nonempty Z) (fun x ↦ F x = 0) =
        (2 : ℝ)⁻¹ ^ ((p - 1) / 2) := fun {Z} hZ hfilt ↦ by
    rw [subsetProb_eq_card_filter_div, hfilt, card_zeroSubcube, card_zeroSubcube, hunion_card, hZ]
    push_cast
    rw [show (2 : ℝ) ^ (Fintype.card ι - (p - 1) / 2) =
          (2 : ℝ) ^ ((p - 1) / 2) * (2 : ℝ) ^ (Fintype.card ι - (p - 1)) by
        rw [← pow_add]; congr 1; omega]
    have hne : (2 : ℝ) ^ (Fintype.card ι - (p - 1)) ≠ 0 := by positivity
    rw [inv_pow]; field_simp [hne]
  rw [subsetCor_eq]
  have hsum_d :
      (∑ d : ZMod p, ∏ i : Fin 2, subsetProb (![zeroSubcube Z₁, zeroSubcube Z₂] i) (hA i)
          (fun x ↦ F x = d)) = (2 : ℝ)⁻¹ ^ (p - 1) := by
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · rw [Fin.prod_univ_two]
      change subsetProb (zeroSubcube Z₁) hA₀ (fun x ↦ F x = 0) *
          subsetProb (zeroSubcube Z₂) hA₁ (fun x ↦ F x = 0) = (2 : ℝ)⁻¹ ^ (p - 1)
      rw [hprob_0 hZ₁ hfilt1, hprob_0 hZ₂ hfilt2, ← pow_add,
        show (p - 1) / 2 + (p - 1) / 2 = p - 1 by omega]
    · intro d _ hd
      rw [Fin.prod_univ_two]
      exact hprod_zero_of_ne d hd
    · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [hsum_d, ZMod.card, show 2 - 1 = 1 from rfl, pow_one]

/-- For an odd prime `p ≥ 3` and disjoint subsets `Z₁, Z₂` of size `(p - 1) / 2`, the
correlation of `diffCoordSumForm p Z₁ Z₂` on `(zeroSubcube Z₁, zeroSubcube Z₂)` is strictly
negative. -/
theorem subsetCor_pair_zeroSubcube_diffCoordSumForm_neg {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    {ι : Type*} [Fintype ι] {Z₁ Z₂ : Finset ι} (hdisj : Disjoint Z₁ Z₂)
    (hZ₁ : #Z₁ = (p - 1) / 2) (hZ₂ : #Z₂ = (p - 1) / 2)
    (hA : ∀ i : Fin 2, (![zeroSubcube Z₁, zeroSubcube Z₂] i).Nonempty) :
    subsetCor ![zeroSubcube Z₁, zeroSubcube Z₂] hA
        (fun x ↦ diffCoordSumForm p Z₁ Z₂ (cubeVec p x)) < 0 := by
  rw [subsetCor_pair_zeroSubcube_diffCoordSumForm hp hdisj hZ₁ hZ₂ hA]
  have hlt_nat : p < 2 ^ (p - 1) := by
    have haux : ∀ m : ℕ, 3 ≤ m → m < 2 ^ (m - 1) := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [Nat.add_sub_cancel, show k = (k - 1) + 1 by omega, pow_succ']; omega
    exact haux p hp
  have hlt_real : (p : ℝ) < (2 : ℝ) ^ (p - 1) := by exact_mod_cast hlt_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [sub_neg, inv_pow, one_div]
  exact inv_strictAnti₀ hp_pos hlt_real

/-- Packaged `Fin n` family theorem for odd primes `p ≥ 3`: there exist `s = n / p` pairwise
disjoint subsets `Z i : Finset (Fin n)` of size `(p - 1) / 2` whose zero subcubes
`A i = zeroSubcube (Z i)` each have density `(2 : ℝ)⁻¹ ^ ((p - 1) / 2)` and satisfy
`subsetCor ![A i, A j] _ (diffCoordSumForm p (Z i) (Z j)) = (2 : ℝ)⁻¹ ^ (p - 1) - 1 / p < 0`
for all `i ≠ j`. -/
theorem exists_disjoint_zeroSubcube_family_neg_cor (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p)
    (n : ℕ) :
    ∃ (Z : Fin (n / p) → Finset (Fin n)) (A : Fin (n / p) → Finset (Fin n → Bool))
      (hA : ∀ i, (A i).Nonempty),
      (∀ i, #(Z i) = (p - 1) / 2) ∧
      (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
      (∀ i, A i = zeroSubcube (Z i)) ∧
      (∀ i, subsetDensity (A i) = (2 : ℝ)⁻¹ ^ ((p - 1) / 2)) ∧
      (∀ i j, i ≠ j →
        subsetCor ![A i, A j] (fun l ↦ by fin_cases l <;> simpa using hA _)
            (fun x ↦ diffCoordSumForm p (Z i) (Z j) (cubeVec p x)) =
          (2 : ℝ)⁻¹ ^ (p - 1) - 1 / (p : ℝ) ∧
        subsetCor ![A i, A j] (fun l ↦ by fin_cases l <;> simpa using hA _)
            (fun x ↦ diffCoordSumForm p (Z i) (Z j) (cubeVec p x)) < 0) := by
  classical
  let idx : Fin (n / p) → Fin ((p - 1) / 2) → Fin n := fun i k ↦
    ⟨i.1 * p + k.1, by
      have hi : i.1 + 1 ≤ n / p := i.isLt
      have hk : k.1 < (p - 1) / 2 := k.isLt
      have hk_p : k.1 < p := by omega
      have hmul : (i.1 + 1) * p ≤ (n / p) * p := Nat.mul_le_mul_right p hi
      have hdiv : (n / p) * p ≤ n := Nat.div_mul_le_self n p
      nlinarith⟩
  let Z : Fin (n / p) → Finset (Fin n) := fun i ↦
    (Finset.univ : Finset (Fin ((p - 1) / 2))).image (idx i)
  let A : Fin (n / p) → Finset (Fin n → Bool) := fun i ↦ zeroSubcube (Z i)
  let hA : ∀ i, (A i).Nonempty := fun i ↦ zeroSubcube_nonempty (Z i)
  have hZ_card : ∀ i, #(Z i) = (p - 1) / 2 := fun i ↦ by
    rw [Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
      have := congrArg Fin.val h; exact Fin.ext (by simp only [idx] at this; omega)),
      Finset.card_univ, Fintype.card_fin]
  have hZ_disj : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := fun i j hij ↦ by
    rw [Finset.disjoint_left]
    intro z hzi hzj
    rcases Finset.mem_image.mp hzi with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hzj with ⟨k₂, _, hk2⟩
    have hv := congrArg Fin.val hk2
    simp only [idx] at hv
    have hk₁ : k₁.1 < p := by have := k₁.isLt; omega
    have hk₂ : k₂.1 < p := by have := k₂.isLt; omega
    exact hij (Fin.ext (by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · have : (i.1 + 1) * p ≤ j.1 * p := Nat.mul_le_mul_right p hlt; nlinarith
      · exact heq
      · have : (j.1 + 1) * p ≤ i.1 * p := Nat.mul_le_mul_right p hgt; nlinarith))
  refine ⟨Z, A, hA, hZ_card, hZ_disj, fun _ ↦ rfl,
    fun i ↦ by rw [show A i = zeroSubcube (Z i) from rfl, subsetDensity_zeroSubcube, hZ_card i],
    fun i j hij ↦ ⟨subsetCor_pair_zeroSubcube_diffCoordSumForm hp (hZ_disj i j hij)
        (hZ_card i) (hZ_card j) _,
      subsetCor_pair_zeroSubcube_diffCoordSumForm_neg hp (hZ_disj i j hij)
        (hZ_card i) (hZ_card j) _⟩⟩

end NegativeCorrelation

/-! ### 5. Probabilistic Dependence of Linearly Independent Forms (`p ≥ 3`) -/

section ProbabilisticDependence

/-- On `Fin 2 → Bool` over `ZMod p` for any integer `p ≥ 3`, the coordinate form `φ₀ = x₀` and
the sum `φ₁ = x₀ + x₁` are linearly independent over `ZMod p`, yet `φ₁(x) = 2` has uniform cube
probability `1 / 4` and conditional probability `0` on the subcube `{x : x₀ = false}`. -/
theorem linearIndependent_conditioning_drop (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    let φ₀ : (Fin 2 → ZMod p) →ₗ[ZMod p] ZMod p := coordForm p 0
    let φ₁ : (Fin 2 → ZMod p) →ₗ[ZMod p] ZMod p := coordForm p 0 + coordForm p 1
    LinearIndependent (ZMod p) ![φ₀, φ₁] ∧
      cubeProb (fun x ↦ φ₁ (cubeVec p x) = 2) = 1 / 4 ∧
      subsetProb (zeroSubcube ({0} : Finset (Fin 2)))
        (zeroSubcube_nonempty ({0} : Finset (Fin 2))) (fun x ↦ φ₁ (cubeVec p x) = 2) = 0 := by
  dsimp only
  let φ₀ : (Fin 2 → ZMod p) →ₗ[ZMod p] ZMod p := coordForm p 0
  let φ₁ : (Fin 2 → ZMod p) →ₗ[ZMod p] ZMod p := coordForm p 0 + coordForm p 1
  have h02 : (0 : ZMod p) ≠ 2 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by simpa using h.symm
    have hv := congrArg ZMod.val h'
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < p),
      Nat.mod_eq_of_lt (by omega : 0 < p)] at hv
    omega
  have h12 : (1 : ZMod p) ≠ 2 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h.symm
    have hv := congrArg ZMod.val h'
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < p),
      Nat.mod_eq_of_lt (by omega : 1 < p)] at hv
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := LinearMap.congr_fun hc ![0, 1]
    have h0 := LinearMap.congr_fun hc ![1, 0]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      coordForm_apply, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at h0 h1
    fin_cases i
    · simpa [h1] using h0
    · exact h1
  · classical
    have hfilt : (Finset.univ.filter fun x : Fin 2 → Bool ↦ φ₁ (cubeVec p x) = 2) =
        {fun _ ↦ true} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, φ₁, LinearMap.add_apply, coordForm_apply,
        cubeVec_apply]
      constructor
      · intro hx
        funext i
        fin_cases i
        · dsimp only [Fin.zero_eta]
          cases hx0 : x 0 <;> cases hx1 : x 1
          · rw [hx0, hx1, boolToZMod_false, add_zero] at hx; exact absurd hx h02
          · rw [hx0, hx1, boolToZMod_false, boolToZMod_true, zero_add] at hx; exact absurd hx h12
          · rfl
          · rfl
        · dsimp only [Fin.mk_one]
          cases hx0 : x 0 <;> cases hx1 : x 1
          · rw [hx0, hx1, boolToZMod_false, add_zero] at hx; exact absurd hx h02
          · rfl
          · rw [hx0, hx1, boolToZMod_true, boolToZMod_false, add_zero] at hx; exact absurd hx h12
          · rfl
      · rintro rfl
        rw [boolToZMod_true]; norm_num
    rw [cubeProb_def, hfilt, Finset.card_singleton, Fintype.card_fin]
    norm_num
  · classical
    rw [subsetProb_eq_card_filter_div]
    have hempty : ((zeroSubcube ({0} : Finset (Fin 2))).filter fun x : Fin 2 → Bool ↦
        φ₁ (cubeVec p x) = 2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hsum
      have hx0 : x 0 = false := mem_zeroSubcube_iff.mp hx 0 (Finset.mem_singleton_self 0)
      simp only [φ₁, LinearMap.add_apply, coordForm_apply, cubeVec_apply, hx0,
        boolToZMod_false, zero_add] at hsum
      cases hx1 : x 1
      · rw [hx1, boolToZMod_false] at hsum; exact h02 hsum
      · rw [hx1, boolToZMod_true] at hsum; exact h12 hsum
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Specialization of `linearIndependent_conditioning_drop` to `ZMod 3`: on `Fin 2 → Bool`,
`φ₀ = x₀` and `φ₁ = x₀ + x₁` are linearly independent over `ZMod 3`, `cubeProb (φ₁ = 2) = 1 / 4`,
and conditioning on `zeroSubcube {0}` drops the probability of `φ₁ = 2` to `0`. -/
theorem linearIndependent_conditioning_drop_zmod_three :
    let φ₀ : (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := coordForm 3 0
    let φ₁ : (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := coordForm 3 0 + coordForm 3 1
    LinearIndependent (ZMod 3) ![φ₀, φ₁] ∧
      cubeProb (fun x ↦ φ₁ (cubeVec 3 x) = 2) = 1 / 4 ∧
      subsetProb (zeroSubcube ({0} : Finset (Fin 2)))
        (zeroSubcube_nonempty ({0} : Finset (Fin 2))) (fun x ↦ φ₁ (cubeVec 3 x) = 2) = 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact linearIndependent_conditioning_drop 3 le_rfl

end ProbabilisticDependence

end Papers.arxiv_2309_14229
