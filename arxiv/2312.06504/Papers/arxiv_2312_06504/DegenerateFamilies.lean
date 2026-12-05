module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.ExtendedSplittings
public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Infinite Families of Degenerate Quantum Duadic Codes (Section 4.1)

This module formalizes Theorem `\ref{T:5}` and Corollaries `\ref{C:Q2}` and `\ref{C:4}` from
Section 4.1 of `arXiv:2312.06504v1`:

* **Theorem `\ref{T:5}`** (`expandCodeword`, `codewordToPoly_expandCodeword`,
  `hammingNorm_expandCodeword`, `extSplit_evenLike_weight_preserve`,
  `extSplit_evenLike_weight_preserve_negTwo`): embedding `c(x) ↦ c(x^{n₁})` maps the even-like
  code `C_U` weight-preservingly into `C_S`, proving `d(C_S) ≤ d(C_U) < n₂` for extended
  `μ_b`-splittings with `Nat.Coprime 3 n₂` (and unconditionally when `b = -2`).
* **Corollary `\ref{C:Q2}` & Corollary `\ref{C:4}`** (`cor_CQ2`, `cor_C4_part1`, `cor_C4_part2`):
  infinite families of degenerate binary quantum stabilizer codes `[[3^i n₀ n₂, 3^i, d]]₂` with
  `d ≥ √(n₀ n₂)`, positive asymptotic rate `1 / (n₀ n₂) > 0`, and unbounded minimum distance.

## Main declarations

* `Papers.arxiv_2312_06504.expandCodeword`, `codewordToPoly_expandCodeword`,
  `hammingNorm_expandCodeword`, `extSplit_evenLike_weight_preserve`,
  `extSplit_evenLike_weight_preserve_negTwo`
* `Papers.arxiv_2312_06504.cor_CQ2`
* `Papers.arxiv_2312_06504.cor_C4_part1`, `Papers.arxiv_2312_06504.cor_C4_part2`

## Source correspondence

* Section 4.1: `Theorem \ref{T:5}`, `Corollary \ref{C:Q2}`, `Corollary \ref{C:4}`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Theorem `\ref{T:5}`: Distance upper bound `d(C_S) ≤ d(C_U) < n₂` -/

section TheoremT5

/-- Expansion embedding `c(x) ↦ c(x^{n₁})` mapping a length-`n₂` vector to length `n₁ * n₂`. -/
noncomputable def expandCodeword (n₁ n₂ : ℕ) (c : Fin n₂ → GF4) : Fin (n₁ * n₂) → GF4 :=
  fun k ↦ if h : k.1 % n₁ = 0 ∧ k.1 / n₁ < n₂ then c ⟨k.1 / n₁, h.2⟩ else 0

/-- Definitional unfolding of `expandCodeword`. -/
theorem expandCodeword_def (n₁ n₂ : ℕ) (c : Fin n₂ → GF4) :
    expandCodeword n₁ n₂ c =
      fun k ↦ if h : k.1 % n₁ = 0 ∧ k.1 / n₁ < n₂ then c ⟨k.1 / n₁, h.2⟩ else 0 := rfl

/-- `codewordToPoly (expandCodeword n₁ n₂ c) = (codewordToPoly c).comp (Polynomial.X ^ n₁)`. -/
theorem codewordToPoly_expandCodeword {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (c : Fin n₂ → GF4) :
    codewordToPoly (expandCodeword n₁ n₂ c) = (codewordToPoly c).comp (Polynomial.X ^ n₁) := by
  have hc_sum : (codewordToPoly c).comp (Polynomial.X ^ n₁) =
      ∑ j : Fin n₂, C (c j) * Polynomial.X ^ (n₁ * j.1) := by
    change (∑ j : Fin n₂, Polynomial.monomial (j : ℕ) (c j)).comp (Polynomial.X ^ n₁) = _
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
  ext m
  rw [hc_sum]
  have hcoeff_sum : (∑ j : Fin n₂, C (c j) * Polynomial.X ^ (n₁ * j.1)).coeff m =
      ∑ j : Fin n₂, (C (c j) * Polynomial.X ^ (n₁ * j.1)).coeff m := by
    simpa only [Polynomial.lcoeff_apply] using
      map_sum (Polynomial.lcoeff GF4 m) (fun j : Fin n₂ ↦ C (c j) * Polynomial.X ^ (n₁ * j.1))
        Finset.univ
  rw [hcoeff_sum]
  by_cases hm : m < n₁ * n₂
  · have hm_fin : (⟨m, hm⟩ : Fin (n₁ * n₂)).1 = m := rfl
    rw [← hm_fin, TauCeti.coeff_codewordToPoly, expandCodeword_def]
    dsimp only
    by_cases hm_mod : m % n₁ = 0
    · have hj_lt : m / n₁ < n₂ := Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ hm)
      split_ifs with hc
      · rw [Finset.sum_eq_single ⟨m / n₁, hj_lt⟩]
        · rw [Polynomial.coeff_C_mul_X_pow]
          have hdiv := Nat.div_add_mod m n₁
          have hmul_eq : n₁ * (⟨m / n₁, hj_lt⟩ : Fin n₂).1 = m := by
            dsimp only; omega
          split_ifs with heq
          · rfl
          · exact False.elim (heq hmul_eq.symm)
        · intro j _ hj_ne
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with hj_eq
          · exfalso
            apply hj_ne
            exact Fin.ext (by dsimp only; rw [hj_eq, Nat.mul_div_cancel_left _ hn₁])
          · rfl
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · exact False.elim (hc ⟨hm_mod, hj_lt⟩)
    · split_ifs with hc
      · exact False.elim (hm_mod hc.1)
      · symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with hj_eq
        · exfalso
          apply hm_mod
          rw [hj_eq, Nat.mul_mod_right]
        · rfl
  · rw [TauCeti.coeff_codewordToPoly_of_ge (expandCodeword n₁ n₂ c) (le_of_not_gt hm)]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hj_eq
    · exfalso
      apply hm
      rw [hj_eq]
      exact Nat.mul_lt_mul_of_pos_left j.isLt hn₁
    · rfl

/-- `expandCodeword` preserves Hamming weight for `0 < n₁`. -/
theorem hammingNorm_expandCodeword {n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (c : Fin n₂ → GF4) :
    let _ := Classical.decEq GF4
    hammingNorm (expandCodeword n₁ n₂ c) = hammingNorm c := by
  classical
  dsimp only
  symm
  rw [hammingNorm, hammingNorm]
  refine Finset.card_bij
    (fun j _ ↦ ⟨n₁ * j.1, Nat.mul_lt_mul_of_pos_left j.isLt hn₁⟩) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [expandCodeword_def]
    dsimp only
    have hm0 : (n₁ * j.1) % n₁ = 0 := Nat.mul_mod_right _ _
    have hdiv : (n₁ * j.1) / n₁ = j.1 := Nat.mul_div_cancel_left _ hn₁
    split_ifs with hc
    · simpa [Fin.ext_iff, hdiv] using hj.2
    · exact False.elim (hc ⟨hm0, by rw [hdiv]; exact j.isLt⟩)
  · intro j₁ _ j₂ _ heq
    have hv := congrArg Fin.val heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hn₁ hv)
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hk_nz := hk.2
    rw [expandCodeword_def] at hk_nz
    dsimp only at hk_nz
    split_ifs at hk_nz with hk_cond
    · refine ⟨⟨k.1 / n₁, hk_cond.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_nz⟩, ?_⟩
      ext
      dsimp only
      have h := Nat.div_add_mod k.1 n₁
      omega
    · exact False.elim (hk_nz rfl)

private lemma card_U₀_eq_one_of_extSplit {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂)
    (a : GF4ˣ) {b : ℤ} {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT_union_eq : T₀ ∪ T₁ ∪ T₂ = omegaSet n₁ (orderOf a))
    (hU : IsSplitting n₂ a U₀ U₁ U₂ b)
    (hS : IsSplitting (n₁ * n₂) a (extSplitX n₁ n₂ a T₀)
      (extSplitSet n₁ n₂ a T₁ U₁) (extSplitSet n₁ n₂ a T₂ U₂) b) :
    U₀.card = 1 := by
  have hn_odd : Odd (n₁ * n₂) := hn₁.mul hn₂
  have hT_disj01 : Disjoint T₀ T₁ := Finset.disjoint_left.mpr fun i hi0 hi1 ↦
    Finset.disjoint_left.mp hS.disjoint_XS₁
      (by rw [extSplitX_def, extLiftT_def]; exact Finset.mem_image_of_mem _ hi0)
      (by rw [extSplitSet_def, Finset.mem_union, extLiftT_def]
          exact Or.inl (Finset.mem_image_of_mem _ hi1))
  have hT_disj02 : Disjoint T₀ T₂ := Finset.disjoint_left.mpr fun i hi0 hi2 ↦
    Finset.disjoint_left.mp hS.disjoint_XS₂
      (by rw [extSplitX_def, extLiftT_def]; exact Finset.mem_image_of_mem _ hi0)
      (by rw [extSplitSet_def, Finset.mem_union, extLiftT_def]
          exact Or.inl (Finset.mem_image_of_mem _ hi2))
  have hT_disj12 : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
    Finset.disjoint_left.mp hS.disjoint_S₁S₂
      (by rw [extSplitSet_def, Finset.mem_union, extLiftT_def]
          exact Or.inl (Finset.mem_image_of_mem _ hi1))
      (by rw [extSplitSet_def, Finset.mem_union, extLiftT_def]
          exact Or.inl (Finset.mem_image_of_mem _ hi2))
  have hT_sum : T₀.card + T₁.card + T₂.card = n₁ := by
    rw [← Finset.card_union_of_disjoint hT_disj01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT_disj02, hT_disj12⟩),
      hT_union_eq, card_omegaSet hn₁.pos a]
  have hS_sum : (extSplitX n₁ n₂ a T₀).card + (extSplitSet n₁ n₂ a T₁ U₁).card +
      (extSplitSet n₁ n₂ a T₂ U₂).card = n₁ * n₂ := by
    rw [← Finset.card_union_of_disjoint hS.disjoint_XS₁,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hS.disjoint_XS₂, hS.disjoint_S₁S₂⟩),
      hS.union_eq, card_omegaSet hn_odd.pos a]
  have hU_sum : U₀.card + U₁.card + U₂.card = n₂ := by
    rw [← Finset.card_union_of_disjoint hU.disjoint_XS₁,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hU.disjoint_XS₂, hU.disjoint_S₁S₂⟩),
      hU.union_eq, card_omegaSet hn₂.pos a]
  have hS₀_le : (extSplitX n₁ n₂ a T₀).card ≤ T₀.card := by
    rw [extSplitX_def, extLiftT_def]; exact Finset.card_image_le
  have hS₁_le : (extSplitSet n₁ n₂ a T₁ U₁).card ≤ T₁.card + n₁ * U₁.card := by
    rw [extSplitSet_def]
    calc (extLiftT n₁ n₂ a T₁ ∪ extLiftU n₁ n₂ a U₁).card
        ≤ (extLiftT n₁ n₂ a T₁).card + (extLiftU n₁ n₂ a U₁).card := Finset.card_union_le _ _
      _ ≤ T₁.card + n₁ * U₁.card := by
          rw [extLiftT_def, card_extLiftU hn₁.pos hn₂.pos]
          exact Nat.add_le_add_right Finset.card_image_le _
  have hS₂_le : (extSplitSet n₁ n₂ a T₂ U₂).card ≤ T₂.card + n₁ * U₂.card := by
    rw [extSplitSet_def]
    calc (extLiftT n₁ n₂ a T₂ ∪ extLiftU n₁ n₂ a U₂).card
        ≤ (extLiftT n₁ n₂ a T₂).card + (extLiftU n₁ n₂ a U₂).card := Finset.card_union_le _ _
      _ ≤ T₂.card + n₁ * U₂.card := by
          rw [extLiftT_def, card_extLiftU hn₁.pos hn₂.pos]
          exact Nat.add_le_add_right Finset.card_image_le _
  have hmul_le : n₁ * n₂ ≤ n₁ * (1 + (U₁.card + U₂.card)) := by
    calc n₁ * n₂ = (extSplitX n₁ n₂ a T₀).card + (extSplitSet n₁ n₂ a T₁ U₁).card +
          (extSplitSet n₁ n₂ a T₂ U₂).card := hS_sum.symm
      _ ≤ T₀.card + (T₁.card + n₁ * U₁.card) + (T₂.card + n₁ * U₂.card) := by omega
      _ = (T₀.card + T₁.card + T₂.card) + n₁ * (U₁.card + U₂.card) := by ring
      _ = n₁ * (1 + (U₁.card + U₂.card)) := by rw [hT_sum]; ring
  have hn₂_le := Nat.le_of_mul_le_mul_left hmul_le hn₁.pos
  have hU₀_pos := hU.nonempty_X.card_pos
  omega

private lemma eq_extBaseU0_of_dvd_val {n₂ : ℕ} (hn₂ : Odd n₂) (a : GF4ˣ)
    (hcop3 : Nat.Coprime 3 n₂) (ht : orderOf a = 3)
    {s : ZMod (orderOf a * n₂)} (hs_omega : s ∈ omegaSet n₂ (orderOf a))
    (hdvd : n₂ ∣ s.val) : s = extBaseU0 a n₂ := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hmul : orderOf a * n₂ = 3 * n₂ := congrArg (· * n₂) ht
  obtain ⟨q, hq⟩ := hdvd
  have hs_lt : s.val < 3 * n₂ := hmul ▸ s.val_lt
  have hq_lt : q < 3 := by
    rw [hq, mul_comm] at hs_lt
    exact Nat.lt_of_mul_lt_mul_right hs_lt
  have hs3 : s.val % 3 = 1 := by
    have hm := (mem_omegaSet_iff hn₂.pos a s).mp hs_omega
    exact (congrArg (fun t ↦ s.val % t) ht).symm.trans (hm.trans (by rw [ht]))
  have hndvd3 : ¬ 3 ∣ n₂ := Nat.prime_three.coprime_iff_not_dvd.mp hcop3
  have hlt_b : extShiftCoeff a n₂ * n₂ < orderOf a * n₂ := by
    have := hn₂.pos
    rw [hmul, extShiftCoeff_def]; split_ifs <;> omega
  have hu0_val : (extBaseU0 a n₂).val = extShiftCoeff a n₂ * n₂ := by
    rw [extBaseU0_def, ZMod.val_natCast_of_lt hlt_b]
  apply ZMod.val_injective
  rw [hq, hu0_val, extShiftCoeff_def]
  split_ifs with h1
  · have hn1 : n₂ % 3 = 1 := h1.resolve_left (by rw [ht]; decide)
    interval_cases q <;> omega
  · have hn2 : n₂ % 3 = 2 := by
      have : n₂ % 3 ≠ 1 := fun h1' ↦ h1 (Or.inr h1')
      omega
    interval_cases q <;> omega

/-- **Theorem `\ref{T:5}`**: Let `(S₀, S₁, S₂)` be the extended `μ_b`-splitting of
`(T₀, T₁, T₂)` (length `n₁`) and `(U₀, U₁, U₂)` (length `n₂`, with `Nat.Coprime 3 n₂` as in
Theorem `\ref{T:4}`), and let `C_S` and `C_U` be the even-like `a`-constacyclic codes with
defining sets `S₀ ∪ S₁` and `U₀ ∪ U₁`.
1. For every `c ∈ C_U`, `expandCodeword n₁ n₂ c ∈ C_S` with equal Hamming weight.
2. `d(C_S) ≤ d(C_U)`.
3. `d(C_U) < n₂`. -/
theorem extSplit_evenLike_weight_preserve {n₁ n₂ : ℕ} (hn₁ : Odd n₁)
    (hn₂ : Odd n₂) (a : GF4ˣ) {b : ℤ} {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT_union_eq : T₀ ∪ T₁ ∪ T₂ = omegaSet n₁ (orderOf a))
    (hU : IsSplitting n₂ a U₀ U₁ U₂ b)
    (hS : IsSplitting (n₁ * n₂) a (extSplitX n₁ n₂ a T₀)
      (extSplitSet n₁ n₂ a T₁ U₁) (extSplitSet n₁ n₂ a T₂ U₂) b)
    (hcop3 : Nat.Coprime 3 n₂)
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {δ : K} (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) :
    let hS₀₁ := isCyclotomicUnion_union hS.isUnion_X hS.isUnion_S₁
    let hU₀₁ := isCyclotomicUnion_union hU.isUnion_X hU.isUnion_S₁
    let hβ : IsConstacyclicRoot n₂ a (δ ^ n₁) :=
      ⟨by
        have hp := hδ.1.pow_of_dvd hn₁.pos.ne' ⟨orderOf a * n₂, by ring⟩
        have hdiv : orderOf a * (n₁ * n₂) / n₁ = orderOf a * n₂ := by
          rw [mul_left_comm, Nat.mul_div_cancel_left _ hn₁.pos]
        rwa [hdiv] at hp,
        by rw [← pow_mul, hδ.2]⟩
    let C_S := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ hS₀₁)
    let C_U := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ hU₀₁)
    (∀ c ∈ C_U,
      expandCodeword n₁ n₂ c ∈ C_S ∧
      (let _ := Classical.decEq GF4; hammingNorm (expandCodeword n₁ n₂ c) = hammingNorm c)) ∧
    (let _ := Classical.decEq GF4; (C_S : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist) ≤
      (let _ := Classical.decEq GF4; (C_U : Set (Fin n₂ → GF4)).hammingMinDist) ∧
    (let _ := Classical.decEq GF4; (C_U : Set (Fin n₂ → GF4)).hammingMinDist) < n₂ := by
  classical
  intro hS₀₁ hU₀₁ hβ C_S C_U
  have hn_odd : Odd (n₁ * n₂) := hn₁.mul hn₂
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul hn_odd.pos a
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hu0_mem : extBaseU0 a n₂ ∈ U₀ := extBaseU0_mem_of_splitting hn₂ a hU (Or.inr hcop3)
  have hT₀_sub : T₀ ⊆ omegaSet n₁ (orderOf a) := by
    rw [← hT_union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hT₁_sub : T₁ ⊆ omegaSet n₁ (orderOf a) := by
    rw [← hT_union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hpart1 : ∀ c ∈ C_U,
      expandCodeword n₁ n₂ c ∈ C_S ∧ hammingNorm (expandCodeword n₁ n₂ c) = hammingNorm c := by
    intro c hcU
    refine ⟨?_, hammingNorm_expandCodeword hn₁.pos c⟩
    rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn_odd a hδ]
    rw [mem_cyclicCodeOfGenPoly_genPolyOfSet_iff hn₂ a hβ] at hcU
    intro v hv
    rw [codewordToPoly_expandCodeword hn₁.pos, Polynomial.aeval_comp, map_pow, aeval_X]
    let u := ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) v
    have hu_mem : u ∈ U₀ ∪ U₁ := by
      dsimp only [u]
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · rw [extSplitX_def] at hv0
        rw [castHom_mem_extLiftT hn₁.pos a hT₀_sub hv0]
        exact Finset.mem_union_left _ hu0_mem
      · rw [extSplitSet_def] at hv1
        rcases Finset.mem_union.mp hv1 with hvT₁ | hvU₁
        · rw [castHom_mem_extLiftT hn₁.pos a hT₁_sub hvT₁]
          exact Finset.mem_union_left _ hu0_mem
        · rw [mem_extLiftU_iff hn₁.pos hn₂.pos] at hvU₁
          exact Finset.mem_union_right _ hvU₁
    have hmod_u : v.val ≡ u.val [MOD (orderOf a * n₂)] := by
      have hz : ((v.val : ℕ) : ZMod (orderOf a * n₂)) = ((u.val : ℕ) : ZMod (orderOf a * n₂)) := by
        dsimp only [u]
        rw [ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hz
    have hpow_eq : (δ ^ v.val) ^ n₁ = (δ ^ n₁) ^ u.val := by
      rw [← pow_mul, mul_comm v.val n₁, pow_mul]
      exact pow_eq_pow_of_modEq hβ.1.pow_eq_one hmod_u
    rw [hpow_eq]
    exact hcU u hu_mem
  have hU₀₁_sub : U₀ ∪ U₁ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]
    exact Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      (Finset.subset_union_right.trans Finset.subset_union_left)
  have hdim_CU : Module.finrank GF4 C_U = U₁.card := by
    have hCU_dim := finrank_cyclicCodeOfGenPoly_genPolyOfSet hn₂.pos a hβ hU₀₁_sub hU₀₁
    have hU_sum : U₀.card + U₁.card + U₂.card = n₂ := by
      rw [← Finset.card_union_of_disjoint hU.disjoint_XS₁,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hU.disjoint_XS₂, hU.disjoint_S₁S₂⟩),
        hU.union_eq, card_omegaSet hn₂.pos a]
    have hU₁₂ : U₁.card = U₂.card := by
      rw [← hU.map_S₁,
        Finset.card_image_of_injective _ (multiplier_injective_of_gcd hU.coprime_mul)]
    rw [hCU_dim, Finset.card_union_of_disjoint hU.disjoint_XS₁]
    omega
  have hCU_ne : C_U ≠ ⊥ := by
    intro hbot
    have hdim0 := congrArg (fun M : LinearCode GF4 (Fin n₂) ↦ Module.finrank GF4 M) hbot
    rw [hdim_CU, finrank_bot] at hdim0
    exact hU.nonempty_S₁.card_pos.ne' hdim0
  have hpart2 : (C_S : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist ≤
      (C_U : Set (Fin n₂ → GF4)).hammingMinDist := by
    have hCU_add : C_U.toAddSubgroup ≠ ⊥ := fun h ↦ hCU_ne (Submodule.toAddSubgroup_injective h)
    obtain ⟨c, hcU, hc_ne, hc_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hCU_add
    have hcS := (hpart1 c hcU).1
    have hcS_ne : expandCodeword n₁ n₂ c ≠ 0 := by
      intro h0
      have hw0 : hammingNorm (expandCodeword n₁ n₂ c) = hammingNorm c :=
        hammingNorm_expandCodeword hn₁.pos c
      rw [h0, hammingNorm_zero] at hw0
      exact hc_ne (hammingNorm_eq_zero.mp hw0.symm)
    calc (C_S : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist
        ≤ hammingNorm (expandCodeword n₁ n₂ c) :=
          Set.hammingMinDist_le_hammingNorm C_S.zero_mem hcS hcS_ne
      _ = hammingNorm c := hammingNorm_expandCodeword hn₁.pos c
      _ = (C_U : Set (Fin n₂ → GF4)).hammingMinDist := hc_wt
  have hU₁_ge2 : 2 ≤ U₁.card := by
    by_contra hlt2
    have hU₁_pos := hU.nonempty_S₁.card_pos
    have hU₁_card1 : U₁.card = 1 := by omega
    obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hU₁_card1
    have hsU₁ : s ∈ U₁ := by rw [hs_eq]; exact Finset.mem_singleton_self s
    have h4s : s * (4 : ZMod (orderOf a * n₂)) = s := by
      have hmem : s * (4 : ZMod (orderOf a * n₂)) ∈ U₁ :=
        hU.isUnion_S₁ s hsU₁ ((ZMod.mem_cyclotomicCoset).mpr ⟨1, by simp⟩)
      rwa [hs_eq, Finset.mem_singleton] at hmem
    have h3s : ((3 * s.val : ℕ) : ZMod (orderOf a * n₂)) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h4sub : (4 : ZMod (orderOf a * n₂)) * s - s = 0 := by
        rw [mul_comm (4 : ZMod (orderOf a * n₂)) s, h4s, sub_self]
      linear_combination h4sub
    have hdvd_3s : orderOf a * n₂ ∣ 3 * s.val := (ZMod.natCast_eq_zero_iff _ _).mp h3s
    have hs_ne_u0 : s ≠ extBaseU0 a n₂ := fun heq ↦
      Finset.disjoint_left.mp hU.disjoint_XS₁ (heq ▸ hu0_mem) hsU₁
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · have hmul : orderOf a * n₂ = n₂ := by rw [ht, one_mul]
      have hdvd_s : n₂ ∣ s.val :=
        hcop3.symm.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left n₂ _) hdvd_3s)
      have hs_lt : s.val < n₂ := s.val_lt.trans_eq hmul
      have hs0 : s.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_s hs_lt
      have hu0_0 : (extBaseU0 a n₂).val = 0 := by
        have hdvd0 : orderOf a * n₂ ∣ extShiftCoeff a n₂ * n₂ := by
          refine ⟨extShiftCoeff a n₂, ?_⟩
          rw [hmul, mul_comm]
        rw [extBaseU0_def, ZMod.val_natCast, Nat.mod_eq_zero_of_dvd hdvd0]
      exact hs_ne_u0 (ZMod.val_injective _ (hs0.trans hu0_0.symm))
    · have hmul : orderOf a * n₂ = 3 * n₂ := congrArg (· * n₂) ht
      have hd3 : 3 * n₂ ∣ 3 * s.val := hmul ▸ hdvd_3s
      have hn₂_dvd : n₂ ∣ s.val := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd3
      have hs_omega : s ∈ omegaSet n₂ (orderOf a) := by
        rw [← hU.union_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hsU₁)
      exact hs_ne_u0 (eq_extBaseU0_of_dvd_val hn₂ a hcop3 ht hs_omega hn₂_dvd)
  have hpart3 : (C_U : Set (Fin n₂ → GF4)).hammingMinDist < n₂ := by
    have hsb := TauCeti.finrank_add_hammingMinDist_le_card_add_one hCU_ne
    rw [Fintype.card_fin, hdim_CU] at hsb
    omega
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Theorem `\ref{T:5}` (`μ_{-2}` specialization)**: When `b = -2`, `Nat.Coprime 3 n₂` holds
automatically from the extended splitting condition, yielding `d(C_S) ≤ d(C_U) < n₂` directly. -/
theorem extSplit_evenLike_weight_preserve_negTwo {n₁ n₂ : ℕ} (hn₁ : Odd n₁)
    (hn₂ : Odd n₂) (a : GF4ˣ) {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT_union_eq : T₀ ∪ T₁ ∪ T₂ = omegaSet n₁ (orderOf a))
    (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2))
    (hS : IsSplitting (n₁ * n₂) a (extSplitX n₁ n₂ a T₀)
      (extSplitSet n₁ n₂ a T₁ U₁) (extSplitSet n₁ n₂ a T₂ U₂) (-2))
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {δ : K} (hδ : IsConstacyclicRoot (n₁ * n₂) a δ) :
    let hS₀₁ := isCyclotomicUnion_union hS.isUnion_X hS.isUnion_S₁
    let hU₀₁ := isCyclotomicUnion_union hU.isUnion_X hU.isUnion_S₁
    let hβ : IsConstacyclicRoot n₂ a (δ ^ n₁) :=
      ⟨by
        have hp := hδ.1.pow_of_dvd hn₁.pos.ne' ⟨orderOf a * n₂, by ring⟩
        have hdiv : orderOf a * (n₁ * n₂) / n₁ = orderOf a * n₂ := by
          rw [mul_left_comm, Nat.mul_div_cancel_left _ hn₁.pos]
        rwa [hdiv] at hp,
        by rw [← pow_mul, hδ.2]⟩
    let C_S := cyclicCodeOfGenPoly (n₁ * n₂) (genPolyOfSet (Nat.mul_pos hn₁.pos hn₂.pos) a hδ hS₀₁)
    let C_U := cyclicCodeOfGenPoly n₂ (genPolyOfSet hn₂.pos a hβ hU₀₁)
    (∀ c ∈ C_U,
      expandCodeword n₁ n₂ c ∈ C_S ∧
      (let _ := Classical.decEq GF4; hammingNorm (expandCodeword n₁ n₂ c) = hammingNorm c)) ∧
    (let _ := Classical.decEq GF4; (C_S : Set (Fin (n₁ * n₂) → GF4)).hammingMinDist) ≤
      (let _ := Classical.decEq GF4; (C_U : Set (Fin n₂ → GF4)).hammingMinDist) ∧
    (let _ := Classical.decEq GF4; (C_U : Set (Fin n₂ → GF4)).hammingMinDist) < n₂ := by
  have hU₀_card := card_U₀_eq_one_of_extSplit hn₁ hn₂ a hT_union_eq hU hS
  have hcop3 : Nat.Coprime 3 n₂ := by
    rcases coprime_three_of_splitting_card_eq_one hn₂ a hU hU₀_card with rfl | hcop
    · refine Nat.prime_three.coprime_iff_not_dvd.mpr fun hd3 ↦ ?_
      have hne₂ : NeZero (orderOf (1 : GF4ˣ) * n₂) := neZero_orderOf_mul hn₂.pos 1
      have hm1 : orderOf (1 : GF4ˣ) * n₂ = n₂ := by rw [orderOf_one, one_mul]
      have hn₂_ge3 : 3 ≤ n₂ := Nat.le_of_dvd hn₂.pos hd3
      let u : ZMod (orderOf (1 : GF4ˣ) * n₂) := ((n₂ / 3 : ℕ) : ZMod (orderOf (1 : GF4ˣ) * n₂))
      have hu_fix_mul : multiplier (orderOf (1 : GF4ˣ) * n₂) (-2) u = u := by
        have h3u : ((3 * (n₂ / 3) : ℕ) : ZMod (orderOf (1 : GF4ˣ) * n₂)) = 0 := by
          rw [Nat.mul_div_cancel' hd3, ZMod.natCast_eq_zero_iff]
          exact hm1.dvd
        push_cast at h3u
        rw [multiplier_apply]
        linear_combination -h3u
      have hu_not_U₁ : u ∉ U₁ := fun hu1 ↦ by
        have hu2 : u ∈ U₂ := hu_fix_mul ▸ hU.map_S₁ ▸ Finset.mem_image_of_mem _ hu1
        exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ hu1 hu2
      have hu_not_U₂ : u ∉ U₂ := fun hu2 ↦ by
        have hu1 : u ∈ U₁ := hu_fix_mul ▸ hU.map_S₂ ▸ Finset.mem_image_of_mem _ hu2
        exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ hu1 hu2
      have hu_omega : u ∈ omegaSet n₂ (orderOf (1 : GF4ˣ)) := by
        rw [mem_omegaSet_iff hn₂.pos 1]
        calc u.val % orderOf (1 : GF4ˣ)
            = u.val % 1 := congrArg (fun t ↦ u.val % t) orderOf_one
          _ = 0 := Nat.mod_one _
          _ = 1 % 1 := (Nat.mod_one 1).symm
          _ = 1 % orderOf (1 : GF4ˣ) := congrArg (fun t ↦ 1 % t) orderOf_one.symm
      have hu_U₀ : u ∈ U₀ := by
        rw [← hU.union_eq, Finset.mem_union, Finset.mem_union] at hu_omega
        rcases hu_omega with (h0 | h1) | h2
        · exact h0
        · exact False.elim (hu_not_U₁ h1)
        · exact False.elim (hu_not_U₂ h2)
      have h0_U₀ : (0 : ZMod (orderOf (1 : GF4ˣ) * n₂)) ∈ U₀ := by
        have h := extBaseU0_mem_of_splitting hn₂ 1 hU (Or.inl rfl)
        have hzero : extBaseU0 (1 : GF4ˣ) n₂ = 0 := by
          rw [extBaseU0_def, ZMod.natCast_eq_zero_iff]
          exact hm1.dvd.trans (dvd_mul_left n₂ (extShiftCoeff 1 n₂))
        rwa [hzero] at h
      have hu_ne0 : u ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        have hlt : n₂ / 3 < orderOf (1 : GF4ˣ) * n₂ := by
          rw [hm1]; exact Nat.div_lt_self hn₂.pos (by decide)
        rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
        have : 0 < n₂ / 3 := Nat.div_pos hn₂_ge3 (by decide)
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hU₀_card
      rw [hx, Finset.mem_singleton] at hu_U₀ h0_U₀
      exact hu_ne0 (hu_U₀.trans h0_U₀.symm)
    · exact hcop
  exact extSplit_evenLike_weight_preserve hn₁ hn₂ a hT_union_eq hU hS hcop3 hδ

end TheoremT5

/-! ### Corollaries `\ref{C:Q2}` and `\ref{C:4}`: Infinite degenerate quantum duadic families -/

section CorollaryCQ2AndC4

private lemma orderOf_four_dvd_of_dvd {d m : ℕ} (hd : d ∣ m) :
    orderOf (4 : ZMod d) ∣ orderOf (4 : ZMod m) := by
  have hm_pow : (4 : ZMod m) ^ orderOf (4 : ZMod m) = 1 := pow_orderOf_eq_one _
  have hcast := congrArg (ZMod.castHom hd (ZMod d)) hm_pow
  rw [map_pow, map_one, map_ofNat] at hcast
  exact orderOf_dvd_of_pow_eq_one hcast

private lemma extSplit_intersect_bch {i n₀ n₂ : ℕ} (a : GF4ˣ)
    (hn₀ : 1 < n₀) (hn₂ : 1 < n₂) (hn_odd : Odd (3 ^ i * n₀ * n₂))
    {S₀ S₁ S₂ : Finset (ZMod (orderOf a * (3 ^ i * n₀ * n₂)))}
    (hS : IsSplitting (3 ^ i * n₀ * n₂) a S₀ S₁ S₂ (-2))
    (hS_dvd : ∀ s ∈ S₀, n₀ * n₂ ∣ s.val)
    (hcop3_prod : Nat.Coprime (n₀ * n₂) 3)
    {K : Type} [Field K] [Algebra GF4 K] [Finite K] {δ : K}
    (hδ : IsConstacyclicRoot (3 ^ i * n₀ * n₂) a δ)
    (hS₁₂ : IsCyclotomicUnion (orderOf a * (3 ^ i * n₀ * n₂)) (S₁ ∪ S₂))
    (hS₀_card' : S₀.card = 3 ^ i) :
    let n := 3 ^ i * n₀ * n₂
    let E := cyclicCodeOfGenPoly n (genPolyOfSet hn_odd.pos a hδ hS₁₂)
    n₀ * n₂ ≤ (let _ := Classical.decEq GF4; (E : Set (Fin n → GF4)).hammingMinDist) := by
  classical
  intro n E
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn_odd.pos a
  have : NeZero (n₀ * n₂) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  have hS₁₂_sub : S₁ ∪ S₂ ⊆ omegaSet n (orderOf a) := by
    rw [union_sdiff_eq_sdiff_of_splitting hS]; exact Finset.sdiff_subset
  have hE_ne : E ≠ ⊥ := fun hbot ↦ by
    have hdim := congrArg (fun M : LinearCode GF4 (Fin n) ↦ Module.finrank GF4 M) hbot
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_odd.pos a hδ hS₁₂_sub hS₁₂,
      union_sdiff_eq_sdiff_of_splitting hS,
      Finset.card_sdiff_of_subset (by
        rw [← hS.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left),
      card_omegaSet hn_odd.pos a, hS₀_card', finrank_bot] at hdim
    have hgt1 : 1 < n₀ * n₂ := one_lt_mul hn₀.le hn₂
    have h3i_lt : 3 ^ i < 3 ^ i * n₀ * n₂ := by
      calc 3 ^ i = 3 ^ i * 1 := (mul_one _).symm
        _ < 3 ^ i * (n₀ * n₂) := Nat.mul_lt_mul_of_pos_left hgt1 (pow_pos (by decide) i)
        _ = 3 ^ i * n₀ * n₂ := by ring
    exact absurd (hdim.symm.trans (Nat.sub_sub_self h3i_lt.le))
      (pow_pos (by decide : 0 < 3) i).ne
  let l : ℤ :=
    if orderOf a = 1 then 1
    else if (n₀ * n₂) % 3 = 1 then ((n₀ * n₂ : ℕ) : ℤ) + 3
    else 2 * ((n₀ * n₂ : ℕ) : ℤ) + 3
  have h2_le : 2 ≤ n₀ * n₂ := le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hn₀ hn₂)
  refine le_hammingMinDist_constacyclic_bch hn_odd a hδ hE_ne h2_le ⟨l, ?_⟩
  intro j hj
  rw [Finset.mem_range] at hj
  rw [definingSet_genPolyOfSet hn_odd.pos a hδ hS₁₂_sub hS₁₂,
    union_sdiff_eq_sdiff_of_splitting hS, Finset.mem_sdiff]
  let s : ZMod (orderOf a * n) :=
    ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod (orderOf a * n))
  have hs_omega : s ∈ omegaSet n (orderOf a) := by
    rw [mem_omegaSet_iff hn_odd.pos a]
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · exact (congrArg (fun t ↦ s.val % t) ht).trans (by simp [ht, Nat.mod_one])
    · have h3_dvd : 3 ∣ orderOf a * n := ⟨n, by rw [ht]⟩
      have hl_mod : (l : ZMod 3) = 1 := by
        dsimp only [l]
        rw [ht, ite_eq_right_iff.mpr fun h ↦ by omega]
        split_ifs with h1
        · have h1' : (((n₀ * n₂ : ℕ) : ℤ) : ZMod 3) = 1 := by
            exact_mod_cast
              (by rw [← ZMod.natCast_mod, h1, Nat.cast_one] : ((n₀ * n₂ : ℕ) : ZMod 3) = 1)
          rw [Int.cast_add, h1', Int.cast_ofNat]
          decide
        · have hnot3 : ¬ 3 ∣ n₀ * n₂ := (Nat.prime_three.coprime_iff_not_dvd).mp hcop3_prod.symm
          have h2 : (n₀ * n₂) % 3 = 2 := by omega
          have h2' : (((n₀ * n₂ : ℕ) : ℤ) : ZMod 3) = 2 := by
            exact_mod_cast
              (by rw [← ZMod.natCast_mod, h2, Nat.cast_ofNat] : ((n₀ * n₂ : ℕ) : ZMod 3) = 2)
          rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, h2', Int.cast_ofNat]
          decide
      have hs_mod : ZMod.castHom h3_dvd (ZMod 3) s = 1 := by
        dsimp only [s]
        rw [map_intCast]
        push_cast
        rw [hl_mod, show ((orderOf a : ℕ) : ZMod 3) = 0 by rw [ht]; decide,
          mul_zero, add_zero]
      have hs_val_mod : (s.val : ZMod 3) = 1 := by
        calc (s.val : ZMod 3) = (s.cast : ZMod 3) := by rw [ZMod.cast_eq_val]
          _ = ZMod.castHom h3_dvd (ZMod 3) s := (ZMod.castHom_apply _).symm
          _ = 1 := hs_mod
      have hm := congrArg ZMod.val hs_val_mod
      rw [ZMod.val_natCast, ZMod.val_one] at hm
      exact (congrArg (fun t ↦ s.val % t) ht).trans (hm.trans (by rw [ht]))
  refine ⟨hs_omega, fun hsS₀ ↦ ?_⟩
  have hn_dvd_s : n₀ * n₂ ∣ s.val := hS_dvd s hsS₀
  have hn_dvd_m : n₀ * n₂ ∣ orderOf a * n := by
    dsimp only [n]; exact ⟨orderOf a * 3 ^ i, by ring⟩
  have hs_n : ZMod.castHom hn_dvd_m (ZMod (n₀ * n₂)) s = 0 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hn_dvd_s
  have hs_n' : ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod (n₀ * n₂)) = 0 := by
    dsimp only [s] at hs_n; rwa [map_intCast] at hs_n
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · have hl1 : l = 1 := by dsimp only [l]; rw [ht]; simp
    rw [hl1, ht] at hs_n'
    have hcast : ((1 + j : ℕ) : ZMod (n₀ * n₂)) = 0 := by simpa using hs_n'
    have hdvd := (ZMod.natCast_eq_zero_iff (1 + j) (n₀ * n₂)).mp hcast
    have hle_j := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hzero : (((n₀ * n₂ : ℕ) : ℤ) : ZMod (n₀ * n₂)) = 0 := by
      exact_mod_cast ZMod.natCast_self (n₀ * n₂)
    have hl_val : ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod (n₀ * n₂)) =
        ((3 * (j + 1) : ℕ) : ZMod (n₀ * n₂)) := by
      dsimp only [l]
      rw [ht, ite_eq_right_iff.mpr fun h ↦ by omega]
      split_ifs
      · rw [Int.cast_add, Int.cast_add, Int.cast_mul, hzero, zero_add]
        push_cast; ring
      · rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, hzero, mul_zero, zero_add]
        push_cast; ring
    rw [hl_val, ZMod.natCast_eq_zero_iff] at hs_n'
    have hdvd : n₀ * n₂ ∣ j + 1 := hcop3_prod.dvd_of_dvd_mul_left hs_n'
    have hle_j := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma cor_CQ2_wlog (a : GF4ˣ) {i n₀ n₂ : ℕ}
    (hn₀ : 1 < n₀) (hn₂ : 1 < n₂) (hle : n₂ ≤ n₀) (hn : Odd (3 ^ i * n₀ * n₂))
    (hcop : ∀ j : ℕ, 1 ≤ j →
      j ≤ orderOf (4 : ZMod (orderOf a * (3 ^ i * n₀ * n₂))) →
      Nat.Coprime (n₀ * n₂) (2 ^ (2 * j - 1) + 1)) :
    let n := 3 ^ i * n₀ * n₂
    ∃ (C : LinearCode GF4 (Fin n)) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode a C ∧
      let Q := crssStabilizerCode hC
      Q.logicalDim = 3 ^ i ∧
      n₀ * n₂ ≤ Q.minDist ^ 2 ∧
      Q.IsDegenerate := by
  classical
  intro n
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hn_odd : Odd ((3 ^ i * n₀) * n₂) := by simpa [mul_assoc] using hn
  have hn₁_odd : Odd (3 ^ i * n₀) := (Nat.odd_mul.mp hn_odd).1
  have hn₂_odd : Odd n₂ := (Nat.odd_mul.mp hn_odd).2
  have hcop4_n : Nat.Coprime 4 (orderOf a * (3 ^ i * n₀ * n₂)) :=
    coprime_four_orderOf_mul hn a
  have hord_n_pos : 0 < orderOf (4 : ZMod (orderOf a * (3 ^ i * n₀ * n₂))) :=
    orderOf_pos_iff.mpr
      ((ZMod.isUnit_iff_coprime 4 _).mpr hcop4_n).isOfFinOrder
  have hcop_n₀ : ∀ j : ℕ, 1 ≤ j →
      j ≤ orderOf (4 : ZMod (orderOf a * (3 ^ i * n₀))) →
      Nat.Coprime n₀ (2 ^ (2 * j - 1) + 1) := by
    intro j hj1 hjr
    have hdvd : orderOf a * (3 ^ i * n₀) ∣ orderOf a * (3 ^ i * n₀ * n₂) :=
      ⟨n₂, by ring⟩
    have hle_ord : orderOf (4 : ZMod (orderOf a * (3 ^ i * n₀))) ≤
        orderOf (4 : ZMod (orderOf a * (3 ^ i * n₀ * n₂))) :=
      Nat.le_of_dvd hord_n_pos (orderOf_four_dvd_of_dvd hdvd)
    exact (hcop j hj1 (hjr.trans hle_ord)).coprime_dvd_left (dvd_mul_right n₀ n₂)
  have hcop_n₂ : ∀ j : ℕ, 1 ≤ j →
      j ≤ orderOf (4 : ZMod (orderOf a * n₂)) →
      Nat.Coprime n₂ (2 ^ (2 * j - 1) + 1) := by
    intro j hj1 hjr
    have hdvd : orderOf a * n₂ ∣ orderOf a * (3 ^ i * n₀ * n₂) :=
      ⟨3 ^ i * n₀, by ring⟩
    have hle_ord : orderOf (4 : ZMod (orderOf a * n₂)) ≤
        orderOf (4 : ZMod (orderOf a * (3 ^ i * n₀ * n₂))) :=
      Nat.le_of_dvd hord_n_pos (orderOf_four_dvd_of_dvd hdvd)
    exact (hcop j hj1 (hjr.trans hle_ord)).coprime_dvd_left (dvd_mul_left n₂ n₀)
  obtain ⟨T₀, T₁, T₂, hT, hT₀_card, hT₀_dvd⟩ :=
    exists_splitting_three_pow_mul_general i n₀ hn₀ hn₁_odd a hcop_n₀
  have hU_exists : ∃ U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂)),
      IsSplitting n₂ a U₀ U₁ U₂ (-2) := by
    have hn₂_0 : Odd (3 ^ 0 * n₂) := by simpa using hn₂_odd
    have hcop_n₂' : ∀ j : ℕ, 1 ≤ j →
        j ≤ orderOf (4 : ZMod (orderOf a * (3 ^ 0 * n₂))) →
        Nat.Coprime n₂ (2 ^ (2 * j - 1) + 1) := by
      intro j hj1 hjr
      have hord_eq : orderOf (4 : ZMod (orderOf a * (3 ^ 0 * n₂))) =
          orderOf (4 : ZMod (orderOf a * n₂)) :=
        congrArg (fun m ↦ orderOf (4 : ZMod (orderOf a * m))) (one_mul n₂)
      exact hcop_n₂ j hj1 (hjr.trans_eq hord_eq)
    obtain ⟨U₀', U₁', U₂', hU', _, _⟩ :=
      exists_splitting_three_pow_mul_general 0 n₂ hn₂ hn₂_0 a hcop_n₂'
    have htr : ∀ m : ℕ, m = n₂ →
        (∃ U₀ U₁ U₂ : Finset (ZMod (orderOf a * m)), IsSplitting m a U₀ U₁ U₂ (-2)) →
        ∃ U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂)), IsSplitting n₂ a U₀ U₁ U₂ (-2) := by
      intro m hm h; subst hm; exact h
    exact htr (3 ^ 0 * n₂) (one_mul n₂) ⟨U₀', U₁', U₂', hU'⟩
  obtain ⟨U₀, U₁, U₂, hU⟩ := hU_exists
  obtain ⟨hS, hU₀_card, hS₀_card, _, _⟩ :=
    extSplit_isSplitting_negTwo hn₁_odd hn₂_odd a (Or.inl hT) hU hcop_n₂
  let S₀ := extSplitX (3 ^ i * n₀) n₂ a T₀
  let S₁ := extSplitSet (3 ^ i * n₀) n₂ a T₁ U₁
  let S₂ := extSplitSet (3 ^ i * n₀) n₂ a T₂ U₂
  change IsSplitting ((3 ^ i * n₀) * n₂) a S₀ S₁ S₂ (-2) at hS
  have hS_dvd : ∀ s ∈ S₀, n₀ * n₂ ∣ s.val := by
    intro s hs
    dsimp only [S₀] at hs
    rw [extSplitX_def, extLiftT_def, Finset.mem_image] at hs
    obtain ⟨x, hxT₀, rfl⟩ := hs
    obtain ⟨q, hq⟩ := hT₀_dvd x hxT₀
    have hdvd_num : n₀ * n₂ ∣ extShiftCoeff a n₂ * x.val * n₂ := by
      refine ⟨extShiftCoeff a n₂ * q, ?_⟩
      rw [hq]; ring
    have hdvd_mod : n₀ * n₂ ∣ orderOf a * ((3 ^ i * n₀) * n₂) :=
      ⟨orderOf a * 3 ^ i, by ring⟩
    rw [extLiftTMap_def, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hdvd_mod).mpr hdvd_num
  obtain ⟨K, _, _, _, δ, hδ⟩ := isPrimitiveRoot_constacyclic_exists ((3 ^ i * n₀) * n₂) hn_odd a
  let hS₁₀ := isCyclotomicUnion_union hS.isUnion_S₁ hS.isUnion_X
  let hS₀₁ := isCyclotomicUnion_union hS.isUnion_X hS.isUnion_S₁
  let hS₁₂ := isCyclotomicUnion_union hS.isUnion_S₁ hS.isUnion_S₂
  let C := cyclicCodeOfGenPoly n (genPolyOfSet hn_odd.pos a hδ hS.isUnion_S₁)
  let D := cyclicCodeOfGenPoly n (genPolyOfSet hn_odd.pos a hδ hS₁₀)
  let D' := cyclicCodeOfGenPoly n (genPolyOfSet hn_odd.pos a hδ hS₀₁)
  let E := cyclicCodeOfGenPoly n (genPolyOfSet hn_odd.pos a hδ hS₁₂)
  have hDD' : D = D' := by
    dsimp only [D, D']
    congr 1
    apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
    rw [map_genPolyOfSet, map_genPolyOfSet, Finset.union_comm S₁ S₀]
  have hT2 := duadicCode_properties hn_odd a hS hδ
  rcases hT2 with ⟨_, ⟨hC_dim, _, hD_dim, _⟩, _, ⟨hdual, hCE, _⟩, ⟨hsq, _⟩⟩
  obtain ⟨hD_dual, _, _⟩ := hdual rfl
  change hermitianDual D = C at hD_dual
  change C ⊓ _ = E at hCE
  change (↑(C ⊓ _) : Set (Fin n → GF4)).hammingMinDist ≤ oddLikeMinWeight C D ^ 2 at hsq
  rw [hCE] at hsq
  have hC_dual_eq : hermitianDual C = D := by rw [← hD_dual, hermitianDual_hermitianDual]
  have hD_le_C : D ≤ C := by
    apply cyclicCodeOfGenPoly_antitone
    rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet,
      ← Finset.prod_sdiff (Finset.subset_union_left : S₁ ⊆ S₁ ∪ S₀)]
    exact dvd_mul_left _ _
  have hC : IsHermitianDualContaining C := by
    rw [isHermitianDualContaining_def, hC_dual_eq]; exact hD_le_C
  have hS₁_sub : S₁ ⊆ omegaSet n (orderOf a) := by
    rw [← hS.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC_consta : TauCeti.IsConstacyclicCode a C :=
    TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly
      (genPolyOfSet_dvd_X_pow_sub_C hn_odd.pos a hδ hS₁_sub hS.isUnion_S₁)
  have hS₀_card' : S₀.card = 3 ^ i := hS₀_card.trans hT₀_card
  have h3i_le : 3 ^ i ≤ n := by
    calc 3 ^ i = 3 ^ i * 1 := (mul_one _).symm
      _ ≤ 3 ^ i * (n₀ * n₂) := Nat.mul_le_mul_left _ (Nat.mul_pos (by omega) (by omega))
      _ = n := by dsimp only [n]; ring
  have hQ_dim : (crssStabilizerCode hC).logicalDim = 3 ^ i := by
    rw [logicalDim_crssStabilizerCode, hC_dim, hS₀_card']
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp (hn_odd.add_odd ((by decide : Odd 3).pow))
    have hk_eq : 3 ^ i * n₀ * n₂ + 3 ^ i = 2 * k := hk
    rw [hk_eq, Nat.mul_div_right _ (by decide)]
    dsimp only [n]
    rw [← hk_eq]
    exact Nat.add_sub_cancel_left (3 ^ i * n₀ * n₂) (3 ^ i)
  have hC_dual_ne : hermitianDual C ≠ C := by
    rw [hC_dual_eq]
    intro heq
    have hdim := congrArg (fun M : LinearCode GF4 (Fin n) ↦ Module.finrank GF4 M) heq
    rw [hD_dim, hC_dim, hS₀_card'] at hdim
    have h3i_pos : 0 < 3 ^ i := pow_pos (by decide) i
    obtain ⟨k₁, hk₁⟩ := even_iff_two_dvd.mp (hn_odd.tsub_odd ((by decide : Odd 3).pow))
    obtain ⟨k₂, hk₂⟩ := even_iff_two_dvd.mp (hn_odd.add_odd ((by decide : Odd 3).pow))
    rw [hk₁, hk₂, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)] at hdim
    dsimp only [n] at h3i_le
    omega
  have hQ_dist : (crssStabilizerCode hC).minDist = oddLikeMinWeight C D := by
    rw [minDist_crssStabilizerCode_of_ne hC hC_dual_ne, hC_dual_eq, oddLikeMinWeight_def]
  have hcop3_prod : Nat.Coprime (n₀ * n₂) 3 := by
    simpa using hcop 1 le_rfl hord_n_pos
  have hE_bch : n₀ * n₂ ≤ (E : Set (Fin n → GF4)).hammingMinDist :=
    extSplit_intersect_bch a hn₀ hn₂ hn_odd hS hS_dvd hcop3_prod hδ hS₁₂ hS₀_card'
  have hQ_sq : n₀ * n₂ ≤ (crssStabilizerCode hC).minDist ^ 2 := by
    rw [hQ_dist]; exact le_trans hE_bch hsq
  have hn₂_le_d : n₂ ≤ (crssStabilizerCode hC).minDist := by
    have hn₂_sq : n₂ ^ 2 ≤ n₀ * n₂ := by
      rw [sq]; exact Nat.mul_le_mul_right n₂ hle
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp (hn₂_sq.trans hQ_sq)
  have hT₅ := extSplit_evenLike_weight_preserve hn₁_odd hn₂_odd a hT.union_eq hU hS
    (hcop3_prod.symm.coprime_dvd_right (dvd_mul_left n₂ n₀)) hδ
  have hD'_lt : (D' : Set (Fin n → GF4)).hammingMinDist < n₂ :=
    lt_of_le_of_lt hT₅.2.1 hT₅.2.2
  have hD_lt : (D : Set (Fin n → GF4)).hammingMinDist < n₂ := hDD' ▸ hD'_lt
  have hD_ne : D ≠ ⊥ := fun hbot ↦ by
    have hdim := congrArg (fun M : LinearCode GF4 (Fin n) ↦ Module.finrank GF4 M) hbot
    rw [hD_dim, hS₀_card', finrank_bot] at hdim
    have hgt1 : 1 < n₀ * n₂ := one_lt_mul hn₀.le hn₂
    have h3i_lt : 3 ^ i < 3 ^ i * n₀ * n₂ := by
      calc 3 ^ i = 3 ^ i * 1 := (mul_one _).symm
        _ < 3 ^ i * (n₀ * n₂) := Nat.mul_lt_mul_of_pos_left hgt1 (pow_pos (by decide) i)
        _ = 3 ^ i * n₀ * n₂ := by ring
    obtain ⟨k₁, hk₁⟩ := even_iff_two_dvd.mp (hn_odd.tsub_odd ((by decide : Odd 3).pow))
    rw [hk₁, Nat.mul_div_right _ (by decide)] at hdim
    omega
  have hD_add : D.toAddSubgroup ≠ ⊥ := fun h ↦ hD_ne (Submodule.toAddSubgroup_injective h)
  obtain ⟨w, hwD, hw_ne, hw_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hD_add
  have hw_lt : hammingNorm w < (crssStabilizerCode hC).minDist := by
    have hw_eq : hammingNorm w = (D : Set (Fin n → GF4)).hammingMinDist := hw_wt
    exact lt_of_lt_of_le (hw_eq ▸ hD_lt) hn₂_le_d
  have hdeg : (crssStabilizerCode hC).IsDegenerate := by
    rw [isDegenerate_crssStabilizerCode_iff hC, hC_dual_eq]
    exact ⟨w, hwD, hw_ne, hw_lt⟩
  exact ⟨C, hC, hC_consta, hQ_dim, hQ_sq, hdeg⟩

/-- **Corollary `\ref{C:Q2}`**: Let `a ∈ 𝔽₄ˣ` of order `t` and `n = 3 ^ i * n₀ * n₂` be odd with
`i ≥ 0`, `n₀, n₂ > 1`, and `gcd(n₀ * n₂, 2 ^ (2 * j - 1) + 1) = 1` for all
`1 ≤ j ≤ orderOf (4 : ZMod (t * n))`. Then there exists a degenerate binary quantum stabilizer
code `[[n, 3 ^ i, d]]₂` with `d ≥ √(n₀ * n₂)` derived from an `a`-constacyclic duadic code. -/
theorem cor_CQ2 (a : GF4ˣ) {i n₀ n₂ : ℕ}
    (hn₀ : 1 < n₀) (hn₂ : 1 < n₂) (hn : Odd (3 ^ i * n₀ * n₂))
    (hcop : ∀ j : ℕ, 1 ≤ j →
      j ≤ orderOf (4 : ZMod (orderOf a * (3 ^ i * n₀ * n₂))) →
      Nat.Coprime (n₀ * n₂) (2 ^ (2 * j - 1) + 1)) :
    let n := 3 ^ i * n₀ * n₂
    ∃ (C : LinearCode GF4 (Fin n)) (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode a C ∧
      let Q := crssStabilizerCode hC
      Q.logicalDim = 3 ^ i ∧
      n₀ * n₂ ≤ Q.minDist ^ 2 ∧
      Q.IsDegenerate := by
  intro n
  rcases le_total n₂ n₀ with hle | hle
  · exact cor_CQ2_wlog a hn₀ hn₂ hle hn hcop
  · have hn_eq : 3 ^ i * n₂ * n₀ = n := by dsimp only [n]; ring
    have hn' : Odd (3 ^ i * n₂ * n₀) := hn_eq.symm ▸ hn
    have hcop' : ∀ j : ℕ, 1 ≤ j →
        j ≤ orderOf (4 : ZMod (orderOf a * (3 ^ i * n₂ * n₀))) →
        Nat.Coprime (n₂ * n₀) (2 ^ (2 * j - 1) + 1) := by
      intro j hj1 hjr
      rw [mul_comm n₂ n₀]
      have hord_eq : orderOf (4 : ZMod (orderOf a * (3 ^ i * n₂ * n₀))) =
          orderOf (4 : ZMod (orderOf a * (3 ^ i * n₀ * n₂))) :=
        congrArg (fun m ↦ orderOf (4 : ZMod (orderOf a * m))) hn_eq
      exact hcop j hj1 (hjr.trans_eq hord_eq)
    obtain ⟨C', hC', hC'_consta, hdim, hsq, hdeg⟩ :=
      cor_CQ2_wlog a hn₂ hn₀ hle hn' hcop'
    rw [mul_comm n₂ n₀] at hsq
    have htrans : ∀ m₁ m₂ : ℕ, m₁ = m₂ →
        (∃ (C : LinearCode GF4 (Fin m₁)) (hC : IsHermitianDualContaining C),
          TauCeti.IsConstacyclicCode a C ∧
          let Q := crssStabilizerCode hC
          Q.logicalDim = 3 ^ i ∧ n₀ * n₂ ≤ Q.minDist ^ 2 ∧ Q.IsDegenerate) →
        (∃ (C : LinearCode GF4 (Fin m₂)) (hC : IsHermitianDualContaining C),
          TauCeti.IsConstacyclicCode a C ∧
          let Q := crssStabilizerCode hC
          Q.logicalDim = 3 ^ i ∧ n₀ * n₂ ≤ Q.minDist ^ 2 ∧ Q.IsDegenerate) := by
      intro m₁ m₂ heq hx; subst heq; exact hx
    exact htrans _ _ hn_eq ⟨C', hC', hC'_consta, hdim, hsq, hdeg⟩

private lemma coprime_five_pow_sq_odd_add_one (m j : ℕ) (hj : 1 ≤ j) :
    Nat.Coprime (5 ^ (m + 1) * 5 ^ (m + 1)) (2 ^ (2 * j - 1) + 1) := by
  refine coprime_odd_pow_add_one_of_primeFactors
    (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)) ?_ j hj
  intro p hp
  have hdvd : p ∣ 5 ^ (m + 1) * 5 ^ (m + 1) := (Nat.mem_primeFactors.mp hp).2.1
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hdvd5 : p ∣ 5 ^ (m + 1) := by
    rcases hp_prime.dvd_mul.mp hdvd with h | h <;> exact h
  have hp5 : p = 5 :=
    ((Nat.prime_five.dvd_iff_eq hp_prime.ne_one).mp (hp_prime.dvd_of_dvd_pow hdvd5)).symm
  left; simp [hp5]

private lemma five_lt_sq_five_pow (m : ℕ) : m ^ 2 < 5 ^ (m + 1) * 5 ^ (m + 1) := by
  have h1 : m < 5 ^ (m + 1) := by
    induction m with
    | zero => decide
    | succ k ih =>
      have : 5 ^ (k + 1 + 1) = 5 * 5 ^ (k + 1) := by ring
      omega
  nlinarith

/-- **Corollary `\ref{C:4}` Part (1)**: For any `δ : ℕ` and `a ∈ 𝔽₄ˣ`, there exists `n_base > δ²`
such that for every `i ≥ 1`, `a`-constacyclic duadic codes of length `3 ^ i * n_base` yield
degenerate binary stabilizer codes `[[3 ^ i * n_base, 3 ^ i, d]]₂` with `d > δ` and
non-zero asymptotic rate `1 / n_base > 0`. -/
theorem cor_C4_part1 (δ : ℕ) (a : GF4ˣ) :
    ∃ n₀ n₂ : ℕ, 1 < n₀ ∧ 1 < n₂ ∧ δ ^ 2 < n₀ * n₂ ∧ Odd (n₀ * n₂) ∧
      ∀ i : ℕ, 1 ≤ i →
        ∃ (C : LinearCode GF4 (Fin (3 ^ i * n₀ * n₂))) (hC : IsHermitianDualContaining C),
          TauCeti.IsConstacyclicCode a C ∧
          let Q := crssStabilizerCode hC
          Q.logicalDim = 3 ^ i ∧
          δ < Q.minDist ∧
          Q.IsDegenerate ∧
          (Q.logicalDim : ℚ) / ((3 ^ i * n₀ * n₂ : ℕ) : ℚ) = 1 / ((n₀ * n₂ : ℕ) : ℚ) ∧
          0 < (1 : ℚ) / ((n₀ * n₂ : ℕ) : ℚ) := by
  let k := 5 ^ (δ + 1)
  have hk_gt : 1 < k :=
    lt_of_lt_of_le (by decide : 1 < 5 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hk_odd : Odd k := (by decide : Odd 5).pow
  refine ⟨k, k, hk_gt, hk_gt, five_lt_sq_five_pow δ, hk_odd.mul hk_odd, fun i _ ↦ ?_⟩
  have hn_odd : Odd (3 ^ i * k * k) := ((by decide : Odd 3).pow.mul hk_odd).mul hk_odd
  obtain ⟨C, hC, hC_consta, hdim, hsq, hdeg⟩ :=
    cor_CQ2 a hk_gt hk_gt hn_odd (fun j hj _ ↦ coprime_five_pow_sq_odd_add_one δ j hj)
  have hlt_d : δ < (crssStabilizerCode hC).minDist :=
    (Nat.pow_lt_pow_iff_left two_ne_zero).mp (lt_of_lt_of_le (five_lt_sq_five_pow δ) hsq)
  have hrate : ((crssStabilizerCode hC).logicalDim : ℚ) / ((3 ^ i * k * k : ℕ) : ℚ) =
      1 / ((k * k : ℕ) : ℚ) := by
    rw [hdim]
    push_cast
    have h3ne : (3 : ℚ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
    have hkne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h3ne, hkne]
  exact ⟨C, hC, hC_consta, hdim, hlt_d, hdeg, hrate, by positivity⟩

/-- **Corollary `\ref{C:4}` Part (2)**: For each `i ≥ 0` and `a ∈ 𝔽₄ˣ`, there exists a strictly
increasing sequence of lengths `len m = 3 ^ i * n₀(m) * n₂(m)` admitting degenerate binary
quantum duadic codes `[[len m, 3 ^ i, d]]₂` with `len m ≤ 3 ^ i * d ^ 2` and unbounded minimum
distance. -/
theorem cor_C4_part2 (i : ℕ) (a : GF4ˣ) :
    ∃ len : ℕ → ℕ, StrictMono len ∧
      ∀ m : ℕ, 3 ^ i ∣ len m ∧ Odd (len m) ∧
        ∃ (C : LinearCode GF4 (Fin (len m))) (hC : IsHermitianDualContaining C),
          TauCeti.IsConstacyclicCode a C ∧
          let Q := crssStabilizerCode hC
          Q.logicalDim = 3 ^ i ∧
          len m ≤ 3 ^ i * Q.minDist ^ 2 ∧
          m < Q.minDist ∧
          Q.IsDegenerate := by
  refine ⟨fun m ↦ 3 ^ i * 5 ^ (m + 1) * 5 ^ (m + 1), fun m₁ m₂ hm ↦ ?_, fun m ↦ ?_⟩
  · have hpow : 5 ^ (m₁ + 1) < 5 ^ (m₂ + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ hm)
    have hmul : 5 ^ (m₁ + 1) * 5 ^ (m₁ + 1) < 5 ^ (m₂ + 1) * 5 ^ (m₂ + 1) :=
      Nat.mul_lt_mul_of_lt_of_le' hpow hpow.le (pow_pos (by decide) _)
    calc 3 ^ i * 5 ^ (m₁ + 1) * 5 ^ (m₁ + 1)
        = 3 ^ i * (5 ^ (m₁ + 1) * 5 ^ (m₁ + 1)) := by ring
      _ < 3 ^ i * (5 ^ (m₂ + 1) * 5 ^ (m₂ + 1)) :=
          Nat.mul_lt_mul_of_pos_left hmul (pow_pos (by decide) i)
      _ = 3 ^ i * 5 ^ (m₂ + 1) * 5 ^ (m₂ + 1) := by ring
  · let k := 5 ^ (m + 1)
    have hk_gt : 1 < k :=
      lt_of_lt_of_le (by decide : 1 < 5 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hk_odd : Odd k := (by decide : Odd 5).pow
    have hn_odd : Odd (3 ^ i * k * k) := ((by decide : Odd 3).pow.mul hk_odd).mul hk_odd
    refine ⟨⟨k * k, by ring⟩, hn_odd, ?_⟩
    obtain ⟨C, hC, hC_consta, hdim, hsq, hdeg⟩ :=
      cor_CQ2 a hk_gt hk_gt hn_odd (fun j hj _ ↦ coprime_five_pow_sq_odd_add_one m j hj)
    have hbound : 3 ^ i * k * k ≤ 3 ^ i * (crssStabilizerCode hC).minDist ^ 2 := by
      calc 3 ^ i * k * k = 3 ^ i * (k * k) := by ring
        _ ≤ 3 ^ i * (crssStabilizerCode hC).minDist ^ 2 := Nat.mul_le_mul_left _ hsq
    have hgt_m : m < (crssStabilizerCode hC).minDist :=
      (Nat.pow_lt_pow_iff_left two_ne_zero).mp (lt_of_lt_of_le (five_lt_sq_five_pow m) hsq)
    exact ⟨C, hC, hC_consta, hdim, hbound, hgt_m, hdeg⟩

end CorollaryCQ2AndC4

end Papers.arxiv_2312_06504
