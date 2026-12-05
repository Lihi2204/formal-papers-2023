module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Sellier, "Parameterized
   Matroid-Constrained Maximum Coverage", arXiv:2308.06520, https://arxiv.org/abs/2308.06520.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2308_06520.Defs

import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Real
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Data.Set.Card
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Matroid.BasisExchange
import Papers.arxiv_2308_06520.DensityBalanced

/-!
# Randomized Swap Rounding and Balanced Sampling in DBSes

This module proves the randomized sampling results in Section 1 and Section 2 of François Sellier's
*Parameterized Matroid-Constrained Maximum Coverage* (`arXiv:2308.06520`):

- Self-contained randomized swap rounding (Chekuri–Vondrák–Zenklusen 2010) on any finite convex
  combination of bases of a matroid (`exists_swapRounding_pmf`), proved directly from
  `Matroid.IsBase.symmetric_exchange` with exact marginals and full subset negative correlation.
- `exists_dbs_random_sampling`: Proposition `prop:random-sampling` (`main.tex:139-146`,
  `main.tex:261-273`), constructing a `PMF (Finset α)` over `rank_M(V')`-element independent
  subsets of a `ρ`-DBS `V'` with marginal probability `1 / ρ` and negative correlation
  `ℙ[T ⊆ S] ≤ (1 / ρ)^|T|` for every `T ⊆ V'`.
- `isDBS_of_exists_balanced_sampling`: converse Proposition (`main.tex:276-282`), showing that a
  set `V'` of integer density `ρ` admitting a `1 / ρ`-balanced distribution on independent subsets
  must be a `ρ`-DBS.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped ENNReal NNReal Matroid

namespace Papers.arxiv_2308_06520

section SwapRounding

variable {α : Type*}

/-- The marginal coordinate `∑ (w, B) ∈ μ, w · 1_{v ∈ B}` of a weighted list of finite bases. -/
def baseMixtureMargin [DecidableEq α] (μ : List (ℝ × Finset α)) (v : α) : ℝ :=
  (μ.map fun p ↦ if v ∈ p.2 then p.1 else 0).sum

private lemma baseMixtureMargin_cons [DecidableEq α] (p : ℝ × Finset α)
    (rest : List (ℝ × Finset α)) (v : α) :
    baseMixtureMargin (p :: rest) v = (if v ∈ p.2 then p.1 else 0) + baseMixtureMargin rest v :=
  rfl

private lemma baseMixtureMargin_nonneg [DecidableEq α] {μ : List (ℝ × Finset α)}
    (hpos : ∀ p ∈ μ, 0 ≤ p.1) (v : α) :
    0 ≤ baseMixtureMargin μ v := by
  induction μ with
  | nil => simp [baseMixtureMargin]
  | cons p rest ih =>
    rw [baseMixtureMargin_cons]
    have hp : 0 ≤ p.1 := hpos p List.mem_cons_self
    have hrest : 0 ≤ baseMixtureMargin rest v := ih fun q hq ↦ hpos q (List.mem_cons_of_mem p hq)
    split_ifs <;> linarith

private def headSdiffCard [DecidableEq α] : List (ℝ × Finset α) → ℕ
  | p₁ :: p₂ :: _ => (p₁.2 \ p₂.2).card
  | _ => 0

private noncomputable def coinPMF (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (q : ℝ≥0∞) else 1 - (q : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hq))

private lemma toOuterMeasure_coinPMF_bind_toReal {β : Type*} (q : ℝ≥0) (hq : q ≤ 1)
    (νL νR : PMF β) (E : Set β) :
    (((coinPMF q hq).bind fun b ↦ if b then νL else νR).toOuterMeasure E).toReal =
      (q : ℝ) * (νL.toOuterMeasure E).toReal + (1 - (q : ℝ)) * (νR.toOuterMeasure E).toReal := by
  rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  simp only [coinPMF, PMF.ofFintype_apply, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    ENNReal.coe_toReal, ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.mpr hq) ENNReal.one_ne_top,
    ENNReal.toReal_one]

private lemma mix_prod_le {x xL xR : α → ℝ} {i j : α} {p₁ p₂ q : ℝ}
    (hij : i ≠ j) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hq : q = p₂ / (p₁ + p₂))
    (hx_nonneg : ∀ v, 0 ≤ x v)
    (hxL_eq : ∀ v, v ≠ i → v ≠ j → xL v = x v)
    (hxR_eq : ∀ v, v ≠ i → v ≠ j → xR v = x v)
    (hxLi : xL i = x i - p₁) (hxLj : xL j = x j + p₁)
    (hxRi : xR i = x i + p₂) (hxRj : xR j = x j - p₂)
    (T : Finset α) :
    q * (∏ v ∈ T, xL v) + (1 - q) * (∏ v ∈ T, xR v) ≤ ∏ v ∈ T, x v := by
  classical
  have hsum_pos : 0 < p₁ + p₂ := add_pos hp₁ hp₂
  have hsum_ne : p₁ + p₂ ≠ 0 := hsum_pos.ne'
  have hbal : (1 - q) * p₂ - q * p₁ = 0 := by
    rw [hq]; field_simp; ring
  have hquad : q * (x i - p₁) * (x j + p₁) + (1 - q) * (x i + p₂) * (x j - p₂) =
      x i * x j - p₁ * p₂ := by
    rw [hq]; field_simp; ring
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · let T' : Finset α := (T.erase i).erase j
      have hj' : j ∈ T.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
      have hfactor (f : α → ℝ) : ∏ v ∈ T, f v = f i * f j * ∏ v ∈ T', f v := by
        rw [← Finset.mul_prod_erase T f hi, ← Finset.mul_prod_erase (T.erase i) f hj', mul_assoc]
      have hprodL : ∏ v ∈ T', xL v = ∏ v ∈ T', x v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
          have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          exact hxL_eq v hvi hvj
      have hprodR : ∏ v ∈ T', xR v = ∏ v ∈ T', x v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
          have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
          exact hxR_eq v hvi hvj
      have hC : 0 ≤ ∏ v ∈ T', x v := Finset.prod_nonneg fun v _ ↦ hx_nonneg v
      rw [hfactor xL, hfactor xR, hfactor x, hprodL, hprodR, hxLi, hxLj, hxRi, hxRj]
      have hrew : q * ((x i - p₁) * (x j + p₁) * ∏ v ∈ T', x v) +
          (1 - q) * ((x i + p₂) * (x j - p₂) * ∏ v ∈ T', x v) =
          (x i * x j - p₁ * p₂) * ∏ v ∈ T', x v := by
        rw [← hquad]; ring
      rw [hrew]
      have hmul : 0 ≤ p₁ * p₂ := mul_nonneg hp₁.le hp₂.le
      nlinarith
    · let T' : Finset α := T.erase i
      have hfactor (f : α → ℝ) : ∏ v ∈ T, f v = f i * ∏ v ∈ T', f v :=
        (Finset.mul_prod_erase T f hi).symm
      have hprodL : ∏ v ∈ T', xL v = ∏ v ∈ T', x v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvi : v ≠ i := (Finset.mem_erase.mp hv).1
          have hvj : v ≠ j := fun h ↦ hj (h ▸ (Finset.mem_erase.mp hv).2)
          exact hxL_eq v hvi hvj
      have hprodR : ∏ v ∈ T', xR v = ∏ v ∈ T', x v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvi : v ≠ i := (Finset.mem_erase.mp hv).1
          have hvj : v ≠ j := fun h ↦ hj (h ▸ (Finset.mem_erase.mp hv).2)
          exact hxR_eq v hvi hvj
      rw [hfactor xL, hfactor xR, hfactor x, hprodL, hprodR, hxLi, hxRi]
      have hlin : q * (x i - p₁) + (1 - q) * (x i + p₂) = x i := by linarith
      exact le_of_eq (by
        calc q * ((x i - p₁) * ∏ v ∈ T', x v) + (1 - q) * ((x i + p₂) * ∏ v ∈ T', x v)
            = (q * (x i - p₁) + (1 - q) * (x i + p₂)) * ∏ v ∈ T', x v := by ring
          _ = x i * ∏ v ∈ T', x v := by rw [hlin])
  · by_cases hj : j ∈ T
    · let T' : Finset α := T.erase j
      have hfactor (f : α → ℝ) : ∏ v ∈ T, f v = f j * ∏ v ∈ T', f v :=
        (Finset.mul_prod_erase T f hj).symm
      have hprodL : ∏ v ∈ T', xL v = ∏ v ∈ T', x v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
          have hvi : v ≠ i := fun h ↦ hi (h ▸ (Finset.mem_erase.mp hv).2)
          exact hxL_eq v hvi hvj
      have hprodR : ∏ v ∈ T', xR v = ∏ v ∈ T', x v :=
        Finset.prod_congr rfl fun v hv ↦ by
          have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
          have hvi : v ≠ i := fun h ↦ hi (h ▸ (Finset.mem_erase.mp hv).2)
          exact hxR_eq v hvi hvj
      rw [hfactor xL, hfactor xR, hfactor x, hprodL, hprodR, hxLj, hxRj]
      have hlin : q * (x j + p₁) + (1 - q) * (x j - p₂) = x j := by linarith
      exact le_of_eq (by
        calc q * ((x j + p₁) * ∏ v ∈ T', x v) + (1 - q) * ((x j - p₂) * ∏ v ∈ T', x v)
            = (q * (x j + p₁) + (1 - q) * (x j - p₂)) * ∏ v ∈ T', x v := by ring
          _ = x j * ∏ v ∈ T', x v := by rw [hlin])
    · have hprodL : ∏ v ∈ T, xL v = ∏ v ∈ T, x v :=
        Finset.prod_congr rfl fun v hv ↦
          hxL_eq v (fun h ↦ hi (h ▸ hv)) (fun h ↦ hj (h ▸ hv))
      have hprodR : ∏ v ∈ T, xR v = ∏ v ∈ T, x v :=
        Finset.prod_congr rfl fun v hv ↦
          hxR_eq v (fun h ↦ hi (h ▸ hv)) (fun h ↦ hj (h ▸ hv))
      rw [hprodL, hprodR]
      linarith

private lemma exists_swapRounding_pmf_aux [DecidableEq α] {M : Matroid α} :
    ∀ (m k : ℕ) (μ : List (ℝ × Finset α)),
      μ.length = m →
      (∀ p ∈ μ, 0 < p.1 ∧ M.IsBase (p.2 : Set α)) →
      (μ.map Prod.fst).sum = 1 →
      headSdiffCard μ ≤ k →
      ∃ ν : PMF (Finset α),
        (∀ S ∈ ν.support, M.IsBase (S : Set α)) ∧
        (∀ v : α, (ν.toOuterMeasure {S | v ∈ S}).toReal = baseMixtureMargin μ v) ∧
        (∀ T : Finset α,
          (ν.toOuterMeasure {S | T ⊆ S}).toReal ≤ ∏ v ∈ T, baseMixtureMargin μ v)
  | 0, _, [], _, _, hsum, _ => by
    simp at hsum
  | 1, _, [p], _, hμ, hsum, _ => by
    have hp1 : p.1 = 1 := by simpa using hsum
    have hB : M.IsBase (p.2 : Set α) := (hμ p List.mem_cons_self).2
    refine ⟨PMF.pure p.2, ?_, ?_, ?_⟩
    · intro S hS
      rw [PMF.support_pure, Set.mem_singleton_iff] at hS
      rwa [hS]
    · intro v
      rw [PMF.toOuterMeasure_pure_apply]
      by_cases hv : v ∈ p.2
      · simp [hv, baseMixtureMargin, hp1]
      · simp [hv, baseMixtureMargin]
    · intro T
      rw [PMF.toOuterMeasure_pure_apply]
      by_cases hT : T ⊆ p.2
      · have hprod : ∏ v ∈ T, baseMixtureMargin [p] v = 1 :=
          Finset.prod_eq_one fun v hv ↦ by simp [baseMixtureMargin, hT hv, hp1]
        simp [hT, hprod]
      · have hnonneg : 0 ≤ ∏ v ∈ T, baseMixtureMargin [p] v :=
          Finset.prod_nonneg fun v _ ↦ baseMixtureMargin_nonneg (fun q hq ↦ (hμ q hq).1.le) v
        simpa [hT] using hnonneg
  | m + 2, 0, p₁ :: p₂ :: rest, hlen, hμ, hsum, hk => by
    have hB1 : M.IsBase (p₁.2 : Set α) := (hμ p₁ List.mem_cons_self).2
    have hB2 : M.IsBase (p₂.2 : Set α) :=
      (hμ p₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2
    have hsdiff0 : p₁.2 \ p₂.2 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hsub : (p₁.2 : Set α) ⊆ (p₂.2 : Set α) :=
      Finset.coe_subset.mpr (Finset.sdiff_eq_empty_iff_subset.mp hsdiff0)
    have heq : p₁.2 = p₂.2 := Finset.coe_injective (hB1.eq_of_subset_isBase hB2 hsub)
    let μ' : List (ℝ × Finset α) := (p₁.1 + p₂.1, p₁.2) :: rest
    have hp1 : 0 < p₁.1 := (hμ p₁ List.mem_cons_self).1
    have hp2 : 0 < p₂.1 := (hμ p₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
    have hμ' : ∀ q ∈ μ', 0 < q.1 ∧ M.IsBase (q.2 : Set α) := fun q hq ↦
      (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨add_pos hp1 hp2, hB1⟩)
        (fun h ↦ hμ q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    have hsum' : (μ'.map Prod.fst).sum = 1 := by
      simp only [μ', List.map_cons, List.sum_cons] at hsum ⊢
      linarith
    have hlen' : μ'.length = m + 1 := by
      simp only [List.length_cons] at hlen
      simp only [μ', List.length_cons]
      omega
    obtain ⟨ν, hsupp, hmarg, hneg⟩ :=
      exists_swapRounding_pmf_aux (m + 1) (headSdiffCard μ') μ' hlen' hμ' hsum' le_rfl
    have hmarg_eq : ∀ v, baseMixtureMargin μ' v = baseMixtureMargin (p₁ :: p₂ :: rest) v :=
      fun v ↦ by
        simp only [μ', baseMixtureMargin_cons, ← heq]
        split_ifs <;> ring
    refine ⟨ν, hsupp, fun v ↦ (hmarg v).trans (hmarg_eq v), fun T ↦ ?_⟩
    exact (hneg T).trans_eq (Finset.prod_congr rfl fun v _ ↦ hmarg_eq v)
  | m + 2, k + 1, p₁ :: p₂ :: rest, hlen, hμ, hsum, hk => by
    by_cases hzero : (p₁.2 \ p₂.2).card = 0
    · exact exists_swapRounding_pmf_aux (m + 2) 0 (p₁ :: p₂ :: rest) hlen hμ hsum
        (by simp [headSdiffCard, hzero])
    · obtain ⟨i, hi_sdiff⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
      obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi_sdiff
      have hB1 : M.IsBase (p₁.2 : Set α) := (hμ p₁ List.mem_cons_self).2
      have hB2 : M.IsBase (p₂.2 : Set α) :=
        (hμ p₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2
      obtain ⟨j, ⟨hj2, hj1⟩, hB1', hB2'⟩ :=
        hB1.symmetric_exchange hB2 ⟨Finset.mem_coe.mpr hi1, Finset.mem_coe.mpr.mt hi2⟩
      have hij : i ≠ j := fun h ↦ hj1 (h ▸ Finset.mem_coe.mpr hi1)
      have hj2' : j ∈ p₂.2 := Finset.mem_coe.mp hj2
      have hj1' : j ∉ p₁.2 := fun h ↦ hj1 (Finset.mem_coe.mpr h)
      let B₁' : Finset α := insert j (p₁.2.erase i)
      let B₂' : Finset α := insert i (p₂.2.erase j)
      have hcoe1 : (B₁' : Set α) = insert j ((p₁.2 : Set α) \ {i}) := by
        simp [B₁', Finset.coe_insert, Finset.coe_erase]
      have hcoe2 : (B₂' : Set α) = insert i ((p₂.2 : Set α) \ {j}) := by
        simp [B₂', Finset.coe_insert, Finset.coe_erase]
      let μL : List (ℝ × Finset α) := (p₁.1, B₁') :: p₂ :: rest
      let μR : List (ℝ × Finset α) := p₁ :: (p₂.1, B₂') :: rest
      have hp1 : 0 < p₁.1 := (hμ p₁ List.mem_cons_self).1
      have hp2 : 0 < p₂.1 := (hμ p₂ (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have hμL : ∀ q ∈ μL, 0 < q.1 ∧ M.IsBase (q.2 : Set α) := fun q hq ↦
        (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨hp1, hcoe1 ▸ hB1'⟩)
          (fun h ↦ hμ q (List.mem_cons_of_mem _ h))
      have hμR : ∀ q ∈ μR, 0 < q.1 ∧ M.IsBase (q.2 : Set α) := fun q hq ↦
        (List.mem_cons.mp hq).elim (fun h ↦ h ▸ ⟨hp1, hB1⟩) fun hq' ↦
          (List.mem_cons.mp hq').elim (fun h ↦ h ▸ ⟨hp2, hcoe2 ▸ hB2'⟩)
            (fun h ↦ hμ q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
      have hsdiffL : B₁' \ p₂.2 = (p₁.2 \ p₂.2).erase i := by
        ext z
        simp only [B₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hzj : z = j
        · subst hzj; simp [hj2', Ne.symm hij]
        · by_cases hzi : z = i
          · subst hzi; simp [hzj]
          · simp [hzj, hzi]
      have hsdiffR : p₁.2 \ B₂' = (p₁.2 \ p₂.2).erase i := by
        ext z
        simp only [B₂', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hzi : z = i
        · subst hzi; simp
        · by_cases hzj : z = j
          · subst hzj; simp [hj1', hzi]
          · simp [hzi, hzj]
      have hcard_erase : ((p₁.2 \ p₂.2).erase i).card ≤ k := by
        have hk' : (p₁.2 \ p₂.2).card ≤ k + 1 := hk
        rw [Finset.card_erase_of_mem hi_sdiff]
        omega
      obtain ⟨νL, hsuppL, hmargL, hnegL⟩ := exists_swapRounding_pmf_aux (m + 2) k μL
        (by simpa [μL] using hlen) hμL (by simpa [μL] using hsum)
        (by simpa [μL, headSdiffCard, hsdiffL] using hcard_erase)
      obtain ⟨νR, hsuppR, hmargR, hnegR⟩ := exists_swapRounding_pmf_aux (m + 2) k μR
        (by simpa [μR] using hlen) hμR (by simpa [μR] using hsum)
        (by simpa [μR, headSdiffCard, hsdiffR] using hcard_erase)
      have hsum12 : 0 < p₁.1 + p₂.1 := add_pos hp1 hp2
      let qNN : ℝ≥0 := ⟨p₂.1 / (p₁.1 + p₂.1), div_nonneg hp2.le hsum12.le⟩
      have hq_le : qNN ≤ 1 := by
        change p₂.1 / (p₁.1 + p₂.1) ≤ 1
        rw [div_le_one hsum12]
        linarith
      let ν : PMF (Finset α) := (coinPMF qNN hq_le).bind fun b ↦ if b then νL else νR
      have hxL_eq : ∀ v, v ≠ i → v ≠ j →
          baseMixtureMargin μL v = baseMixtureMargin (p₁ :: p₂ :: rest) v := fun v hvi hvj ↦ by
        simp only [μL, baseMixtureMargin_cons, B₁', Finset.mem_insert, Finset.mem_erase,
          hvi, hvj, false_or, ne_eq, not_false_eq_true, true_and]
      have hxR_eq : ∀ v, v ≠ i → v ≠ j →
          baseMixtureMargin μR v = baseMixtureMargin (p₁ :: p₂ :: rest) v := fun v hvi hvj ↦ by
        simp only [μR, baseMixtureMargin_cons, B₂', Finset.mem_insert, Finset.mem_erase,
          hvi, hvj, false_or, ne_eq, not_false_eq_true, true_and]
      have hxLi : baseMixtureMargin μL i = baseMixtureMargin (p₁ :: p₂ :: rest) i - p₁.1 := by
        have hiB1' : i ∉ B₁' := by simp [B₁', hij]
        simp only [μL, baseMixtureMargin_cons, hiB1', hi1, ↓reduceIte]
        ring
      have hxLj : baseMixtureMargin μL j = baseMixtureMargin (p₁ :: p₂ :: rest) j + p₁.1 := by
        have hjB1' : j ∈ B₁' := Finset.mem_insert_self j _
        simp only [μL, baseMixtureMargin_cons, hjB1', hj1', ↓reduceIte]
        ring
      have hxRi : baseMixtureMargin μR i = baseMixtureMargin (p₁ :: p₂ :: rest) i + p₂.1 := by
        have hiB2' : i ∈ B₂' := Finset.mem_insert_self i _
        simp only [μR, baseMixtureMargin_cons, hiB2', hi2, ↓reduceIte]
        ring
      have hxRj : baseMixtureMargin μR j = baseMixtureMargin (p₁ :: p₂ :: rest) j - p₂.1 := by
        have hjB2' : j ∉ B₂' := by simp [B₂', Ne.symm hij]
        simp only [μR, baseMixtureMargin_cons, hjB2', hj2', ↓reduceIte]
        ring
      refine ⟨ν, ?_, ?_, ?_⟩
      · intro S hS
        rw [PMF.mem_support_bind_iff] at hS
        obtain ⟨b, _, hSb⟩ := hS
        cases b with
        | true => exact hsuppL S (by simpa using hSb)
        | false => exact hsuppR S (by simpa using hSb)
      · intro v
        rw [toOuterMeasure_coinPMF_bind_toReal qNN hq_le νL νR, hmargL v, hmargR v]
        have hqval : (qNN : ℝ) = p₂.1 / (p₁.1 + p₂.1) := rfl
        have hsum_ne : p₁.1 + p₂.1 ≠ 0 := hsum12.ne'
        by_cases hvi : v = i
        · subst hvi; rw [hxLi, hxRi, hqval]; field_simp; ring
        · by_cases hvj : v = j
          · subst hvj; rw [hxLj, hxRj, hqval]; field_simp; ring
          · rw [hxL_eq v hvi hvj, hxR_eq v hvi hvj]; ring
      · intro T
        rw [toOuterMeasure_coinPMF_bind_toReal qNN hq_le νL νR]
        have hq0 : 0 ≤ (qNN : ℝ) := qNN.2
        have h1q : 0 ≤ 1 - (qNN : ℝ) := sub_nonneg.mpr hq_le
        calc (qNN : ℝ) * (νL.toOuterMeasure {S | T ⊆ S}).toReal +
              (1 - (qNN : ℝ)) * (νR.toOuterMeasure {S | T ⊆ S}).toReal
            ≤ (qNN : ℝ) * (∏ v ∈ T, baseMixtureMargin μL v) +
                (1 - (qNN : ℝ)) * (∏ v ∈ T, baseMixtureMargin μR v) :=
              add_le_add (mul_le_mul_of_nonneg_left (hnegL T) hq0)
                (mul_le_mul_of_nonneg_left (hnegR T) h1q)
          _ ≤ ∏ v ∈ T, baseMixtureMargin (p₁ :: p₂ :: rest) v :=
              mix_prod_le hij hp1 hp2 rfl
                (baseMixtureMargin_nonneg fun q hq ↦ (hμ q hq).1.le)
                hxL_eq hxR_eq hxLi hxLj hxRi hxRj T

/-- **Randomized Swap Rounding** (Chekuri–Vondrák–Zenklusen 2010): for any finite positive convex
combination of bases `μ` of a matroid `M`, there exists a probability distribution
`ν : PMF (Finset α)` supported on bases of `M` preserving all element marginals and satisfying
negative correlation `ℙ[T ⊆ S] ≤ ∏ v ∈ T, x_v` for every finite subset `T`. -/
theorem exists_swapRounding_pmf [DecidableEq α] {M : Matroid α}
    {μ : List (ℝ × Finset α)}
    (hμ : ∀ p ∈ μ, 0 < p.1 ∧ M.IsBase (p.2 : Set α))
    (hsum : (μ.map Prod.fst).sum = 1) :
    ∃ ν : PMF (Finset α),
      (∀ S ∈ ν.support, M.IsBase (S : Set α)) ∧
      (∀ v : α, (ν.toOuterMeasure {S | v ∈ S}).toReal = baseMixtureMargin μ v) ∧
      (∀ T : Finset α,
        (ν.toOuterMeasure {S | T ⊆ S}).toReal ≤ ∏ v ∈ T, baseMixtureMargin μ v) :=
  exists_swapRounding_pmf_aux μ.length (headSdiffCard μ) μ rfl hμ hsum le_rfl

/-- **Proposition (`prop:random-sampling`, `main.tex:139-146`, `main.tex:261-273`)**: in any `ρ`-DBS
`V'` (`ρ > 0`) of a finite matroid `M`, there exists a probability distribution `ν : PMF (Finset α)`
over independent subsets `S ⊆ V'` of cardinality `k = rank_M(V')` such that:
(i) for all `v ∈ V'`, `ℙ[v ∈ S] = 1 / ρ`;
(ii) for all `T : Finset α` with `T ⊆ V'`,
     `ℙ[T ⊆ S] ≤ ∏ v ∈ T, ℙ[v ∈ S] = (1 / ρ)^|T|`. -/
theorem exists_dbs_random_sampling (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {V' : Set α} (hDBS : IsDBS M ρ V') :
    ∃ ν : PMF (Finset α),
      (∀ S ∈ ν.support, (S : Set α) ⊆ V' ∧ M.Indep (S : Set α) ∧ S.card = M.rk V') ∧
      (∀ v ∈ V', (ν.toOuterMeasure {S | v ∈ S}).toReal = 1 / (ρ : ℝ)) ∧
      (∀ T : Finset α, (T : Set α) ⊆ V' →
        (ν.toOuterMeasure {S | T ⊆ S}).toReal ≤
          ∏ v ∈ T, (ν.toOuterMeasure {S | v ∈ S}).toReal ∧
        ∏ v ∈ T, (ν.toOuterMeasure {S | v ∈ S}).toReal = (1 / (ρ : ℝ)) ^ T.card) := by
  classical
  have : (M ↾ V').Finite := ⟨by simpa using hDBS.finite⟩
  obtain ⟨B, hBbasis, hBcov, hBdisj⟩ := hDBS.exists_partition_isBasis hρ
  let Bf : Fin ρ → Finset α := fun i ↦ (hBbasis i).indep.finite.toFinset
  have hBf_coe : ∀ i, (Bf i : Set α) = B i := fun i ↦ (hBbasis i).indep.finite.coe_toFinset
  let μ : List (ℝ × Finset α) := List.ofFn fun i : Fin ρ ↦ ((1 : ℝ) / (ρ : ℝ), Bf i)
  have hρposR : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hμ : ∀ p ∈ μ, 0 < p.1 ∧ (M ↾ V').IsBase (p.2 : Set α) := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨div_pos one_pos hρposR, ?_⟩
    rw [hBf_coe i]
    exact (M.isBase_restrict_iff hDBS.subset_ground).mpr (hBbasis i)
  have hsum : (μ.map Prod.fst).sum = 1 := by
    simp only [μ, List.map_ofFn, Function.comp_def, List.sum_ofFn, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨ν, hsupp, hmarg, hneg⟩ := exists_swapRounding_pmf hμ hsum
  have hmargin_mem : ∀ v ∈ V', baseMixtureMargin μ v = 1 / (ρ : ℝ) := by
    intro v hv
    have hvU : v ∈ ⋃ i, B i := hBcov.symm ▸ hv
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hvU
    simp only [baseMixtureMargin, μ, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    rw [Finset.sum_eq_single i₀]
    · have hvBf : v ∈ Bf i₀ := by rwa [← Finset.mem_coe, hBf_coe]
      simp [hvBf]
    · intro j _ hji
      have hvBj : v ∉ Bf j := by
        rw [← Finset.mem_coe, hBf_coe]
        exact Set.disjoint_left.mp (hBdisj hji.symm) hi₀
      simp [hvBj]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro S hS
    have hbase : M.IsBasis (S : Set α) V' :=
      (M.isBase_restrict_iff hDBS.subset_ground).mp (hsupp S hS)
    refine ⟨hbase.subset, hbase.indep, ?_⟩
    have hcard := hbase.rk_eq_ncard
    rw [Set.ncard_coe_finset] at hcard
    exact hcard.symm
  · intro v hv
    rw [hmarg v, hmargin_mem v hv]
  · intro T hTV'
    have hprod_eq : ∏ v ∈ T, (ν.toOuterMeasure {S | v ∈ S}).toReal = (1 / (ρ : ℝ)) ^ T.card := by
      calc ∏ v ∈ T, (ν.toOuterMeasure {S | v ∈ S}).toReal
          = ∏ _ ∈ T, (1 / (ρ : ℝ)) :=
            Finset.prod_congr rfl fun v hv ↦ by rw [hmarg v, hmargin_mem v (hTV' hv)]
        _ = (1 / (ρ : ℝ)) ^ T.card := by simp
    refine ⟨?_, hprod_eq⟩
    calc (ν.toOuterMeasure {S | T ⊆ S}).toReal
        ≤ ∏ v ∈ T, baseMixtureMargin μ v := hneg T
      _ = ∏ v ∈ T, (ν.toOuterMeasure {S | v ∈ S}).toReal :=
        Finset.prod_congr rfl fun v _ ↦ (hmarg v).symm

/-- **Converse Proposition (`main.tex:276-282`)**: if `V' ⊆ M.E` has positive integer density `ρ`
and admits a probability distribution `ν : PMF (Finset α)` over independent subsets of `V'` in
which every `v ∈ V'` is sampled with probability `1 / ρ`, then `V'` is a `ρ`-DBS in `M`. -/
theorem isDBS_of_exists_balanced_sampling (M : Matroid α) [M.Finite]
    {ρ : ℕ} (hρ : 0 < ρ) {V' : Set α} (hV' : V' ⊆ M.E) (hdens : density M V' = (ρ : ℝ≥0∞))
    (ν : PMF (Finset α))
    (hsupp : ∀ S ∈ ν.support, (S : Set α) ⊆ V' ∧ M.Indep (S : Set α))
    (hmarg : ∀ v ∈ V', (ν.toOuterMeasure {S | v ∈ S}).toReal = 1 / (ρ : ℝ)) :
    IsDBS M ρ V' := by
  classical
  have hV'fin : V'.Finite := M.ground_finite.subset hV'
  refine isDBS_iff.mpr ⟨hV', hdens, fun U hU ↦ ?_⟩
  have hUfin : U.Finite := hV'fin.subset hU
  rw [density_le_natCast_iff hUfin ρ]
  let Uf : Finset α := hUfin.toFinset
  have hUf_coe : (Uf : Set α) = U := hUfin.coe_toFinset
  have hmarg_enn : ∀ v ∈ V', ν.toOuterMeasure {S | v ∈ S} = (ρ : ℝ≥0∞)⁻¹ := by
    intro v hv
    have huniv : ν.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply]
      simp [ν.tsum_coe]
    have hlt : ν.toOuterMeasure {S | v ∈ S} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        calc ν.toOuterMeasure {S | v ∈ S} ≤ ν.toOuterMeasure Set.univ :=
              ν.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := huniv)
    have hr := hmarg v hv
    rw [one_div] at hr
    have hinv_ne : ((ρ : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hρ.ne')
    rw [← ENNReal.toReal_eq_toReal_iff' hlt hinv_ne, hr, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum_lhs :
      ∑ v ∈ Uf, ν.toOuterMeasure {S | v ∈ S} = (Uf.card : ℝ≥0∞) * (ρ : ℝ≥0∞)⁻¹ := by
    calc ∑ v ∈ Uf, ν.toOuterMeasure {S | v ∈ S}
        = ∑ _ ∈ Uf, (ρ : ℝ≥0∞)⁻¹ :=
          Finset.sum_congr rfl fun v hv ↦ hmarg_enn v (hU (hUfin.mem_toFinset.mp hv))
      _ = (Uf.card : ℝ≥0∞) * (ρ : ℝ≥0∞)⁻¹ := by simp
  have hsum_exp :
      ∑ v ∈ Uf, ν.toOuterMeasure {S | v ∈ S} =
        ∑' S : Finset α, ν S * ((S ∩ Uf).card : ℝ≥0∞) := by
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    congr 1
    ext S
    have hcard_eq : ((S ∩ Uf).card : ℝ≥0∞) = ∑ v ∈ Uf, if v ∈ S then (1 : ℝ≥0∞) else 0 := by
      have : S ∩ Uf = Uf.filter (· ∈ S) := by ext x; simp [and_comm]
      rw [this, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    rw [hcard_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvS : v ∈ S <;> simp [Set.indicator, hvS]
  have hle_rk :
      ∑' S : Finset α, ν S * ((S ∩ Uf).card : ℝ≥0∞) ≤ (M.rk U : ℝ≥0∞) := by
    calc ∑' S : Finset α, ν S * ((S ∩ Uf).card : ℝ≥0∞)
        ≤ ∑' S : Finset α, ν S * (M.rk U : ℝ≥0∞) := by
          refine tsum_le_tsum fun S ↦ ?_
          by_cases hS : S ∈ ν.support
          · have hind : M.Indep ((S ∩ Uf : Finset α) : Set α) :=
              (hsupp S hS).2.subset (Finset.coe_subset.mpr Finset.inter_subset_left)
            have hcard_le : (S ∩ Uf).card ≤ M.rk U := by
              calc (S ∩ Uf).card = ((S ∩ Uf : Finset α) : Set α).ncard :=
                    (Set.ncard_coe_finset _).symm
                _ = M.rk ((S ∩ Uf : Finset α) : Set α) := hind.rk_eq_ncard.symm
                _ ≤ M.rk U := M.rk_mono (by
                    rw [← hUf_coe]
                    exact Finset.coe_subset.mpr Finset.inter_subset_right)
            exact mul_le_mul_right (Nat.cast_le.mpr hcard_le) (ν S)
          · have h0 : ν S = 0 := by simpa [PMF.mem_support_iff] using hS
            simp [h0]
      _ = (∑' S : Finset α, ν S) * (M.rk U : ℝ≥0∞) := ENNReal.tsum_mul_right
      _ = (M.rk U : ℝ≥0∞) := by rw [ν.tsum_coe, one_mul]
  have hineq : (Uf.card : ℝ≥0∞) * (ρ : ℝ≥0∞)⁻¹ ≤ (M.rk U : ℝ≥0∞) := by
    rw [← hsum_lhs, hsum_exp]
    exact hle_rk
  have hmul : (Uf.card : ℝ≥0∞) ≤ (ρ : ℝ≥0∞) * (M.rk U : ℝ≥0∞) := by
    have hρ0 : (ρ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'
    have h1 := mul_le_mul_right hineq (ρ : ℝ≥0∞)
    rwa [← mul_assoc, mul_comm (ρ : ℝ≥0∞) (Uf.card : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel hρ0 (ENNReal.natCast_ne_top ρ), mul_one] at h1
  have hcard_nat : Uf.card ≤ ρ * M.rk U := by exact_mod_cast hmul
  rw [← hUf_coe, Set.ncard_coe_finset, hUf_coe]
  exact hcard_nat

end SwapRounding

end Papers.arxiv_2308_06520
