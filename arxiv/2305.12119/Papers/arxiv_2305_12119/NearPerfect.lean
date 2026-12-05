module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Anari, Moses Charikar, Prasanna
   Ramakrishnan, "Distortion in metric matching with ordinal preferences", arXiv:2305.12119,
   https://arxiv.org/abs/2305.12119, DOI: https://doi.org/10.1145/3580507.3597740. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.Probability.Product
public import Papers.arxiv_2305_12119.CutPruning
public import Papers.arxiv_2305_12119.Defs
public import Papers.arxiv_2305_12119.NearPerfectSampling
public import Papers.arxiv_2305_12119.ThinMatchings
public import Papers.arxiv_2305_12119.TruncatedRSD
public import Papers.arxiv_2305_12119.UpperBound

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Perfect Matchings with High-Probability `O(log² n)` Simultaneous Distortion

Formalizes Theorem `thm:high-prob` and its deterministic exponential-time corollary
(`main.tex:579-634`) of Nima Anari, Moses Charikar, and Prasanna Ramakrishnan, *Distortion in
metric matching with ordinal preferences* (`arXiv:2305.12119`), proved unconditionally under
standard Lean axioms.

## Algorithm and proof overview

For fixed `ε ∈ (0, 1)` and polynomial failure exponent `C : ℕ`:
- For small `n < max 2 ⌈10 / ε⌉`, output a trimmed `repMatch P` deterministically (distortion
  `≤ 2 n² = O_ε(1)`).
- For `n ≥ max 2 ⌈10 / ε⌉`:
  1. Draw `h = O_{ε,C}(n³)` independent trials of `TruncatedRSD(P, ⌊(1 - ε/10) n⌋)` to form an
     empirical fractional matching `x'` (`stage1_hoeffding_bound`).
  2. Prune all small fundamental cuts (`< ε/10`) via `pruneSmallCuts` (`CutPruning.lean`),
     producing `x''` with total mass `≥ (1 - 2ε/5) n` and all fundamental cuts `≥ ε/10`.
  3. Independently sample `R = O_C(log n)` bipartite graphs `H_K` (`edgeGraphPMF`), solving
     maximum bipartite matching via `Cslib.Algorithms.Lean.MaxFlow.bipartiteMatching`. Combining
     `stage3_single_size_bound` (König duality) and `stage3_single_thin_bound` (Chernoff + Karger)
     with `partialMatchingCutCount_le_of_fundamental` and `partialMatchingCost_le_bourgain_of_thin`
     gives simultaneous distortion `≤ D (log n + 1)²` across all consistent metrics with
     probability `≥ 1 - 1 / n^C`.

## Main results

- `highProb_nearPerfect_mechanism`: Theorem `thm:high-prob` (`main.tex:579-627`).
- `deterministic_nearPerfect_mechanism`: Corollary (`main.tex:629-634`).

## References

- N. Anari, M. Charikar, P. Ramakrishnan, *Distortion in metric matching with ordinal preferences*,
  EC 2023 / `arXiv:2305.12119`, Section 7 (`sec:near-perfect`).
-/

public section

namespace Papers.arxiv_2305_12119

open Finset
open Cslib.GameTheory.RandomAssignment (Profile)
open Cslib.Algorithms.Lean.MaxFlow (bipartiteMatching bipartiteMatching_correct)
open Cslib.Probability.PMF (pi toOuterMeasure_apply_toReal
  toOuterMeasure_toReal_add_compl toOuterMeasure_toReal_pos_iff)

/-! ### Partial matching trimming and trial selection -/

private noncomputable def trimMatching {n : ℕ} (M : Finset (Fin n × Fin n)) (k : ℕ) :
    Finset (Fin n × Fin n) :=
  if h : k ≤ M.card then (Finset.exists_subset_card_eq h).choose else M

private theorem trimMatching_subset {n : ℕ} (M : Finset (Fin n × Fin n)) (k : ℕ) :
    trimMatching M k ⊆ M := by
  unfold trimMatching
  split_ifs with h
  · exact (Finset.exists_subset_card_eq h).choose_spec.1
  · exact Finset.Subset.refl _

private theorem trimMatching_card {n : ℕ} {M : Finset (Fin n × Fin n)} {k : ℕ} (h : k ≤ M.card) :
    (trimMatching M k).card = k := by
  unfold trimMatching
  simp only [h, ↓reduceDIte]
  exact (Finset.exists_subset_card_eq h).choose_spec.2

private theorem trimMatching_isPartialMatching {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPartialMatching M) (k : ℕ) :
    IsPartialMatching (trimMatching M k) := by
  rw [isPartialMatching_iff] at hM ⊢
  have hsub := trimMatching_subset M k
  exact ⟨fun e₁ h₁ e₂ h₂ hf ↦ hM.1 e₁ (hsub h₁) e₂ (hsub h₂) hf,
    fun e₁ h₁ e₂ h₂ hs ↦ hM.2 e₁ (hsub h₁) e₂ (hsub h₂) hs⟩

private theorem partialMatchingCost_mono {n : ℕ} (d : PseudoMetricSpace (Fin n ⊕ Fin n))
    {M₁ M₂ : Finset (Fin n × Fin n)} (hsub : M₁ ⊆ M₂) :
    partialMatchingCost d M₁ ≤ partialMatchingCost d M₂ := by
  rw [partialMatchingCost_eq, partialMatchingCost_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ abDist_nonneg d e.1 e.2

private theorem isPartialMatching_of_isMatching {n : ℕ} {G : Fin n × Fin n → Bool}
    {M : Finset (Fin n × Fin n)} (hM : Cslib.Algorithms.Lean.MaxFlow.IsMatching G M) :
    IsPartialMatching M := by
  rw [isPartialMatching_iff]
  exact ⟨fun e₁ h₁ e₂ h₂ hfst ↦ Prod.ext hfst (hM.2.1 e₁.1 e₁.2 e₂.2 h₁ (hfst ▸ h₂)),
    fun e₁ h₁ e₂ h₂ hsnd ↦ Prod.ext (hM.2.2 e₁.1 e₂.1 e₁.2 h₁ (hsnd ▸ h₂)) hsnd⟩

private noncomputable def selectNearPerfect {n R : ℕ} (P : Profile n) (target : ℕ)
    (Hs : Fin R → (Fin n × Fin n → Bool)) : Finset (Fin n × Fin n) := by
  classical
  exact if h : ∃ j : Fin R, target ≤ (bipartiteMatching (Hs j)).matching.card then
    trimMatching (bipartiteMatching (Hs h.choose)).matching target
  else
    trimMatching (Finset.univ.image fun a : Fin n ↦ (a, repMatch P a)) target

private theorem selectNearPerfect_valid {n R : ℕ} (P : Profile n) {target : ℕ} (ht : target ≤ n)
    (Hs : Fin R → (Fin n × Fin n → Bool)) :
    IsPartialMatching (selectNearPerfect P target Hs) ∧
      (selectNearPerfect P target Hs).card = target := by
  classical
  unfold selectNearPerfect
  split_ifs with h
  · exact ⟨trimMatching_isPartialMatching
      (isPartialMatching_of_isMatching (bipartiteMatching_correct _).1.1) target,
      trimMatching_card h.choose_spec⟩
  · have hcard : (Finset.univ.image fun a : Fin n ↦ (a, repMatch P a)).card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ congrArg Prod.fst hEq),
        Finset.card_univ, Fintype.card_fin]
    exact ⟨trimMatching_isPartialMatching (isPartialMatching_toEdgeSet (repMatch P)) target,
      trimMatching_card (by omega)⟩

/-! ### Modular Stage-3 conditional failure bound -/

private theorem nearPerfect_stage3_failure_bound
    {n C R h : ℕ} (hn2 : 2 ≤ n) (hh1 : 1 ≤ h) (hR1 : 1 ≤ R)
    {ε D : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (P : Profile n) {m₀ : ℕ} (hm₀_eq : m₀ = Nat.floor ((1 - ε / 10) * (n : ℝ)))
    (hm₀_le_n : m₀ ≤ n) (hm₀_ge : (1 - ε / 5) * (n : ℝ) ≤ (m₀ : ℝ))
    (hR_ge : (C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3 ≤ (R : ℝ))
    {ω : Fin h → Equiv.Perm (Fin n)}
    (hωG1 : ∀ S T : Finset (Fin n ⊕ Fin n),
      ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) S T →
      pairCutWeight (empMatrix P m₀ ω) S T ≤ 2 * pairCutWeight (truncatedRSDMatrix P m₀) S T)
    (hdist_const :
      let K : ℕ := max 1 (Nat.ceil (5 / ε))
      let β : ℝ := 12 * (K : ℝ) +
        (60 / ε) * (4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) + 4)
      72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β * (10 / ε) ≤ D * ((Real.log (n : ℝ) + 1) ^ 2))
    (hpruned_frac : IsFractionalMatching (pruneSmallCuts (ε / 10) (empMatrix P m₀ ω)))
    (hpruned_bd : ∀ a b, 0 ≤ pruneSmallCuts (ε / 10) (empMatrix P m₀ ω) a b ∧
      pruneSmallCuts (ε / 10) (empMatrix P m₀ ω) a b ≤ 1) :
    let K : ℕ := max 1 (Nat.ceil (5 / ε))
    let target : ℕ := Nat.ceil ((1 - ε) * (n : ℝ))
    let GoodM : Set (Finset (Fin n × Fin n)) :=
      { M | IsPartialMatching M ∧ M.card = target ∧
        ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d →
          partialMatchingCost d M ≤ D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d }
    (((pi fun _ : Fin R ↦ edgeGraphPMF K hpruned_bd).map
        (selectNearPerfect P target)).toOuterMeasure GoodMᶜ).toReal ≤
      1 / (2 * (n : ℝ) ^ C) := by
  intro K target GoodM
  let β : ℝ := 12 * (K : ℝ) +
    (60 / ε) * (4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) + 4)
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hβ_nn : 0 ≤ β := by
    have h1 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    have h3 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
    positivity
  have htarget_le_n : target ≤ n := by
    apply Nat.ceil_le.2
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  rw [toOuterMeasure_toReal_map]
  let x' := empMatrix P m₀ ω
  let x'' := pruneSmallCuts (ε / 10) x'
  have hspec := pruneSmallCuts_spec (show 0 ≤ ε / 10 by positivity)
    (((isFractionalMatching_iff _).1 (empMatrix_isFractionalMatching hh1 P m₀ ω)).1)
  have hx''_mass : (1 - 2 * ε / 5) * (n : ℝ) ≤ ∑ a : Fin n, ∑ b : Fin n, x'' a b := by
    have hsum_x' := sum_empMatrix hh1 P hm₀_le_n ω
    have hloss : (∑ a : Fin n, ∑ b : Fin n, x' a b) - (∑ a : Fin n, ∑ b : Fin n, x'' a b) ≤
        (2 * (n : ℝ)) * (ε / 10) := hspec.2.1
    linarith
  let p3 := pi fun _ : Fin R ↦ edgeGraphPMF K hpruned_bd
  let BadSize : Set (Fin R → (Fin n × Fin n → Bool)) :=
    { Hs | ∀ j : Fin R, ((bipartiteMatching (Hs j)).matching.card : ℝ) < (1 - ε) * (n : ℝ) }
  let BadThin : Set (Fin R → (Fin n × Fin n → Bool)) :=
    ⋃ j ∈ (Finset.univ : Finset (Fin R)),
      { Hs | ∃ Comp ∈ supportComps x'', ∃ S ⊆ Comp, S.Nonempty ∧ S ≠ Comp ∧
        (β / 2) * pairCutWeight x'' S (Comp \ S) < graphCutCount (Hs j) S (Comp \ S) }
  let BadSupp : Set (Fin R → (Fin n × Fin n → Bool)) :=
    { Hs | Hs ∉ p3.support }
  have hsub_bad : selectNearPerfect P target ⁻¹' GoodMᶜ ⊆ BadSize ∪ BadThin ∪ BadSupp := by
    intro Hs hHs
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnoSize, hnoThin⟩, hNotBadSupp⟩
    have hInSupp : Hs ∈ p3.support := by
      by_contra hns; exact hNotBadSupp hns
    simp only [BadSize, Set.mem_ofPred_eq, not_forall, not_lt] at hnoSize
    rcases hnoSize with ⟨j₀, hj₀⟩
    have hex_target : ∃ j : Fin R, target ≤ (bipartiteMatching (Hs j)).matching.card :=
      ⟨j₀, Nat.ceil_le.2 hj₀⟩
    let jStar := hex_target.choose
    let HStar := Hs jStar
    let Mfull := (bipartiteMatching HStar).matching
    let M := selectNearPerfect P target Hs
    have hM_eq : M = trimMatching Mfull target := by
      classical
      dsimp only [M, selectNearPerfect, Mfull, HStar, jStar]
      simp only [hex_target, ↓reduceDIte]
    have hM_sub_full : M ⊆ Mfull := hM_eq ▸ trimMatching_subset Mfull target
    have hHStar_supp : HStar ∈ (edgeGraphPMF K hpruned_bd).support :=
      (Cslib.Probability.PMF.mem_support_pi_iff _ Hs).1 hInSupp jStar
    have hM_in_HStar : ∀ e ∈ M, HStar e = true := fun e he ↦
      (bipartiteMatching_correct HStar).1.1.1 e (hM_sub_full he)
    have hM_supp : ∀ e ∈ M, 0 < x'' e.1 e.2 := fun e he ↦
      mem_support_edgeGraphPMF_imp_pos K hpruned_bd hHStar_supp (hM_in_HStar e he)
    have hfund : ∀ Comp ∈ supportComps x'', ∀ S ⊆ Comp, S.Nonempty → S ≠ Comp →
        pairCutCount M S (Comp \ S) ≤ β * pairCutWeight (truncatedRSDMatrix P m₀) S (Comp \ S) := by
      intro Comp hComp S hSsub hSne hSneC
      have hH_le : graphCutCount HStar S (Comp \ S) ≤ (β / 2) * pairCutWeight x'' S (Comp \ S) := by
        by_contra hgt
        exact hnoThin (Set.mem_iUnion₂.2 ⟨jStar, Finset.mem_univ _,
          ⟨Comp, hComp, S, hSsub, hSne, hSneC, lt_of_not_ge hgt⟩⟩)
      have hM_le_H : pairCutCount M S (Comp \ S) ≤ graphCutCount HStar S (Comp \ S) :=
        pairCutCount_le_graphCutCount hM_in_HStar S (Comp \ S)
      have hx''_le_x' : pairCutWeight x'' S (Comp \ S) ≤ pairCutWeight x' S (Comp \ S) :=
        pairCutWeight_mono (fun a b ↦ (hspec.1 a b).2) S (Comp \ S)
      have hx'_ge : ε / 10 ≤ pairCutWeight x' S (Comp \ S) :=
        le_trans (hspec.2.2 Comp hComp S hSsub hSne hSneC) hx''_le_x'
      have hx'_le_2x : pairCutWeight x' S (Comp \ S) ≤
          2 * pairCutWeight (truncatedRSDMatrix P m₀) S (Comp \ S) :=
        hωG1 S (Comp \ S) hx'_ge
      calc
        pairCutCount M S (Comp \ S)
            ≤ (β / 2) * pairCutWeight x'' S (Comp \ S) := le_trans hM_le_H hH_le
        _ ≤ (β / 2) * pairCutWeight x' S (Comp \ S) :=
              mul_le_mul_of_nonneg_left hx''_le_x' (by linarith)
        _ ≤ (β / 2) * (2 * pairCutWeight (truncatedRSDMatrix P m₀) S (Comp \ S)) :=
              mul_le_mul_of_nonneg_left hx'_le_2x (by linarith)
        _ = β * pairCutWeight (truncatedRSDMatrix P m₀) S (Comp \ S) := by ring
    have hglobal : ∀ U : Finset (Fin n ⊕ Fin n),
        partialMatchingCutCount M U ≤ β * cutWeight (truncatedRSDMatrix P m₀) U :=
      partialMatchingCutCount_le_of_fundamental (truncatedRSDMatrix_nonneg P m₀)
        hβ_nn hM_supp hfund
    have hM_in_Good : M ∈ GoodM := by
      refine ⟨(selectNearPerfect_valid P htarget_le_n Hs).1,
        (selectNearPerfect_valid P htarget_le_n Hs).2, fun d hcon ↦ ?_⟩
      have hbourg := partialMatchingCost_le_bourgain_of_thin
        (truncatedRSDMatrix_nonneg P m₀) hβ_nn hglobal d
      have hrsd := (truncatedRSD_constant_distortion (ε := ε / 10) (by positivity)
        (by linarith) P d hcon).2.2
      rw [← hm₀_eq] at hrsd
      have hopt_nn : 0 ≤ optCost d := by
        obtain ⟨M', hM'⟩ := exists_optMatching d; rw [← hM']; exact matchingCost_nonneg d M'
      have hfrac_le : fracCost d (truncatedRSDMatrix P m₀) ≤ (10 / ε) * optCost d := by
        rw [fracCost_truncatedRSDMatrix]
        have hrat : (1 - ε / 10) / (ε / 10) ≤ 10 / ε := by
          rw [div_le_div_iff₀ (by positivity) hε0]; nlinarith
        exact le_trans hrsd (mul_le_mul_of_nonneg_right hrat hopt_nn)
      calc
        partialMatchingCost d M
            ≤ 72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β * fracCost d (truncatedRSDMatrix P m₀) :=
              hbourg
        _ ≤ 72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β * ((10 / ε) * optCost d) :=
              mul_le_mul_of_nonneg_left hfrac_le (by positivity)
        _ = (72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β * (10 / ε)) * optCost d := by ring
        _ ≤ D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d :=
              mul_le_mul_of_nonneg_right hdist_const hopt_nn
    exact hHs hM_in_Good
  have hu1 := toOuterMeasure_toReal_mono p3 hsub_bad
  have hu2 := toOuterMeasure_toReal_union_le p3 (BadSize ∪ BadThin) BadSupp
  have hu3 := toOuterMeasure_toReal_union_le p3 BadSize BadThin
  -- Bound 1: `BadSupp` has probability `0`.
  have hbadSupp0 : (p3.toOuterMeasure BadSupp).toReal = 0 := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_eq_zero fun Hs _ ↦ ?_
    split_ifs with hHs
    · have h0 : p3 Hs = 0 := by
        by_contra hne; exact hHs ((PMF.mem_support_iff p3 Hs).2 hne)
      simp [h0]
    · rfl
  -- Bound 2: `BadSize` has probability `≤ (1/2)^R ≤ 1 / (4 * n^C)`.
  have hbadSize : (p3.toOuterMeasure BadSize).toReal ≤ 1 / (4 * (n : ℝ) ^ C) := by
    have h1 := toOuterMeasure_pi_all_le (R := R) (edgeGraphPMF K hpruned_bd)
      { H | ((bipartiteMatching H).matching.card : ℝ) < (1 - ε) * (n : ℝ) }
      (stage3_single_size_bound (by omega) hε0 hpruned_frac hx''_mass)
    refine le_trans h1 ?_
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hhn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hpow_le : (1 / 2 : ℝ) ^ R ≤ 1 / (8 * (n : ℝ) ^ C) := by
      have hlhs : (1 / 2 : ℝ) ^ R = Real.exp (-((R : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hrhs : 1 / (8 * (n : ℝ) ^ C) =
          Real.exp (-((C : ℝ) * Real.log (n : ℝ) + 3 * Real.log 2)) := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul, Real.exp_log hhn_pos,
          show (3 : ℝ) * Real.log 2 = ((3 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
        norm_num; ring
      rw [hlhs, hrhs]
      apply Real.exp_le_exp.2
      have hmul := mul_le_mul_of_nonneg_right hR_ge (le_of_lt hlog2_pos)
      have hcancel : ((C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3) * Real.log 2 =
          (C : ℝ) * Real.log (n : ℝ) + 3 * Real.log 2 := by
        field_simp [ne_of_gt hlog2_pos]
      linarith
    have h84 : 1 / (8 * (n : ℝ) ^ C) ≤ 1 / (4 * (n : ℝ) ^ C) := by
      have : (0 : ℝ) < (n : ℝ) ^ C := by positivity
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact le_trans hpow_le h84
  -- Bound 3: `BadThin` has probability `≤ R * (1 / (4 * R * n^C)) = 1 / (4 * n^C)`.
  have hbadThin : (p3.toOuterMeasure BadThin).toReal ≤ 1 / (4 * (n : ℝ) ^ C) := by
    refine le_trans (toOuterMeasure_toReal_biUnion_le p3 Finset.univ _) ?_
    have hj_bd : ∀ j : Fin R,
        (p3.toOuterMeasure
          { Hs | ∃ Comp ∈ supportComps x'', ∃ S ⊆ Comp, S.Nonempty ∧ S ≠ Comp ∧
            (β / 2) * pairCutWeight x'' S (Comp \ S) < graphCutCount (Hs j) S (Comp \ S) }).toReal ≤
          1 / (4 * (R : ℝ) * (n : ℝ) ^ C) := by
      intro j
      let E1 : Set (Fin n × Fin n → Bool) :=
        { H | ∃ Comp ∈ supportComps x'', ∃ S ⊆ Comp, S.Nonempty ∧ S ≠ Comp ∧
          (β / 2) * pairCutWeight x'' S (Comp \ S) < graphCutCount H S (Comp \ S) }
      have hpre : (p3.toOuterMeasure ((fun Hs : Fin R → _ ↦ Hs j) ⁻¹' E1)).toReal =
          ((edgeGraphPMF K hpruned_bd).toOuterMeasure E1).toReal := by
        rw [← toOuterMeasure_toReal_map, Cslib.Probability.PMF.pi_map_eval]
      exact hpre ▸ stage3_single_thin_bound hn2 hR1 hε0 hpruned_frac hspec.2.2
    calc
      ∑ j : Fin R, _ ≤ ∑ _j : Fin R, (1 / (4 * (R : ℝ) * (n : ℝ) ^ C)) :=
            Finset.sum_le_sum fun j _ ↦ hj_bd j
      _ = (R : ℝ) * (1 / (4 * (R : ℝ) * (n : ℝ) ^ C)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / (4 * (n : ℝ) ^ C) := by
            have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by omega)
            field_simp [hR_ne]
  have hsum : 1 / (4 * (n : ℝ) ^ C) + 1 / (4 * (n : ℝ) ^ C) = 1 / (2 * (n : ℝ) ^ C) := by ring
  linarith

/-! ### Main Theorem `thm:high-prob` (`main.tex:579-627`) and Deterministic Corollary (`629-634`) -/

/-- Theorem `thm:high-prob` (`main.tex:579-627`): for any constant `ε ∈ (0, 1)` and any polynomial
failure exponent `C : ℕ`, there exists a constant `D > 0` (independent of `n`) and, for every
`n ≥ 1`, a randomized mechanism `mech : Profile n → PMF (Finset (Fin n × Fin n))` such that:
1. Every matching `M` in the support of `mech P` is a valid partial matching of exact size
   `⌈(1 - ε) n⌉` (`≥ (1 - ε) n`);
2. With probability at least `1 - 1 / n^C`, the output matching `M` simultaneously achieves
   distortion at most `D * (log n + 1)^2` with respect to `optCost d` on *all* pseudometrics `d`
   consistent with `P`. -/
theorem highProb_nearPerfect_mechanism {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (C : ℕ) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∃ (mech : Profile n → PMF (Finset (Fin n × Fin n))),
          ∀ P : Profile n,
            (∀ M ∈ (mech P).support,
              IsPartialMatching M ∧ M.card = Nat.ceil ((1 - ε) * (n : ℝ))) ∧
            (1 - 1 / ((n : ℝ) ^ C) ≤
              ((mech P).toOuterMeasure
                { M : Finset (Fin n × Fin n) |
                  IsPartialMatching M ∧
                  M.card = Nat.ceil ((1 - ε) * (n : ℝ)) ∧
                  ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n),
                    ConsistentMetric P d →
                    partialMatchingCost d M ≤
                      D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d }).toReal) := by
  let n₀ : ℕ := max 2 (Nat.ceil (10 / ε))
  let K : ℕ := max 1 (Nat.ceil (5 / ε))
  let B₀ : ℝ := 12 * (K : ℝ) + (60 / ε) * (3 * (C : ℝ) + 14)
  let D : ℝ := max (2 * (n₀ : ℝ) ^ 2 + 1) ((1440 / ε) * B₀ + 1)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨D, hD_pos, fun n hn ↦ ?_⟩
  let target : ℕ := Nat.ceil ((1 - ε) * (n : ℝ))
  have htarget_le_n : target ≤ n := by
    apply Nat.ceil_le.2
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases hsmall : n < n₀
  · -- Small-`n` branch: output trimmed `repMatch P` deterministically (prob `1`).
    let mech : Profile n → PMF (Finset (Fin n × Fin n)) := fun P ↦
      PMF.pure (trimMatching (Finset.univ.image fun a : Fin n ↦ (a, repMatch P a)) target)
    refine ⟨mech, fun P ↦ ?_⟩
    let M₀ := trimMatching (Finset.univ.image fun a : Fin n ↦ (a, repMatch P a)) target
    have hcard_rep : (Finset.univ.image fun a : Fin n ↦ (a, repMatch P a)).card = n := by
      rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ congrArg Prod.fst hEq),
        Finset.card_univ, Fintype.card_fin]
    have hM₀_valid : IsPartialMatching M₀ ∧ M₀.card = target :=
      ⟨trimMatching_isPartialMatching (isPartialMatching_toEdgeSet (repMatch P)) target,
        trimMatching_card (by omega)⟩
    have hM₀_dist : ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d →
        partialMatchingCost d M₀ ≤ D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d := by
      intro d hcon
      have hcost_rep : partialMatchingCost d (Finset.univ.image fun a : Fin n ↦ (a, repMatch P a)) =
          matchingCost d (repMatch P) := by
        rw [partialMatchingCost_eq, matchingCost_eq, Finset.sum_image]
        intro _ _ _ _ hEq; exact congrArg Prod.fst hEq
      have hbd := repMatch_distortion_bound P d hcon
      have hopt_nn : 0 ≤ optCost d := by
        obtain ⟨M, hM⟩ := exists_optMatching d; rw [← hM]; exact matchingCost_nonneg d M
      have h1_le_sq : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 2 := by nlinarith
      have h2n2_le_D : 2 * (n : ℝ) ^ 2 ≤ D := by
        have hn_lt : (n : ℝ) < (n₀ : ℝ) := by exact_mod_cast hsmall
        have : 2 * (n : ℝ) ^ 2 ≤ 2 * (n₀ : ℝ) ^ 2 + 1 := by nlinarith
        exact le_trans this (le_max_left _ _)
      calc
        partialMatchingCost d M₀
            ≤ partialMatchingCost d (Finset.univ.image fun a : Fin n ↦ (a, repMatch P a)) :=
              partialMatchingCost_mono d (trimMatching_subset _ _)
        _ = matchingCost d (repMatch P) := hcost_rep
        _ ≤ 2 * (n : ℝ) ^ 2 * optCost d := hbd
        _ ≤ D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d := by
              refine mul_le_mul_of_nonneg_right ?_ hopt_nn
              nlinarith
    refine ⟨fun M hM ↦ ?_, ?_⟩
    · rw [PMF.mem_support_pure_iff] at hM
      exact hM ▸ hM₀_valid
    · have hmem : M₀ ∈ { M : Finset (Fin n × Fin n) |
          IsPartialMatching M ∧ M.card = target ∧
          ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d →
            partialMatchingCost d M ≤ D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d } :=
        ⟨hM₀_valid.1, hM₀_valid.2, hM₀_dist⟩
      have hprob1 : ((mech P).toOuterMeasure
          { M : Finset (Fin n × Fin n) |
            IsPartialMatching M ∧ M.card = target ∧
            ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d →
              partialMatchingCost d M ≤ D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d }).toReal =
          1 := by
        rw [toOuterMeasure_apply_toReal]
        rw [Finset.sum_eq_single M₀]
        · simp [mech, M₀, hmem]
        · intro M _ hne
          have hne' : M ≠ trimMatching (Finset.univ.image fun a : Fin n ↦ (a, repMatch P a))
              target := hne
          simp [mech, PMF.pure_apply, hne']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hprob1]
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) ^ C) := by positivity
      linarith
  · -- Large-`n` branch: `n ≥ n₀ = max 2 ⌈10 / ε⌉`.
    push Not at hsmall
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hsmall
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have h10_le_n : 10 / ε ≤ (n : ℝ) := by
      have hle_nat : Nat.ceil (10 / ε) ≤ n := le_trans (le_max_right 2 _) hsmall
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle_nat)
    have h1_le_epsn : 1 ≤ (ε / 10) * (n : ℝ) := by
      have := (div_le_iff₀ hε0).1 h10_le_n
      linarith
    let m₀ : ℕ := Nat.floor ((1 - ε / 10) * (n : ℝ))
    have hm₀_le_n : m₀ ≤ n := by
      have h1 : (m₀ : ℝ) ≤ (1 - ε / 10) * (n : ℝ) := Nat.floor_le (by nlinarith)
      have h2 : (m₀ : ℝ) ≤ (n : ℝ) := le_trans h1 (by nlinarith)
      exact_mod_cast h2
    have hm₀_ge : (1 - ε / 5) * (n : ℝ) ≤ (m₀ : ℝ) := by
      have := le_of_lt (Nat.lt_floor_add_one ((1 - ε / 10) * (n : ℝ)))
      linarith
    let h : ℕ := max 1 (Nat.ceil ((200 * (n : ℝ) ^ 2 / ε ^ 2) *
      (3 * (n : ℝ) + (C : ℝ) * Real.log (n : ℝ) + 2)))
    have hh1 : 1 ≤ h := le_max_left _ _
    let R : ℕ := max 1 (Nat.ceil ((C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3))
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_ge : (C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3 ≤ (R : ℝ) := by
      have hle_nat : Nat.ceil ((C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3) ≤ R :=
        le_max_right _ _
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hle_nat)
    let β : ℝ := 12 * (K : ℝ) +
      (60 / ε) * (4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) + Real.log (R : ℝ) + 4)
    have hβ_nn : 0 ≤ β := by
      have h1 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast hR1)
      positivity
    let stage1 : PMF (Fin h → Equiv.Perm (Fin n)) :=
      pi fun _ : Fin h ↦ uniformPMF (Equiv.Perm (Fin n))
    let pruned (P : Profile n) (ω : Fin h → Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
      pruneSmallCuts (ε / 10) (empMatrix P m₀ ω)
    have hpruned_frac : ∀ (P : Profile n) (ω : Fin h → Equiv.Perm (Fin n)),
        IsFractionalMatching (pruned P ω) := by
      intro P ω
      have hspec := pruneSmallCuts_spec (show 0 ≤ ε / 10 by positivity)
        (((isFractionalMatching_iff _).1 (empMatrix_isFractionalMatching hh1 P m₀ ω)).1)
      rw [isFractionalMatching_iff]
      refine ⟨fun a b ↦ (hspec.1 a b).1, fun a ↦ ?_, fun b ↦ ?_⟩
      · calc ∑ b : Fin n, pruned P ω a b ≤ ∑ b : Fin n, empMatrix P m₀ ω a b :=
              Finset.sum_le_sum fun b _ ↦ (hspec.1 a b).2
          _ ≤ 1 :=
              ((isFractionalMatching_iff _).1 (empMatrix_isFractionalMatching hh1 P m₀ ω)).2.1 a
      · calc ∑ a : Fin n, pruned P ω a b ≤ ∑ a : Fin n, empMatrix P m₀ ω a b :=
              Finset.sum_le_sum fun a _ ↦ (hspec.1 a b).2
          _ ≤ 1 :=
              ((isFractionalMatching_iff _).1 (empMatrix_isFractionalMatching hh1 P m₀ ω)).2.2 b
    have hpruned_bd : ∀ (P : Profile n) (ω : Fin h → Equiv.Perm (Fin n)) (a b : Fin n),
        0 ≤ pruned P ω a b ∧ pruned P ω a b ≤ 1 := fun P ω a b ↦
      ⟨((isFractionalMatching_iff _).1 (hpruned_frac P ω)).1 a b, by
        calc pruned P ω a b ≤ ∑ b' : Fin n, pruned P ω a b' :=
              Finset.single_le_sum (f := fun b' ↦ pruned P ω a b')
                (fun b' _ ↦ ((isFractionalMatching_iff _).1 (hpruned_frac P ω)).1 a b')
                (Finset.mem_univ b)
          _ ≤ 1 := ((isFractionalMatching_iff _).1 (hpruned_frac P ω)).2.1 a⟩
    let mech : Profile n → PMF (Finset (Fin n × Fin n)) := fun P ↦
      stage1.bind fun ω ↦
        (pi fun _ : Fin R ↦ edgeGraphPMF K (hpruned_bd P ω)).map (selectNearPerfect P target)
    refine ⟨mech, fun P ↦ ?_⟩
    have hsupp : ∀ M ∈ (mech P).support, IsPartialMatching M ∧ M.card = target := by
      intro M hM
      rw [PMF.mem_support_bind_iff] at hM
      rcases hM with ⟨ω, _, hM2⟩
      rw [PMF.mem_support_map_iff] at hM2
      rcases hM2 with ⟨Hs, _, rfl⟩
      exact selectNearPerfect_valid P htarget_le_n Hs
    refine ⟨hsupp, ?_⟩
    let GoodM : Set (Finset (Fin n × Fin n)) :=
      { M | IsPartialMatching M ∧ M.card = target ∧
        ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d →
          partialMatchingCost d M ≤ D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d }
    have hcompl_eq := toOuterMeasure_toReal_add_compl (mech P) GoodM
    suffices hbad : ((mech P).toOuterMeasure GoodMᶜ).toReal ≤ 1 / ((n : ℝ) ^ C) by linarith
    have hdist_const :
        72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β * (10 / ε) ≤
          D * ((Real.log (n : ℝ) + 1) ^ 2) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hNatLog : (Nat.log 2 (2 * n) : ℝ) + 1 ≤ 2 * (Real.log (n : ℝ) + 1) := by
        have hpow : (2 : ℝ) ^ Nat.log 2 (2 * n) ≤ 2 * (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog_le : (Nat.log 2 (2 * n) : ℝ) * Real.log 2 ≤ Real.log (2 * (n : ℝ)) := by
          have := Real.log_le_log (by positivity) hpow
          rwa [Real.log_pow] at this
        rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at hlog_le
        nlinarith
      have hlogR_le : Real.log (R : ℝ) ≤ (2 * (C : ℝ) + 5) + Real.log (n : ℝ) := by
        have hR_le : (R : ℝ) ≤ (2 * (C : ℝ) + 5) * (Real.log (n : ℝ) + 1) := by
          have h1 : (R : ℝ) ≤ max 1 ((C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3 + 1) := by
            have hceil : (Nat.ceil ((C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3) : ℝ) ≤
                (C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3 + 1 :=
              le_of_lt (Nat.ceil_lt_add_one (by positivity))
            have hmax : (R : ℝ) = max (1 : ℝ)
                (Nat.ceil ((C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3) : ℝ) := by
              dsimp only [R]; push_cast; rfl
            rw [hmax]
            exact max_le_max_left 1 hceil
          have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          have h2 : (C : ℝ) * (Real.log (n : ℝ) / Real.log 2) + 3 + 1 ≤
              (2 * (C : ℝ) + 5) * (Real.log (n : ℝ) + 1) := by nlinarith
          have h3 : (1 : ℝ) ≤ (2 * (C : ℝ) + 5) * (Real.log (n : ℝ) + 1) := by nlinarith
          exact le_trans h1 (max_le h3 h2)
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
        have hlog1 := Real.log_le_log hR_pos hR_le
        rw [Real.log_mul (by positivity) (by linarith)] at hlog1
        have hlogA : Real.log (2 * (C : ℝ) + 5) ≤ 2 * (C : ℝ) + 5 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * (C : ℝ) + 5 by positivity)]
        have hlogB : Real.log (Real.log (n : ℝ) + 1) ≤ Real.log (n : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (n : ℝ) + 1 by linarith)]
        linarith
      have hlog2n_le : Real.log (2 * (n : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)]; linarith
      have hβ_le : β ≤ B₀ * (Real.log (n : ℝ) + 1) := by
        dsimp only [β, B₀]
        have hinner : 4 * Real.log (2 * (n : ℝ)) + (C : ℝ) * Real.log (n : ℝ) +
            Real.log (R : ℝ) + 4 ≤ (3 * (C : ℝ) + 14) * (Real.log (n : ℝ) + 1) := by
          nlinarith
        have hK_nn : 0 ≤ (K : ℝ) := by positivity
        have h60_nn : 0 ≤ 60 / ε := by positivity
        nlinarith
      have hB₀_le_D : (1440 / ε) * B₀ ≤ D :=
        le_trans (by linarith) (le_max_right _ _)
      have h144 : 72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * (10 / ε) ≤
          (1440 / ε) * (Real.log (n : ℝ) + 1) := by
        have h10 : 0 ≤ 10 / ε := by positivity
        have hmul := mul_le_mul_of_nonneg_right hNatLog h10
        have h72 := mul_le_mul_of_nonneg_left hmul (by norm_num : (0 : ℝ) ≤ 72)
        have hl : 72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * (10 / ε) =
            72 * (((Nat.log 2 (2 * n) : ℝ) + 1) * (10 / ε)) := by ring
        have hr : 72 * (2 * (Real.log (n : ℝ) + 1) * (10 / ε)) =
            (1440 / ε) * (Real.log (n : ℝ) + 1) := by ring
        linarith
      calc
        72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * β * (10 / ε)
            = (72 * ((Nat.log 2 (2 * n) : ℝ) + 1) * (10 / ε)) * β := by ring
        _ ≤ ((1440 / ε) * (Real.log (n : ℝ) + 1)) * (B₀ * (Real.log (n : ℝ) + 1)) :=
              mul_le_mul h144 hβ_le hβ_nn (by positivity)
        _ = ((1440 / ε) * B₀) * ((Real.log (n : ℝ) + 1) ^ 2) := by ring
        _ ≤ D * ((Real.log (n : ℝ) + 1) ^ 2) :=
              mul_le_mul_of_nonneg_right hB₀_le_D (by positivity)
    let G1 : Set (Fin h → Equiv.Perm (Fin n)) :=
      { ω | ∀ S T : Finset (Fin n ⊕ Fin n),
        ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) S T →
        pairCutWeight (empMatrix P m₀ ω) S T ≤ 2 * pairCutWeight (truncatedRSDMatrix P m₀) S T }
    have hstage1 : (stage1.toOuterMeasure G1ᶜ).toReal ≤ 1 / (4 * (n : ℝ) ^ C) := by
      have hcompl_eq' : G1ᶜ = { ω | ∃ S T : Finset (Fin n ⊕ Fin n),
          ε / 10 ≤ pairCutWeight (empMatrix P m₀ ω) S T ∧
          2 * pairCutWeight (truncatedRSDMatrix P m₀) S T <
            pairCutWeight (empMatrix P m₀ ω) S T } := by
        ext ω; simp [G1]
      rw [hcompl_eq']
      exact stage1_hoeffding_bound hn2 hε0 P hm₀_le_n
    have hstage3 : ∀ ω ∈ G1,
        (((pi fun _ : Fin R ↦ edgeGraphPMF K (hpruned_bd P ω)).map
            (selectNearPerfect P target)).toOuterMeasure GoodMᶜ).toReal ≤
          1 / (2 * (n : ℝ) ^ C) := fun ω hωG1 ↦
      nearPerfect_stage3_failure_bound hn2 hh1 hR1 hε0 hε1 P rfl hm₀_le_n hm₀_ge hR_ge hωG1
        hdist_const (hpruned_frac P ω) (hpruned_bd P ω)
    have hcomb := toOuterMeasure_toReal_bind_le stage1 _ (by positivity) hstage1 hstage3
    have hle : 1 / (4 * (n : ℝ) ^ C) + 1 / (2 * (n : ℝ) ^ C) ≤ 1 / ((n : ℝ) ^ C) := by
      have : 1 / (4 * (n : ℝ) ^ C) + 1 / (2 * (n : ℝ) ^ C) = (3 / 4) * (1 / ((n : ℝ) ^ C)) := by
        ring
      linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) ^ C) by positivity]
    exact le_trans hcomb hle

/-- Corollary in Section 7 (`main.tex:629-634`): for every constant `ε ∈ (0, 1)`, there exists a
constant `D > 0` and, for every `n ≥ 1`, a deterministic (exponential-time) mechanism that outputs
a partial matching of exact size `⌈(1 - ε) n⌉` (`≥ (1 - ε) n`) guaranteed to have distortion at
most `D * (log n + 1)^2` simultaneously on all consistent metrics. -/
theorem deterministic_nearPerfect_mechanism {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∃ (mech : Profile n → Finset (Fin n × Fin n)),
          ∀ P : Profile n,
            IsPartialMatching (mech P) ∧
            (mech P).card = Nat.ceil ((1 - ε) * (n : ℝ)) ∧
            ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n),
              ConsistentMetric P d →
              partialMatchingCost d (mech P) ≤
                D * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d := by
  obtain ⟨D₀, hD₀_pos, hrand⟩ := highProb_nearPerfect_mechanism hε0 hε1 1
  refine ⟨max D₀ 2, lt_of_lt_of_le hD₀_pos (le_max_left _ _), fun n hn ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    have htarget : Nat.ceil ((1 - ε) * ((1 : ℕ) : ℝ)) = 1 := by
      have hpos : (0 : ℝ) < (1 - ε) * ((1 : ℕ) : ℝ) := by norm_num; linarith
      have hle1 : (1 - ε) * ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) := by norm_num; linarith
      apply le_antisymm
      · exact Nat.ceil_le.2 hle1
      · exact Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
          have hle := Nat.le_ceil ((1 - ε) * ((1 : ℕ) : ℝ))
          rw [h0] at hle; norm_num at hle; linarith
    refine ⟨fun P ↦ Finset.univ.image fun a : Fin 1 ↦ (a, repMatch P a), fun P ↦ ?_⟩
    refine ⟨isPartialMatching_toEdgeSet (repMatch P), ?_, fun d hcon ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ hEq ↦ congrArg Prod.fst hEq),
        Finset.card_univ, Fintype.card_fin, htarget]
    · have hcost : partialMatchingCost d (Finset.univ.image fun a : Fin 1 ↦ (a, repMatch P a)) =
          matchingCost d (repMatch P) := by
        rw [partialMatchingCost_eq, matchingCost_eq, Finset.sum_image]
        intro _ _ _ _ hEq; exact congrArg Prod.fst hEq
      rw [hcost]
      have hbd := repMatch_distortion_bound P d hcon
      have hopt_nn : 0 ≤ optCost d := by
        obtain ⟨M, hM⟩ := exists_optMatching d; rw [← hM]; exact matchingCost_nonneg d M
      simp only [Nat.cast_one, Real.log_one, zero_add, one_pow, mul_one] at hbd ⊢
      have h2_le : (2 : ℝ) ≤ max D₀ 2 := le_max_right _ _
      nlinarith
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨rmech, hrmech⟩ := hrand n hn
    have hex : ∀ P : Profile n, ∃ M : Finset (Fin n × Fin n),
        IsPartialMatching M ∧ M.card = Nat.ceil ((1 - ε) * (n : ℝ)) ∧
        ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d →
          partialMatchingCost d M ≤ max D₀ 2 * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d := by
      intro P
      have hprob := (hrmech P).2
      have hpos : 0 < ((rmech P).toOuterMeasure
          { M : Finset (Fin n × Fin n) |
            IsPartialMatching M ∧ M.card = Nat.ceil ((1 - ε) * (n : ℝ)) ∧
            ∀ d : PseudoMetricSpace (Fin n ⊕ Fin n), ConsistentMetric P d →
              partialMatchingCost d M ≤
                D₀ * ((Real.log (n : ℝ) + 1) ^ 2) * optCost d }).toReal := by
        have h1 : 1 / ((n : ℝ) ^ 1) ≤ 1 / 2 := by
          rw [pow_one]
          exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn2)
        linarith
      obtain ⟨M, hM, _⟩ := (toOuterMeasure_toReal_pos_iff _ _).1 hpos
      refine ⟨M, hM.1, hM.2.1, fun d hcon ↦ ?_⟩
      have hopt_nn : 0 ≤ optCost d := by
        obtain ⟨M', hM'⟩ := exists_optMatching d; rw [← hM']; exact matchingCost_nonneg d M'
      refine le_trans (hM.2.2 d hcon) ?_
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left D₀ 2) (by positivity)) hopt_nn
    choose mech hmech using hex
    exact ⟨mech, hmech⟩

end Papers.arxiv_2305_12119

end
