module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_51.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Covering LP, Lovász integrality gap (Lemma 2), and $\Sigma_3^2$ size equivalences

This module formalizes Section 1.2 of `lipics-mfcs-2023-51`:

* `exists_cover_card_le_of_fracCover`: weighted greedy set-cover theorem showing that a
  fractional cover `w` of `U` yields an integral cover of size at most
  `(1 + ln |U|) * ∑ s, w s`.
* `fracCoverOpt_le_intCoverOpt` and `intCoverOpt_le_mul_fracCoverOpt` (**Lemma 2**):
  `Opt ≤ Opt^ℤ ≤ (1 + N * log 2) * Opt` for subsets `U ⊆ T ⊆ {0, 1}^N`.
* `one_le_mul_fracCoverCost_of_isDualDist` and `inv_le_intCoverOpt_of_isDualDist`
  (**Dual LP** weak duality): any feasible dual distribution with parameter `p > 0` satisfies
  `1 ≤ p * fracCoverCost w` and `1 / p ≤ intCoverOpt U T`.
* `CanonTwoCNF.toCNF`, `CNF.toCanonTwoCNF`, `sigmaThreeSize_eq_intCoverOpt`, and
  `sigmaThreeGateSize_le_mul_sigmaThreeSize`: exact identification of top fan-in
  `sigmaThreeSize 2 f` with `Opt^ℤ` and polynomial `O(N^2)` equivalence with total gate count
  `sigmaThreeGateSize 2 f`.
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Finset

/-! ### 1. Weighted greedy set cover (Lovász) -/

/-- Double counting of weighted incidences between `U` and a finite test family `S`. -/
private theorem sum_weighted_hit_comm {S β : Type*} [Fintype S] (U : Finset β)
    (w : S → ℝ) (hit : S → β → Prop) [DecidableRel hit] :
    ∑ u ∈ U, ∑ s : S with hit s u, w s =
      ∑ s : S, w s * ((U.filter (hit s ·)).card : ℝ) := by
  classical
  have lhs_eq :
      ∑ u ∈ U, ∑ s : S with hit s u, w s =
        ∑ u ∈ U, ∑ s : S, (if hit s u then w s else 0) := by
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.sum_filter]
  have rhs_eq :
      ∑ s : S, w s * ((U.filter (hit s ·)).card : ℝ) =
        ∑ s : S, ∑ u ∈ U, (if hit s u then w s else 0) := by
    refine sum_congr rfl fun s _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> simp
  rw [lhs_eq, rhs_eq, Finset.sum_comm]

/-- **Weighted greedy set cover**: if `w : S → ℝ` is nonnegative and covers every element `u ∈ U`
with `∑_{s : hit s u} w s ≥ 1`, then some subset `G ⊆ S` covers `U` with
`|G| ≤ (1 + ln |U|) * ∑ s, w s`. -/
theorem exists_cover_card_le_of_fracCover {S β : Type*} [Fintype S]
    (U : Finset β) (hit : S → β → Prop) [DecidableRel hit]
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hcov : ∀ u ∈ U, 1 ≤ ∑ s : S with hit s u, w s) :
    ∃ G : Finset S, (∀ u ∈ U, ∃ s ∈ G, hit s u) ∧
      (G.card : ℝ) ≤ (1 + Real.log U.card) * ∑ s : S, w s := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | hU
  · refine ⟨∅, by simp, ?_⟩
    have : 0 ≤ ∑ s : S, w s := Finset.sum_nonneg fun s _ => hw s
    simp [this]
  obtain ⟨u₀, hu₀⟩ := id hU
  have hU_pos_card : 0 < U.card := hU.card_pos
  have hS_ne : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ∑ s : S with hit s u₀, w s = 0 := by simp
    linarith [hcov u₀ hu₀]
  let W : ℝ := ∑ s : S, w s
  have hW_ge_one : 1 ≤ W := by
    have := hcov u₀ hu₀
    have hsub : ∑ s : S with hit s u₀, w s ≤ W :=
      Finset.sum_le_univ_sum_of_nonneg hw
    linarith
  have hW_pos : 0 < W := by linarith
  let p : ℝ := 1 / W
  have hp : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one hW_pos]
    exact hW_ge_one
  let pick (V : Finset β) : S :=
    (exists_max_image (univ : Finset S)
      (fun s => (V.filter (hit s ·)).card) univ_nonempty).choose
  have hpick (V : Finset β) (s : S) :
      (V.filter (hit s ·)).card ≤ (V.filter (hit (pick V) ·)).card :=
    (exists_max_image (univ : Finset S)
      (fun s => (V.filter (hit s ·)).card) univ_nonempty).choose_spec.2 s (mem_univ s)
  let V : ℕ → Finset β :=
    fun k => Nat.rec U (fun _ Vi => Vi.filter fun u => ¬ hit (pick Vi) u) k
  have hV_sub : ∀ i, V i ⊆ U := by
    intro i
    induction i with
    | zero => exact Subset.rfl
    | succ i ih => exact (filter_subset _ (V i)).trans ih
  have hV_cov : ∀ k, ∀ u ∈ U, u ∈ V k ∨ ∃ i < k, hit (pick (V i)) u := by
    intro k
    induction k with
    | zero => intro u hu; exact Or.inl hu
    | succ k ih =>
      intro u hu
      rcases ih u hu with huVk | ⟨i, hi, hhit⟩
      · by_cases hh : hit (pick (V k)) u
        · exact Or.inr ⟨k, Nat.lt_succ_self k, hh⟩
        · exact Or.inl (mem_filter.2 ⟨huVk, hh⟩)
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hhit⟩
  have hV_step : ∀ i, ((V (i + 1)).card : ℝ) ≤ (V i).card * (1 - p) := by
    intro i
    have hsum : ((V i).card : ℝ) ≤
        W * ((V i).filter (hit (pick (V i)) ·)).card := by
      calc ((V i).card : ℝ)
          = ∑ _u ∈ V i, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ u ∈ V i, ∑ s : S with hit s u, w s :=
              sum_le_sum fun u hu => hcov u (hV_sub i hu)
        _ = ∑ s : S, w s * (((V i).filter (hit s ·)).card : ℝ) :=
              sum_weighted_hit_comm (V i) w hit
        _ ≤ ∑ s : S, w s * (((V i).filter (hit (pick (V i)) ·)).card : ℝ) :=
              sum_le_sum fun s _ =>
                mul_le_mul_of_nonneg_left (by exact_mod_cast hpick (V i) s) (hw s)
        _ = W * (((V i).filter (hit (pick (V i)) ·)).card : ℝ) := by
              rw [← Finset.sum_mul]
    have hpart :
        (((V i).filter (hit (pick (V i)) ·)).card : ℝ) + (V (i + 1)).card = (V i).card := by
      exact_mod_cast
        card_filter_add_card_filter_not (p := fun u => hit (pick (V i)) u) (s := V i)
    have hhit_ge : (V i).card * p ≤ ((V i).filter (hit (pick (V i)) ·)).card := by
      have hp_eq : (V i).card * p = ((V i).card : ℝ) / W := by simp [p, div_eq_mul_inv]
      rw [hp_eq, div_le_iff₀ hW_pos]
      nlinarith
    linarith
  have hV_pow : ∀ k, ((V k).card : ℝ) ≤ U.card * (1 - p) ^ k := by
    intro k
    induction k with
    | zero => simp [V]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact (hV_step k).trans (mul_le_mul_of_nonneg_right ih (by linarith))
  have hempty (k : ℕ) (h : ((V k).card : ℝ) < 1) : V k = ∅ :=
    card_eq_zero.1 (Nat.lt_one_iff.1 (by exact_mod_cast h))
  have hU_pos_card : 0 < U.card := hU.card_pos
  have hUreal : (1 : ℝ) ≤ U.card := by exact_mod_cast hU_pos_card
  have hlog_nonneg : 0 ≤ Real.log U.card := Real.log_nonneg hUreal
  obtain ⟨k, hVk, hk⟩ : ∃ k : ℕ, V k = ∅ ∧ (k : ℝ) ≤ (1 + Real.log U.card) * W := by
    by_cases hsmall : U.card = 1 ∨ p = 1
    · refine ⟨1, hempty 1 ?_, ?_⟩
      · have h1 := hV_pow 1
        rw [pow_one] at h1
        rcases hsmall with hU1 | hp1_eq
        · rw [hU1, Nat.cast_one] at h1
          linarith
        · rw [hp1_eq] at h1
          linarith
      · rw [Nat.cast_one]
        nlinarith
    push Not at hsmall
    have hUgt1 : (1 : ℝ) < U.card := by
      exact_mod_cast (show 1 < U.card by omega)
    have hlog_pos : 0 < Real.log U.card := Real.log_pos hUgt1
    let k : ℕ := Nat.ceil (Real.log U.card / p)
    refine ⟨k, hempty k ?_, ?_⟩
    · have hpow_lt : (1 - p) ^ k < Real.exp (-p) ^ k :=
        pow_lt_pow_left₀ (by linarith [Real.add_one_lt_exp (neg_ne_zero.2 hp.ne')])
          (by linarith [lt_of_le_of_ne hp1 hsmall.2])
          (Nat.ceil_pos.2 (div_pos hlog_pos hp)).ne'
      have hkp : Real.log U.card ≤ (k : ℝ) * p := (div_le_iff₀ hp).1 (Nat.le_ceil _)
      have hexp_le : Real.exp (-p) ^ k ≤ (U.card : ℝ)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_log (by positivity : (0 : ℝ) < U.card),
          ← Real.exp_neg]
        exact Real.exp_le_exp.2 (by linarith)
      calc ((V k).card : ℝ)
          ≤ U.card * (1 - p) ^ k := hV_pow k
        _ < U.card * (U.card : ℝ)⁻¹ :=
              mul_lt_mul_of_pos_left (hpow_lt.trans_le hexp_le) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    · have hk_lt : (k : ℝ) < Real.log U.card / p + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiv_eq : Real.log U.card / p = Real.log U.card * W := by simp [p]
      nlinarith
  refine ⟨(range k).image fun i => pick (V i), fun u hu => ?_, ?_⟩
  · rcases hV_cov k u hu with huk | ⟨i, hi, hhit⟩
    · simp [hVk] at huk
    · exact ⟨pick (V i), mem_image.2 ⟨i, mem_range.2 hi, rfl⟩, hhit⟩
  · exact (show _ ≤ (k : ℝ) by exact_mod_cast card_image_le.trans_eq (card_range k)).trans hk

/-! ### 2. Lemma 2 and Dual LP weak duality -/

/-- Any integral cover induces a `{0, 1}`-valued fractional cover of the same cost. -/
theorem IsIntCover.isFracCover {N : ℕ} {U T : Finset (BitString N)}
    {G : Finset (ConsistentTwoCNF T)} (hG : IsIntCover U T G) :
    IsFracCover U T (fun φ => if φ ∈ G then 1 else 0) ∧
      fracCoverCost (fun φ => if φ ∈ G then 1 else 0) = G.card := by
  refine ⟨⟨fun φ => by dsimp only; split_ifs <;> norm_num, fun z hz => ?_⟩, ?_⟩
  · obtain ⟨φ₀, hφ₀G, hφ₀z⟩ := hG z hz
    have h1 : (1 : ℝ) ≤ (if φ₀ ∈ G then (1 : ℝ) else 0) := by simp [hφ₀G]
    refine h1.trans ?_
    exact Finset.single_le_sum (f := fun φ : ConsistentTwoCNF T => if φ ∈ G then (1 : ℝ) else 0)
      (fun φ _ => by split_ifs <;> norm_num)
      (mem_filter.2 ⟨mem_univ _, hφ₀z⟩)
  · rw [fracCoverCost_eq_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, mul_one]

/-- Every `IsFracCover U T w` has `fracCoverOpt U T ≤ fracCoverCost w`. -/
theorem fracCoverOpt_le_fracCoverCost {N : ℕ} {U T : Finset (BitString N)}
    {w : ConsistentTwoCNF T → ℝ} (hw : IsFracCover U T w) :
    fracCoverOpt U T ≤ fracCoverCost w := by
  refine csInf_le ?_ ⟨w, hw, rfl⟩
  refine ⟨0, fun c hc => ?_⟩
  obtain ⟨w', hw', rfl⟩ := hc
  exact Finset.sum_nonneg fun φ _ => (hw'.1 φ).1

/-- For every `U ⊆ T`, there exists an integral cover of `U` by canonical 2-CNFs consistent
with `T` (namely, one minterm per element of `U`). -/
theorem exists_isIntCover {N : ℕ} {U T : Finset (BitString N)} (hUT : U ⊆ T) :
    ∃ G : Finset (ConsistentTwoCNF T), IsIntCover U T G := by
  classical
  let mkCanon (z : BitString N) : CanonTwoCNF N :=
    (univ : Finset (Fin N)).image fun i => ⟨{((i, z i) : Literal (Fin N))}, by simp⟩
  have hmkEval (z z' : BitString N) : (mkCanon z).eval z' = true ↔ z' = z := by
    rw [CanonTwoCNF.eval_eq_true_iff]
    constructor
    · intro h
      ext i
      have hi : ⟨{((i, z i) : Literal (Fin N))}, by simp⟩ ∈ mkCanon z :=
        mem_image.2 ⟨i, mem_univ _, rfl⟩
      obtain ⟨l, hl, hlz⟩ := (SmallClause.eval_eq_true_iff _ _).1 (h _ hi)
      simp only [mem_singleton] at hl
      subst hl
      exact hlz
    · rintro rfl C hC
      obtain ⟨i, -, rfl⟩ := mem_image.1 hC
      rw [SmallClause.eval_eq_true_iff]
      exact ⟨(i, z' i), mem_singleton.2 rfl, rfl⟩
  refine ⟨U.attach.image (fun z => ⟨mkCanon z.1, fun z' hz' => by
    rw [hmkEval] at hz'
    subst hz'
    exact hUT z.2⟩), fun z hz => ?_⟩
  exact ⟨_, mem_image.2 ⟨⟨z, hz⟩, mem_attach _ _, rfl⟩, (hmkEval z z).2 rfl⟩

/-- Every integral cover `G` of `U` has `intCoverOpt U T ≤ G.card`. -/
theorem intCoverOpt_le_card {N : ℕ} {U T : Finset (BitString N)}
    {G : Finset (ConsistentTwoCNF T)} (hG : IsIntCover U T G) :
    intCoverOpt U T ≤ G.card :=
  Nat.sInf_le ⟨G, hG, rfl⟩

/-- When `U ⊆ T`, `intCoverOpt U T` is attained by some integral cover. -/
theorem exists_isIntCover_card_eq {N : ℕ} {U T : Finset (BitString N)} (hUT : U ⊆ T) :
    ∃ G : Finset (ConsistentTwoCNF T), IsIntCover U T G ∧ G.card = intCoverOpt U T := by
  obtain ⟨G, hG⟩ := exists_isIntCover hUT
  let S := {m : ℕ | ∃ G : Finset (ConsistentTwoCNF T), IsIntCover U T G ∧ G.card = m}
  exact Nat.sInf_mem (s := S) ⟨G.card, G, hG, rfl⟩

/-- **Lemma 2 (lower inequality)**: `Opt ≤ Opt^ℤ` whenever `U ⊆ T`. -/
theorem fracCoverOpt_le_intCoverOpt {N : ℕ} {U T : Finset (BitString N)} (hUT : U ⊆ T) :
    fracCoverOpt U T ≤ intCoverOpt U T := by
  obtain ⟨G, hG, hcard⟩ := exists_isIntCover_card_eq hUT
  have ⟨hfrac, hcost⟩ := hG.isFracCover
  rw [← hcard, ← hcost]
  exact fracCoverOpt_le_fracCoverCost hfrac

/-- **Lemma 2 (upper inequality, Lovász)**: `Opt^ℤ ≤ (1 + N * log 2) * Opt` whenever `U ⊆ T`. -/
theorem intCoverOpt_le_mul_fracCoverOpt {N : ℕ} {U T : Finset (BitString N)} (hUT : U ⊆ T) :
    (intCoverOpt U T : ℝ) ≤ (1 + N * Real.log 2) * fracCoverOpt U T := by
  obtain ⟨G₀, hG₀⟩ := exists_isIntCover hUT
  have ⟨hfrac₀, hcost₀⟩ := hG₀.isFracCover
  have hne : {c : ℝ | ∃ w, IsFracCover U T w ∧ fracCoverCost w = c}.Nonempty :=
    ⟨_, _, hfrac₀, hcost₀⟩
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcoeff : 0 < 1 + (N : ℝ) * Real.log 2 := by positivity
  rw [fracCoverOpt_eq_sInf, ← div_le_iff₀' hcoeff]
  refine le_csInf hne ?_
  rintro c ⟨w, hw, rfl⟩
  rw [div_le_iff₀' hcoeff]
  obtain ⟨G, hGcov, hGcard⟩ := exists_cover_card_le_of_fracCover U
    (fun φ z => φ.1.eval z = true) w (fun φ => (hw.1 φ).1)
    (fun z hz => by convert hw.2 z hz)
  have hint_le : (intCoverOpt U T : ℝ) ≤ G.card := by
    exact_mod_cast intCoverOpt_le_card hGcov
  have hW_nn : 0 ≤ fracCoverCost w := Finset.sum_nonneg fun φ _ => (hw.1 φ).1
  have hW_eq : (∑ φ : ConsistentTwoCNF T, w φ) = fracCoverCost w :=
    (fracCoverCost_eq_sum w).symm
  rw [hW_eq] at hGcard
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have h0 : intCoverOpt ∅ T = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact intCoverOpt_le_card (G := ∅) (fun z hz => by simp at hz)
    rw [h0, Nat.cast_zero]
    exact mul_nonneg hcoeff.le hW_nn
  · have hU_le : (U.card : ℝ) ≤ (2 : ℝ) ^ N := by
      have hle : U.card ≤ Fintype.card (BitString N) := Finset.card_le_univ U
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hU_pos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
    have hlog_le : Real.log U.card ≤ N * Real.log 2 := by
      calc Real.log U.card ≤ Real.log ((2 : ℝ) ^ N) := Real.log_le_log hU_pos hU_le
        _ = N * Real.log 2 := Real.log_pow (2 : ℝ) N
    have h1 : (1 + Real.log U.card) * fracCoverCost w ≤
        (1 + N * Real.log 2) * fracCoverCost w :=
      mul_le_mul_of_nonneg_right (by linarith) hW_nn
    exact hint_le.trans (hGcard.trans h1)

/-- For nonnegative weights `w` with `∑ φ, w φ ≤ C` and every `z ∈ U` covered to weight
`≥ L > 0`, `intCoverOpt U T ≤ (1 + N * log 2) * (C / L)` (the scaling + truncation argument from
Section 2.2). -/
theorem intCoverOpt_le_of_scaled_weights {N : ℕ} {U T : Finset (BitString N)} (hUT : U ⊆ T)
    (w : ConsistentTwoCNF T → ℝ) (hw : ∀ φ, 0 ≤ w φ) {C L : ℝ} (hL : 0 < L)
    (hsum : ∑ φ, w φ ≤ C)
    (hcov : ∀ z ∈ U, L ≤ ∑ φ : ConsistentTwoCNF T with φ.1.eval z = true, w φ) :
    (intCoverOpt U T : ℝ) ≤ (1 + N * Real.log 2) * (C / L) := by
  let w' : ConsistentTwoCNF T → ℝ := fun φ => min 1 (w φ / L)
  have hw'_range : ∀ φ, 0 ≤ w' φ ∧ w' φ ≤ 1 := fun φ =>
    ⟨le_min zero_le_one (div_nonneg (hw φ) hL.le), min_le_left _ _⟩
  have hw'_cov : ∀ z ∈ U, 1 ≤ ∑ φ : ConsistentTwoCNF T with φ.1.eval z = true, w' φ := by
    intro z hz
    by_cases h1 : ∃ φ : ConsistentTwoCNF T, φ.1.eval z = true ∧ 1 ≤ w φ / L
    · obtain ⟨φ₀, hφ₀z, hφ₀w⟩ := h1
      have hw'1 : w' φ₀ = 1 := min_eq_left hφ₀w
      have hmem : φ₀ ∈ (univ : Finset (ConsistentTwoCNF T)).filter (fun φ => φ.1.eval z = true) :=
        mem_filter.2 ⟨mem_univ _, hφ₀z⟩
      calc (1 : ℝ) = w' φ₀ := hw'1.symm
        _ ≤ ∑ φ : ConsistentTwoCNF T with φ.1.eval z = true, w' φ :=
            Finset.single_le_sum (fun φ _ => (hw'_range φ).1) hmem
    · push Not at h1
      have hmin_eq : ∀ φ ∈ (univ : Finset (ConsistentTwoCNF T)).filter
          (fun φ => φ.1.eval z = true), w' φ = w φ / L := by
        intro φ hφ
        exact min_eq_right (le_of_lt (h1 φ (mem_filter.1 hφ).2))
      rw [Finset.sum_congr rfl hmin_eq, ← Finset.sum_div, one_le_div hL]
      exact hcov z hz
  have hfrac : IsFracCover U T w' := ⟨hw'_range, hw'_cov⟩
  have hcost : fracCoverCost w' ≤ C / L := by
    calc fracCoverCost w' = ∑ φ, min 1 (w φ / L) := rfl
      _ ≤ ∑ φ, w φ / L := Finset.sum_le_sum fun φ _ => min_le_right _ _
      _ = (∑ φ, w φ) / L := (Finset.sum_div _ _ _).symm
      _ ≤ C / L := div_le_div_of_nonneg_right hsum hL.le
  have hopt := fracCoverOpt_le_fracCoverCost hfrac |>.trans hcost
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcoeff : 0 ≤ 1 + (N : ℝ) * Real.log 2 := by positivity
  exact (intCoverOpt_le_mul_fracCoverOpt hUT).trans (mul_le_mul_of_nonneg_left hopt hcoeff)

/-- Pushforward scaled cover bound: any finite family `f : α → ConsistentTwoCNF T` with
nonnegative weights `w : α → ℝ` satisfying `∑ a, w a ≤ C` and `∑_{a : f a accepts z} w a ≥ L > 0`
for all `z ∈ U` yields `intCoverOpt U T ≤ (1 + N * log 2) * (C / L)`. -/
theorem intCoverOpt_le_of_pushforward {N : ℕ} {U T : Finset (BitString N)} (_hUT : U ⊆ T)
    {α : Type*} [Fintype α] (f : α → ConsistentTwoCNF T) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    {C L : ℝ} (hL : 0 < L) (hsum : ∑ a : α, w a ≤ C)
    (hcov : ∀ z ∈ U, L ≤ ∑ a : α with (f a).1.eval z = true, w a) :
    (intCoverOpt U T : ℝ) ≤ (1 + N * Real.log 2) * (C / L) := by
  classical
  let w' : α → ℝ := fun a => min 1 (w a / L)
  have hw'_nn : ∀ a, 0 ≤ w' a := fun a => le_min zero_le_one (div_nonneg (hw a) hL.le)
  have hw'_cov : ∀ z ∈ U, 1 ≤ ∑ a : α with (f a).1.eval z = true, w' a := by
    intro z hz
    by_cases h1 : ∃ a : α, (f a).1.eval z = true ∧ 1 ≤ w a / L
    · obtain ⟨a₀, ha₀z, ha₀w⟩ := h1
      have hw'1 : w' a₀ = 1 := min_eq_left ha₀w
      have hmem : a₀ ∈ (univ : Finset α).filter (fun a => (f a).1.eval z = true) :=
        mem_filter.2 ⟨mem_univ _, ha₀z⟩
      calc (1 : ℝ) = w' a₀ := hw'1.symm
        _ ≤ ∑ a : α with (f a).1.eval z = true, w' a :=
            Finset.single_le_sum (fun a _ => hw'_nn a) hmem
    · push Not at h1
      have hmin_eq : ∀ a ∈ (univ : Finset α).filter (fun a => (f a).1.eval z = true),
          w' a = w a / L := fun a ha => min_eq_right (le_of_lt (h1 a (mem_filter.1 ha).2))
      rw [Finset.sum_congr rfl hmin_eq, ← Finset.sum_div, one_le_div hL]
      exact hcov z hz
  obtain ⟨G, hG, hGcard⟩ :=
    exists_cover_card_le_of_fracCover U (fun a z => (f a).1.eval z = true) w' hw'_nn hw'_cov
  have hG' : IsIntCover U T (G.image f) := by
    intro z hz
    obtain ⟨a, ha, haz⟩ := hG z hz
    exact ⟨f a, mem_image_of_mem f ha, haz⟩
  have hint_le : (intCoverOpt U T : ℝ) ≤ G.card := by
    exact_mod_cast (intCoverOpt_le_card hG').trans Finset.card_image_le
  have hcost : ∑ a : α, w' a ≤ C / L := by
    calc ∑ a : α, w' a ≤ ∑ a : α, w a / L := Finset.sum_le_sum fun a _ => min_le_right _ _
      _ = (∑ a : α, w a) / L := (Finset.sum_div _ _ _).symm
      _ ≤ C / L := div_le_div_of_nonneg_right hsum hL.le
  have hsum_nn : 0 ≤ ∑ a : α, w' a := Finset.sum_nonneg fun a _ => hw'_nn a
  have hU_card_log : 1 + Real.log U.card ≤ 1 + (N : ℝ) * Real.log 2 := by
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · have : 0 ≤ (N : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num))
      simp [this]
    have hU_le : (U.card : ℝ) ≤ (2 : ℝ) ^ N := by
      have hle : U.card ≤ Fintype.card (BitString N) := Finset.card_le_univ U
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hU_pos : (0 : ℝ) < U.card := by exact_mod_cast hUne.card_pos
    have hlog_le : Real.log U.card ≤ N * Real.log 2 := by
      calc Real.log U.card ≤ Real.log ((2 : ℝ) ^ N) := Real.log_le_log hU_pos hU_le
        _ = N * Real.log 2 := Real.log_pow (2 : ℝ) N
    linarith
  have h1 : (1 + Real.log U.card) * (∑ a : α, w' a) ≤ (1 + (N : ℝ) * Real.log 2) * (C / L) :=
    mul_le_mul hU_card_log hcost hsum_nn (by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity)
  exact hint_le.trans (hGcard.trans h1)

/-- **Dual LP weak duality**: any feasible dual distribution `D` with parameter `p > 0`
satisfies `1 ≤ p * fracCoverCost w` for every fractional cover `w`. -/
theorem one_le_mul_fracCoverCost_of_isDualDist {N : ℕ} {U T : Finset (BitString N)}
    {p : ℝ} {D : BitString N → ℝ} (hD : IsDualDist U T p D)
    {w : ConsistentTwoCNF T → ℝ} (hw : IsFracCover U T w) :
    1 ≤ p * fracCoverCost w := by
  classical
  calc (1 : ℝ) = ∑ z ∈ U, D z := hD.2.1.symm
    _ = ∑ z ∈ U, D z * 1 := by simp
    _ ≤ ∑ z ∈ U, D z * (∑ φ : ConsistentTwoCNF T with φ.1.eval z = true, w φ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        exact mul_le_mul_of_nonneg_left (hw.2 z hz) (hD.1 z hz).1
    _ = ∑ φ : ConsistentTwoCNF T, w φ * (∑ z ∈ U with φ.1.eval z = true, D z) := by
        have lhs_eq :
            ∑ z ∈ U, D z * (∑ φ : ConsistentTwoCNF T with φ.1.eval z = true, w φ) =
              ∑ z ∈ U, ∑ φ : ConsistentTwoCNF T,
                (if φ.1.eval z = true then w φ * D z else 0) := by
          refine sum_congr rfl fun z _ => ?_
          rw [Finset.sum_filter, mul_sum]
          refine sum_congr rfl fun φ _ => ?_
          split_ifs <;> ring
        have rhs_eq :
            ∑ φ : ConsistentTwoCNF T, w φ * (∑ z ∈ U with φ.1.eval z = true, D z) =
              ∑ φ : ConsistentTwoCNF T, ∑ z ∈ U,
                (if φ.1.eval z = true then w φ * D z else 0) := by
          refine sum_congr rfl fun φ _ => ?_
          rw [Finset.sum_filter, mul_sum]
          refine sum_congr rfl fun z _ => ?_
          split_ifs <;> simp
        rw [lhs_eq, rhs_eq, Finset.sum_comm]
    _ ≤ ∑ φ : ConsistentTwoCNF T, w φ * p := by
        refine Finset.sum_le_sum fun φ _ => ?_
        exact mul_le_mul_of_nonneg_left (hD.2.2 φ) (hw.1 φ).1
    _ = p * fracCoverCost w := by
        rw [← Finset.sum_mul, mul_comm]
        rfl

/-- **Dual LP weak duality** on `Opt` and `Opt^ℤ`: `1 / p ≤ Opt ≤ Opt^ℤ` for `p > 0`. -/
theorem inv_le_intCoverOpt_of_isDualDist {N : ℕ} {U T : Finset (BitString N)} (hUT : U ⊆ T)
    {p : ℝ} {D : BitString N → ℝ} (hD : IsDualDist U T p D) (hp : 0 < p) :
    1 / p ≤ intCoverOpt U T := by
  obtain ⟨G, hG, hcard⟩ := exists_isIntCover_card_eq hUT
  have ⟨hfrac, hcost⟩ := hG.isFracCover
  have h1 := one_le_mul_fracCoverCost_of_isDualDist hD hfrac
  rw [hcost, hcard] at h1
  rwa [div_le_iff₀' hp]

/-- Union-bound lower bound for a probability measure `D` placing mass `≥ c` on `f⁻¹(1)`
while every 2-CNF consistent with `f` has `D`-probability `≤ q` (`q > 0`). -/
theorem le_mul_sigmaThreeSize_of_prob_bound {N : ℕ} (f : BitString N → Bool)
    (D : PMF (BitString N)) {c q : ℝ}
    (hc : c ≤ (D.toOuterMeasure {z | f z = true}).toReal)
    (hphi : ∀ φ : CNF (Fin N), IsTwoCNF φ → IsConsistentWith f φ →
      (D.toOuterMeasure {z | φ.eval z = true}).toReal ≤ q) :
    c ≤ q * sigmaThreeSize 2 f := by
  obtain ⟨Fs, hFs, hlen⟩ := exists_isSigmaThree_length_eq_sigmaThreeSize (k := 2) (by omega) f
  have hsub : {z : BitString N | f z = true} ⊆ ⋃ F ∈ Fs, {z : BitString N | F.eval z = true} := by
    intro z hz
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hz ⊢
    rw [hFs.2 z, List.any_eq_true] at hz
    exact hz
  have hbound_one (S : Set (BitString N)) : D.toOuterMeasure S ≤ 1 := by
    refine (D.toOuterMeasure.mono (Set.subset_univ S)).trans_eq ?_
    exact (D.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
  have hunion (S₁ S₂ : Set (BitString N)) :
      D.toOuterMeasure (S₁ ∪ S₂) ≤ D.toOuterMeasure S₁ + D.toOuterMeasure S₂ := by
    rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype,
      PMF.toOuterMeasure_apply_fintype, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz1 : z ∈ S₁ <;> by_cases hz2 : z ∈ S₂ <;> simp [hz1, hz2]
  have hlist : ∀ L : List (CNF (Fin N)),
      D.toOuterMeasure (⋃ F ∈ L, {z : BitString N | F.eval z = true}) ≤
        (L.map fun F => D.toOuterMeasure {z | F.eval z = true}).sum ∧
      (L.map fun F => D.toOuterMeasure {z | F.eval z = true}).sum ≠ ⊤ ∧
      ((L.map fun F => D.toOuterMeasure {z | F.eval z = true}).sum).toReal =
        (L.map fun F => (D.toOuterMeasure {z | F.eval z = true}).toReal).sum := by
    intro L
    induction L with
    | nil => simp
    | cons F Fs' ih =>
      have hFtop : D.toOuterMeasure {z | F.eval z = true} ≠ ⊤ :=
        ((hbound_one _).trans_lt (by simp)).ne
      simp only [List.mem_cons, Set.iUnion_iUnion_eq_or_left, List.map_cons, List.sum_cons]
      refine ⟨(hunion _ _).trans (add_le_add le_rfl ih.1),
        ENNReal.add_ne_top.2 ⟨hFtop, ih.2.1⟩, ?_⟩
      rw [ENNReal.toReal_add hFtop ih.2.1, ih.2.2]
  have hmeas_le :
      (D.toOuterMeasure {z | f z = true}).toReal ≤
        ((Fs.map fun F => D.toOuterMeasure {z | F.eval z = true}).sum).toReal :=
    ENNReal.toReal_mono (hlist Fs).2.1 ((D.toOuterMeasure.mono hsub).trans (hlist Fs).1)
  have hsum_eq :
      ((Fs.map fun F => D.toOuterMeasure {z | F.eval z = true}).sum).toReal =
        (Fs.map fun F => (D.toOuterMeasure {z | F.eval z = true}).toReal).sum :=
    (hlist Fs).2.2
  have hterm : ∀ F ∈ Fs, (D.toOuterMeasure {z | F.eval z = true}).toReal ≤ q := by
    intro F hF
    refine hphi F (hFs.1 F hF) fun z hz => ?_
    rw [hFs.2 z, List.any_eq_true]
    exact ⟨F, hF, hz⟩
  have hsum_le :
      (Fs.map fun F => (D.toOuterMeasure {z | F.eval z = true}).toReal).sum ≤ q * Fs.length := by
    have hgen : ∀ L : List (CNF (Fin N)),
        (∀ F ∈ L, (D.toOuterMeasure {z | F.eval z = true}).toReal ≤ q) →
        (L.map fun F => (D.toOuterMeasure {z | F.eval z = true}).toReal).sum ≤ q * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons F Fs' ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have ih' := ih fun G hG => hL G (List.mem_cons_of_mem F hG)
        have hF := hL F List.mem_cons_self
        rw [mul_add, mul_one]
        linarith
    exact hgen Fs hterm
  rw [← hlen]
  linarith

/-! ### 3. Equivalence of `CanonTwoCNF`, `sigmaThreeSize 2`, and `sigmaThreeGateSize 2` -/

/-- Convert a `SmallClause N` to a `Clause (Fin N)`. -/
noncomputable def SmallClause.toClause {N : ℕ} (C : SmallClause N) : Clause (Fin N) :=
  C.1.toList

theorem SmallClause.length_toClause_le {N : ℕ} (C : SmallClause N) :
    C.toClause.length ≤ 2 := by
  simpa [SmallClause.toClause] using C.2

theorem SmallClause.eval_toClause {N : ℕ} (C : SmallClause N) (z : BitString N) :
    Clause.eval z C.toClause = C.eval z := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, SmallClause.eval_eq_true_iff]
  simp [SmallClause.toClause]

/-- Convert a canonical 2-CNF `CanonTwoCNF N` to a `CNF (Fin N)`. -/
noncomputable def CanonTwoCNF.toCNF {N : ℕ} (φ : CanonTwoCNF N) : CNF (Fin N) :=
  φ.toList.map SmallClause.toClause

theorem CanonTwoCNF.isTwoCNF_toCNF {N : ℕ} (φ : CanonTwoCNF N) : IsTwoCNF φ.toCNF := by
  intro c hc
  obtain ⟨C, -, rfl⟩ := List.mem_map.1 hc
  exact C.length_toClause_le

theorem CanonTwoCNF.eval_toCNF {N : ℕ} (φ : CanonTwoCNF N) (z : BitString N) :
    φ.toCNF.eval z = φ.eval z := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CanonTwoCNF.eval_eq_true_iff]
  constructor
  · intro h C hC
    rw [← SmallClause.eval_toClause C z]
    exact h C.toClause (List.mem_map.2 ⟨C, mem_toList.2 hC, rfl⟩)
  · intro h c hc
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hc
    rw [SmallClause.eval_toClause]
    exact h C (mem_toList.1 hC)

/-- Convert any `CNF (Fin N)` satisfying `IsTwoCNF` to a canonical `CanonTwoCNF N`. -/
noncomputable def cnfToCanonTwoCNF {N : ℕ} (φ : CNF (Fin N)) (hφ : IsTwoCNF φ) :
    CanonTwoCNF N := by
  classical
  exact (φ.attach.map fun c =>
    (⟨c.1.toFinset, (List.toFinset_card_le c.1).trans (hφ c.1 c.2)⟩ : SmallClause N)).toFinset

theorem eval_cnfToCanonTwoCNF {N : ℕ} (φ : CNF (Fin N)) (hφ : IsTwoCNF φ) (z : BitString N) :
    (cnfToCanonTwoCNF φ hφ).eval z = φ.eval z := by
  classical
  rw [Bool.eq_iff_iff, CanonTwoCNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    have hC : (⟨c.toFinset, (List.toFinset_card_le c).trans (hφ c hc)⟩ : SmallClause N) ∈
        cnfToCanonTwoCNF φ hφ := by
      simp only [cnfToCanonTwoCNF, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
        Subtype.exists]
      exact ⟨c, hc, rfl⟩
    obtain ⟨l, hl, hlz⟩ := (SmallClause.eval_eq_true_iff _ _).1 (h _ hC)
    exact (Clause.eval_eq_true_iff z c).2 ⟨l, List.mem_toFinset.1 hl, hlz⟩
  · intro h C hC
    simp only [cnfToCanonTwoCNF, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
      Subtype.exists] at hC
    obtain ⟨c, hc, rfl⟩ := hC
    obtain ⟨l, hl, hlz⟩ := (Clause.eval_eq_true_iff z c).1 (h c hc)
    exact (SmallClause.eval_eq_true_iff _ _).2 ⟨l, List.mem_toFinset.2 hl, hlz⟩

/-- Exact cardinality bound `|SmallClause N| ≤ (2 * N + 1) ^ 2`. -/
theorem card_smallClause_le (N : ℕ) : Fintype.card (SmallClause N) ≤ (2 * N + 1) ^ 2 := by
  classical
  let A : Finset (Literal (Fin N)) := univ
  let B : Finset (Finset (Literal (Fin N))) :=
    A.powersetCard 0 ∪ A.powersetCard 1 ∪ A.powersetCard 2
  have hsub : (univ : Finset (SmallClause N)).image Subtype.val ⊆ B := by
    intro C hC
    obtain ⟨C', -, rfl⟩ := mem_image.1 hC
    have hcard : C'.1.card ≤ 2 := C'.2
    have hA : C'.1 ⊆ A := subset_univ _
    rcases (show C'.1.card = 0 ∨ C'.1.card = 1 ∨ C'.1.card = 2 by omega) with h0 | h1 | h2
    · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.2 ⟨hA, h0⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.2 ⟨hA, h1⟩))
    · exact mem_union_right _ (mem_powersetCard.2 ⟨hA, h2⟩)
  have hcard_lit : Fintype.card (Literal (Fin N)) = 2 * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have hcard_le : Fintype.card (SmallClause N) ≤ B.card := by
    rw [← card_univ, ← card_image_of_injective _ Subtype.val_injective]
    exact Finset.card_le_card hsub
  have hB : B.card ≤ (2 * N).choose 0 + (2 * N).choose 1 + (2 * N).choose 2 := by
    have h1 : B.card ≤ (A.powersetCard 0 ∪ A.powersetCard 1).card + (A.powersetCard 2).card :=
      card_union_le _ _
    have h2 : (A.powersetCard 0 ∪ A.powersetCard 1).card ≤
        (A.powersetCard 0).card + (A.powersetCard 1).card := card_union_le _ _
    simp only [Finset.card_powersetCard, A, Finset.card_univ, hcard_lit] at h1 h2
    omega
  have hch0 : (2 * N).choose 0 = 1 := Nat.choose_zero_right _
  have hch1 : (2 * N).choose 1 = 2 * N := Nat.choose_one_right _
  have hch2 : (2 * N).choose 2 ≤ 2 * N * N := by
    rw [Nat.choose_two_right]
    refine Nat.div_le_of_le_mul ?_
    have : 2 * N * (2 * N - 1) ≤ 2 * N * (2 * N) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have hsq : 1 + 2 * N + 2 * N * N ≤ (2 * N + 1) ^ 2 := by
    nlinarith
  omega

theorem CanonTwoCNF.length_toCNF_le {N : ℕ} (φ : CanonTwoCNF N) :
    φ.toCNF.length ≤ (2 * N + 1) ^ 2 := by
  have hlen : φ.toCNF.length = φ.card := by
    simp [CanonTwoCNF.toCNF]
  have hle : φ.card ≤ Fintype.card (SmallClause N) := Finset.card_le_univ φ
  exact hlen ▸ hle.trans (card_smallClause_le N)

/-- Exact identification: the minimum top fan-in `sigmaThreeSize 2 f` equals the integral covering
optimum `intCoverOpt T T` for `T = {z | f z = true}`. -/
theorem sigmaThreeSize_eq_intCoverOpt {N : ℕ} (f : BitString N → Bool) :
    sigmaThreeSize 2 f =
      intCoverOpt (univ.filter fun z => f z = true) (univ.filter fun z => f z = true) := by
  classical
  let T : Finset (BitString N) := univ.filter fun z => f z = true
  change sigmaThreeSize 2 f = intCoverOpt T T
  apply le_antisymm
  · obtain ⟨G, hG, hcard⟩ := exists_isIntCover_card_eq (Subset.rfl : T ⊆ T)
    let Fs : List (CNF (Fin N)) := G.toList.map fun φ => φ.1.toCNF
    have hFs : IsSigmaThree 2 f Fs := by
      refine ⟨fun F hF c hc => ?_, fun z => ?_⟩
      · obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hF
        exact φ.1.isTwoCNF_toCNF c hc
      · rw [Bool.eq_iff_iff, List.any_eq_true]
        constructor
        · intro hfz
          obtain ⟨φ, hφG, hφz⟩ := hG z (mem_filter.2 ⟨mem_univ _, hfz⟩)
          exact ⟨φ.1.toCNF, List.mem_map.2 ⟨φ, mem_toList.2 hφG, rfl⟩,
            by rwa [CanonTwoCNF.eval_toCNF]⟩
        · rintro ⟨F, hF, hFz⟩
          obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hF
          rw [CanonTwoCNF.eval_toCNF] at hFz
          exact (mem_filter.1 (φ.2 z hFz)).2
    have hle : sigmaThreeSize 2 f ≤ Fs.length := sigmaThreeSize_le_length hFs
    have hlen : Fs.length = G.card := by simp [Fs]
    omega
  · obtain ⟨Fs, hFs, hlen⟩ := exists_isSigmaThree_length_eq_sigmaThreeSize (k := 2) (by omega) f
    have hFtwo : ∀ F ∈ Fs, IsTwoCNF F := fun F hF c hc => hFs.1 F hF c hc
    have hFcon : ∀ F ∈ Fs, ∀ z : BitString N, F.eval z = true → z ∈ T := by
      intro F hF z hFz
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [hFs.2 z, List.any_eq_true]
      exact ⟨F, hF, hFz⟩
    let G : Finset (ConsistentTwoCNF T) :=
      (Fs.attach.map fun F =>
        (⟨cnfToCanonTwoCNF F.1 (hFtwo F.1 F.2), fun z hz => by
          rw [eval_cnfToCanonTwoCNF] at hz
          exact hFcon F.1 F.2 z hz⟩ : ConsistentTwoCNF T)).toFinset
    have hG : IsIntCover T T G := by
      intro z hz
      have hfz : f z = true := (mem_filter.1 hz).2
      rw [hFs.2 z, List.any_eq_true] at hfz
      obtain ⟨F, hF, hFz⟩ := hfz
      refine ⟨⟨cnfToCanonTwoCNF F (hFtwo F hF), fun z' hz' => by
        rw [eval_cnfToCanonTwoCNF] at hz'
        exact hFcon F hF z' hz'⟩, ?_, by rw [eval_cnfToCanonTwoCNF]; exact hFz⟩
      simp only [G, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨F, hF, rfl⟩
    have hle : intCoverOpt T T ≤ G.card := intCoverOpt_le_card hG
    have hGcard : G.card ≤ Fs.length := by
      refine (List.toFinset_card_le _).trans ?_
      simp
    omega

/-- Any `Σ₃^2` circuit has total gate count at least `sigmaThreeSize 2 f + 1`. -/
theorem sigmaThreeSize_add_one_le_sigmaThreeGateSize {N : ℕ} (f : BitString N → Bool) :
    sigmaThreeSize 2 f + 1 ≤ sigmaThreeGateSize 2 f := by
  have hex : {t : ℕ | ∃ Fs : List (CNF (Fin N)),
      IsSigmaThree 2 f Fs ∧
        Cslib.Circuits.Boolean.AltFormula.size (d := 3) (n := N) Fs = t}.Nonempty := by
    obtain ⟨Fs, hFs⟩ := exists_isSigmaThree (k := 2) (by omega) f
    exact ⟨_, Fs, hFs, rfl⟩
  obtain ⟨Fs, hFs, hsz⟩ := Nat.sInf_mem hex
  have h1 : Fs.length ≤ (Fs.map (Cslib.Circuits.Boolean.AltFormula.size (d := 2))).sum := by
    clear hFs hsz
    induction Fs with
    | nil => simp
    | cons F Fs' ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have hF : 1 ≤ Cslib.Circuits.Boolean.AltFormula.size (d := 2) (n := N) F := by
        simp [Cslib.Circuits.Boolean.AltFormula.size]
      omega
  have h2 : Fs.length + 1 ≤
      Cslib.Circuits.Boolean.AltFormula.size (d := 3) (n := N) Fs := by
    change Fs.length + 1 ≤ 1 + (Fs.map (Cslib.Circuits.Boolean.AltFormula.size (d := 2))).sum
    omega
  have hle := sigmaThreeSize_le_length hFs
  have hsz' : Cslib.Circuits.Boolean.AltFormula.size (d := 3) (n := N) Fs =
      sigmaThreeGateSize 2 f := hsz
  omega

/-- Any `Σ₃^2` circuit can be deduplicated into canonical 2-CNFs with at most `(2N+1)^2` clauses
each, giving `sigmaThreeGateSize 2 f ≤ 1 + ((2N+1)^2 + 2) * sigmaThreeSize 2 f`. -/
theorem sigmaThreeGateSize_le_mul_sigmaThreeSize {N : ℕ} (f : BitString N → Bool) :
    sigmaThreeGateSize 2 f ≤ 1 + ((2 * N + 1) ^ 2 + 2) * sigmaThreeSize 2 f := by
  obtain ⟨Fs, hFs, hlen⟩ := exists_isSigmaThree_length_eq_sigmaThreeSize (k := 2) (by omega) f
  let Fs' : List (CNF (Fin N)) :=
    Fs.attach.map fun F => (cnfToCanonTwoCNF F.1 (fun c hc => hFs.1 F.1 F.2 c hc)).toCNF
  have hFs' : IsSigmaThree 2 f Fs' := by
    refine ⟨fun F hF c hc => ?_, fun z => ?_⟩
    · simp only [Fs', List.mem_map, List.mem_attach, true_and, Subtype.exists] at hF
      obtain ⟨F₀, hF₀, rfl⟩ := hF
      exact CanonTwoCNF.isTwoCNF_toCNF _ c hc
    · rw [Bool.eq_iff_iff, hFs.2 z, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨F₀, hF₀, hF₀z⟩
        refine ⟨(cnfToCanonTwoCNF F₀ (fun c hc => hFs.1 F₀ hF₀ c hc)).toCNF, ?_, ?_⟩
        · simp only [Fs', List.mem_map, List.mem_attach, true_and, Subtype.exists]
          exact ⟨F₀, hF₀, rfl⟩
        · rw [CanonTwoCNF.eval_toCNF]
          erw [eval_cnfToCanonTwoCNF]
          exact hF₀z
      · rintro ⟨F, hF, hFz⟩
        simp only [Fs', List.mem_map, List.mem_attach, true_and, Subtype.exists] at hF
        obtain ⟨F₀, hF₀, rfl⟩ := hF
        rw [CanonTwoCNF.eval_toCNF] at hFz
        erw [eval_cnfToCanonTwoCNF] at hFz
        exact ⟨F₀, hF₀, hFz⟩
  have hsz_le :
      Cslib.Circuits.Boolean.AltFormula.size (d := 3) (n := N) Fs' ≤
        1 + ((2 * N + 1) ^ 2 + 2) * Fs.length := by
    have hclause_le : ∀ F ∈ Fs',
        Cslib.Circuits.Boolean.AltFormula.size (d := 2) (n := N) F ≤ (2 * N + 1) ^ 2 + 1 := by
      intro F hF
      simp only [Fs', List.mem_map, List.mem_attach, true_and, Subtype.exists] at hF
      obtain ⟨F₀, hF₀, rfl⟩ := hF
      let C := cnfToCanonTwoCNF F₀ (fun c hc => hFs.1 F₀ hF₀ c hc)
      change 1 + (C.toCNF.map (Cslib.Circuits.Boolean.AltFormula.size (d := 1))).sum ≤ _
      have hmap : (C.toCNF.map (Cslib.Circuits.Boolean.AltFormula.size (d := 1))).sum =
          C.toCNF.length := by
        induction C.toCNF with
        | nil => simp
        | cons c cs ih =>
          have hc1 : Cslib.Circuits.Boolean.AltFormula.size (d := 1) (n := N) c = 1 := by
            simp [Cslib.Circuits.Boolean.AltFormula.size]
          simp [hc1, ih, Nat.add_comm]
      rw [hmap]
      have hlenC := C.length_toCNF_le
      omega
    have hgen : ∀ L : List (CNF (Fin N)),
        (∀ F ∈ L, Cslib.Circuits.Boolean.AltFormula.size (d := 2) (n := N) F ≤
          (2 * N + 1) ^ 2 + 1) →
        (L.map (Cslib.Circuits.Boolean.AltFormula.size (d := 2))).sum ≤
          ((2 * N + 1) ^ 2 + 2) * L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons F Fs'' ih =>
        have hF := hL F (by simp)
        have ih' := ih (fun G hG => hL G (List.mem_cons_of_mem F hG))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith
    have hsum := hgen Fs' hclause_le
    have hlenFs' : Fs'.length = Fs.length := by simp [Fs']
    change 1 + (Fs'.map (Cslib.Circuits.Boolean.AltFormula.size (d := 2))).sum ≤ _
    rw [← hlenFs']
    omega
  have hsInf : sigmaThreeGateSize 2 f ≤
      Cslib.Circuits.Boolean.AltFormula.size (d := 3) (n := N) Fs' :=
    Nat.sInf_le ⟨Fs', hFs', rfl⟩
  rw [← hlen]
  omega

end Papers.lipics_mfcs_2023_51
