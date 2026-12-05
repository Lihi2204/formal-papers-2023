module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Colin Cooper, Alan Frieze,
   "Rainbow Greedy Matching Algorithms", arXiv:2307.00657, https://arxiv.org/abs/2307.00657.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00657.Algorithm
public import Papers.arxiv_2307_00657.GreedyConcentration
public import Papers.arxiv_2307_00657.GreedyODE
public import Papers.arxiv_2307_00657.ModGreedyConcentration
public import Papers.arxiv_2307_00657.ModifiedGreedyODE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Main Theorems of *Rainbow Greedy Matching Algorithms* (`arXiv:2307.00657`)

This module assembles the headline results of Bennett, Cooper, and Frieze,
*Rainbow Greedy Matching Algorithms* (`arXiv:2307.00657`), proved solely under standard Lean
axioms:

- `theorem1_a`: Theorem 1(a) (`main.tex:253`) — exact asymptotic GREEDY matching size for
  `κ = 1 / 2`.
- `theorem1_b`: Theorem 1(b) (`main.tex:254`) — near-`1 / 2` expansion for
  `κ = (1 + ε) / 2`.
- `theorem1_c`: Theorem 1(c) (`main.tex:255`) — strict two-sided exponential bounds for
  `c > 5` and `0 < κ < 1 / (2 * c)`.
- `theorem1_d_literal_false`: disproof showing that the literal printed denominator
  `2 * c + 1 + ε_κ` in Theorem 1(d) (`main.tex:256`) fails for every `c > 0`
  at all sufficiently large `κ`.
- `theorem1_d_repaired` & `theorem1_d_uncolored_limit`: sharp repair of Theorem 1(d) with
  denominator `c + 1 + ε_κ` matching Lemma 5 (`main.tex:508`) for all `c > 0`,
  `κ ≥ 1`, and its uncolored limit `c / (2 * (c + 1))`.
- `theorem2_a`: Theorem 2(a) (`main.tex:283-288`) — unique integral-equation solution `(N, τ₀)`
  and w.h.p. asymptotic matching size `μ ~ (1 - τ₀) * n` for MODIFIED GREEDY.
- `theorem2_b` & `theorem2_b_pos`: Theorem 2(b) (`main.tex:289-292`) — literal w.h.p. upper
  bound `μ ≤ ((c - 1 + exp (-c)) / (2 * c - 1 + exp (-c))) * n` (strengthened to all `κ > 0`).
- `exists_joint_paper_witness`: joint non-vacuity witness instantiating the random-graph
  probability spaces and ODE parameters on concrete non-degenerate values.
-/

public section

namespace Papers.arxiv_2307_00657

open Filter MeasureTheory Set Topology

/-! ### Helper for event containment in w.h.p. statements -/

private lemma tendsto_prob_one_of_eventually_subset {α : ℕ → Type*}
    [∀ n, MeasurableSpace (α n)] {μ : ∀ n, Measure (α n)}
    (hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {A B : ∀ n, Set (α n)}
    (hA : Tendsto (fun n ↦ (μ n).real (A n)) atTop (nhds 1))
    (hsub : ∀ᶠ n in atTop, A n ⊆ B n) :
    Tendsto (fun n ↦ (μ n).real (B n)) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds ?_ ?_
  · filter_upwards [hprob, hsub] with n _ hAB
    exact measureReal_mono hAB
  · filter_upwards [hprob] with n _
    exact measureReal_le_one

private lemma eventually_mOf_le_choose {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, mOf c n ≤ n.choose 2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c + 2)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : c + 2 < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this.le
  have hreal : c * (n : ℝ) / 2 ≤ ((n.choose 2 : ℕ) : ℝ) := by
    have hch : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    rw [hch]
    have hn0 : (0 : ℝ) < n := by linarith
    nlinarith
  rw [mOf_def]
  exact Nat.floor_le_of_le hreal

private lemma eventually_qOf_pos {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, 0 < qOf κ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / κ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : 1 / κ < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have h2 : 1 ≤ κ * (n : ℝ) := by
    have := (div_lt_iff₀ hκ).mp h1
    linarith
  rw [qOf_def]
  exact Nat.floor_pos.mpr h2

/-! ### Theorem 1: GREEDY (`main.tex:249-258`) -/

/-- **Theorem 1(a)** (`main.tex:253`): when `κ = 1 / 2`, the rainbow matching size `μ` produced by
GREEDY satisfies `μ ~ (1 / 2) * (1 - 1 / √(2c + 1)) * n` w.h.p. -/
theorem theorem1_a {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Tendsto
      (fun n ↦ (greedyMeasure n (mOf c n) (qOf (1 / 2) n)).real
        {ω | |(finalMatchingSize ω : ℝ) /
          ((1 / 2) * (1 - 1 / Real.sqrt (2 * c + 1)) * (n : ℝ)) - 1| < η})
      atTop (nhds 1) := by
  have hτ : greedyTau0 c (1 / 2) = (1 / 2) * (1 - 1 / Real.sqrt (2 * c + 1)) := by
    rw [greedyTau0_half hc]
    ring
  simpa only [hτ] using greedy_finalMatchingSize_ratio_whp hc (by norm_num : (0 : ℝ) < 1 / 2) hη

/-- **Theorem 1(b)** (`main.tex:254`): when `κ = (1 + ε) / 2` with `0 < |ε|` sufficiently small,
the GREEDY rainbow matching size satisfies
`μ ~ (1 / 2) * (1 - (1 + O(ε)) / √(2c + 1)) * n` w.h.p. -/
theorem theorem1_b {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ ε₀ > 0, ε₀ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| ≤ ε₀ →
        let κ := (1 + ε) / 2
        let r := Real.sqrt (2 * c + 1) * (1 - 2 * greedyTau0 c κ) - 1
        |r| ≤ C * |ε| ∧
        ∀ η > 0, Tendsto
          (fun n ↦ (greedyMeasure n (mOf c n) (qOf κ n)).real
            {ω | |(finalMatchingSize ω : ℝ) /
              ((1 / 2) * (1 - (1 + r) / Real.sqrt (2 * c + 1)) * (n : ℝ)) - 1| < η})
          atTop (nhds 1) := by
  obtain ⟨C, hC, ε₀, hε₀_pos, hε₀_lt, hbound⟩ := lemma_k_near_half hc
  refine ⟨C, hC, ε₀, hε₀_pos, hε₀_lt, fun ε hε_pos hε_le ↦ ?_⟩
  dsimp only
  have hκ_pos : 0 < (1 + ε) / 2 := by
    have habs : |ε| < 1 / 2 := lt_of_le_of_lt hε_le hε₀_lt
    linarith [(abs_lt.mp habs).1]
  have hs_ne : Real.sqrt (2 * c + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  refine ⟨hbound ε hε_pos hε_le, fun η hη ↦ ?_⟩
  have hτ : (1 / 2) * (1 - (1 + (Real.sqrt (2 * c + 1) *
      (1 - 2 * greedyTau0 c ((1 + ε) / 2)) - 1)) / Real.sqrt (2 * c + 1)) =
      greedyTau0 c ((1 + ε) / 2) := by
    field_simp [hs_ne]
    ring
  simpa only [hτ] using greedy_finalMatchingSize_ratio_whp hc hκ_pos hη

/-- **Theorem 1(c)** (`main.tex:255`): if `c > 5` and `0 < κ < 1 / (2 * c)`, then w.h.p.
`κ * (1 - exp (-c * (1 / (2 * κ) - 2))) * n < μ < κ * (1 - exp (-c / (2 * κ))) * n`. -/
theorem theorem1_c {c κ : ℝ} (hc : 5 < c) (hκ0 : 0 < κ) (hκ : κ < 1 / (2 * c)) :
    Tendsto
      (fun n ↦ (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | κ * (1 - Real.exp (-c * (1 / (2 * κ) - 2))) * (n : ℝ) <
             (finalMatchingSize ω : ℝ) ∧
             (finalMatchingSize ω : ℝ) <
             κ * (1 - Real.exp (-c / (2 * κ))) * (n : ℝ)})
      atTop (nhds 1) := by
  have hc0 : 0 < c := by linarith
  have ⟨hlo, hhi⟩ := lemma_k_small hc hκ0 hκ
  have hexp_eq : -c * (1 / (2 * κ) - 2) = -c / (2 * κ) + 2 * c := by
    field_simp [hκ0.ne']
    ring
  rw [hexp_eq]
  set lo : ℝ := κ * (1 - Real.exp (-c / (2 * κ) + 2 * c))
  set hi : ℝ := κ * (1 - Real.exp (-c / (2 * κ)))
  set η : ℝ := min (greedyTau0 c κ - lo) (hi - greedyTau0 c κ)
  have hη : 0 < η := lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)
  have hprob : ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (greedyMeasure n (mOf c n) (qOf κ n)) := by
    filter_upwards [eventually_mOf_le_choose hc0, eventually_qOf_pos hκ0] with n hm hq
    exact isProbabilityMeasure_greedyMeasure hm hq
  refine tendsto_prob_one_of_eventually_subset hprob
    (greedy_finalMatchingSize_whp hc0 hκ0 hη) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn ω hω
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have habs := abs_lt.mp (Set.mem_ofPred_eq.mp hω)
  have h1 : lo < (finalMatchingSize ω : ℝ) / (n : ℝ) := by
    have : η ≤ greedyTau0 c κ - lo := min_le_left _ _
    linarith
  have h2 : (finalMatchingSize ω : ℝ) / (n : ℝ) < hi := by
    have : η ≤ hi - greedyTau0 c κ := min_le_right _ _
    linarith
  exact ⟨(lt_div_iff₀ hn_pos).mp h1, (div_lt_iff₀ hn_pos).mp h2⟩

/-- **Disproof of the literal denominator in Theorem 1(d)** (`main.tex:256`): for every `c > 0`,
the literal printed denominator `2 * c + 1 + ε_κ` in Theorem 1(d) converges as `κ → ∞` to
`(1 / 2) * (1 - 1 / (2 * c + 1))`, which strictly exceeds the true limit
`(1 / 2) * (1 - 1 / (c + 1))` of `greedyTau0 c κ`. Hence the literal w.h.p. asymptotic formula
with `2 * c + 1 + ε_κ` is false for every `c > 0`. -/
theorem theorem1_d_literal_false {c : ℝ} (hc : 0 < c) :
    ¬ (∃ C ≥ (0 : ℝ), ∃ κ₀ ≥ (1 : ℝ), ∀ κ ≥ κ₀, ∃ rem : ℝ,
      |rem| ≤ C * (c / κ ^ 2) ∧
      let εκ := Real.log (c + 1) / (2 * κ - 1) - c / (2 * κ) + rem
      ∀ η > 0, Tendsto
        (fun n ↦ (greedyMeasure n (mOf c n) (qOf κ n)).real
          {ω | |(finalMatchingSize ω : ℝ) /
            ((1 / 2) * (1 - 1 / (2 * c + 1 + εκ)) * (n : ℝ)) - 1| < η})
        atTop (nhds 1)) := by
  rintro ⟨C, hC, κ₀, hκ₀, hclaim⟩
  set L₁ : ℝ := (1 - 1 / (c + 1)) / 2
  set L₂ : ℝ := (1 - 1 / (2 * c + 1)) / 2
  have hL₁_lt_L₂ : L₁ < L₂ := by
    dsimp [L₁, L₂]
    have hlt : 1 / (2 * c + 1) < 1 / (c + 1) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  set gap : ℝ := (L₂ - L₁) / 4
  have hgap : 0 < gap := by dsimp [gap]; linarith
  have h1 : Tendsto (fun κ : ℝ ↦ Real.log (c + 1) / (2 * κ - 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun κ : ℝ ↦ c / (2 * κ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h3 : Tendsto (fun κ : ℝ ↦ C * (c / κ ^ 2)) atTop (nhds 0) := by
    have hsq : Tendsto (fun κ : ℝ ↦ κ ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    simpa using (tendsto_const_nhds (x := C)).mul (tendsto_const_nhds.div_atTop hsq)
  have hsum_err : Tendsto
      (fun κ : ℝ ↦ |Real.log (c + 1) / (2 * κ - 1)| + |c / (2 * κ)| + C * (c / κ ^ 2))
      atTop (nhds 0) := by
    simpa using ((h1.abs.add h2.abs).add h3)
  have htau_ev : ∀ᶠ κ : ℝ in atTop, greedyTau0 c κ < L₁ + gap :=
    (tendsto_greedyTau0_atTop hc).eventually (gt_mem_nhds (by dsimp [L₁]; linarith))
  have herr_ev : ∀ᶠ κ : ℝ in atTop,
      |Real.log (c + 1) / (2 * κ - 1)| + |c / (2 * κ)| + C * (c / κ ^ 2) <
        min (c / 2) (gap * (2 * c + 1) ^ 2) := by
    have hpos : 0 < min (c / 2) (gap * (2 * c + 1) ^ 2) := lt_min (by linarith) (by positivity)
    exact hsum_err.eventually (gt_mem_nhds hpos)
  obtain ⟨κ, hκ_ge, hκ_tau, hκ_err⟩ :=
    ((eventually_ge_atTop κ₀).and (htau_ev.and herr_ev)).exists
  have hκ_pos : 0 < κ := by linarith
  obtain ⟨rem, hrem, hwhp⟩ := hclaim κ hκ_ge
  set εκ : ℝ := Real.log (c + 1) / (2 * κ - 1) - c / (2 * κ) + rem
  have hεκ_abs : |εκ| < min (c / 2) (gap * (2 * c + 1) ^ 2) := by
    have htri1 := abs_add_le (Real.log (c + 1) / (2 * κ - 1) - c / (2 * κ)) rem
    have htri2 := abs_sub (Real.log (c + 1) / (2 * κ - 1)) (c / (2 * κ))
    linarith
  have hεκ_le1 : |εκ| < c / 2 := lt_of_lt_of_le hεκ_abs (min_le_left _ _)
  have hεκ_le2 : |εκ| < gap * (2 * c + 1) ^ 2 := lt_of_lt_of_le hεκ_abs (min_le_right _ _)
  have hden_pos : (2 * c + 1) / 2 < 2 * c + 1 + εκ := by
    linarith [(abs_lt.mp hεκ_le1).1]
  have hden_gt0 : 0 < 2 * c + 1 + εκ := by linarith
  set Lκ : ℝ := (1 / 2) * (1 - 1 / (2 * c + 1 + εκ))
  have hLκ_gt : L₂ - gap < Lκ := by
    have hdiff : L₂ - Lκ = -εκ / (2 * (2 * c + 1) * (2 * c + 1 + εκ)) := by
      dsimp [L₂, Lκ]
      field_simp [show (2 * c + 1 : ℝ) ≠ 0 by linarith, hden_gt0.ne']
      ring
    have habs_diff : |L₂ - Lκ| < gap := by
      rw [hdiff, abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * (2 * c + 1) * (2 * c + 1 + εκ)),
        div_lt_iff₀ (by positivity)]
      have hprod : (2 * c + 1) ^ 2 < 2 * (2 * c + 1) * (2 * c + 1 + εκ) := by nlinarith
      nlinarith
    linarith [(abs_lt.mp habs_diff).2]
  have hLκ_pos : 0 < Lκ := by
    have hL₁_pos : 0 < L₁ := by
      dsimp [L₁]
      have : 1 / (c + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    dsimp [gap] at hLκ_gt
    linarith
  set η₁ : ℝ := gap
  set η₂ : ℝ := gap / Lκ
  have hη₂ : 0 < η₂ := div_pos hgap hLκ_pos
  have hA := greedy_finalMatchingSize_whp hc hκ_pos hgap
  have hB := hwhp η₂ hη₂
  have hdisj : ∀ᶠ n : ℕ in atTop,
      Disjoint
        {ω : AlgRun n (qOf κ n) | |(finalMatchingSize ω : ℝ) / (n : ℝ) - greedyTau0 c κ| < η₁}
        {ω : AlgRun n (qOf κ n) | |(finalMatchingSize ω : ℝ) / (Lκ * (n : ℝ)) - 1| < η₂} := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    rw [Set.disjoint_left]
    intro ω hωA hωB
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hA_hi : (finalMatchingSize ω : ℝ) / (n : ℝ) < greedyTau0 c κ + gap := by
      have h := (abs_lt.mp (Set.mem_ofPred_eq.mp hωA)).2
      dsimp [η₁] at h
      linarith
    have hB_lo : 1 - gap / Lκ < (finalMatchingSize ω : ℝ) / (Lκ * (n : ℝ)) := by
      have h := (abs_lt.mp (Set.mem_ofPred_eq.mp hωB)).1
      dsimp [η₂] at h
      linarith
    have hB_eq : (finalMatchingSize ω : ℝ) / (Lκ * (n : ℝ)) =
        ((finalMatchingSize ω : ℝ) / (n : ℝ)) / Lκ := by
      field_simp [hLκ_pos.ne', hn_pos.ne']
    rw [hB_eq, lt_div_iff₀ hLκ_pos] at hB_lo
    have hB_lo' : Lκ - gap < (finalMatchingSize ω : ℝ) / (n : ℝ) := by
      have : (1 - gap / Lκ) * Lκ = Lκ - gap := by field_simp [hLκ_pos.ne']
      linarith
    have hgap_def : gap = (L₂ - L₁) / 4 := rfl
    have hη₁_def : η₁ = gap := rfl
    linarith [hL₁_lt_L₂, hκ_tau, hLκ_gt, hA_hi, hB_lo', hgap_def, hη₁_def]
  have hprob : ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (greedyMeasure n (mOf c n) (qOf κ n)) := by
    filter_upwards [eventually_mOf_le_choose hc, eventually_qOf_pos hκ_pos] with n hm hq
    exact isProbabilityMeasure_greedyMeasure hm hq
  have hsum_le : ∀ᶠ n : ℕ in atTop,
      (greedyMeasure n (mOf c n) (qOf κ n)).real
          {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - greedyTau0 c κ| < η₁} +
        (greedyMeasure n (mOf c n) (qOf κ n)).real
          {ω | |(finalMatchingSize ω : ℝ) / (Lκ * (n : ℝ)) - 1| < η₂} ≤ 1 := by
    filter_upwards [hprob, hdisj] with n _ hd
    have hunion :
        (greedyMeasure n (mOf c n) (qOf κ n)).real
          ({ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - greedyTau0 c κ| < η₁} ∪
           {ω | |(finalMatchingSize ω : ℝ) / (Lκ * (n : ℝ)) - 1| < η₂}) =
        (greedyMeasure n (mOf c n) (qOf κ n)).real
          {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - greedyTau0 c κ| < η₁} +
        (greedyMeasure n (mOf c n) (qOf κ n)).real
          {ω | |(finalMatchingSize ω : ℝ) / (Lκ * (n : ℝ)) - 1| < η₂} :=
      measureReal_union hd (MeasurableSet.of_discrete)
    rw [← hunion]
    exact measureReal_le_one
  have hsum_tend : Tendsto
      (fun n ↦
        (greedyMeasure n (mOf c n) (qOf κ n)).real
          {ω | |(finalMatchingSize ω : ℝ) / (n : ℝ) - greedyTau0 c κ| < η₁} +
        (greedyMeasure n (mOf c n) (qOf κ n)).real
          {ω | |(finalMatchingSize ω : ℝ) / (Lκ * (n : ℝ)) - 1| < η₂})
      atTop (nhds (1 + 1)) := hA.add hB
  have hle : (1 : ℝ) + 1 ≤ 1 := le_of_tendsto hsum_tend hsum_le
  linarith

/-- **Sharp repair of Theorem 1(d)** (`main.tex:256, 508`): for all `c > 0` and `κ ≥ 1`, with
denominator `c + 1 + ε_κ` (matching Lemma 5), the error term `r` satisfies
`|r| ≤ c / κ ^ 2` and w.h.p.
`μ ~ (1 / 2) * (1 - 1 / (c + 1 + ε_κ)) * n`. -/
theorem theorem1_d_repaired {c κ : ℝ} (hc : 0 < c) (hκ : 1 ≤ κ) :
    let r := 1 / (1 - 2 * greedyTau0 c κ) -
      (c + 1 - c / (2 * κ) + Real.log (c + 1) / (2 * κ - 1))
    let εκ := Real.log (c + 1) / (2 * κ - 1) - c / (2 * κ) + r
    |r| ≤ c / κ ^ 2 ∧
    ∀ η > 0, Tendsto
      (fun n ↦ (greedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) /
          ((1 / 2) * (1 - 1 / (c + 1 + εκ)) * (n : ℝ)) - 1| < η})
      atTop (nhds 1) := by
  have hκ0 : 0 < κ := by linarith
  have ⟨_, hr_le⟩ := lemma_k_large_all hc hκ
  dsimp only
  refine ⟨hr_le, fun η hη ↦ ?_⟩
  have hsum : c + 1 + (Real.log (c + 1) / (2 * κ - 1) - c / (2 * κ) +
      (1 / (1 - 2 * greedyTau0 c κ) -
        (c + 1 - c / (2 * κ) + Real.log (c + 1) / (2 * κ - 1)))) =
      1 / (1 - 2 * greedyTau0 c κ) := by ring
  have hτ : (1 / 2) * (1 - 1 / (c + 1 + (Real.log (c + 1) / (2 * κ - 1) - c / (2 * κ) +
      (1 / (1 - 2 * greedyTau0 c κ) -
        (c + 1 - c / (2 * κ) + Real.log (c + 1) / (2 * κ - 1)))))) = greedyTau0 c κ := by
    rw [hsum, one_div_one_div]
    ring
  simpa only [hτ] using greedy_finalMatchingSize_ratio_whp hc hκ0 hη

/-- Large-`κ` uncolored limit of the GREEDY rainbow matching fraction (`main.tex:228, 453`):
as `κ → ∞`, `greedyTau0 c κ → c / (2 * (c + 1))`. -/
theorem theorem1_d_uncolored_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (fun κ ↦ greedyTau0 c κ) atTop (nhds (c / (2 * (c + 1)))) := by
  have heq : (1 - 1 / (c + 1)) / 2 = c / (2 * (c + 1)) := by
    field_simp [show (c + 1 : ℝ) ≠ 0 by linarith]
    ring
  simpa only [heq] using tendsto_greedyTau0_atTop hc

/-! ### Theorem 2: MODIFIED GREEDY (`main.tex:279-294`) -/

/-- **Theorem 2(a)** (`main.tex:283-288`): for all `c > 0` and `κ > 0`, `modGreedyN c κ` solves
the Volterra integral equation (Equation (24)) uniquely on `[0, modGreedyTau0 c κ]` with unique
root `τ₀ = modGreedyTau0 c κ ∈ [0, 1]`, and the MODIFIED GREEDY matching size `μ` satisfies
`μ ~ (1 - τ₀) * n` w.h.p. -/
theorem theorem2_a {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    (∃! τ₀ : ℝ, 0 ≤ τ₀ ∧ τ₀ ≤ 1 ∧ modGreedyN c κ τ₀ = 0) ∧
    (∀ τ ∈ Set.Icc 0 (modGreedyTau0 c κ),
      modGreedyN c κ τ = 1 - 2 * τ +
        ∫ σ in (0 : ℝ)..τ,
          Real.exp (-(c / κ) * modGreedyN c κ σ * (modGreedyN c κ σ + σ + κ - 1))) ∧
    (∀ {τ₁ : ℝ} {N₁ : ℝ → ℝ}, 0 ≤ τ₁ → ContinuousOn N₁ (Set.Icc 0 τ₁) →
      (∀ τ ∈ Set.Icc 0 τ₁, N₁ τ = 1 - 2 * τ +
        ∫ σ in (0 : ℝ)..τ, Real.exp (-(c / κ) * N₁ σ * (N₁ σ + σ + κ - 1))) →
      N₁ τ₁ = 0 → (∀ τ ∈ Set.Ico 0 τ₁, 0 < N₁ τ) →
      τ₁ = modGreedyTau0 c κ ∧ ∀ τ ∈ Set.Icc 0 τ₁, N₁ τ = modGreedyN c κ τ) ∧
    (∀ η > 0, Tendsto
      (fun n ↦ (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | |(finalMatchingSize ω : ℝ) /
          ((1 - modGreedyTau0 c κ) * (n : ℝ)) - 1| < η})
      atTop (nhds 1)) := by
  have hmem := modGreedyTau0_mem hc hκ
  have huniq := exists_unique_modGreedyTau0 hc hκ
  refine ⟨⟨modGreedyTau0 c κ, ⟨by linarith, hmem.2.le, modGreedyN_tau0 hc hκ⟩, ?_⟩,
    fun τ hτ ↦ modGreedyN_integral_eq hc hκ hτ.1 hτ.2,
    fun hτ₁ hcont heq hzero hpos ↦ modGreedyN_unique hc hκ hτ₁ hcont heq hzero hpos,
    fun η hη ↦ modGreedy_finalMatchingSize_ratio_whp hc hκ hη⟩
  rintro τ' ⟨h0, h1, hN'⟩
  have h1' := huniq.unique ⟨⟨h0, h1⟩, hN'⟩
    ⟨⟨by linarith, hmem.2.le⟩, modGreedyN_tau0 hc hκ⟩
  exact h1'

/-- Strengthened **Theorem 2(b)** (`main.tex:289-292`): for all `c > 0` and all `κ > 0`, w.h.p.
the MODIFIED GREEDY matching size satisfies the literal upper bound
`μ ≤ ((c - 1 + exp (-c)) / (2 * c - 1 + exp (-c))) * n` with no `+ o(n)` slack. -/
theorem theorem2_b_pos {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    Tendsto
      (fun n ↦ (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | (finalMatchingSize ω : ℝ) ≤
          ((c - 1 + Real.exp (-c)) / (2 * c - 1 + Real.exp (-c))) * (n : ℝ)})
      atTop (nhds 1) := by
  set B : ℝ := (c - 1 + Real.exp (-c)) / (2 * c - 1 + Real.exp (-c))
  have hlt : 1 - modGreedyTau0 c κ < B := one_sub_modGreedyTau0_lt hc hκ
  set η : ℝ := B - (1 - modGreedyTau0 c κ)
  have hη : 0 < η := sub_pos.mpr hlt
  have hprob : ∀ᶠ n : ℕ in atTop,
      IsProbabilityMeasure (modGreedyMeasure n (mOf c n) (qOf κ n)) := by
    filter_upwards [eventually_mOf_le_choose hc, eventually_qOf_pos hκ] with n hm hq
    exact isProbabilityMeasure_modGreedyMeasure hm hq
  refine tendsto_prob_one_of_eventually_subset hprob
    (modGreedy_finalMatchingSize_whp hc hκ hη) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn ω hω
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hhi : (finalMatchingSize ω : ℝ) / (n : ℝ) < B := by
    have := (abs_lt.mp (Set.mem_ofPred_eq.mp hω)).2
    linarith
  exact ((div_lt_iff₀ hn_pos).mp hhi).le

/-- **Theorem 2(b)** (`main.tex:289-292`): if `κ ≥ 1 / 2`, then w.h.p. the MODIFIED GREEDY
matching size satisfies `μ ≤ ((c - 1 + exp (-c)) / (2 * c - 1 + exp (-c))) * n`. -/
theorem theorem2_b {c κ : ℝ} (hc : 0 < c) (hκ : 1 / 2 ≤ κ) :
    Tendsto
      (fun n ↦ (modGreedyMeasure n (mOf c n) (qOf κ n)).real
        {ω | (finalMatchingSize ω : ℝ) ≤
          ((c - 1 + Real.exp (-c)) / (2 * c - 1 + Real.exp (-c))) * (n : ℝ)})
      atTop (nhds 1) :=
  theorem2_b_pos hc (by linarith)

/-! ### Joint Standing-Hypothesis Non-Vacuity Witness -/

/-- Joint non-vacuity witness showing that the random-graph parameters, probability measures,
graph marginals (`SimpleGraph.uniformRandom`), and ODE targets of Theorems 1 and 2 are jointly
inhabited on concrete non-degenerate values (`n = 100`, `c = 6`, `κ = 1 / 2`). -/
theorem exists_joint_paper_witness :
    ∃ (n : ℕ) (c κ : ℝ),
      0 < n ∧ 5 < c ∧ 1 / 2 ≤ κ ∧
      mOf c n ≤ n.choose 2 ∧ 0 < qOf κ n ∧
      IsProbabilityMeasure (greedyMeasure n (mOf c n) (qOf κ n)) ∧
      IsProbabilityMeasure (modGreedyMeasure n (mOf c n) (qOf κ n)) ∧
      (greedyMeasure n (mOf c n) (qOf κ n)).map Prod.fst =
        SimpleGraph.uniformRandom (Fin n) (mOf c n) ∧
      (modGreedyMeasure n (mOf c n) (qOf κ n)).map Prod.fst =
        SimpleGraph.uniformRandom (Fin n) (mOf c n) ∧
      0 < greedyTau0 c κ ∧ 0 < 1 - modGreedyTau0 c κ := by
  refine ⟨100, 6, 1 / 2, by decide, by norm_num, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : mOf 6 100 = 300 := by
      rw [mOf_def]
      norm_num
    rw [hm]
    decide
  · have hq : qOf (1 / 2) 100 = 50 := by
      rw [qOf_def]
      norm_num
    rw [hq]
    decide
  · refine isProbabilityMeasure_greedyMeasure ?_ ?_
    · rw [mOf_def]; norm_num; decide
    · rw [qOf_def]; norm_num
  · refine isProbabilityMeasure_modGreedyMeasure ?_ ?_
    · rw [mOf_def]; norm_num; decide
    · rw [qOf_def]; norm_num
  · exact greedyMeasure_map_graph (by rw [qOf_def]; norm_num)
  · exact modGreedyMeasure_map_graph (by rw [qOf_def]; norm_num)
  · exact greedyTau0_pos (by norm_num) (by norm_num)
  · linarith [(modGreedyTau0_mem (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 1 / 2)).2]

end Papers.arxiv_2307_00657
