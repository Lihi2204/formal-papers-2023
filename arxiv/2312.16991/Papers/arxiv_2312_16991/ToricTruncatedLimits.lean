module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.ToricGKSMonotonicity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Truncated Replica RBIM Limit and SI Eq. (S98) Counterexamples

Formalizes the zero-temperature RBIM limit `β → +∞` of the truncated `n → ∞` replica Rényi
AQEC relative entropy (`tendsto_toricTruncatedRenyiRelEnt_atTop_rbim`) and constructs explicit
mean-value-theorem counterexamples (`counterexample_si_eq_S98_h`,
`counterexample_si_eq_S98_beta`) refuting the sign-flipped monotonicity direction of SI Eq. (S98)
wrt `h` and `β`. All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Supplemental
Information Sec. SIII, Eq. (S98) and its RBIM boundary behavior.
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Truncated Replica `β → +∞` Limit and SI Eq. (S98) Counterexamples -/

private lemma toricTruncatedMatchExpect_zero_eq (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) :
    toricTruncatedMatchExpect L R 0 h =
      toricReplicaExpect L R 0 h (toricLogicalMatchFactor L R) := by
  classical
  have hL0 : L ^ 2 ≠ 0 := pow_ne_zero 2 (NeZero.ne L)
  have hH : ∀ η : Fin R → ToricConfig L,
      ProbabilityTheory.multiBodyIsingWeight (toricTruncatedCoupling L R 0 h)
          (toricReplicaSpinEquiv L R η) =
        Real.exp (-toricReplicaH L R 0 h η) := fun η ↦ by
    rw [ProbabilityTheory.multiBodyIsingWeight_def, multiBodyIsingHamiltonian_toricTruncated,
      toricReplicaH_def]
    simp [Real.tanh_zero, zero_pow hL0]
  rw [toricTruncatedMatchExpect_def, ProbabilityTheory.multiBodyIsingExpect_eq_sum,
    ProbabilityTheory.multiBodyIsingPartition_eq_sum, toricReplicaExpect_def, toricReplicaZ_def]
  rw [← Equiv.sum_comp (toricReplicaSpinEquiv L R), ← Equiv.sum_comp (toricReplicaSpinEquiv L R)]
  simp_rw [hH, toricTruncatedMatchObs_def, Equiv.symm_apply_apply]

/-- Counterexample refuting SI Eq. (S98) wrt `h`: at `L = 2, R = 2, β = 0`, `S(0, 1) < S(0, 0)`,
so MVT produces `h₀ ∈ (0, 1)` with strictly negative `h`-derivative. -/
theorem counterexample_si_eq_S98_h :
    ∃ h₀ ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun h' : ℝ ↦
        toricTruncatedRenyiRelEntJH 2 2 ((1 / 2 : ℝ) * Real.log (Real.cosh 0)) h') h₀ < 0 := by
  let Φ : ℝ → ℝ := fun h' ↦
    toricTruncatedRenyiRelEntJH 2 2 ((1 / 2 : ℝ) * Real.log (Real.cosh 0)) h'
  have hΦ_def : Φ = fun h' : ℝ ↦ (1 - (2 : ℝ))⁻¹ *
      Real.log (toricTruncatedMatchExpect 2 2 ((1 / 2 : ℝ) * Real.log (Real.cosh 0)) h') :=
    funext fun h' ↦ toricTruncatedRenyiRelEntJH_def 2 2 _ h'
  have hdiff : ∀ h' : ℝ,
      HasDerivAt Φ ((1 - (2 : ℝ))⁻¹ *
        ((∑ α : Fin 2, ∑ e : ToricEdge 2,
          ProbabilityTheory.multiBodyIsingCov
            (toricTruncatedCoupling 2 2 ((1 / 2 : ℝ) * Real.log (Real.cosh 0)) h')
            (toricTruncatedMatchObs 2 2) (ProbabilityTheory.isingSpinProd {(α, e)})) /
          toricTruncatedMatchExpect 2 2 ((1 / 2 : ℝ) * Real.log (Real.cosh 0)) h')) h' := by
    intro h'
    rw [hΦ_def]
    exact ((hasDerivAt_toricTruncated_matchExpect_h 2 2 _ h').log
      (toricTruncatedMatchExpect_pos 2 2 _ h').ne').const_mul _
  have hcont : ContinuousOn Φ (Set.Icc 0 1) := fun h' _ ↦
    (hdiff h').continuousAt.continuousWithinAt
  obtain ⟨h₀, hh₀, hslope⟩ := exists_hasDerivAt_eq_slope Φ _ zero_lt_one hcont fun x _ ↦ hdiff x
  have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  have h0_val : Φ 0 = 2 * Real.log 2 := by
    have hE0 : toricTruncatedMatchExpect 2 2 0 0 = 1 / 4 := by
      rw [toricTruncatedMatchExpect_zero_eq, toricReplicaExpect_zero_toricLogicalMatchFactor,
        Real.tanh_zero]
      norm_num
    simp only [Φ, Real.cosh_zero, Real.log_one, mul_zero, toricTruncatedRenyiRelEntJH_def, hE0,
      hlog4]
    norm_num
  have h1_lt : Φ 1 < 2 * Real.log 2 := by
    have ht_pos : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
    have hE1_gt : (1 / 4 : ℝ) < toricTruncatedMatchExpect 2 2 0 1 := by
      rw [toricTruncatedMatchExpect_zero_eq, toricReplicaExpect_zero_toricLogicalMatchFactor]
      have hid : (((1 + Real.tanh 1 ^ 2) / 2) ^ 2 + ((1 - Real.tanh 1 ^ 2) / 2) ^ 2) ^ 2 =
          ((1 + Real.tanh 1 ^ 4) / 2) ^ 2 := by ring
      rw [hid]
      have h4 : 0 < Real.tanh 1 ^ 4 := pow_pos ht_pos 4
      nlinarith
    have hlog_gt : Real.log (1 / 4 : ℝ) < Real.log (toricTruncatedMatchExpect 2 2 0 1) :=
      Real.log_lt_log (by norm_num) hE1_gt
    simp only [Φ, Real.cosh_zero, Real.log_one, mul_zero, toricTruncatedRenyiRelEntJH_def]
    linarith [show ((1 - (2 : ℝ))⁻¹ = -1) by norm_num]
  have hneg : (Φ 1 - Φ 0) / (1 - 0) < 0 := by linarith
  refine ⟨h₀, hh₀, ?_⟩
  rw [(hdiff h₀).deriv, hslope]
  exact hneg

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx12 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hle : (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
    have h1 : (1 - x)⁻¹ ≤ 2 * x + 1 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith
    exact h1.trans (Real.add_one_le_exp (2 * x))
  have hlog := Real.log_le_log (inv_pos.mpr hpos) hle
  rwa [Real.log_inv, Real.log_exp] at hlog

private lemma two_le_card_add_card_of_coboundary_eq {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {c₀ c₁ : Finset (ToricEdge L)} (hcb : coboundary c₀ = coboundary c₁)
    (hlc : logicalClass c₀ ≠ logicalClass c₁) :
    2 ≤ c₀.card + c₁.card := by
  let d := symmDiff c₀ c₁
  have hd_cb : coboundary d = ∅ := (coboundary_symmDiff_eq_empty_iff c₀ c₁).mpr hcb
  have hd_lc : logicalClass d ≠ (false, false) :=
    mt (logicalClass_symmDiff_eq_false_iff c₀ c₁).mp hlc
  have hd_ne0 : d ≠ ∅ := by
    intro h0; apply hd_lc; simp [d, h0]
  have hd_ne1 : ∀ e : ToricEdge L, d ≠ {e} := fun e h1 ↦
    coboundary_singleton_ne_empty hL e (h1 ▸ hd_cb)
  have hd_ge2 : 2 ≤ d.card := by
    by_contra hlt
    push Not at hlt
    have hcard : d.card = 0 ∨ d.card = 1 := by omega
    rcases hcard with h0 | h1
    · exact hd_ne0 (Finset.card_eq_zero.mp h0)
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
      exact hd_ne1 e he
  have hsub : d ⊆ c₀ ∪ c₁ := by
    intro e he
    rcases Finset.mem_symmDiff.mp he with ⟨he0, _⟩ | ⟨he1, _⟩
    · exact Finset.mem_union_left _ he0
    · exact Finset.mem_union_right _ he1
  exact hd_ge2.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le c₀ c₁))

private lemma exp_twenty_gt_two_pow_twenty : (2 : ℝ) ^ 20 < Real.exp 20 := by
  have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h20 : Real.exp 20 = Real.exp 1 ^ 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h20]
  exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)

private lemma ground_le_toricRBIMPartition (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) :
    Real.exp (h * (2 * (L ^ 2 : ℝ) * R)) ≤ toricRBIMPartition L R h := by
  rw [toricRBIMPartition_def]
  have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin R → ToricConfig L)))
    (f := fun η ↦ if ∀ α : Fin R, ∀ p : ToricSite L,
        plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
      then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
      else 0)
    (fun η _ ↦ by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl)
    (Finset.mem_univ (fun _ _ ↦ true))
  refine le_trans ?_ hle
  rw [ite_eq_left_iff.mpr fun hn ↦ (hn fun _ _ ↦ rfl).elim]
  simp only [ProbabilityTheory.isingSpin_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, card_toricEdge, nsmul_eq_mul, mul_one]
  push_cast
  ring_nf
  rfl

private lemma rbim_2_2_10_lt_exp_neg_twenty :
    (1 - (2 : ℝ))⁻¹ * Real.log (toricRBIMSameLogicalPartition 2 2 10 /
      toricRBIMPartition 2 2 10) < Real.exp (-20) := by
  have hZ_pos : 0 < toricRBIMPartition 2 2 10 := toricRBIMPartition_pos 2 2 10
  have hZ_ge : Real.exp 160 ≤ toricRBIMPartition 2 2 10 := by
    have h := ground_le_toricRBIMPartition 2 2 10
    norm_num at h
    exact h
  have hdiff_le : toricRBIMPartition 2 2 10 - toricRBIMSameLogicalPartition 2 2 10 ≤
      (2 : ℝ) ^ 16 * Real.exp 120 := by
    rw [toricRBIMPartition_def, toricRBIMSameLogicalPartition_def, ← Finset.sum_sub_distrib]
    have hcard : (Fintype.card (Fin 2 → ToricConfig 2) : ℝ) = (2 : ℝ) ^ 16 := by
      rw [Fintype.card_fun, Fintype.card_fin, card_toricConfig]
      norm_num
    have hterm_le : ∀ η : Fin 2 → ToricConfig 2,
        ((if ∀ α : Fin 2, ∀ p : ToricSite 2, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
          then Real.exp (10 * ∑ α : Fin 2, ∑ e : ToricEdge 2, ProbabilityTheory.isingSpin (η α e))
          else 0) -
        (if ∀ α : Fin 2, ∀ p : ToricSite 2, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
          then Real.exp (10 * ∑ α : Fin 2, ∑ e : ToricEdge 2, ProbabilityTheory.isingSpin (η α e))
          else 0) * toricLogicalMatchFactor 2 2 η) ≤ Real.exp 120 := fun η ↦ by
      by_cases hsy :
          ∀ α : Fin 2, ∀ p : ToricSite 2, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
      · by_cases hlm :
            ∀ α : Fin 2, logicalClass (cOfSpin (η α)) = logicalClass (cOfSpin (η (α + 1)))
        · have h1 : toricLogicalMatchFactor 2 2 η = 1 := by
            rw [toricLogicalMatchFactor_eq_ite]; exact ite_eq_left_iff.mpr fun hn ↦ (hn hlm).elim
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn hsy).elim, h1, mul_one, sub_self]
          exact (Real.exp_pos _).le
        · have h0 : toricLogicalMatchFactor 2 2 η = 0 := by
            rw [toricLogicalMatchFactor_eq_ite]; exact ite_eq_right_iff.mpr fun hy ↦ (hlm hy).elim
          rw [ite_eq_left_iff.mpr fun hn ↦ (hn hsy).elim, h0, mul_zero, sub_zero]
          have hcb : coboundary (cOfSpin (η 0)) = coboundary (cOfSpin (η 1)) :=
            (coboundary_cOfSpin_eq_iff (η 0) (η 1)).mpr (hsy 0)
          have hlc : logicalClass (cOfSpin (η 0)) ≠ logicalClass (cOfSpin (η 1)) := by
            intro heq
            apply hlm
            intro α
            fin_cases α
            · exact heq
            · exact heq.symm
          have hge2 := two_le_card_add_card_of_coboundary_eq (by norm_num : 2 ≤ 2) hcb hlc
          have hexp_eq : 10 * ∑ α : Fin 2, ∑ e : ToricEdge 2,
              ProbabilityTheory.isingSpin (η α e) =
              160 - 20 * (((cOfSpin (η 0)).card : ℝ) + ((cOfSpin (η 1)).card : ℝ)) := by
            rw [Fin.sum_univ_two, sum_isingSpin_eq_sub_card_cOfSpin,
              sum_isingSpin_eq_sub_card_cOfSpin]
            norm_num; ring
          rw [hexp_eq]
          refine Real.exp_le_exp.mpr ?_
          have hge2r : (2 : ℝ) ≤ (cOfSpin (η 0)).card + (cOfSpin (η 1)).card := by
            exact_mod_cast hge2
          linarith
      · rw [ite_eq_right_iff.mpr fun hy ↦ (hsy hy).elim, zero_mul, sub_zero]
        exact (Real.exp_pos _).le
    calc (∑ η : Fin 2 → ToricConfig 2, _) ≤ ∑ _ : Fin 2 → ToricConfig 2, Real.exp 120 :=
          Finset.sum_le_sum fun η _ ↦ hterm_le η
      _ = (2 : ℝ) ^ 16 * Real.exp 120 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  let x := 1 - toricRBIMSameLogicalPartition 2 2 10 / toricRBIMPartition 2 2 10
  have hx0 : 0 ≤ x := by
    dsimp only [x]
    rw [sub_nonneg, div_le_one hZ_pos]
    rw [toricRBIMPartition_def, toricRBIMSameLogicalPartition_def]
    refine Finset.sum_le_sum fun η _ ↦ ?_
    have hm1 : toricLogicalMatchFactor 2 2 η ≤ 1 := by
      rw [toricLogicalMatchFactor_eq_ite]; split_ifs <;> norm_num
    exact mul_le_of_le_one_right (by split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hm1
  have hx_le : x ≤ (2 : ℝ) ^ 16 * Real.exp (-40) := by
    have hx_eq : x = (toricRBIMPartition 2 2 10 - toricRBIMSameLogicalPartition 2 2 10) /
        toricRBIMPartition 2 2 10 := by
      dsimp only [x]; field_simp [hZ_pos.ne']
    rw [hx_eq]
    calc (toricRBIMPartition 2 2 10 - toricRBIMSameLogicalPartition 2 2 10) /
          toricRBIMPartition 2 2 10
        ≤ ((2 : ℝ) ^ 16 * Real.exp 120) / Real.exp 160 :=
          div_le_div₀ (by positivity) hdiff_le (Real.exp_pos _) hZ_ge
      _ = (2 : ℝ) ^ 16 * Real.exp (-40) := by
          rw [mul_div_assoc, ← Real.exp_sub]; norm_num
  have h20 : (2 : ℝ) ^ 20 < Real.exp 20 := exp_twenty_gt_two_pow_twenty
  have h40 : (2 : ℝ) ^ 40 < Real.exp 40 := by
    rw [show (40 : ℝ) = 20 + 20 by norm_num, Real.exp_add, show (2 : ℝ) ^ 40 = 2 ^ 20 * 2 ^ 20
      by ring]
    exact mul_lt_mul' h20.le h20 (by positivity) (by positivity)
  have hx12 : x ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ 16 * Real.exp (-40) ≤ 2 ^ 16 / 2 ^ 40 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h40.le
    exact hx_le.trans (h1.trans (by norm_num))
  have hS_eq : (1 - (2 : ℝ))⁻¹ * Real.log (toricRBIMSameLogicalPartition 2 2 10 /
      toricRBIMPartition 2 2 10) = -Real.log (1 - x) := by
    dsimp only [x]
    have h1x : 1 - (1 - toricRBIMSameLogicalPartition 2 2 10 / toricRBIMPartition 2 2 10) =
        toricRBIMSameLogicalPartition 2 2 10 / toricRBIMPartition 2 2 10 := by ring
    rw [h1x, show (1 - (2 : ℝ))⁻¹ = -1 by norm_num, neg_one_mul]
  rw [hS_eq]
  have hbound : -Real.log (1 - x) ≤ (2 : ℝ) ^ 17 * Real.exp (-40) := by
    calc -Real.log (1 - x) ≤ 2 * x := neg_log_one_sub_le_two_mul hx0 hx12
      _ ≤ 2 * ((2 : ℝ) ^ 16 * Real.exp (-40)) := by linarith
      _ = (2 : ℝ) ^ 17 * Real.exp (-40) := by ring
  have h2_17 : (2 : ℝ) ^ 17 < Real.exp 20 := lt_trans (by norm_num) h20
  have hfinal : (2 : ℝ) ^ 17 * Real.exp (-40) < Real.exp 20 * Real.exp (-40) :=
    mul_lt_mul_of_pos_right h2_17 (Real.exp_pos _)
  have hexp_mul : Real.exp 20 * Real.exp (-40) = Real.exp (-20) := by
    rw [← Real.exp_add]; norm_num
  linarith

private lemma zero_10_gt_exp_neg_twenty :
    Real.exp (-20) < toricTruncatedRenyiRelEntJH 2 2 0 10 := by
  have ht_pos : 0 < Real.tanh 10 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos 10)
  have ht_lt : Real.tanh 10 < 1 := (abs_lt.mp (abs_tanh_lt_one 10)).2
  have hexp20 : (4 : ℝ) < Real.exp 20 := lt_trans (by norm_num) exp_twenty_gt_two_pow_twenty
  have h1t : 1 - Real.tanh 10 = 2 / (Real.exp 20 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_sq : Real.exp 20 = Real.exp 10 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hne1 : Real.exp 10 + Real.exp (-10) ≠ 0 := by positivity
    have hne2 : Real.exp 20 + 1 ≠ 0 := by positivity
    have hne3 : Real.exp 10 ≠ 0 := (Real.exp_pos 10).ne'
    rw [hexp_sq, Real.exp_neg]
    field_simp [hne1, hne2, hne3]
    ring
  have ht_gt_half : (1 / 2 : ℝ) < Real.tanh 10 := by
    have h1t_lt : 1 - Real.tanh 10 < 1 / 2 := by
      rw [h1t, div_lt_iff₀ (by positivity)]
      linarith
    linarith
  let y : ℝ := (1 - Real.tanh 10 ^ 4) / 2
  have hy_eq : y = (1 + Real.tanh 10 + Real.tanh 10 ^ 2 + Real.tanh 10 ^ 3) /
      (Real.exp 20 + 1) := by
    have hfac : 1 - Real.tanh 10 ^ 4 =
        (1 - Real.tanh 10) * (1 + Real.tanh 10 + Real.tanh 10 ^ 2 + Real.tanh 10 ^ 3) := by ring
    dsimp only [y]
    rw [hfac, h1t]
    ring
  have hy_gt : Real.exp (-20) < y := by
    have hpoly : (15 / 8 : ℝ) < 1 + Real.tanh 10 + Real.tanh 10 ^ 2 + Real.tanh 10 ^ 3 := by
      have h2 : (1 / 4 : ℝ) < Real.tanh 10 ^ 2 := by nlinarith
      have h3 : (1 / 8 : ℝ) < Real.tanh 10 ^ 3 := by nlinarith
      linarith
    rw [hy_eq, Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 20) (by positivity)]
    have hmul : Real.exp 20 * (15 / 8 : ℝ) <
        Real.exp 20 * (1 + Real.tanh 10 + Real.tanh 10 ^ 2 + Real.tanh 10 ^ 3) :=
      mul_lt_mul_of_pos_left hpoly (Real.exp_pos _)
    linarith
  have hy_lt1 : y < 1 := by
    dsimp only [y]
    have h4 : 0 < Real.tanh 10 ^ 4 := pow_pos ht_pos 4
    linarith
  have hE_eq : toricTruncatedMatchExpect 2 2 0 10 = (1 - y) ^ 2 := by
    rw [toricTruncatedMatchExpect_zero_eq, toricReplicaExpect_zero_toricLogicalMatchFactor]
    have hid : (((1 + Real.tanh 10 ^ 2) / 2) ^ 2 + ((1 - Real.tanh 10 ^ 2) / 2) ^ 2) ^ 2 =
        (1 - (1 - Real.tanh 10 ^ 4) / 2) ^ 2 := by ring
    exact hid
  have hS_eq : toricTruncatedRenyiRelEntJH 2 2 0 10 = -Real.log ((1 - y) ^ 2) := by
    rw [toricTruncatedRenyiRelEntJH_def, hE_eq]
    norm_num
  have hE_pos : 0 < (1 - y) ^ 2 := pow_pos (sub_pos.mpr hy_lt1) 2
  have hlog : -Real.log ((1 - y) ^ 2) ≥ 1 - (1 - y) ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos hE_pos]
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy_gt
  have hquad : y ≤ 1 - (1 - y) ^ 2 := by nlinarith
  linarith

private lemma tendsto_inv_cosh_atTop_local :
    Filter.Tendsto (fun β : ℝ ↦ (Real.cosh β)⁻¹) Filter.atTop (nhds 0) := by
  have hle : ∀ β : ℝ, (Real.cosh β)⁻¹ ≤ 2 * Real.exp (-β) := fun β ↦ by
    have hge : Real.exp β / 2 ≤ Real.cosh β := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-β)]
    rw [Real.exp_neg]
    calc (Real.cosh β)⁻¹ ≤ (Real.exp β / 2)⁻¹ := inv_anti₀ (by positivity) hge
      _ = 2 * (Real.exp β)⁻¹ := by rw [inv_div, div_eq_mul_inv, mul_comm]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
    (fun β ↦ inv_nonneg.mpr (Real.cosh_pos β).le) hle

private lemma tendsto_sum_finset_real_local {ι α : Type*} (s : Finset ι)
    (l : Filter α) (f : ι → α → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Zero-temperature RBIM limit `β → +∞` of the truncated replica expectation and Rényi relative
entropy. -/
theorem tendsto_toricTruncatedRenyiRelEnt_atTop_rbim (L R : ℕ) [NeZero L] [NeZero R] (h : ℝ) :
    Filter.Tendsto
      (fun β : ℝ ↦ toricTruncatedRenyiRelEntJH L R ((1 / 2 : ℝ) * Real.log (Real.cosh β)) h)
      Filter.atTop
      (nhds ((1 - (R : ℝ))⁻¹ *
        Real.log (toricRBIMSameLogicalPartition L R h / toricRBIMPartition L R h))) := by
  let nf : ℝ → ℝ := fun β ↦ (Real.sqrt (Real.cosh β) ^ (L ^ 2 * R))⁻¹
  have hwt : ∀ β : ℝ, ∀ η : Fin R → ToricConfig L,
      nf β * ProbabilityTheory.multiBodyIsingWeight
          (toricTruncatedCoupling L R ((1 / 2 : ℝ) * Real.log (Real.cosh β)) h)
          (toricReplicaSpinEquiv L R η) =
        Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
          ∏ α : Fin R, (Real.cosh β ^
            (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ := by
    intro β η
    rw [ProbabilityTheory.multiBodyIsingWeight_def, multiBodyIsingHamiltonian_toricTruncated,
      neg_neg, Finset.sum_add_distrib, Real.exp_add, Real.exp_sum, Real.exp_sum]
    have hnf_pos : 0 < Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) :=
      pow_pos (Real.sqrt_pos.mpr (Real.cosh_pos β)) _
    have hexp_h : (∏ α : Fin R, Real.exp (h * ∑ e : ToricEdge L,
        ProbabilityTheory.isingSpin (η α e))) =
        Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) := by
      rw [← Real.exp_sum, Finset.mul_sum]
    have hexp_half : ∀ n : ℕ, Real.exp ((n : ℝ) / 2 * Real.log (Real.cosh β)) =
        Real.sqrt (Real.cosh β) ^ n := fun n ↦ by
      have hsq : Real.exp ((1 / 2 : ℝ) * Real.log (Real.cosh β)) ^ 2 = Real.cosh β := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log (Real.cosh β)) =
          Real.log (Real.cosh β) by push_cast; ring, Real.exp_log (Real.cosh_pos β)]
      have hsqrt : Real.exp ((1 / 2 : ℝ) * Real.log (Real.cosh β)) = Real.sqrt (Real.cosh β) := by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, hsq]
      rw [show (n : ℝ) / 2 * Real.log (Real.cosh β) =
        (n : ℕ) * ((1 / 2 : ℝ) * Real.log (Real.cosh β)) by ring, Real.exp_nat_mul, hsqrt]
    have hexp_b : (∏ α : Fin R, Real.exp ((1 / 2 : ℝ) * Real.log (Real.cosh β) *
        ∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p)) =
        Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * ∏ α : Fin R,
          (Real.cosh β ^
            (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ := by
      have hfac : ∀ α : Fin R, Real.exp ((1 / 2 : ℝ) * Real.log (Real.cosh β) *
          ∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p) =
          Real.sqrt (Real.cosh β) ^ (L ^ 2) *
            (Real.cosh β ^
              (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ := fun α ↦ by
        let d := (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card
        have hd : (∑ p : ToricSite L, plaquetteSpin (η α) p * plaquetteSpin (η (α + 1)) p) =
            (L ^ 2 : ℝ) - 2 * (d : ℝ) := by
          linarith [card_coboundary_symmDiff_cOfSpin (η α) (η (α + 1))]
        rw [hd, show (1 / 2 : ℝ) * Real.log (Real.cosh β) * ((L ^ 2 : ℝ) - 2 * (d : ℝ)) =
          ((L ^ 2 : ℕ) : ℝ) / 2 * Real.log (Real.cosh β) - (d : ℕ) * Real.log (Real.cosh β) by
            push_cast; ring,
          Real.exp_sub, div_eq_mul_inv, hexp_half, Real.exp_nat_mul, Real.exp_log (Real.cosh_pos β)]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul]
    rw [hexp_h, hexp_b]
    calc nf β * (Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L,
            ProbabilityTheory.isingSpin (η α e)) *
          (Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) * ∏ α : Fin R,
            (Real.cosh β ^
              (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹))
        = (nf β * Real.sqrt (Real.cosh β) ^ (L ^ 2 * R)) *
            (Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
              ∏ α : Fin R, (Real.cosh β ^
                (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹) := by
          ring
      _ = Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e)) *
            ∏ α : Fin R, (Real.cosh β ^
              (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹ := by
          rw [show nf β * Real.sqrt (Real.cosh β) ^ (L ^ 2 * R) = 1 from
            inv_mul_cancel₀ hnf_pos.ne', one_mul]
  have hlim_eta : ∀ η : Fin R → ToricConfig L,
      Filter.Tendsto (fun β : ℝ ↦ nf β * ProbabilityTheory.multiBodyIsingWeight
          (toricTruncatedCoupling L R ((1 / 2 : ℝ) * Real.log (Real.cosh β)) h)
          (toricReplicaSpinEquiv L R η)) Filter.atTop
        (nhds (if ∀ α : Fin R, ∀ p : ToricSite L,
            plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
          then Real.exp (h * ∑ α : Fin R, ∑ e : ToricEdge L, ProbabilityTheory.isingSpin (η α e))
          else 0)) := fun η ↦ by
    simp_rw [hwt]
    by_cases hsy :
        ∀ α : Fin R, ∀ p : ToricSite L, plaquetteSpin (η α) p = plaquetteSpin (η (α + 1)) p
    · have hc : ∀ α : Fin R,
          (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card = 0 := fun α ↦ by
        rw [(coboundary_symmDiff_eq_empty_iff _ _).mpr
          ((coboundary_cOfSpin_eq_iff (η α) (η (α + 1))).mpr (hsy α)), Finset.card_empty]
      have hpow0 : ∀ β : ℝ, (∏ α : Fin R, (Real.cosh β ^
          (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹) = 1 :=
        fun β ↦ Finset.prod_eq_one fun α _ ↦ by simp [hc α]
      simp_rw [hpow0, mul_one]
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hsy).elim]
      exact tendsto_const_nhds
    · rw [ite_eq_right_iff.mpr (fun hn ↦ (hsy hn).elim)]
      push Not at hsy
      obtain ⟨α₀, p₀, hp₀⟩ := hsy
      have hd_pos : 1 ≤ (coboundary (symmDiff (cOfSpin (η α₀)) (cOfSpin (η (α₀ + 1))))).card := by
        rw [Nat.succ_le_iff, Finset.card_pos, Finset.nonempty_iff_ne_empty, ne_eq,
          coboundary_symmDiff_eq_empty_iff, coboundary_cOfSpin_eq_iff]
        exact fun hall ↦ hp₀ (hall p₀)
      have hprod_tend : Filter.Tendsto (fun β : ℝ ↦
          ∏ α : Fin R, (Real.cosh β ^
            (coboundary (symmDiff (cOfSpin (η α)) (cOfSpin (η (α + 1))))).card)⁻¹)
          Filter.atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_inv_cosh_atTop_local (fun β ↦ Finset.prod_nonneg fun α _ ↦ by
            positivity [Real.cosh_pos β]) fun β ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α₀)]
        refine (mul_le_of_le_one_right (by positivity [Real.cosh_pos β])
          (Finset.prod_le_one₀ (fun α _ ↦ by positivity [Real.cosh_pos β])
            (fun α _ ↦ inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh β))))).trans ?_
        exact inv_anti₀ (Real.cosh_pos β) (by
          simpa using pow_le_pow_right₀ (Real.one_le_cosh β) hd_pos)
      simpa using hprod_tend.const_mul _
  have hden : Filter.Tendsto (fun β : ℝ ↦ ∑ η : Fin R → ToricConfig L,
      nf β * ProbabilityTheory.multiBodyIsingWeight
        (toricTruncatedCoupling L R ((1 / 2 : ℝ) * Real.log (Real.cosh β)) h)
        (toricReplicaSpinEquiv L R η))
      Filter.atTop (nhds (toricRBIMPartition L R h)) := by
    rw [toricRBIMPartition_def]
    exact tendsto_sum_finset_real_local _ _ _ _ fun η _ ↦ hlim_eta η
  have hnum : Filter.Tendsto (fun β : ℝ ↦ ∑ η : Fin R → ToricConfig L,
      nf β * ProbabilityTheory.multiBodyIsingWeight
        (toricTruncatedCoupling L R ((1 / 2 : ℝ) * Real.log (Real.cosh β)) h)
        (toricReplicaSpinEquiv L R η) * toricLogicalMatchFactor L R η)
      Filter.atTop (nhds (toricRBIMSameLogicalPartition L R h)) := by
    rw [toricRBIMSameLogicalPartition_def]
    exact tendsto_sum_finset_real_local _ _ _ _ fun η _ ↦ (hlim_eta η).mul_const _
  have hlog := (((hnum.div hden (toricRBIMPartition_pos L R h).ne').log
    (div_pos (toricRBIMSameLogicalPartition_pos L R h)
      (toricRBIMPartition_pos L R h)).ne').const_mul (1 - (R : ℝ))⁻¹)
  refine hlog.congr fun β ↦ ?_
  have hnf_pos : 0 < nf β := inv_pos.mpr (pow_pos (Real.sqrt_pos.mpr (Real.cosh_pos β)) _)
  rw [toricTruncatedRenyiRelEntJH_def, toricTruncatedMatchExpect_def,
    ProbabilityTheory.multiBodyIsingExpect_eq_sum,
    ProbabilityTheory.multiBodyIsingPartition_eq_sum]
  rw [← Equiv.sum_comp (toricReplicaSpinEquiv L R), ← Equiv.sum_comp (toricReplicaSpinEquiv L R)]
  simp_rw [toricTruncatedMatchObs_def, Equiv.symm_apply_apply]
  congr 2
  simp_rw [Pi.div_apply, mul_assoc, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hnf_pos.ne']

/-- Counterexample refuting SI Eq. (S98) wrt `β`: at `L = 2, R = 2, h = 10`
(`p = 1 / (1 + exp 20)`), `S_RBIM < exp(-20) < S(0, 10)`, so there exist `β₁ > 0` and
`β₀ ∈ (0, β₁)` with strictly negative `β`-derivative. -/
theorem counterexample_si_eq_S98_beta :
    ∃ β₁ : ℝ, 0 < β₁ ∧ ∃ β₀ ∈ Set.Ioo (0 : ℝ) β₁,
      deriv (fun β' : ℝ ↦
        toricTruncatedRenyiRelEnt 2 2 ((1 / 2 : ℝ) * Real.log (Real.cosh β'))
          ((1 + Real.exp 20)⁻¹)) β₀ < 0 := by
  let Φ : ℝ → ℝ := fun β' ↦
    toricTruncatedRenyiRelEnt 2 2 ((1 / 2 : ℝ) * Real.log (Real.cosh β')) ((1 + Real.exp 20)⁻¹)
  have hfield : toricReplicaField ((1 + Real.exp 20)⁻¹) = 10 := by
    simpa [show (2 : ℝ) * 10 = 20 by norm_num] using toricReplicaField_inv_one_add_exp 10
  have hΦ_eq : Φ = fun β' : ℝ ↦ (1 - (2 : ℝ))⁻¹ *
      Real.log (toricTruncatedMatchExpect 2 2 ((1 / 2 : ℝ) * Real.log (Real.cosh β')) 10) := by
    ext β'
    dsimp only [Φ]
    rw [toricTruncatedRenyiRelEnt_def, hfield, ← toricTruncatedMatchExpect_def]
    norm_num
  have h0_eq : Φ 0 = toricTruncatedRenyiRelEntJH 2 2 0 10 := by
    rw [hΦ_eq]
    dsimp only
    rw [Real.cosh_zero, Real.log_one, mul_zero, toricTruncatedRenyiRelEntJH_def]
    norm_num
  have hlt : (1 - (2 : ℝ))⁻¹ * Real.log (toricRBIMSameLogicalPartition 2 2 10 /
      toricRBIMPartition 2 2 10) < Φ 0 := by
    rw [h0_eq]
    exact lt_trans rbim_2_2_10_lt_exp_neg_twenty zero_10_gt_exp_neg_twenty
  have htend := tendsto_toricTruncatedRenyiRelEnt_atTop_rbim 2 2 10
  have hJH_eq : (fun β : ℝ ↦ toricTruncatedRenyiRelEntJH 2 2
      ((1 / 2 : ℝ) * Real.log (Real.cosh β)) 10) = Φ := by
    ext β'
    rw [hΦ_eq, toricTruncatedRenyiRelEntJH_def]
    norm_num
  rw [hJH_eq] at htend
  have hev := htend.eventually (gt_mem_nhds hlt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨B, hB⟩ := hev
  let β₁ := max B 1
  have hβ₁_pos : 0 < β₁ := lt_of_lt_of_le one_pos (le_max_right B 1)
  have hΦ_lt : Φ β₁ < Φ 0 := hB β₁ (le_max_left B 1)
  have hdiff : ∀ β' : ℝ, DifferentiableAt ℝ Φ β' := fun β' ↦ by
    rw [hΦ_eq]
    have hJ : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.cosh t))
        ((1 / 2 : ℝ) * Real.tanh β') β' := by
      simpa [Real.tanh_eq_sinh_div_cosh] using
        ((Real.hasDerivAt_cosh β').log (Real.cosh_pos β').ne').const_mul (1 / 2 : ℝ)
    have hE := (hasDerivAt_toricTruncated_matchExpect_J 2 2
      ((1 / 2 : ℝ) * Real.log (Real.cosh β')) 10).log
      (toricTruncatedMatchExpect_pos 2 2 _ 10).ne'
    exact (HasDerivAt.comp β'
      (h₂ := fun J' : ℝ ↦ (1 - (2 : ℝ))⁻¹ * Real.log (toricTruncatedMatchExpect 2 2 J' 10))
      (h := fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (Real.cosh t))
      (hE.const_mul (1 - (2 : ℝ))⁻¹) hJ).differentiableAt
  have hcont : ContinuousOn Φ (Set.Icc 0 β₁) := fun x _ ↦
    (hdiff x).continuousAt.continuousWithinAt
  obtain ⟨β₀, hβ₀, hslope⟩ := exists_hasDerivAt_eq_slope Φ (deriv Φ) hβ₁_pos hcont
    fun x _ ↦ (hdiff x).hasDerivAt
  refine ⟨β₁, hβ₁_pos, β₀, hβ₀, ?_⟩
  rw [hslope]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hΦ_lt) (sub_pos.mpr hβ₁_pos)

end Papers.arxiv_2312_16991
