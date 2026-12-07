module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the regularization of
   sequences and associated weight functions", arXiv:2307.07902 (v3),
   https://arxiv.org/abs/2307.07902, DOI: https://doi.org/10.36045/j.bbms.230808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07902.LogConvexMinorant
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Non-Standard Slope Regimes for Log-Convex Minorants

Formalization of the weight-sequence results in Section 4 of Gerhard Schindl, *"On the
regularization of sequences and associated weight functions"* (`arXiv:2307.07902v3`), under
standard Lean axioms.

## Main declarations

* Case 1 (`weightRootLiminf M = 0`, Section 4.1):
  `logConvexMinorant_of_weightRootLiminf_zero`, `associatedFun_of_weightRootLiminf_zero`,
  `traceAssociatedFun_of_weightRootLiminf_zero`, `traceFun_log_of_weightRootLiminf_zero`,
  `logConvexMinorant_eq_iSup_of_weightRootLiminf_zero`.
* Case 2 (`0 < weightRootLiminf M < ⊤`, Section 4.2):
  `monotoneOn_traceAssociatedFun`, `slopeLiminf_log_eq_coe_log_weightRootLiminf`,
  `traceAssociatedFun_lt_top_of_lt_weightRootLiminf`,
  `traceAssociatedFun_eq_top_of_weightRootLiminf_lt`,
  `logConvexMinorant_eq_restrictedAssociatedWeightSeq`,
  `logConvexMinorant_eq_associatedWeightSeq_of_lt_top`,
  `logConvexMinorant_le_zero_mul_weightRootLiminf_pow`,
  `iSup_div_logConvexMinorant_rpow_inv_eq_top`, `not_weightSeqEquiv_logConvexMinorant`.
* Corollary 4.1, bounded contrast, and Proposition 4.2 (Section 4.2):
  `not_exists_logConvex_weightSeqEquiv`, `weightSeqEquiv_const_one_of_weightRootLimsup_lt_top`,
  `weightRootLiminf_logConvexMinorant`, `tendsto_weightQuot_and_rpow_inv_logConvexMinorant`,
  `associatedFun_logConvexMinorant_eq_on_Iio`.
* Exponential almost-affine and linear examples (Example 4.3):
  `expAlmostAffineSeq1`, `weightRootInf_expAlmostAffineSeq1`,
  `weightRootLiminf_expAlmostAffineSeq1`, `logConvexMinorant_expAlmostAffineSeq1`,
  `associatedFun_expAlmostAffineSeq1_of_le`, `associatedFun_expAlmostAffineSeq1_pos_on_Ioc`,
  `tendsto_associatedFun_expAlmostAffineSeq1_nhdsLT`,
  `not_associatedFun_eq_zero_of_le_weightRootLiminf`, `expLinearSeq`,
  `logConvexMinorant_expLinearSeq`.

## Source correspondence

* `arXiv:2307.07902v3`, Section 4.1:
  collapse of `M^{lc}_p` (`p ≥ 1`), blow-up of `ω_M` and `ω̃_M` on `(0, +∞)`, and formal extension.
* `arXiv:2307.07902v3`, Section 4.2: finite positive root limit `0 < M_ι < +∞`, properties
  `(a)`–`(c)`,
  Corollary 4.1, bounded contrast `0 < M_ι < M_σ < +∞`, and Proposition 4.2.
* `arXiv:2307.07902v3`, Example 4.3:
  weight sequences `exp(almostAffineSeq1 c)` and `exp(linearSeq c)`.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 4.1: Case 1 (`M_ι = 0`) -/

private lemma isPosSeq_of_logConvex_of_pos_at {L : ℕ → ℝ} (hL0 : ∀ q : ℕ, 0 ≤ L q)
    (hLlc : IsLogConvexWeightSeq L) {p : ℕ} (hp : 1 ≤ p) (hLp : 0 < L p) :
    IsPosSeq L := by
  have hstep_fwd : ∀ k : ℕ, 0 < L (p + k) := by
    intro k
    induction k with
    | zero => simpa using hLp
    | succ m ih =>
      have hpm : 1 ≤ p + m := by omega
      have hsq : 0 < L (p + m - 1) * L (p + m + 1) :=
        lt_of_lt_of_le (pow_pos ih 2) (isLogConvexWeightSeq_iff.mp hLlc (p + m) hpm)
      have hpos_mul : 0 < L (p + m + 1) := by
        by_contra hle
        push Not at hle
        have hzero : L (p + m + 1) = 0 := le_antisymm hle (hL0 (p + m + 1))
        rw [hzero, mul_zero] at hsq
        exact lt_irrefl 0 hsq
      simpa [add_assoc] using hpos_mul
  have hstep_bwd : ∀ q : ℕ, q ≤ p → 0 < L q := by
    intro q hqp
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hqp
    induction d generalizing q with
    | zero =>
      have hq : q = p := by omega
      subst hq; exact hLp
    | succ k ih =>
      have hq1_le : q + 1 ≤ p := by omega
      have hq1_pos : 0 < L (q + 1) := ih (q + 1) hq1_le (by omega)
      have hq1_ge : 1 ≤ q + 1 := Nat.succ_pos q
      have hsq : 0 < L (q + 1 - 1) * L (q + 1 + 1) :=
        lt_of_lt_of_le (pow_pos hq1_pos 2) (isLogConvexWeightSeq_iff.mp hLlc (q + 1) hq1_ge)
      rw [Nat.add_sub_cancel] at hsq
      by_contra hle
      push Not at hle
      have hzero : L q = 0 := le_antisymm hle (hL0 q)
      rw [hzero, zero_mul] at hsq
      exact lt_irrefl 0 hsq
  refine isPosSeq_iff.mpr fun q ↦ ?_
  by_cases hqp : q ≤ p
  · exact hstep_bwd q hqp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp hqp).le
    exact hstep_fwd k

/-- In the degenerate lower-slope regime (`weightRootLiminf M = 0`), the log-convex minorant of
a positive sequence `M` satisfies `logConvexMinorant M 0 = M 0` and collapses to `0` for all
`p ≥ 1`. -/
theorem logConvexMinorant_of_weightRootLiminf_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : weightRootLiminf M = 0) :
    logConvexMinorant M 0 = M 0 ∧ ∀ p : ℕ, 1 ≤ p → logConvexMinorant M p = 0 := by
  refine ⟨logConvexMinorant_zero_eq hM, fun p hp ↦ ?_⟩
  have hsl : slopeLiminf (Real.log ∘ M) = ⊥ := (slopeLiminf_log_eq_bot_iff hM).mpr hι
  refine le_antisymm ?_ (logConvexMinorant_nonneg hM p)
  rw [logConvexMinorant_apply]
  refine csSup_le ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl,
    isLogConvexWeightSeq_iff.mpr fun _ _ ↦ by simp,
    fun q ↦ (isPosSeq_iff.mp hM q).le, rfl⟩ ?_
  rintro x ⟨L, hL0, hLlc, hLM, rfl⟩
  by_contra hx
  push Not at hx
  have hL_pos : IsPosSeq L := isPosSeq_of_logConvex_of_pos_at hL0 hLlc hp hx
  have hb_conv : IsConvexSeq (Real.log ∘ L) :=
    (isConvexSeq_log_iff_isLogConvexWeightSeq hL_pos).mpr hLlc
  have hb_le : ∀ q : ℕ, (Real.log ∘ L) q ≤ (Real.log ∘ M) q := fun q ↦
    Real.log_le_log (isPosSeq_iff.mp hL_pos q) (hLM q)
  exact (exists_convexSeq_le_iff.mp ⟨Real.log ∘ L, hb_conv, hb_le⟩) hsl

/-- When `IsPosSeq M` and `weightRootLiminf M = 0`, `associatedFun M 0 = 0` and
`associatedFun M s = ⊤` for all `s > 0`. -/
theorem associatedFun_of_weightRootLiminf_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : weightRootLiminf M = 0) :
    associatedFun M 0 = 0 ∧ ∀ s : ℝ, 0 < s → associatedFun M s = ⊤ := by
  refine ⟨associatedFun_zero hM, fun s hs ↦ ?_⟩
  exact associatedFun_eq_top_of_weightRootLiminf_lt hM (hι ▸ bot_lt_top)
    (hι ▸ ENNReal.ofReal_pos.mpr hs)

/-- When `IsPosSeq M` and `weightRootLiminf M = 0`, `traceAssociatedFun M 0 = -Real.log (M 0)`
and `traceAssociatedFun M s = ⊤` for all `s > 0`. -/
theorem traceAssociatedFun_of_weightRootLiminf_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : weightRootLiminf M = 0) :
    traceAssociatedFun M 0 = ((-Real.log (M 0) : ℝ) : EReal) ∧
      ∀ s : ℝ, 0 < s → traceAssociatedFun M s = ⊤ := by
  refine ⟨traceAssociatedFun_zero hM, fun s hs ↦ ?_⟩
  rw [← Real.exp_log hs, ← traceFun_log_eq_traceAssociatedFun hM (Real.log s)]
  exact traceFun_eq_top_of_slopeLiminf_eq_bot ((slopeLiminf_log_eq_bot_iff hM).mpr hι) (Real.log s)

/-- When `IsPosSeq M` and `weightRootLiminf M = 0`, `traceFun (Real.log ∘ M) ⊥ = -Real.log (M 0)`
and `traceFun (Real.log ∘ M) k = ⊤` for every real slope `k`. -/
theorem traceFun_log_of_weightRootLiminf_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : weightRootLiminf M = 0) :
    traceFun (Real.log ∘ M) ⊥ = ((-Real.log (M 0) : ℝ) : EReal) ∧
      ∀ k : ℝ, traceFun (Real.log ∘ M) (k : EReal) = ⊤ :=
  ⟨traceFun_bot (Real.log ∘ M),
    traceFun_eq_top_of_slopeLiminf_eq_bot ((slopeLiminf_log_eq_bot_iff hM).mpr hι)⟩

private lemma exp_eq_top_of_eq_top {x : EReal} (hx : x = ⊤) : EReal.exp x = ⊤ := by
  rw [hx, EReal.exp_top]

/-- Formal extension of the trace and associated-function suprema to `s ≥ 0` recovers
`logConvexMinorant M p` when `weightRootLiminf M = 0`. -/
theorem logConvexMinorant_eq_iSup_of_weightRootLiminf_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : weightRootLiminf M = 0) (p : ℕ) :
    logConvexMinorant M p =
      (⨆ s : {t : ℝ // 0 ≤ t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal ∧
    logConvexMinorant M p =
      M 0 * (⨆ s : {t : ℝ // 0 ≤ t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (associatedFun M s)).toReal := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have htr_top := (traceAssociatedFun_of_weightRootLiminf_zero hM hι).2
  have hass_top := (associatedFun_of_weightRootLiminf_zero hM hι).2
  have htr_sup : (⨆ s : {t : ℝ // 0 ≤ t},
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)) =
      if p = 0 then ENNReal.ofReal (M 0) else 0 := by
    refine le_antisymm (iSup_le fun ⟨s, hs⟩ ↦ ?_) ?_
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rcases p with _ | n
        · simp only [↓reduceIte, pow_zero, ENNReal.ofReal_zero, traceAssociatedFun_zero hM,
            EReal.exp_coe, Real.exp_neg, Real.exp_log hM0]
          rw [ENNReal.ofReal_inv_of_pos hM0, one_div, inv_inv]
        · simp [zero_pow (Nat.succ_ne_zero n)]
      · rw [exp_eq_top_of_eq_top (htr_top s hs_pos), ENNReal.div_top]; exact bot_le
    · split_ifs with hp0
      · subst hp0
        refine le_iSup_of_le ⟨0, le_rfl⟩ ?_
        simp only [pow_zero, ENNReal.ofReal_zero, traceAssociatedFun_zero hM, EReal.exp_coe,
          Real.exp_neg, Real.exp_log hM0]
        rw [ENNReal.ofReal_inv_of_pos hM0, one_div, inv_inv]
      · exact bot_le
  have hass_sup : (⨆ s : {t : ℝ // 0 ≤ t},
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (associatedFun M s)) =
      if p = 0 then 1 else 0 := by
    refine le_antisymm (iSup_le fun ⟨s, hs⟩ ↦ ?_) ?_
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rcases p with _ | n
        · rw [pow_zero, associatedFun_zero hM, EReal.exp_zero, div_one]; simp
        · simp [zero_pow (Nat.succ_ne_zero n)]
      · rw [exp_eq_top_of_eq_top (hass_top s hs_pos), ENNReal.div_top]; exact bot_le
    · split_ifs with hp0
      · subst hp0
        refine le_iSup_of_le ⟨0, le_rfl⟩ ?_
        rw [pow_zero, associatedFun_zero hM, EReal.exp_zero, div_one]
      · exact bot_le
  rcases p with _ | n
  · rw [htr_sup, hass_sup, (logConvexMinorant_of_weightRootLiminf_zero hM hι).1]
    simp [ENNReal.toReal_ofReal hM0.le]
  · rw [htr_sup, hass_sup, (logConvexMinorant_of_weightRootLiminf_zero hM hι).2 (n + 1)
      (Nat.succ_pos n)]
    simp

/-! ### Section 4.2: Case 2 (`0 < M_ι < ∞`), Corollary 4.1, and Proposition 4.2 -/

/-- Monotonicity of `traceAssociatedFun M` on `[0, +∞)`. -/
theorem monotoneOn_traceAssociatedFun (M : ℕ → ℝ) :
    MonotoneOn (traceAssociatedFun M) (Set.Ici 0) := by
  intro t₁ _ t₂ _ ht
  rw [traceAssociatedFun_apply, traceAssociatedFun_apply]
  refine iSup_mono fun p ↦ ENNReal.log_monotone ?_
  exact ENNReal.div_le_div_right
    (pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal ht) p) _

/-- Under `IsPosSeq M` and `0 < weightRootLiminf M < ⊤`, `slopeLiminf (Real.log ∘ M)` equals
`(Real.log (weightRootLiminf M).toReal : EReal)`. -/
theorem slopeLiminf_log_eq_coe_log_weightRootLiminf {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤) :
    slopeLiminf (Real.log ∘ M) = ((Real.log (weightRootLiminf M).toReal : ℝ) : EReal) := by
  have hC_pos : 0 < (weightRootLiminf M).toReal :=
    ENNReal.toReal_pos hι_pos.ne' hι_top.ne
  rw [← ennrealLog_weightRootLiminf hM, ← ENNReal.ofReal_toReal hι_top.ne,
    ENNReal.log_ofReal_of_pos hC_pos, ENNReal.toReal_ofReal hC_pos.le]

/-- Under `IsPosSeq M` and `0 < weightRootLiminf M < ⊤`, both `traceAssociatedFun M s` and
`associatedFun M s` are finite (`< ⊤`) on `[0, (weightRootLiminf M).toReal)`. -/
theorem traceAssociatedFun_lt_top_of_lt_weightRootLiminf {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤) {s : ℝ}
    (hs0 : 0 ≤ s) (hsC : s < (weightRootLiminf M).toReal) :
    traceAssociatedFun M s < ⊤ ∧ associatedFun M s < ⊤ := by
  have htr : traceAssociatedFun M s < ⊤ := by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · rw [traceAssociatedFun_zero hM]; exact EReal.coe_lt_top _
    · have hk : ((Real.log s : ℝ) : EReal) < slopeLiminf (Real.log ∘ M) := by
        rw [slopeLiminf_log_eq_coe_log_weightRootLiminf hM hι_pos hι_top, EReal.coe_lt_coe_iff]
        exact Real.log_lt_log hs_pos hsC
      have h := traceFun_lt_top_of_lt_slopeLiminf hk
      rwa [traceFun_log_eq_traceAssociatedFun hM (Real.log s), Real.exp_log hs_pos] at h
  have hass : associatedFun M s < ⊤ := by
    rw [associatedFun_eq_log_zero_add_traceAssociatedFun hM hs0]
    exact EReal.add_lt_top (EReal.coe_ne_top _) htr.ne
  exact ⟨htr, hass⟩

/-- Under `IsPosSeq M` and `0 < weightRootLiminf M < ⊤`, both `associatedFun M s` and
`traceAssociatedFun M s` equal `⊤` for every `s > (weightRootLiminf M).toReal`, and
`traceFun (Real.log ∘ M) k = ⊤` for every `k > Real.log (weightRootLiminf M).toReal`. -/
theorem traceAssociatedFun_eq_top_of_weightRootLiminf_lt {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤) :
    (∀ s : ℝ, (weightRootLiminf M).toReal < s →
      associatedFun M s = ⊤ ∧ traceAssociatedFun M s = ⊤) ∧
    (∀ k : ℝ, Real.log (weightRootLiminf M).toReal < k →
      traceFun (Real.log ∘ M) (k : EReal) = ⊤) := by
  have hC_pos : 0 < (weightRootLiminf M).toReal := ENNReal.toReal_pos hι_pos.ne' hι_top.ne
  refine ⟨fun s hs ↦ ?_, fun k hk ↦ ?_⟩
  · have hs0 : 0 ≤ s := (hC_pos.trans hs).le
    have hlt : weightRootLiminf M < ENNReal.ofReal s := by
      rw [← ENNReal.ofReal_toReal hι_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (hC_pos.trans hs)).mpr hs
    have hass := associatedFun_eq_top_of_weightRootLiminf_lt hM hι_top hlt
    have htr : traceAssociatedFun M s = ⊤ := by
      have heq := associatedFun_eq_log_zero_add_traceAssociatedFun hM hs0
      rw [hass] at heq
      by_contra hne
      exact absurd heq.symm (EReal.add_lt_top (EReal.coe_ne_top _) hne).ne
    exact ⟨hass, htr⟩
  · refine traceFun_eq_top_of_slopeLiminf_lt ?_
    rw [slopeLiminf_log_eq_coe_log_weightRootLiminf hM hι_pos hι_top, EReal.coe_lt_coe_iff]
    exact hk

/-- Restricted supremum identity: under `0 < weightRootLiminf M < ⊤`, `logConvexMinorant M p`
equals `restrictedAssociatedWeightSeq M (weightRootLiminf M).toReal p` and also the restricted
`traceAssociatedFun` suprema over `(0, C)` and `[0, C)`. -/
theorem logConvexMinorant_eq_restrictedAssociatedWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤) (p : ℕ) :
    logConvexMinorant M p =
      restrictedAssociatedWeightSeq M (weightRootLiminf M).toReal p ∧
    logConvexMinorant M p =
      (⨆ s : {t : ℝ // 0 < t ∧ t < (weightRootLiminf M).toReal},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal ∧
    logConvexMinorant M p =
      (⨆ s : {t : ℝ // 0 ≤ t ∧ t < (weightRootLiminf M).toReal},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal := by
  let C : ℝ := (weightRootLiminf M).toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos hι_pos.ne' hι_top.ne
  have hC_eq : weightRootLiminf M = ENNReal.ofReal C := (ENNReal.ofReal_toReal hι_top.ne).symm
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hlc_nn : 0 ≤ logConvexMinorant M p := logConvexMinorant_nonneg hM p
  have hiff : ∀ t : ℝ, 0 < t → (ENNReal.ofReal t < weightRootLiminf M ↔ t < C) := fun t _ ↦ by
    rw [hC_eq, ENNReal.ofReal_lt_ofReal_iff hC_pos]
  have h1 : logConvexMinorant M p = restrictedAssociatedWeightSeq M C p := by
    have hof := ofReal_logConvexMinorant_eq_mul_iSup_associatedFun hM hι_pos p
    have hsup :
        (⨆ s : {t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M},
          ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (associatedFun M s)) =
        ⨆ s : {t : ℝ // 0 < t ∧ t < C},
          ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (associatedFun M s) := by
      rw [iSup, iSup]; congr 1; ext x
      exact ⟨fun ⟨⟨t, ht, hlt⟩, hx⟩ ↦ ⟨⟨t, ht, (hiff t ht).mp hlt⟩, hx⟩,
        fun ⟨⟨t, ht, hlt⟩, hx⟩ ↦ ⟨⟨t, ht, (hiff t ht).mpr hlt⟩, hx⟩⟩
    rw [hsup] at hof
    have hto := congrArg ENNReal.toReal hof
    rw [ENNReal.toReal_ofReal hlc_nn, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0.le] at hto
    exact hto.trans (restrictedAssociatedWeightSeq_apply M C p).symm
  have hof_tr := ofReal_logConvexMinorant_eq_iSup_traceAssociatedFun hM hι_pos p
  have hsup_tr :
      (⨆ s : {t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)) =
      ⨆ s : {t : ℝ // 0 < t ∧ t < C},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s) := by
    rw [iSup, iSup]; congr 1; ext x
    exact ⟨fun ⟨⟨t, ht, hlt⟩, hx⟩ ↦ ⟨⟨t, ht, (hiff t ht).mp hlt⟩, hx⟩,
      fun ⟨⟨t, ht, hlt⟩, hx⟩ ↦ ⟨⟨t, ht, (hiff t ht).mpr hlt⟩, hx⟩⟩
  rw [hsup_tr] at hof_tr
  have h2 : logConvexMinorant M p = (⨆ s : {t : ℝ // 0 < t ∧ t < C},
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal := by
    have hto := congrArg ENNReal.toReal hof_tr
    rwa [ENNReal.toReal_ofReal hlc_nn] at hto
  have hsup_nonneg :
      (⨆ s : {t : ℝ // 0 ≤ t ∧ t < C},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)) =
      ENNReal.ofReal (logConvexMinorant M p) := by
    refine le_antisymm (iSup_le fun ⟨s, hs0, hsC⟩ ↦ ?_) ?_
    · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · rcases p with _ | n
        · simp only [pow_zero, ENNReal.ofReal_zero, traceAssociatedFun_zero hM, EReal.exp_coe,
            Real.exp_neg, Real.exp_log hM0]
          rw [ENNReal.ofReal_inv_of_pos hM0, one_div, inv_inv, logConvexMinorant_zero_eq hM]
        · simp [zero_pow (Nat.succ_ne_zero n)]
      · rw [hof_tr]
        exact le_iSup (fun t : {u : ℝ // 0 < u ∧ u < C} ↦
          ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun M t)) ⟨s, hs_pos, hsC⟩
    · rw [hof_tr]
      exact iSup_le fun ⟨s, hs_pos, hsC⟩ ↦ le_iSup (fun t : {u : ℝ // 0 ≤ u ∧ u < C} ↦
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun M t)) ⟨s, hs_pos.le, hsC⟩
  have h3 : logConvexMinorant M p = (⨆ s : {t : ℝ // 0 ≤ t ∧ t < C},
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal := by
    have hto := congrArg ENNReal.toReal hsup_nonneg
    rw [ENNReal.toReal_ofReal hlc_nn] at hto
    exact hto.symm
  exact ⟨h1, h2, h3⟩

/-- Unrestricted supremum identity for finite `weightRootLiminf`: since `ω_M(s) = +∞` and
`ω̃_M(s) = +∞` for `s > M_ι`, the suprema over `{s : ℝ // 0 < s}` and `{s : ℝ // 0 ≤ s}` also
equal `logConvexMinorant M p` (hence `logConvexMinorant M p = associatedWeightSeq M p`). -/
theorem logConvexMinorant_eq_associatedWeightSeq_of_lt_top {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤) (p : ℕ) :
    logConvexMinorant M p = associatedWeightSeq M p ∧
    logConvexMinorant M p =
      (⨆ s : {t : ℝ // 0 < t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal ∧
    logConvexMinorant M p =
      (⨆ s : {t : ℝ // 0 ≤ t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal := by
  let C : ℝ := (weightRootLiminf M).toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos hι_pos.ne' hι_top.ne
  have hC_eq : weightRootLiminf M = ENNReal.ofReal C := (ENNReal.ofReal_toReal hι_top.ne).symm
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hlc_nn : 0 ≤ logConvexMinorant M p := logConvexMinorant_nonneg hM p
  have hof_tr := ofReal_logConvexMinorant_eq_iSup_traceAssociatedFun hM hι_pos p
  have hsup_tr_eq :
      (⨆ s : {t : ℝ // 0 < t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)) =
      ENNReal.ofReal (logConvexMinorant M p) := by
    refine le_antisymm (iSup_le fun ⟨s, hs⟩ ↦ ?_) ?_
    · rcases lt_trichotomy s C with hlt | rfl | hgt
      · rw [hof_tr]
        exact le_iSup (fun t : {u : ℝ // 0 < u ∧ ENNReal.ofReal u < weightRootLiminf M} ↦
          ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun M t))
          ⟨s, hs, hC_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr hlt⟩
      · let E : ℝ≥0∞ := EReal.exp (traceAssociatedFun M C)
        rcases eq_or_ne E ⊤ with hE_top | hE_top
        · rw [show EReal.exp (traceAssociatedFun M C) = ⊤ from hE_top, ENNReal.div_top]
          exact bot_le
        · have hE_pos : E ≠ 0 := by
            have h0 : ((-Real.log (M 0) : ℝ) : EReal) ≤ traceAssociatedFun M C := by
              rw [← traceAssociatedFun_zero hM]
              exact monotoneOn_traceAssociatedFun M le_rfl hC_pos.le hC_pos.le
            have hexp := EReal.exp_monotone h0
            rw [EReal.exp_coe, Real.exp_neg, Real.exp_log hM0] at hexp
            exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (inv_pos.mpr hM0)) hexp).ne'
          have hmul : ∀ t : ℝ, 0 < t → t < C →
              ENNReal.ofReal t ^ p ≤ ENNReal.ofReal (logConvexMinorant M p) * E := by
            intro t ht0 htC
            have hle_tr : traceAssociatedFun M t ≤ traceAssociatedFun M C :=
              monotoneOn_traceAssociatedFun M ht0.le hC_pos.le htC.le
            have hle_exp : EReal.exp (traceAssociatedFun M t) ≤ E := EReal.exp_monotone hle_tr
            have hdiv_le : ENNReal.ofReal t ^ p / E ≤
                ENNReal.ofReal t ^ p / EReal.exp (traceAssociatedFun M t) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr hle_exp) bot_le
            have hterm_le : ENNReal.ofReal t ^ p / EReal.exp (traceAssociatedFun M t) ≤
                ENNReal.ofReal (logConvexMinorant M p) := by
              rw [hof_tr]
              exact le_iSup (fun u : {r : ℝ // 0 < r ∧ ENNReal.ofReal r < weightRootLiminf M} ↦
                ENNReal.ofReal (u : ℝ) ^ p / EReal.exp (traceAssociatedFun M u))
                ⟨t, ht0, hC_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr htC⟩
            exact (ENNReal.div_le_iff hE_pos hE_top).mp (hdiv_le.trans hterm_le)
          have hpow_le : ENNReal.ofReal C ^ p ≤ ENNReal.ofReal (logConvexMinorant M p) * E := by
            have htend₀ : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (t ^ p))
                (𝓝[<] C) (𝓝 (ENNReal.ofReal (C ^ p))) :=
              (ENNReal.continuous_ofReal.comp (continuous_pow p)).continuousWithinAt
            have htend : Tendsto (fun t : ℝ ↦ ENNReal.ofReal t ^ p)
                (𝓝[<] C) (𝓝 (ENNReal.ofReal C ^ p)) := by
              rw [← ENNReal.ofReal_pow hC_pos.le p]
              refine htend₀.congr' ?_
              filter_upwards [Ioo_mem_nhdsLT hC_pos] with t ht
              exact ENNReal.ofReal_pow ht.1.le p
            refine le_of_tendsto htend ?_
            filter_upwards [Ioo_mem_nhdsLT hC_pos] with t ht
            exact hmul t ht.1 ht.2
          exact (ENNReal.div_le_iff hE_pos hE_top).mpr hpow_le
      · rw [exp_eq_top_of_eq_top
            ((traceAssociatedFun_eq_top_of_weightRootLiminf_lt hM hι_pos hι_top).1 s hgt).2,
          ENNReal.div_top]
        exact bot_le
    · rw [hof_tr]
      exact iSup_le fun ⟨s, hs, _⟩ ↦ le_iSup (fun t : {u : ℝ // 0 < u} ↦
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun M t)) ⟨s, hs⟩
  have hass_eq : associatedWeightSeq M p = logConvexMinorant M p := by
    rw [associatedWeightSeq_apply]
    have hsup_ass : (⨆ t : {s : ℝ // 0 < s},
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t)) =
        (ENNReal.ofReal (M 0))⁻¹ * ENNReal.ofReal (logConvexMinorant M p) := by
      have hM0_ne : ENNReal.ofReal (M 0) ≠ 0 := (ENNReal.ofReal_pos.mpr hM0).ne'
      rw [← hsup_tr_eq, ENNReal.mul_iSup]
      refine iSup_congr fun ⟨s, hs⟩ ↦ ?_
      rw [associatedFun_eq_log_zero_add_traceAssociatedFun hM hs.le, EReal.exp_add,
        EReal.exp_coe, Real.exp_log hM0, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hM0_ne) (Or.inl ENNReal.ofReal_ne_top)]
      ring
    rw [hsup_ass, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hM0.le,
      ENNReal.toReal_ofReal hlc_nn, ← mul_assoc, mul_inv_cancel₀ hM0.ne', one_mul]
  have htr_nonneg :
      (⨆ s : {t : ℝ // 0 ≤ t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)) =
      ENNReal.ofReal (logConvexMinorant M p) := by
    refine le_antisymm (iSup_le fun ⟨s, hs⟩ ↦ ?_) ?_
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rcases p with _ | n
        · simp only [pow_zero, ENNReal.ofReal_zero, traceAssociatedFun_zero hM, EReal.exp_coe,
            Real.exp_neg, Real.exp_log hM0]
          rw [ENNReal.ofReal_inv_of_pos hM0, one_div, inv_inv, logConvexMinorant_zero_eq hM]
        · simp [zero_pow (Nat.succ_ne_zero n)]
      · rw [← hsup_tr_eq]
        exact le_iSup (fun t : {u : ℝ // 0 < u} ↦
          ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun M t)) ⟨s, hs_pos⟩
    · rw [← hsup_tr_eq]
      exact iSup_le fun ⟨s, hs⟩ ↦ le_iSup (fun t : {u : ℝ // 0 ≤ u} ↦
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun M t)) ⟨s, hs.le⟩
  refine ⟨hass_eq.symm, ?_, ?_⟩
  · have hto := congrArg ENNReal.toReal hsup_tr_eq
    rw [ENNReal.toReal_ofReal hlc_nn] at hto
    exact hto.symm
  · have hto := congrArg ENNReal.toReal htr_nonneg
    rw [ENNReal.toReal_ofReal hlc_nn] at hto
    exact hto.symm

/-- Geometric upper bound: under `IsPosSeq M` and `0 < weightRootLiminf M < ⊤`,
`logConvexMinorant M p ≤ M 0 * (weightRootLiminf M).toReal ^ p` for all `p : ℕ`, with equality
at `p = 0`. -/
theorem logConvexMinorant_le_zero_mul_weightRootLiminf_pow {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤) :
    (∀ p : ℕ, logConvexMinorant M p ≤ M 0 * (weightRootLiminf M).toReal ^ p) ∧
      logConvexMinorant M 0 = M 0 * (weightRootLiminf M).toReal ^ 0 := by
  let C : ℝ := (weightRootLiminf M).toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos hι_pos.ne' hι_top.ne
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  refine ⟨fun p ↦ ?_, by simpa using logConvexMinorant_zero_eq hM⟩
  have hof := ofReal_logConvexMinorant_eq_iSup_traceAssociatedFun hM hι_pos p
  have hle : ENNReal.ofReal (logConvexMinorant M p) ≤ ENNReal.ofReal (M 0 * C ^ p) := by
    rw [hof]
    refine iSup_le fun ⟨s, hs0, hsC⟩ ↦ ?_
    have hs_lt : s < C := by
      rw [← ENNReal.ofReal_toReal hι_top.ne, ENNReal.ofReal_lt_ofReal_iff hC_pos] at hsC
      exact hsC
    have htr_ge : ((-Real.log (M 0) : ℝ) : EReal) ≤ traceAssociatedFun M s := by
      rw [← traceAssociatedFun_zero hM]
      exact monotoneOn_traceAssociatedFun M le_rfl hs0.le hs0.le
    have hexp_ge : (ENNReal.ofReal (M 0))⁻¹ ≤ EReal.exp (traceAssociatedFun M s) := by
      have h := EReal.exp_monotone htr_ge
      rwa [EReal.exp_coe, Real.exp_neg, Real.exp_log hM0, ENNReal.ofReal_inv_of_pos hM0] at h
    have hterm : ENNReal.ofReal s ^ p / EReal.exp (traceAssociatedFun M s) ≤
        ENNReal.ofReal s ^ p / (ENNReal.ofReal (M 0))⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (ENNReal.inv_le_inv.mpr hexp_ge) bot_le
    refine hterm.trans ?_
    rw [← ENNReal.ofReal_pow hs0.le p, ← ENNReal.ofReal_inv_of_pos hM0,
      ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hM0), div_inv_eq_mul, mul_comm _ (M 0)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hs_lt.le p) hM0.le)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0.le (pow_nonneg hC_pos.le p))).mp hle

private lemma frequently_ofReal_lt_rpow_inv_of_weightRootLimsup_eq_top {M : ℕ → ℝ}
    (hσ : weightRootLimsup M = ⊤) (B : ℝ) :
    ∃ᶠ p : ℕ in atTop, ENNReal.ofReal B < ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹)) := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  push Not at hnot
  have hle : weightRootLimsup M ≤ ENNReal.ofReal B := by
    rw [weightRootLimsup_def]
    exact Filter.limsup_le_of_le (by isBoundedDefault) hnot
  rw [hσ] at hle
  exact not_lt_of_ge hle ENNReal.ofReal_lt_top

/-- Large root divergence: if `0 < weightRootLiminf M < ⊤` and `weightRootLimsup M = ⊤`, then
`sup_{p ≥ 1} (M p / logConvexMinorant M p) ^ (1 / p) = ⊤`. -/
theorem iSup_div_logConvexMinorant_rpow_inv_eq_top {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤)
    (hσ : weightRootLimsup M = ⊤) :
    ⨆ p : {q : ℕ // 0 < q},
      ENNReal.ofReal ((M p / logConvexMinorant M p) ^ (((p : ℕ) : ℝ)⁻¹)) = ⊤ := by
  let C : ℝ := (weightRootLiminf M).toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos hι_pos.ne' hι_top.ne
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hlc_pos : IsPosSeq (logConvexMinorant M) :=
    isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι_pos
  have hbound := (logConvexMinorant_le_zero_mul_weightRootLiminf_pow hM hι_pos hι_top).1
  rw [eq_top_iff]
  refine le_of_forall_lt fun r hr ↦ ?_
  let B : ℝ := r.toReal + 1
  have hB_pos : 0 < B := by positivity
  have hr_lt : r < ENNReal.ofReal B := by
    nth_rw 1 [← ENNReal.ofReal_toReal hr.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by dsimp only [B]; linarith)
  have hconst_tend : Tendsto (fun p : ℕ ↦ (M 0) ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow hM0.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hM0_ev : ∀ᶠ p : ℕ in atTop, (M 0) ^ ((p : ℝ)⁻¹) < 2 :=
    hconst_tend.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hfreq := frequently_ofReal_lt_rpow_inv_of_weightRootLimsup_eq_top hσ (2 * C * B)
  have hcomb : ∃ᶠ p : ℕ in atTop,
      1 ≤ p ∧ (M 0) ^ ((p : ℝ)⁻¹) < 2 ∧
        ENNReal.ofReal (2 * C * B) < ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹)) :=
    hfreq.and_eventually ((eventually_ge_atTop 1).and hM0_ev) |>.mono fun p ⟨h1, h2, h3⟩ ↦
      ⟨h2, h3, h1⟩
  rcases hcomb.exists with ⟨p, hp1, hM0_lt, hMp_gt⟩
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have hlc_p : 0 < logConvexMinorant M p := isPosSeq_iff.mp hlc_pos p
  have hMp_real : 2 * C * B < (M p) ^ ((p : ℝ)⁻¹) :=
    (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hMp _)).mp hMp_gt
  have hdiv_ge : (M p / (M 0 * C ^ p)) ^ ((p : ℝ)⁻¹) ≤
      (M p / logConvexMinorant M p) ^ ((p : ℝ)⁻¹) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact div_le_div_of_nonneg_left hMp.le hlc_p (hbound p)
  have hpow_eq : (M p / (M 0 * C ^ p)) ^ ((p : ℝ)⁻¹) =
      (M p) ^ ((p : ℝ)⁻¹) / ((M 0) ^ ((p : ℝ)⁻¹) * C) := by
    rw [Real.div_rpow hMp.le (mul_nonneg hM0.le (pow_nonneg hC_pos.le p)),
      Real.mul_rpow hM0.le (pow_nonneg hC_pos.le p),
      Real.pow_rpow_inv_natCast hC_pos.le (by omega)]
  have hB_lt : B < (M p / logConvexMinorant M p) ^ ((p : ℝ)⁻¹) := by
    have hden_pos : 0 < (M 0) ^ ((p : ℝ)⁻¹) * C :=
      mul_pos (Real.rpow_pos_of_pos hM0 _) hC_pos
    have hden_le : (M 0) ^ ((p : ℝ)⁻¹) * C < 2 * C := mul_lt_mul_of_pos_right hM0_lt hC_pos
    calc B = (2 * C * B) / (2 * C) := by field_simp [hC_pos.ne']
      _ < (M p) ^ ((p : ℝ)⁻¹) / (2 * C) := div_lt_div_of_pos_right hMp_real (by positivity)
      _ ≤ (M p) ^ ((p : ℝ)⁻¹) / ((M 0) ^ ((p : ℝ)⁻¹) * C) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hMp.le _) hden_pos hden_le.le
      _ = (M p / (M 0 * C ^ p)) ^ ((p : ℝ)⁻¹) := hpow_eq.symm
      _ ≤ (M p / logConvexMinorant M p) ^ ((p : ℝ)⁻¹) := hdiv_ge
  refine lt_of_lt_of_le hr_lt (le_trans (ENNReal.ofReal_le_ofReal hB_lt.le) ?_)
  exact le_iSup (fun q : {q : ℕ // 0 < q} ↦
    ENNReal.ofReal ((M q / logConvexMinorant M q) ^ (((q : ℕ) : ℝ)⁻¹))) ⟨p, hp1⟩

/-- Non-equivalence with the log-convex minorant: under `0 < weightRootLiminf M < ⊤` and
`weightRootLimsup M = ⊤`, `M` and `logConvexMinorant M` are not equivalent. -/
theorem not_weightSeqEquiv_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤)
    (hσ : weightRootLimsup M = ⊤) :
    ¬ WeightSeqEquiv M (logConvexMinorant M) := by
  intro heq
  have hlc_pos := isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι_pos
  have hsup := (weightSeqEquiv_iff_iInf_pos_and_iSup_lt_top hM hlc_pos).mp heq
  rw [iSup_div_logConvexMinorant_rpow_inv_eq_top hM hι_pos hι_top hσ] at hsup
  exact lt_irrefl ⊤ hsup.2

/-- Non-existence of equivalent log-convex weights: if `IsPosSeq M` and
`0 < weightRootLiminf M < weightRootLimsup M = ⊤`, there does not exist any positive log-convex
sequence `L` equivalent to `M`. -/
theorem not_exists_logConvex_weightSeqEquiv {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_lt : weightRootLiminf M < weightRootLimsup M)
    (hσ : weightRootLimsup M = ⊤) :
    ¬ ∃ L : ℕ → ℝ, IsPosSeq L ∧ IsLogConvexWeightSeq L ∧ WeightSeqEquiv M L := by
  have hι_top : weightRootLiminf M < ⊤ := hσ ▸ hι_lt
  rintro ⟨L, hL_pos, hL_lc, hML⟩
  rcases weightSeqEquiv_iff.mp hML with ⟨C, hC1, hC⟩
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let L' : ℕ → ℝ := fun p ↦ (1 / C ^ (p + 1)) * L p
  have hL'_pos : IsPosSeq L' := isPosSeq_iff.mpr fun p ↦
    mul_pos (div_pos one_pos (pow_pos hC0 (p + 1))) (isPosSeq_iff.mp hL_pos p)
  have hL'_lc : IsLogConvexWeightSeq L' := isLogConvexWeightSeq_iff.mpr fun p hp ↦ by
    dsimp only [L']
    have hexp : C ^ (p - 1 + 1) * C ^ (p + 1 + 1) = (C ^ (p + 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul, show p - 1 + 1 + (p + 1 + 1) = (p + 1) * 2 by omega]
    have hinv_eq : (1 / C ^ (p + 1)) ^ 2 = (1 / C ^ (p - 1 + 1)) * (1 / C ^ (p + 1 + 1)) := by
      rw [div_pow, one_pow, one_div_mul_one_div, hexp]
    rw [mul_pow, hinv_eq, show (1 / C ^ (p - 1 + 1)) * (1 / C ^ (p + 1 + 1)) * L p ^ 2 =
        ((1 / C ^ (p - 1 + 1)) * (1 / C ^ (p + 1 + 1))) * L p ^ 2 by ring]
    calc ((1 / C ^ (p - 1 + 1)) * (1 / C ^ (p + 1 + 1))) * L p ^ 2
        ≤ ((1 / C ^ (p - 1 + 1)) * (1 / C ^ (p + 1 + 1))) * (L (p - 1) * L (p + 1)) :=
          mul_le_mul_of_nonneg_left (isLogConvexWeightSeq_iff.mp hL_lc p hp) (by positivity)
      _ = (1 / C ^ (p - 1 + 1) * L (p - 1)) * (1 / C ^ (p + 1 + 1) * L (p + 1)) := by ring
  have hL'_le : ∀ p : ℕ, L' p ≤ M p := fun p ↦ (hC p).1
  have hL'_le_lc : ∀ p : ℕ, L' p ≤ logConvexMinorant M p := fun p ↦
    le_logConvexMinorant (fun q ↦ (isPosSeq_iff.mp hL'_pos q).le) hL'_lc hL'_le p
  have heq_L' : WeightSeqEquiv M L' := by
    refine weightSeqEquiv_iff.mpr ⟨C ^ 2, by nlinarith, fun p ↦ ?_⟩
    have hCp : 0 < C ^ (p + 1) := pow_pos hC0 (p + 1)
    have hC2p : (C ^ 2) ^ (p + 1) = C ^ (p + 1) * C ^ (p + 1) := by
      rw [← pow_mul, ← pow_add, show 2 * (p + 1) = p + 1 + (p + 1) by omega]
    refine ⟨?_, ?_⟩
    · have h1 : 1 / (C ^ 2) ^ (p + 1) ≤ 1 := by
        rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
      exact (mul_le_mul_of_nonneg_right h1 (isPosSeq_iff.mp hL'_pos p).le).trans
        ((one_mul (L' p)).symm ▸ hL'_le p)
    · calc M p ≤ C ^ (p + 1) * L p := (hC p).2
        _ = (C ^ (p + 1) * C ^ (p + 1)) * ((1 / C ^ (p + 1)) * L p) := by
            field_simp [hCp.ne']
        _ = (C ^ 2) ^ (p + 1) * L' p := by rw [← hC2p]
  have heq_lc : WeightSeqEquiv M (logConvexMinorant M) := by
    rcases weightSeqEquiv_iff.mp heq_L' with ⟨D, hD1, hD⟩
    refine weightSeqEquiv_iff.mpr ⟨D, hD1, fun p ↦ ?_⟩
    have hD1_le : 1 / D ^ (p + 1) ≤ 1 := by
      rw [one_div]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hD1)
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hD1_le (logConvexMinorant_nonneg hM p)).trans
        ((one_mul (logConvexMinorant M p)).symm ▸ logConvexMinorant_le hM p)
    · exact (hD p).2.trans (mul_le_mul_of_nonneg_left (hL'_le_lc p) (pow_nonneg (by linarith) _))
  exact not_weightSeqEquiv_logConvexMinorant hM hι_pos hι_top hσ heq_lc

/-- Bounded-growth contrast: if `0 < weightRootLiminf M` and `weightRootLimsup M < ⊤`, then `M`
is equivalent to the constant sequence `1` (and satisfies `C ^ (p + 1) ≤ M p ≤ D ^ (p + 1)` for
some `0 < C < 1 < D`). -/
theorem weightSeqEquiv_const_one_of_weightRootLimsup_lt_top {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hσ_top : weightRootLimsup M < ⊤) :
    WeightSeqEquiv M (fun _ ↦ 1) ∧
      ∃ C D : ℝ, 0 < C ∧ C < 1 ∧ 1 < D ∧ ∀ p : ℕ, C ^ (p + 1) ≤ M p ∧ M p ≤ D ^ (p + 1) := by
  have h1_pos : IsPosSeq (fun _ : ℕ ↦ (1 : ℝ)) := isPosSeq_iff.mpr fun _ ↦ zero_lt_one
  have hinf_pos : 0 < ⨅ p : {q : ℕ // 0 < q},
      ENNReal.ofReal ((M p / 1) ^ (((p : ℕ) : ℝ)⁻¹)) := by
    have hinf_M : 0 < weightRootInf M := (weightRootLiminf_pos_iff hM).mp hι_pos
    have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
    have hle : ENNReal.ofReal (min 1 (M 0)) * weightRootInf M ≤
        ⨅ p : {q : ℕ // 0 < q}, ENNReal.ofReal ((M p / 1) ^ (((p : ℕ) : ℝ)⁻¹)) := by
      refine le_iInf fun ⟨p, hp⟩ ↦ ?_
      have hroot_pos : 0 < (M p / M 0) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (div_pos (isPosSeq_iff.mp hM p) hM0) _
      have hm_le : ENNReal.ofReal (min 1 (M 0)) ≤ ENNReal.ofReal ((M 0) ^ ((p : ℝ)⁻¹)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hM0_le : M 0 ≤ 1
        · calc min 1 (M 0) = M 0 := min_eq_right hM0_le
            _ = (M 0) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (M 0) ^ ((p : ℝ)⁻¹) := Real.rpow_le_rpow_of_exponent_ge hM0 hM0_le
                (inv_le_one_of_one_le₀ (by exact_mod_cast hp))
        · push Not at hM0_le
          calc min 1 (M 0) = 1 := min_eq_left hM0_le.le
            _ ≤ (M 0) ^ ((p : ℝ)⁻¹) := Real.one_le_rpow hM0_le.le (by positivity)
      calc ENNReal.ofReal (min 1 (M 0)) * weightRootInf M
          ≤ ENNReal.ofReal ((M 0) ^ ((p : ℝ)⁻¹)) *
              ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) :=
            mul_le_mul hm_le (by
              rw [weightRootInf_def]
              exact iInf_le (fun q : {q : ℕ // 0 < q} ↦
                ENNReal.ofReal ((M q / M 0) ^ (((q : ℕ) : ℝ)⁻¹))) ⟨p, hp⟩) bot_le bot_le
        _ = ENNReal.ofReal ((M p / 1) ^ ((p : ℝ)⁻¹)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM0.le _),
              ← Real.mul_rpow hM0.le (div_nonneg (isPosSeq_iff.mp hM p).le hM0.le),
              mul_div_cancel₀ _ hM0.ne', div_one]
    exact lt_of_lt_of_le (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hM0)).ne' hinf_M.ne') hle
  have hsup_lt : (⨆ p : {q : ℕ // 0 < q},
      ENNReal.ofReal ((M p / 1) ^ (((p : ℕ) : ℝ)⁻¹))) < ⊤ := by
    let R : ℝ := (weightRootLimsup M).toReal + 1
    have hR_pos : 0 < R := by positivity
    have hσ_lt : weightRootLimsup M < ENNReal.ofReal R := by
      rw [← ENNReal.ofReal_toReal hσ_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (by dsimp only [R]; linarith)
    have hev : ∀ᶠ p : ℕ in atTop, ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹)) ≤ ENNReal.ofReal R := by
      by_contra hnot
      have hfreq : ∃ᶠ p : ℕ in atTop, ENNReal.ofReal R < ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹)) :=
        Filter.not_eventually.mp hnot |>.mono fun p hp ↦ not_le.mp hp
      have hle : ENNReal.ofReal R ≤ weightRootLimsup M := by
        rw [weightRootLimsup_def]
        exact Filter.le_limsup_of_frequently_le
          (hfreq.mono fun _ h ↦ h.le)
          ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
      exact not_lt_of_ge hle hσ_lt
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    have hsup_le : (⨆ p : {q : ℕ // 0 < q},
        ENNReal.ofReal ((M p / 1) ^ (((p : ℕ) : ℝ)⁻¹))) ≤
        ENNReal.ofReal (max R ((Finset.Icc 1 (max N 1)).sup'
          (⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right N 1⟩⟩)
          fun q ↦ (M q) ^ ((q : ℝ)⁻¹))) := by
      refine iSup_le fun ⟨p, hp⟩ ↦ ?_
      rw [div_one]
      by_cases hpN : p ≤ max N 1
      · exact ENNReal.ofReal_le_ofReal ((Finset.le_sup' (fun q : ℕ ↦ (M q) ^ ((q : ℝ)⁻¹))
          (Finset.mem_Icc.mpr ⟨hp, hpN⟩)).trans (le_max_right _ _))
      · exact (hN p (le_trans (le_max_left N 1) (not_le.mp hpN).le)).trans
          (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    exact lt_of_le_of_lt hsup_le ENNReal.ofReal_lt_top
  have heq : WeightSeqEquiv M (fun _ ↦ 1) :=
    (weightSeqEquiv_iff_iInf_pos_and_iSup_lt_top hM h1_pos).mpr ⟨hinf_pos, hsup_lt⟩
  rcases weightSeqEquiv_iff.mp heq with ⟨K, hK1, hK⟩
  let D : ℝ := max K 2
  have hD1 : 1 < D := lt_of_lt_of_le one_lt_two (le_max_right K 2)
  have hD0 : 0 < D := zero_lt_one.trans hD1
  refine ⟨heq, D⁻¹, D, inv_pos.mpr hD0, inv_lt_one_of_one_lt₀ hD1, hD1, fun p ↦ ?_⟩
  have hKp : K ^ (p + 1) ≤ D ^ (p + 1) := pow_le_pow_left₀ (by linarith) (le_max_left K 2) (p + 1)
  have hK_le : M p ≤ K ^ (p + 1) := by simpa using (hK p).2
  have hK1_le : 1 / K ^ (p + 1) ≤ M p := by simpa using (hK p).1
  refine ⟨?_, hK_le.trans hKp⟩
  rw [inv_pow]
  have hinv_le : (D ^ (p + 1))⁻¹ ≤ 1 / K ^ (p + 1) := by
    rw [one_div]; exact (inv_le_inv₀ (pow_pos hD0 _) (pow_pos (by linarith) _)).mpr hKp
  exact hinv_le.trans hK1_le

/-- Proposition 4.2 (first part): under `IsPosSeq M` and `0 < weightRootLiminf M < ⊤`,
`weightRootLiminf (logConvexMinorant M) = weightRootLiminf M`. -/
theorem weightRootLiminf_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤) :
    weightRootLiminf (logConvexMinorant M) = weightRootLiminf M := by
  have hlc_pos := isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι_pos
  have hlc_lc := isLogConvexWeightSeq_logConvexMinorant hM
  refine le_antisymm ?_ ?_
  · rw [weightRootLiminf_def, weightRootLiminf_def]
    exact Filter.liminf_le_liminf (Filter.Eventually.of_forall fun p ↦
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (isPosSeq_iff.mp hlc_pos p).le
        (logConvexMinorant_le hM p) (by positivity)))
  · by_contra hlt
    have hL_lt : weightRootLiminf (logConvexMinorant M) < weightRootLiminf M := not_le.mp hlt
    have hL_top : weightRootLiminf (logConvexMinorant M) < ⊤ := hL_lt.trans hι_top
    have hL_pos : 0 < weightRootLiminf (logConvexMinorant M) :=
      (tendsto_weightQuot_and_rpow_inv_weightRootLiminf hlc_pos hlc_lc).1
    let L₀ : ℝ := (weightRootLiminf (logConvexMinorant M)).toReal
    let C₀ : ℝ := (weightRootLiminf M).toReal
    have hL₀_pos : 0 < L₀ := ENNReal.toReal_pos hL_pos.ne' hL_top.ne
    have hL₀_lt_C₀ : L₀ < C₀ := by
      rw [← ENNReal.ofReal_toReal hL_top.ne, ← ENNReal.ofReal_toReal hι_top.ne] at hL_lt
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hι_pos.ne' hι_top.ne)).mp hL_lt
    let C₁ : ℝ := L₀ + (C₀ - L₀) / 3
    let C : ℝ := L₀ + 2 * (C₀ - L₀) / 3
    have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; linarith
    have hC_pos : 0 < C := by dsimp only [C]; linarith
    have hLC₁ : L₀ < C₁ := by dsimp only [C₁]; linarith
    have hC₁C : C₁ < C := by dsimp only [C₁, C]; linarith
    have hCC₀ : C < C₀ := by dsimp only [C]; linarith
    have hC_lt_ι : ENNReal.ofReal C < weightRootLiminf M := by
      rw [← ENNReal.ofReal_toReal hι_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (hL₀_pos.trans (hLC₁.trans (hC₁C.trans hCC₀)))).mpr hCC₀
    have hM_ev : ∀ᶠ p : ℕ in atTop, C ^ p < M p := by
      rw [weightRootLiminf_def] at hC_lt_ι
      filter_upwards [Filter.eventually_lt_of_lt_liminf hC_lt_ι, eventually_ge_atTop 1] with
          p hp hp1
      have hroot : C < (M p) ^ ((p : ℝ)⁻¹) :=
        (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos (isPosSeq_iff.mp hM p) _)).mp hp
      calc C ^ p = C ^ p := rfl
        _ < ((M p) ^ ((p : ℝ)⁻¹)) ^ p := pow_lt_pow_left₀ hroot hC_pos.le (by omega)
        _ = M p := Real.rpow_inv_natCast_pow (isPosSeq_iff.mp hM p).le (by omega)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hM_ev
    let D : ℝ := 1 + ∑ i ∈ Finset.range N, C ^ i / M i
    have hD_pos : 0 < D := by
      have hsum : 0 ≤ ∑ i ∈ Finset.range N, C ^ i / M i :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hC_pos.le i) (isPosSeq_iff.mp hM i).le
      dsimp only [D]; linarith
    have hD1 : 1 ≤ D := by
      have hsum : 0 ≤ ∑ i ∈ Finset.range N, C ^ i / M i :=
        Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hC_pos.le i) (isPosSeq_iff.mp hM i).le
      dsimp only [D]; linarith
    let L : ℕ → ℝ := fun p ↦ D⁻¹ * C ^ p
    have hL_nn : ∀ q : ℕ, 0 ≤ L q := fun q ↦
      mul_nonneg (inv_nonneg.mpr hD_pos.le) (pow_nonneg hC_pos.le q)
    have hL_lc : IsLogConvexWeightSeq L := isLogConvexWeightSeq_iff.mpr fun p hp ↦ by
      dsimp only [L]
      have hexp : (C ^ p) ^ 2 = C ^ (p - 1) * C ^ (p + 1) := by
        rw [← pow_mul, ← pow_add, show p * 2 = p - 1 + (p + 1) by omega]
      rw [mul_pow, hexp]; ring_nf; exact le_rfl
    have hL_le : ∀ q : ℕ, L q ≤ M q := fun q ↦ by
      dsimp only [L]
      by_cases hqN : N ≤ q
      · calc D⁻¹ * C ^ q ≤ 1 * C ^ q :=
              mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hD1) (pow_nonneg hC_pos.le q)
          _ = C ^ q := one_mul _
          _ ≤ M q := (hN q hqN).le
      · have hq_mem : q ∈ Finset.range N := Finset.mem_range.mpr (not_le.mp hqN)
        have hMq : 0 < M q := isPosSeq_iff.mp hM q
        have hleD : C ^ q / M q ≤ D := by
          have hs := Finset.single_le_sum (fun i _ ↦
            div_nonneg (pow_nonneg hC_pos.le i) (isPosSeq_iff.mp hM i).le) hq_mem
          dsimp only [D]; linarith
        rw [inv_mul_eq_div, div_le_iff₀ hD_pos]
        exact (div_le_iff₀ hMq).mp hleD |>.trans_eq (mul_comm _ _)
    have hL_le_lc : ∀ q : ℕ, D⁻¹ * C ^ q ≤ logConvexMinorant M q := fun q ↦
      le_logConvexMinorant hL_nn hL_lc hL_le q
    have hlim := (tendsto_weightQuot_and_rpow_inv_weightRootLiminf hlc_pos hlc_lc).2.2.2
    have hev_lt : ∀ᶠ q : ℕ in atTop,
        ENNReal.ofReal ((logConvexMinorant M q) ^ ((q : ℝ)⁻¹)) < ENNReal.ofReal C₁ := by
      refine hlim.eventually (Iio_mem_nhds ?_)
      rw [← ENNReal.ofReal_toReal hL_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hC₁_pos).mpr hLC₁
    have hpow_gt : ∀ᶠ q : ℕ in atTop, C₁ ^ q < D⁻¹ * C ^ q := by
      have hdiv_gt : 1 < C / C₁ := (one_lt_div hC₁_pos).mpr hC₁C
      have htend := tendsto_pow_atTop_atTop_of_one_lt hdiv_gt
      filter_upwards [htend.eventually (eventually_gt_atTop D)] with q hq
      rw [div_pow, lt_div_iff₀ (pow_pos hC₁_pos q)] at hq
      rw [inv_mul_eq_div, lt_div_iff₀ hD_pos]
      linarith
    obtain ⟨q, hq1, hq_lt, hq_gt⟩ :=
      ((eventually_ge_atTop 1).and (hev_lt.and hpow_gt)).exists
    have hroot_lt : (logConvexMinorant M q) ^ ((q : ℝ)⁻¹) < C₁ :=
      (ENNReal.ofReal_lt_ofReal_iff hC₁_pos).mp hq_lt
    have hlc_q_lt : logConvexMinorant M q < C₁ ^ q := by
      calc logConvexMinorant M q = ((logConvexMinorant M q) ^ ((q : ℝ)⁻¹)) ^ q :=
            (Real.rpow_inv_natCast_pow (isPosSeq_iff.mp hlc_pos q).le (by omega)).symm
        _ < C₁ ^ q := pow_lt_pow_left₀ hroot_lt
            (Real.rpow_nonneg (isPosSeq_iff.mp hlc_pos q).le _) (by omega)
    linarith [hL_le_lc q]

/-- Proposition 4.2 (convergence): under `IsPosSeq M` and `0 < weightRootLiminf M < ⊤`,
`logConvexMinorant M` is positive and both `ENNReal.ofReal (weightQuot (logConvexMinorant M) p)`
and `ENNReal.ofReal ((logConvexMinorant M p) ^ (1 / p))` converge to `weightRootLiminf M`
(with `weightRootLimsup (logConvexMinorant M) = weightRootLiminf M`). -/
theorem tendsto_weightQuot_and_rpow_inv_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) (hι_top : weightRootLiminf M < ⊤) :
    IsPosSeq (logConvexMinorant M) ∧
      weightRootLimsup (logConvexMinorant M) = weightRootLiminf M ∧
      Tendsto (fun p : ℕ ↦ ENNReal.ofReal (Ultradifferentiable.weightQuot (logConvexMinorant M) p))
        atTop (𝓝 (weightRootLiminf M)) ∧
      Tendsto (fun p : ℕ ↦ ENNReal.ofReal ((logConvexMinorant M p) ^ ((p : ℝ)⁻¹)))
        atTop (𝓝 (weightRootLiminf M)) := by
  have hlc_pos := isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι_pos
  have h := tendsto_weightQuot_and_rpow_inv_weightRootLiminf hlc_pos
    (isLogConvexWeightSeq_logConvexMinorant hM)
  rw [weightRootLiminf_logConvexMinorant hM hι_pos hι_top] at h
  exact ⟨hlc_pos, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Proposition 4.2 consequence (Lemma 2.6 `(i)` applied to `M^{lc}`): for `0 < M_ι`,
`associatedFun (logConvexMinorant M)` vanishes on `[0, μ^{lc}_1]` and equals
`Real.log (M^{lc}_0 t^p / M^{lc}_p)` on `[μ^{lc}_p, μ^{lc}_{p+1}]` for each `p ≥ 1` (covering
`[0, M_ι)` when `M_ι < ⊤` by `tendsto_weightQuot_and_rpow_inv_logConvexMinorant`). -/
theorem associatedFun_logConvexMinorant_eq_on_Iio {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι_pos : 0 < weightRootLiminf M) :
    (∀ t : ℝ, 0 ≤ t → t ≤ Ultradifferentiable.weightQuot (logConvexMinorant M) 1 →
      associatedFun (logConvexMinorant M) t = 0) ∧
    (∀ p : ℕ, 1 ≤ p →
      ∀ t ∈ Set.Icc (Ultradifferentiable.weightQuot (logConvexMinorant M) p)
        (Ultradifferentiable.weightQuot (logConvexMinorant M) (p + 1)),
        associatedFun (logConvexMinorant M) t =
          ((Real.log (logConvexMinorant M 0 * t ^ p / logConvexMinorant M p) : ℝ) : EReal)) := by
  have hlc_pos := isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι_pos
  have hlc_lc := isLogConvexWeightSeq_logConvexMinorant hM
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hlc_pos).mp hlc_lc
  have h0_pos : 0 < logConvexMinorant M 0 := isPosSeq_iff.mp hlc_pos 0
  refine ⟨fun t ht0 ht1 ↦ ?_, fun p hp t ht ↦ ?_⟩
  · refine le_antisymm ?_ (associatedFun_nonneg hlc_pos t)
    rw [associatedFun_apply]
    refine iSup_le fun q ↦ ?_
    rw [ENNReal.log_le_zero_iff]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [pow_zero, mul_one]
      rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr h0_pos).ne' ENNReal.ofReal_ne_top]
    · have hq_pos : 0 < logConvexMinorant M q := isPosSeq_iff.mp hlc_pos q
      have hprod : t ^ q ≤ logConvexMinorant M q / logConvexMinorant M 0 := by
        rw [div_zero_eq_prod_weightQuot hlc_pos q]
        calc t ^ q = ∏ _i ∈ Finset.Icc 1 q, t := by
              rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
          _ ≤ ∏ i ∈ Finset.Icc 1 q, Ultradifferentiable.weightQuot (logConvexMinorant M) i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ ht0) fun i hi ↦
                ht1.trans (hmono (by simp) (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).1)
      have hmul : logConvexMinorant M 0 * t ^ q ≤ logConvexMinorant M q :=
        (le_div_iff₀' h0_pos).mp hprod
      rw [← ENNReal.ofReal_pow ht0 q, ← ENNReal.ofReal_mul h0_pos.le,
        ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top, one_mul]
      exact ENNReal.ofReal_le_ofReal hmul
  · have hMp : 0 < logConvexMinorant M p := isPosSeq_iff.mp hlc_pos p
    have ht_pos : 0 < t := lt_of_lt_of_le (weightQuot_pos hlc_pos p) ht.1
    rw [associatedFun_apply]
    refine le_antisymm (iSup_le fun q ↦ ?_) ?_
    · have hMq : 0 < logConvexMinorant M q := isPosSeq_iff.mp hlc_pos q
      rw [← ENNReal.ofReal_pow ht_pos.le q, ← ENNReal.ofReal_mul h0_pos.le,
        ← ENNReal.ofReal_div_of_pos hMq,
        ENNReal.log_ofReal_of_pos (div_pos (mul_pos h0_pos (pow_pos ht_pos q)) hMq),
        EReal.coe_le_coe_iff]
      refine Real.log_le_log (div_pos (mul_pos h0_pos (pow_pos ht_pos q)) hMq) ?_
      rcases lt_trichotomy q p with hqp | rfl | hpq
      · have hprod : logConvexMinorant M p / logConvexMinorant M q ≤ t ^ (p - q) := by
          rw [div_eq_prod_weightQuot_Icc hlc_pos hqp.le]
          calc ∏ i ∈ Finset.Icc (q + 1) p, Ultradifferentiable.weightQuot (logConvexMinorant M) i
              ≤ ∏ _i ∈ Finset.Icc (q + 1) p, t :=
                Finset.prod_le_prod₀ (fun i _ ↦ (weightQuot_pos hlc_pos i).le) fun i hi ↦
                  (hmono (Set.mem_Ici.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)) hp
                    (Finset.mem_Icc.mp hi).2).trans ht.1
            _ = t ^ (p - q) := by
                rw [Finset.prod_const, Nat.card_Icc, show p + 1 - (q + 1) = p - q by omega]
        have hpow : t ^ p = t ^ q * t ^ (p - q) := by rw [← pow_add, Nat.add_sub_of_le hqp.le]
        rw [div_le_div_iff₀ hMq hMp]
        calc (logConvexMinorant M 0 * t ^ q) * logConvexMinorant M p
            = logConvexMinorant M 0 * t ^ q *
                ((logConvexMinorant M p / logConvexMinorant M q) * logConvexMinorant M q) := by
              rw [div_mul_cancel₀ _ hMq.ne']
          _ ≤ logConvexMinorant M 0 * t ^ q * (t ^ (p - q) * logConvexMinorant M q) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hMq.le) (by positivity)
          _ = (logConvexMinorant M 0 * t ^ p) * logConvexMinorant M q := by rw [hpow]; ring
      · exact le_rfl
      · have hprod : t ^ (q - p) ≤ logConvexMinorant M q / logConvexMinorant M p := by
          rw [div_eq_prod_weightQuot_Icc hlc_pos hpq.le]
          calc t ^ (q - p) = ∏ _i ∈ Finset.Icc (p + 1) q, t := by
                rw [Finset.prod_const, Nat.card_Icc, show q + 1 - (p + 1) = q - p by omega]
            _ ≤ ∏ i ∈ Finset.Icc (p + 1) q,
                  Ultradifferentiable.weightQuot (logConvexMinorant M) i :=
                Finset.prod_le_prod₀ (fun _ _ ↦ ht_pos.le) fun i hi ↦
                  ht.2.trans (hmono (by simp)
                    (Set.mem_Ici.mpr (by have := (Finset.mem_Icc.mp hi).1; omega))
                    (Finset.mem_Icc.mp hi).1)
        have hpow : t ^ q = t ^ p * t ^ (q - p) := by rw [← pow_add, Nat.add_sub_of_le hpq.le]
        rw [div_le_div_iff₀ hMq hMp]
        calc (logConvexMinorant M 0 * t ^ q) * logConvexMinorant M p
            = logConvexMinorant M 0 * (t ^ p * t ^ (q - p)) * logConvexMinorant M p := by rw [hpow]
          _ ≤ logConvexMinorant M 0 *
                (t ^ p * (logConvexMinorant M q / logConvexMinorant M p)) *
                logConvexMinorant M p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hprod (pow_nonneg ht_pos.le p)) h0_pos.le) hMp.le
          _ = (logConvexMinorant M 0 * t ^ p) * logConvexMinorant M q := by
              field_simp [hMp.ne']
    · refine le_iSup_of_le p ?_
      rw [← ENNReal.ofReal_pow ht_pos.le p, ← ENNReal.ofReal_mul h0_pos.le,
        ← ENNReal.ofReal_div_of_pos hMp,
        ENNReal.log_ofReal_of_pos (div_pos (mul_pos h0_pos (pow_pos ht_pos p)) hMp)]

/-! ### Example 4.3: Exponential almost-affine and linear weight sequences -/

/-- Weight-sequence counterpart `M_p = exp(almostAffineSeq1 c p)` from Example 4.3(i), satisfying
`M_0 = 1`, `M_1 = exp(-1)`, and `M_p = exp(c * p)` for `p ≥ 2`. -/
noncomputable def expAlmostAffineSeq1 (c : ℝ) (p : ℕ) : ℝ :=
  Real.exp (almostAffineSeq1 c p)

theorem expAlmostAffineSeq1_def (c : ℝ) :
    expAlmostAffineSeq1 c = fun p : ℕ ↦ Real.exp (almostAffineSeq1 c p) := by rfl

@[simp, grind =]
theorem expAlmostAffineSeq1_apply (c : ℝ) (p : ℕ) :
    expAlmostAffineSeq1 c p = Real.exp (almostAffineSeq1 c p) := by rfl

theorem expAlmostAffineSeq1_zero (c : ℝ) : expAlmostAffineSeq1 c 0 = 1 := by simp

theorem expAlmostAffineSeq1_one (c : ℝ) : expAlmostAffineSeq1 c 1 = Real.exp (-1) := by simp

theorem expAlmostAffineSeq1_of_two_le (c : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    expAlmostAffineSeq1 c p = Real.exp (c * (p : ℝ)) := by
  rw [expAlmostAffineSeq1_apply, almostAffineSeq1_of_two_le c hp]

/-- Strict positivity of `expAlmostAffineSeq1 c`. -/
theorem isPosSeq_expAlmostAffineSeq1 (c : ℝ) : IsPosSeq (expAlmostAffineSeq1 c) :=
  isPosSeq_iff.mpr fun _ ↦ Real.exp_pos _

/-- For `c ≥ 0`, `weightRootInf (expAlmostAffineSeq1 c) = ENNReal.ofReal (Real.exp (-1))`. -/
theorem weightRootInf_expAlmostAffineSeq1 {c : ℝ} (hc : 0 ≤ c) :
    weightRootInf (expAlmostAffineSeq1 c) = ENNReal.ofReal (Real.exp (-1)) := by
  rw [weightRootInf_def]
  refine le_antisymm (iInf_le_of_le ⟨1, Nat.one_pos⟩ ?_) (le_iInf fun ⟨p, hp⟩ ↦ ?_)
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp) with rfl | hp2
    · simp
    · rw [expAlmostAffineSeq1_zero, div_one, expAlmostAffineSeq1_of_two_le c hp2,
        ← Real.exp_mul, show c * (p : ℝ) * ((p : ℝ)⁻¹) = c by
          field_simp [(Nat.cast_pos.mpr hp).ne']]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- For any `c : ℝ`, `weightRootLiminf (expAlmostAffineSeq1 c) = ENNReal.ofReal (Real.exp c)`. -/
theorem weightRootLiminf_expAlmostAffineSeq1 (c : ℝ) :
    weightRootLiminf (expAlmostAffineSeq1 c) = ENNReal.ofReal (Real.exp c) := by
  have hlog : Real.log ∘ expAlmostAffineSeq1 c = almostAffineSeq1 c := by
    ext p; simp [Real.log_exp]
  rw [← exp_slopeLiminf_log (isPosSeq_expAlmostAffineSeq1 c), hlog,
    slopeLiminf_almostAffineSeq1, EReal.exp_coe]

/-- Strict separation `M_inf < M_ι` for `expAlmostAffineSeq1 c` (`c ≥ 0`). -/
theorem weightRootInf_lt_weightRootLiminf_expAlmostAffineSeq1 {c : ℝ} (hc : 0 ≤ c) :
    weightRootInf (expAlmostAffineSeq1 c) < weightRootLiminf (expAlmostAffineSeq1 c) := by
  rw [weightRootInf_expAlmostAffineSeq1 hc, weightRootLiminf_expAlmostAffineSeq1]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos c)).mpr (Real.exp_lt_exp.mpr (by linarith))

/-- Log-convex minorant of `expAlmostAffineSeq1 c` for `c ≥ 0`: equals `1` at `0`, `e⁻¹` at `1`,
and `exp(c(p - 1) - 1) < M_p` for all `p ≥ 2`. -/
theorem logConvexMinorant_expAlmostAffineSeq1 {c : ℝ} (hc : 0 ≤ c) :
    logConvexMinorant (expAlmostAffineSeq1 c) 0 = 1 ∧
      logConvexMinorant (expAlmostAffineSeq1 c) 1 = Real.exp (-1) ∧
      (∀ p : ℕ, 2 ≤ p →
        logConvexMinorant (expAlmostAffineSeq1 c) p = Real.exp (c * ((p : ℝ) - 1) - 1)) ∧
      (∀ p : ℕ, 2 ≤ p →
        logConvexMinorant (expAlmostAffineSeq1 c) p < expAlmostAffineSeq1 c p) := by
  have hpos := isPosSeq_expAlmostAffineSeq1 c
  have hι : 0 < weightRootLiminf (expAlmostAffineSeq1 c) := by
    rw [weightRootLiminf_expAlmostAffineSeq1]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos c)
  have hlog : Real.log ∘ expAlmostAffineSeq1 c = almostAffineSeq1 c := by
    ext p; simp [Real.log_exp]
  refine ⟨logConvexMinorant_zero_eq hpos |>.trans (expAlmostAffineSeq1_zero c), ?_, ?_, ?_⟩
  · rw [logConvexMinorant_eq_exp_convexMinorant_log hpos hι 1, hlog,
      convexMinorant_almostAffineSeq1_one hc]
  · intro p hp
    rw [logConvexMinorant_eq_exp_convexMinorant_log hpos hι p, hlog,
      convexMinorant_almostAffineSeq1_of_two_le hc hp]
  · intro p hp
    rw [logConvexMinorant_eq_exp_convexMinorant_log hpos hι p, hlog, expAlmostAffineSeq1_apply]
    exact Real.exp_lt_exp.mpr (convexMinorant_almostAffineSeq1_lt_of_two_le hc hp)

/-- For `c ≥ 0` and `0 ≤ s ≤ exp (-1)`, `associatedFun (expAlmostAffineSeq1 c) s = 0` (and
`traceAssociatedFun (expAlmostAffineSeq1 c) s = 0`). -/
theorem associatedFun_expAlmostAffineSeq1_of_le {c : ℝ} (hc : 0 ≤ c) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ Real.exp (-1)) :
    associatedFun (expAlmostAffineSeq1 c) s = 0 ∧
      traceAssociatedFun (expAlmostAffineSeq1 c) s = 0 := by
  have hpos := isPosSeq_expAlmostAffineSeq1 c
  have hι : 0 < weightRootLiminf (expAlmostAffineSeq1 c) := by
    rw [weightRootLiminf_expAlmostAffineSeq1]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos c)
  have hass := associatedFun_eq_zero_of_le_weightRootInf hpos hι hs0
    (by rw [weightRootInf_expAlmostAffineSeq1 hc]; exact ENNReal.ofReal_le_ofReal hs1)
  have htr : traceAssociatedFun (expAlmostAffineSeq1 c) s = 0 := by
    rwa [← associatedFun_eq_traceAssociatedFun_of_zero_eq_one hpos (expAlmostAffineSeq1_zero c)]
  exact ⟨hass, htr⟩

/-- For `c ≥ 0` and `exp (-1) < s ≤ exp c` (i.e. `M_inf < s ≤ M_ι`),
`0 < associatedFun (expAlmostAffineSeq1 c) s` (with exact value `log s + 1`, and `c + 1` at
`s = exp c`). -/
theorem associatedFun_expAlmostAffineSeq1_pos_on_Ioc {c : ℝ} (hc : 0 ≤ c) {s : ℝ}
    (hs1 : Real.exp (-1) < s) (hs2 : s ≤ Real.exp c) :
    associatedFun (expAlmostAffineSeq1 c) s = ((Real.log s + 1 : ℝ) : EReal) ∧
      0 < associatedFun (expAlmostAffineSeq1 c) s := by
  have hpos := isPosSeq_expAlmostAffineSeq1 c
  have hs0 : 0 < s := (Real.exp_pos (-1)).trans hs1
  have hlog : Real.log ∘ expAlmostAffineSeq1 c = almostAffineSeq1 c := by
    ext p; simp [Real.log_exp]
  have heq : associatedFun (expAlmostAffineSeq1 c) s = ((Real.log s + 1 : ℝ) : EReal) := by
    conv_lhs =>
      rw [associatedFun_eq_traceAssociatedFun_of_zero_eq_one hpos (expAlmostAffineSeq1_zero c),
        ← Real.exp_log hs0, ← traceFun_log_eq_traceAssociatedFun hpos (Real.log s), hlog]
    rcases eq_or_lt_of_le hs2 with rfl | hs_lt
    · simp only [Real.log_exp, traceFun_apply]
      refine le_antisymm (iSup_le fun p ↦ ?_) ?_
      · match p with
        | 0 =>
          simp only [Nat.cast_zero, zero_mul, almostAffineSeq1_zero, sub_zero, EReal.coe_zero]
          exact EReal.coe_nonneg.mpr (by linarith)
        | 1 =>
          simp only [Nat.cast_one, one_mul, almostAffineSeq1_one]
          rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
        | n + 2 =>
          rw [almostAffineSeq1_of_two_le c (by omega), ← EReal.coe_natCast, ← EReal.coe_mul,
            ← EReal.coe_sub, EReal.coe_le_coe_iff]
          linarith
      · refine le_iSup_of_le 1 ?_
        simp only [Nat.cast_one, one_mul, almostAffineSeq1_one]
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
    · have hk_lt : Real.log s < c := by
        rw [← Real.log_exp c]; exact Real.log_lt_log hs0 hs_lt
      have hk_sl : (Real.log s : EReal) < slopeLiminf (almostAffineSeq1 c) := by
        rw [slopeLiminf_almostAffineSeq1, EReal.coe_lt_coe_iff]; exact hk_lt
      have hnb : traceFun (almostAffineSeq1 c) (Real.log s : EReal) ≠ ⊥ :=
        ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (neg_zero_term_le_traceFun _ _)
      have hlt := traceFun_lt_top_of_lt_slopeLiminf hk_sl
      rw [← EReal.coe_toReal hlt.ne hnb, traceFun_almostAffineSeq1_toReal_of_lt hk_lt,
        EReal.coe_eq_coe_iff]
      have h1 : -1 < Real.log s := by
        rw [← Real.log_exp (-1)]; exact Real.log_lt_log (Real.exp_pos _) hs1
      exact max_eq_right (by linarith)
  have h1 : -1 < Real.log s := by
    rw [← Real.log_exp (-1)]; exact Real.log_lt_log (Real.exp_pos _) hs1
  refine ⟨heq, ?_⟩
  rw [heq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  linarith

/-- For `c ≥ 0`, `(associatedFun (expAlmostAffineSeq1 c) s).toReal → c + 1` as
`s → (Real.exp c)⁻`. -/
theorem tendsto_associatedFun_expAlmostAffineSeq1_nhdsLT {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun s : ℝ ↦ (associatedFun (expAlmostAffineSeq1 c) s).toReal)
      (𝓝[<] (Real.exp c)) (𝓝 (c + 1)) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ Real.log s + 1) (Real.exp c) :=
    (Real.continuousAt_log (Real.exp_pos c).ne').add continuousAt_const
  have hval : Real.log (Real.exp c) + 1 = c + 1 := by rw [Real.log_exp]
  have htend : Tendsto (fun s : ℝ ↦ Real.log s + 1) (𝓝[<] (Real.exp c)) (𝓝 (c + 1)) := by
    rw [← hval]
    exact hcont.continuousWithinAt
  refine htend.congr' ?_
  have hlt : Real.exp (-1) < Real.exp c := Real.exp_lt_exp.mpr (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
  rw [(associatedFun_expAlmostAffineSeq1_pos_on_Ioc hc hs.1 hs.2.le).1, EReal.toReal_coe]

/-- Counterexample showing `weightRootInf` cannot be replaced by `weightRootLiminf` in
`associatedFun_eq_zero_of_le_weightRootInf` (Example 4.3). -/
theorem not_associatedFun_eq_zero_of_le_weightRootLiminf :
    ¬ ∀ M : ℕ → ℝ, IsPosSeq M → 0 < weightRootLiminf M →
      ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t ≤ weightRootLiminf M → associatedFun M t = 0 := by
  intro h
  have hM := isPosSeq_expAlmostAffineSeq1 0
  have hι : 0 < weightRootLiminf (expAlmostAffineSeq1 0) := by
    rw [weightRootLiminf_expAlmostAffineSeq1, Real.exp_zero, ENNReal.ofReal_one]
    exact zero_lt_one
  have hle : ENNReal.ofReal 1 ≤ weightRootLiminf (expAlmostAffineSeq1 0) := by
    rw [weightRootLiminf_expAlmostAffineSeq1, Real.exp_zero]
  have hz := h (expAlmostAffineSeq1 0) hM hι 1 zero_le_one hle
  have hpos := (associatedFun_expAlmostAffineSeq1_pos_on_Ioc (c := 0) le_rfl
    (Real.exp_lt_one_iff.mpr (by norm_num)) (by simp)).2
  rw [hz] at hpos
  exact lt_irrefl 0 hpos

/-- Exponential linear sequence `M_p = exp(c * p)` (`exp(linearSeq c p)`) from Example 4.3(ii),
satisfying `M_inf = M_ι = exp c` and `M^{lc} = M`. -/
noncomputable def expLinearSeq (c : ℝ) (p : ℕ) : ℝ :=
  Real.exp (linearSeq c p)

theorem expLinearSeq_def (c : ℝ) :
    expLinearSeq c = fun p : ℕ ↦ Real.exp (linearSeq c p) := by rfl

@[simp, grind =]
theorem expLinearSeq_apply (c : ℝ) (p : ℕ) :
    expLinearSeq c p = Real.exp (linearSeq c p) := by rfl

theorem expLinearSeq_zero (c : ℝ) : expLinearSeq c 0 = 1 := by simp

theorem expLinearSeq_one (c : ℝ) : expLinearSeq c 1 = Real.exp c := by simp

/-- Strict positivity of `expLinearSeq c`. -/
theorem isPosSeq_expLinearSeq (c : ℝ) : IsPosSeq (expLinearSeq c) :=
  isPosSeq_iff.mpr fun _ ↦ Real.exp_pos _

/-- `weightRootInf (expLinearSeq c) = ENNReal.ofReal (Real.exp c) =`
`weightRootLiminf (expLinearSeq c)` and `logConvexMinorant (expLinearSeq c) = expLinearSeq c`. -/
theorem logConvexMinorant_expLinearSeq (c : ℝ) :
    weightRootInf (expLinearSeq c) = ENNReal.ofReal (Real.exp c) ∧
      weightRootLiminf (expLinearSeq c) = ENNReal.ofReal (Real.exp c) ∧
      IsLogConvexWeightSeq (expLinearSeq c) ∧
      logConvexMinorant (expLinearSeq c) = expLinearSeq c := by
  have hpos := isPosSeq_expLinearSeq c
  have hlog : Real.log ∘ expLinearSeq c = linearSeq c := by
    ext p; simp [Real.log_exp]
  have hinf : weightRootInf (expLinearSeq c) = ENNReal.ofReal (Real.exp c) := by
    rw [weightRootInf_def]
    refine le_antisymm (iInf_le_of_le ⟨1, Nat.one_pos⟩ ?_) (le_iInf fun ⟨p, hp⟩ ↦ ?_)
    · simp [expLinearSeq_apply, linearSeq_apply]
    · simp only [expLinearSeq_apply, linearSeq_apply, Nat.cast_zero, mul_zero, Real.exp_zero,
        div_one, ← Real.exp_mul]
      rw [show c * (p : ℝ) * ((p : ℝ)⁻¹) = c by field_simp [(Nat.cast_pos.mpr hp).ne']]
  have hι : weightRootLiminf (expLinearSeq c) = ENNReal.ofReal (Real.exp c) := by
    rw [← exp_slopeLiminf_log hpos, hlog, slopeLiminf_linearSeq, EReal.exp_coe]
  have hlc : IsLogConvexWeightSeq (expLinearSeq c) := by
    rw [← isConvexSeq_log_iff_isLogConvexWeightSeq hpos, hlog]
    exact isConvexSeq_linearSeq c
  exact ⟨hinf, hι, hlc, (logConvexMinorant_eq_self_iff hpos).mpr hlc⟩

/-- For `expLinearSeq c`, `associatedFun (expLinearSeq c)` vanishes on `[0, exp c]` and equals
`⊤` on `(exp c, +∞)`. -/
theorem associatedFun_expLinearSeq (c : ℝ) :
    (∀ s : ℝ, 0 ≤ s → s ≤ Real.exp c → associatedFun (expLinearSeq c) s = 0) ∧
      (∀ s : ℝ, Real.exp c < s → associatedFun (expLinearSeq c) s = ⊤) := by
  have hpos := isPosSeq_expLinearSeq c
  have ⟨hinf, hι, _, _⟩ := logConvexMinorant_expLinearSeq c
  have hι_pos : 0 < weightRootLiminf (expLinearSeq c) := by
    rw [hι]; exact ENNReal.ofReal_pos.mpr (Real.exp_pos c)
  have hι_top : weightRootLiminf (expLinearSeq c) < ⊤ := by
    rw [hι]; exact ENNReal.ofReal_lt_top
  refine ⟨fun s hs0 hsc ↦ ?_, fun s hs ↦ ?_⟩
  · exact associatedFun_eq_zero_of_le_weightRootInf hpos hι_pos hs0
      (by rw [hinf]; exact ENNReal.ofReal_le_ofReal hsc)
  · exact associatedFun_eq_top_of_weightRootLiminf_lt hpos hι_top
      (by rw [hι]; exact (ENNReal.ofReal_lt_ofReal_iff ((Real.exp_pos c).trans hs)).mpr hs)

end

end Papers.arxiv_2307_07902
