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

public import Papers.arxiv_2307_07902.AssociatedFunctions
public import Papers.arxiv_2307_07902.ConvexMinorant
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Log-Convex Minorants and Comparison with Mandelbrojt's Construction

Formalization of Sections 3.2 and 3.3 of Gerhard Schindl, *"On the regularization of sequences and
associated weight functions"* (`arXiv:2307.07902v3`), under standard Lean axioms.

## Main declarations

* Exponential–logarithmic bridge and Komatsu formula (Section 3.2):
  `ennrealLog_weightRootLiminf`, `logConvexMinorant_eq_exp_convexMinorant_log`,
  `traceFun_log_eq_traceAssociatedFun`, `associatedFun_eq_log_zero_add_traceAssociatedFun`,
  `traceAssociatedFun_nonneg_iff`, `traceAssociatedFun_lt_zero_of_one_lt_zero`,
  `logConvexMinorant_eq_associatedWeightSeq`, `traceAssociatedFun_logConvexMinorant`,
  `associatedFun_logConvexMinorant`, `logConvexMinorant_contactIndex`.
* Comparison with Mandelbrojt's associated function and dual sequence (Section 3.3):
  `associatedFun_eq_log_zero_add_mandelbrojtAssociatedFun`,
  `traceAssociatedFun_eq_mandelbrojtAssociatedFun`, `inLCClass_associatedFun_eq_mandelbrojt`,
  `mandelbrojtAssociatedFun_zero`, `tendsto_mandelbrojtAssociatedFun_nhdsGT_zero`,
  `mandelbrojtAssociatedFun_neg_near_zero`,
  `mandelbrojtWeightSeq_eq_exp_iSup_nonneg`, `isLogConvexWeightSeq_mandelbrojtWeightSeq`,
  `mandelbrojtWeightSeq_le`, `mandelbrojtWeightSeq_eq_of_one_le_weightQuot`,
  `doubleUnderline_eq_of_inLCClass_one`.
* First-quadrant normalization and counterexample (Section 3.3):
  `firstQuadCounterexSeq`, `mandelbrojtWeightSeq_firstQuadCounterexSeq_zero_ne`,
  `normFirstQuadSeq`, `strongWeightSeqEquiv_normFirstQuadSeq`,
  `associatedFun_sub_le_of_strongWeightSeqEquiv`, `exists_normFirstQuadSeq_inLCClass`.

## Source correspondence

* `arXiv:2307.07902v3`, Section 3.2: exponential–logarithmic minorant bridge,
  Braun–Meise–Taylor sign characterization, Komatsu's `(3.2)`, and Remark 3.1.
* `arXiv:2307.07902v3`, Section 3.3: Lemma 3.2, Corollary 3.3, Mandelbrojt dual sequence `M̲̲`,
  Corollary 3.4, normalization counterexample, and Proposition 3.5.
-/

namespace Papers.arxiv_2307_07902

open Filter Topology
open scoped ENNReal

public section

/-! ### Section 3.2: Log-convex minorant via exponential transformation -/

/-- For a positive sequence `M`, `ENNReal.log (weightRootLiminf M)` equals
`slopeLiminf (Real.log ∘ M)`. -/
theorem ennrealLog_weightRootLiminf {M : ℕ → ℝ} (hM : IsPosSeq M) :
    ENNReal.log (weightRootLiminf M) = slopeLiminf (Real.log ∘ M) := by
  rw [weightRootLiminf_def, slopeLiminf_def]
  have hord := (OrderIso.apply_bliminf ENNReal.logOrderIso (f := atTop)
    (u := fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹))) (p := fun _ ↦ True)).symm
  simp only [Function.comp_def, Filter.bliminf_true, ENNReal.logOrderIso_apply] at hord
  rw [← hord]
  refine Filter.liminf_congr (Filter.Eventually.of_forall fun p ↦ ?_)
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have hrp : 0 < (M p) ^ ((p : ℝ)⁻¹) := Real.rpow_pos_of_pos hMp _
  simp only [Function.comp_def]
  rw [ENNReal.log_ofReal_of_pos hrp, Real.log_rpow hMp, inv_mul_eq_div]

/-- For a positive sequence `M`, `EReal.exp (slopeLiminf (Real.log ∘ M)) = weightRootLiminf M`. -/
theorem exp_slopeLiminf_log {M : ℕ → ℝ} (hM : IsPosSeq M) :
    EReal.exp (slopeLiminf (Real.log ∘ M)) = weightRootLiminf M := by
  rw [← ennrealLog_weightRootLiminf hM, ENNReal.exp_log]

/-- For a positive sequence `M`, `slopeLiminf (Real.log ∘ M) ≠ ⊥ ↔ 0 < weightRootLiminf M`. -/
theorem slopeLiminf_log_ne_bot_iff {M : ℕ → ℝ} (hM : IsPosSeq M) :
    slopeLiminf (Real.log ∘ M) ≠ ⊥ ↔ 0 < weightRootLiminf M := by
  rw [← ennrealLog_weightRootLiminf hM, ne_eq, ENNReal.log_eq_bot_iff, pos_iff_ne_zero]

/-- For a positive sequence `M`, `slopeLiminf (Real.log ∘ M) = ⊥ ↔ weightRootLiminf M = 0`. -/
theorem slopeLiminf_log_eq_bot_iff {M : ℕ → ℝ} (hM : IsPosSeq M) :
    slopeLiminf (Real.log ∘ M) = ⊥ ↔ weightRootLiminf M = 0 := by
  rw [← ennrealLog_weightRootLiminf hM, ENNReal.log_eq_bot_iff]

/-- For a positive sequence `M`, `IsProperWeight M` is equivalent to
`lim_{p → +∞} log (M p) / p = +∞`. -/
theorem isProperWeight_iff_tendsto_log_div_atTop {M : ℕ → ℝ} (hM : IsPosSeq M) :
    Ultradifferentiable.IsProperWeight M ↔
      Tendsto (fun p : ℕ ↦ (Real.log ∘ M) p / (p : ℝ)) atTop atTop := by
  rw [Ultradifferentiable.isProperWeight_iff]
  have heq : (fun p : ℕ ↦ (Real.log ∘ M) p / (p : ℝ)) =
      fun p : ℕ ↦ Real.log ((M p) ^ ((p : ℝ)⁻¹)) := by
    ext p
    simp only [Function.comp_def]
    rw [Real.log_rpow (isPosSeq_iff.mp hM p), inv_mul_eq_div]
  rw [heq]
  constructor
  · intro ht
    exact Real.tendsto_log_atTop.comp ht
  · intro ht
    refine (Real.tendsto_exp_atTop.comp ht).congr fun p ↦ ?_
    exact Real.exp_log (Real.rpow_pos_of_pos (isPosSeq_iff.mp hM p) _)

/-- For a positive sequence `M`, `IsProperWeight M` is equivalent to `weightRootLiminf M = ⊤`. -/
theorem isProperWeight_iff_weightRootLiminf_eq_top {M : ℕ → ℝ} (hM : IsPosSeq M) :
    Ultradifferentiable.IsProperWeight M ↔ weightRootLiminf M = ⊤ := by
  constructor
  · intro hp
    have hfin : ∀ t : ℝ, 0 ≤ t → associatedFun M t < ⊤ :=
      fun t ht ↦ associatedFun_lt_top_of_isProperWeight hM hp ht
    by_contra hne
    have hlt := lt_top_iff_ne_top.mpr hne
    let t : ℝ := (weightRootLiminf M).toReal + 1
    have ht : weightRootLiminf M < ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_toReal hne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by dsimp [t]; linarith)
    exact (hfin t (by positivity)).ne (associatedFun_eq_top_of_weightRootLiminf_lt hM hlt ht)
  · intro htop
    rw [Ultradifferentiable.isProperWeight_iff, tendsto_atTop_atTop]
    intro b
    have hlt : ENNReal.ofReal (max b 0) < weightRootLiminf M := htop ▸ ENNReal.ofReal_lt_top
    rw [weightRootLiminf_def, Filter.liminf_eq, lt_sSup_iff] at hlt
    rcases hlt with ⟨_, hr_ev, hr_gt⟩
    rcases eventually_atTop.mp hr_ev with ⟨N, hN⟩
    refine ⟨N, fun p hp ↦ ?_⟩
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (Real.rpow_pos_of_pos (isPosSeq_iff.mp hM p) _).le).mp (hr_gt.le.trans (hN p hp))
    exact (le_max_left b 0).trans hreal

/-- If `M` is positive and `0 < weightRootLiminf M`, then `logConvexMinorant M` is positive. -/
theorem isPosSeq_logConvexMinorant_of_weightRootLiminf_pos {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) : IsPosSeq (logConvexMinorant M) :=
  logConvexMinorant_pos_of_weightRootInf_pos hM ((weightRootLiminf_pos_iff hM).mp hι)

/-- For a positive sequence `M`, `Real.log ∘ M` is convex iff `M` is log-convex. -/
theorem isConvexSeq_log_iff_isLogConvexWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M) :
    IsConvexSeq (Real.log ∘ M) ↔ IsLogConvexWeightSeq M := by
  rw [isPosSeq_iff] at hM
  rw [isConvexSeq_iff, isLogConvexWeightSeq_iff]
  refine forall₂_congr fun p _ ↦ ?_
  simp only [Function.comp_def]
  rw [show (2 : ℝ) * Real.log (M p) = Real.log (M p ^ 2) by rw [Real.log_pow]; norm_num,
    ← Real.log_mul (hM (p - 1)).ne' (hM (p + 1)).ne',
    Real.log_le_log_iff (pow_pos (hM p) 2) (mul_pos (hM (p - 1)) (hM (p + 1)))]

/-- Exponential–logarithmic transformation: under `IsPosSeq M` and `0 < weightRootLiminf M`,
`logConvexMinorant M p = Real.exp (convexMinorant (Real.log ∘ M) p)`. -/
theorem logConvexMinorant_eq_exp_convexMinorant_log {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) (p : ℕ) :
    logConvexMinorant M p = Real.exp (convexMinorant (Real.log ∘ M) p) := by
  have hsl : slopeLiminf (Real.log ∘ M) ≠ ⊥ := (slopeLiminf_log_ne_bot_iff hM).mpr hι
  have hlc_pos : IsPosSeq (logConvexMinorant M) :=
    isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι
  refine le_antisymm ?_ ?_
  · let b : ℕ → ℝ := Real.log ∘ logConvexMinorant M
    have hb_conv : IsConvexSeq b :=
      (isConvexSeq_log_iff_isLogConvexWeightSeq hlc_pos).mpr
        (isLogConvexWeightSeq_logConvexMinorant hM)
    have hb_le : ∀ q : ℕ, b q ≤ (Real.log ∘ M) q := fun q ↦ by
      simp only [b, Function.comp_def]
      exact Real.log_le_log (isPosSeq_iff.mp hlc_pos q) (logConvexMinorant_le hM q)
    have hbp := le_convexMinorant hb_conv hb_le p
    rw [← Real.exp_log (isPosSeq_iff.mp hlc_pos p)]
    exact Real.exp_le_exp.mpr hbp
  · let L : ℕ → ℝ := fun q ↦ Real.exp (convexMinorant (Real.log ∘ M) q)
    have hL0 : ∀ q : ℕ, 0 ≤ L q := fun q ↦ (Real.exp_pos _).le
    have hLlc : IsLogConvexWeightSeq L := by
      rw [← isConvexSeq_log_iff_isLogConvexWeightSeq (isPosSeq_iff.mpr fun q ↦ Real.exp_pos _)]
      simpa [L, Function.comp_def] using isConvexSeq_convexMinorant hsl
    have hLM : ∀ q : ℕ, L q ≤ M q := fun q ↦ by
      dsimp only [L]
      rw [← Real.exp_log (isPosSeq_iff.mp hM q)]
      exact Real.exp_le_exp.mpr (convexMinorant_le hsl q)
    exact le_logConvexMinorant hL0 hLlc hLM p

/-- If `M` is positive and `IsProperWeight M`, then `logConvexMinorant M` also satisfies
`IsProperWeight`. -/
theorem isProperWeight_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    Ultradifferentiable.IsProperWeight (logConvexMinorant M) := by
  have hι : 0 < weightRootLiminf M := by
    rw [(isProperWeight_iff_weightRootLiminf_eq_top hM).mp hp]; exact bot_lt_top
  have hlc_pos := isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι
  rw [isProperWeight_iff_tendsto_log_div_atTop hlc_pos]
  have heq : (fun p : ℕ ↦ (Real.log ∘ logConvexMinorant M) p / (p : ℝ)) =
      fun p : ℕ ↦ convexMinorant (Real.log ∘ M) p / (p : ℝ) := by
    ext p
    simp only [Function.comp_def, logConvexMinorant_eq_exp_convexMinorant_log hM hι p,
      Real.log_exp]
  rw [heq]
  exact tendsto_convexMinorant_div_atTop ((isProperWeight_iff_tendsto_log_div_atTop hM).mp hp)

/-- Logarithmic trace bridge in `EReal`: for any positive sequence `M` and `k : ℝ`,
`traceFun (Real.log ∘ M) k = traceAssociatedFun M (Real.exp k)`. -/
theorem traceFun_log_eq_traceAssociatedFun {M : ℕ → ℝ} (hM : IsPosSeq M) (k : ℝ) :
    traceFun (Real.log ∘ M) (k : EReal) = traceAssociatedFun M (Real.exp k) := by
  rw [traceFun_apply, traceAssociatedFun_apply]
  refine iSup_congr fun p ↦ ?_
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have hpos : 0 < (Real.exp k) ^ p / M p := div_pos (pow_pos (Real.exp_pos k) p) hMp
  rw [← ENNReal.ofReal_pow (Real.exp_pos k).le p, ← ENNReal.ofReal_div_of_pos hMp,
    ENNReal.log_ofReal_of_pos hpos, Real.log_div (pow_pos (Real.exp_pos k) p).ne' hMp.ne',
    Real.log_pow, Real.log_exp, Function.comp_def, EReal.coe_sub, EReal.coe_mul,
    EReal.coe_natCast]

/-- Logarithmic trace bridge in `ℝ`: `(traceFun (Real.log ∘ M) k).toReal` equals
`(traceAssociatedFun M (Real.exp k)).toReal`. -/
theorem traceFun_log_toReal_eq_traceAssociatedFun_toReal {M : ℕ → ℝ} (hM : IsPosSeq M) (k : ℝ) :
    (traceFun (Real.log ∘ M) (k : EReal)).toReal =
      (traceAssociatedFun M (Real.exp k)).toReal := by
  rw [traceFun_log_eq_traceAssociatedFun hM k]

/-- Value `traceAssociatedFun M 0 = -Real.log (M 0)` (corresponding to `traceFun (log ∘ M) ⊥`). -/
theorem traceAssociatedFun_zero {M : ℕ → ℝ} (hM : IsPosSeq M) :
    traceAssociatedFun M 0 = ((-Real.log (M 0) : ℝ) : EReal) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  rw [traceAssociatedFun_apply]
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · rcases p with _ | n
    · simp only [pow_zero, ENNReal.ofReal_zero, one_div]
      rw [← ENNReal.ofReal_inv_of_pos hM0, ENNReal.log_ofReal_of_pos (inv_pos.mpr hM0),
        Real.log_inv]
    · simp [zero_pow (Nat.succ_ne_zero n)]
  · refine le_trans ?_ (le_iSup (fun p : ℕ ↦
      ENNReal.log (ENNReal.ofReal 0 ^ p / ENNReal.ofReal (M p))) 0)
    simp only [pow_zero, ENNReal.ofReal_zero, one_div]
    rw [← ENNReal.ofReal_inv_of_pos hM0, ENNReal.log_ofReal_of_pos (inv_pos.mpr hM0), Real.log_inv]

/-- At `k = ⊥`, `traceFun (Real.log ∘ M) ⊥ = traceAssociatedFun M 0`. -/
theorem traceFun_log_bot {M : ℕ → ℝ} (hM : IsPosSeq M) :
    traceFun (Real.log ∘ M) ⊥ = traceAssociatedFun M 0 := by
  rw [traceFun_bot, traceAssociatedFun_zero hM]; rfl

/-- Additive shift between `associatedFun` and `traceAssociatedFun`: for any positive sequence `M`
and `s ≥ 0`, `associatedFun M s = (Real.log (M 0) : EReal) + traceAssociatedFun M s`. -/
theorem associatedFun_eq_log_zero_add_traceAssociatedFun {M : ℕ → ℝ} (hM : IsPosSeq M)
    {s : ℝ} (_hs : 0 ≤ s) :
    associatedFun M s = (Real.log (M 0) : EReal) + traceAssociatedFun M s := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hlog : traceAssociatedFun M s = associatedFun M s - (Real.log (M 0) : EReal) := by
    rw [traceAssociatedFun_apply, associatedFun_apply, ← EReal.iSup_sub_coe]
    refine iSup_congr fun p ↦ ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ENNReal.log_mul_add (x := ENNReal.ofReal (M 0)),
      ENNReal.log_ofReal_of_pos hM0, add_comm (Real.log (M 0) : EReal) _,
      EReal.add_sub_cancel_right]
  exact ((EReal.sub_coe_eq_iff_eq_add_coe).mp hlog.symm).trans (add_comm _ _)

/-- If `M 0 = 1`, then `associatedFun M = traceAssociatedFun M`. -/
theorem associatedFun_eq_traceAssociatedFun_of_zero_eq_one {M : ℕ → ℝ} (hM : IsPosSeq M)
    (h0 : M 0 = 1) :
    associatedFun M = traceAssociatedFun M := by
  ext s
  by_cases hs : 0 ≤ s
  · rw [associatedFun_eq_log_zero_add_traceAssociatedFun hM hs, h0, Real.log_one,
      EReal.coe_zero, zero_add]
  · have hs_le : s ≤ 0 := (not_le.mp hs).le
    rw [associatedFun_apply, traceAssociatedFun_apply]
    refine iSup_congr fun p ↦ ?_
    rcases p with _ | n
    · simp only [pow_zero, mul_one, h0, ENNReal.ofReal_one, ENNReal.div_self one_ne_zero
        ENNReal.one_ne_top]
    · simp [ENNReal.ofReal_of_nonpos hs_le, zero_pow (Nat.succ_ne_zero n)]

/-- Braun–Meise–Taylor sign characterization: for any positive sequence `M`,
`traceAssociatedFun M s ≥ 0` for all `s ≥ 0` iff `M 0 ≤ 1` (equivalently `Real.log (M 0) ≤ 0`). -/
theorem traceAssociatedFun_nonneg_iff {M : ℕ → ℝ} (hM : IsPosSeq M) :
    (∀ s : ℝ, 0 ≤ s → 0 ≤ traceAssociatedFun M s) ↔ M 0 ≤ 1 := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  constructor
  · intro h
    have h0 := h 0 le_rfl
    rw [traceAssociatedFun_zero hM, EReal.coe_nonneg] at h0
    exact (Real.log_nonpos_iff hM0.le).mp (by linarith)
  · intro hle s hs
    have hlog : (0 : ℝ) ≤ -Real.log (M 0) := neg_nonneg.mpr (Real.log_nonpos hM0.le hle)
    rw [traceAssociatedFun_apply]
    refine le_trans (EReal.coe_nonneg.mpr hlog) (le_iSup_of_le 0 ?_)
    simp only [pow_zero, one_div]
    rw [← ENNReal.ofReal_inv_of_pos hM0, ENNReal.log_ofReal_of_pos (inv_pos.mpr hM0), Real.log_inv]

/-- If `IsPosSeq M`, `0 < weightRootLiminf M`, and `1 < M 0`, then `traceAssociatedFun M s < 0`
for all `0 ≤ s` with `ENNReal.ofReal s ≤ weightRootInf M` (and hence near `0`). -/
theorem traceAssociatedFun_lt_zero_of_one_lt_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) (h1 : 1 < M 0) {s : ℝ} (hs : 0 ≤ s)
    (hs_le : ENNReal.ofReal s ≤ weightRootInf M) :
    traceAssociatedFun M s < 0 := by
  have h0 : associatedFun M s = 0 := associatedFun_eq_zero_of_le_weightRootInf hM hι hs hs_le
  rw [associatedFun_eq_log_zero_add_traceAssociatedFun hM hs] at h0
  have hlog_pos : 0 < Real.log (M 0) := Real.log_pos h1
  have htr : traceAssociatedFun M s = ((-Real.log (M 0) : ℝ) : EReal) := by
    have hsub := congrArg (fun x : EReal ↦ x - (Real.log (M 0) : EReal)) h0
    rw [add_comm, EReal.add_sub_cancel_right, zero_sub, ← EReal.coe_neg] at hsub
    exact hsub
  rw [htr, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  linarith

/-- Near `0⁺`, `traceAssociatedFun M` is eventually constant and equal to `-Real.log (M 0)`
whenever `0 < weightRootLiminf M`. -/
theorem eventually_traceAssociatedFun_eq_neg_log_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, traceAssociatedFun M s = ((-Real.log (M 0) : ℝ) : EReal) := by
  have hinf : 0 < weightRootInf M := (weightRootLiminf_pos_iff hM).mp hι
  let u : ℝ≥0∞ := min (weightRootInf M) 1
  have hu_pos : 0 < u := lt_min hinf zero_lt_one
  have hu_top : u < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  let c : ℝ := u.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hu_pos.ne' hu_top.ne
  filter_upwards [Ioo_mem_nhdsGT hc_pos] with s hs
  have hle : ENNReal.ofReal s ≤ weightRootInf M := by
    calc ENNReal.ofReal s ≤ ENNReal.ofReal c := ENNReal.ofReal_le_ofReal hs.2.le
      _ = u := ENNReal.ofReal_toReal hu_top.ne
      _ ≤ weightRootInf M := min_le_left _ _
  have h0 := associatedFun_eq_zero_of_le_weightRootInf hM hι hs.1.le hle
  rw [associatedFun_eq_log_zero_add_traceAssociatedFun hM hs.1.le] at h0
  have hsub := congrArg (fun x : EReal ↦ x - (Real.log (M 0) : EReal)) h0
  rw [add_comm, EReal.add_sub_cancel_right, zero_sub, ← EReal.coe_neg] at hsub
  exact hsub

/-- Whenever `0 < weightRootLiminf M`, `(traceAssociatedFun M s).toReal → -Real.log (M 0)` as
`s → 0⁺`. -/
theorem tendsto_traceAssociatedFun_toReal_nhdsGT_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) :
    Tendsto (fun s : ℝ ↦ (traceAssociatedFun M s).toReal) (𝓝[>] 0) (𝓝 (-Real.log (M 0))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_traceAssociatedFun_eq_neg_log_zero hM hι] with s hs
  rw [hs, EReal.toReal_coe]

private lemma ofReal_exp_ciSup_eq_iSup {K S : Type} [Nonempty K] {g : K → ℝ} {f : S → ℝ≥0∞}
    (hbdd : BddAbove (Set.range g))
    (hbij : ∀ k : K, ∃ s : S, ENNReal.ofReal (Real.exp (g k)) = f s)
    (hinv : ∀ s : S, ∃ k : K, f s = ENNReal.ofReal (Real.exp (g k)))
    (hpos : 0 < ⨆ s : S, f s) :
    ENNReal.ofReal (Real.exp (⨆ k : K, g k)) = ⨆ s : S, f s := by
  have hle : (⨆ s : S, f s) ≤ ENNReal.ofReal (Real.exp (⨆ k : K, g k)) := by
    refine iSup_le fun s ↦ ?_
    obtain ⟨k, hk⟩ := hinv s
    rw [hk]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_ciSup hbdd k))
  have htop : (⨆ s : S, f s) < ⊤ := lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have hc_pos : 0 < (⨆ s : S, f s).toReal := ENNReal.toReal_pos hpos.ne' htop.ne
  refine le_antisymm ?_ hle
  have h_le_c : ∀ k : K, g k ≤ Real.log (⨆ s : S, f s).toReal := fun k ↦ by
    obtain ⟨s, hs⟩ := hbij k
    rw [Real.le_log_iff_exp_le hc_pos, ← ENNReal.ofReal_le_ofReal_iff hc_pos.le,
      ENNReal.ofReal_toReal htop.ne, hs]
    exact le_iSup f s
  calc ENNReal.ofReal (Real.exp (⨆ k : K, g k))
      ≤ ENNReal.ofReal (Real.exp (Real.log (⨆ s : S, f s).toReal)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (ciSup_le h_le_c))
    _ = ⨆ s : S, f s := by rw [Real.exp_log hc_pos, ENNReal.ofReal_toReal htop.ne]

/-- Unified `ENNReal` representation of `logConvexMinorant M p` via `traceAssociatedFun` over
`{t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M}` for all `0 < weightRootLiminf M`. -/
theorem ofReal_logConvexMinorant_eq_iSup_traceAssociatedFun {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) (p : ℕ) :
    ENNReal.ofReal (logConvexMinorant M p) =
      ⨆ s : {t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s) := by
  let a : ℕ → ℝ := Real.log ∘ M
  have hsl : slopeLiminf a ≠ ⊥ := (slopeLiminf_log_ne_bot_iff hM).mpr hι
  rw [logConvexMinorant_eq_exp_convexMinorant_log hM hι p, convexMinorant_eq_ciSup_traceFun hsl p]
  let K := {r : ℝ // (r : EReal) < slopeLiminf a}
  let S := {t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M}
  let g : K → ℝ := fun k ↦ (p : ℝ) * (k : ℝ) - (traceFun a (k : EReal)).toReal
  let f : S → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)
  obtain ⟨r₀, _, hr₀⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr hsl)
  have hK_ne : Nonempty K := ⟨⟨r₀, hr₀⟩⟩
  have hbdd : BddAbove (Set.range g) := by
    refine ⟨a p, ?_⟩
    rintro _ ⟨j, rfl⟩
    have h0 := neg_zero_term_le_traceFun a j.1
    rw [← EReal.coe_toReal (traceFun_lt_top_of_lt_slopeLiminf j.2).ne
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h0)] at h0
    have hj := mul_sub_le_traceFun_toReal j.2 p
    dsimp only [g]; linarith
  have hbij : ∀ k : K, ENNReal.ofReal (Real.exp (g k)) =
      f ⟨Real.exp k.1, Real.exp_pos k.1, by
        rw [← exp_slopeLiminf_log hM, ← EReal.exp_coe]
        exact EReal.exp_strictMono k.2⟩ := fun k ↦ by
    have htr_lt : traceFun a (k.1 : EReal) < ⊤ := traceFun_lt_top_of_lt_slopeLiminf k.2
    have htr_nb : traceFun a (k.1 : EReal) ≠ ⊥ :=
      ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (neg_zero_term_le_traceFun a k.1)
    let w : ℝ := (traceFun a (k.1 : EReal)).toReal
    have hw : traceFun a (k.1 : EReal) = (w : EReal) := (EReal.coe_toReal htr_lt.ne htr_nb).symm
    dsimp only [f, g, w]
    rw [Real.exp_sub, Real.exp_nat_mul, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
      ENNReal.ofReal_pow (Real.exp_pos k.1).le p, ← traceFun_log_eq_traceAssociatedFun hM k.1,
      hw, EReal.exp_coe, EReal.toReal_coe]
  have hinv : ∀ s : S, ∃ k : K,
      f s = ENNReal.ofReal (Real.exp (g k)) := fun s ↦ by
    have hk : ((Real.log s.1 : ℝ) : EReal) < slopeLiminf a := by
      rw [← ennrealLog_weightRootLiminf hM, ← ENNReal.log_ofReal_of_pos s.2.1]
      exact ENNReal.log_lt_log s.2.2
    refine ⟨⟨Real.log s.1, hk⟩, ?_⟩
    rw [hbij]; congr 1; exact Subtype.ext (Real.exp_log s.2.1).symm
  have hpos_i : 0 < ⨆ s : S, f s := by
    let s₀ : S := ⟨Real.exp r₀, Real.exp_pos r₀, by
      rw [← exp_slopeLiminf_log hM, ← EReal.exp_coe]
      exact EReal.exp_strictMono hr₀⟩
    have htr_lt := traceFun_lt_top_of_lt_slopeLiminf hr₀
    rw [traceFun_log_eq_traceAssociatedFun hM r₀] at htr_lt
    exact lt_of_lt_of_le (ENNReal.div_pos
      (pow_ne_zero p (ENNReal.ofReal_pos.mpr (Real.exp_pos r₀)).ne')
      (EReal.exp_lt_top_iff.mpr htr_lt).ne) (le_iSup f s₀)
  exact ofReal_exp_ciSup_eq_iSup hbdd (fun k ↦ ⟨_, hbij k⟩) hinv hpos_i

/-- Unified `ENNReal` representation of `logConvexMinorant M p` via `associatedFun` over
`{t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M}` for all `0 < weightRootLiminf M`. -/
theorem ofReal_logConvexMinorant_eq_mul_iSup_associatedFun {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) (p : ℕ) :
    ENNReal.ofReal (logConvexMinorant M p) =
      ENNReal.ofReal (M 0) *
        ⨆ s : {t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M},
          ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (associatedFun M s) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hM0_ne : ENNReal.ofReal (M 0) ≠ 0 := (ENNReal.ofReal_pos.mpr hM0).ne'
  rw [ofReal_logConvexMinorant_eq_iSup_traceAssociatedFun hM hι p, ENNReal.mul_iSup]
  refine iSup_congr fun s ↦ ?_
  rw [associatedFun_eq_log_zero_add_traceAssociatedFun hM s.2.1.le, EReal.exp_add,
    EReal.exp_coe, Real.exp_log hM0, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hM0_ne) (Or.inl ENNReal.ofReal_ne_top)]
  calc ENNReal.ofReal (s : ℝ) ^ p * (EReal.exp (traceAssociatedFun M s))⁻¹
      = (ENNReal.ofReal (M 0) * (ENNReal.ofReal (M 0))⁻¹) *
          (ENNReal.ofReal (s : ℝ) ^ p * (EReal.exp (traceAssociatedFun M s))⁻¹) := by
        rw [ENNReal.mul_inv_cancel hM0_ne ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal (M 0) *
          (ENNReal.ofReal (s : ℝ) ^ p * ((ENNReal.ofReal (M 0))⁻¹ *
            (EReal.exp (traceAssociatedFun M s))⁻¹)) := by ring

/-- Identification with the associated weight sequence: under `IsPosSeq M` and `IsProperWeight M`,
`logConvexMinorant M p = associatedWeightSeq M p` for all `p : ℕ`. -/
theorem logConvexMinorant_eq_associatedWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) (p : ℕ) :
    logConvexMinorant M p = associatedWeightSeq M p := by
  have htop : weightRootLiminf M = ⊤ := (isProperWeight_iff_weightRootLiminf_eq_top hM).mp hp
  have hι : 0 < weightRootLiminf M := htop ▸ bot_lt_top
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hof := ofReal_logConvexMinorant_eq_mul_iSup_associatedFun hM hι p
  have hsup_eq :
      (⨆ s : {t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (associatedFun M s)) =
      ⨆ t : {s : ℝ // 0 < s}, ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (associatedFun M t) := by
    rw [iSup, iSup]; congr 1; ext x
    constructor
    · rintro ⟨⟨s, hs, _⟩, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩; exact ⟨⟨t, ht, htop ▸ ENNReal.ofReal_lt_top⟩, rfl⟩
  rw [hsup_eq] at hof
  have hlc_nn : 0 ≤ logConvexMinorant M p := logConvexMinorant_nonneg hM p
  have hto := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal hlc_nn, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0.le] at hto
  exact hto.trans (associatedWeightSeq_apply M p).symm

/-- Trace-function supremum representation of `logConvexMinorant M p` over `{s : ℝ // 0 < s}` and
`{s : ℝ // 0 ≤ s}` under `IsPosSeq M` and `IsProperWeight M`. -/
theorem logConvexMinorant_eq_iSup_traceAssociatedFun {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) (p : ℕ) :
    logConvexMinorant M p =
      (⨆ s : {t : ℝ // 0 < t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal ∧
    logConvexMinorant M p =
      (⨆ s : {t : ℝ // 0 ≤ t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal := by
  have htop : weightRootLiminf M = ⊤ := (isProperWeight_iff_weightRootLiminf_eq_top hM).mp hp
  have hι : 0 < weightRootLiminf M := htop ▸ bot_lt_top
  have hof := ofReal_logConvexMinorant_eq_iSup_traceAssociatedFun hM hι p
  have hpos_eq :
      (⨆ s : {t : ℝ // 0 < t ∧ ENNReal.ofReal t < weightRootLiminf M},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)) =
      ⨆ s : {t : ℝ // 0 < t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s) := by
    rw [iSup, iSup]; congr 1; ext x
    constructor
    · rintro ⟨⟨s, hs, _⟩, rfl⟩; exact ⟨⟨s, hs⟩, rfl⟩
    · rintro ⟨⟨t, ht⟩, rfl⟩; exact ⟨⟨t, ht, htop ▸ ENNReal.ofReal_lt_top⟩, rfl⟩
  rw [hpos_eq] at hof
  have h1 : logConvexMinorant M p = (⨆ s : {t : ℝ // 0 < t},
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)).toReal := by
    have hto := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (logConvexMinorant_nonneg hM p)] at hto
  refine ⟨h1, ?_⟩
  have hnonneg_eq :
      (⨆ s : {t : ℝ // 0 ≤ t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun M s)) =
      ENNReal.ofReal (logConvexMinorant M p) := by
    refine le_antisymm (iSup_le fun ⟨s, hs⟩ ↦ ?_) ?_
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rcases p with _ | n
        · simp only [pow_zero, ENNReal.ofReal_zero, traceAssociatedFun_zero hM, EReal.exp_coe,
            Real.exp_neg, Real.exp_log (isPosSeq_iff.mp hM 0)]
          rw [ENNReal.ofReal_inv_of_pos (isPosSeq_iff.mp hM 0), one_div, inv_inv,
            logConvexMinorant_zero_eq hM]
        · simp [zero_pow (Nat.succ_ne_zero n)]
      · rw [hof]
        exact le_iSup (fun t : {u : ℝ // 0 < u} ↦
          ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun M t)) ⟨s, hs_pos⟩
    · rw [hof]
      exact iSup_le fun ⟨s, hs⟩ ↦ le_iSup (fun t : {u : ℝ // 0 ≤ u} ↦
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun M t)) ⟨s, hs.le⟩
  have hto := congrArg ENNReal.toReal hnonneg_eq
  rw [ENNReal.toReal_ofReal (logConvexMinorant_nonneg hM p)] at hto
  exact hto.symm

/-- At index `0`, `associatedWeightSeq M 0 = M 0` under `IsPosSeq M` and `IsProperWeight M`. -/
theorem associatedWeightSeq_zero_eq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    associatedWeightSeq M 0 = M 0 := by
  rw [← logConvexMinorant_eq_associatedWeightSeq hM hp 0, logConvexMinorant_zero_eq hM]

/-- Invariance of the trace associated function under log-convex minorization:
`traceAssociatedFun (logConvexMinorant M) = traceAssociatedFun M` whenever `IsPosSeq M` and
`0 < weightRootLiminf M`. -/
theorem traceAssociatedFun_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) :
    traceAssociatedFun (logConvexMinorant M) = traceAssociatedFun M := by
  let a : ℕ → ℝ := Real.log ∘ M
  have hsl : slopeLiminf a ≠ ⊥ := (slopeLiminf_log_ne_bot_iff hM).mpr hι
  have hlc_pos := isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι
  have ha_lc : Real.log ∘ logConvexMinorant M = convexMinorant a := by
    ext q
    change Real.log (logConvexMinorant M q) = convexMinorant (Real.log ∘ M) q
    rw [logConvexMinorant_eq_exp_convexMinorant_log hM hι q, Real.log_exp]
  ext s
  by_cases hs : 0 < s
  · let k : ℝ := Real.log s
    have hk : Real.exp k = s := Real.exp_log hs
    rw [← hk, ← traceFun_log_eq_traceAssociatedFun hlc_pos k,
      ← traceFun_log_eq_traceAssociatedFun hM k, ha_lc]
    refine le_antisymm ?_ ?_
    · by_cases htop : traceFun a (k : EReal) = ⊤
      · rw [htop]; exact le_top
      · have hnb : traceFun a (k : EReal) ≠ ⊥ :=
          ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (neg_zero_term_le_traceFun a k)
        let w : ℝ := (traceFun a (k : EReal)).toReal
        have hw : traceFun a (k : EReal) = (w : EReal) := (EReal.coe_toReal htop hnb).symm
        rw [hw, traceFun_apply]
        refine iSup_le fun q ↦ ?_
        have hq : (q : ℝ) * k - w ≤ convexMinorant a q := by
          have hb_conv : IsConvexSeq (fun r : ℕ ↦ (r : ℝ) * k - w) := by
            rw [isConvexSeq_iff]; intro r hr; rw [Nat.cast_sub hr]; push_cast; linarith
          have hb_le : ∀ r : ℕ, (r : ℝ) * k - w ≤ a r := fun r ↦ by
            have hr_le : ((r : ℝ) : EReal) * (k : EReal) - (a r : EReal) ≤
                traceFun a (k : EReal) := by
              rw [traceFun_apply]
              exact le_iSup (fun n : ℕ ↦ (n : EReal) * (k : EReal) - (a n : EReal)) r
            rw [hw, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hr_le
            linarith
          exact le_convexMinorant hb_conv hb_le q
        rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · rw [traceFun_apply, traceFun_apply]
      refine iSup_mono fun q ↦ ?_
      have hq := convexMinorant_le hsl q
      exact EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr hq)
  · have hs_le : s ≤ 0 := not_lt.mp hs
    rw [traceAssociatedFun_apply, traceAssociatedFun_apply]
    refine iSup_congr fun p ↦ ?_
    rcases p with _ | n
    · simp only [pow_zero, logConvexMinorant_zero_eq hM]
    · simp [ENNReal.ofReal_of_nonpos hs_le, zero_pow (Nat.succ_ne_zero n)]

/-- Invariance of the associated function under log-convex minorization:
`associatedFun (logConvexMinorant M) = associatedFun M` whenever `IsPosSeq M` and
`0 < weightRootLiminf M`. -/
theorem associatedFun_logConvexMinorant {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) :
    associatedFun (logConvexMinorant M) = associatedFun M := by
  have hlc_pos := isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hM hι
  ext s
  by_cases hs : 0 ≤ s
  · rw [associatedFun_eq_log_zero_add_traceAssociatedFun hlc_pos hs,
      associatedFun_eq_log_zero_add_traceAssociatedFun hM hs,
      logConvexMinorant_zero_eq hM, traceAssociatedFun_logConvexMinorant hM hι]
  · have hs_le : s ≤ 0 := (not_le.mp hs).le
    rw [associatedFun_apply, associatedFun_apply]
    refine iSup_congr fun p ↦ ?_
    rcases p with _ | n
    · simp only [pow_zero, mul_one]
      rw [ENNReal.div_self (ENNReal.ofReal_pos.mpr (isPosSeq_iff.mp hlc_pos 0)).ne'
        ENNReal.ofReal_ne_top,
        ENNReal.div_self (ENNReal.ofReal_pos.mpr (isPosSeq_iff.mp hM 0)).ne'
        ENNReal.ofReal_ne_top]
    · simp [ENNReal.ofReal_of_nonpos hs_le, zero_pow (Nat.succ_ne_zero n)]

/-- Under `IsPosSeq M` and `IsProperWeight M`, `logConvexMinorant M` agrees with `M` at every
contact index `contactIndex (Real.log ∘ M) i`. -/
theorem logConvexMinorant_contactIndex {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) (i : ℕ) :
    logConvexMinorant M (contactIndex (Real.log ∘ M) i) =
      M (contactIndex (Real.log ∘ M) i) := by
  have hι : 0 < weightRootLiminf M := by
    rw [(isProperWeight_iff_weightRootLiminf_eq_top hM).mp hp]; exact bot_lt_top
  rw [logConvexMinorant_eq_exp_convexMinorant_log hM hι,
    convexMinorant_contactIndex ((isProperWeight_iff_tendsto_log_div_atTop hM).mp hp) i]
  exact Real.exp_log (isPosSeq_iff.mp hM _)

/-! ### Section 3.3: Comparison with Mandelbrojt's approach -/

private lemma div_pow_le_of_mem_Icc_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (ht : Ultradifferentiable.weightQuot M p ≤ t)
    (ht_up : ∀ q : ℕ, p < q → t ≤ Ultradifferentiable.weightQuot M (p + 1)) (q : ℕ) :
    M 0 * t ^ q / M q ≤ M 0 * t ^ p / M p := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have hMq : 0 < M q := isPosSeq_iff.mp hM q
  have ht_pos : 0 < t := lt_of_lt_of_le (weightQuot_pos hM p) ht
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  rcases lt_trichotomy q p with hqp | rfl | hpq
  · have hprod : M p / M q ≤ t ^ (p - q) := by
      rw [div_eq_prod_weightQuot_Icc hM hqp.le]
      calc ∏ i ∈ Finset.Icc (q + 1) p, Ultradifferentiable.weightQuot M i
          ≤ ∏ _i ∈ Finset.Icc (q + 1) p, t :=
            Finset.prod_le_prod₀ (fun i _ ↦ (weightQuot_pos hM i).le) fun i hi ↦ by
              have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
              exact (hmono hi1 hp (Finset.mem_Icc.mp hi).2).trans ht
        _ = t ^ (p - q) := by
            rw [Finset.prod_const, Nat.card_Icc, show p + 1 - (q + 1) = p - q by omega]
    have hpow : t ^ p = t ^ q * t ^ (p - q) := by
      rw [← pow_add, Nat.add_sub_of_le hqp.le]
    rw [div_le_div_iff₀ hMq hMp]
    calc (M 0 * t ^ q) * M p = M 0 * t ^ q * ((M p / M q) * M q) := by
          rw [div_mul_cancel₀ _ hMq.ne']
      _ ≤ M 0 * t ^ q * (t ^ (p - q) * M q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod hMq.le) (by positivity)
      _ = (M 0 * t ^ p) * M q := by rw [hpow]; ring
  · exact le_rfl
  · have ht_up' : t ≤ Ultradifferentiable.weightQuot M (p + 1) := ht_up q hpq
    have hprod : t ^ (q - p) ≤ M q / M p := by
      rw [div_eq_prod_weightQuot_Icc hM hpq.le]
      calc t ^ (q - p) = ∏ _i ∈ Finset.Icc (p + 1) q, t := by
            rw [Finset.prod_const, Nat.card_Icc, show q + 1 - (p + 1) = q - p by omega]
        _ ≤ ∏ i ∈ Finset.Icc (p + 1) q, Ultradifferentiable.weightQuot M i :=
            Finset.prod_le_prod₀ (fun _ _ ↦ ht_pos.le) fun i hi ↦ by
              have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
              exact ht_up'.trans (hmono (by simp) hi1 (Finset.mem_Icc.mp hi).1)
    have hpow : t ^ q = t ^ p * t ^ (q - p) := by
      rw [← pow_add, Nat.add_sub_of_le hpq.le]
    rw [div_le_div_iff₀ hMq hMp]
    calc (M 0 * t ^ q) * M p = M 0 * (t ^ p * t ^ (q - p)) * M p := by rw [hpow]
      _ ≤ M 0 * (t ^ p * (M q / M p)) * M p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hprod (pow_nonneg ht_pos.le p)) hM0.le) hMp.le
      _ = (M 0 * t ^ p) * M q := by field_simp [hMp.ne']

private lemma exists_index_weightQuot_Icc {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M)
    {t : ℝ} (ht : Ultradifferentiable.weightQuot M 1 ≤ t) :
    ∃ p : ℕ, 1 ≤ p ∧ Ultradifferentiable.weightQuot M p ≤ t ∧
      t ≤ Ultradifferentiable.weightQuot M (p + 1) := by
  have htend : Tendsto (Ultradifferentiable.weightQuot M) atTop atTop :=
    (isProperWeight_iff_tendsto_weightQuot_atTop hM hlc).mp hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop t)
  let S : Finset ℕ := (Finset.Icc 1 N).filter fun q ↦ Ultradifferentiable.weightQuot M q ≤ t
  have h1N : 1 ≤ N := Nat.le_of_not_lt fun hlt ↦ (not_lt_of_ge ht) (hN 1 (by omega))
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h1N⟩, ht⟩
  let p : ℕ := S.max' ⟨1, h1S⟩
  have hpS := Finset.mem_filter.mp (S.max'_mem ⟨1, h1S⟩)
  have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hpS.1).1
  refine ⟨p, hp1, hpS.2, ?_⟩
  by_contra hlt
  push Not at hlt
  by_cases hpN : p + 1 ≤ N
  · have hmem : p + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpN⟩, hlt.le⟩
    exact absurd (S.le_max' (p + 1) hmem) (Nat.not_succ_le_self p)
  · push Not at hpN
    exact absurd (hN (p + 1) (by omega)) (not_lt_of_gt hlt)

private lemma associatedFun_eq_log_of_mem_Icc_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (hlo : Ultradifferentiable.weightQuot M p ≤ t)
    (hhi : t ≤ Ultradifferentiable.weightQuot M (p + 1)) :
    associatedFun M t = ((Real.log (M 0 * t ^ p / M p) : ℝ) : EReal) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have ht_pos : 0 < t := lt_of_lt_of_le (weightQuot_pos hM p) hlo
  rw [associatedFun_apply]
  refine le_antisymm (iSup_le fun q ↦ ?_) ?_
  · have hMq : 0 < M q := isPosSeq_iff.mp hM q
    rw [← ENNReal.ofReal_pow ht_pos.le q, ← ENNReal.ofReal_mul hM0.le,
      ← ENNReal.ofReal_div_of_pos hMq,
      ENNReal.log_ofReal_of_pos (div_pos (mul_pos hM0 (pow_pos ht_pos q)) hMq),
      EReal.coe_le_coe_iff]
    exact Real.log_le_log (div_pos (mul_pos hM0 (pow_pos ht_pos q)) hMq)
      (div_pow_le_of_mem_Icc_weightQuot hM hlc hp hlo (fun _ _ ↦ hhi) q)
  · refine le_iSup_of_le p ?_
    rw [← ENNReal.ofReal_pow ht_pos.le p, ← ENNReal.ofReal_mul hM0.le,
      ← ENNReal.ofReal_div_of_pos hMp,
      ENNReal.log_ofReal_of_pos (div_pos (mul_pos hM0 (pow_pos ht_pos p)) hMp)]

private lemma mandelbrojtAssociatedFun_eq_log_of_mem_Icc_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (hlo : Ultradifferentiable.weightQuot M p ≤ t)
    (hhi : t ≤ Ultradifferentiable.weightQuot M (p + 1)) :
    mandelbrojtAssociatedFun M t = ((Real.log (t ^ p / M p) : ℝ) : EReal) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have ht_pos : 0 < t := lt_of_lt_of_le (weightQuot_pos hM p) hlo
  rw [mandelbrojtAssociatedFun_apply]
  refine le_antisymm (iSup_le fun ⟨q, _⟩ ↦ ?_) ?_
  · have hMq : 0 < M q := isPosSeq_iff.mp hM q
    rw [← ENNReal.ofReal_pow ht_pos.le q, ← ENNReal.ofReal_div_of_pos hMq,
      ENNReal.log_ofReal_of_pos (div_pos (pow_pos ht_pos q) hMq), EReal.coe_le_coe_iff]
    have hmul := div_pow_le_of_mem_Icc_weightQuot hM hlc hp hlo (fun _ _ ↦ hhi) q
    have hdiv : t ^ q / M q ≤ t ^ p / M p := by
      have h1 : M 0 * (t ^ q / M q) ≤ M 0 * (t ^ p / M p) := by
        simpa only [mul_div_assoc] using hmul
      exact le_of_mul_le_mul_left h1 hM0
    exact Real.log_le_log (div_pos (pow_pos ht_pos q) hMq) hdiv
  · refine le_iSup_of_le ⟨p, hp⟩ ?_
    rw [← ENNReal.ofReal_pow ht_pos.le p, ← ENNReal.ofReal_div_of_pos hMp,
      ENNReal.log_ofReal_of_pos (div_pos (pow_pos ht_pos p) hMp)]

/-- If `M` is positive, log-convex, and satisfies `IsProperWeight M`, then for all
`t ≥ max (weightQuot M 1) 1`,
`associatedFun M t = (Real.log (M 0) : EReal) + mandelbrojtAssociatedFun M t`. -/
theorem associatedFun_eq_log_zero_add_mandelbrojtAssociatedFun {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ}
    (ht : max (Ultradifferentiable.weightQuot M 1) 1 ≤ t) :
    associatedFun M t = (Real.log (M 0) : EReal) + mandelbrojtAssociatedFun M t := by
  have ht1 : Ultradifferentiable.weightQuot M 1 ≤ t := (le_max_left _ _).trans ht
  obtain ⟨p, hp1, hlo, hhi⟩ := exists_index_weightQuot_Icc hM hlc hp ht1
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  rw [associatedFun_eq_log_of_mem_Icc_weightQuot hM hlc hp1 hlo hhi,
    mandelbrojtAssociatedFun_eq_log_of_mem_Icc_weightQuot hM hlc hp1 hlo hhi, ← EReal.coe_add,
    EReal.coe_eq_coe_iff, ← Real.log_mul hM0.ne' (div_pos (pow_pos ht_pos p) hMp).ne',
    mul_div_assoc]

/-- Under positivity, log-convexity, and `IsProperWeight M`, for all
`t ≥ max (weightQuot M 1) 1`, `traceAssociatedFun M t = mandelbrojtAssociatedFun M t`. -/
theorem traceAssociatedFun_eq_mandelbrojtAssociatedFun {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ}
    (ht : max (Ultradifferentiable.weightQuot M 1) 1 ≤ t) :
    traceAssociatedFun M t = mandelbrojtAssociatedFun M t := by
  have ht_nn : 0 ≤ t := le_trans zero_le_one ((le_max_right _ _).trans ht)
  have h1 := associatedFun_eq_log_zero_add_mandelbrojtAssociatedFun hM hlc hp ht
  rw [associatedFun_eq_log_zero_add_traceAssociatedFun hM ht_nn] at h1
  have hsub := congrArg (fun x : EReal ↦ x - (Real.log (M 0) : EReal)) h1
  rwa [add_comm (Real.log (M 0) : EReal) _, add_comm (Real.log (M 0) : EReal) _,
    EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at hsub

/-- If `M ∈ 𝓛𝒞`, then for all `t ≥ weightQuot M 1`,
`traceAssociatedFun M t = associatedFun M t` and
`associatedFun M t = mandelbrojtAssociatedFun M t`. -/
theorem inLCClass_associatedFun_eq_mandelbrojt {M : ℕ → ℝ} (hM : InLCClass M) {t : ℝ}
    (ht : Ultradifferentiable.weightQuot M 1 ≤ t) :
    traceAssociatedFun M t = associatedFun M t ∧
      associatedFun M t = mandelbrojtAssociatedFun M t := by
  rcases inLCClass_iff.mp hM with ⟨hpos, hnorm, hlc, hprop⟩
  have h0 : M 0 = 1 := (isNormalizedWeightSeq_iff.mp hnorm).1
  have hq1 : 1 ≤ Ultradifferentiable.weightQuot M 1 := hM.isWeightSeq.one_le_weightQuot 1
  have hmax : max (Ultradifferentiable.weightQuot M 1) 1 ≤ t := max_le ht (hq1.trans ht)
  have h1 := associatedFun_eq_traceAssociatedFun_of_zero_eq_one hpos h0
  have h2 := associatedFun_eq_log_zero_add_mandelbrojtAssociatedFun hpos hlc hprop hmax
  rw [h0, Real.log_one, EReal.coe_zero, zero_add] at h2
  exact ⟨congrFun h1.symm t, h2⟩

/-- Value at `0`: `mandelbrojtAssociatedFun M 0 = ⊥` for any sequence `M`. -/
theorem mandelbrojtAssociatedFun_zero (M : ℕ → ℝ) : mandelbrojtAssociatedFun M 0 = ⊥ := by
  rw [mandelbrojtAssociatedFun_apply]
  refine le_antisymm (iSup_le fun ⟨q, hq⟩ ↦ ?_) bot_le
  simp [ENNReal.ofReal_zero, zero_pow hq.ne']

/-- Right limit at `0`: when `M` is positive and `0 < weightRootLiminf M`,
`mandelbrojtAssociatedFun M t → ⊥` as `t → 0⁺`. -/
theorem tendsto_mandelbrojtAssociatedFun_nhdsGT_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) :
    Tendsto (mandelbrojtAssociatedFun M) (𝓝[>] 0) (𝓝 ⊥) := by
  have hinf : 0 < weightRootInf M := (weightRootLiminf_pos_iff hM).mp hι
  let u : ℝ≥0∞ := min (weightRootInf M) 1
  have hu_pos : 0 < u := lt_min hinf zero_lt_one
  have hu_lt : u < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  let c : ℝ := u.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hu_pos.ne' hu_lt.ne
  have hof_c : ENNReal.ofReal c = u := ENNReal.ofReal_toReal hu_lt.ne
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hcm_pos : 0 < c * M 0 := mul_pos hc_pos hM0
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) c,
      mandelbrojtAssociatedFun M t ≤ ((Real.log (t / (c * M 0)) : ℝ) : EReal) := by
    intro t ⟨ht0, htc⟩
    rw [mandelbrojtAssociatedFun_apply]
    refine iSup_le fun ⟨p, hp⟩ ↦ ?_
    have hMp : 0 < M p := isPosSeq_iff.mp hM p
    have hc_le_root : c ≤ (M p / M 0) ^ ((p : ℝ)⁻¹) := by
      have hle : ENNReal.ofReal c ≤ ENNReal.ofReal ((M p / M 0) ^ ((p : ℝ)⁻¹)) := by
        rw [hof_c]; refine (min_le_left _ _).trans ?_
        rw [weightRootInf_def]
        exact iInf_le (fun q : {q : ℕ // 0 < q} ↦
          ENNReal.ofReal ((M q / M 0) ^ (((q : ℕ) : ℝ)⁻¹))) ⟨p, hp⟩
      exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_pos_of_pos (div_pos hMp hM0) _).le).mp hle
    have hcp : c ^ p ≤ M p / M 0 := by
      calc c ^ p ≤ ((M p / M 0) ^ ((p : ℝ)⁻¹)) ^ p := pow_le_pow_left₀ hc_pos.le hc_le_root p
        _ = M p / M 0 := Real.rpow_inv_natCast_pow (div_pos hMp hM0).le hp.ne'
    have htp : t ^ p / M p ≤ t / (c * M 0) := by
      have hratio : (t / c) ^ p ≤ t / c :=
        pow_le_of_le_one (div_pos ht0 hc_pos).le ((div_le_one hc_pos).mpr htc.le) hp.ne'
      have h1 : t ^ p / M p ≤ (t / c) ^ p / M 0 := by
        rw [div_pow, div_div, div_le_div_iff₀ hMp (mul_pos (pow_pos hc_pos p) hM0)]
        have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀' hM0).mp hcp) (pow_nonneg ht0.le p)
        linarith
      exact h1.trans ((div_le_div_of_nonneg_right hratio hM0.le).trans_eq (by rw [div_div]))
    rw [← ENNReal.ofReal_pow ht0.le p, ← ENNReal.ofReal_div_of_pos hMp,
      ENNReal.log_ofReal_of_pos (div_pos (pow_pos ht0 p) hMp), EReal.coe_le_coe_iff]
    exact Real.log_le_log (div_pos (pow_pos ht0 p) hMp) htp
  have hdiv_tend : Tendsto (fun t : ℝ ↦ t / (c * M 0)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_id.div_const (c * M 0)).tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact div_pos (Set.mem_Ioi.mp ht) hcm_pos)
  have hlog_tend : Tendsto (fun t : ℝ ↦ ((Real.log (t / (c * M 0)) : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ⊥) :=
    EReal.tendsto_coe_atBot.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv_tend)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_tend
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_of_mem (Ioo_mem_nhdsGT hc_pos) hbound)

/-- Right limit at `0` for proper positive weight sequences:
`mandelbrojtAssociatedFun M t → ⊥` as `t → 0⁺`. -/
theorem tendsto_mandelbrojtAssociatedFun_nhdsGT_zero_of_isProperWeight {M : ℕ → ℝ}
    (hM : IsPosSeq M) (hp : Ultradifferentiable.IsProperWeight M) :
    Tendsto (mandelbrojtAssociatedFun M) (𝓝[>] 0) (𝓝 ⊥) :=
  tendsto_mandelbrojtAssociatedFun_nhdsGT_zero hM
    ((isProperWeight_iff_weightRootLiminf_eq_top hM).mp hp ▸ bot_lt_top)

/-- Failure of nonnegativity on `[0, +∞)`: `mandelbrojtAssociatedFun M` equals `⊥` at `0`, takes
strictly negative values on `(0, δ)` for some `δ > 0`, and fails `0 ≤ mandelbrojtAssociatedFun M t`
on `[0, +∞)` whenever `M` is positive and `0 < weightRootLiminf M`. -/
theorem mandelbrojtAssociatedFun_neg_near_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hι : 0 < weightRootLiminf M) :
    mandelbrojtAssociatedFun M 0 < 0 ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, mandelbrojtAssociatedFun M t < 0) ∧
      ¬ (∀ t ≥ 0, 0 ≤ mandelbrojtAssociatedFun M t) := by
  have h0 : mandelbrojtAssociatedFun M 0 < 0 := by
    rw [mandelbrojtAssociatedFun_zero]; exact EReal.bot_lt_coe 0
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, mandelbrojtAssociatedFun M t < 0 :=
    (tendsto_mandelbrojtAssociatedFun_nhdsGT_zero hM hι).eventually
      (Iio_mem_nhds (EReal.bot_lt_coe 0))
  obtain ⟨δ, hδ, hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨h0, ⟨δ, hδ, fun t ht ↦ hlt ht⟩, fun hall ↦ not_le_of_gt h0 (hall 0 le_rfl)⟩

/-- For a positive sequence `M` with `IsProperWeight M` and `t ≥ 1`,
`mandelbrojtAssociatedFun M t` is finite (`≠ ⊥` and `< ⊤`). -/
theorem mandelbrojtAssociatedFun_ne_bot_and_lt_top {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ} (ht : 1 ≤ t) :
    mandelbrojtAssociatedFun M t ≠ ⊥ ∧ mandelbrojtAssociatedFun M t < ⊤ := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hM1 : 0 < M 1 := isPosSeq_iff.mp hM 1
  have hnb : mandelbrojtAssociatedFun M t ≠ ⊥ := by
    rw [← bot_lt_iff_ne_bot, mandelbrojtAssociatedFun_apply, lt_iSup_iff]
    refine ⟨⟨1, Nat.one_pos⟩, ?_⟩
    rw [pow_one, ← ENNReal.ofReal_div_of_pos hM1, ENNReal.log_ofReal_of_pos (div_pos ht0 hM1)]
    exact EReal.bot_lt_coe _
  have hle_tr : mandelbrojtAssociatedFun M t ≤ traceAssociatedFun M t := by
    rw [mandelbrojtAssociatedFun_apply, traceAssociatedFun_apply]
    exact iSup_le fun ⟨q, _⟩ ↦ le_iSup (fun p : ℕ ↦
      ENNReal.log (ENNReal.ofReal t ^ p / ENNReal.ofReal (M p))) q
  have htr_lt : traceAssociatedFun M t < ⊤ := by
    have hass := associatedFun_lt_top_of_isProperWeight hM hp ht0.le
    rw [associatedFun_eq_log_zero_add_traceAssociatedFun hM ht0.le] at hass
    by_contra hge
    rw [top_le_iff.mp (not_lt.mp hge), EReal.coe_add_top] at hass; exact lt_irrefl ⊤ hass
  exact ⟨hnb, lt_of_le_of_lt hle_tr htr_lt⟩

/-- Representation of `mandelbrojtWeightSeq` as the exponential of the restricted Young conjugate
over `s ≥ 0`. -/
theorem mandelbrojtWeightSeq_eq_exp_iSup_nonneg {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) (p : ℕ) :
    mandelbrojtWeightSeq M p = Real.exp (⨆ s : {x : ℝ // 0 ≤ x},
      ((p : ℝ) * (s : ℝ) - (mandelbrojtAssociatedFun M (Real.exp s)).toReal)) := by
  let S := {x : ℝ // 0 ≤ x}
  let T := {t : ℝ // 1 ≤ t}
  let g : S → ℝ := fun s ↦ (p : ℝ) * (s : ℝ) - (mandelbrojtAssociatedFun M (Real.exp s)).toReal
  let f : T → ℝ≥0∞ :=
    fun t ↦ ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun M t)
  have hq : 1 ≤ max p 1 := le_max_right p 1
  have hMq : 0 < M (max p 1) := isPosSeq_iff.mp hM (max p 1)
  have hf_le : ∀ t : T, f t ≤ ENNReal.ofReal (M (max p 1)) := fun t ↦ by
    have ht1 : 1 ≤ t.1 := t.2
    have ht_pow : ENNReal.ofReal t.1 ^ p ≤ ENNReal.ofReal t.1 ^ max p 1 :=
      pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr ht1) (le_max_left p 1)
    have hlog : ENNReal.log (ENNReal.ofReal t.1 ^ max p 1 / ENNReal.ofReal (M (max p 1))) ≤
        mandelbrojtAssociatedFun M t.1 := by
      rw [mandelbrojtAssociatedFun_apply]
      exact le_iSup (fun q : {r : ℕ // 0 < r} ↦
        ENNReal.log (ENNReal.ofReal t.1 ^ (q : ℕ) / ENNReal.ofReal (M q))) ⟨max p 1, hq⟩
    have hexp := EReal.exp_monotone hlog
    rw [ENNReal.exp_log, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hMq).ne'
      ENNReal.ofReal_ne_top] at hexp
    have ⟨hnb, hlt⟩ := mandelbrojtAssociatedFun_ne_bot_and_lt_top hM hp ht1
    dsimp only [f]
    rw [ENNReal.div_le_iff (EReal.zero_lt_exp_iff.mpr (bot_lt_iff_ne_bot.mpr hnb)).ne'
      (EReal.exp_lt_top_iff.mpr hlt).ne]
    exact ht_pow.trans (hexp.trans_eq (mul_comm _ _))
  have hg_le : ∀ s : S, g s ≤ Real.log (M (max p 1)) := fun s ↦ by
    have hexp1 : 1 ≤ Real.exp s.1 := Real.one_le_exp s.2
    have ⟨hnb, hlt⟩ := mandelbrojtAssociatedFun_ne_bot_and_lt_top hM hp hexp1
    have hle := hf_le ⟨Real.exp s.1, hexp1⟩
    dsimp only [f] at hle
    rw [← EReal.coe_toReal hlt.ne hnb, EReal.exp_coe, ← ENNReal.ofReal_pow (Real.exp_pos s.1).le p,
      ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ENNReal.ofReal_le_ofReal_iff hMq.le] at hle
    have hlog := Real.log_le_log (div_pos (pow_pos (Real.exp_pos s.1) p) (Real.exp_pos _)) hle
    rwa [Real.log_div (pow_pos (Real.exp_pos s.1) p).ne' (Real.exp_pos _).ne', Real.log_pow,
      Real.log_exp, Real.log_exp] at hlog
  have hbdd : BddAbove (Set.range g) :=
    ⟨Real.log (M (max p 1)), by rintro _ ⟨s, rfl⟩; exact hg_le s⟩
  have hbij : ∀ s : S,
      ENNReal.ofReal (Real.exp (g s)) = f ⟨Real.exp s.1, Real.one_le_exp s.2⟩ := fun s ↦ by
    have ⟨hnb, hlt⟩ := mandelbrojtAssociatedFun_ne_bot_and_lt_top hM hp (Real.one_le_exp s.2)
    let w := (mandelbrojtAssociatedFun M (Real.exp s.1)).toReal
    have hw : mandelbrojtAssociatedFun M (Real.exp s.1) = (w : EReal) :=
      (EReal.coe_toReal hlt.ne hnb).symm
    dsimp only [f, g, w]
    rw [Real.exp_sub, Real.exp_nat_mul, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
      ENNReal.ofReal_pow (Real.exp_pos s.1).le p, hw, EReal.exp_coe, EReal.toReal_coe]
  have hinv : ∀ t : T, ∃ s : S, f t = ENNReal.ofReal (Real.exp (g s)) := fun t ↦ by
    refine ⟨⟨Real.log t.1, Real.log_nonneg t.2⟩, ?_⟩
    rw [hbij]; congr 1; exact Subtype.ext (Real.exp_log (lt_of_lt_of_le zero_lt_one t.2)).symm
  have hpos : 0 < ⨆ t : T, f t := by
    have ⟨_, hlt⟩ := mandelbrojtAssociatedFun_ne_bot_and_lt_top hM hp le_rfl
    exact lt_of_lt_of_le
      (ENNReal.div_pos (pow_ne_zero p (ENNReal.ofReal_pos.mpr zero_lt_one).ne')
        (EReal.exp_lt_top_iff.mpr hlt).ne) (le_iSup f ⟨1, le_rfl⟩)
  have hof : ENNReal.ofReal (Real.exp (⨆ s : S, g s)) = ⨆ t : T, f t :=
    ofReal_exp_ciSup_eq_iSup hbdd (fun s ↦ ⟨_, hbij s⟩) hinv hpos
  have hto := congrArg ENNReal.toReal hof
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
  exact (mandelbrojtWeightSeq_apply M p).trans hto.symm

/-- Positivity of `mandelbrojtWeightSeq M` under `IsPosSeq M` and `IsProperWeight M`. -/
theorem isPosSeq_mandelbrojtWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    IsPosSeq (mandelbrojtWeightSeq M) := isPosSeq_iff.mpr fun p ↦ by
  rw [mandelbrojtWeightSeq_eq_exp_iSup_nonneg hM hp p]; exact Real.exp_pos _

/-- Log-convexity of `mandelbrojtWeightSeq M` under `IsPosSeq M` and `IsProperWeight M`. -/
theorem isLogConvexWeightSeq_mandelbrojtWeightSeq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    IsLogConvexWeightSeq (mandelbrojtWeightSeq M) := by
  have hpos := isPosSeq_mandelbrojtWeightSeq hM hp
  rw [isLogConvexWeightSeq_iff]
  intro p hp1
  let f : ℕ → {t : ℝ // 1 ≤ t} → ℝ≥0∞ :=
    fun q t ↦ ENNReal.ofReal (t : ℝ) ^ q / EReal.exp (mandelbrojtAssociatedFun M t)
  have htop : ∀ q : ℕ, (⨆ t, f q t) ≠ ⊤ := fun q ↦ by
    have hpos_q := isPosSeq_iff.mp hpos q; rw [mandelbrojtWeightSeq_apply] at hpos_q
    exact (ENNReal.toReal_pos_iff.mp hpos_q).2.ne
  have hnn : ∀ q : ℕ, 0 ≤ mandelbrojtWeightSeq M q := fun q ↦ (isPosSeq_iff.mp hpos q).le
  have hle_sqrt : mandelbrojtWeightSeq M p ≤
      Real.sqrt (mandelbrojtWeightSeq M (p - 1) * mandelbrojtWeightSeq M (p + 1)) := by
    have hof : ENNReal.ofReal (mandelbrojtWeightSeq M p) ≤
        ENNReal.ofReal (Real.sqrt (mandelbrojtWeightSeq M (p - 1) *
          mandelbrojtWeightSeq M (p + 1))) := by
      rw [mandelbrojtWeightSeq_apply, ENNReal.ofReal_toReal (htop p)]
      refine iSup_le fun t ↦ ?_
      have ht0 : 0 < t.1 := lt_of_lt_of_le zero_lt_one t.2
      have ⟨hnb, hlt⟩ := mandelbrojtAssociatedFun_ne_bot_and_lt_top hM hp t.2
      let w : ℝ := (mandelbrojtAssociatedFun M t.1).toReal
      have hw : mandelbrojtAssociatedFun M t.1 = (w : EReal) := (EReal.coe_toReal hlt.ne hnb).symm
      have hterm_eq : ∀ q : ℕ, f q t = ENNReal.ofReal (t.1 ^ q / Real.exp w) := fun q ↦ by
        dsimp only [f]
        rw [hw, EReal.exp_coe, ← ENNReal.ofReal_pow ht0.le q,
          ← ENNReal.ofReal_div_of_pos (Real.exp_pos w)]
      have hsub1 : f (p - 1) t ≤ ENNReal.ofReal (mandelbrojtWeightSeq M (p - 1)) := by
        rw [mandelbrojtWeightSeq_apply, ENNReal.ofReal_toReal (htop (p - 1))]
        exact le_iSup (f (p - 1)) t
      have hadd1 : f (p + 1) t ≤ ENNReal.ofReal (mandelbrojtWeightSeq M (p + 1)) := by
        rw [mandelbrojtWeightSeq_apply, ENNReal.ofReal_toReal (htop (p + 1))]
        exact le_iSup (f (p + 1)) t
      rw [hterm_eq (p - 1), ENNReal.ofReal_le_ofReal_iff (hnn (p - 1))] at hsub1
      rw [hterm_eq (p + 1), ENNReal.ofReal_le_ofReal_iff (hnn (p + 1))] at hadd1
      rw [hterm_eq p]; refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (t.1 ^ p / Real.exp w) ^ 2 =
          (t.1 ^ (p - 1) / Real.exp w) * (t.1 ^ (p + 1) / Real.exp w) := by
        rw [div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← pow_two,
          show p * 2 = p - 1 + (p + 1) by omega]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ t.1 ^ p / Real.exp w), hsq]
      exact Real.sqrt_le_sqrt (mul_le_mul hsub1 hadd1 (by positivity) (hnn (p - 1)))
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hof
  calc (mandelbrojtWeightSeq M p) ^ 2
      ≤ (Real.sqrt (mandelbrojtWeightSeq M (p - 1) * mandelbrojtWeightSeq M (p + 1))) ^ 2 :=
        pow_le_pow_left₀ (hnn p) hle_sqrt 2
    _ = mandelbrojtWeightSeq M (p - 1) * mandelbrojtWeightSeq M (p + 1) :=
        Real.sq_sqrt (mul_nonneg (hnn (p - 1)) (hnn (p + 1)))

/-- Minorization bound: for any positive sequence `M` and `p ≥ 1`,
`mandelbrojtWeightSeq M p ≤ M p`. -/
theorem mandelbrojtWeightSeq_le {M : ℕ → ℝ} (hM : IsPosSeq M) {p : ℕ} (hp : 1 ≤ p) :
    mandelbrojtWeightSeq M p ≤ M p := by
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have hle : (⨆ t : {s : ℝ // 1 ≤ s},
      ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun M t)) ≤
      ENNReal.ofReal (M p) := by
    refine iSup_le fun t ↦ ?_
    have hlog : ENNReal.log (ENNReal.ofReal (t : ℝ) ^ p / ENNReal.ofReal (M p)) ≤
        mandelbrojtAssociatedFun M t := by
      rw [mandelbrojtAssociatedFun_apply]
      exact le_iSup (fun q : {r : ℕ // 0 < r} ↦
        ENNReal.log (ENNReal.ofReal (t : ℝ) ^ (q : ℕ) / ENNReal.ofReal (M q))) ⟨p, hp⟩
    have hexp := EReal.exp_monotone hlog
    rw [ENNReal.exp_log] at hexp
    rcases eq_top_or_lt_top (EReal.exp (mandelbrojtAssociatedFun M t)) with htop | hlt
    · rw [htop, ENNReal.div_top]; exact bot_le
    · have hpos : EReal.exp (mandelbrojtAssociatedFun M t) ≠ 0 :=
        ((ENNReal.div_pos (pow_ne_zero p (ENNReal.ofReal_pos.mpr
          (lt_of_lt_of_le zero_lt_one t.2)).ne') ENNReal.ofReal_ne_top).trans_le hexp).ne'
      rw [ENNReal.div_le_iff hpos hlt.ne]
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hMp).ne' ENNReal.ofReal_ne_top] at hexp
      exact hexp.trans_eq (mul_comm _ _)
  rw [mandelbrojtWeightSeq_apply]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hMp.le] at hto

/-- Exact equality above quotient threshold `1`: if `M` is positive, log-convex, and
`IsProperWeight M`, then `mandelbrojtWeightSeq M p = M p` whenever `p ≥ 1` and
`weightQuot M p ≥ 1`. -/
theorem mandelbrojtWeightSeq_eq_of_one_le_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M)
    {p : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ Ultradifferentiable.weightQuot M p) :
    mandelbrojtWeightSeq M p = M p := by
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  refine le_antisymm (mandelbrojtWeightSeq_le hM hp1) ?_
  have hle_succ : Ultradifferentiable.weightQuot M p ≤ Ultradifferentiable.weightQuot M (p + 1) :=
    ((isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc) hp1 (by simp) (Nat.le_succ p)
  have hω := mandelbrojtAssociatedFun_eq_log_of_mem_Icc_weightQuot hM hlc hp1 le_rfl hle_succ
  let t : ℝ := Ultradifferentiable.weightQuot M p
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one hq1
  have hterm : ENNReal.ofReal t ^ p / EReal.exp (mandelbrojtAssociatedFun M t) =
      ENNReal.ofReal (M p) := by
    rw [hω, EReal.exp_coe, Real.exp_log (div_pos (pow_pos ht_pos p) hMp),
      ← ENNReal.ofReal_pow ht_pos.le p,
      ← ENNReal.ofReal_div_of_pos (div_pos (pow_pos ht_pos p) hMp),
      div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_pos ht_pos p).ne']
  have htop : (⨆ s : {r : ℝ // 1 ≤ r},
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun M s)) ≠ ⊤ := by
    have hpos_m := isPosSeq_iff.mp (isPosSeq_mandelbrojtWeightSeq hM hp) p
    rw [mandelbrojtWeightSeq_apply] at hpos_m
    exact (ENNReal.toReal_pos_iff.mp hpos_m).2.ne
  rw [mandelbrojtWeightSeq_apply]
  have hle_sup : ENNReal.ofReal (M p) ≤ ⨆ s : {r : ℝ // 1 ≤ r},
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun M s) :=
    hterm.symm.trans_le (le_iSup (fun s : {r : ℝ // 1 ≤ r} ↦
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun M s)) ⟨t, hq1⟩)
  have hto := ENNReal.toReal_mono htop hle_sup
  rwa [ENNReal.toReal_ofReal hMp.le] at hto

/-- Under `IsPosSeq M`, `IsLogConvexWeightSeq M`, and `IsProperWeight M`, eventually
`mandelbrojtWeightSeq M p = M p`. -/
theorem eventually_mandelbrojtWeightSeq_eq {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M) :
    ∀ᶠ p : ℕ in atTop, mandelbrojtWeightSeq M p = M p := by
  have htend := (isProperWeight_iff_tendsto_weightQuot_atTop hM hlc).mp hp
  filter_upwards [eventually_ge_atTop 1, htend.eventually_ge_atTop 1] with p hp1 hq1
  exact mandelbrojtWeightSeq_eq_of_one_le_weightQuot hM hlc hp hp1 hq1

/-- Sequence identities under normalization: if `M ∈ 𝓛𝒞` and `M 1 = 1` (equivalently
`weightQuot M 1 = 1`), then `M^{lc}_p = M_p = M̲_p = M̲̲_p` for all `p ≥ 1`. -/
theorem doubleUnderline_eq_of_inLCClass_one {M : ℕ → ℝ} (hM : InLCClass M) (h1 : M 1 = 1) :
    ∀ p : ℕ, 1 ≤ p →
      logConvexMinorant M p = M p ∧ associatedWeightSeq M p = M p ∧
        mandelbrojtWeightSeq M p = M p := by
  rcases inLCClass_iff.mp hM with ⟨hpos, hnorm, hlc, hprop⟩
  intro p hp
  have hlc_eq : logConvexMinorant M p = M p :=
    congrFun ((logConvexMinorant_eq_self_iff hpos).mpr hlc) p
  have hass_eq : associatedWeightSeq M p = M p := by
    rw [← logConvexMinorant_eq_associatedWeightSeq hpos hprop p, hlc_eq]
  have hq1 : 1 ≤ Ultradifferentiable.weightQuot M p := by
    have hq_one : Ultradifferentiable.weightQuot M 1 = 1 := by
      rw [Ultradifferentiable.weightQuot_def, Nat.sub_self, h1,
        (isNormalizedWeightSeq_iff.mp hnorm).1, div_one]
    exact hq_one ▸ hM.monotone_weightQuot hp
  exact ⟨hlc_eq, hass_eq, mandelbrojtWeightSeq_eq_of_one_le_weightQuot hpos hlc hprop hp hq1⟩

/-- Associated-function identities on each quotient interval `[μ_p, μ_{p+1}]` and on `[1, +∞)`
when `M ∈ 𝓛𝒞` and `M 1 = 1`. -/
theorem associatedFun_eq_on_Icc_weightQuot_of_inLCClass_one {M : ℕ → ℝ} (hM : InLCClass M)
    (h1 : M 1 = 1) :
    (∀ p : ℕ, 1 ≤ p →
      ∀ t ∈ Set.Icc (Ultradifferentiable.weightQuot M p)
        (Ultradifferentiable.weightQuot M (p + 1)),
        associatedFun M t = traceAssociatedFun M t ∧
          associatedFun M t = mandelbrojtAssociatedFun M t ∧
          associatedFun M t = ((Real.log (t ^ p / M p) : ℝ) : EReal)) ∧
    (∀ t : ℝ, 1 ≤ t →
      associatedFun M t = traceAssociatedFun M t ∧
        associatedFun M t = mandelbrojtAssociatedFun M t) := by
  rcases inLCClass_iff.mp hM with ⟨hpos, hnorm, hlc, _⟩
  have h0 : M 0 = 1 := (isNormalizedWeightSeq_iff.mp hnorm).1
  have hq_one : Ultradifferentiable.weightQuot M 1 = 1 := by
    rw [Ultradifferentiable.weightQuot_def, Nat.sub_self, h1, h0, div_one]
  refine ⟨fun p hp t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have htr := congrFun (associatedFun_eq_traceAssociatedFun_of_zero_eq_one hpos h0) t
    have hma := (inLCClass_associatedFun_eq_mandelbrojt hM
      ((hM.monotone_weightQuot hp).trans ht.1)).2
    have hval := associatedFun_eq_log_of_mem_Icc_weightQuot hpos hlc hp ht.1 ht.2
    rw [h0, one_mul] at hval; exact ⟨htr, hma, hval⟩
  · have hq_t : Ultradifferentiable.weightQuot M 1 ≤ t := by rwa [hq_one]
    have hc := inLCClass_associatedFun_eq_mandelbrojt hM hq_t
    exact ⟨hc.1.symm, hc.2⟩

/-- First-quadrant counterexample (`M_0 = e`, `M_1 = 1`, `M_p = exp(p^2) ≥ e` for `p ≥ 2`),
satisfying `1 ≤ M_p` and `IsProperWeight M`, yet `M̲̲_0 ≠ M^{lc}_0`. -/
noncomputable def firstQuadCounterexSeq (p : ℕ) : ℝ :=
  if p = 0 then Real.exp 1 else if p = 1 then 1 else Real.exp ((p : ℝ) ^ 2)

theorem firstQuadCounterexSeq_def :
    firstQuadCounterexSeq = fun p : ℕ ↦
      if p = 0 then Real.exp 1 else if p = 1 then 1 else Real.exp ((p : ℝ) ^ 2) := by rfl

@[simp, grind =]
theorem firstQuadCounterexSeq_apply (p : ℕ) :
    firstQuadCounterexSeq p =
      if p = 0 then Real.exp 1 else if p = 1 then 1 else Real.exp ((p : ℝ) ^ 2) := by rfl

/-- Positivity, first-quadrant bound `1 ≤ M_p`, and `IsProperWeight` for
`firstQuadCounterexSeq`. -/
theorem firstQuadCounterexSeq_props :
    IsPosSeq firstQuadCounterexSeq ∧
      (∀ p : ℕ, 1 ≤ firstQuadCounterexSeq p) ∧
      firstQuadCounterexSeq 0 = Real.exp 1 ∧
      firstQuadCounterexSeq 1 = 1 ∧
      (∀ p : ℕ, 2 ≤ p → Real.exp 1 ≤ firstQuadCounterexSeq p) ∧
      Ultradifferentiable.IsProperWeight firstQuadCounterexSeq := by
  have h1 : ∀ p : ℕ, 1 ≤ firstQuadCounterexSeq p := fun p ↦ by
    rw [firstQuadCounterexSeq_apply]
    split_ifs
    exacts [(Real.one_lt_exp_iff.mpr zero_lt_one).le, le_rfl, Real.one_le_exp (sq_nonneg _)]
  have hpos : IsPosSeq firstQuadCounterexSeq :=
    isPosSeq_iff.mpr fun p ↦ lt_of_lt_of_le zero_lt_one (h1 p)
  have h2 : ∀ p : ℕ, 2 ≤ p → Real.exp 1 ≤ firstQuadCounterexSeq p := fun p hp ↦ by
    rw [firstQuadCounterexSeq_apply]
    split_ifs with h0 h1
    · omega
    · omega
    · exact Real.exp_le_exp.mpr (by
        have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        nlinarith)
  have hprop : Ultradifferentiable.IsProperWeight firstQuadCounterexSeq := by
    rw [isProperWeight_iff_tendsto_log_div_atTop hpos]
    have hev : (fun p : ℕ ↦ (Real.log ∘ firstQuadCounterexSeq) p / (p : ℝ)) =ᶠ[atTop]
        fun p : ℕ ↦ (p : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with p hp
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Function.comp_def, firstQuadCounterexSeq_apply]
      split_ifs with h0 h1
      · omega
      · omega
      · rw [Real.log_exp, sq, mul_div_cancel_right₀ _ hp_ne]
    exact tendsto_natCast_atTop_atTop.congr' hev.symm
  exact ⟨hpos, h1, by simp, by simp, h2, hprop⟩

/-- At `p = 0`, `mandelbrojtWeightSeq firstQuadCounterexSeq 0 = 1 ≠ Real.exp 1 =
logConvexMinorant firstQuadCounterexSeq 0`. -/
theorem mandelbrojtWeightSeq_firstQuadCounterexSeq_zero_ne :
    mandelbrojtWeightSeq firstQuadCounterexSeq 0 = 1 ∧
      logConvexMinorant firstQuadCounterexSeq 0 = Real.exp 1 ∧
      mandelbrojtWeightSeq firstQuadCounterexSeq 0 ≠ logConvexMinorant firstQuadCounterexSeq 0 := by
  have ⟨hpos, h1, h0, _, _, _⟩ := firstQuadCounterexSeq_props
  have hlc0 : logConvexMinorant firstQuadCounterexSeq 0 = Real.exp 1 := by
    rw [logConvexMinorant_zero_eq hpos, h0]
  have hω_nonneg : ∀ t : ℝ, 1 ≤ t → 0 ≤ mandelbrojtAssociatedFun firstQuadCounterexSeq t := by
    intro t ht; rw [mandelbrojtAssociatedFun_apply]
    refine le_iSup_of_le ⟨1, Nat.one_pos⟩ ?_
    simp only [firstQuadCounterexSeq_apply, one_ne_zero, ↓reduceIte, pow_one,
      ENNReal.ofReal_one, div_one, ENNReal.zero_le_log_iff, ENNReal.one_le_ofReal]
    exact ht
  have hω_at_one : mandelbrojtAssociatedFun firstQuadCounterexSeq 1 = 0 := by
    refine le_antisymm ?_ (hω_nonneg 1 le_rfl)
    rw [mandelbrojtAssociatedFun_apply]
    refine iSup_le fun ⟨q, _⟩ ↦ ?_
    rw [ENNReal.ofReal_one, one_pow, ENNReal.log_le_zero_iff, ENNReal.div_le_iff
      (ENNReal.ofReal_pos.mpr (isPosSeq_iff.mp hpos q)).ne' ENNReal.ofReal_ne_top,
      one_mul, ENNReal.one_le_ofReal]
    exact h1 q
  have hsup : (⨆ t : {s : ℝ // 1 ≤ s},
      ENNReal.ofReal (t : ℝ) ^ 0 / EReal.exp (mandelbrojtAssociatedFun firstQuadCounterexSeq t)) =
      1 := by
    refine le_antisymm (iSup_le fun t ↦ ?_) ?_
    · have hexp := EReal.exp_monotone (hω_nonneg t.1 t.2); rw [EReal.exp_zero] at hexp
      rw [pow_zero]; exact ENNReal.div_le_of_le_mul (by rwa [one_mul])
    · refine le_iSup_of_le ⟨1, le_rfl⟩ ?_
      rw [pow_zero, hω_at_one, EReal.exp_zero, div_one]
  have hm0 : mandelbrojtWeightSeq firstQuadCounterexSeq 0 = 1 := by
    rw [mandelbrojtWeightSeq_apply, hsup, ENNReal.toReal_one]
  exact ⟨hm0, hlc0, by rw [hm0, hlc0]; exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne⟩

/-- Normalized first-quadrant modification setting `M^n_p = 1` for `0 ≤ p < q₀` and `M^n_p = M_p`
for `p ≥ q₀`. -/
def normFirstQuadSeq (M : ℕ → ℝ) (q₀ p : ℕ) : ℝ :=
  if p < q₀ then 1 else M p

theorem normFirstQuadSeq_def (M : ℕ → ℝ) (q₀ : ℕ) :
    normFirstQuadSeq M q₀ = fun p : ℕ ↦ if p < q₀ then 1 else M p := by rfl

@[simp, grind =]
theorem normFirstQuadSeq_apply (M : ℕ → ℝ) (q₀ p : ℕ) :
    normFirstQuadSeq M q₀ p = if p < q₀ then 1 else M p := by rfl

/-- `normFirstQuadSeq M q₀` preserves positivity. -/
theorem isPosSeq_normFirstQuadSeq {M : ℕ → ℝ} (hM : IsPosSeq M) (q₀ : ℕ) :
    IsPosSeq (normFirstQuadSeq M q₀) := isPosSeq_iff.mpr fun p ↦ by
  rw [normFirstQuadSeq_apply]; split_ifs
  exacts [zero_lt_one, isPosSeq_iff.mp hM p]

/-- `normFirstQuadSeq M q₀` is strongly equivalent to `M`. -/
theorem strongWeightSeqEquiv_normFirstQuadSeq {M : ℕ → ℝ} (hM : IsPosSeq M) (q₀ : ℕ) :
    StrongWeightSeqEquiv M (normFirstQuadSeq M q₀) := by
  let C : ℝ := 1 + ∑ i ∈ Finset.range q₀, max (M i) (M i)⁻¹
  have hC1 : 1 ≤ C := by
    dsimp only [C]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range q₀) ↦
      le_max_of_le_left (c := (M i)⁻¹) (isPosSeq_iff.mp hM i).le)]
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine strongWeightSeqEquiv_iff.mpr ⟨C, hC1, fun p ↦ ?_⟩
  rw [normFirstQuadSeq_apply]
  split_ifs with hp
  · have hMp : 0 < M p := isPosSeq_iff.mp hM p
    have hmem : p ∈ Finset.range q₀ := Finset.mem_range.mpr hp
    have hsingle_le : max (M p) (M p)⁻¹ ≤ ∑ i ∈ Finset.range q₀, max (M i) (M i)⁻¹ :=
      Finset.single_le_sum (fun i _ ↦
        le_max_of_le_left (c := (M i)⁻¹) (isPosSeq_iff.mp hM i).le) hmem
    have hleC : M p ≤ C := by dsimp only [C]; linarith [le_max_left (M p) (M p)⁻¹]
    have hinv_leC : (M p)⁻¹ ≤ C := by dsimp only [C]; linarith [le_max_right (M p) (M p)⁻¹]
    refine ⟨?_, by simpa using hleC⟩
    rw [one_div, mul_one, inv_le_comm₀ hC0 hMp]
    exact hinv_leC
  · have hMp : 0 ≤ M p := (isPosSeq_iff.mp hM p).le
    have hinv1 : 1 / C ≤ 1 := by rw [one_div]; exact inv_le_one_of_one_le₀ hC1
    exact ⟨(mul_le_mul_of_nonneg_right hinv1 hMp).trans_eq (one_mul _),
      (one_mul (M p)).symm.trans_le (mul_le_mul_of_nonneg_right hC1 hMp)⟩

/-- `normFirstQuadSeq M q₀` preserves `IsProperWeight`. -/
theorem isProperWeight_normFirstQuadSeq {M : ℕ → ℝ}
    (hp : Ultradifferentiable.IsProperWeight M) (q₀ : ℕ) :
    Ultradifferentiable.IsProperWeight (normFirstQuadSeq M q₀) := by
  rw [Ultradifferentiable.isProperWeight_iff] at hp ⊢
  refine hp.congr' ?_
  filter_upwards [eventually_ge_atTop q₀] with p hpq
  rw [normFirstQuadSeq_apply]
  split_ifs with h
  · omega
  · rfl

/-- Additive associated-function bound from `StrongWeightSeqEquiv`. -/
theorem associatedFun_sub_le_of_strongWeightSeqEquiv {M N : ℕ → ℝ} (hM : IsPosSeq M)
    (hN : IsPosSeq N) (heq : StrongWeightSeqEquiv M N) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t : ℝ, 0 ≤ t →
        associatedFun M t - (C : EReal) ≤ associatedFun N t ∧
          associatedFun N t ≤ associatedFun M t + (C : EReal)) ∧
      (∀ t : ℝ, 0 ≤ t →
        traceAssociatedFun M t - (C : EReal) ≤ traceAssociatedFun N t ∧
          traceAssociatedFun N t ≤ traceAssociatedFun M t + (C : EReal)) := by
  rcases strongWeightSeqEquiv_iff.mp heq with ⟨K, hK1, hK⟩
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  let C : ℝ := 2 * Real.log K
  have hC0 : 0 ≤ C := mul_nonneg zero_le_two (Real.log_nonneg hK1)
  have hbound : ∀ {A B : ℕ → ℝ}, IsPosSeq A → IsPosSeq B →
      (∀ p : ℕ, 1 / K * B p ≤ A p ∧ A p ≤ K * B p) →
      ∀ t : ℝ, 0 ≤ t →
        associatedFun A t ≤ associatedFun B t + (C : EReal) ∧
          traceAssociatedFun A t ≤ traceAssociatedFun B t + (C : EReal) := by
    intro A B hA hB hAB t _ht
    have hK2 : ENNReal.log (ENNReal.ofReal (K ^ 2)) = (C : EReal) := by
      rw [ENNReal.log_ofReal_of_pos (sq_pos_of_pos hK0), Real.log_pow]; rfl
    refine ⟨?_, ?_⟩
    · rw [associatedFun_apply, associatedFun_apply]
      refine iSup_le fun p ↦ ?_
      have hBp : 0 < B p := isPosSeq_iff.mp hB p
      have hAp : 0 < A p := isPosSeq_iff.mp hA p
      have hratio : ENNReal.ofReal (A 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (A p) ≤
          ENNReal.ofReal (K ^ 2) *
            (ENNReal.ofReal (B 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (B p)) := by
        have h0_le : ENNReal.ofReal (A 0) ≤ ENNReal.ofReal K * ENNReal.ofReal (B 0) := by
          rw [← ENNReal.ofReal_mul hK0.le]; exact ENNReal.ofReal_le_ofReal (hAB 0).2
        have hp_le : (ENNReal.ofReal (A p))⁻¹ ≤ ENNReal.ofReal K * (ENNReal.ofReal (B p))⁻¹ := by
          rw [← ENNReal.ofReal_inv_of_pos hAp, ← ENNReal.ofReal_inv_of_pos hBp,
            ← ENNReal.ofReal_mul hK0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := (hAB p).1
          rw [one_div, inv_mul_le_iff₀ hK0] at h1
          rw [inv_le_iff_one_le_mul₀ hAp]
          calc (1 : ℝ) = B p * (B p)⁻¹ := (mul_inv_cancel₀ hBp.ne').symm
            _ ≤ (K * A p) * (B p)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hBp.le)
            _ = (K * (B p)⁻¹) * A p := by ring
        calc ENNReal.ofReal (A 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (A p)
            = ENNReal.ofReal (A 0) * ENNReal.ofReal t ^ p * (ENNReal.ofReal (A p))⁻¹ := by
              rw [div_eq_mul_inv]
          _ ≤ (ENNReal.ofReal K * ENNReal.ofReal (B 0)) * ENNReal.ofReal t ^ p *
                (ENNReal.ofReal K * (ENNReal.ofReal (B p))⁻¹) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h0_le bot_le) hp_le bot_le bot_le
          _ = ENNReal.ofReal (K ^ 2) *
                (ENNReal.ofReal (B 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (B p)) := by
              rw [sq, ENNReal.ofReal_mul hK0.le, div_eq_mul_inv]; ring
      have hlog := ENNReal.log_monotone hratio
      rw [ENNReal.log_mul_add, hK2, add_comm] at hlog
      exact hlog.trans (add_le_add_left (le_iSup (fun q : ℕ ↦
        ENNReal.log (ENNReal.ofReal (B 0) * ENNReal.ofReal t ^ q / ENNReal.ofReal (B q))) p) _)
    · rw [traceAssociatedFun_apply, traceAssociatedFun_apply]
      refine iSup_le fun p ↦ ?_
      have hBp : 0 < B p := isPosSeq_iff.mp hB p
      have hAp : 0 < A p := isPosSeq_iff.mp hA p
      have hp_le : (ENNReal.ofReal (A p))⁻¹ ≤
          ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal (B p))⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos hAp, ← ENNReal.ofReal_inv_of_pos hBp,
          ← ENNReal.ofReal_mul (sq_nonneg K)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := (hAB p).1
        rw [one_div, inv_mul_le_iff₀ hK0] at h1
        have hK_le : K ≤ K ^ 2 := by nlinarith
        rw [inv_le_iff_one_le_mul₀ hAp]
        calc (1 : ℝ) = B p * (B p)⁻¹ := (mul_inv_cancel₀ hBp.ne').symm
          _ ≤ (K * A p) * (B p)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hBp.le)
          _ ≤ (K ^ 2 * A p) * (B p)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le hAp.le)
                (inv_nonneg.mpr hBp.le)
          _ = (K ^ 2 * (B p)⁻¹) * A p := by ring
      have hratio : ENNReal.ofReal t ^ p / ENNReal.ofReal (A p) ≤
          ENNReal.ofReal (K ^ 2) * (ENNReal.ofReal t ^ p / ENNReal.ofReal (B p)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left hp_le bot_le).trans_eq (by ring)
      have hlog := ENNReal.log_monotone hratio
      rw [ENNReal.log_mul_add, hK2, add_comm] at hlog
      exact hlog.trans (add_le_add_left (le_iSup (fun q : ℕ ↦
        ENNReal.log (ENNReal.ofReal t ^ q / ENNReal.ofReal (B q))) p) _)
  have hK_symm : ∀ p : ℕ, 1 / K * M p ≤ N p ∧ N p ≤ K * M p := fun p ↦ by
    refine ⟨?_, ?_⟩
    · rw [one_div, inv_mul_le_iff₀ hK0]; exact (hK p).2
    · have h := (hK p).1; rw [one_div, inv_mul_eq_div, div_le_iff₀ hK0] at h
      exact h.trans_eq (mul_comm _ _)
  refine ⟨C, hC0, fun t ht ↦ ⟨?_, (hbound hN hM hK_symm t ht).1⟩,
      fun t ht ↦ ⟨?_, (hbound hN hM hK_symm t ht).2⟩⟩
  · exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot C))
      (Or.inl (EReal.coe_ne_top C))).mpr (hbound hM hN hK t ht).1
  · exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot C))
      (Or.inl (EReal.coe_ne_top C))).mpr (hbound hM hN hK t ht).2

/-- If `q₀ ≥ 2` and `1 ≤ M p` for all `p ≥ q₀`, then `logConvexMinorant (normFirstQuadSeq M q₀)`
belongs to `𝓛𝒞` and agrees with `mandelbrojtWeightSeq (normFirstQuadSeq M q₀)` for `p ≥ 1`. -/
theorem logConvexMinorant_normFirstQuadSeq_inLCClass {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) {q₀ : ℕ} (hq₀ : 2 ≤ q₀)
    (hge : ∀ p : ℕ, q₀ ≤ p → 1 ≤ M p) :
    InLCClass (logConvexMinorant (normFirstQuadSeq M q₀)) ∧
      (∀ p : ℕ, 1 ≤ p → logConvexMinorant (normFirstQuadSeq M q₀) p =
        mandelbrojtWeightSeq (normFirstQuadSeq M q₀) p) := by
  let Mn := normFirstQuadSeq M q₀
  have hMn_pos : IsPosSeq Mn := isPosSeq_normFirstQuadSeq hM q₀
  have hMn_prop : Ultradifferentiable.IsProperWeight Mn :=
    isProperWeight_normFirstQuadSeq hp q₀
  have hMn_ι : 0 < weightRootLiminf Mn := by
    rw [(isProperWeight_iff_weightRootLiminf_eq_top hMn_pos).mp hMn_prop]; exact bot_lt_top
  have hMn_ge1 : ∀ p : ℕ, 1 ≤ Mn p := fun p ↦ by
    dsimp only [Mn]; rw [normFirstQuadSeq_apply]
    split_ifs with h
    · exact le_rfl
    · exact hge p (not_lt.mp h)
  have hMn0 : Mn 0 = 1 := by simp [Mn, normFirstQuadSeq_apply, show 0 < q₀ by omega]
  have hMn1 : Mn 1 = 1 := by simp [Mn, normFirstQuadSeq_apply, show 1 < q₀ by omega]
  have hlc_ge1 : ∀ p : ℕ, 1 ≤ logConvexMinorant Mn p := fun p ↦ by
    refine le_logConvexMinorant (fun _ ↦ zero_le_one)
      (isLogConvexWeightSeq_iff.mpr fun _ _ ↦ by simp) hMn_ge1 p
  have hlc0 : logConvexMinorant Mn 0 = 1 := by rw [logConvexMinorant_zero_eq hMn_pos, hMn0]
  have hlc1 : logConvexMinorant Mn 1 = 1 :=
    le_antisymm ((logConvexMinorant_le hMn_pos 1).trans_eq hMn1) (hlc_ge1 1)
  have hlc_in : InLCClass (logConvexMinorant Mn) := inLCClass_iff.mpr
    ⟨isPosSeq_logConvexMinorant_of_weightRootLiminf_pos hMn_pos hMn_ι,
      isNormalizedWeightSeq_iff.mpr ⟨hlc0, by rw [hlc0, hlc1]⟩,
      isLogConvexWeightSeq_logConvexMinorant hMn_pos,
      isProperWeight_logConvexMinorant hMn_pos hMn_prop⟩
  refine ⟨hlc_in, fun p hp1 ↦ ?_⟩
  have htr_ma : ∀ t : ℝ, 1 ≤ t → traceAssociatedFun Mn t = mandelbrojtAssociatedFun Mn t := by
    intro t ht1
    refine le_antisymm ?_ ?_
    · rw [traceAssociatedFun_apply]
      refine iSup_le fun q ↦ ?_
      rcases q with _ | n
      · simp only [pow_zero, hMn0, ENNReal.ofReal_one, div_one, ENNReal.log_one]
        rw [mandelbrojtAssociatedFun_apply]
        refine le_iSup_of_le ⟨1, Nat.one_pos⟩ ?_
        rw [pow_one, hMn1, ENNReal.ofReal_one, div_one, ENNReal.zero_le_log_iff,
          ENNReal.one_le_ofReal]
        exact ht1
      · rw [mandelbrojtAssociatedFun_apply]
        exact le_iSup (fun r : {k : ℕ // 0 < k} ↦
          ENNReal.log (ENNReal.ofReal t ^ (r : ℕ) / ENNReal.ofReal (Mn r)))
          ⟨n + 1, Nat.succ_pos n⟩
    · rw [mandelbrojtAssociatedFun_apply, traceAssociatedFun_apply]
      exact iSup_le fun ⟨r, _⟩ ↦ le_iSup (fun q : ℕ ↦
        ENNReal.log (ENNReal.ofReal t ^ q / ENNReal.ofReal (Mn q))) r
  have htr_le1 : ∀ t : ℝ, 0 < t → t ≤ 1 → traceAssociatedFun Mn t = 0 := fun t ht0 ht1 ↦ by
    refine le_antisymm ?_ ?_
    · rw [traceAssociatedFun_apply]
      refine iSup_le fun q ↦ ?_
      rw [ENNReal.log_le_zero_iff,
        ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (isPosSeq_iff.mp hMn_pos q)).ne'
          ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_pow ht0.le q,
          ENNReal.ofReal_le_ofReal_iff (isPosSeq_iff.mp hMn_pos q).le]
      exact (pow_le_one₀ ht0.le ht1).trans (hMn_ge1 q)
    · rw [traceAssociatedFun_apply]
      refine le_iSup_of_le 0 ?_
      simp [hMn0]
  have hsup_eq : (⨆ s : {t : ℝ // 0 < t},
      ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (traceAssociatedFun Mn s)) =
      ⨆ s : {t : ℝ // 1 ≤ t},
        ENNReal.ofReal (s : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun Mn s) := by
    refine le_antisymm (iSup_le fun ⟨s, hs⟩ ↦ ?_) (iSup_le fun ⟨s, hs⟩ ↦ ?_)
    · by_cases hs1 : 1 ≤ s
      · rw [htr_ma s hs1]
        exact le_iSup (fun t : {r : ℝ // 1 ≤ r} ↦
          ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (mandelbrojtAssociatedFun Mn t)) ⟨s, hs1⟩
      · push Not at hs1
        rw [htr_le1 s hs hs1.le, EReal.exp_zero, div_one]
        have hle1 : ENNReal.ofReal s ^ p ≤ 1 := by
          rw [← ENNReal.ofReal_pow hs.le p, ENNReal.ofReal_le_one]
          exact pow_le_one₀ hs.le hs1.le
        have hω1 : mandelbrojtAssociatedFun Mn 1 = 0 := by
          rw [← htr_ma 1 le_rfl, htr_le1 1 zero_lt_one le_rfl]
        refine hle1.trans (le_iSup_of_le ⟨1, le_rfl⟩ ?_)
        rw [ENNReal.ofReal_one, one_pow, hω1, EReal.exp_zero, div_one]
    · rw [← htr_ma s hs]
      exact le_iSup (fun t : {r : ℝ // 0 < r} ↦
        ENNReal.ofReal (t : ℝ) ^ p / EReal.exp (traceAssociatedFun Mn t)) ⟨s, by linarith⟩
  rw [(logConvexMinorant_eq_iSup_traceAssociatedFun hMn_pos hMn_prop p).1, hsup_eq,
    mandelbrojtWeightSeq_apply]

/-- For any positive sequence `M` with `IsProperWeight M`, there exists `M^n` strongly
equivalent to `M` such that `(M^n)^{lc} ∈ 𝓛𝒞` and the associated functions of `M` and `M^n`
(as well as `(M^n)^{lc}`) differ by at most an additive constant. -/
theorem exists_normFirstQuadSeq_inLCClass {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    ∃ Mn : ℕ → ℝ, IsPosSeq Mn ∧ StrongWeightSeqEquiv M Mn ∧
      InLCClass (logConvexMinorant Mn) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ t : ℝ, 0 ≤ t →
          associatedFun M t - (C : EReal) ≤ associatedFun Mn t ∧
            associatedFun Mn t ≤ associatedFun M t + (C : EReal)) ∧
        (∀ t : ℝ, 0 ≤ t →
          traceAssociatedFun M t - (C : EReal) ≤ traceAssociatedFun Mn t ∧
            traceAssociatedFun Mn t ≤ traceAssociatedFun M t + (C : EReal)) := by
  have hp' := hp
  rw [Ultradifferentiable.isProperWeight_iff, tendsto_atTop_atTop] at hp'
  rcases hp' 1 with ⟨q₁, hq₁⟩
  let q₀ : ℕ := max q₁ 2
  have hge : ∀ p : ℕ, q₀ ≤ p → 1 ≤ M p := fun p hpq ↦ by
    have hp1 : 1 ≤ p := by omega
    have hroot : 1 ≤ (M p) ^ ((p : ℝ)⁻¹) := hq₁ p ((le_max_left q₁ 2).trans hpq)
    have hpow := pow_le_pow_left₀ zero_le_one hroot p
    rw [one_pow, Real.rpow_inv_natCast_pow (isPosSeq_iff.mp hM p).le (by omega)] at hpow
    exact hpow
  let Mn := normFirstQuadSeq M q₀
  have hMn_pos := isPosSeq_normFirstQuadSeq hM q₀
  have hstr := strongWeightSeqEquiv_normFirstQuadSeq hM q₀
  have hlc := (logConvexMinorant_normFirstQuadSeq_inLCClass hM hp (le_max_right q₁ 2) hge).1
  obtain ⟨C, hC0, hC_ass, hC_tr⟩ := associatedFun_sub_le_of_strongWeightSeqEquiv hM hMn_pos hstr
  exact ⟨Mn, hMn_pos, hstr, hlc, C, hC0, hC_ass, hC_tr⟩

end

end Papers.arxiv_2307_07902
