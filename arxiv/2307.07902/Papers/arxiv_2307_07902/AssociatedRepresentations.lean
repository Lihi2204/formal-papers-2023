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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_07902.AssociatedFunctions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-!
# Representation Formulas and Dual Associated Weight Sequences

Formalization of Section 2.6 of Gerhard Schindl, *"On the regularization of sequences and
associated weight functions"* (`arXiv:2307.07902v3`), together with the sharp growth repair and
counterexample for Section 2.5 and Lemma 2.4, under standard Lean axioms; see
`Papers/arxiv_2307_07902/AssociatedWeightSequences.lean` for Section 2.7.

## Main declarations

* Piecewise representation and analytic properties (`lemma1`, `lemma1equ`):
  `associatedFun_eq_zero_of_nonpos`, `associatedFun_eq_zero_of_le_weightQuot_one`,
  `associatedFun_eq_log_of_mem_Icc_weightQuot`, `associatedFun_toReal_eq_log_of_mem_Icc_weightQuot`,
  `associatedFun_weightQuot`, `associatedFun_toReal_weightQuot`,
  `exists_mem_Icc_weightQuot_of_tendsto_atTop`, `convexOn_associatedFun_exp_toReal`,
  `continuous_associatedFun_toReal`, `continuousOn_associatedFun_toReal`,
  `monotoneOn_associatedFun_toReal`, `tendsto_associatedFun_toReal_atTop`, and the bridges
  `associatedFun_toReal_eq_assocWeight_div_zero`, `associatedFun_toReal_eq_assocWeight` to
  `Ultradifferentiable.assocWeight`.
* Counterexample and sharp growth repair (Section 2.5 and Lemma 2.4): `expQuadWeight`,
  `expQuadWeight_inLCClass`, `associatedFun_expQuadWeight_toReal_le`,
  `tendsto_associatedFun_expQuadWeight_toReal_div_log_cube`,
  `not_forall_tendsto_associatedFun_toReal_div_log_pow_expQuadWeight`,
  `not_forall_tendsto_associatedFun_toReal_sub_log_pow_expQuadWeight`,
  `tendsto_associatedFun_sub_nat_mul_log`, `tendsto_associatedFun_toReal_sub_nat_mul_log`,
  `tendsto_log_div_associatedFun_toReal`, `isLittleO_log_associatedFun_toReal`.
* Integral representation (`intformula`, `counting`, `intrep`) and finite-limit variant
  (`lemma1exotic`) via `Ultradifferentiable.quotCount`:
  `intervalIntegrable_quotCount_div`, `associatedFun_toReal_eq_integral_zero`,
  `associatedFun_toReal_eq_integral_weightQuot_one`, `associatedFun_toReal_eq_sum_quotCount`,
  `pos_and_tendsto_weightQuot_of_tendsto_rpow_inv`, `associatedFun_lt_top_of_lt_lim`,
  `finite_quotCountSet_of_lt_lim`, `associatedFun_exotic_rep`,
  `associatedFun_toReal_eq_integral_zero_of_lt_lim`,
  `associatedFun_toReal_eq_integral_weightQuot_one_of_lt_lim`.

## Source correspondence

* `arXiv:2307.07902v3`, Section 2.5 (`L231`) and Section 2.6, Lemma 2.4: piecewise formula,
  continuity, convexity of `ω_M ∘ exp`, and sharp
  logarithmic growth repair.
* `arXiv:2307.07902v3`, Section 2.6, Lemma 2.5 and Lemma 2.6: integral representations via
  `Ultradifferentiable.quotCount` in the proper and finite-limit regimes.

## Formalization Notes

* Section 2.5 (`L231`) and Lemma 2.4 (`\label{lemma1}`, `L274`) assert that `ω_M` grows faster
  than `t ↦ (log t)^p` for all `p ∈ ℕ`. This fails for `expQuadWeight q = exp(q^2) ∈ 𝓛𝒞`, where
  `ω_M(t) ≤ (log t)^2 / 4` for all `t ≥ 1`. Formalized with `expQuadWeight` and the sharp
  repairs `ω_M(t) - p log t → +∞` (`p ∈ ℕ`) and `log t = o(ω_M(t))` as `t → +∞`.
-/

namespace Papers.arxiv_2307_07902

open Filter MeasureTheory Topology
open scoped ENNReal

public section

/-! ### Section 2.6 (Lemma 2.4): Piecewise representation and analytic properties -/

/-- For any positive sequence `M` and `t ≤ 0`, `associatedFun M t = 0`. -/
theorem associatedFun_eq_zero_of_nonpos {M : ℕ → ℝ} (hM : IsPosSeq M) {t : ℝ} (ht : t ≤ 0) :
    associatedFun M t = 0 := by
  have h0_ne : ENNReal.ofReal (M 0) ≠ 0 := (ENNReal.ofReal_pos.mpr (isPosSeq_iff.mp hM 0)).ne'
  rw [associatedFun_apply]
  refine le_antisymm (iSup_le fun p ↦ ?_) (le_iSup_of_le 0 ?_)
  · rcases p with _ | n
    · simp [ENNReal.div_self h0_ne ENNReal.ofReal_ne_top]
    · simp [ENNReal.ofReal_eq_zero.mpr ht, zero_pow (Nat.succ_ne_zero n)]
  · simp [ENNReal.div_self h0_ne ENNReal.ofReal_ne_top]

/-- Initial-interval vanishing: for a positive log-convex sequence `M`, `associatedFun M` vanishes
on `[0, weightQuot M 1]`. -/
theorem associatedFun_eq_zero_of_le_weightQuot_one {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ Ultradifferentiable.weightQuot M 1) :
    associatedFun M t = 0 := by
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  refine le_antisymm ?_ (associatedFun_nonneg hM t)
  rw [associatedFun_apply]
  refine iSup_le fun p ↦ ?_
  rw [ENNReal.log_le_zero_iff]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [ENNReal.div_self (ENNReal.ofReal_pos.mpr hM0).ne' ENNReal.ofReal_ne_top]
  · have hMp : 0 < M p := isPosSeq_iff.mp hM p
    have hprod : M 0 * t ^ p ≤ M p := by
      refine (le_div_iff₀' hM0).mp ?_
      rw [div_zero_eq_prod_weightQuot hM p]
      calc t ^ p = ∏ _i ∈ Finset.Icc 1 p, t := by rw [Finset.prod_const, Nat.card_Icc]; simp
        _ ≤ ∏ i ∈ Finset.Icc 1 p, Ultradifferentiable.weightQuot M i :=
          Finset.prod_le_prod₀ (fun _ _ ↦ ht0) fun i hi ↦
            ht1.trans (hmono (by simp) (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).1)
    rw [← ENNReal.ofReal_pow ht0 p, ← ENNReal.ofReal_mul hM0.le,
      ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hMp).ne' ENNReal.ofReal_ne_top, one_mul]
    exact ENNReal.ofReal_le_ofReal hprod

/-- Piecewise logarithmic formula: for a positive log-convex sequence `M` and `p ≥ 1`, on
`[weightQuot M p, weightQuot M (p + 1)]` we have `ω_M(t) = log (M 0 * t ^ p / M p)`. -/
theorem associatedFun_eq_log_of_mem_Icc_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (hlo : Ultradifferentiable.weightQuot M p ≤ t)
    (hhi : t ≤ Ultradifferentiable.weightQuot M (p + 1)) :
    associatedFun M t = (Real.log (M 0 * t ^ p / M p) : EReal) := by
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M p := isPosSeq_iff.mp hM p
  have ht0 : 0 < t := lt_of_lt_of_le (weightQuot_pos hM p) hlo
  have hpos_p : 0 < M 0 * t ^ p / M p := div_pos (mul_pos hM0 (pow_pos ht0 p)) hMp
  have hterm_p :
      ENNReal.log (ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ p / ENNReal.ofReal (M p)) =
        (Real.log (M 0 * t ^ p / M p) : EReal) := by
    rw [← ENNReal.ofReal_pow ht0.le p, ← ENNReal.ofReal_mul hM0.le,
      ← ENNReal.ofReal_div_of_pos hMp, ENNReal.log_ofReal_of_pos hpos_p]
  refine le_antisymm ?_ ?_
  · rw [associatedFun_apply]
    refine iSup_le fun q ↦ ?_
    have hMq : 0 < M q := isPosSeq_iff.mp hM q
    rw [← ENNReal.ofReal_pow ht0.le q, ← ENNReal.ofReal_mul hM0.le,
      ← ENNReal.ofReal_div_of_pos hMq,
      ENNReal.log_ofReal_of_pos (div_pos (mul_pos hM0 (pow_pos ht0 q)) hMq),
      EReal.coe_le_coe_iff]
    refine Real.log_le_log (div_pos (mul_pos hM0 (pow_pos ht0 q)) hMq) ?_
    rw [div_le_div_iff₀ hMq hMp]
    by_cases hqp : q ≤ p
    · have hdiv : M p / M q ≤ t ^ (p - q) := by
        rw [div_eq_prod_weightQuot_Icc hM hqp]
        calc ∏ i ∈ Finset.Icc (q + 1) p, Ultradifferentiable.weightQuot M i
            ≤ ∏ _i ∈ Finset.Icc (q + 1) p, t :=
              Finset.prod_le_prod₀ (fun i _ ↦ (weightQuot_pos hM i).le) fun i hi ↦
                (hmono (by simp only [Finset.mem_Icc] at hi; simp; omega) hp
                  (Finset.mem_Icc.mp hi).2).trans hlo
          _ = t ^ (p - q) := by
              rw [Finset.prod_const, Nat.card_Icc, show p + 1 - (q + 1) = p - q by omega]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdiv (pow_nonneg ht0.le q)) hM0.le
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hqp] at hmul
      calc M 0 * t ^ q * M p
          = (M 0 * t ^ q * (M p / M q)) * M q := by field_simp [hMq.ne']
        _ ≤ (M 0 * t ^ p) * M q := mul_le_mul_of_nonneg_right hmul hMq.le
    · have hpq : p ≤ q := by omega
      have hdiv : t ^ (q - p) ≤ M q / M p := by
        rw [div_eq_prod_weightQuot_Icc hM hpq]
        calc t ^ (q - p) = ∏ _i ∈ Finset.Icc (p + 1) q, t := by
              rw [Finset.prod_const, Nat.card_Icc, show q + 1 - (p + 1) = q - p by omega]
          _ ≤ ∏ i ∈ Finset.Icc (p + 1) q, Ultradifferentiable.weightQuot M i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ ht0.le) fun i hi ↦
                hhi.trans (hmono (by simp) (by simp only [Finset.mem_Icc] at hi; simp; omega)
                  (Finset.mem_Icc.mp hi).1)
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdiv (pow_nonneg ht0.le p)) hM0.le
      rw [← pow_add, Nat.add_sub_of_le hpq] at hmul
      calc M 0 * t ^ q * M p
          ≤ (M 0 * (t ^ p * (M q / M p))) * M p :=
            mul_le_mul_of_nonneg_right (hmul.trans_eq' (by ring)) hMp.le
        _ = M 0 * t ^ p * M q := by field_simp [hMp.ne']
  · rw [← hterm_p, associatedFun_apply]
    exact le_iSup (fun q : ℕ ↦
      ENNReal.log (ENNReal.ofReal (M 0) * ENNReal.ofReal t ^ q / ENNReal.ofReal (M q))) p

/-- Real-valued version of `associatedFun_eq_log_of_mem_Icc_weightQuot`. -/
theorem associatedFun_toReal_eq_log_of_mem_Icc_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (hlo : Ultradifferentiable.weightQuot M p ≤ t)
    (hhi : t ≤ Ultradifferentiable.weightQuot M (p + 1)) :
    (associatedFun M t).toReal = Real.log (M 0 * t ^ p / M p) := by
  rw [associatedFun_eq_log_of_mem_Icc_weightQuot hM hlc hp hlo hhi, EReal.toReal_coe]

/-- Value of `associatedFun M` at the quotient `weightQuot M p` (`p ≥ 1`). -/
theorem associatedFun_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) :
    associatedFun M (Ultradifferentiable.weightQuot M p) =
      (Real.log (M 0 * (Ultradifferentiable.weightQuot M p) ^ p / M p) : EReal) :=
  associatedFun_eq_log_of_mem_Icc_weightQuot hM hlc hp le_rfl
    ((isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc hp (by simp) (Nat.le_succ p))

/-- Real-valued version of `associatedFun_weightQuot`. -/
theorem associatedFun_toReal_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p) :
    (associatedFun M (Ultradifferentiable.weightQuot M p)).toReal =
      Real.log (M 0 * (Ultradifferentiable.weightQuot M p) ^ p / M p) := by
  rw [associatedFun_weightQuot hM hlc hp, EReal.toReal_coe]

private lemma exists_mem_Icc_weightQuot_of_lt_succ {M : ℕ → ℝ} {t : ℝ}
    (ht : Ultradifferentiable.weightQuot M 1 ≤ t)
    (hex : ∃ n : ℕ, 1 ≤ n ∧ t < Ultradifferentiable.weightQuot M (n + 1)) :
    ∃ p : ℕ, 1 ≤ p ∧ Ultradifferentiable.weightQuot M p ≤ t ∧
      t < Ultradifferentiable.weightQuot M (p + 1) := by
  classical
  let p := Nat.find hex
  have hp : 1 ≤ p ∧ t < Ultradifferentiable.weightQuot M (p + 1) := Nat.find_spec hex
  refine ⟨p, hp.1, ?_, hp.2⟩
  rcases eq_or_lt_of_le hp.1 with hp1 | _
  · simpa [← hp1] using ht
  · have hnot : ¬ (1 ≤ p - 1 ∧ t < Ultradifferentiable.weightQuot M ((p - 1) + 1)) :=
      Nat.find_min hex (by omega)
    rw [show (p - 1) + 1 = p by omega] at hnot
    push Not at hnot
    exact hnot (by omega)

/-- If `weightQuot M` tends to `+∞`, any `t ≥ weightQuot M 1` lies in `[μ_p, μ_{p+1})` for some
`p ≥ 1`. -/
theorem exists_mem_Icc_weightQuot_of_tendsto_atTop {M : ℕ → ℝ}
    (hq : Tendsto (Ultradifferentiable.weightQuot M) atTop atTop)
    {t : ℝ} (ht : Ultradifferentiable.weightQuot M 1 ≤ t) :
    ∃ p : ℕ, 1 ≤ p ∧ Ultradifferentiable.weightQuot M p ≤ t ∧
      t < Ultradifferentiable.weightQuot M (p + 1) :=
  exists_mem_Icc_weightQuot_of_lt_succ ht (by
    rcases (tendsto_atTop_atTop.mp hq) (t + 1) with ⟨N, hN⟩
    exact ⟨max N 1, le_max_right N 1, by linarith [hN (max N 1 + 1) (by omega)]⟩)

/-- Properness implies `weightRootLiminf M = ⊤`. -/
theorem weightRootLiminf_eq_top_of_isProperWeight {M : ℕ → ℝ}
    (hp : Ultradifferentiable.IsProperWeight M) :
    weightRootLiminf M = ⊤ := by
  rw [Ultradifferentiable.isProperWeight_iff] at hp
  rw [weightRootLiminf_def]
  refine Filter.Tendsto.liminf_eq (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun y ↦ ?_)
  filter_upwards [hp.eventually (eventually_gt_atTop (y : ℝ))] with p hpy
  exact ENNReal.coe_lt_ofReal.mpr hpy

/-- Properness implies `0 < weightRootLiminf M`. -/
theorem weightRootLiminf_pos_of_isProperWeight {M : ℕ → ℝ}
    (hp : Ultradifferentiable.IsProperWeight M) :
    0 < weightRootLiminf M := by
  rw [weightRootLiminf_eq_top_of_isProperWeight hp]; exact bot_lt_top

/-- For a positive proper sequence `M`, `(associatedFun M (Real.exp s)).toReal` is the bounded-above
real supremum of the affine family `p ↦ p * s + log (M 0 / M p)`. -/
theorem associatedFun_toReal_eq_iSup_of_exp {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) (s : ℝ) :
    BddAbove (Set.range fun p : ℕ ↦ (p : ℝ) * s + Real.log (M 0 / M p)) ∧
      (associatedFun M (Real.exp s)).toReal =
        ⨆ p : ℕ, ((p : ℝ) * s + Real.log (M 0 / M p)) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hfin := associatedFun_lt_top_of_isProperWeight hM hp (Real.exp_pos s).le
  have hbot := associatedFun_ne_bot hM (Real.exp s)
  have hterm : ∀ p : ℕ,
      ENNReal.log (ENNReal.ofReal (M 0) * ENNReal.ofReal (Real.exp s) ^ p /
        ENNReal.ofReal (M p)) = (((p : ℝ) * s + Real.log (M 0 / M p) : ℝ) : EReal) := fun p ↦ by
    have hMp : 0 < M p := isPosSeq_iff.mp hM p
    rw [← ENNReal.ofReal_pow (Real.exp_pos s).le p, ← ENNReal.ofReal_mul hM0.le,
      ← ENNReal.ofReal_div_of_pos hMp,
      ENNReal.log_ofReal_of_pos (div_pos (mul_pos hM0 (pow_pos (Real.exp_pos s) p)) hMp)]
    congr 1
    rw [mul_div_right_comm, Real.log_mul (div_pos hM0 hMp).ne' (pow_pos (Real.exp_pos s) p).ne',
      Real.log_pow, Real.log_exp, add_comm]
  have hbdd : BddAbove (Set.range fun p : ℕ ↦ (p : ℝ) * s + Real.log (M 0 / M p)) := by
    refine ⟨(associatedFun M (Real.exp s)).toReal, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hle : (((p : ℝ) * s + Real.log (M 0 / M p) : ℝ) : EReal) ≤
        ((associatedFun M (Real.exp s)).toReal : EReal) := by
      rw [EReal.coe_toReal hfin.ne hbot, ← hterm p, associatedFun_apply]
      exact le_iSup (fun q : ℕ ↦ ENNReal.log (ENNReal.ofReal (M 0) *
        ENNReal.ofReal (Real.exp s) ^ q / ENNReal.ofReal (M q))) p
    exact EReal.coe_le_coe_iff.mp hle
  refine ⟨hbdd, le_antisymm ?_ (ciSup_le fun p ↦ ?_)⟩
  · have hle : associatedFun M (Real.exp s) ≤
        ((⨆ p : ℕ, ((p : ℝ) * s + Real.log (M 0 / M p)) : ℝ) : EReal) := by
      rw [associatedFun_apply]
      refine iSup_le fun p ↦ ?_
      rw [hterm p, EReal.coe_le_coe_iff]
      exact le_ciSup hbdd p
    rwa [← EReal.coe_toReal hfin.ne hbot, EReal.coe_le_coe_iff] at hle
  · exact EReal.coe_le_coe_iff.mp (by
      rw [EReal.coe_toReal hfin.ne hbot, ← hterm p, associatedFun_apply]
      exact le_iSup (fun q : ℕ ↦ ENNReal.log (ENNReal.ofReal (M 0) *
        ENNReal.ofReal (Real.exp s) ^ q / ENNReal.ofReal (M q))) p)

/-- For a positive proper sequence `M`, `s ↦ (associatedFun M (Real.exp s)).toReal` is convex
on `ℝ`. -/
theorem convexOn_associatedFun_exp_toReal {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    ConvexOn ℝ Set.univ (fun s ↦ (associatedFun M (Real.exp s)).toReal) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let z : ℝ := a • x + b • y
  have hfz := (associatedFun_toReal_eq_iSup_of_exp hM hp z).2
  have hfx := (associatedFun_toReal_eq_iSup_of_exp hM hp x).1
  have hfy := (associatedFun_toReal_eq_iSup_of_exp hM hp y).1
  have hfx_eq := (associatedFun_toReal_eq_iSup_of_exp hM hp x).2
  have hfy_eq := (associatedFun_toReal_eq_iSup_of_exp hM hp y).2
  dsimp only
  rw [show a • x + b • y = z from rfl, hfz, hfx_eq, hfy_eq]
  refine ciSup_le fun p ↦ ?_
  have haff : (p : ℝ) * z + Real.log (M 0 / M p) =
      a * ((p : ℝ) * x + Real.log (M 0 / M p)) +
        b * ((p : ℝ) * y + Real.log (M 0 / M p)) := by
    calc (p : ℝ) * z + Real.log (M 0 / M p)
        = (p : ℝ) * (a * x + b * y) + (a + b) * Real.log (M 0 / M p) := by
          simp only [z, smul_eq_mul, hab, one_mul]
      _ = a * ((p : ℝ) * x + Real.log (M 0 / M p)) +
            b * ((p : ℝ) * y + Real.log (M 0 / M p)) := by ring
  rw [haff, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup hfx p) ha)
    (mul_le_mul_of_nonneg_left (le_ciSup hfy p) hb)

/-- For a positive proper sequence `M`, `t ↦ (associatedFun M t).toReal` is continuous on `ℝ`. -/
theorem continuous_associatedFun_toReal {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    Continuous (fun t ↦ (associatedFun M t).toReal) := by
  have hcont_exp : Continuous (fun s ↦ (associatedFun M (Real.exp s)).toReal) :=
    continuousOn_univ.mp ((convexOn_associatedFun_exp_toReal hM hp).continuousOn isOpen_univ)
  have hι : 0 < weightRootLiminf M := weightRootLiminf_pos_of_isProperWeight hp
  have hinf : 0 < weightRootInf M := (weightRootLiminf_pos_iff hM).mp hι
  let u : ℝ≥0∞ := min (weightRootInf M) 1
  have hu_lt : u < ⊤ := lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
  let c : ℝ := u.toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos (lt_min hinf zero_lt_one).ne' hu_lt.ne
  have hcont_pos : ContinuousOn (fun t ↦ (associatedFun M t).toReal) (Set.Ioi 0) :=
    (hcont_exp.continuousOn.comp
      (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      (Set.mapsTo_univ _ _)).congr fun t ht ↦ by
        simp [Real.exp_log (Set.mem_Ioi.mp ht)]
  have hcont_small : ContinuousOn (fun t ↦ (associatedFun M t).toReal) (Set.Iio c) := by
    refine (continuousOn_const (c := 0)).congr fun t ht ↦ ?_
    by_cases ht0 : t ≤ 0
    · rw [associatedFun_eq_zero_of_nonpos hM ht0, EReal.toReal_zero]
    · push Not at ht0
      have hof : ENNReal.ofReal t ≤ weightRootInf M := by
        refine (ENNReal.ofReal_le_ofReal (Set.mem_Iio.mp ht).le).trans ?_
        rw [ENNReal.ofReal_toReal hu_lt.ne]
        exact min_le_left _ _
      rw [associatedFun_eq_zero_of_le_weightRootInf hM hι ht0.le hof, EReal.toReal_zero]
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_or_ge 0 t with ht_pos | ht_le
  · exact hcont_pos.continuousAt (isOpen_Ioi.mem_nhds ht_pos)
  · exact hcont_small.continuousAt (isOpen_Iio.mem_nhds (ht_le.trans_lt hc_pos))

/-- For a positive proper sequence `M`, `t ↦ (associatedFun M t).toReal` is continuous on
`[0, +∞)`. -/
theorem continuousOn_associatedFun_toReal {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    ContinuousOn (fun t ↦ (associatedFun M t).toReal) (Set.Ici 0) :=
  (continuous_associatedFun_toReal hM hp).continuousOn

/-- For a positive proper sequence `M`, `t ↦ (associatedFun M t).toReal` is non-decreasing on
`[0, +∞)`. -/
theorem monotoneOn_associatedFun_toReal {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    MonotoneOn (fun t ↦ (associatedFun M t).toReal) (Set.Ici 0) :=
  fun t₁ ht₁ _t₂ ht₂ h12 ↦
    EReal.toReal_le_toReal (monotoneOn_associatedFun M ht₁ ht₂ h12)
      (associatedFun_ne_bot hM t₁) (associatedFun_lt_top_of_isProperWeight hM hp ht₂).ne

/-- For a positive proper sequence `M`, `(associatedFun M t).toReal → +∞` as `t → +∞`. -/
theorem tendsto_associatedFun_toReal_atTop {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    Tendsto (fun t ↦ (associatedFun M t).toReal) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro y
  have htop_ev := (tendsto_associatedFun_atTop hM).eventually
    (Ioi_mem_nhds (EReal.coe_lt_top y : (y : EReal) < ⊤))
  rcases eventually_atTop.mp htop_ev with ⟨N, hN⟩
  refine ⟨max N 0, fun t ht ↦ ?_⟩
  have htop := associatedFun_lt_top_of_isProperWeight hM hp ((le_max_right N 0).trans ht)
  have hbot := associatedFun_ne_bot hM t
  have hlt : (y : EReal) < associatedFun M t := hN t ((le_max_left N 0).trans ht)
  rw [← EReal.coe_toReal htop.ne hbot, EReal.coe_lt_coe_iff] at hlt
  exact hlt.le

/-- Bridge between `(associatedFun M t).toReal` and `Ultradifferentiable.assocWeight` via
normalization `p ↦ M p / M 0`. -/
theorem associatedFun_toReal_eq_assocWeight_div_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ} (ht : 0 ≤ t) :
    (associatedFun M t).toReal = Ultradifferentiable.assocWeight (fun p ↦ M p / M 0) t := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hNpos : IsPosSeq (fun p ↦ M p / M 0) :=
    isPosSeq_iff.mpr fun p ↦ div_pos (isPosSeq_iff.mp hM p) hM0
  have hNprop : Ultradifferentiable.IsProperWeight (fun p ↦ M p / M 0) :=
    (isProperWeight_iff_associatedFun_lt_top hNpos).mpr fun s hs ↦ by
      rw [associatedFun_eq_associatedFun_div_zero hM s]
      exact associatedFun_lt_top_of_isProperWeight hM hp hs
  rw [← associatedFun_eq_associatedFun_div_zero hM t]
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [associatedFun_zero hNpos, EReal.toReal_zero, Ultradifferentiable.assocWeight_def]
    symm
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun k ↦ ?_) fun w hw ↦ ⟨0, by
      simpa [div_self hM0.ne'] using hw⟩
    rcases k with _ | n
    · simp [div_self hM0.ne']
    · simp [zero_pow (Nat.succ_ne_zero n)]
  · rw [← Real.exp_log ht0, (associatedFun_toReal_eq_iSup_of_exp hNpos hNprop (Real.log t)).2,
      Ultradifferentiable.assocWeight_def]
    refine iSup_congr fun k ↦ ?_
    have hk_pos : 0 < M k / M 0 := isPosSeq_iff.mp hNpos k
    rw [div_self hM0.ne',
      Real.log_div (pow_pos (Real.exp_pos (Real.log t)) k).ne' hk_pos.ne',
      Real.log_pow, Real.log_exp, Real.log_div one_ne_zero hk_pos.ne', Real.log_one, zero_sub]
    ring

/-- Bridge to `Ultradifferentiable.assocWeight` when `M 0 = 1`. -/
theorem associatedFun_toReal_eq_assocWeight {M : ℕ → ℝ} (hM : IsPosSeq M) (hM0 : M 0 = 1)
    (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ} (ht : 0 ≤ t) :
    (associatedFun M t).toReal = Ultradifferentiable.assocWeight M t := by
  simpa [hM0, div_one] using associatedFun_toReal_eq_assocWeight_div_zero hM hp ht

/-! ### Erratum 1 Counterexample (`expQuadWeight`) and Sharp Growth Repair (L231, L274) -/

/-- Counterexample weight sequence `M_q = exp(q^2)` belonging to `𝓛𝒞`, witnessing that `ω_M(t)`
need not grow faster than `(log t)^p` for `p ≥ 2`. -/
noncomputable def expQuadWeight (q : ℕ) : ℝ := Real.exp ((q : ℝ) ^ 2)

theorem expQuadWeight_def : expQuadWeight = fun q : ℕ ↦ Real.exp ((q : ℝ) ^ 2) := by rfl

@[simp, grind =]
theorem expQuadWeight_apply (q : ℕ) : expQuadWeight q = Real.exp ((q : ℝ) ^ 2) := by rfl

theorem expQuadWeight_zero : expQuadWeight 0 = 1 := by simp

/-- `expQuadWeight` belongs to the class `𝓛𝒞` (positive, normalized, log-convex, and proper). -/
theorem expQuadWeight_inLCClass : InLCClass expQuadWeight := by
  refine inLCClass_iff.mpr ⟨isPosSeq_iff.mpr fun q ↦ Real.exp_pos _,
    isNormalizedWeightSeq_iff.mpr ⟨by simp, by simp⟩,
    isLogConvexWeightSeq_iff.mpr fun p hp ↦ ?_, ?_⟩
  · rw [expQuadWeight_apply, expQuadWeight_apply, expQuadWeight_apply,
      sq, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [Nat.cast_sub hp]
    push_cast
    nlinarith
  · rw [Ultradifferentiable.isProperWeight_iff]
    have hpow : Tendsto (fun k : ℕ ↦ Real.exp (k : ℝ)) atTop atTop :=
      Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [expQuadWeight_apply, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]

/-- Upper bound `associatedFun expQuadWeight t ≤ (log t)^2 / 4` in `EReal` for `t ≥ 1`. -/
theorem associatedFun_expQuadWeight_le {t : ℝ} (ht : 1 ≤ t) :
    associatedFun expQuadWeight t ≤ ((Real.log t ^ 2 / 4 : ℝ) : EReal) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [associatedFun_apply]
  refine iSup_le fun q ↦ ?_
  rw [expQuadWeight_zero, expQuadWeight_apply, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_pow ht0.le q, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ENNReal.log_ofReal_of_pos (div_pos (pow_pos ht0 q) (Real.exp_pos _)), EReal.coe_le_coe_iff,
    Real.log_div (pow_pos ht0 q).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  linarith [sq_nonneg ((q : ℝ) - Real.log t / 2)]

/-- Upper bound `(associatedFun expQuadWeight t).toReal ≤ (log t)^2 / 4` for `t ≥ 1`. -/
theorem associatedFun_expQuadWeight_toReal_le {t : ℝ} (ht : 1 ≤ t) :
    (associatedFun expQuadWeight t).toReal ≤ Real.log t ^ 2 / 4 := by
  have hlc := inLCClass_iff.mp expQuadWeight_inLCClass
  have hpos := hlc.1
  have hprop := hlc.2.2.2
  have htop := associatedFun_lt_top_of_isProperWeight hpos hprop (zero_le_one.trans ht)
  have hbot := associatedFun_ne_bot hpos t
  have hle := associatedFun_expQuadWeight_le ht
  rwa [← EReal.coe_toReal htop.ne hbot, EReal.coe_le_coe_iff] at hle

/-- For `expQuadWeight`, `(associatedFun expQuadWeight t).toReal / (log t)^3 → 0` as `t → +∞`. -/
theorem tendsto_associatedFun_expQuadWeight_toReal_div_log_cube :
    Tendsto (fun t : ℝ ↦ (associatedFun expQuadWeight t).toReal / Real.log t ^ 3) atTop (𝓝 0) := by
  have hpos := (inLCClass_iff.mp expQuadWeight_inLCClass).1
  have hinv : Tendsto (fun t : ℝ ↦ (4 * Real.log t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
    have hlog1 : 1 ≤ Real.log t := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht
    have hnn : 0 ≤ (associatedFun expQuadWeight t).toReal :=
      EReal.toReal_nonneg (associatedFun_nonneg hpos t)
    exact div_nonneg hnn (pow_nonneg (zero_le_one.trans hlog1) 3)
  · filter_upwards [eventually_ge_atTop (Real.exp 1)] with t ht
    have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans ht
    have hlog1 : 1 ≤ Real.log t := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) ht
    have hlog0 : 0 < Real.log t := zero_lt_one.trans_le hlog1
    calc (associatedFun expQuadWeight t).toReal / Real.log t ^ 3
        ≤ (Real.log t ^ 2 / 4) / Real.log t ^ 3 :=
          div_le_div_of_nonneg_right (associatedFun_expQuadWeight_toReal_le ht1)
            (pow_nonneg hlog0.le 3)
      _ = (4 * Real.log t)⁻¹ := by field_simp [hlog0.ne']

/-- Refutation of uniform super-polylogarithmic growth: `ω_M(t)` does not always grow faster than
`(log t)^p` for all `p ∈ ℕ`, witnessed by `expQuadWeight ∈ 𝓛𝒞` at `p = 3`. -/
theorem not_forall_tendsto_associatedFun_toReal_div_log_pow_expQuadWeight :
    ¬ ∀ p : ℕ,
      Tendsto (fun t : ℝ ↦ (associatedFun expQuadWeight t).toReal / Real.log t ^ p)
        atTop atTop := by
  intro hall
  rcases eventually_atTop.mp ((hall 3).eventually (eventually_ge_atTop 1)) with ⟨M₁, hM₁⟩
  rcases eventually_atTop.mp
    (tendsto_associatedFun_expQuadWeight_toReal_div_log_cube.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))) with ⟨M₂, hM₂⟩
  have h1 := hM₁ (max M₁ M₂) (le_max_left _ _)
  have h2 := hM₂ (max M₁ M₂) (le_max_right _ _)
  linarith [Set.mem_Iio.mp h2]

/-- Additive refutation of uniform super-polylogarithmic growth: `ω_M(t) - (log t)^p` need not
tend to `+∞` for all `p ∈ ℕ`, witnessed by `expQuadWeight ∈ 𝓛𝒞` at `p = 3`. -/
theorem not_forall_tendsto_associatedFun_toReal_sub_log_pow_expQuadWeight :
    ¬ ∀ p : ℕ,
      Tendsto (fun t : ℝ ↦ (associatedFun expQuadWeight t).toReal - Real.log t ^ p)
        atTop atTop := by
  intro hall
  rcases eventually_atTop.mp ((hall 3).eventually (eventually_ge_atTop 1)) with ⟨M₁, hM₁⟩
  let t : ℝ := max M₁ (Real.exp 1)
  have ht1 : 1 ≤ t := (Real.one_le_exp zero_le_one).trans (le_max_right _ _)
  have hlog1 : 1 ≤ Real.log t := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (le_max_right M₁ (Real.exp 1))
  have hbd := associatedFun_expQuadWeight_toReal_le ht1
  have hcube : Real.log t ^ 2 ≤ Real.log t ^ 3 := by
    calc Real.log t ^ 2 = Real.log t ^ 2 * 1 := by ring
      _ ≤ Real.log t ^ 2 * Real.log t := mul_le_mul_of_nonneg_left hlog1 (sq_nonneg _)
      _ = Real.log t ^ 3 := by ring
  have hge := hM₁ t (le_max_left _ _)
  nlinarith

/-- Sharp `EReal` logarithmic growth: for any positive sequence `M` and `p : ℕ`,
`associatedFun M t - p * log t → ⊤` as `t → +∞`. -/
theorem tendsto_associatedFun_sub_nat_mul_log {M : ℕ → ℝ} (hM : IsPosSeq M) (p : ℕ) :
    Tendsto (fun t : ℝ ↦ associatedFun M t - (((p : ℝ) * Real.log t : ℝ) : EReal))
      atTop (𝓝 ⊤) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  have hMp : 0 < M (p + 1) := isPosSeq_iff.mp hM (p + 1)
  rw [EReal.tendsto_nhds_top_iff_real]
  intro y
  let B : ℝ := Real.exp (y + 1 - Real.log (M 0 / M (p + 1)))
  filter_upwards [eventually_gt_atTop (max 0 B)] with t ht
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hlog_gt : y + 1 - Real.log (M 0 / M (p + 1)) < Real.log t := by
    simpa [B, Real.log_exp] using
      Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) ht)
  have hsup : ((Real.log (M 0 / M (p + 1)) + ((p + 1 : ℕ) : ℝ) * Real.log t : ℝ) : EReal) ≤
      associatedFun M t := by
    rw [associatedFun_apply]
    refine le_iSup_of_le (p + 1) ?_
    rw [← ENNReal.ofReal_pow ht0.le (p + 1), ← ENNReal.ofReal_mul hM0.le,
      ← ENNReal.ofReal_div_of_pos hMp,
      ENNReal.log_ofReal_of_pos (div_pos (mul_pos hM0 (pow_pos ht0 (p + 1))) hMp),
      EReal.coe_le_coe_iff, mul_div_right_comm,
      Real.log_mul (div_pos hM0 hMp).ne' (pow_pos ht0 (p + 1)).ne', Real.log_pow]
  have hsub :
      ((y + 1 : ℝ) : EReal) ≤
        ((Real.log (M 0 / M (p + 1)) + ((p + 1 : ℕ) : ℝ) * Real.log t : ℝ) : EReal) -
          (((p : ℝ) * Real.log t : ℝ) : EReal) := by
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    push_cast
    linarith
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith : y < y + 1)) ?_
  exact hsub.trans (EReal.sub_le_sub hsup le_rfl)

/-- For any positive proper sequence `M` and every `p : ℕ`,
`(associatedFun M t).toReal - p * log t → +∞` as `t → +∞`. -/
theorem tendsto_associatedFun_toReal_sub_nat_mul_log {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) (p : ℕ) :
    Tendsto (fun t : ℝ ↦ (associatedFun M t).toReal - (p : ℝ) * Real.log t) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro y
  have htop := (tendsto_associatedFun_sub_nat_mul_log hM p).eventually
    (Ioi_mem_nhds (EReal.coe_lt_top y : (y : EReal) < ⊤))
  rcases eventually_atTop.mp htop with ⟨N, hN⟩
  refine ⟨max N 0, fun t ht ↦ ?_⟩
  have hfin := associatedFun_lt_top_of_isProperWeight hM hp ((le_max_right N 0).trans ht)
  have hbot := associatedFun_ne_bot hM t
  have hlt := hN t ((le_max_left N 0).trans ht)
  rw [← EReal.coe_toReal hfin.ne hbot, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hlt
  exact hlt.le

/-- For any positive proper sequence `M`, `log t / (associatedFun M t).toReal → 0` as `t → +∞`. -/
theorem tendsto_log_div_associatedFun_toReal {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    Tendsto (fun t : ℝ ↦ Real.log t / (associatedFun M t).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨N₀, hN₀⟩
  let n : ℕ := max N₀ 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_inv : (n : ℝ)⁻¹ < ε := by
    have h1 : 1 / ε < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    rwa [inv_eq_one_div, div_lt_comm₀ hn_pos hε]
  have hev_diff := (tendsto_associatedFun_toReal_sub_nat_mul_log hM hp n).eventually
    (eventually_ge_atTop (0 : ℝ))
  have hev_log := Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))
  rcases eventually_atTop.mp (hev_diff.and hev_log) with ⟨K, hK⟩
  refine ⟨K, fun t ht ↦ ?_⟩
  rcases hK t ht with ⟨hdiff, hlog⟩
  have hω : (n : ℝ) * Real.log t ≤ (associatedFun M t).toReal := by linarith
  have hω_pos : 0 < (associatedFun M t).toReal := lt_of_lt_of_le (mul_pos hn_pos hlog) hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog.le hω_pos.le)]
  calc Real.log t / (associatedFun M t).toReal
      ≤ Real.log t / ((n : ℝ) * Real.log t) :=
        div_le_div_of_nonneg_left hlog.le (mul_pos hn_pos hlog) hω
    _ = (n : ℝ)⁻¹ := by field_simp [hlog.ne', hn_pos.ne']
    _ < ε := hn_inv

/-- Logarithmic little-o bound: `Real.log =o[atTop] ω_M` for any positive proper sequence `M`. -/
theorem isLittleO_log_associatedFun_toReal {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hp : Ultradifferentiable.IsProperWeight M) :
    Real.log =o[atTop] fun t : ℝ ↦ (associatedFun M t).toReal := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
    (tendsto_log_div_associatedFun_toReal hM hp)
  filter_upwards [(tendsto_associatedFun_toReal_atTop hM hp).eventually
    (eventually_gt_atTop (0 : ℝ))] with t ht hzero
  exact absurd hzero ht.ne'

/-! ### Section 2.6 (Lemmas 2.5 and 2.6): Counting function and integral representation -/

/-- Equivalence between `Ultradifferentiable.quotCount M t` and `Set.ncard` of
`{p : ℕ | 1 ≤ p ∧ weightQuot M p ≤ t}`. -/
theorem quotCount_eq_ncard (M : ℕ → ℝ) (t : ℝ) :
    Ultradifferentiable.quotCount M t =
      ({p : ℕ | 1 ≤ p ∧ Ultradifferentiable.weightQuot M p ≤ t}).ncard := by
  rw [Ultradifferentiable.quotCount_def, Nat.card_coe_set_eq]

/-- For a positive log-convex sequence `M` and `t < weightQuot M 1`, `quotCount M t = 0`. -/
theorem quotCount_eq_zero_of_lt_weightQuot_one {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {t : ℝ} (ht : t < Ultradifferentiable.weightQuot M 1) :
    Ultradifferentiable.quotCount M t = 0 := by
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  rw [Ultradifferentiable.quotCount_def]
  have hemp : {k : ℕ | 1 ≤ k ∧ Ultradifferentiable.weightQuot M k ≤ t} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hk
    exact ht.trans_le (hmono (by simp) hk hk)
  rw [hemp]; simp

/-- Finite-filter expression for `quotCount M s` whenever `s < weightQuot M (P + 1)`. -/
theorem quotCount_eq_card_filter_of_lt_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {P : ℕ} {s : ℝ}
    (hs : s < Ultradifferentiable.weightQuot M (P + 1)) :
    Ultradifferentiable.quotCount M s =
      ((Finset.Icc 1 P).filter (fun k ↦ Ultradifferentiable.weightQuot M k ≤ s)).card := by
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  have hset : {k : ℕ | 1 ≤ k ∧ Ultradifferentiable.weightQuot M k ≤ s} =
      ↑((Finset.Icc 1 P).filter (fun k ↦ Ultradifferentiable.weightQuot M k ≤ s)) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hk1, hks⟩ ↦ ⟨⟨hk1, ?_⟩, hks⟩, fun ⟨⟨hk1, _⟩, hks⟩ ↦ ⟨hk1, hks⟩⟩
    by_contra hkP
    push Not at hkP
    have hge := hmono (by simp : (P + 1 : ℕ) ∈ Set.Ici 1) (by simp; omega : k ∈ Set.Ici 1) hkP
    linarith
  rw [Ultradifferentiable.quotCount_def, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Characterization `k ≤ quotCount M s ↔ weightQuot M k ≤ s` for `1 ≤ k` whenever
`s < weightQuot M (P + 1)`. -/
theorem le_quotCount_iff_of_lt_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {P : ℕ} {s : ℝ}
    (hs : s < Ultradifferentiable.weightQuot M (P + 1)) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ Ultradifferentiable.quotCount M s ↔ Ultradifferentiable.weightQuot M k ≤ s := by
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  rw [quotCount_eq_card_filter_of_lt_weightQuot hM hlc hs]
  let F := (Finset.Icc 1 P).filter (fun j ↦ Ultradifferentiable.weightQuot M j ≤ s)
  change k ≤ F.card ↔ Ultradifferentiable.weightQuot M k ≤ s
  have hF_mem : k ∈ F ↔ Ultradifferentiable.weightQuot M k ≤ s := by
    simp only [F, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h ↦ h.2, fun hks ↦ ⟨⟨hk, ?_⟩, hks⟩⟩
    by_contra hkP
    push Not at hkP
    have hge := hmono (by simp : (P + 1 : ℕ) ∈ Set.Ici 1) (by simp; omega : k ∈ Set.Ici 1) hkP
    linarith
  rw [← hF_mem]
  by_cases hne : F.Nonempty
  · let m := F.max' hne
    have hmF : m ∈ F := Finset.max'_mem F hne
    have hm_le := (Finset.mem_filter.mp hmF).2
    have hF_eq : F = Finset.Icc 1 m := by
      ext j
      simp only [Finset.mem_Icc]
      refine ⟨fun hj ↦ ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1,
        Finset.le_max' F j hj⟩, fun ⟨hj1, hjm⟩ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hj1, hjm.trans (Finset.mem_Icc.mp
            (Finset.mem_filter.mp hmF).1).2⟩,
            (hmono hj1 ((Finset.mem_Icc.mp (Finset.mem_filter.mp hmF).1).1) hjm).trans hm_le⟩⟩
    have hcard : F.card = m := by rw [hF_eq, Nat.card_Icc]; omega
    rw [hcard]
    nth_rw 1 [hF_eq]
    simp [hk]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]
    omega

/-- Sum identity `ω_M(t) = ∑_{1 ≤ k ≤ N_M(t)} log (t / μ_k)` under `0 < t < weightQuot M (P + 1)`.
-/
theorem associatedFun_toReal_eq_sum_quotCount_of_lt_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {P : ℕ} {t : ℝ} (ht0 : 0 < t)
    (htP : t < Ultradifferentiable.weightQuot M (P + 1)) :
    (associatedFun M t).toReal =
      ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M t),
        Real.log (t / Ultradifferentiable.weightQuot M k) := by
  have hM0 : 0 < M 0 := isPosSeq_iff.mp hM 0
  rcases le_or_gt t (Ultradifferentiable.weightQuot M 1) with ht1 | ht1
  · have hω0 : (associatedFun M t).toReal = 0 := by
      rw [associatedFun_eq_zero_of_le_weightQuot_one hM hlc ht0.le ht1, EReal.toReal_zero]
    rw [hω0]
    rcases lt_or_eq_of_le ht1 with hlt | heq
    · rw [quotCount_eq_zero_of_lt_weightQuot_one hM hlc hlt]; simp
    · symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have hk_le := (le_quotCount_iff_of_lt_weightQuot hM hlc htP hk.1).mp hk.2
      have h1_le := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
        (by simp) hk.1 hk.1
      have hμ_eq : Ultradifferentiable.weightQuot M k = t := le_antisymm hk_le (heq ▸ h1_le)
      rw [hμ_eq, div_self ht0.ne', Real.log_one]
  · let p := Ultradifferentiable.quotCount M t
    have hp1 : 1 ≤ p := (le_quotCount_iff_of_lt_weightQuot hM hlc htP le_rfl).mpr ht1.le
    have hlo : Ultradifferentiable.weightQuot M p ≤ t :=
      (le_quotCount_iff_of_lt_weightQuot hM hlc htP hp1).mp le_rfl
    have hhi : t < Ultradifferentiable.weightQuot M (p + 1) := by
      by_contra hle
      push Not at hle
      have hsucc := (le_quotCount_iff_of_lt_weightQuot hM hlc htP (by omega : 1 ≤ p + 1)).mpr hle
      omega
    rw [associatedFun_toReal_eq_log_of_mem_Icc_weightQuot hM hlc hp1 hlo hhi.le]
    have hprod : M 0 * t ^ p / M p =
        ∏ k ∈ Finset.Icc 1 p, (t / Ultradifferentiable.weightQuot M k) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc,
        show p + 1 - 1 = p by omega, ← div_zero_eq_prod_weightQuot hM p]
      field_simp [hM0.ne']
    rw [hprod, Real.log_prod fun k _ ↦ (div_pos ht0 (weightQuot_pos hM k)).ne']

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) using 1
      ext x
      simp
    simp only [Finset.sum_insert his]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma indicator_inv_integrable_and_integral {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    IntervalIntegrable (Set.indicator (Set.Ici μ) (fun u : ℝ ↦ u⁻¹)) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, Set.indicator (Set.Ici μ) (fun u : ℝ ↦ u⁻¹) s =
        if μ ≤ t then Real.log (t / μ) else 0 := by
  let g : ℝ → ℝ := Set.indicator (Set.Ici μ) (fun u : ℝ ↦ u⁻¹)
  have hzero_ae : ∀ {b : ℝ}, 0 ≤ b → b ≤ μ →
      IntervalIntegrable g volume 0 b ∧ ∫ s in (0 : ℝ)..b, g s = 0 := fun {b} hb0 hbμ ↦ by
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 b → g s = 0 := by
      have hsub : {s : ℝ | ¬ (s ∈ Set.uIoc 0 b → g s = 0)} ⊆ ({b} : Set ℝ) := by
        intro s hs
        simp only [Set.mem_ofPred_eq, not_imp, Set.uIoc_of_le hb0, Set.mem_Ioc] at hs
        rcases eq_or_lt_of_le hs.1.2 with rfl | hlt
        · exact Set.mem_singleton _
        · exfalso
          apply hs.2
          exact Set.indicator_of_notMem (by simp only [Set.mem_Ici, not_le]; linarith) _
      exact ae_iff.mpr (measure_mono_null hsub Real.volume_singleton)
    have hae_res : g =ᵐ[volume.restrict (Set.uIoc 0 b)] (0 : ℝ → ℝ) :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hae
    exact ⟨IntervalIntegrable.zero.congr_ae hae_res.symm,
      intervalIntegral.integral_zero_ae hae⟩
  rcases le_or_gt t μ with htμ | hμt
  · obtain ⟨hint, hint_val⟩ := hzero_ae ht htμ
    refine ⟨hint, ?_⟩
    rw [hint_val]
    rcases lt_or_eq_of_le htμ with hlt | rfl
    · simp [not_le.mpr hlt]
    · simp [div_self hμ.ne']
  · obtain ⟨hint1, hint_val1⟩ := hzero_ae hμ.le le_rfl
    have hinv_int : IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume μ t :=
      intervalIntegral.intervalIntegrable_inv
        (fun x hx ↦ by rw [Set.uIcc_of_le hμt.le] at hx; exact (lt_of_lt_of_le hμ hx.1).ne')
        continuousOn_id
    have heq_ae : ∀ᵐ s ∂volume, s ∈ Set.uIoc μ t → g s = s⁻¹ :=
      Filter.Eventually.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le hμt.le] at hs
        exact Set.indicator_of_mem (Set.mem_Ici.mpr hs.1.le) _
    have heq_res : (fun s : ℝ ↦ s⁻¹) =ᵐ[volume.restrict (Set.uIoc μ t)] g :=
      (ae_restrict_iff' measurableSet_uIoc).mpr (heq_ae.mono fun s hs hmem ↦ (hs hmem).symm)
    have hint2 : IntervalIntegrable g volume μ t := hinv_int.congr_ae heq_res
    have hint_val2 : ∫ s in μ..t, g s = Real.log (t / μ) := by
      rw [intervalIntegral.integral_congr_ae heq_ae, integral_inv_of_pos hμ (hμ.trans hμt)]
    refine ⟨hint1.trans hint2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hint_val1, hint_val2,
      zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd hμt.le h)]

/-- Integrability of `s ↦ quotCount M s / s` on `[0, t]` when `0 ≤ t < weightQuot M (P + 1)`. -/
theorem intervalIntegrable_quotCount_div_of_lt_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {P : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (htP : t < Ultradifferentiable.weightQuot M (P + 1)) :
    IntervalIntegrable (fun s ↦ (Ultradifferentiable.quotCount M s : ℝ) / s) volume 0 t := by
  let g : ℕ → ℝ → ℝ :=
    fun k s ↦ Set.indicator (Set.Ici (Ultradifferentiable.weightQuot M k)) (fun u ↦ u⁻¹) s
  have hsum_int : IntervalIntegrable (fun s ↦ ∑ k ∈ Finset.Icc 1 P, g k s) volume 0 t := by
    convert IntervalIntegrable.sum (Finset.Icc 1 P) fun k _ ↦
      (indicator_inv_integrable_and_integral (weightQuot_pos hM k) ht0).1 using 1
    ext s
    simp [g]
  refine hsum_int.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
    (Filter.Eventually.of_forall fun s hs ↦ ?_))
  rw [Set.uIoc_of_le ht0] at hs
  dsimp only
  rw [quotCount_eq_card_filter_of_lt_weightQuot hM hlc (hs.2.trans_lt htP)]
  simp only [g, Set.indicator_apply, Set.mem_Ici]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Integral representation on `[0, t]` whenever `0 ≤ t < weightQuot M (P + 1)`. -/
theorem associatedFun_toReal_eq_integral_zero_of_lt_weightQuot {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {P : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (htP : t < Ultradifferentiable.weightQuot M (P + 1)) :
    (associatedFun M t).toReal =
      ∫ s in (0 : ℝ)..t, (Ultradifferentiable.quotCount M s : ℝ) / s := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [associatedFun_zero hM, EReal.toReal_zero]; simp
  · let g : ℕ → ℝ → ℝ :=
      fun k s ↦ Set.indicator (Set.Ici (Ultradifferentiable.weightQuot M k)) (fun u ↦ u⁻¹) s
    have heq_ae : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t →
        (Ultradifferentiable.quotCount M s : ℝ) / s = ∑ k ∈ Finset.Icc 1 P, g k s :=
      Filter.Eventually.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le ht0] at hs
        rw [quotCount_eq_card_filter_of_lt_weightQuot hM hlc (hs.2.trans_lt htP)]
        simp only [g, Set.indicator_apply, Set.mem_Ici]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [intervalIntegral.integral_congr_ae heq_ae,
      intervalIntegral_finset_sum (Finset.Icc 1 P) g fun k _ ↦
        (indicator_inv_integrable_and_integral (weightQuot_pos hM k) ht0).1]
    have hsum_val :
        ∑ k ∈ Finset.Icc 1 P, ∫ s in (0 : ℝ)..t, g k s =
          ∑ k ∈ Finset.Icc 1 P,
            if Ultradifferentiable.weightQuot M k ≤ t
            then Real.log (t / Ultradifferentiable.weightQuot M k) else 0 :=
      Finset.sum_congr rfl fun k _ ↦
        (indicator_inv_integrable_and_integral (weightQuot_pos hM k) ht0).2
    rw [hsum_val, ← Finset.sum_filter,
      associatedFun_toReal_eq_sum_quotCount_of_lt_weightQuot hM hlc ht_pos htP]
    have hfilt :
        (Finset.Icc 1 P).filter (fun k ↦ Ultradifferentiable.weightQuot M k ≤ t) =
          Finset.Icc 1 (Ultradifferentiable.quotCount M t) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨hk1, _⟩, hkt⟩ ↦
          ⟨hk1, (le_quotCount_iff_of_lt_weightQuot hM hlc htP hk1).mpr hkt⟩,
        fun ⟨hk1, hkN⟩ ↦ ?_⟩
      have hkt := (le_quotCount_iff_of_lt_weightQuot hM hlc htP hk1).mp hkN
      refine ⟨⟨hk1, ?_⟩, hkt⟩
      by_contra hkP
      push Not at hkP
      have hge := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
        (by simp : (P + 1 : ℕ) ∈ Set.Ici 1) (by simp; omega : k ∈ Set.Ici 1) hkP
      linarith
    rw [hfilt]

/-- Integral representation on `[weightQuot M 1, t]` whenever `0 ≤ t < weightQuot M (P + 1)`. -/
theorem associatedFun_toReal_eq_integral_weightQuot_one_of_lt_weightQuot {M : ℕ → ℝ}
    (hM : IsPosSeq M) (hlc : IsLogConvexWeightSeq M) {P : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (htP : t < Ultradifferentiable.weightQuot M (P + 1)) :
    (associatedFun M t).toReal =
      ∫ s in Ultradifferentiable.weightQuot M 1..t,
        (Ultradifferentiable.quotCount M s : ℝ) / s := by
  have hzero_ae : ∀ {a b : ℝ},
      a ≤ Ultradifferentiable.weightQuot M 1 → b ≤ Ultradifferentiable.weightQuot M 1 →
      ∀ᵐ s ∂volume, s ∈ Set.uIoc a b →
        (Ultradifferentiable.quotCount M s : ℝ) / s = 0 := fun {a b} ha hb ↦ by
    have hsub : {s : ℝ | ¬ (s ∈ Set.uIoc a b →
        (Ultradifferentiable.quotCount M s : ℝ) / s = 0)} ⊆ ({max a b} : Set ℝ) := by
      intro s hs
      simp only [Set.mem_ofPred_eq, not_imp, Set.mem_uIoc] at hs
      by_contra hs_ne
      have hs_le : s ≤ max a b := by
        rcases hs.1 with h | h
        · exact h.2.trans (le_max_right a b)
        · exact h.2.trans (le_max_left a b)
      have hs_lt : s < Ultradifferentiable.weightQuot M 1 :=
        (lt_of_le_of_ne hs_le hs_ne).trans_le (max_le ha hb)
      apply hs.2
      rw [quotCount_eq_zero_of_lt_weightQuot_one hM hlc hs_lt]
      simp
    exact ae_iff.mpr (measure_mono_null hsub Real.volume_singleton)
  have hμ1_nn : (0 : ℝ) ≤ Ultradifferentiable.weightQuot M 1 := (weightQuot_pos hM 1).le
  rcases le_or_gt t (Ultradifferentiable.weightQuot M 1) with ht1 | _
  · rw [associatedFun_eq_zero_of_le_weightQuot_one hM hlc ht0 ht1, EReal.toReal_zero]
    symm
    rw [intervalIntegral.integral_symm,
      intervalIntegral.integral_zero_ae (hzero_ae ht1 le_rfl), neg_zero]
  · rw [associatedFun_toReal_eq_integral_zero_of_lt_weightQuot hM hlc ht0 htP]
    have hint_t := intervalIntegrable_quotCount_div_of_lt_weightQuot hM hlc ht0 htP
    have hint_1 : IntervalIntegrable (fun s ↦ (Ultradifferentiable.quotCount M s : ℝ) / s)
        volume 0 (Ultradifferentiable.weightQuot M 1) :=
      IntervalIntegrable.zero.congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr
          ((hzero_ae hμ1_nn le_rfl).mono fun s hs hmem ↦ (hs hmem).symm))
    have hint_1t : IntervalIntegrable (fun s ↦ (Ultradifferentiable.quotCount M s : ℝ) / s)
        volume (Ultradifferentiable.weightQuot M 1) t :=
      (hint_t.symm.trans hint_1).symm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_1 hint_1t
    rw [intervalIntegral.integral_zero_ae (hzero_ae hμ1_nn le_rfl), zero_add] at hsplit
    exact hsplit.symm

/-- Sum representation via `quotCount`: for a positive, log-convex, proper sequence `M` and `t > 0`,
`(associatedFun M t).toReal = ∑_{1 ≤ k ≤ quotCount M t} log (t / weightQuot M k)`. -/
theorem associatedFun_toReal_eq_sum_quotCount {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ}
    (ht : 0 < t) :
    (associatedFun M t).toReal =
      ∑ k ∈ Finset.Icc 1 (Ultradifferentiable.quotCount M t),
        Real.log (t / Ultradifferentiable.weightQuot M k) := by
  have hq := (isProperWeight_iff_tendsto_weightQuot_atTop hM hlc).mp hp
  rcases (tendsto_atTop_atTop.mp hq) (t + 1) with ⟨P, hP⟩
  exact associatedFun_toReal_eq_sum_quotCount_of_lt_weightQuot hM hlc ht
    (by linarith [hP (P + 1) (Nat.le_succ P)])

/-- Integrability of `s ↦ quotCount M s / s` on `[0, t]` for a positive, log-convex, proper
sequence `M` and `t ≥ 0`. -/
theorem intervalIntegrable_quotCount_div {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ}
    (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ (Ultradifferentiable.quotCount M s : ℝ) / s) volume 0 t := by
  have hq := (isProperWeight_iff_tendsto_weightQuot_atTop hM hlc).mp hp
  rcases (tendsto_atTop_atTop.mp hq) (t + 1) with ⟨P, hP⟩
  exact intervalIntegrable_quotCount_div_of_lt_weightQuot hM hlc ht
    (by linarith [hP (P + 1) (Nat.le_succ P)])

/-- Integral representation from `0`: for a positive, log-convex, proper sequence `M` and `t ≥ 0`,
`(associatedFun M t).toReal = ∫ s in (0 : ℝ)..t, quotCount M s / s`. -/
theorem associatedFun_toReal_eq_integral_zero {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ}
    (ht : 0 ≤ t) :
    (associatedFun M t).toReal =
      ∫ s in (0 : ℝ)..t, (Ultradifferentiable.quotCount M s : ℝ) / s := by
  have hq := (isProperWeight_iff_tendsto_weightQuot_atTop hM hlc).mp hp
  rcases (tendsto_atTop_atTop.mp hq) (t + 1) with ⟨P, hP⟩
  exact associatedFun_toReal_eq_integral_zero_of_lt_weightQuot hM hlc ht
    (by linarith [hP (P + 1) (Nat.le_succ P)])

/-- Integral representation from `weightQuot M 1`: for a positive, log-convex, proper sequence
`M` and `t ≥ 0`, `(associatedFun M t).toReal = ∫ s in weightQuot M 1..t, quotCount M s / s`. -/
theorem associatedFun_toReal_eq_integral_weightQuot_one {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) (hp : Ultradifferentiable.IsProperWeight M) {t : ℝ}
    (ht : 0 ≤ t) :
    (associatedFun M t).toReal =
      ∫ s in Ultradifferentiable.weightQuot M 1..t,
        (Ultradifferentiable.quotCount M s : ℝ) / s := by
  have hq := (isProperWeight_iff_tendsto_weightQuot_atTop hM hlc).mp hp
  rcases (tendsto_atTop_atTop.mp hq) (t + 1) with ⟨P, hP⟩
  exact associatedFun_toReal_eq_integral_weightQuot_one_of_lt_weightQuot hM hlc ht
    (by linarith [hP (P + 1) (Nat.le_succ P)])

/-- If `M` is positive and log-convex with `(M p)^(1/p) → C`, then `0 < C` and
`weightQuot M p → C`. -/
theorem pos_and_tendsto_weightQuot_of_tendsto_rpow_inv {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {C : ℝ}
    (hlim : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 C)) :
    0 < C ∧ Tendsto (Ultradifferentiable.weightQuot M) atTop (𝓝 C) := by
  rcases tendsto_weightQuot_and_rpow_inv_weightRootLiminf hM hlc with
    ⟨hι_pos, _, hq_enn, hr_enn⟩
  have hr_of : Tendsto (fun p : ℕ ↦ ENNReal.ofReal ((M p) ^ ((p : ℝ)⁻¹)))
      atTop (𝓝 (ENNReal.ofReal C)) :=
    (ENNReal.continuous_ofReal.tendsto C).comp hlim
  have hL_eq : weightRootLiminf M = ENNReal.ofReal C := tendsto_nhds_unique hr_enn hr_of
  have hC_pos : 0 < C := ENNReal.ofReal_pos.mp (hL_eq ▸ hι_pos)
  rw [hL_eq] at hq_enn
  have hq_real : Tendsto (Ultradifferentiable.weightQuot M) atTop (𝓝 (ENNReal.ofReal C).toReal) :=
    ((ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hq_enn).congr fun p ↦
      ENNReal.toReal_ofReal (weightQuot_pos hM p).le
  rw [ENNReal.toReal_ofReal hC_pos.le] at hq_real
  exact ⟨hC_pos, hq_real⟩

/-- For a positive log-convex sequence `M` with `weightQuot M p → C`, `weightQuot M p ≤ C` for
all `p ≥ 1`. -/
theorem weightQuot_le_of_tendsto {M : ℕ → ℝ} (hM : IsPosSeq M) (hlc : IsLogConvexWeightSeq M)
    {C : ℝ} (hq : Tendsto (Ultradifferentiable.weightQuot M) atTop (𝓝 C))
    {p : ℕ} (hp : 1 ≤ p) :
    Ultradifferentiable.weightQuot M p ≤ C := by
  have hmono := (isLogConvexWeightSeq_iff_monotoneOn_weightQuot hM).mp hlc
  refine ge_of_tendsto hq ?_
  filter_upwards [eventually_ge_atTop p] with k hk
  exact hmono hp (hp.trans hk) hk

/-- In the finite-limit case `0 < C`, every `t ∈ [weightQuot M 1, C)` lies in `[μ_p, μ_{p+1})`
for some `p ≥ 1`. -/
theorem exists_mem_Icc_weightQuot_of_lt_lim {M : ℕ → ℝ} {C : ℝ}
    (hq : Tendsto (Ultradifferentiable.weightQuot M) atTop (𝓝 C))
    {t : ℝ} (ht1 : Ultradifferentiable.weightQuot M 1 ≤ t) (htC : t < C) :
    ∃ p : ℕ, 1 ≤ p ∧ Ultradifferentiable.weightQuot M p ≤ t ∧
      t < Ultradifferentiable.weightQuot M (p + 1) :=
  exists_mem_Icc_weightQuot_of_lt_succ ht1 (by
    rcases eventually_atTop.mp (hq.eventually (Ioi_mem_nhds htC)) with ⟨N, hN⟩
    exact ⟨max N 1, le_max_right N 1, hN (max N 1 + 1) (by omega)⟩)

/-- In the finite-limit case `(M p)^(1/p) → C`, `associatedFun M t < ⊤` for all `0 ≤ t < C`. -/
theorem associatedFun_lt_top_of_lt_lim {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {C : ℝ}
    (hlim : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 C))
    {t : ℝ} (ht0 : 0 ≤ t) (htC : t < C) :
    associatedFun M t < ⊤ := by
  have hq := (pos_and_tendsto_weightQuot_of_tendsto_rpow_inv hM hlc hlim).2
  rcases le_or_gt t (Ultradifferentiable.weightQuot M 1) with ht1 | ht1
  · rw [associatedFun_eq_zero_of_le_weightQuot_one hM hlc ht0 ht1]; exact EReal.coe_lt_top 0
  · rcases exists_mem_Icc_weightQuot_of_lt_lim hq ht1.le htC with ⟨p, hp, hlo, hhi⟩
    rw [associatedFun_eq_log_of_mem_Icc_weightQuot hM hlc hp hlo hhi.le]
    exact EReal.coe_lt_top _

/-- In the finite-limit case `(M p)^(1/p) → C`, `{p ≥ 1 : weightQuot M p ≤ t}` is finite for
all `t < C`. -/
theorem finite_quotCountSet_of_lt_lim {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {C : ℝ}
    (hlim : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 C))
    {t : ℝ} (htC : t < C) :
    {p : ℕ | 1 ≤ p ∧ Ultradifferentiable.weightQuot M p ≤ t}.Finite := by
  have hq := (pos_and_tendsto_weightQuot_of_tendsto_rpow_inv hM hlc hlim).2
  rcases eventually_atTop.mp (hq.eventually (Ioi_mem_nhds htC)) with ⟨P, hP⟩
  refine (Set.finite_Iio P).subset fun p hp ↦ ?_
  by_contra hge
  simp only [Set.mem_Iio, not_lt] at hge
  linarith [hP p hge, hp.2]

/-- In the finite-limit case `(M p) ^ (1 / p) → C`, the piecewise representation of
`associatedFun M t` holds for all `0 ≤ t < C`. -/
theorem associatedFun_exotic_rep {M : ℕ → ℝ} (hM : IsPosSeq M) (hlc : IsLogConvexWeightSeq M)
    {C : ℝ} (hlim : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 C))
    {t : ℝ} (ht0 : 0 ≤ t) (htC : t < C) :
    (t ≤ Ultradifferentiable.weightQuot M 1 ∧ associatedFun M t = 0) ∨
      ∃ p : ℕ, 1 ≤ p ∧ Ultradifferentiable.weightQuot M p ≤ t ∧
        t < Ultradifferentiable.weightQuot M (p + 1) ∧
        associatedFun M t = (Real.log (M 0 * t ^ p / M p) : EReal) := by
  have hq := (pos_and_tendsto_weightQuot_of_tendsto_rpow_inv hM hlc hlim).2
  rcases le_or_gt t (Ultradifferentiable.weightQuot M 1) with ht1 | ht1
  · exact Or.inl ⟨ht1, associatedFun_eq_zero_of_le_weightQuot_one hM hlc ht0 ht1⟩
  · rcases exists_mem_Icc_weightQuot_of_lt_lim hq ht1.le htC with ⟨p, hp, hlo, hhi⟩
    exact Or.inr ⟨p, hp, hlo, hhi, associatedFun_eq_log_of_mem_Icc_weightQuot hM hlc hp hlo hhi.le⟩

/-- In the finite-limit case `(M p) ^ (1 / p) → C`,
`(associatedFun M t).toReal = ∫ s in (0 : ℝ)..t, quotCount M s / s` for all `0 ≤ t < C`. -/
theorem associatedFun_toReal_eq_integral_zero_of_lt_lim {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {C : ℝ}
    (hlim : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 C))
    {t : ℝ} (ht0 : 0 ≤ t) (htC : t < C) :
    (associatedFun M t).toReal =
      ∫ s in (0 : ℝ)..t, (Ultradifferentiable.quotCount M s : ℝ) / s := by
  have hq := (pos_and_tendsto_weightQuot_of_tendsto_rpow_inv hM hlc hlim).2
  rcases eventually_atTop.mp (hq.eventually (Ioi_mem_nhds htC)) with ⟨P, hP⟩
  exact associatedFun_toReal_eq_integral_zero_of_lt_weightQuot hM hlc ht0
    (hP (P + 1) (Nat.le_succ P))

/-- In the finite-limit case `(M p) ^ (1 / p) → C`,
`(associatedFun M t).toReal = ∫ s in weightQuot M 1..t, quotCount M s / s` for all
`0 ≤ t < C`. -/
theorem associatedFun_toReal_eq_integral_weightQuot_one_of_lt_lim {M : ℕ → ℝ} (hM : IsPosSeq M)
    (hlc : IsLogConvexWeightSeq M) {C : ℝ}
    (hlim : Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 C))
    {t : ℝ} (ht0 : 0 ≤ t) (htC : t < C) :
    (associatedFun M t).toReal =
      ∫ s in Ultradifferentiable.weightQuot M 1..t,
        (Ultradifferentiable.quotCount M s : ℝ) / s := by
  have hq := (pos_and_tendsto_weightQuot_of_tendsto_rpow_inv hM hlc hlim).2
  rcases eventually_atTop.mp (hq.eventually (Ioi_mem_nhds htC)) with ⟨P, hP⟩
  exact associatedFun_toReal_eq_integral_weightQuot_one_of_lt_weightQuot hM hlc ht0
    (hP (P + 1) (Nat.le_succ P))

end

end Papers.arxiv_2307_07902
