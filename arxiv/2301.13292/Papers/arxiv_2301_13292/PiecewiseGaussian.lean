module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Piecewise-Constant Nodal Functions and Normalized Gaussian Transitions

This module establishes the piecewise-constant nodal calculus, extended Gaussian cumulative
distribution monotonicity on `EReal`, normalized Gaussian transition derivatives and conservative
ODE identities, and bounded monotone self-similar `L^1_{loc}` initial-trace convergence underlying
Section 2 of E. Yu. Panov, *On the structure of entropy solutions to the Riemann problem for a
degenerate nonlinear parabolic equation* (arXiv:2301.13292).

## Main declarations

- `pwConst`: piecewise-constant function on nodal half-open intervals `[u_k, u_{k+1})`, with
  boundedness (`MemLp ... ⊤`) and span interval-integral formulas.
- `strictMono_ereal_gaussCDF`: strict monotonicity of the extended standard Gaussian CDF on `EReal`.
- `hasDerivAt_pieceGauss`, `hasDerivAt_deriv_pieceGauss`: first and second derivatives of a single
  normalized Gaussian transition piece.
- `tendsto_integral_abs_monotone_initial`: `L^1_{loc}` initial trace for any bounded monotone
  self-similar profile `u(x / t)` as `t → 0+`.

## Source correspondence

`NonltDiff.tex` (Section 2): piecewise-constant coefficient
integration, Gaussian transition ODE calculus, and Riemann initial-trace convergence supporting
`Papers/arxiv_2301_13292/RiemannAnsatz.lean` and `Papers/arxiv_2301_13292/RiemannJump.lean`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### 1. Generic piecewise-constant coefficient helpers -/

/-- Generic piecewise-constant function taking `val k` on `[uNode k.castSucc, uNode k.succ)` and
`0` outside `[uNode 0, uNode (Fin.last n))`. -/
def pwConst {n : ℕ} (uNode : Fin (n + 1) → ℝ) (val : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ k : Fin n, Set.indicator (Set.Ico (uNode k.castSucc) (uNode k.succ)) (fun _ ↦ val k) u

/-- Defining formula for `pwConst`. -/
theorem pwConst_def {n : ℕ} (uNode : Fin (n + 1) → ℝ) (val : Fin n → ℝ) (u : ℝ) :
    pwConst uNode val u =
      ∑ k : Fin n, Set.indicator (Set.Ico (uNode k.castSucc) (uNode k.succ)) (fun _ ↦ val k) u := by
  rfl

/-- Evaluation of `pwConst` on `[u_k, u_{k+1})`. -/
theorem pwConst_eq_of_mem_Ico {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (val : Fin n → ℝ) {k : Fin n} {u : ℝ}
    (hu : u ∈ Set.Ico (uNode k.castSucc) (uNode k.succ)) :
    pwConst uNode val u = val k := by
  classical
  rw [pwConst, Finset.sum_eq_single k]
  · simp [hu]
  · intro j _ hjk
    have hnot : u ∉ Set.Ico (uNode j.castSucc) (uNode j.succ) := by
      intro hj
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · linarith [hu.1, hj.2, hu_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · linarith [hu.2, hj.1, hu_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    simp [hnot]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Vanishing of `pwConst` outside `[u_0, u_n)`. -/
theorem pwConst_eq_zero_of_notMem {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (val : Fin n → ℝ) {u : ℝ}
    (hu : u ∉ Set.Ico (uNode 0) (uNode (Fin.last n))) :
    pwConst uNode val u = 0 := by
  classical
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnot : u ∉ Set.Ico (uNode k.castSucc) (uNode k.succ) := fun hk ↦
    hu ⟨(hu_mono.monotone (Fin.zero_le k.castSucc)).trans hk.1,
      hk.2.trans_le (hu_mono.monotone (Fin.le_last k.succ))⟩
  simp [hnot]

/-- Squaring `pwConst` squares each piece value. -/
theorem pwConst_sq_eq {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (val : Fin n → ℝ) (u : ℝ) :
    pwConst uNode val u ^ 2 = pwConst uNode (fun k ↦ val k ^ 2) u := by
  by_cases hu : u ∈ Set.Ico (uNode 0) (uNode (Fin.last n))
  · have h0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Fin.last_zero, Set.Ico_self, Set.mem_empty_iff_false] at hu
      · exact hn
    let S := Finset.univ.filter fun k : Fin n ↦ uNode k.castSucc ≤ u
    have hne : S.Nonempty := ⟨⟨0, h0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1⟩⟩
    set k := S.max' hne
    have hk_le : uNode k.castSucc ≤ u := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hk_lt : u < uNode k.succ := by
      by_cases hlast : k.val + 1 = n
      · have hsucc : k.succ = Fin.last n := Fin.ext (by simp [hlast])
        rw [hsucc]; exact hu.2
      · let k1 : Fin n := ⟨k.val + 1, lt_of_le_of_ne k.isLt hlast⟩
        by_contra hnot
        have hmem : k1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hnot⟩
        exact absurd (Finset.le_max' S k1 hmem)
          (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.val)))
    rw [pwConst_eq_of_mem_Ico hu_mono val ⟨hk_le, hk_lt⟩,
      pwConst_eq_of_mem_Ico hu_mono (fun j ↦ val j ^ 2) ⟨hk_le, hk_lt⟩]
  · rw [pwConst_eq_zero_of_notMem hu_mono val hu,
      pwConst_eq_zero_of_notMem hu_mono (fun j ↦ val j ^ 2) hu]; norm_num

/-- Measurability of `pwConst`. -/
theorem measurable_pwConst {n : ℕ} (uNode : Fin (n + 1) → ℝ) (val : Fin n → ℝ) :
    Measurable (pwConst uNode val) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

/-- `L^∞` bound for `pwConst`. -/
theorem memLp_top_pwConst {n : ℕ} (uNode : Fin (n + 1) → ℝ) (val : Fin n → ℝ) :
    MemLp (pwConst uNode val) ⊤ volume := by
  refine memLp_top_of_bound (measurable_pwConst uNode val).aestronglyMeasurable
    (∑ k : Fin n, |val k|) (ae_of_all _ fun u ↦ ?_)
  rw [pwConst, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hu : u ∈ Set.Ico (uNode k.castSucc) (uNode k.succ) <;> simp [hu]

/-- Interval integrability from `MemLp f ⊤ volume`. -/
theorem intervalIntegrable_of_memLp_top {f : ℝ → ℝ} (hf : MemLp f ⊤ volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  ((hf.locallyIntegrable le_top).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- Interval integrability of `pwConst`. -/
theorem intervalIntegrable_pwConst {n : ℕ} (uNode : Fin (n + 1) → ℝ)
    (val : Fin n → ℝ) (a b : ℝ) :
    IntervalIntegrable (pwConst uNode val) volume a b :=
  intervalIntegrable_of_memLp_top (memLp_top_pwConst uNode val) a b

private lemma intervalIntegral_pwConst_of_le {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (val : Fin n → ℝ) {k : Fin n} {u₁ u₂ : ℝ}
    (h1 : uNode k.castSucc ≤ u₁) (h12 : u₁ ≤ u₂) (h2 : u₂ ≤ uNode k.succ) :
    ∫ s in u₁..u₂, pwConst uNode val s = val k * (u₂ - u₁) := by
  rw [intervalIntegral.integral_of_le h12, integral_Ioc_eq_integral_Ioo]
  have heq : EqOn (pwConst uNode val) (fun _ ↦ val k) (Set.Ioo u₁ u₂) := fun s hs ↦
    pwConst_eq_of_mem_Ico hu_mono val ⟨h1.trans hs.1.le, hs.2.trans_le h2⟩
  rw [setIntegral_congr_fun measurableSet_Ioo heq, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le h12, mul_comm]

/-- Interval integral of `pwConst` between any two points in `[u_k, u_{k+1}]`. -/
theorem intervalIntegral_pwConst_of_mem_Icc {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (val : Fin n → ℝ) {k : Fin n} {u₁ u₂ : ℝ}
    (h1 : u₁ ∈ Set.Icc (uNode k.castSucc) (uNode k.succ))
    (h2 : u₂ ∈ Set.Icc (uNode k.castSucc) (uNode k.succ)) :
    ∫ s in u₁..u₂, pwConst uNode val s = val k * (u₂ - u₁) := by
  rcases le_total u₁ u₂ with h12 | h21
  · exact intervalIntegral_pwConst_of_le hu_mono val h1.1 h12 h2.2
  · rw [intervalIntegral.integral_symm,
      intervalIntegral_pwConst_of_le hu_mono val h2.1 h21 h1.2]; ring

/-- Multi-piece integral of `pwConst` over `[u_i, u_j]` for `i ≤ j`. -/
theorem intervalIntegral_pwConst_span {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (val : Fin n → ℝ) {i j : Fin (n + 1)} (hij : i ≤ j) :
    ∫ s in uNode i..uNode j, pwConst uNode val s =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < j.val),
        val k * (uNode k.succ - uNode k.castSucc) := by
  have hmain : ∀ (m : ℕ) (hm : i.val + m ≤ n) (hj : j.val = i.val + m),
      ∫ s in uNode i..uNode j, pwConst uNode val s =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < j.val),
          val k * (uNode k.succ - uNode k.castSucc) := by
    intro m
    induction m generalizing j with
    | zero =>
      intro _ hj
      have hij_eq : j = i := Fin.ext (by omega)
      have hempty : Finset.univ.filter (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < j.val) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [hij_eq]; omega
      rw [hempty, Finset.sum_empty, hij_eq, intervalIntegral.integral_same]
    | succ m ih =>
      intro hm hj
      let jPrev : Fin (n + 1) := ⟨i.val + m, by omega⟩
      let kLast : Fin n := ⟨i.val + m, by omega⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_pwConst uNode val (uNode i) (uNode jPrev))
        (intervalIntegrable_pwConst uNode val (uNode jPrev) (uNode j))
      have htail : ∫ s in uNode jPrev..uNode j, pwConst uNode val s =
          val kLast * (uNode kLast.succ - uNode kLast.castSucc) := by
        rw [show jPrev = kLast.castSucc from rfl,
          show j = kLast.succ from Fin.ext (by change j.val = kLast.val + 1; omega)]
        exact intervalIntegral_pwConst_of_mem_Icc hu_mono val
          ⟨le_rfl, hu_mono.monotone kLast.castSucc_le_succ⟩
          ⟨hu_mono.monotone kLast.castSucc_le_succ, le_rfl⟩
      have hfilt :
          Finset.univ.filter (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < j.val) =
            insert kLast
              (Finset.univ.filter (fun k : Fin n ↦ i.val ≤ k.val ∧ k.val < jPrev.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kLast, jPrev, hj]
        omega
      rw [← hsplit, ih (j := jPrev) (Fin.mk_le_mk.mpr (by omega)) (by omega) rfl, htail, hfilt,
        Finset.sum_insert (by simp [kLast, jPrev]), add_comm]
  exact hmain (j.val - i.val) (by omega) (by omega)

/-! ### 2. EReal Gaussian CDF and affine-piece calculus helpers -/

private lemma ereal_sub_div_bot {v a : ℝ} (ha : 0 < a) :
    ((⊥ : EReal) - (v : EReal)) / (a : EReal) = ⊥ := by
  rw [EReal.bot_sub, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)]

private lemma ereal_sub_div_top {v a : ℝ} (ha : 0 < a) :
    ((⊤ : EReal) - (v : EReal)) / (a : EReal) = ⊤ := by
  rw [EReal.top_sub_coe, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a)]

private lemma ereal_sub_div_coe (x v a : ℝ) :
    ((x : EReal) - (v : EReal)) / (a : EReal) = (((x - v) / a : ℝ) : EReal) := by
  rw [← EReal.coe_sub, ← EReal.coe_div]

/-- Strict monotonicity of `e ↦ (e - v) / a` on `EReal` when `0 < a`. -/
theorem strictMono_ereal_sub_div {v a : ℝ} (ha : 0 < a) :
    StrictMono (fun e : EReal ↦ (e - (v : EReal)) / (a : EReal)) := by
  intro e₁ e₂ h12
  induction e₁ with
  | bot => induction e₂ with
    | bot => exact (lt_irrefl ⊥ h12).elim
    | coe y => dsimp only; rw [ereal_sub_div_bot ha, ereal_sub_div_coe]; exact EReal.bot_lt_coe _
    | top => dsimp only; rw [ereal_sub_div_bot ha, ereal_sub_div_top ha]; exact bot_lt_top
  | coe x => induction e₂ with
    | bot => exact (not_lt_of_ge (bot_le : ⊥ ≤ (x : EReal)) h12).elim
    | coe y =>
      dsimp only
      rw [ereal_sub_div_coe, ereal_sub_div_coe, EReal.coe_lt_coe_iff]
      exact div_lt_div_of_pos_right (sub_lt_sub_right (EReal.coe_lt_coe_iff.mp h12) v) ha
    | top => dsimp only; rw [ereal_sub_div_coe, ereal_sub_div_top ha]; exact EReal.coe_lt_top _
  | top => exact (not_lt_of_ge (le_top : e₂ ≤ ⊤) h12).elim

/-- Strict monotonicity of the extended standard Gaussian CDF on `EReal`. -/
theorem strictMono_ereal_gaussCDF :
    StrictMono (EReal.rec 0 (cdf (gaussianReal 0 1)) 1 : EReal → ℝ) := by
  intro a b hab
  induction a with
  | bot => induction b with
    | bot => exact (lt_irrefl ⊥ hab).elim
    | coe y => exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero y
    | top => simp
  | coe x => induction b with
    | bot => exact (not_lt_of_ge (bot_le : ⊥ ≤ (x : EReal)) hab).elim
    | coe y =>
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
        (EReal.coe_lt_coe_iff.mp hab)
    | top => exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x
  | top => exact (not_lt_of_ge (le_top : b ≤ ⊤) hab).elim

/-- First derivative of a single normalized Gaussian transition piece. -/
theorem hasDerivAt_pieceGauss (u₀ u₁ v a L D x : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((y - v) / a) - L) / D))
      ((u₁ - u₀) / (a * D) * gaussianPDFReal 0 1 ((x - v) / a)) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ (y - v) / a) (1 / a) x := by
    simpa using ((hasDerivAt_id x).sub_const v).div_const a
  have hcdf : HasDerivAt (fun y : ℝ ↦ cdf (gaussianReal 0 1) ((y - v) / a))
      (gaussianPDFReal 0 1 ((x - v) / a) * (1 / a)) x :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp x harg
  exact ((((hcdf.sub_const L).div_const D).const_mul (u₁ - u₀)).const_add u₀).congr_deriv
    (by field_simp [ha, hD])

/-- Second derivative formula for a single normalized Gaussian transition piece. -/
theorem hasDerivAt_deriv_pieceGauss (C v a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C * gaussianPDFReal 0 1 ((y - v) / a))
      (C * ((-(x - v) / a) * gaussianPDFReal 0 1 ((x - v) / a) * (1 / a))) x := by
  have harg : HasDerivAt (fun y : ℝ ↦ (y - v) / a) (1 / a) x := by
    simpa using ((hasDerivAt_id x).sub_const v).div_const a
  have hpdf := ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1
    ((x - v) / a)).comp x harg).const_mul C
  simp only [sub_zero, NNReal.coe_one, div_one] at hpdf
  rwa [← neg_div] at hpdf

/-- `L^1_{loc}` initial trace for any bounded measurable self-similar profile `u(x / t)`
with limits `uLeft` at `-∞` and `uRight` at `+∞`. -/
theorem tendsto_integral_abs_monotone_initial {u : ℝ → ℝ} (hu_meas : Measurable u)
    {uLeft uRight : ℝ} (h_mem : ∀ x, u x ∈ Set.Icc uLeft uRight) (h_le : uLeft ≤ uRight)
    (h_bot : Tendsto u atBot (𝓝 uLeft)) (h_top : Tendsto u atTop (𝓝 uRight)) (c₁ c₂ : ℝ) :
    Tendsto (fun t : ℝ ↦ ∫ x in Set.Icc c₁ c₂, |u (x / t) - if x < 0 then uLeft else uRight|)
      (𝓝[>] 0) (𝓝 0) := by
  let u₀ : ℝ → ℝ := fun x ↦ if x < 0 then uLeft else uRight
  let F : ℝ → ℝ → ℝ := fun t x ↦ |u (x / t) - u₀ x|
  have hu₀_mem : ∀ x : ℝ, u₀ x ∈ Set.Icc uLeft uRight := fun x ↦ by
    by_cases hx : x < 0 <;> simp [u₀, hx, h_le]
  have hmeas_u₀ : Measurable u₀ :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have h_meas : ∀ᶠ t in 𝓝[>] 0, AEStronglyMeasurable (F t) (volume.restrict (Set.Icc c₁ c₂)) :=
    Eventually.of_forall fun t ↦ (continuous_abs.measurable.comp
      ((hu_meas.comp (measurable_id.div_const t)).sub hmeas_u₀)).aestronglyMeasurable
  have h_bound : ∃ C : ℝ, ∀ᶠ t in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict (Set.Icc c₁ c₂), ‖F t x‖ ≤ C := by
    refine ⟨uRight - uLeft, Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ ?_⟩
    have hx1 := h_mem (x / t)
    have hx2 := hu₀_mem x
    rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [hx1.1, hx1.2, hx2.1, hx2.2]
  have h_lim : ∀ᵐ x ∂volume.restrict (Set.Icc c₁ c₂), Tendsto (fun t ↦ F t x) (𝓝[>] 0) (𝓝 0) := by
    have hne : ∀ᵐ x : ℝ, x ≠ 0 := ae_iff.mpr (by
      rw [show {x : ℝ | ¬x ≠ 0} = {0} by ext x; simp, Real.volume_singleton])
    refine (ae_restrict_of_ae hne).mono fun x hx0 ↦ ?_
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · have hdiv : Tendsto (fun t : ℝ ↦ x / t) (𝓝[>] 0) atBot := by
        simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop_of_neg hx tendsto_inv_nhdsGT_zero
      simpa [F, u₀, hx] using ((h_bot.comp hdiv).sub_const (u₀ x)).abs
    · have hdiv : Tendsto (fun t : ℝ ↦ x / t) (𝓝[>] 0) atTop := by
        simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hx tendsto_inv_nhdsGT_zero
      simpa [F, u₀, not_lt_of_gt hx] using ((h_top.comp hdiv).sub_const (u₀ x)).abs
  simpa [F] using tendsto_integral_filter_of_norm_le_const
    (μ := volume.restrict (Set.Icc c₁ c₂)) h_meas h_bound h_lim

/-! ### 3. Generic breakpoint-index helpers -/

/-- Piece index `sup {j ≤ d | f j ≤ x}` for an extended-real sequence `f : ℕ → EReal`. -/
def breakPieceIdx (d : ℕ) (f : ℕ → EReal) (x : ℝ) : ℕ :=
  (Finset.range (d + 1)).sup (fun j ↦ if f j ≤ (x : EReal) then j else 0)

/-- Defining formula for `breakPieceIdx`. -/
theorem breakPieceIdx_def (d : ℕ) (f : ℕ → EReal) (x : ℝ) :
    breakPieceIdx d f x =
      (Finset.range (d + 1)).sup (fun j ↦ if f j ≤ (x : EReal) then j else 0) := by
  rfl

/-- `breakPieceIdx d f x ≤ d`. -/
theorem breakPieceIdx_le (d : ℕ) (f : ℕ → EReal) (x : ℝ) : breakPieceIdx d f x ≤ d := by
  rw [breakPieceIdx_def]
  refine Finset.sup_le fun j hj ↦ ?_
  split_ifs
  · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  · exact Nat.zero_le _

/-- Lower bound on `breakPieceIdx d f x` when `f j ≤ x`. -/
theorem le_breakPieceIdx_of_le (d : ℕ) (f : ℕ → EReal) {j : ℕ} (hj : j ≤ d) {x : ℝ}
    (hx : f j ≤ (x : EReal)) : j ≤ breakPieceIdx d f x := by
  rw [breakPieceIdx_def]
  simpa [hx] using Finset.le_sup (f := fun i ↦ if f i ≤ (x : EReal) then i else 0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- `f (breakPieceIdx d f x) ≤ x` whenever `f 0 = ⊥`. -/
theorem break_pieceIdx_le (d : ℕ) {f : ℕ → EReal} (hf0 : f 0 = ⊥) (x : ℝ) :
    f (breakPieceIdx d f x) ≤ (x : EReal) := by
  rw [breakPieceIdx_def]
  have hmem : ∀ s : Finset ℕ,
      f (s.sup fun j ↦ if f j ≤ (x : EReal) then j else 0) ≤ (x : EReal) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [hf0]
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      rcases le_total (if f a ≤ (x : EReal) then a else 0)
          (s.sup fun j ↦ if f j ≤ (x : EReal) then j else 0) with hle | hle
      · rw [sup_eq_right.mpr hle]; exact ih
      · rw [sup_eq_left.mpr hle]; split_ifs with h
        · exact h
        · simp [hf0]
  exact hmem _

/-- `x < f (breakPieceIdx d f x + 1)` whenever `f k = ⊤` for `d < k`. -/
theorem lt_break_pieceIdx_succ (d : ℕ) {f : ℕ → EReal} (hftop : ∀ k, d < k → f k = ⊤) (x : ℝ) :
    (x : EReal) < f (breakPieceIdx d f x + 1) := by
  by_contra hnot; push Not at hnot
  have hk_lt : breakPieceIdx d f x + 1 ≤ d := by
    by_contra hgt
    rw [hftop _ (lt_of_not_ge hgt)] at hnot
    exact absurd hnot (not_le_of_gt (EReal.coe_lt_top x))
  exact absurd (le_breakPieceIdx_of_le d f hk_lt hnot) (by omega)

/-- Exact characterization of `breakPieceIdx d f x = k` for monotone `f`. -/
theorem breakPieceIdx_eq_iff (d : ℕ) {f : ℕ → EReal} (hf0 : f 0 = ⊥)
    (hftop : ∀ k, d < k → f k = ⊤) (hf_mono : Monotone f) {k : ℕ} (hk : k ≤ d) (x : ℝ) :
    breakPieceIdx d f x = k ↔ f k ≤ (x : EReal) ∧ (x : EReal) < f (k + 1) := by
  constructor
  · rintro rfl; exact ⟨break_pieceIdx_le d hf0 x, lt_break_pieceIdx_succ d hftop x⟩
  · rintro ⟨h1, h2⟩
    have hge := le_breakPieceIdx_of_le d f hk h1
    have hle : breakPieceIdx d f x ≤ k := by
      by_contra hgt
      exact absurd ((hf_mono (lt_of_not_ge hgt)).trans (break_pieceIdx_le d hf0 x))
        (not_le_of_gt h2)
    omega

/-- Monotonicity of `breakPieceIdx d f` in `x`. -/
theorem monotone_breakPieceIdx (d : ℕ) (f : ℕ → EReal) : Monotone (breakPieceIdx d f) := by
  intro x y hxy
  rw [breakPieceIdx_def, breakPieceIdx_def]
  refine Finset.sup_mono_fun fun j _ ↦ ?_
  split_ifs with hx hy hy
  · exact le_rfl
  · exact (hy (hx.trans (EReal.coe_le_coe_iff.mpr hxy))).elim
  · exact Nat.zero_le _
  · exact le_rfl

/-! ### 4. Rankine–Hugoniot telescoping and Oleinik affine-interpolation helpers -/

private lemma sum_uNode_diff {n : ℕ} (uNode : Fin (n + 1) → ℝ) {j l : ℕ} (hjl : j ≤ l)
    (hl : l ≤ n) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ i.val ∧ i.val < l),
        (uNode i.succ - uNode i.castSucc) =
      uNode ⟨l, Nat.lt_succ_of_le hl⟩ - uNode ⟨j, Nat.lt_succ_of_le (hjl.trans hl)⟩ := by
  have hmain : ∀ (m l : ℕ) (hm : j + m ≤ n) (hl_eq : l = j + m),
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ i.val ∧ i.val < l),
          (uNode i.succ - uNode i.castSucc) =
        uNode ⟨l, Nat.lt_succ_of_le (by omega)⟩ - uNode ⟨j, Nat.lt_succ_of_le (by omega)⟩ := by
    intro m
    induction m with
    | zero =>
      intro l hm hl_eq
      have hempty : Finset.univ.filter (fun i : Fin n ↦ j ≤ i.val ∧ i.val < l) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hempty, Finset.sum_empty]
      have hfin : (⟨l, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) =
          ⟨j, Nat.lt_succ_of_le (by omega)⟩ := Fin.ext (by omega)
      rw [hfin, sub_self]
    | succ m ih =>
      intro l hm hl_eq
      let kLast : Fin n := ⟨j + m, by omega⟩
      have hfilt :
          Finset.univ.filter (fun i : Fin n ↦ j ≤ i.val ∧ i.val < l) =
            insert kLast
              (Finset.univ.filter (fun i : Fin n ↦ j ≤ i.val ∧ i.val < j + m)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kLast, hl_eq]
        omega
      rw [hfilt, Finset.sum_insert (by simp [kLast]), ih (j + m) (by omega) rfl]
      have h1 : (⟨j + m, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = kLast.castSucc :=
        Fin.ext rfl
      have h2 : (⟨l, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = kLast.succ :=
        Fin.ext (by change l = (j + m) + 1; omega)
      rw [h1, h2]; ring
  exact hmain (l - j) l (by omega) (by omega)

/-- Telescoping Rankine–Hugoniot sum identity for `pwConst`. -/
theorem pwConst_rankineHugoniot_sum {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) (c : ℝ) {j l : ℕ} (hjl : j ≤ l)
    (hl : l ≤ n) :
    -c * (uNode ⟨l, Nat.lt_succ_of_le hl⟩ - uNode ⟨j, Nat.lt_succ_of_le (hjl.trans hl)⟩) +
      ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le hl⟩, pwConst uNode vVal s) -
       (∫ s in (0 : ℝ)..uNode ⟨j, Nat.lt_succ_of_le (hjl.trans hl)⟩, pwConst uNode vVal s)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j ≤ i.val ∧ i.val < l),
        (vVal i - c) * (uNode i.succ - uNode i.castSucc) := by
  have hsub :
      (∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le hl⟩, pwConst uNode vVal s) -
        (∫ s in (0 : ℝ)..uNode ⟨j, Nat.lt_succ_of_le (hjl.trans hl)⟩, pwConst uNode vVal s) =
      ∫ s in uNode ⟨j, Nat.lt_succ_of_le (hjl.trans hl)⟩..uNode ⟨l, Nat.lt_succ_of_le hl⟩,
        pwConst uNode vVal s := by
    rw [intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_pwConst uNode vVal _ _) (intervalIntegrable_pwConst uNode vVal _ _)]
  rw [hsub, intervalIntegral_pwConst_span hu_mono vVal (Fin.mk_le_mk.mpr hjl),
    ← sum_uNode_diff uNode hjl hl, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Equivalence between the continuous-chord Oleinik condition on `[u_{k'}, u_l]` and its
restriction to nodes `u_j` with `k' ≤ j ≤ l`, by piecewise affinity of `∫ 0..w pwConst`. -/
theorem pwConst_oleinik_affine_iff {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (vVal : Fin n → ℝ) (c R : ℝ) {k' l : ℕ}
    (hkl : k' ≤ l) (hl : l ≤ n) :
    (∀ w ∈ Set.Icc (uNode ⟨k', Nat.lt_succ_of_le (hkl.trans hl)⟩)
        (uNode ⟨l, Nat.lt_succ_of_le hl⟩),
      -c * (uNode ⟨l, Nat.lt_succ_of_le hl⟩ - w) +
        ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le hl⟩, pwConst uNode vVal s) -
         (∫ s in (0 : ℝ)..w, pwConst uNode vVal s)) - R ≤ 0) ↔
    (∀ j : ℕ, ∀ (_ : k' ≤ j) (hj2 : j ≤ l),
      -c * (uNode ⟨l, Nat.lt_succ_of_le hl⟩ - uNode ⟨j, Nat.lt_succ_of_le (hj2.trans hl)⟩) +
        ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le hl⟩, pwConst uNode vVal s) -
         (∫ s in (0 : ℝ)..uNode ⟨j, Nat.lt_succ_of_le (hj2.trans hl)⟩,
           pwConst uNode vVal s)) - R ≤ 0) := by
  let F : ℝ → ℝ := fun w ↦ -c * (uNode ⟨l, Nat.lt_succ_of_le hl⟩ - w) +
    ((∫ s in (0 : ℝ)..uNode ⟨l, Nat.lt_succ_of_le hl⟩, pwConst uNode vVal s) -
     (∫ s in (0 : ℝ)..w, pwConst uNode vVal s)) - R
  change (∀ w ∈ Set.Icc _ _, F w ≤ 0) ↔ (∀ j hj1 hj2, F _ ≤ 0)
  constructor
  · intro h j hj1 hj2
    exact h (uNode ⟨j, Nat.lt_succ_of_le (hj2.trans hl)⟩)
      ⟨hu_mono.monotone (Fin.mk_le_mk.mpr hj1), hu_mono.monotone (Fin.mk_le_mk.mpr hj2)⟩
  · intro h w hw
    rcases eq_or_lt_of_le hw.2 with rfl | hw_lt
    · exact h l hkl le_rfl
    · have hkl_lt : k' < l := by
        by_contra hnot
        have hkeq : k' = l := le_antisymm hkl (le_of_not_gt hnot)
        have hfeq : (⟨k', Nat.lt_succ_of_le (hkl.trans hl)⟩ : Fin (n + 1)) =
            ⟨l, Nat.lt_succ_of_le hl⟩ := Fin.ext hkeq
        rw [hfeq] at hw
        exact absurd hw_lt (not_lt_of_ge hw.1)
      let S := Finset.univ.filter fun i : Fin n ↦
        k' ≤ i.val ∧ i.val < l ∧ uNode i.castSucc ≤ w
      have hne : S.Nonempty := ⟨⟨k', hkl_lt.trans_le hl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hkl_lt, hw.1⟩⟩
      set m := S.max' hne
      have hm_mem := Finset.mem_filter.mp (S.max'_mem hne)
      have hm_le : uNode m.castSucc ≤ w := hm_mem.2.2.2
      have hm_lt : w < uNode m.succ := by
        by_cases hlast : m.val + 1 = l
        · have hsucc : m.succ = ⟨l, Nat.lt_succ_of_le hl⟩ := Fin.ext hlast
          rw [hsucc]; exact hw_lt
        · have hm1_lt : m.val + 1 < l := lt_of_le_of_ne hm_mem.2.2.1 hlast
          let m1 : Fin n := ⟨m.val + 1, hm1_lt.trans_le hl⟩
          by_contra hnot
          have hm1_mem : m1 ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp [m1]; omega, hm1_lt, not_lt.mp hnot⟩
          exact absurd (Finset.le_max' S m1 hm1_mem)
            (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m.val)))
      have hint_w : ∫ s in (0 : ℝ)..w, pwConst uNode vVal s =
          (∫ s in (0 : ℝ)..uNode m.castSucc, pwConst uNode vVal s) +
            vVal m * (w - uNode m.castSucc) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_pwConst uNode vVal 0 (uNode m.castSucc))
            (intervalIntegrable_pwConst uNode vVal (uNode m.castSucc) w),
          intervalIntegral_pwConst_of_mem_Icc hu_mono vVal
            ⟨le_rfl, hu_mono.monotone m.castSucc_le_succ⟩ ⟨hm_le, hm_lt.le⟩]
      have hint_succ : ∫ s in (0 : ℝ)..uNode m.succ, pwConst uNode vVal s =
          (∫ s in (0 : ℝ)..uNode m.castSucc, pwConst uNode vVal s) +
            vVal m * (uNode m.succ - uNode m.castSucc) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_pwConst uNode vVal 0 (uNode m.castSucc))
            (intervalIntegrable_pwConst uNode vVal (uNode m.castSucc) (uNode m.succ)),
          intervalIntegral_pwConst_of_mem_Icc hu_mono vVal
            ⟨le_rfl, hu_mono.monotone m.castSucc_le_succ⟩
            ⟨hu_mono.monotone m.castSucc_le_succ, le_rfl⟩]
      have hdu : 0 < uNode m.succ - uNode m.castSucc :=
        sub_pos.mpr (hu_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m.val)))
      let t : ℝ := (w - uNode m.castSucc) / (uNode m.succ - uNode m.castSucc)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hm_le) hdu.le
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hdu).mpr (sub_le_sub_right hm_lt.le _))
      have hconv : F w = (1 - t) * F (uNode m.castSucc) + t * F (uNode m.succ) := by
        dsimp only [F, t]; rw [hint_w, hint_succ]; field_simp [hdu.ne']; ring
      have hF0 : F (uNode m.castSucc) ≤ 0 := h m.val hm_mem.2.1 hm_mem.2.2.1.le
      have hF1 : F (uNode m.succ) ≤ 0 := h (m.val + 1) (by omega) hm_mem.2.2.1
      rw [hconv]
      linarith [mul_nonpos_of_nonneg_of_nonpos ht1 hF0, mul_nonpos_of_nonneg_of_nonpos ht0 hF1]

/-! ### 5. Generic normalized Gaussian transition piece helpers -/

/-- Bounds `(0, 1)` and `[0, 1]` on the normalized Gaussian ratio `(cdf(x) - L) / (R - L)`. -/
theorem gaussCDF_ratio_mem_Ioo {v a x : ℝ} (ha : 0 < a) {l r : EReal}
    (hl : l < (x : EReal)) (hr : (x : EReal) < r) :
    let F : EReal → ℝ := EReal.rec 0 (cdf (gaussianReal 0 1)) 1
    let L := F ((l - (v : EReal)) / (a : EReal))
    let R := F ((r - (v : EReal)) / (a : EReal))
    (cdf (gaussianReal 0 1) ((x - v) / a) - L) / (R - L) ∈ Set.Ioo (0 : ℝ) 1 := by
  let F : EReal → ℝ := EReal.rec 0 (cdf (gaussianReal 0 1)) 1
  have hden : 0 < F ((r - (v : EReal)) / (a : EReal)) - F ((l - (v : EReal)) / (a : EReal)) :=
    sub_pos.mpr (strictMono_ereal_gaussCDF (strictMono_ereal_sub_div (v := v) ha (hl.trans hr)))
  have hnum0 : 0 < cdf (gaussianReal 0 1) ((x - v) / a) - F ((l - (v : EReal)) / (a : EReal)) := by
    have hlt := strictMono_ereal_gaussCDF (strictMono_ereal_sub_div (v := v) ha hl)
    simpa [F, ereal_sub_div_coe] using sub_pos.mpr hlt
  have hnum1 : cdf (gaussianReal 0 1) ((x - v) / a) - F ((l - (v : EReal)) / (a : EReal)) <
      F ((r - (v : EReal)) / (a : EReal)) - F ((l - (v : EReal)) / (a : EReal)) := by
    have hlt := strictMono_ereal_gaussCDF (strictMono_ereal_sub_div (v := v) ha hr)
    simpa [F, ereal_sub_div_coe] using sub_lt_sub_right hlt (F ((l - (v : EReal)) / (a : EReal)))
  exact ⟨div_pos hnum0 hden, (div_lt_one hden).mpr hnum1⟩

/-- Bounds `[0, 1]` on the normalized Gaussian ratio for `l ≤ x ≤ r`. -/
theorem gaussCDF_ratio_mem_Icc {v a x : ℝ} (ha : 0 < a) {l r : EReal}
    (hl : l ≤ (x : EReal)) (hr : (x : EReal) ≤ r) (hlr : l < r) :
    let F : EReal → ℝ := EReal.rec 0 (cdf (gaussianReal 0 1)) 1
    let L := F ((l - (v : EReal)) / (a : EReal))
    let R := F ((r - (v : EReal)) / (a : EReal))
    (cdf (gaussianReal 0 1) ((x - v) / a) - L) / (R - L) ∈ Set.Icc (0 : ℝ) 1 := by
  let F : EReal → ℝ := EReal.rec 0 (cdf (gaussianReal 0 1)) 1
  have hden : 0 < F ((r - (v : EReal)) / (a : EReal)) - F ((l - (v : EReal)) / (a : EReal)) :=
    sub_pos.mpr (strictMono_ereal_gaussCDF (strictMono_ereal_sub_div (v := v) ha hlr))
  have hnum0 : 0 ≤ cdf (gaussianReal 0 1) ((x - v) / a) - F ((l - (v : EReal)) / (a : EReal)) := by
    have hle := strictMono_ereal_gaussCDF.monotone
      ((strictMono_ereal_sub_div (v := v) ha).monotone hl)
    simpa [F, ereal_sub_div_coe] using sub_nonneg.mpr hle
  have hnum1 : cdf (gaussianReal 0 1) ((x - v) / a) - F ((l - (v : EReal)) / (a : EReal)) ≤
      F ((r - (v : EReal)) / (a : EReal)) - F ((l - (v : EReal)) / (a : EReal)) := by
    have hle := strictMono_ereal_gaussCDF.monotone
      ((strictMono_ereal_sub_div (v := v) ha).monotone hr)
    simpa [F, ereal_sub_div_coe] using sub_le_sub_right hle (F ((l - (v : EReal)) / (a : EReal)))
  exact ⟨div_nonneg hnum0 hden.le, (div_le_one hden).mpr hnum1⟩

/-- Continuity of `x ↦ u₀ + (u₁ - u₀) * ((cdf ((x - v)/a) - L) / D)`. -/
theorem continuous_pieceGauss (u₀ u₁ v a L D : ℝ) :
    Continuous fun y : ℝ ↦ u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((y - v) / a) - L) / D) := by
  have hcdf : Continuous fun y : ℝ ↦ cdf (gaussianReal 0 1) y :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 1) one_ne_zero).continuous
  fun_prop

/-- `C^m` smoothness of `x ↦ u₀ + (u₁ - u₀) * ((cdf ((x - v)/a) - L) / D)`. -/
theorem contDiff_pieceGauss (m : ℕ∞) (u₀ u₁ v a L D : ℝ) :
    ContDiff ℝ m
      (fun y : ℝ ↦ u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((y - v) / a) - L) / D)) := by
  have hcdf : ContDiff ℝ m (fun y : ℝ ↦ cdf (gaussianReal 0 1) y) :=
    TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero
  fun_prop

/-- Classical parabolic ODE `(v - x) f'(x) - a^2 f''(x) = 0` for a single Gaussian piece. -/
theorem pieceGauss_ode (u₀ u₁ v a L D x : ℝ) (ha : a ≠ 0) (hD : D ≠ 0) :
    let f : ℝ → ℝ := fun y ↦ u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((y - v) / a) - L) / D)
    (v - x) * deriv f x - a ^ 2 * deriv^[2] f x = 0 := by
  intro f
  have h1 : ∀ y, deriv f y = (u₁ - u₀) / (a * D) * gaussianPDFReal 0 1 ((y - v) / a) :=
    fun y ↦ (hasDerivAt_pieceGauss u₀ u₁ v a L D y ha hD).deriv
  have h2 : deriv^[2] f x =
      ((u₁ - u₀) / (a * D)) * ((-(x - v) / a) * gaussianPDFReal 0 1 ((x - v) / a) * (1 / a)) := by
    change deriv (deriv f) x = _
    rw [show deriv f = fun y ↦ (u₁ - u₀) / (a * D) * gaussianPDFReal 0 1 ((y - v) / a) from
      funext h1]
    exact (hasDerivAt_deriv_pieceGauss ((u₁ - u₀) / (a * D)) v a x).deriv
  rw [h1 x, h2]; field_simp [ha, hD]; ring

/-- Tendsto `y ↦ C * gaussianPDFReal 0 1 ((y - v) / a)` along any filter converging to `c`. -/
theorem tendsto_mul_gaussianPDFReal {F : Filter ℝ} {c : ℝ} (hc : Tendsto id F (𝓝 c))
    (C v a : ℝ) :
    Tendsto (fun y : ℝ ↦ C * gaussianPDFReal 0 1 ((y - v) / a)) F
      (𝓝 (C * gaussianPDFReal 0 1 ((c - v) / a))) :=
  ((((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 _).continuousAt.comp
    ((continuousAt_id.sub continuousAt_const).div_const _)).const_mul C).tendsto).comp hc

/-- Tendsto `y ↦ u₀ + (u₁ - u₀) * ((cdf ((y - v) / a) - L) / D)` at `c`. -/
theorem tendsto_pieceGauss_at {F : Filter ℝ} {c : ℝ} (hc : Tendsto id F (𝓝 c))
    (u₀ u₁ v a L D : ℝ) :
    Tendsto (fun y : ℝ ↦ u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((y - v) / a) - L) / D)) F
      (𝓝 (u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((c - v) / a) - L) / D))) :=
  (continuous_pieceGauss u₀ u₁ v a L D).continuousAt.tendsto.comp hc

/-- Chain rule for `y ↦ ∫ 0..u y, pwConst uNode val` when `u y ∈ [u_k, u_{k+1}]` near `x`. -/
theorem hasDerivAt_pwConst_comp_piece {n : ℕ} {uNode : Fin (n + 1) → ℝ}
    (hu_mono : StrictMono uNode) (val : Fin n → ℝ) {k : Fin n} {u : ℝ → ℝ} {u' x : ℝ}
    (hu : HasDerivAt u u' x)
    (hmem : ∀ᶠ y in 𝓝 x, u y ∈ Set.Icc (uNode k.castSucc) (uNode k.succ)) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..u y, pwConst uNode val s) (val k * u') x := by
  have hev : ∀ᶠ y in 𝓝 x,
      (∫ s in (0 : ℝ)..u y, pwConst uNode val s) =
        (∫ s in (0 : ℝ)..uNode k.castSucc, pwConst uNode val s) +
          val k * (u y - uNode k.castSucc) :=
    hmem.mono fun y hy ↦ by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_pwConst uNode val 0 (uNode k.castSucc))
          (intervalIntegrable_pwConst uNode val (uNode k.castSucc) (u y)),
        intervalIntegral_pwConst_of_mem_Icc hu_mono val
          ⟨le_rfl, hu_mono.monotone k.castSucc_le_succ⟩ hy]
  exact (((hu.sub_const _).const_mul (val k)).const_add _).congr_of_eventuallyEq hev

/-- `pwConst uNode val ^ 2` is interval-integrable on every real interval. -/
theorem intervalIntegrable_pwConst_sq {n : ℕ} (uNode : Fin (n + 1) → ℝ) (val : Fin n → ℝ)
    (a b : ℝ) : IntervalIntegrable (fun u ↦ pwConst uNode val u ^ 2) volume a b := by
  have hmem : MemLp (fun u ↦ pwConst uNode val u ^ 2) ⊤ volume := by
    refine memLp_top_of_bound ((measurable_pwConst uNode val).pow_const 2).aestronglyMeasurable
      ((∑ k : Fin n, |val k|) ^ 2) (ae_of_all _ fun u ↦ ?_)
    have hle : |pwConst uNode val u| ≤ ∑ k : Fin n, |val k| := by
      rw [pwConst_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      by_cases hu : u ∈ Set.Ico (uNode k.castSucc) (uNode k.succ) <;> simp [hu]
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  exact intervalIntegrable_of_memLp_top hmem a b

/-- Limit `u₀ + (u₁ - u₀) * ((cdf ((x - v) / a) - 0) / D) → u₀` as `x → -∞` (`0 < a`). -/
theorem tendsto_pieceGauss_atBot (u₀ u₁ v a D : ℝ) (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ u₀ + (u₁ - u₀) * ((cdf (gaussianReal 0 1) ((x - v) / a) - 0) / D))
      atBot (𝓝 u₀) := by
  have hcdf : Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) ((x - v) / a)) atBot (𝓝 0) :=
    (tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp (Tendsto.atBot_div_const ha (by
      simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right _ (-v) tendsto_id))
  simpa using (((hcdf.sub_const 0).div_const D).const_mul (u₁ - u₀)).const_add u₀

/-- Limit `u₀ + (u₁ - u₀) * ((cdf ((x - v) / a) - L) / (1 - L)) → u₁` as `x → +∞` (`0 < a`,
`L ≠ 1`). -/
theorem tendsto_pieceGauss_atTop (u₀ u₁ v a L : ℝ) (ha : 0 < a) (hL : 1 - L ≠ 0) :
    Tendsto (fun x : ℝ ↦ u₀ + (u₁ - u₀) *
        ((cdf (gaussianReal 0 1) ((x - v) / a) - L) / (1 - L))) atTop (𝓝 u₁) := by
  have hcdf : Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) ((x - v) / a)) atTop (𝓝 1) :=
    (tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp (Tendsto.atTop_div_const ha (by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-v) tendsto_id))
  have hlim := (((hcdf.sub_const L).div_const (1 - L)).const_mul (u₁ - u₀)).const_add u₀
  rwa [div_self hL, mul_one, add_sub_cancel] at hlim

/-- Conservative self-similar ODE for a function agreeing locally with `pieceGauss` inside
`[u_k, u_{k+1}]`. -/
theorem pieceGauss_conservative_ode {n : ℕ} {uNode : Fin (n + 1) → ℝ} (hu_mono : StrictMono uNode)
    (vVal aVal : Fin n → ℝ) {k : Fin n} {u : ℝ → ℝ} (L D x : ℝ) (ha : aVal k ≠ 0) (hD : D ≠ 0)
    (hmem : ∀ᶠ y in 𝓝 x, u y ∈ Set.Icc (uNode k.castSucc) (uNode k.succ))
    (heq : ∀ᶠ y in 𝓝 x, u y = uNode k.castSucc + (uNode k.succ - uNode k.castSucc) *
      ((cdf (gaussianReal 0 1) ((y - vVal k) / aVal k) - L) / D)) :
    deriv (fun y ↦ ∫ s in (0 : ℝ)..u y, pwConst uNode vVal s) x - x * deriv u x -
      deriv^[2] (fun y ↦ ∫ s in (0 : ℝ)..u y, pwConst uNode (fun j ↦ aVal j ^ 2) s) x = 0 := by
  let f : ℝ → ℝ := fun y ↦ uNode k.castSucc + (uNode k.succ - uNode k.castSucc) *
    ((cdf (gaussianReal 0 1) ((y - vVal k) / aVal k) - L) / D)
  have hf : ∀ y, HasDerivAt f ((uNode k.succ - uNode k.castSucc) / (aVal k * D) *
      gaussianPDFReal 0 1 ((y - vVal k) / aVal k)) y :=
    fun y ↦ hasDerivAt_pieceGauss _ _ _ _ L D y ha hD
  have hu_deriv : HasDerivAt u (deriv f x) x := by
    rw [(hf x).deriv]; exact (hf x).congr_of_eventuallyEq heq
  have hflux := hasDerivAt_pwConst_comp_piece hu_mono vVal hu_deriv hmem
  have hdA_ev : ∀ᶠ y in 𝓝 x,
      deriv (fun z ↦ ∫ s in (0 : ℝ)..u z, pwConst uNode (fun j ↦ aVal j ^ 2) s) y =
        aVal k ^ 2 * ((uNode k.succ - uNode k.castSucc) / (aVal k * D) *
          gaussianPDFReal 0 1 ((y - vVal k) / aVal k)) := by
    filter_upwards [eventually_eventually_nhds.mpr hmem, eventually_eventually_nhds.mpr heq] with
      y hy_mem hy_eq
    have hy_deriv : HasDerivAt u ((uNode k.succ - uNode k.castSucc) / (aVal k * D) *
        gaussianPDFReal 0 1 ((y - vVal k) / aVal k)) y := (hf y).congr_of_eventuallyEq hy_eq
    exact (hasDerivAt_pwConst_comp_piece hu_mono (fun j ↦ aVal j ^ 2) hy_deriv hy_mem).deriv
  have hd2A : deriv^[2] (fun y ↦ ∫ s in (0 : ℝ)..u y, pwConst uNode (fun j ↦ aVal j ^ 2) s) x =
      aVal k ^ 2 * deriv^[2] f x := by
    have hf2 : deriv^[2] f x = ((uNode k.succ - uNode k.castSucc) / (aVal k * D)) *
        ((-(x - vVal k) / aVal k) * gaussianPDFReal 0 1 ((x - vVal k) / aVal k) *
          (1 / aVal k)) := by
      change deriv (deriv f) x = _
      rw [show deriv f = fun y ↦ (uNode k.succ - uNode k.castSucc) / (aVal k * D) *
          gaussianPDFReal 0 1 ((y - vVal k) / aVal k) from funext fun y ↦ (hf y).deriv]
      exact (hasDerivAt_deriv_pieceGauss _ (vVal k) (aVal k) x).deriv
    change deriv (deriv _) x = _
    rw [hf2, (((hasDerivAt_deriv_pieceGauss _ (vVal k) (aVal k) x).const_mul
      (aVal k ^ 2)).congr_of_eventuallyEq hdA_ev).deriv]
  rw [hflux.deriv, hu_deriv.deriv, hd2A]
  linarith [pieceGauss_ode (uNode k.castSucc) (uNode k.succ) (vVal k) (aVal k) L D x ha hD]

/-- Conservative self-similar ODE vanishes trivially when `u` is locally constant near `x`. -/
theorem const_conservative_ode {n : ℕ} (uNode : Fin (n + 1) → ℝ) (vVal aVal : Fin n → ℝ)
    {u : ℝ → ℝ} (C x : ℝ) (heq : ∀ᶠ y in 𝓝 x, u y = C) :
    deriv (fun y ↦ ∫ s in (0 : ℝ)..u y, pwConst uNode vVal s) x - x * deriv u x -
      deriv^[2] (fun y ↦ ∫ s in (0 : ℝ)..u y, pwConst uNode (fun j ↦ aVal j ^ 2) s) x = 0 := by
  have h1 : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..u y, pwConst uNode vVal s) 0 x :=
    (hasDerivAt_const x _).congr_of_eventuallyEq (heq.mono fun _ hy ↦ by dsimp only; rw [hy])
  have hu : HasDerivAt u 0 x := (hasDerivAt_const x C).congr_of_eventuallyEq heq
  have hdA : ∀ᶠ y in 𝓝 x,
      deriv (fun z ↦ ∫ s in (0 : ℝ)..u z, pwConst uNode (fun j ↦ aVal j ^ 2) s) y = 0 :=
    (eventually_eventually_nhds.mpr heq).mono fun y hy ↦
      ((hasDerivAt_const y _).congr_of_eventuallyEq
        (hy.mono fun _ hz ↦ by dsimp only; rw [hz])).deriv
  have hd2 : deriv^[2] (fun y ↦ ∫ s in (0 : ℝ)..u y, pwConst uNode (fun j ↦ aVal j ^ 2) s) x =
      0 := by
    change deriv (deriv _) x = 0
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hdA).deriv
  rw [h1.deriv, hu.deriv, hd2]; ring

end Papers.arxiv_2301_13292
