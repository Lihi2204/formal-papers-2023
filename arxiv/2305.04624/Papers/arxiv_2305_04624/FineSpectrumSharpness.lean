module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Patra, Jyoti Rani, Sanjay Kumar
   Mahto, "Spectral properties of the Rhaly operator on weighted null sequence spaces and
   associated operator ideals", arXiv:2305.04624, https://arxiv.org/abs/2305.04624. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04624.PointSpectrum
public import Papers.arxiv_2305_04624.ResolventBound

import Papers.arxiv_2305_04624.SpectralAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Sharpness Counterexamples for the Fine Spectrum of the Rhaly Operator on $c_0(s)$

Constructs genuine bounded Rhaly operators `rhalyOp s s hs hs hA` on `SequenceSpace.WeightedC0`
satisfying all standing and local Section 4 hypotheses of Patra, Rani, and Mahto
(`arXiv:2305.04624v1`) showing that boundedness of `∑_{k < n} (a_k - χ/(k+1))` cannot be omitted
from the power-weight fine-spectrum formulas, under standard Lean axioms.

## Main declarations & source correspondence (`arXiv:2305.04624v1`)
* `exists_pointSpectrum_counterexample_without_hpsum` (`Manuscript.tex:447-451`, `749`)
* `exists_precomp_and_residual_counterexample_without_hpsum` (`Manuscript.tex:510-513`, `750-751`)
* `exists_openDisk_counterexample_without_hpsum` (`Manuscript.tex:571-574`)
* `exists_continuousSpectrum_counterexample_without_hpsum` (`Manuscript.tex:758`)
-/

namespace Papers.arxiv_2305_04624
public section
open Filter Topology SequenceSpace
open scoped BigOperators

private noncomputable def uLog (c : ℝ) (n : ℕ) : ℝ := Real.sqrt (Real.log ((n : ℝ) + c))
private lemma exp_one_lt_three : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
private lemma one_lt_log_add {c : ℝ} (hc : 3 ≤ c) (n : ℕ) : 1 < Real.log ((n : ℝ) + c) := by
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1)
    (exp_one_lt_three.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
private lemma two_lt_log_nine (n : ℕ) : 2 < Real.log ((n : ℝ) + 9) := by
  have he2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [exp_one_lt_three, Real.exp_pos 1]
  rw [← Real.log_exp 2]; exact Real.log_lt_log (Real.exp_pos 2)
    (he2.trans_le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
private lemma uLog_pos {c : ℝ} (hc : 3 ≤ c) (n : ℕ) : 0 < uLog c n :=
  Real.sqrt_pos.mpr (zero_lt_one.trans (one_lt_log_add hc n))
private lemma one_le_uLog {c : ℝ} (hc : 3 ≤ c) (n : ℕ) : 1 ≤ uLog c n :=
  Real.one_le_sqrt.mpr (one_lt_log_add hc n).le
private lemma uLog_sq {c : ℝ} (hc : 3 ≤ c) (n : ℕ) : (uLog c n) ^ 2 = Real.log ((n : ℝ) + c) :=
  Real.sq_sqrt (zero_lt_one.trans (one_lt_log_add hc n)).le
private lemma uLog_pow_four {c : ℝ} (hc : 3 ≤ c) (n : ℕ) :
    (uLog c n) ^ 4 = (Real.log ((n : ℝ) + c)) ^ 2 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, uLog_sq hc n]
private lemma exp_mul_log {x : ℝ} (hx : 0 < x) (y : ℝ) : Real.exp (y * Real.log x) = x ^ y := by
  rw [mul_comm, ← Real.rpow_def_of_pos hx]
private lemma tendsto_log_natCast_add (c : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + c)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
private lemma log_sub_le_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rwa [Real.log_div hb.ne' ha.ne', show b / a - 1 = (b - a) / a by field_simp [ha.ne']] at h
private lemma div_le_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log b - Real.log a := by
  linarith [log_sub_le_div hb ha, show (a - b) / b = -((b - a) / b) by ring]
private lemma log_sub_le_inv {x : ℝ} (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
  simpa [one_div] using log_sub_le_div hx (by linarith : 0 < x + 1)
private lemma inv_add_one_le_log_sub {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x := by
  simpa [one_div] using div_le_log_sub hx (by linarith : 0 < x + 1)
private lemma log_log_succ_sub_le {x : ℝ} (hx : 0 < x) (hlog : 1 < Real.log x) :
    Real.log (Real.log (x + 1)) - Real.log (Real.log x) ≤ (x * Real.log x)⁻¹ :=
  (log_sub_le_div (by linarith) (lt_trans (by linarith) (Real.log_lt_log hx (by linarith)))).trans
    ((div_le_div_of_nonneg_right (log_sub_le_inv hx) (by linarith)).trans_eq
      (by rw [div_eq_mul_inv, ← mul_inv]))
private lemma sub_two_sq_le_log_one_add {u : ℝ} (hu : -1 / 2 ≤ u) :
    u - 2 * u ^ 2 ≤ Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u); rw [Real.log_inv] at h
  have h1 : 1 - (1 + u)⁻¹ - (u - 2 * u ^ 2) = u ^ 2 * (1 + 2 * u) / (1 + u) := by
    field_simp [h1u.ne']; ring
  linarith [div_nonneg (mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ 1 + 2 * u)) h1u.le]
private lemma summable_inv_succ_mul_uLog_cube {c : ℝ} (hc : 3 ≤ c) :
    Summable fun n : ℕ ↦ (((n : ℝ) + 1) * (uLog c n) ^ 3)⁻¹ := by
  have hc1 : 0 < c + 1 := by linarith
  refine summable_of_sum_range_le (fun n ↦ inv_nonneg.mpr
    (mul_nonneg (by positivity) (pow_nonneg (uLog_pos hc n).le 3)))
    (c := 6 * (c + 1) * (uLog c 0)⁻¹) fun N ↦ ?_
  have hstep : ∀ n : ℕ, (((n : ℝ) + 1) * (uLog c n) ^ 3)⁻¹ ≤
      6 * (c + 1) * ((uLog c n)⁻¹ - (uLog c (n + 1))⁻¹) := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnc : 0 < (n : ℝ) + c := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcast : ((n + 1 : ℕ) : ℝ) + c = (n : ℝ) + c + 1 := by push_cast; ring
    have hx := uLog_pos hc n; have hy := uLog_pos hc (n + 1)
    have hxy : uLog c n ≤ uLog c (n + 1) :=
      Real.sqrt_le_sqrt (Real.log_le_log hnc (by rw [hcast]; linarith))
    have hsub := inv_add_one_le_log_sub hnc
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < (n : ℝ) + c + 1),
      ← hcast, ← uLog_sq hc (n + 1), ← uLog_sq hc n, hcast] at hsub
    have h1 : Real.log (((n + 1 : ℕ) : ℝ) + c) ≤ 4 * Real.log ((n : ℝ) + c) := by
      rw [hcast]; linarith [log_sub_le_inv hnc,
        inv_le_one_of_one_le₀ (by linarith : 1 ≤ (n : ℝ) + c), one_lt_log_add hc n]
    have hu_hi : uLog c (n + 1) ≤ 2 * uLog c n := (Real.sqrt_le_sqrt h1).trans_eq <| by
      rw [uLog, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hd : (uLog c (n + 1)) ^ 2 - (uLog c n) ^ 2 ≤
        6 * (uLog c n) ^ 3 * ((uLog c n)⁻¹ - (uLog c (n + 1))⁻¹) := by
      have hid : (uLog c (n + 1)) ^ 2 - (uLog c n) ^ 2 = ((uLog c n)⁻¹ - (uLog c (n + 1))⁻¹) *
          (uLog c n * uLog c (n + 1) * (uLog c (n + 1) + uLog c n)) := by
        field_simp [hx.ne', hy.ne']; ring
      have hprod : uLog c n * uLog c (n + 1) ≤ 2 * (uLog c n) ^ 2 := by nlinarith [hx.le, hu_hi]
      have hsum : uLog c (n + 1) + uLog c n ≤ 3 * uLog c n := by linarith [hu_hi]
      have hfac : uLog c n * uLog c (n + 1) * (uLog c (n + 1) + uLog c n) ≤ 6 * (uLog c n) ^ 3 :=
        (mul_le_mul hprod hsum (by positivity) (by positivity)).trans_eq (by ring)
      rw [hid, mul_comm (6 * (uLog c n) ^ 3)]
      exact mul_le_mul_of_nonneg_left hfac (sub_nonneg.mpr (inv_anti₀ hx hxy))
    rw [inv_eq_one_div, div_le_iff₀ (mul_pos hn1 (pow_pos hx 3))]
    have hdiff_nn : 0 ≤ (uLog c (n + 1)) ^ 2 - (uLog c n) ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2)
    have hnc_le : (n : ℝ) + c + 1 ≤ (c + 1) * ((n : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc (1 : ℝ)
        ≤ ((uLog c (n + 1)) ^ 2 - (uLog c n) ^ 2) * ((n : ℝ) + c + 1) := hsub
      _ ≤ ((uLog c (n + 1)) ^ 2 - (uLog c n) ^ 2) * ((c + 1) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hnc_le hdiff_nn
      _ ≤ (6 * (uLog c n) ^ 3 * ((uLog c n)⁻¹ - (uLog c (n + 1))⁻¹)) *
            ((c + 1) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 6 * (c + 1) * ((uLog c n)⁻¹ - (uLog c (n + 1))⁻¹) *
            (((n : ℝ) + 1) * (uLog c n) ^ 3) := by ring
  refine (Finset.sum_le_sum fun n _ ↦ hstep n).trans ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n ↦ (uLog c n)⁻¹)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (uLog_pos hc N).le)) (by linarith)
private lemma not_summable_of_inv_succ_le {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ n : ℕ, c * ((n : ℝ) + 1)⁻¹ ≤ u n) : ¬ Summable u := fun hu ↦ by
  have h1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ :=
    ((Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hc.le (by positivity)) hle hu).mul_left
      c⁻¹).congr fun n ↦ by field_simp [hc.ne']
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1).mp (h1.congr fun n ↦ by push_cast; rfl))
private lemma memLInftySeq_of_antitone {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (hs_anti : Antitone s) :
    MemLInftySeq s := (memLInftySeq_def s).mpr ⟨s 0, Set.forall_mem_range.mpr fun n ↦ by
  rw [Real.norm_of_nonneg (hs n).le]; exact hs_anti (Nat.zero_le n)⟩
private lemma rhaly_memMatrixClass_of_antitone {a s : ℕ → ℝ} {χ : ℝ}
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) (hs : ∀ n, 0 < s n)
    (hs_anti : Antitone s) : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)) := by
  obtain ⟨M, hM⟩ := (memLInftySeq_def _).mp
    (MemConvergentSeq.memLInftySeq ((memConvergentSeq_def _).mpr ⟨χ, ha_lim⟩))
  exact rhaly_bounded_of_antitone hs hs_anti ((memLInftySeq_def _).mpr ⟨M, Set.forall_mem_range.mpr
    fun n ↦ by rw [← Complex.ofReal_mul, Complex.norm_real]; exact hM ⟨n, rfl⟩⟩)
private lemma norm_one_sub_div_pos {z lam : ℂ} (hlam : lam ≠ 0) (hne : z ≠ lam) :
    0 < ‖1 - z / lam‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne
  (by simpa [div_mul_cancel₀ _ hlam] using (congrArg (· * lam) h).symm))
private lemma mem_pointSpectrum_clm_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (lam : ℂ) :
    lam ∈ ContinuousLinearMap.pointSpectrum ℂ T ↔ ∃ x : E, x ≠ 0 ∧ T x = lam • x := by
  rw [ContinuousLinearMap.mem_pointSpectrum_iff, Submodule.ne_bot_iff]
  refine ⟨fun ⟨x, hx, hx0⟩ ↦ ⟨x, hx0, ?_⟩, fun ⟨x, hx0, hx⟩ ↦ ⟨x, ?_, hx0⟩⟩ <;>
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
      one_apply_eq_self, sub_eq_zero] using hx
private lemma exists_prod_norm_bounds_exp {a : ℕ → ℝ} {χ : ℝ} {lam : ℂ} (m₀ : ℕ)
    (ha_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 χ)) (hlam : lam ≠ 0)
    (havoid : ∀ j ≥ m₀, (a j : ℂ) ≠ lam) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ S : Finset ℕ, (∀ j ∈ S, m₀ ≤ j) →
        c₁ * Real.exp (-(lam⁻¹).re * ∑ j ∈ S, a j) ≤ ∏ j ∈ S, ‖1 - (a j : ℂ) / lam‖ ∧
        ∏ j ∈ S, ‖1 - (a j : ℂ) / lam‖ ≤ c₂ * Real.exp (-(lam⁻¹).re * ∑ j ∈ S, a j) := by
  let α : ℝ := (lam⁻¹).re; let u : ℕ → ℝ := fun j ↦ -2 * α * a j + ‖lam‖⁻¹ ^ 2 * (a j) ^ 2
  let err : ℕ → ℝ := fun j ↦ if j < m₀ then 0 else Real.log ‖1 - (a j : ℂ) / lam‖ + α * a j
  have ha2_sum : Summable fun k ↦ (a k) ^ 2 := by
    obtain ⟨B, hB⟩ := (memLInftySeq_def _).mp
      (MemConvergentSeq.memLInftySeq ((memConvergentSeq_def _).mpr ⟨χ, ha_lim⟩))
    have hinv2 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hinv2.mul_left (B ^ 2))
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hp := abs_le.mp (by simpa only [Real.norm_eq_abs] using hB ⟨k, rfl⟩)
    rw [show (a k) ^ 2 = (((k : ℝ) + 1) * a k) ^ 2 / ((k : ℝ) + 1) ^ 2 by field_simp [hk.ne'],
      mul_one_div]; exact div_le_div_of_nonneg_right (sq_le_sq' hp.1 hp.2) (by positivity)
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_zero_of_mul_tendsto ha_lim
  have hu0 : Tendsto u atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      (ha0.const_mul (-2 * α)).add ((ha0.pow 2).const_mul (‖lam‖⁻¹ ^ 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ha0.eventually (Metric.ball_mem_nhds 0 one_pos)).and
    (hu0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))))
  let J : ℕ := max m₀ N; let K : ℝ := (2 * |α| + ‖lam‖⁻¹ ^ 2) ^ 2 + (1 / 2 : ℝ) * ‖lam‖⁻¹ ^ 2
  have herr_le : ∀ j ≥ J, |err j| ≤ K * (a j) ^ 2 := fun j hj ↦ by
    have hjm : ¬ j < m₀ := not_lt.mpr (le_trans (le_max_left m₀ N) hj)
    obtain ⟨ha_lt, hu_lt⟩ := hN j (le_trans (le_max_right m₀ N) hj)
    have ha_bd := abs_lt.mp (by simpa [Real.dist_eq, sub_zero] using ha_lt : |a j| < 1)
    have hu_bd := abs_lt.mp (by simpa [Real.dist_eq, sub_zero] using hu_lt : |u j| < 1 / 2)
    have hsq : ‖1 - (a j : ℂ) / lam‖ ^ 2 = 1 + u j := by
      rw [div_eq_mul_inv, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
        Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, norm_inv]
      have hre : ((1 : ℂ) * starRingEnd ℂ ((a j : ℂ) * lam⁻¹)).re = a j * α := by simp [α]
      dsimp only [u]; rw [hre]; ring
    have hlog : Real.log ‖1 - (a j : ℂ) / lam‖ = (1 / 2 : ℝ) * Real.log (1 + u j) := by
      rw [← hsq, Real.log_pow]; push_cast; ring
    have hlo := sub_two_sq_le_log_one_add (by linarith [hu_bd.1] : -1 / 2 ≤ u j)
    have hhi : Real.log (1 + u j) ≤ u j := by
      linarith [Real.log_le_sub_one_of_pos (by linarith [hu_bd.1] : 0 < 1 + u j)]
    have hu2 : (u j) ^ 2 ≤ (2 * |α| + ‖lam‖⁻¹ ^ 2) ^ 2 * (a j) ^ 2 := by
      rw [show (u j) ^ 2 = (-2 * α + ‖lam‖⁻¹ ^ 2 * a j) ^ 2 * (a j) ^ 2 by dsimp [u]; ring]
      exact mul_le_mul_of_nonneg_right (sq_le_sq'
        (by nlinarith [abs_le.mp (le_refl |α|), sq_nonneg ‖lam‖⁻¹, ha_bd.1, ha_bd.2])
        (by nlinarith [abs_le.mp (le_refl |α|), sq_nonneg ‖lam‖⁻¹, ha_bd.1, ha_bd.2])) (sq_nonneg _)
    dsimp only [err, K]; rw [ite_eq_right_iff.mpr fun h ↦ (hjm h).elim, hlog]
    exact abs_le.mpr ⟨by dsimp [u] at hlo ⊢; nlinarith [sq_nonneg ‖lam‖⁻¹, sq_nonneg (a j)],
      by dsimp [u] at hhi ⊢; nlinarith [sq_nonneg (u j)]⟩
  have herr_sum : Summable fun j ↦ |err j| := (summable_nat_add_iff J).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ herr_le (j + J) (Nat.le_add_left J j))
      ((summable_nat_add_iff J).mpr (ha2_sum.mul_left K))
  let M : ℝ := ∑' j, |err j|
  refine ⟨Real.exp (-M), Real.exp M, Real.exp_pos _, Real.exp_pos _, fun S hS ↦ ?_⟩
  have hprod_eq : ∏ j ∈ S, ‖1 - (a j : ℂ) / lam‖ =
      Real.exp (∑ j ∈ S, err j) * Real.exp (-α * ∑ j ∈ S, a j) := by
    rw [← Real.exp_add, show ∏ j ∈ S, ‖1 - (a j : ℂ) / lam‖ =
        Real.exp (∑ j ∈ S, Real.log ‖1 - (a j : ℂ) / lam‖) by
      rw [Real.exp_sum]; exact Finset.prod_congr rfl fun j hj ↦
        (Real.exp_log (norm_one_sub_div_pos hlam (havoid j (hS j hj)))).symm]
    congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [err]; rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (hS j hj) h).elim]; ring
  have hsum_abs := (Finset.abs_sum_le_sum_abs _ S).trans
    (herr_sum.sum_le_tsum S fun _ _ ↦ abs_nonneg _)
  rw [hprod_eq]; exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp hsum_abs).1)
    (Real.exp_pos _).le, mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp hsum_abs).2)
      (Real.exp_pos _).le⟩
private lemma mem_pointSpectrum_precomp_iff_prod_summable {a s : ℕ → ℝ} {lam : ℂ}
    (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) (hlam : lam ≠ 0) :
    lam ∈ ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) ↔
      Summable fun n : ℕ ↦ (s n)⁻¹ * ∏ j ∈ Finset.range n, ‖1 - (a j : ℂ) / lam‖ := by
  refine ⟨fun hmem ↦ ?_, fun hsum ↦ ?_⟩
  · obtain ⟨φ, hφ0, hφ_ker⟩ := (mem_pointSpectrum_clm_iff _ lam).mp hmem
    have hcoord : ∀ n : ℕ, ‖φ (WeightedC0.single n (1 : ℂ))‖ =
        ‖φ (WeightedC0.single 0 (1 : ℂ))‖ *
          ∏ j ∈ Finset.range n, ‖1 - (a j : ℂ) / lam‖ := fun n ↦ by
      suffices φ (WeightedC0.single n (1 : ℂ)) = φ (WeightedC0.single 0 (1 : ℂ)) *
          ∏ j ∈ Finset.range n, (1 - (a j : ℂ) / lam) by rw [this, norm_mul, norm_prod]
      induction n with
      | zero => simp
      | succ m ih =>
        have hstep : lam * φ (WeightedC0.single (m + 1) (1 : ℂ)) =
            lam * (φ (WeightedC0.single m (1 : ℂ)) * (1 - (a m : ℂ) / lam)) := by
          linear_combination precomp_rhalyOp_recurrence hs hA hφ_ker m -
            (by field_simp [hlam] : lam * (φ (WeightedC0.single m (1 : ℂ)) * (1 - (a m : ℂ) / lam))
              = lam * φ (WeightedC0.single m (1 : ℂ)) - (a m : ℂ) * φ (WeightedC0.single m (1 : ℂ)))
        rw [mul_left_cancel₀ hlam hstep, ih, Finset.prod_range_succ, mul_assoc]
    have hu₀ : 0 < ‖φ (WeightedC0.single 0 (1 : ℂ))‖ := norm_pos_iff.mpr fun h0 ↦
      hφ0 <| strongDual_ext_single hs fun n ↦ by
        have := hcoord n; rw [h0, norm_zero, zero_mul, norm_eq_zero] at this; simp [this]
    exact (((WeightedC0.summable_inv_mul_norm_apply_single_one φ).mul_left
      ‖φ (WeightedC0.single 0 (1 : ℂ))‖⁻¹).congr fun n ↦ by rw [hcoord n]; field_simp [hu₀.ne'])
  · let x : ℕ → ℂ := fun n ↦ ∏ j ∈ Finset.range n, (1 - (a j : ℂ) / lam)
    have hx_sum : Summable fun n ↦ (s n)⁻¹ * ‖x n‖ := hsum.congr fun n ↦ by simp [x, norm_prod]
    obtain ⟨S, hS⟩ := (memLInftySeq_def s).mp hs_bdd
    have hx_lim : Tendsto x atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
        have hsn : s n ≤ S := by simpa only [Real.norm_of_nonneg (hs n).le] using hS ⟨n, rfl⟩
        exact (by rw [← mul_assoc, mul_inv_cancel₀ (hs n).ne', one_mul] :
          ‖x n‖ = s n * ((s n)⁻¹ * ‖x n‖)).le.trans (mul_le_mul_of_nonneg_right hsn
            (mul_nonneg (inv_nonneg.mpr (hs n).le) (norm_nonneg _))))
        (by simpa only [mul_zero] using hx_sum.tendsto_atTop_zero.const_mul S)
    have hrec : ∀ k : ℕ, (a k : ℂ) * x k = lam * (x k - x (k + 1)) := fun k ↦ by
      dsimp only [x]; rw [Finset.prod_range_succ]; field_simp [hlam]; ring
    obtain ⟨hact, hφ0⟩ := rhalyTransposeAction_eq_of_recurrence hs hA hx_sum hx_lim hrec
    exact (mem_pointSpectrum_clm_iff _ lam).mpr
      ⟨_, fun h0 ↦ by rw [h0, zero_apply] at hφ0; simp [x] at hφ0, hact⟩
private lemma sum_range_tele_bounds {f F : ℕ → ℝ} (hf0 : f 0 ≤ 1) (hF : Monotone F)
    (hlo : ∀ j, F (j + 1) - F j ≤ f j) (hhi : ∀ j, f (j + 1) ≤ F (j + 1) - F j) (n : ℕ) :
    F n - F 0 ≤ ∑ j ∈ Finset.range n, f j ∧ ∑ j ∈ Finset.range n, f j ≤ F n - F 0 + 1 := by
  refine ⟨(Finset.sum_range_sub F n).symm.le.trans (Finset.sum_le_sum fun j _ ↦ hlo j), ?_⟩
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ']
    linarith [(Finset.sum_le_sum fun j _ ↦ hhi j).trans (Finset.sum_range_sub F m).le,
      hF (Nat.le_succ m)]
private lemma sum_range_inv_succ_bounds (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ∧
      ∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹ ≤ Real.log ((n : ℝ) + 1) + 1 := by
  simpa only [Nat.cast_zero, zero_add, Real.log_one, sub_zero] using
    sum_range_tele_bounds (f := fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹)
      (F := fun j : ℕ ↦ Real.log ((j : ℝ) + 1)) (by norm_num)
      (fun a b h ↦ Real.log_le_log (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr h]))
      (fun j ↦ by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
          log_sub_le_inv (by positivity : 0 < (j : ℝ) + 1))
      (fun j ↦ by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using
          inv_add_one_le_log_sub (by positivity : 0 < (j : ℝ) + 1)) n
private lemma sum_range_inv_add_mul_log_bounds {c : ℝ} (hc : 3 ≤ c) (n : ℕ) :
    Real.log (Real.log ((n : ℝ) + c)) - Real.log (Real.log c) ≤
      ∑ j ∈ Finset.range n, (((j : ℝ) + c) * Real.log ((j : ℝ) + c))⁻¹ ∧
    ∑ j ∈ Finset.range n, (((j : ℝ) + c) * Real.log ((j : ℝ) + c))⁻¹ ≤
      Real.log (Real.log ((n : ℝ) + c)) - Real.log (Real.log c) + 1 := by
  have hlog : ∀ m : ℕ, 1 < Real.log ((m : ℝ) + c) := one_lt_log_add hc
  have h0 : ((((0 : ℕ) : ℝ) + c) * Real.log (((0 : ℕ) : ℝ) + c))⁻¹ ≤ 1 := by
    have := hlog 0; simp only [Nat.cast_zero, zero_add] at this ⊢
    exact inv_le_one_of_one_le₀ (by nlinarith)
  simpa only [Nat.cast_zero, zero_add] using sum_range_tele_bounds
    (f := fun j : ℕ ↦ (((j : ℝ) + c) * Real.log ((j : ℝ) + c))⁻¹)
    (F := fun j : ℕ ↦ Real.log (Real.log ((j : ℝ) + c))) h0
    (fun a b h ↦ Real.log_le_log (zero_lt_one.trans (hlog a)) (Real.log_le_log
      (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by linarith [Nat.cast_le (α := ℝ).mpr h])))
    (fun j ↦ by
      rw [show ((j + 1 : ℕ) : ℝ) + c = (j : ℝ) + c + 1 by push_cast; ring]
      exact log_log_succ_sub_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hlog j))
    (fun j ↦ by
      have hcast : ((j + 1 : ℕ) : ℝ) + c = (j : ℝ) + c + 1 := by push_cast; ring
      have hl0 : 0 < Real.log ((j : ℝ) + c) := zero_lt_one.trans (hlog j)
      have hl1 : 0 < Real.log ((j : ℝ) + c + 1) := hcast ▸ zero_lt_one.trans (hlog (j + 1))
      rw [hcast, mul_inv, ← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right (inv_add_one_le_log_sub
        (by linarith [Nat.cast_nonneg (α := ℝ) j])) hl1.le).trans (div_le_log_sub hl0 hl1)) n
private lemma sum_range_inv_succ_mul_log_three_lower (n : ℕ) :
    Real.log (Real.log ((n : ℝ) + 3)) - Real.log (Real.log 3) ≤
      ∑ j ∈ Finset.range n, (((j : ℝ) + 1) * Real.log ((j : ℝ) + 3))⁻¹ :=
  (sum_range_inv_add_mul_log_bounds (c := 3) le_rfl n).1.trans <| Finset.sum_le_sum fun j _ ↦ by
    have hlj : 0 < Real.log ((j : ℝ) + 3) := zero_lt_one.trans (one_lt_log_add le_rfl j)
    exact inv_anti₀ (mul_pos (by positivity) hlj) (mul_le_mul_of_nonneg_right (by linarith) hlj.le)

private lemma strictAnti_logPerturbSeq : StrictAnti logPerturbSeq := fun m n hmn ↦ by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlt : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hlogm : 0 < Real.log ((m : ℝ) + 3) := zero_lt_one.trans (one_lt_log_add le_rfl m)
  rw [logPerturbSeq_apply, logPerturbSeq_apply]
  exact add_lt_add (inv_strictAnti₀ hm1 (by linarith)) (inv_strictAnti₀ (mul_pos hm1 hlogm)
    (mul_lt_mul (by linarith) (Real.log_lt_log (by positivity) (by linarith)).le
      hlogm (by positivity)))
private lemma logPerturbSeq_two_lt_one : logPerturbSeq 2 < 1 := by
  have hlog5 : 1 < Real.log ((2 : ℝ) + 3) := one_lt_log_add le_rfl 2
  rw [logPerturbSeq_apply]; linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3)
    (by linarith : (3 : ℝ) < ((2 : ℝ) + 1) * Real.log ((2 : ℝ) + 3))]

/-- Counterexample on genuine `WeightedC0 s hs ℂ` showing that without bounded partial sums of
`a_k - χ / (k + 1)`, `pointSpectrum ℂ (rhalyOp s s hs hs hA)` need not equal
`rhalyPointSpecSet a s 1`, even when `a > 0`, `(n + 1) a_n → 1`, and `s` is strictly positive,
antitone, and bounded. -/
theorem exists_pointSpectrum_counterexample_without_hpsum :
    ∃ (a s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
      (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
        (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) (lam : ℂ),
      (∀ n, 0 < a n) ∧ Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 1) ∧ Antitone s ∧
      MemLInftySeq s ∧
      lam ∈ rhalyPointSpecSet a s 1 \ ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) ∧
      ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) ≠ rhalyPointSpecSet a s 1 := by
  let α : ℝ := (logPerturbSeq 2)⁻¹; have ha2_pos : 0 < logPerturbSeq 2 := logPerturbSeq_pos 2
  have hα_gt1 : 1 < α := (one_lt_inv₀ ha2_pos).mpr logPerturbSeq_two_lt_one
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (1 - α) * (Real.log ((n : ℝ) + 3)) ^ (-α / 2)
  have hs : ∀ n, 0 < s n := fun n ↦ mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_log_add le_rfl n)) _)
  have hs_anti : Antitone s := fun m n hmn ↦ by
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans (one_lt_log_add le_rfl m))
        (Real.log_le_log (by positivity) (by linarith)) (by linarith))
      (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_log_add le_rfl n)) _).le
      (Real.rpow_pos_of_pos (by positivity) _).le
  have hs_bdd : MemLInftySeq s := memLInftySeq_of_antitone hs hs_anti
  have hA := rhaly_memMatrixClass_of_antitone tendsto_mul_logPerturbSeq hs hs_anti
  let lam : ℂ := (logPerturbSeq 2 : ℂ)
  have hlam0 : lam ≠ 0 := Complex.ofReal_ne_zero.mpr ha2_pos.ne'
  have hre : (lam⁻¹).re * 1 = α := by dsimp [lam, α]; rw [re_inv_ofReal_eq, mul_one]
  have hmem_A1 : lam ∈ rhalyPointSpecSet logPerturbSeq s 1 := by
    rw [mem_rhalyPointSpecSet_iff, mem_rhalyDiagSet_iff, hre]; refine ⟨⟨2, rfl⟩, ?_⟩
    have hlog_tend : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 3)) ^ (-α / 2)) atTop (𝓝 0) :=
      (show -α / 2 = -(α / 2) by ring) ▸
        (tendsto_rpow_neg_atTop (by linarith : 0 < α / 2)).comp (tendsto_log_natCast_add 3)
    refine (mul_zero (1 : ℝ) ▸ tendsto_mul_logPerturbSeq.mul hlog_tend).congr fun n ↦ ?_
    have hrpow : (n : ℝ) + 1 = ((n : ℝ) + 1) ^ (1 - α) * ((n : ℝ) + 1) ^ α := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    dsimp only [s]; (conv_lhs => rw [hrpow]); ring
  have hnot_ps : lam ∉ ContinuousLinearMap.pointSpectrum ℂ (rhalyOp s s hs hs hA) := by
    rw [mem_pointSpectrum_rhalyOp_iff_tailProd logPerturbSeq_pos hs hA]
    rintro ⟨m, hm_eq, -, htend⟩
    obtain rfl : m = 2 := strictAnti_logPerturbSeq.injective (Complex.ofReal_injective hm_eq)
    have havoid3 : ∀ j ≥ 3, (logPerturbSeq j : ℂ) ≠ lam := fun j _ heq ↦
      (strictAnti_logPerturbSeq (by omega : 2 < j)).ne (Complex.ofReal_injective heq)
    obtain ⟨_, c₂, _, hc₂, hbd⟩ :=
      exists_prod_norm_bounds_exp 3 tendsto_mul_logPerturbSeq hlam0 havoid3
    let P₀ : ℝ := ∑ j ∈ Finset.range 3, logPerturbSeq j
    let C : ℝ := c₂ * Real.exp (α * (P₀ + Real.log (Real.log 3)))
    have hC_pos : 0 < C := mul_pos hc₂ (Real.exp_pos _)
    have hlb : ∀ n : ℕ, 3 ≤ n → C⁻¹ ≤ s n * logPerturbSeq n /
        ∏ j ∈ Finset.Ico 3 (n + 1), ‖1 - (logPerturbSeq j : ℂ) / lam‖ := fun n hn3 ↦ by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlog3 : 1 < Real.log ((n : ℝ) + 3) := one_lt_log_add le_rfl n
      have hsum_lo : Real.log ((n : ℝ) + 1) + Real.log (Real.log ((n : ℝ) + 3)) -
          (P₀ + Real.log (Real.log 3)) ≤ ∑ j ∈ Finset.Ico 3 (n + 1), logPerturbSeq j := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
          fun j _ _ ↦ (logPerturbSeq_pos j).le
        have hsp : ∑ j ∈ Finset.range n, logPerturbSeq j = (∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹) +
            ∑ j ∈ Finset.range n, (((j : ℝ) + 1) * Real.log ((j : ℝ) + 3))⁻¹ := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ logPerturbSeq_apply j
        have hIco := Finset.sum_range_add_sum_Ico logPerturbSeq (by omega : 3 ≤ n + 1)
        dsimp only [P₀] at *; linarith [(sum_range_inv_succ_bounds n).1,
          sum_range_inv_succ_mul_log_three_lower n]
      have hb := (hbd (Finset.Ico 3 (n + 1)) fun j hj ↦ (Finset.mem_Ico.mp hj).1).2
      rw [show -(lam⁻¹).re = -α by linarith [hre]] at hb
      have hexp_le : Real.exp (-α * ∑ j ∈ Finset.Ico 3 (n + 1), logPerturbSeq j) ≤
          Real.exp (α * (P₀ + Real.log (Real.log 3))) * ((n : ℝ) + 1) ^ (-α) *
            (Real.log ((n : ℝ) + 3)) ^ (-α) := by
        rw [← exp_mul_log hn1, ← exp_mul_log (by linarith), ← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonpos_left hsum_lo (by linarith : -α ≤ 0)])
      have hprod_hi : ∏ j ∈ Finset.Ico 3 (n + 1), ‖1 - (logPerturbSeq j : ℂ) / lam‖ ≤
          C * ((n : ℝ) + 1) ^ (-α) * (Real.log ((n : ℝ) + 3)) ^ (-α) :=
        hb.trans ((mul_le_mul_of_nonneg_left hexp_le hc₂.le).trans_eq (by dsimp [C]; ring))
      rw [le_div_iff₀ (Finset.prod_pos fun j hj ↦
        norm_one_sub_div_pos hlam0 (havoid3 j (Finset.mem_Ico.mp hj).1))]
      have han_ge : ((n : ℝ) + 1)⁻¹ ≤ logPerturbSeq n := by
        rw [logPerturbSeq_apply]; linarith [inv_pos.mpr (mul_pos hn1 (zero_lt_one.trans hlog3))]
      refine (mul_le_mul_of_nonneg_left hprod_hi (inv_nonneg.mpr hC_pos.le)).trans ?_
      rw [show C⁻¹ * (C * ((n : ℝ) + 1) ^ (-α) * (Real.log ((n : ℝ) + 3)) ^ (-α)) =
        ((n : ℝ) + 1) ^ (-α) * (Real.log ((n : ℝ) + 3)) ^ (-α) by field_simp [hC_pos.ne']]
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog3.le
        (by linarith : -α ≤ -α / 2)) (Real.rpow_pos_of_pos hn1 _).le).trans ?_
      rw [show ((n : ℝ) + 1) ^ (-α) * (Real.log ((n : ℝ) + 3)) ^ (-α / 2) = s n * ((n : ℝ) + 1)⁻¹ by
        rw [show ((n : ℝ) + 1) ^ (-α) = ((n : ℝ) + 1) ^ (1 - α) * ((n : ℝ) + 1)⁻¹ by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn1, show 1 - α + -1 = -α by ring]]
        dsimp [s]; ring]
      exact mul_le_mul_of_nonneg_left han_ge (hs n).le
    linarith [ge_of_tendsto htend ((eventually_ge_atTop 3).mono hlb), inv_pos.mpr hC_pos]
  exact ⟨logPerturbSeq, s, hs, hA, lam, logPerturbSeq_pos, tendsto_mul_logPerturbSeq, hs_anti,
    hs_bdd, ⟨hmem_A1, hnot_ps⟩, fun heq ↦ hnot_ps (heq ▸ hmem_A1)⟩

private noncomputable def qI : ℂ := (1 / 4 : ℂ) + Complex.I / 4
private lemma notMem_rhalyDiagSet_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (a : ℕ → ℝ) :
    z ∉ rhalyDiagSet a := by
  rw [mem_rhalyDiagSet_iff]; rintro ⟨n, hn⟩; exact hz (by simpa using congrArg Complex.im hn.symm)
private lemma qI_im_ne_zero : qI.im ≠ 0 := by simp [qI]
private lemma qI_ne_zero : qI ≠ 0 := fun h ↦ qI_im_ne_zero (by simp [h])
private lemma qI_notMem_rhalyDiagSet (a : ℕ → ℝ) : qI ∉ rhalyDiagSet a :=
  notMem_rhalyDiagSet_of_im_ne_zero qI_im_ne_zero a
private lemma qI_inv_re : (qI⁻¹).re = 2 := by
  rw [Complex.inv_re, show qI.re = 1 / 4 by simp [qI],
    show Complex.normSq qI = 1 / 8 by simp [qI, Complex.normSq_apply]; norm_num]; norm_num
private noncomputable def addLogSeq (β : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ + β * (((n : ℝ) + 1) * Real.log ((n : ℝ) + 3))⁻¹
private lemma tendsto_mul_addLogSeq (β : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * addLogSeq β n) atTop (𝓝 1) := by
  simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ)).add
    ((tendsto_inv_atTop_zero.comp (tendsto_log_natCast_add 3)).const_mul β)).congr fun n ↦ by
      dsimp [addLogSeq]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
private lemma mem_pointSpectrum_precomp_of_addLogSeq {a s : ℕ → ℝ} {β : ℝ} {lam : ℂ}
    (ha : ∀ n, a n = addLogSeq β n) (hs : ∀ n, 0 < s n) (hs_bdd : MemLInftySeq s)
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs)))
    (hβ : 0 < β) (him : lam.im ≠ 0) (hre : (lam⁻¹).re * β = 2)
    (hsw : ∀ n : ℕ, (s n)⁻¹ * (((n : ℝ) + 1) ^ (lam⁻¹).re)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ * uLog 3 n) :
    lam ∈ ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
        StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) := by
  have hlam0 : lam ≠ 0 := fun h ↦ him (by simp [h])
  have hnot_d := notMem_rhalyDiagSet_of_im_ne_zero him (addLogSeq β)
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := exists_prod_norm_bounds_exp 0 (tendsto_mul_addLogSeq β) hlam0
    fun j _ heq ↦ hnot_d ((mem_rhalyDiagSet_iff _ _).mpr ⟨j, heq⟩)
  have hre_pos : 0 < (lam⁻¹).re := by nlinarith
  let C : ℝ := c₂ * Real.exp (2 * Real.log (Real.log 3))
  have hC_pos : 0 < C := mul_pos hc₂ (Real.exp_pos _)
  refine (mem_pointSpectrum_precomp_iff_prod_summable hs hs_bdd hA hlam0).mpr <|
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (inv_nonneg.mpr (hs n).le)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)) (fun n ↦ ?_)
      ((summable_inv_succ_mul_uLog_cube (c := 3) le_rfl).mul_left C)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog3 : 0 < Real.log ((n : ℝ) + 3) := zero_lt_one.trans (one_lt_log_add le_rfl n)
  have hsum_a : Real.log ((n : ℝ) + 1) + β * (Real.log (Real.log ((n : ℝ) + 3)) -
      Real.log (Real.log 3)) ≤ ∑ j ∈ Finset.range n, addLogSeq β j := by
    rw [show ∑ j ∈ Finset.range n, addLogSeq β j = (∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹) +
      β * ∑ j ∈ Finset.range n, (((j : ℝ) + 1) * Real.log ((j : ℝ) + 3))⁻¹ by
      dsimp [addLogSeq]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]]
    linarith [(sum_range_inv_succ_bounds n).1,
      mul_le_mul_of_nonneg_left (sum_range_inv_succ_mul_log_three_lower n) hβ.le]
  have hid : -(lam⁻¹).re * (Real.log ((n : ℝ) + 1) + β * (Real.log (Real.log ((n : ℝ) + 3)) -
      Real.log (Real.log 3))) = 2 * Real.log (Real.log 3) + -(lam⁻¹).re * Real.log ((n : ℝ) + 1) +
      -2 * Real.log (Real.log ((n : ℝ) + 3)) := by
    linear_combination -(Real.log (Real.log ((n : ℝ) + 3)) - Real.log (Real.log 3)) * hre
  have hexp : Real.exp (-(lam⁻¹).re * ∑ j ∈ Finset.range n, addLogSeq β j) ≤
      Real.exp (2 * Real.log (Real.log 3)) *
        (((n : ℝ) + 1) ^ (lam⁻¹).re)⁻¹ * ((uLog 3 n) ^ 4)⁻¹ := by
    rw [uLog_pow_four le_rfl n, ← Real.rpow_two (Real.log ((n : ℝ) + 3)), ← Real.rpow_neg hn1.le,
      ← Real.rpow_neg hlog3.le, ← exp_mul_log hn1, ← exp_mul_log hlog3,
      ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonpos_left hsum_a (by linarith : -(lam⁻¹).re ≤ 0)])
  have hprod : ∏ j ∈ Finset.range n, ‖1 - (a j : ℂ) / lam‖ ≤
      C * (((n : ℝ) + 1) ^ (lam⁻¹).re)⁻¹ * ((uLog 3 n) ^ 4)⁻¹ := by
    simp_rw [ha]; exact ((hbd (Finset.range n) fun j _ ↦ Nat.zero_le j).2).trans
      ((mul_le_mul_of_nonneg_left hexp hc₂.le).trans_eq (by dsimp [C]; ring))
  refine (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (hs n).le)).trans ?_
  rw [show (s n)⁻¹ * (C * (((n : ℝ) + 1) ^ (lam⁻¹).re)⁻¹ * ((uLog 3 n) ^ 4)⁻¹) =
    C * ((s n)⁻¹ * (((n : ℝ) + 1) ^ (lam⁻¹).re)⁻¹) * ((uLog 3 n) ^ 4)⁻¹ by ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsw n) hC_pos.le)
    (inv_nonneg.mpr (pow_nonneg (uLog_pos le_rfl n).le 4))).trans_eq
    (by field_simp [hn1.ne', (uLog_pos le_rfl n).ne'])

/-- Counterexample on genuine `WeightedC0 s hs ℂ` showing that without bounded partial sums of
`a_k - χ / (k + 1)`, an off-diagonal scalar `lam ∉ closure (rhalyDiagSet a)` can fail
`∑_n (s_n (n + 1)^{Re(1/lam) χ})⁻¹ < ∞` while lying in `pointSpectrum (R_a^*)` and
`residualSpectrum R_a`. -/
theorem exists_precomp_and_residual_counterexample_without_hpsum :
    ∃ (a s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
      (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
        (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) (lam : ℂ),
      (∀ n, 0 < a n) ∧ Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 1) ∧
      Antitone s ∧ MemLInftySeq s ∧ lam ∉ closure (rhalyDiagSet a) ∧
      (¬ Summable fun n : ℕ ↦ (s n * ((n : ℝ) + 1) ^ ((lam⁻¹).re * 1))⁻¹) ∧
      lam ∈ ContinuousLinearMap.pointSpectrum ℂ
          (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
            StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) \
        (rhalyDualPointSpecSet a s 1 ∪ rhalyDiagSet a) ∧
      lam ∈ ContinuousLinearMap.residualSpectrum ℂ (rhalyOp s s hs hs hA) \
        ((rhalyDualPointSpecSet a s 1 ∪ rhalyDiagSet a) \ rhalyPointSpecSet a s 1) := by
  let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹ * (uLog 3 n)⁻¹
  have hs : ∀ n, 0 < s n := fun n ↦ mul_pos (by positivity) (inv_pos.mpr (uLog_pos le_rfl n))
  have hs_anti : Antitone s := fun m n hmn ↦ by
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact mul_le_mul (inv_anti₀ (by positivity) (by linarith))
      (inv_anti₀ (uLog_pos le_rfl m)
        (Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (by linarith))))
      (inv_nonneg.mpr (uLog_pos le_rfl n).le) (by positivity)
  have hs_bdd : MemLInftySeq s := memLInftySeq_of_antitone hs hs_anti
  have hA := rhaly_memMatrixClass_of_antitone tendsto_mul_logPerturbSeq hs hs_anti
  have hnot_d := qI_notMem_rhalyDiagSet logPerturbSeq
  have hnot_sum : ¬ Summable fun n : ℕ ↦ (s n * ((n : ℝ) + 1) ^ ((qI⁻¹).re * 1))⁻¹ := by
    refine not_summable_of_inv_succ_le one_pos fun n ↦ ?_
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [qI_inv_re, mul_one, Real.rpow_two]; dsimp only [s]
    rw [show (((n : ℝ) + 1)⁻¹ * (uLog 3 n)⁻¹ * ((n : ℝ) + 1) ^ 2)⁻¹ = ((n : ℝ) + 1)⁻¹ * uLog 3 n by
      field_simp [hn1.ne', (uLog_pos le_rfl n).ne'], one_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_uLog le_rfl n)
  have hmem_pre := mem_pointSpectrum_precomp_of_addLogSeq (β := 1) (lam := qI)
    (fun n ↦ by simp [addLogSeq, logPerturbSeq_apply]) hs hs_bdd hA one_pos qI_im_ne_zero
    (by rw [qI_inv_re, mul_one]) fun n ↦ le_of_eq <| by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [qI_inv_re, Real.rpow_two]; dsimp [s]; field_simp [hn1.ne', (uLog_pos le_rfl n).ne']
  have hnot_cl : qI ∉ closure (rhalyDiagSet logPerturbSeq) := by
    rw [closure_rhalyDiagSet tendsto_mul_logPerturbSeq, Set.mem_insert_iff, not_or]
    exact ⟨qI_ne_zero, hnot_d⟩
  have hnot_union : qI ∉ rhalyDualPointSpecSet logPerturbSeq s 1 ∪ rhalyDiagSet logPerturbSeq := by
    rw [Set.mem_union, mem_rhalyDualPointSpecSet_iff, not_or]
    exact ⟨fun ⟨_, _, hs'⟩ ↦ hnot_sum hs', hnot_d⟩
  have hmem_res : qI ∈ ContinuousLinearMap.residualSpectrum ℂ (rhalyOp s s hs hs hA) :=
    (ContinuousLinearMap.mem_residualSpectrum_iff_mem_pointSpectrum_precomp _ qI).mpr
      ⟨fun hp ↦ hnot_d (pointSpectrum_rhalyOp_subset_rhalyDiagSet hs hA hp), hmem_pre⟩
  exact ⟨logPerturbSeq, s, hs, hA, qI, logPerturbSeq_pos, tendsto_mul_logPerturbSeq, hs_anti,
    hs_bdd, hnot_cl, hnot_sum, ⟨hmem_pre, hnot_union⟩, ⟨hmem_res, fun h ↦ hnot_union h.1⟩⟩

/-- Counterexample on unweighted `c_0` (`s ≡ 1`) showing that without bounded partial sums of
`a_k - χ / (k + 1)`, `pointSpectrum ℂ (precomp ℂ R_a)` is not contained in
`{z : ℂ | ‖z - 1 / 2‖ < 1 / 2} ∪ rhalyDiagSet a`. -/
theorem exists_openDisk_counterexample_without_hpsum :
    ∃ (a s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
      (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
        (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) (lam : ℂ),
      (∀ n, 0 < a n) ∧ Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 1) ∧ (∀ n, s n = 1) ∧
      Antitone s ∧ MemLInftySeq s ∧
      lam ∈ ContinuousLinearMap.pointSpectrum ℂ
          (ContinuousLinearMap.precomp ℂ (rhalyOp s s hs hs hA) :
            StrongDual ℂ (WeightedC0 s hs ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s hs ℂ)) \
        ({z : ℂ | ‖z - (1 / 2 : ℂ)‖ < 1 / 2} ∪ rhalyDiagSet a) := by
  let a : ℕ → ℝ := addLogSeq 2; let s : ℕ → ℝ := fun _ ↦ 1
  have hs : ∀ n, 0 < s n := fun _ ↦ zero_lt_one
  have hs_bdd : MemLInftySeq s := memLInftySeq_of_antitone hs antitone_const
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by
    have := zero_lt_one.trans (one_lt_log_add le_rfl n); dsimp [a, addLogSeq]; positivity
  have hA := rhaly_memMatrixClass_of_antitone (tendsto_mul_addLogSeq 2) hs antitone_const
  let lam : ℂ := (1 / 2 : ℂ) + Complex.I / 2
  have hlam_re : (lam⁻¹).re = 1 := by
    rw [Complex.inv_re, show lam.re = 1 / 2 by simp [lam],
      show Complex.normSq lam = 1 / 2 by simp [lam, Complex.normSq_apply]; norm_num]; norm_num
  have hmem_pre := mem_pointSpectrum_precomp_of_addLogSeq (β := 2) (lam := lam) (fun _ ↦ rfl)
    hs hs_bdd hA (by norm_num) (by simp [lam]) (by rw [hlam_re, one_mul]) fun n ↦ by
      rw [hlam_re, Real.rpow_one]; dsimp [s]; rw [inv_one, one_mul]
      exact le_mul_of_one_le_right (by positivity) (one_le_uLog le_rfl n)
  have hnot_open : lam ∉ {z : ℂ | ‖z - (1 / 2 : ℂ)‖ < 1 / 2} ∪ rhalyDiagSet a := by
    rw [Set.mem_union, Set.mem_ofPred_eq, not_or]
    refine ⟨not_lt_of_ge ?_, notMem_rhalyDiagSet_of_im_ne_zero (by simp [lam]) a⟩
    dsimp [lam]; rw [add_sub_cancel_left, norm_div, Complex.norm_I, RCLike.norm_ofNat]
  exact ⟨a, s, hs, hA, lam, ha_pos, tendsto_mul_addLogSeq 2, fun _ ↦ rfl, antitone_const, hs_bdd,
    ⟨hmem_pre, hnot_open⟩⟩

private noncomputable def a₄ (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ - (((n : ℝ) + 9) * Real.log ((n : ℝ) + 9))⁻¹
private lemma half_inv_le_a₄ (n : ℕ) : (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ ≤ a₄ n := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : 2 * ((n : ℝ) + 1) ≤ ((n : ℝ) + 9) * Real.log ((n : ℝ) + 9) := by
    nlinarith [two_lt_log_nine n, Nat.cast_nonneg (α := ℝ) n]
  have hinv := inv_anti₀ (by positivity) hle
  rw [show (2 * ((n : ℝ) + 1))⁻¹ = (1 / 2 : ℝ) * ((n : ℝ) + 1)⁻¹ by field_simp [hn1.ne']] at hinv
  rw [a₄]; linarith
private lemma a₄_pos (n : ℕ) : 0 < a₄ n := lt_of_lt_of_le (by positivity) (half_inv_le_a₄ n)
private lemma a₄_le_one (n : ℕ) : a₄ n ≤ 1 := by
  rw [a₄]; linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    (1 : ℝ) ≤ (n : ℝ) + 1), inv_nonneg.mpr (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 9)
      (lt_trans (by norm_num) (two_lt_log_nine n)).le)]
private lemma tendsto_mul_a₄ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a₄ n) atTop (𝓝 1) := by
  have hsq : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) + 1) * (((n : ℝ) + 9) * Real.log ((n : ℝ) + 9))⁻¹) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ mul_nonneg (by positivity) (inv_nonneg.mpr
        (mul_nonneg (by positivity) (lt_trans (by norm_num) (two_lt_log_nine n)).le)))
      (fun n ↦ by
        rw [mul_inv, ← mul_assoc]
        exact mul_le_of_le_one_left
          (inv_nonneg.mpr (lt_trans (by norm_num) (two_lt_log_nine n)).le)
          ((div_le_one (by positivity)).mpr (by linarith)))
      (tendsto_inv_atTop_zero.comp (tendsto_log_natCast_add 9))
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hsq).congr fun n ↦ by
    rw [a₄, mul_sub, mul_inv_cancel₀ (by positivity)]
private noncomputable def s₄ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹ * (uLog 9 n) ^ 3
private lemma s₄_pos (n : ℕ) : 0 < s₄ n :=
  mul_pos (by positivity) (pow_pos (uLog_pos (by norm_num) n) 3)
private lemma antitone_s₄ : Antitone s₄ := antitone_nat_of_succ_le fun n ↦ by
  rw [← Real.log_le_log_iff (s₄_pos (n + 1)) (s₄_pos n)]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog9 : 2 < Real.log ((n : ℝ) + 9) := two_lt_log_nine n
  have hfn : ∀ k : ℕ, Real.log (s₄ k) =
      -Real.log ((k : ℝ) + 1) + (3 / 2 : ℝ) * Real.log (Real.log ((k : ℝ) + 9)) := fun k ↦ by
    have hk : 0 < Real.log ((k : ℝ) + 9) := lt_trans (by norm_num) (two_lt_log_nine k)
    rw [s₄, uLog, Real.log_mul (by positivity) (pow_pos (Real.sqrt_pos.mpr hk) 3).ne',
      Real.log_inv, Real.log_pow, Real.log_sqrt hk.le]; push_cast; ring
  rw [hfn (n + 1), hfn n, show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℝ) + 9 = (n : ℝ) + 10 by push_cast; ring]
  have h0 : Real.log (Real.log ((n : ℝ) + 10)) - Real.log (Real.log ((n : ℝ) + 9)) ≤
      (((n : ℝ) + 9) * Real.log ((n : ℝ) + 9))⁻¹ := by
    simpa [show (n : ℝ) + 9 + 1 = (n : ℝ) + 10 by ring] using
      log_log_succ_sub_le (by positivity : 0 < (n : ℝ) + 9) (lt_trans one_lt_two hlog9)
  have hstep : Real.log (Real.log ((n : ℝ) + 10)) - Real.log (Real.log ((n : ℝ) + 9)) ≤
      (1 / 2 : ℝ) * ((n : ℝ) + 9)⁻¹ := h0.trans (by
    rw [mul_comm (1 / 2 : ℝ), one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlog9.le (by positivity)))
  have hrhs : ((n : ℝ) + 2)⁻¹ ≤ Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1) := by
    simpa [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] using inv_add_one_le_log_sub hn1
  linarith [inv_anti₀ hn2 (by linarith : (n : ℝ) + 2 ≤ (n : ℝ) + 9), inv_nonneg.mpr hn2.le]
private lemma a₄_prod_bounds : ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧ ∀ n : ℕ,
    d₁ * (s₄ n * ((n : ℝ) + 1)⁻¹) ≤ ∏ j ∈ Finset.range n, ‖1 - (a₄ j : ℂ) / qI‖ ∧
    ∏ j ∈ Finset.range n, ‖1 - (a₄ j : ℂ) / qI‖ ≤ d₂ * (s₄ n * ((n : ℝ) + 1)⁻¹ * uLog 9 n) := by
  have hnot_d := qI_notMem_rhalyDiagSet a₄
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := exists_prod_norm_bounds_exp 0 tendsto_mul_a₄ qI_ne_zero
    fun j _ heq ↦ hnot_d ((mem_rhalyDiagSet_iff _ _).mpr ⟨j, heq⟩)
  refine ⟨c₁ * Real.exp (-2 * (1 + Real.log (Real.log 9))),
    c₂ * Real.exp (2 * (1 - Real.log (Real.log 9))),
    mul_pos hc₁ (Real.exp_pos _), mul_pos hc₂ (Real.exp_pos _), fun n ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog9 : 0 < Real.log ((n : ℝ) + 9) := lt_trans (by norm_num) (two_lt_log_nine n)
  have hsplit : ∑ j ∈ Finset.range n, a₄ j = (∑ j ∈ Finset.range n, ((j : ℝ) + 1)⁻¹) -
      ∑ j ∈ Finset.range n, (((j : ℝ) + 9) * Real.log ((j : ℝ) + 9))⁻¹ := Finset.sum_sub_distrib _ _
  obtain ⟨hH_lo, hH_hi⟩ := sum_range_inv_succ_bounds n
  obtain ⟨hG_lo, hG_hi⟩ := sum_range_inv_add_mul_log_bounds (c := 9) (by norm_num) n
  obtain ⟨hb_lo, hb_hi⟩ := hbd (Finset.range n) fun j _ ↦ Nat.zero_le j
  rw [qI_inv_re] at hb_lo hb_hi
  have hrw : s₄ n * ((n : ℝ) + 1)⁻¹ * uLog 9 n =
      Real.exp (-2 * Real.log ((n : ℝ) + 1) + 2 * Real.log (Real.log ((n : ℝ) + 9))) := by
    rw [show s₄ n * ((n : ℝ) + 1)⁻¹ * uLog 9 n = (((n : ℝ) + 1) ^ 2)⁻¹ * (uLog 9 n) ^ 4 by
      rw [s₄]; field_simp [hn1.ne'], uLog_pow_four (by norm_num) n, Real.exp_add,
      exp_mul_log hn1, exp_mul_log hlog9, Real.rpow_neg hn1.le, Real.rpow_two, Real.rpow_two]
  refine ⟨?_, ?_⟩
  · have hexp_lo : Real.exp (-2 * (1 + Real.log (Real.log 9))) *
        (s₄ n * ((n : ℝ) + 1)⁻¹ * uLog 9 n) ≤ Real.exp (-2 * ∑ j ∈ Finset.range n, a₄ j) := by
      rw [hrw, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by rw [hsplit]; linarith)
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
      (mul_nonneg (s₄_pos n).le (inv_nonneg.mpr hn1.le)) (one_le_uLog (by norm_num) n))
      (mul_nonneg hc₁.le (Real.exp_pos _).le)).trans
      ((mul_assoc c₁ _ _).le.trans ((mul_le_mul_of_nonneg_left hexp_lo hc₁.le).trans hb_lo))
  · have hexp_hi : Real.exp (-2 * ∑ j ∈ Finset.range n, a₄ j) ≤
        Real.exp (2 * (1 - Real.log (Real.log 9))) * (s₄ n * ((n : ℝ) + 1)⁻¹ * uLog 9 n) := by
      rw [hrw, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by rw [hsplit]; linarith)
    exact hb_hi.trans ((mul_le_mul_of_nonneg_left hexp_hi hc₂.le).trans_eq (by ring))
private lemma qI_mem_spectrum_a₄
    (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a₄ n : ℂ))
      (Set.range (weightedC0ToSeqLM ℂ s₄_pos)) (Set.range (weightedC0ToSeqLM ℂ s₄_pos))) :
    qI ∈ spectrum ℂ (rhalyOp s₄ s₄ s₄_pos s₄_pos hA) := by
  by_contra hnot_spec; have hnot_d := qI_notMem_rhalyDiagSet a₄
  have havoid : ∀ j : ℕ, (a₄ j : ℂ) ≠ qI := fun j h ↦ hnot_d ((mem_rhalyDiagSet_iff _ _).mpr ⟨j, h⟩)
  obtain ⟨M, _, hM⟩ :=
    exists_resolvent_row_bound_of_notMem_spectrum s₄_pos hA qI_ne_zero havoid hnot_spec
  obtain ⟨d₁, d₂, hd₁, hd₂, hP_bd⟩ := a₄_prod_bounds
  let ac : ℕ → ℂ := fun m ↦ (a₄ m : ℂ)
  let P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.range n, ‖1 - ac j / qI‖
  let B : ℝ := d₂ * (1 + ‖qI‖⁻¹); have hB_pos : 0 < B := mul_pos hd₂ (by positivity)
  have hlam2 : 0 < ‖qI‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr qI_ne_zero)
  let K₀ : ℝ := d₁ / (2 * ‖qI‖ ^ 2 * B); have hK₀ : 0 < K₀ := div_pos hd₁ (by positivity)
  have hrow_lb : ∀ n : ℕ, 3 ≤ n → (K₀ / 2) * uLog 9 n ≤
      s₄ n * ∑ k ∈ Finset.range (n + 1), ‖rhalyResolventMatrix ac qI n k‖ / s₄ k := fun n hn3 ↦ by
    have hun_pos : 0 < uLog 9 n := uLog_pos (by norm_num) n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfn_le : ‖1 - ac n / qI‖ ≤ 1 + ‖qI‖⁻¹ := (norm_sub_le _ _).trans <| by
      dsimp [ac]; rw [norm_one, norm_div, Complex.norm_real, Real.norm_of_nonneg (a₄_pos n).le,
        div_eq_mul_inv]; nlinarith [a₄_le_one n, inv_nonneg.mpr (norm_nonneg qI)]
    have hPn1 : P (n + 1) ≤ B * (s₄ n * ((n : ℝ) + 1)⁻¹ * uLog 9 n) := by
      rw [show P (n + 1) = P n * ‖1 - ac n / qI‖ from Finset.prod_range_succ _ n]
      exact (mul_le_mul (hP_bd n).2 hfn_le (norm_nonneg _)
        (mul_nonneg hd₂.le (mul_nonneg (mul_nonneg (s₄_pos n).le (by positivity))
          hun_pos.le))).trans_eq (by dsimp [B]; ring)
    have hterm_lb : ∀ k ∈ Finset.range n, K₀ * (uLog 9 n)⁻¹ * ((k : ℝ) + 1)⁻¹ ≤
        s₄ n * (‖rhalyResolventMatrix ac qI n k‖ / s₄ k) := fun k hk ↦ by
      have hkn : k < n := Finset.mem_range.mp hk; have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      let Q : ℝ := ∏ j ∈ Finset.Icc k n, ‖1 - ac j / qI‖
      have hQ_pos : 0 < Q := Finset.prod_pos fun j _ ↦ norm_one_sub_div_pos qI_ne_zero (havoid j)
      have hsplit : P k * Q = P (n + 1) := by
        dsimp only [P, Q]; rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          ← Finset.prod_Ico_consecutive _ (Nat.zero_le k) (by omega : k ≤ n + 1)]; congr 2
      have hnorm_ac : ‖ac n‖ = a₄ n := by
        dsimp [ac]; rw [Complex.norm_real, Real.norm_of_nonneg (a₄_pos n).le]
      rw [rhalyResolventMatrix_apply_lt ac qI hkn, norm_div, norm_neg, hnorm_ac, norm_mul,
        norm_pow, norm_prod]
      have hmain : d₁ * (s₄ k * ((k : ℝ) + 1)⁻¹) * Q ≤ 2 * B * s₄ n * a₄ n * uLog 9 n :=
        (mul_le_mul_of_nonneg_right (hP_bd k).1 hQ_pos.le).trans <| hsplit.le.trans <| hPn1.trans <|
          (by rw [show B * (s₄ n * ((n : ℝ) + 1)⁻¹ * uLog 9 n) =
                B * s₄ n * uLog 9 n * ((n : ℝ) + 1)⁻¹ by ring]
              have ha4_bd : ((n : ℝ) + 1)⁻¹ ≤ 2 * a₄ n := by linarith [half_inv_le_a₄ n]
              exact (mul_le_mul_of_nonneg_left ha4_bd
                (mul_nonneg (mul_nonneg hB_pos.le (s₄_pos n).le) hun_pos.le)).trans_eq (by ring))
      have hs4k : 0 < s₄ k := s₄_pos k
      have hpos : 0 < 2 * B * uLog 9 n * ‖qI‖ ^ 2 * Q * s₄ k := by positivity
      rw [show K₀ * (uLog 9 n)⁻¹ * ((k : ℝ) + 1)⁻¹ = (d₁ * (s₄ k * ((k : ℝ) + 1)⁻¹) * Q) /
            (2 * B * uLog 9 n * ‖qI‖ ^ 2 * Q * s₄ k) by
          dsimp [K₀]; field_simp [hun_pos.ne', hlam2.ne', hB_pos.ne', hQ_pos.ne',
            (s₄_pos k).ne', hk1.ne'],
        show s₄ n * (a₄ n / (‖qI‖ ^ 2 * Q) / s₄ k) = (2 * B * s₄ n * a₄ n * uLog 9 n) /
            (2 * B * uLog 9 n * ‖qI‖ ^ 2 * Q * s₄ k) by
          field_simp [hun_pos.ne', hlam2.ne', hB_pos.ne', hQ_pos.ne', (s₄_pos k).ne']]
      exact div_le_div_of_nonneg_right hmain hpos.le
    have hlog_cmp : (1 / 2 : ℝ) * Real.log ((n : ℝ) + 9) ≤ Real.log ((n : ℝ) + 1) := by
      have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hsq := Real.log_le_log (by positivity) (by nlinarith : (n : ℝ) + 9 ≤ ((n : ℝ) + 1) ^ 2)
      rw [Real.log_pow] at hsq; push_cast at hsq; linarith
    have hsum_lo : K₀ * (uLog 9 n)⁻¹ * Real.log ((n : ℝ) + 1) ≤
        s₄ n * ∑ k ∈ Finset.range n, ‖rhalyResolventMatrix ac qI n k‖ / s₄ k := by
      rw [Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (sum_range_inv_succ_bounds n).1
        (by positivity)).trans ((Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum hterm_lb))
    refine ((by rw [← uLog_sq (by norm_num)]; field_simp [hun_pos.ne'] :
        (K₀ / 2) * uLog 9 n = K₀ * (uLog 9 n)⁻¹ * ((1 / 2 : ℝ) * Real.log ((n : ℝ) + 9))).le.trans
      (mul_le_mul_of_nonneg_left hlog_cmp (by positivity))).trans (hsum_lo.trans ?_)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ n))
      fun _ _ _ ↦ div_nonneg (norm_nonneg _) (s₄_pos _).le) (s₄_pos n).le
  have htend_top : Tendsto (fun n : ℕ ↦ (K₀ / 2) * uLog 9 n) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hK₀)
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_log_natCast_add 9)).congr fun _ ↦ by
          dsimp only [Function.comp_apply]; rw [uLog, Real.sqrt_eq_rpow])
  obtain ⟨n, hnM, hn3⟩ := ((htend_top.eventually_gt_atTop M).and (eventually_ge_atTop 3)).exists
  linarith [hrow_lb n hn3, hM n]

/-- Counterexample on genuine `WeightedC0 s hs ℂ` showing that without bounded partial sums of
`a_k - χ / (k + 1)`, `continuousSpectrum ℂ (rhalyOp s s hs hs hA)` can intersect
`rhalyDualPointSpecSet a s 1`, refuting the unguarded upper inclusion. -/
theorem exists_continuousSpectrum_counterexample_without_hpsum :
    ∃ (a s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
      (hA : MemMatrixClass (rhalyMatrix fun n ↦ (a n : ℂ))
        (Set.range (weightedC0ToSeqLM ℂ hs)) (Set.range (weightedC0ToSeqLM ℂ hs))) (lam : ℂ),
      (∀ n, 0 < a n) ∧ Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * a n) atTop (𝓝 1) ∧ Antitone s ∧
      MemLInftySeq s ∧ lam ∈ ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s s hs hs hA) ∧
      lam ∈ rhalyDualPointSpecSet a s 1 ∧
      ¬ (ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s s hs hs hA) ⊆
        ({z ∈ (closure (rhalyDiagSet a))ᶜ | ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2} ∪
          closure (rhalyDiagSet a)) \ (rhalyDualPointSpecSet a s 1 ∪ rhalyDiagSet a)) := by
  have hs_bdd : MemLInftySeq s₄ := memLInftySeq_of_antitone s₄_pos antitone_s₄
  have hA := rhaly_memMatrixClass_of_antitone tendsto_mul_a₄ s₄_pos antitone_s₄
  have hnot_d := qI_notMem_rhalyDiagSet a₄
  have hmem_A2 : qI ∈ rhalyDualPointSpecSet a₄ s₄ 1 := by
    rw [mem_rhalyDualPointSpecSet_iff, qI_inv_re, mul_one]
    refine ⟨hnot_d, qI_ne_zero,
      (summable_inv_succ_mul_uLog_cube (c := 9) (by norm_num)).congr fun n ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [s₄, Real.rpow_two]; congr 1; field_simp [hn1.ne']
  have hnot_pre : qI ∉ ContinuousLinearMap.pointSpectrum ℂ
      (ContinuousLinearMap.precomp ℂ (rhalyOp s₄ s₄ s₄_pos s₄_pos hA) :
        StrongDual ℂ (WeightedC0 s₄ s₄_pos ℂ) →L[ℂ] StrongDual ℂ (WeightedC0 s₄ s₄_pos ℂ)) := by
    rw [mem_pointSpectrum_precomp_iff_prod_summable s₄_pos hs_bdd hA qI_ne_zero]
    obtain ⟨d₁, _, hd₁, _, hP⟩ := a₄_prod_bounds
    exact not_summable_of_inv_succ_le hd₁ fun n ↦
      (by field_simp [(s₄_pos n).ne'] : d₁ * ((n : ℝ) + 1)⁻¹ =
        (s₄ n)⁻¹ * (d₁ * (s₄ n * ((n : ℝ) + 1)⁻¹))).le.trans
        (mul_le_mul_of_nonneg_left (hP n).1 (inv_nonneg.mpr (s₄_pos n).le))
  have hmem_cs : qI ∈ ContinuousLinearMap.continuousSpectrum ℂ (rhalyOp s₄ s₄ s₄_pos s₄_pos hA) :=
    (ContinuousLinearMap.mem_continuousSpectrum_iff_notMem_pointSpectrum _ qI).mpr
      ⟨qI_mem_spectrum_a₄ hA,
        fun hp ↦ hnot_d (pointSpectrum_rhalyOp_subset_rhalyDiagSet s₄_pos hA hp), hnot_pre⟩
  exact ⟨a₄, s₄, s₄_pos, hA, qI, a₄_pos, tendsto_mul_a₄, antitone_s₄, hs_bdd, hmem_cs, hmem_A2,
    fun hsub ↦ (hsub hmem_cs).2 (Or.inl hmem_A2)⟩

end
end Papers.arxiv_2305_04624
