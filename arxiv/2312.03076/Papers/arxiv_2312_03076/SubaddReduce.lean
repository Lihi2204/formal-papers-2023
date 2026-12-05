module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.Trimming
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import Papers.arxiv_2312_03076.ConsequencesKL
public import Papers.arxiv_2312_03076.SubaddPrune
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Coordinate Reduction for Marginal Information Subadditivity

This module formalizes the bucketing (`eqn:bucketbound`, `eq:B-mone-prop`), rectangular-distribution
construction (`eqn:rdef`), and trimming reduction (`subadd.tex:268-355`) of Iyer and Rao,
*XOR Lemmas for Communication via Marginal Information* (arXiv:2312.03076), building on
`claim_largeadv` in `SubaddPrune.lean`.
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SubaddReduce

variable {A B W₀ M₀ : Type*} [Fintype A] [Fintype B] [Fintype W₀] [Fintype M₀]

private theorem sum_reord_four (f : A × B × (W₀ × M₀) → ℝ) :
    (∑ a : A, ∑ bwm : B × (W₀ × M₀), f (a, bwm)) =
      ∑ m₀ : M₀, ∑ w₀ : W₀, ∑ a : A, ∑ b : B, f (a, b, (w₀, m₀)) := by
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    ∑ b : B, ∑ a : A, ∑ w₀ : W₀, ∑ m₀ : M₀, f (a, b, (w₀, m₀))
      = ∑ a : A, ∑ b : B, ∑ w₀ : W₀, ∑ m₀ : M₀, f (a, b, (w₀, m₀)) := Finset.sum_comm
    _ = ∑ a : A, ∑ w₀ : W₀, ∑ m₀ : M₀, ∑ b : B, f (a, b, (w₀, m₀)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_comm
    _ = ∑ w₀ : W₀, ∑ m₀ : M₀, ∑ a : A, ∑ b : B, f (a, b, (w₀, m₀)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_comm
    _ = ∑ m₀ : M₀, ∑ w₀ : W₀, ∑ a : A, ∑ b : B, f (a, b, (w₀, m₀)) := Finset.sum_comm

omit [Fintype W₀] [Fintype M₀] in
private theorem expectedCondAdv_slice_eq (q₁ : PMF (A × B × (W₀ × M₀))) (h : A → B → Bool)
    (Bset : Set (A × W₀ × M₀)) [DecidablePred (· ∈ Bset)]
    (w₀ : W₀) (m₀ : M₀)
    (hBpos : 0 < ∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0)
    (hpos : ∀ a, (a, w₀, m₀) ∈ Bset → 0 < (coordMargW q₁ (a, w₀, m₀)).toReal)
    (sd : PMF (A × B × Unit))
    (hsd_eq : ∀ a b, (sd (a, b, ())).toReal =
      if (a, w₀, m₀) ∈ Bset then
        (q₁ (a, b, (w₀, m₀))).toReal /
          (∑ a' : A, if (a', w₀, m₀) ∈ Bset then (coordMargW q₁ (a', w₀, m₀)).toReal else 0)
      else 0) :
    expectedCondAdv sd h =
      |(∑ a : A, if (a, w₀, m₀) ∈ Bset then
          (coordMargW q₁ (a, w₀, m₀)).toReal * coordCondAdvW q₁ h a w₀ m₀ else 0) /
        (∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0)| := by
  simp_rw [expectedCondAdv_eq_sum]; simp only [Fintype.sum_unique]
  have hm1 : (margM sd ()).toReal = 1 := by
    rw [margM_apply_toReal]; simpa [Fintype.sum_prod_type] using PMF.sum_toReal sd
  rw [hm1, one_mul]; congr 1
  simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
  rw [hm1]; simp_rw [div_one]; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a' _ => ?_
  split_ifs with ha'
  · simp_rw [coordCondAdvW_eq]; rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [hsd_eq a' b']; simp only [ha', ↓reduceIte]
    have hw' := hpos a' ha'
    field_simp [hw'.ne', hBpos.ne']
  · have h0 : ∀ b' : B, (sd (a', b', ())).toReal = 0 := fun b' => by rw [hsd_eq a' b']; simp [ha']
    simp [h0]

private theorem subadd_reduce_algebra
    {I γ M_val Kmax Gmass Rmass cx_r1 cx_q1 cx_μ cy_r1 cy_q1 cy_μ r1p q1p r1q adv_r1 adv_w : ℝ}
    (hI : 1 ≤ I) (hγ_lo : 1 / 3 ≤ γ) (hγ_hi : γ ≤ 2 / 3)
    (hKmax_ge1 : 1 ≤ Kmax) (hGm0_pos : 0 < Gmass) (hGm0_le : Gmass ≤ 1)
    (hRpos : 0 < Rmass) (hRle1 : Rmass ≤ 1)
    (hcx_pos : 0 < cx_q1) (hcy_pos : 0 < cy_q1) (hpx_pos : 0 < cx_μ) (hpy_pos : 0 < cy_μ)
    (hq_pos : 0 < q1p) (hadv_w_pos : 0 < adv_w) (hadv_r1_pos : 0 < adv_r1)
    (hcx_nn : 0 ≤ cx_r1) (hcy_nn : 0 ≤ cy_r1) (hr1q_nn : 0 ≤ r1q)
    (hr1p_eq : r1p = q1p * r1q)
    (hratio_r1 : r1q ≤ 256 * Kmax / (Gmass * Rmass))
    (hratio_x : cx_r1 / cx_q1 ≤ 1536 * Kmax / (Gmass * Rmass))
    (hratio_y : cy_r1 / cy_q1 ≤ 1536 * Kmax / (Gmass * Rmass))
    (hadv_r1_lb : ((1 / 12 : ℝ) / Rmass ^ deltaConst) * adv_w ≤ adv_r1)
    (hq_base : adv_w ^ (-12 * I / deltaConst) * q1p ^ I * (cx_q1 / cx_μ) * (cy_q1 / cy_μ) ≤
      (2 : ℝ) ^ (γ * M_val) * ((3 : ℝ) * Gmass) ^ (12 * γ * I)) :
    (cx_r1 / cx_μ) * (cy_r1 / cy_μ) * r1p ^ I * adv_r1 ^ (-12 * I / deltaConst) ≤
      (2 : ℝ) ^ (γ * M_val + 3 * I * Real.logb 2 Kmax + 750 * I) := by
  have hI_pos : 0 < I := by linarith
  have hf1 : cx_r1 / cx_μ = (cx_q1 / cx_μ) * (cx_r1 / cx_q1) := by
    field_simp [hcx_pos.ne', hpx_pos.ne']
  have hf2 : cy_r1 / cy_μ = (cy_q1 / cy_μ) * (cy_r1 / cy_q1) := by
    field_simp [hcy_pos.ne', hpy_pos.ne']
  have hf3 : r1p ^ I = q1p ^ I * r1q ^ I := by
    rw [hr1p_eq, Real.mul_rpow hq_pos.le hr1q_nn]
  have hf4 : adv_r1 ^ (-12 * I / deltaConst) ≤
      adv_w ^ (-12 * I / deltaConst) * ((12 : ℝ) ^ (180 * I) * Rmass ^ (12 * I)) := by
    have hinv : adv_r1⁻¹ ≤ 12 * Rmass ^ deltaConst * adv_w⁻¹ := by
      have := inv_anti₀ (by positivity) hadv_r1_lb
      refine this.trans_eq ?_
      field_simp [hadv_w_pos.ne', (Real.rpow_pos_of_pos hRpos deltaConst).ne']
    have hstep := Real.rpow_le_rpow (inv_nonneg.mpr hadv_r1_pos.le) hinv
      (by norm_num [deltaConst_eq_val]; linarith : (0 : ℝ) ≤ 12 * I / deltaConst)
    have hlhs : adv_r1 ^ (-12 * I / deltaConst) = adv_r1⁻¹ ^ (12 * I / deltaConst) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_mul hadv_r1_pos.le]; ring_nf
    rw [hlhs]
    refine hstep.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hRpos.le, ← Real.rpow_neg_one, ← Real.rpow_mul hadv_w_pos.le]
    have h180 : 12 * I / deltaConst = 180 * I := by norm_num [deltaConst_eq_val]; ring
    have hneg : -12 * I / deltaConst = -180 * I := by norm_num [deltaConst_eq_val]; ring
    have h12 : deltaConst * (180 * I) = 12 * I := by norm_num [deltaConst_eq_val]; ring
    rw [h180, h12, hneg]; ring_nf
  have hextra : (cx_r1 / cx_q1) * (cy_r1 / cy_q1) * r1q ^ I *
      ((12 : ℝ) ^ (180 * I) * Rmass ^ (12 * I)) ≤
      (1536 ^ 2 * (256 : ℝ) ^ I * (12 : ℝ) ^ (180 * I)) *
        Kmax ^ (I + 2) * Gmass ^ (-I - 2) * Rmass ^ (11 * I - 2) := by
    have h3I := Real.rpow_le_rpow hr1q_nn hratio_r1 hI_pos.le
    have h12 := mul_le_mul hratio_x hratio_y (by positivity) (by positivity)
    have h123 := mul_le_mul h12 h3I (by positivity) (by positivity)
    have h1234 := mul_le_mul_of_nonneg_right h123 (by positivity : (0 : ℝ) ≤
      (12 : ℝ) ^ (180 * I) * Rmass ^ (12 * I))
    refine h1234.trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have hGpow : Gmass ^ (-I - 2) = (Gmass * Gmass * Gmass ^ I)⁻¹ := by
      have h1 : Gmass * Gmass * Gmass ^ I = Gmass ^ (I + 2) := by
        rw [show I + 2 = 1 + 1 + I by ring, Real.rpow_add hGm0_pos, Real.rpow_add hGm0_pos,
          Real.rpow_one]
      rw [h1, ← Real.rpow_neg hGm0_pos.le]; congr 1; ring
    have hRpow : Rmass ^ (11 * I - 2) = Rmass ^ (12 * I) / (Rmass * Rmass * Rmass ^ I) := by
      have h1 : Rmass * Rmass * Rmass ^ I = Rmass ^ (I + 2) := by
        rw [show I + 2 = 1 + 1 + I by ring, Real.rpow_add hRpos, Real.rpow_add hRpos,
          Real.rpow_one]
      rw [h1, ← Real.rpow_sub hRpos]; congr 1; ring
    have hKpow : Kmax ^ (I + 2) = Kmax * Kmax * Kmax ^ I := by
      rw [show I + 2 = 1 + 1 + I by ring, Real.rpow_add (by positivity),
        Real.rpow_add (by positivity), Real.rpow_one]
    rw [hGpow, hRpow, hKpow]
    field_simp [hGm0_pos.ne', hRpos.ne']
  have hstepA : (cx_r1 / cx_μ) * (cy_r1 / cy_μ) * r1p ^ I * adv_r1 ^ (-12 * I / deltaConst) ≤
      ((2 : ℝ) ^ (γ * M_val) * ((3 : ℝ) * Gmass) ^ (12 * γ * I)) *
        ((1536 ^ 2 * (256 : ℝ) ^ I * (12 : ℝ) ^ (180 * I)) *
          Kmax ^ (I + 2) * Gmass ^ (-I - 2) * Rmass ^ (11 * I - 2)) := by
    rw [hf1, hf2, hf3]
    calc
      _ ≤ ((cx_q1 / cx_μ) * (cx_r1 / cx_q1)) * ((cy_q1 / cy_μ) * (cy_r1 / cy_q1)) *
            (q1p ^ I * r1q ^ I) *
            (adv_w ^ (-12 * I / deltaConst) * ((12 : ℝ) ^ (180 * I) * Rmass ^ (12 * I))) :=
        mul_le_mul_of_nonneg_left hf4 (by positivity)
      _ = (adv_w ^ (-12 * I / deltaConst) * q1p ^ I * (cx_q1 / cx_μ) * (cy_q1 / cy_μ)) *
            ((cx_r1 / cx_q1) * (cy_r1 / cy_q1) * r1q ^ I *
              ((12 : ℝ) ^ (180 * I) * Rmass ^ (12 * I))) := by ring
      _ ≤ _ := mul_le_mul hq_base hextra (by positivity) (by positivity)
  refine hstepA.trans ?_
  have hG_cancel : Gmass ^ (12 * γ * I) * Gmass ^ (-I - 2) ≤ 1 := by
    rw [← Real.rpow_add hGm0_pos]
    exact Real.rpow_le_one hGm0_pos.le hGm0_le (by nlinarith)
  have hR_cancel : Rmass ^ (11 * I - 2) ≤ 1 :=
    Real.rpow_le_one hRpos.le hRle1 (by linarith)
  have hK_pow : Kmax ^ (I + 2) ≤ (2 : ℝ) ^ (3 * I * Real.logb 2 Kmax) := by
    have hK1 : Kmax ^ (I + 2) ≤ Kmax ^ (3 * I) :=
      Real.rpow_le_rpow_of_exponent_le hKmax_ge1 (by linarith)
    refine hK1.trans_eq ?_
    have hKeq : Kmax = (2 : ℝ) ^ (Real.logb 2 Kmax) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    conv_lhs => rw [hKeq]
    rw [← Real.rpow_mul (by norm_num)]; ring_nf
  have hconst_pow : (3 : ℝ) ^ (12 * γ * I) * (1536 ^ 2 * (256 : ℝ) ^ I * (12 : ℝ) ^ (180 * I)) ≤
      (2 : ℝ) ^ (750 * I) := by
    have h3 : (3 : ℝ) ^ (12 * γ * I) ≤ (2 : ℝ) ^ (16 * I) := by
      calc
        (3 : ℝ) ^ (12 * γ * I) ≤ (4 : ℝ) ^ (12 * γ * I) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by nlinarith)
        _ = (2 : ℝ) ^ (24 * γ * I) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; ring_nf
        _ ≤ (2 : ℝ) ^ (16 * I) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have h1536 : (1536 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (22 * I) := by
      have h0 : (1536 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (22 : ℝ) := by norm_num
      exact h0.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    have h256 : (256 : ℝ) ^ I = (2 : ℝ) ^ (8 * I) := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    have h12 : (12 : ℝ) ^ (180 * I) ≤ (2 : ℝ) ^ (700 * I) := by
      have h12_4 : (12 : ℝ) ≤ (2 : ℝ) ^ (15 / 4 : ℝ) := by
        have hpow : ((12 : ℝ) ^ (4 : ℝ)) ≤ (((2 : ℝ) ^ (15 / 4 : ℝ)) ^ (4 : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        have := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)] at this
        norm_num at this; exact this
      calc
        (12 : ℝ) ^ (180 * I) ≤ ((2 : ℝ) ^ (15 / 4 : ℝ)) ^ (180 * I) :=
          Real.rpow_le_rpow (by norm_num) h12_4 (by positivity)
        _ = (2 : ℝ) ^ (675 * I) := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
        _ ≤ (2 : ℝ) ^ (700 * I) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [h256]
    calc
      _ ≤ (2 : ℝ) ^ (16 * I) * ((2 : ℝ) ^ (22 * I) * (2 : ℝ) ^ (8 * I) * (2 : ℝ) ^ (700 * I)) :=
        mul_le_mul h3 (mul_le_mul (mul_le_mul_of_nonneg_right h1536 (by positivity)) h12
          (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (746 * I) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        ring_nf
      _ ≤ (2 : ℝ) ^ (750 * I) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.mul_rpow (by norm_num) hGm0_pos.le]
  calc
    (2 : ℝ) ^ (γ * M_val) * ((3 : ℝ) ^ (12 * γ * I) * Gmass ^ (12 * γ * I)) *
        (1536 ^ 2 * (256 : ℝ) ^ I * (12 : ℝ) ^ (180 * I) * Kmax ^ (I + 2) *
          Gmass ^ (-I - 2) * Rmass ^ (11 * I - 2))
      = (2 : ℝ) ^ (γ * M_val) *
        ((3 : ℝ) ^ (12 * γ * I) * (1536 ^ 2 * (256 : ℝ) ^ I * (12 : ℝ) ^ (180 * I))) *
        Kmax ^ (I + 2) * (Gmass ^ (12 * γ * I) * Gmass ^ (-I - 2)) * Rmass ^ (11 * I - 2) := by
          ring
    _ ≤ (2 : ℝ) ^ (γ * M_val) * (2 : ℝ) ^ (750 * I) *
          (2 : ℝ) ^ (3 * I * Real.logb 2 Kmax) * 1 * 1 := by
        have h1 := mul_le_mul_of_nonneg_left hconst_pow (by positivity : (0 : ℝ) ≤
          (2 : ℝ) ^ (γ * M_val))
        have h2 := mul_le_mul h1 hK_pow (by positivity) (by positivity)
        have h3 := mul_le_mul h2 hG_cancel (by positivity) (by positivity)
        exact mul_le_mul h3 hR_cancel (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (γ * M_val + 3 * I * Real.logb 2 Kmax + 750 * I) := by
        rw [mul_one, mul_one, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        ring_nf

omit [Fintype M₀] in
/-- Step 5–6 helper for `subadd_reduce_coord`: trims `r` via `trimming_lemma` and derives the
pointwise marginal-information bound on `r₁ = r | T`. -/
private theorem subadd_trim_coord [Finite M₀] {μ : PMF (A × B)} {p₁ q₁ : PMF (A × B × (W₀ × M₀))}
    (hp₁_xy : margXY p₁ = μ) (hq₁ : IsRectangularDist μ q₁) (hsupp : q₁.support ⊆ p₁.support)
    (h : A → B → Bool) {I γ M_val : ℝ} (hI : 1 ≤ I) (hγ_lo : 1 / 3 ≤ γ) (hγ_hi : γ ≤ 2 / 3)
    {G L : Set (A × W₀ × M₀)} {U : Set M₀}
    (hbound : ∀ (a : A) (b : B) (w₀ : W₀) (m₀ : M₀),
      (a, b, (w₀, m₀)) ∈ q₁.support → m₀ ∈ U → (a, w₀, m₀) ∈ L →
      coordCondAdvW q₁ h a w₀ m₀ ≠ 0 ∧
      |coordCondAdvW q₁ h a w₀ m₀| ^ (-12 * I / deltaConst) *
        ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) ^ I *
        (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) *
        (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b) ≤
        (2 : ℝ) ^ (γ * M_val) * ((3 : ℝ) * coordProbGivenM0 q₁ G m₀) ^ (12 * γ * I))
    {U' : Set M₀} {L' Bset : Set (A × W₀ × M₀)}
    (hU'_sub : U' ⊆ U) (hU'_pos : ∀ m₀ ∈ U', 0 < (coordMargM0 q₁ m₀).toReal)
    (hL'_sub : L' ⊆ L) (hB_sub : Bset ⊆ L')
    (hGm0_pos_fn : ∀ m₀ ∈ U', 0 < coordProbGivenM0 q₁ G m₀)
    (qU' : ℝ) (qL'm : M₀ → ℝ) (qL'm1 qBm1 : W₀ → M₀ → ℝ)
    (hqU'_pos : 0 < qU') (hqL'm_pos : ∀ m₀ ∈ U', 0 < qL'm m₀)
    (hB_le_L' : ∀ w₀ m₀, qBm1 w₀ m₀ ≤ qL'm1 w₀ m₀)
    (condAdvB : W₀ → M₀ → ℝ)
    (hB_adv : ∀ (a : A) (w₀ : W₀) (m₀ : M₀), m₀ ∈ U' → (a, w₀, m₀) ∈ Bset →
      (1 / 2 : ℝ) * |coordCondAdvW q₁ h a w₀ m₀| ≤ |condAdvB w₀ m₀|)
    (sliceDist : ∀ (w₀ : W₀) (m₀ : M₀), 0 < qBm1 w₀ m₀ → PMF (A × B × Unit))
    (hslice_on : ∀ w₀ m₀ (hBpos : 0 < qBm1 w₀ m₀) a' b', (a', w₀, m₀) ∈ Bset →
      (sliceDist w₀ m₀ hBpos (a', b', ())).toReal = (q₁ (a', b', (w₀, m₀))).toReal / qBm1 w₀ m₀)
    (hslice_off : ∀ w₀ m₀ (hBpos : 0 < qBm1 w₀ m₀) a' b', (a', w₀, m₀) ∉ Bset →
      (sliceDist w₀ m₀ hBpos (a', b', ())).toReal = 0)
    (heq_B_fn : ∀ w₀ m₀ (hBpos : 0 < qBm1 w₀ m₀),
      expectedCondAdv (sliceDist w₀ m₀ hBpos) h = |condAdvB w₀ m₀|)
    (R_slice : ∀ (w₀ : W₀) (m₀ : M₀), 0 < qBm1 w₀ m₀ → Set (A × B × Unit))
    (hR_rect : ∀ w₀ m₀ (hBpos : 0 < qBm1 w₀ m₀), IsRectangularSet (R_slice w₀ m₀ hBpos))
    (hR_max : ∀ w₀ m₀ (hBpos : 0 < qBm1 w₀ m₀) S, IsRectangularSet S →
      rectAdvObjective (sliceDist w₀ m₀ hBpos) h deltaConst S ≤
        rectAdvObjective (sliceDist w₀ m₀ hBpos) h deltaConst (R_slice w₀ m₀ hBpos))
    (hR_pos_mass : ∀ w₀ m₀, m₀ ∈ U' → ∀ (hBpos : 0 < qBm1 w₀ m₀),
      ∃ t ∈ R_slice w₀ m₀ hBpos, t ∈ (sliceDist w₀ m₀ hBpos).support)
    (r : PMF (A × B × (W₀ × M₀))) (hr_rect : IsRectangularDist μ r)
    (hr_supp_mem : ∀ a b w₀ m₀, (a, b, (w₀, m₀)) ∈ r.support →
      ∃ (_ : m₀ ∈ U') (hBpos : 0 < qBm1 w₀ m₀),
        (a, b, ()) ∈ R_slice w₀ m₀ hBpos ∧ (a, w₀, m₀) ∈ Bset ∧
        (a, b, (w₀, m₀)) ∈ q₁.support)
    (hr_apply_on : ∀ a b w₀ m₀ (_ : m₀ ∈ U') (hBpos : 0 < qBm1 w₀ m₀),
      (a, b, ()) ∈ R_slice w₀ m₀ hBpos → (a, w₀, m₀) ∈ Bset →
      (r (a, b, (w₀, m₀))).toReal =
        ((coordMargM0 q₁ m₀).toReal / qU') * (qL'm1 w₀ m₀ / qL'm m₀) *
          (((q₁ (a, b, (w₀, m₀))).toReal / qBm1 w₀ m₀) /
            ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal))
    (hr_apply_off : ∀ a b w₀ m₀ (_ : m₀ ∈ U') (hBpos : 0 < qBm1 w₀ m₀),
      ¬((a, b, ()) ∈ R_slice w₀ m₀ hBpos ∧ (a, w₀, m₀) ∈ Bset) →
      (r (a, b, (w₀, m₀))).toReal = 0)
    (hr_q_ratio : ∀ (a : A) (b : B) (w₀ : W₀) (m₀ : M₀) (_ : m₀ ∈ U')
      (hBpos : 0 < qBm1 w₀ m₀),
      (a, b, ()) ∈ R_slice w₀ m₀ hBpos → (a, w₀, m₀) ∈ Bset → (a, b, (w₀, m₀)) ∈ q₁.support →
      (r (a, b, (w₀, m₀))).toReal / (q₁ (a, b, (w₀, m₀))).toReal ≤
        128 * max 1 (M_val / I) /
          (coordProbGivenM0 q₁ G m₀ *
            ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal)) :
    ∃ r₁ : PMF (A × B × (W₀ × M₀)), IsRectangularDist μ r₁ ∧
      marginalInfoDist I r₁ p₁ h ≤
        ((γ * M_val + 3 * I * Real.logb 2 (max 1 (M_val / I)) + 750 * I : ℝ) : EReal) := by
  classical
  obtain ⟨T, hT_rect, hrT_ge, hT_bounds_fn⟩ :=
    trimming_lemma r q₁ (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (1 / 6 : ℝ) < 1)
  have hT_ne : ∃ t ∈ T, t ∈ r.support :=
    (PMF.toOuterMeasure_toReal_pos_iff r T).mp (by linarith)
  have hT_bounds := hT_bounds_fn hT_ne
  let r₁ := r.filter T hT_ne
  have hr₁_rect : IsRectangularDist μ r₁ := isRectangularDist_filter hr_rect hT_rect hT_ne
  refine ⟨r₁, hr₁_rect, ?_⟩
  rw [marginalInfoDist_le_iff]
  intro a b ⟨w₀, m₀⟩ hmem_r1
  have hmem_T : (a, b, (w₀, m₀)) ∈ T ∧ (a, b, (w₀, m₀)) ∈ r.support := by
    have hpos : 0 < (r₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem_r1
    rw [PMF.filter_apply_toReal r T hT_ne] at hpos
    split_ifs at hpos with hT
    · refine ⟨hT, (pmf_toReal_pos_iff _ _).mp ?_⟩
      by_contra h0; push Not at h0
      have hr0 : (r (a, b, (w₀, m₀))).toReal = 0 := le_antisymm h0 ENNReal.toReal_nonneg
      rw [hr0, zero_div] at hpos; linarith
    · linarith
  obtain ⟨hm₀, hBpos, hRB1, hRB2, hmem_q1⟩ := hr_supp_mem a b w₀ m₀ hmem_T.2
  have hmem_p1 : (a, b, (w₀, m₀)) ∈ p₁.support := hsupp hmem_q1
  have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem_q1
  have hp_pos : 0 < (p₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem_p1
  have hRpos : 0 < ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff _ _).mpr (hR_pos_mass w₀ m₀ hm₀ hBpos)
  have hGm0_pos : 0 < coordProbGivenM0 q₁ G m₀ := hGm0_pos_fn m₀ hm₀
  have hGm0_le : coordProbGivenM0 q₁ G m₀ ≤ 1 := by
    simp_rw [coordProbGivenM0_eq]
    rw [div_le_one (hU'_pos m₀ hm₀), coordMargM0_apply_toReal]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hRle1 : ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal ≤ 1 := by
    rw [PMF.toOuterMeasure_apply_toReal, ← PMF.sum_toReal (sliceDist w₀ m₀ hBpos)]
    exact Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hrT_pos : 0 < (r.toOuterMeasure T).toReal :=
    (PMF.toOuterMeasure_toReal_pos_iff _ _).mpr hT_ne
  have hT_trim := hT_bounds a b (w₀, m₀) hmem_T.1
  set Kmax : ℝ := max 1 (M_val / I)
  have hKmax_ge1 : 1 ≤ Kmax := le_max_left _ _
  have hratio_r1 : (r₁ (a, b, (w₀, m₀))).toReal / (q₁ (a, b, (w₀, m₀))).toReal ≤
      256 * Kmax / (coordProbGivenM0 q₁ G m₀ *
        ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) := by
    rw [PMF.filter_apply_toReal r T hT_ne]; simp only [hmem_T.1, ↓reduceIte]
    rw [div_div, mul_comm (r.toOuterMeasure T).toReal, ← div_div]
    have h1 := hr_q_ratio a b w₀ m₀ hm₀ hBpos hRB1 hRB2 hmem_q1
    calc
      _ ≤ (128 * Kmax / (coordProbGivenM0 q₁ G m₀ *
            ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal)) / (1 / 2) :=
        div_le_div₀ (by positivity) h1 (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ _)
      _ = _ := by ring
  have hratio_x : condXGivenYM r₁ a b (w₀, m₀) / condXGivenYM q₁ a b (w₀, m₀) ≤
      1536 * Kmax / (coordProbGivenM0 q₁ G m₀ *
        ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) := by
    have hym_q_pos : 0 < (margYM q₁ (b, (w₀, m₀))).toReal := by
      rw [margYM_apply_toReal]
      exact lt_of_lt_of_le hq_pos
        (Finset.single_le_sum (f := fun a' : A => (q₁ (a', b, (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a))
    have hym_r1_pos : 0 < (margYM r₁ (b, (w₀, m₀))).toReal := by
      rw [margYM_apply_toReal]
      exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem_r1)
        (Finset.single_le_sum (f := fun a' : A => (r₁ (a', b, (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a))
    have hrew : condXGivenYM r₁ a b (w₀, m₀) / condXGivenYM q₁ a b (w₀, m₀) =
        ((r₁ (a, b, (w₀, m₀))).toReal / (q₁ (a, b, (w₀, m₀))).toReal) *
        ((margYM q₁ (b, (w₀, m₀))).toReal / (margYM r₁ (b, (w₀, m₀))).toReal) := by
      simp_rw [condXGivenYM_eq_div]; field_simp [hq_pos.ne', hym_q_pos.ne', hym_r1_pos.ne']
    rw [hrew]
    have h2 : (margYM q₁ (b, (w₀, m₀))).toReal / (margYM r₁ (b, (w₀, m₀))).toReal ≤ 6 := by
      rw [div_le_iff₀ hym_r1_pos]; linarith [hT_trim.2.1]
    calc
      _ ≤ (256 * Kmax / (coordProbGivenM0 q₁ G m₀ *
            ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal)) * 6 :=
        mul_le_mul hratio_r1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hratio_y : condYGivenXM r₁ a b (w₀, m₀) / condYGivenXM q₁ a b (w₀, m₀) ≤
      1536 * Kmax / (coordProbGivenM0 q₁ G m₀ *
        ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) := by
    have hxm_q_pos : 0 < (margXM q₁ (a, (w₀, m₀))).toReal := by
      rw [margXM_apply_toReal]
      exact lt_of_lt_of_le hq_pos
        (Finset.single_le_sum (f := fun b' : B => (q₁ (a, b', (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b))
    have hxm_r1_pos : 0 < (margXM r₁ (a, (w₀, m₀))).toReal := by
      rw [margXM_apply_toReal]
      exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem_r1)
        (Finset.single_le_sum (f := fun b' : B => (r₁ (a, b', (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b))
    have hrew : condYGivenXM r₁ a b (w₀, m₀) / condYGivenXM q₁ a b (w₀, m₀) =
        ((r₁ (a, b, (w₀, m₀))).toReal / (q₁ (a, b, (w₀, m₀))).toReal) *
        ((margXM q₁ (a, (w₀, m₀))).toReal / (margXM r₁ (a, (w₀, m₀))).toReal) := by
      simp_rw [condYGivenXM_eq_div]; field_simp [hq_pos.ne', hxm_q_pos.ne', hxm_r1_pos.ne']
    rw [hrew]
    have h2 : (margXM q₁ (a, (w₀, m₀))).toReal / (margXM r₁ (a, (w₀, m₀))).toReal ≤ 6 := by
      rw [div_le_iff₀ hxm_r1_pos]; linarith [hT_trim.1]
    calc
      _ ≤ (256 * Kmax / (coordProbGivenM0 q₁ G m₀ *
            ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal)) * 6 :=
        mul_le_mul hratio_r1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hadv_r1_lb : ((1 / 12 : ℝ) /
      ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal ^ deltaConst) *
        |coordCondAdvW q₁ h a w₀ m₀| ≤ |condAdv r₁ h (w₀, m₀)| := by
    let Z_m : Set (A × B × Unit) := { t | (t.1, t.2.1, (w₀, m₀)) ∈ T } ∩ R_slice w₀ m₀ hBpos
    have hZ_rect : IsRectangularSet Z_m := by
      obtain ⟨AT, BT, hATBT⟩ := hT_rect
      refine isRectangularSet_inter ⟨{ p | (p.1, (w₀, m₀)) ∈ AT }, { p | (p.1, (w₀, m₀)) ∈ BT },
        fun a' b' _ => hATBT a' b' (w₀, m₀)⟩ (hR_rect w₀ m₀ hBpos)
    have hZ_sub : Z_m ⊆ R_slice w₀ m₀ hBpos := Set.inter_subset_right
    have hZ_ne : ∃ t ∈ Z_m, t ∈ (sliceDist w₀ m₀ hBpos).support := by
      refine ⟨(a, b, ()), ⟨hmem_T.1, hRB1⟩, ?_⟩
      rw [← pmf_toReal_pos_iff, hslice_on w₀ m₀ hBpos a b hRB2]
      exact div_pos hq_pos hBpos
    have hr_slice_eq : ∀ u v,
        (r (u, v, (w₀, m₀))).toReal =
          ((coordMargM0 q₁ m₀).toReal / qU') * (qL'm1 w₀ m₀ / qL'm m₀) /
            ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal *
            (if (u, v, ()) ∈ R_slice w₀ m₀ hBpos then
              (sliceDist w₀ m₀ hBpos (u, v, ())).toReal else 0) := fun u v => by
      by_cases hR' : (u, v, ()) ∈ R_slice w₀ m₀ hBpos
      · by_cases hB' : (u, w₀, m₀) ∈ Bset
        · simp only [hR', ↓reduceIte]
          rw [hr_apply_on u v w₀ m₀ hm₀ hBpos hR' hB', hslice_on w₀ m₀ hBpos u v hB']; ring
        · simp only [hR', ↓reduceIte]
          rw [hr_apply_off u v w₀ m₀ hm₀ hBpos (fun hc => hB' hc.2),
            hslice_off w₀ m₀ hBpos u v hB', mul_zero]
      · simp only [hR', ↓reduceIte, mul_zero]
        exact hr_apply_off u v w₀ m₀ hm₀ hBpos (fun hc => hR' hc.1)
    have hq_T_mR : (1 / 12 : ℝ) ≤
        ((sliceDist w₀ m₀ hBpos).toOuterMeasure Z_m).toReal /
          ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal := by
      have hrm1_pos : 0 < (margM r (w₀, m₀)).toReal := by
        rw [margM_apply_toReal]
        exact lt_of_lt_of_le ((pmf_toReal_pos_iff _ _).mpr hmem_T.2)
          (le_trans
            (Finset.single_le_sum (f := fun b' : B => (r (a, b', (w₀, m₀))).toReal)
              (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b))
            (Finset.single_le_sum
              (f := fun a' : A => ∑ b' : B, (r (a', b', (w₀, m₀))).toReal)
              (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
              (Finset.mem_univ a)))
      have hratio_eq : ((sliceDist w₀ m₀ hBpos).toOuterMeasure Z_m).toReal /
          ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal =
          (r.toOuterMeasure T).toReal * (margM r₁ (w₀, m₀)).toReal / (margM r (w₀, m₀)).toReal := by
        have h1 : (r.toOuterMeasure T).toReal * (margM r₁ (w₀, m₀)).toReal =
            ∑ a' : A, ∑ b' : B, if (a', b', (w₀, m₀)) ∈ T then
              (r (a', b', (w₀, m₀))).toReal else 0 := by
          rw [margM_apply_toReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [PMF.filter_apply_toReal r T hT_ne]
          split_ifs <;> [exact mul_div_cancel₀ _ hrT_pos.ne'; simp]
        have h2 : (margM r (w₀, m₀)).toReal =
            ((coordMargM0 q₁ m₀).toReal / qU') * (qL'm1 w₀ m₀ / qL'm m₀) := by
          rw [margM_apply_toReal]
          simp_rw [hr_slice_eq, ← Finset.mul_sum]
          have hsum_R : (∑ a' : A, ∑ b' : B,
              if (a', b', ()) ∈ R_slice w₀ m₀ hBpos then
                (sliceDist w₀ m₀ hBpos (a', b', ())).toReal else 0) =
              ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal := by
            rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Fintype.sum_prod_type]; simp only [Fintype.sum_unique]
          rw [hsum_R, div_mul_cancel₀ _ hRpos.ne']
        have h3 : (∑ a' : A, ∑ b' : B, if (a', b', (w₀, m₀)) ∈ T then
              (r (a', b', (w₀, m₀))).toReal else 0) =
            (margM r (w₀, m₀)).toReal *
              (((sliceDist w₀ m₀ hBpos).toOuterMeasure Z_m).toReal /
                ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) := by
          rw [h2, PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, Fintype.sum_unique]
          symm
          rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun b' _ => ?_
          rw [hr_slice_eq a' b']
          by_cases hT' : (a', b', (w₀, m₀)) ∈ T <;>
            by_cases hR' : (a', b', ()) ∈ R_slice w₀ m₀ hBpos
          · simp only [Z_m, Set.mem_inter_iff, Set.mem_ofPred_eq, hT', hR', and_self, ↓reduceIte]
            ring
          · simp [Z_m, hT', hR']
          · simp [Z_m, hT', hR']
          · simp [Z_m, hT', hR']
        rw [h1, h3, mul_div_cancel_left₀ _ hrm1_pos.ne']
      rw [hratio_eq]
      have hmul : (1 / 2 : ℝ) * (1 / 6 : ℝ) ≤
          (r.toOuterMeasure T).toReal *
            ((margM r₁ (w₀, m₀)).toReal / (margM r (w₀, m₀)).toReal) := by
        have h6 : (1 / 6 : ℝ) ≤ (margM r₁ (w₀, m₀)).toReal / (margM r (w₀, m₀)).toReal := by
          rw [le_div_iff₀ hrm1_pos]; linarith [hT_trim.2.2]
        exact mul_le_mul (by linarith : (1 / 2 : ℝ) ≤ _) h6 (by norm_num) (by positivity)
      linarith [mul_div_assoc (r.toOuterMeasure T).toReal (margM r₁ (w₀, m₀)).toReal
        (margM r (w₀, m₀)).toReal]
    have hδ0 : (0 : ℝ) ≤ deltaConst := by rw [deltaConst_eq_val]; norm_num
    have hδ1 : deltaConst ≤ 1 := by rw [deltaConst_eq_val]; norm_num
    have hap := adv_preserving (sliceDist w₀ m₀ hBpos) h hδ0 hδ1
      (hR_rect w₀ m₀ hBpos) (hR_max w₀ m₀ hBpos) hZ_rect hZ_sub hZ_ne
    have heq_Z : expectedCondAdv ((sliceDist w₀ m₀ hBpos).filter Z_m hZ_ne) h =
        |condAdv r₁ h (w₀, m₀)| := by
      simp_rw [expectedCondAdv_eq_sum]
      simp only [Fintype.sum_unique]
      have hm1 : (margM ((sliceDist w₀ m₀ hBpos).filter Z_m hZ_ne) ()).toReal = 1 := by
        rw [margM_apply_toReal]
        simpa [Fintype.sum_prod_type] using
          PMF.sum_toReal ((sliceDist w₀ m₀ hBpos).filter Z_m hZ_ne)
      rw [hm1, one_mul]; congr 1
      simp_rw [condAdv_eq_sum, condXYGivenM_eq_div]
      rw [hm1]; simp_rw [div_one]
      have hZ_mass_pos : 0 < ((sliceDist w₀ m₀ hBpos).toOuterMeasure Z_m).toReal :=
        (PMF.toOuterMeasure_toReal_pos_iff _ _).mpr hZ_ne
      have hpt_eq : ∀ a' b', (((sliceDist w₀ m₀ hBpos).filter Z_m hZ_ne) (a', b', ())).toReal =
          (r₁ (a', b', (w₀, m₀))).toReal / (margM r₁ (w₀, m₀)).toReal := fun a' b' => by
        dsimp only [r₁]
        rw [PMF.filter_apply_toReal, PMF.filter_apply_toReal r T hT_ne]
        set c : ℝ := ((coordMargM0 q₁ m₀).toReal / qU') * (qL'm1 w₀ m₀ / qL'm m₀) /
          ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal /
          (r.toOuterMeasure T).toReal
        have hc_pos : 0 < c := by
          have hL1_pos : 0 < qL'm1 w₀ m₀ := lt_of_lt_of_le hBpos (hB_le_L' w₀ m₀)
          have hm0_pos : 0 < (coordMargM0 q₁ m₀).toReal := hU'_pos m₀ hm₀
          have : 0 < qL'm m₀ := hqL'm_pos m₀ hm₀
          positivity
        have hr1_eq : ∀ u v,
            (if (u, v, (w₀, m₀)) ∈ T then
              (r (u, v, (w₀, m₀))).toReal / (r.toOuterMeasure T).toReal else 0) =
            c * (if (u, v, ()) ∈ Z_m then (sliceDist w₀ m₀ hBpos (u, v, ())).toReal else 0) :=
          fun u v => by
            rw [hr_slice_eq u v]
            by_cases hT' : (u, v, (w₀, m₀)) ∈ T <;>
              by_cases hR' : (u, v, ()) ∈ R_slice w₀ m₀ hBpos
            · simp only [Z_m, Set.mem_inter_iff, Set.mem_ofPred_eq, hT', hR', and_self, ↓reduceIte,
                c]
              ring
            · simp [Z_m, hT', hR']
            · simp [Z_m, hT', hR']
            · simp [Z_m, hT', hR']
        have hmarg_eq : (margM (r.filter T hT_ne) (w₀, m₀)).toReal =
            c * ((sliceDist w₀ m₀ hBpos).toOuterMeasure Z_m).toReal := by
          rw [margM_apply_toReal, PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type, Fintype.sum_unique]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [PMF.filter_apply_toReal r T hT_ne, hr1_eq u v]
          congr 1; by_cases hZ : (u, v, ()) ∈ Z_m <;> simp [hZ]
        rw [hr1_eq a' b', hmarg_eq, mul_div_mul_left _ _ hc_pos.ne']
        split_ifs <;> simp
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => by rw [hpt_eq]
    rw [heq_Z, heq_B_fn w₀ m₀ hBpos] at hap
    have hcoeff_lb : (1 / 6 : ℝ) ≤
        1 - deltaConst ^ 2 - deltaConst /
          (((sliceDist w₀ m₀ hBpos).toOuterMeasure Z_m).toReal /
            ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) := by
      have h1 : deltaConst / (((sliceDist w₀ m₀ hBpos).toOuterMeasure Z_m).toReal /
          ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) ≤
          deltaConst / (1 / 12) :=
        div_le_div_of_nonneg_left hδ0 (by norm_num) hq_T_mR
      rw [deltaConst_eq_val] at h1 ⊢; linarith
    have hstep1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcoeff_lb (Real.rpow_pos_of_pos hRpos deltaConst).le)
      (abs_nonneg (condAdvB w₀ m₀))
    have hstep2 := mul_le_mul_of_nonneg_left (hB_adv a w₀ m₀ hm₀ hRB2)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6) (Real.rpow_pos_of_pos hRpos deltaConst).le)
    calc
      ((1 / 12 : ℝ) /
        ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal ^ deltaConst) *
          |coordCondAdvW q₁ h a w₀ m₀|
        = ((1 / 6 : ℝ) /
          ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal ^ deltaConst) *
            ((1 / 2 : ℝ) * |coordCondAdvW q₁ h a w₀ m₀|) := by ring
      _ ≤ _ := hstep2.trans (hstep1.trans hap)
  have hadv_r1_pos : 0 < |condAdv r₁ h (w₀, m₀)| := by
    have hne := (hbound a b w₀ m₀ hmem_q1 (hU'_sub hm₀) (hL'_sub (hB_sub hRB2))).1
    exact lt_of_lt_of_le (mul_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 12)
      (Real.rpow_pos_of_pos hRpos deltaConst)) (abs_pos.mpr hne)) hadv_r1_lb
  have hadv_r1_ne : condAdv r₁ h (w₀, m₀) ≠ 0 := abs_pos.mp hadv_r1_pos
  have hp_ne : (p₁ (a, b, (w₀, m₀))).toReal ≠ 0 := hp_pos.ne'
  refine ⟨hp_ne, hadv_r1_ne, ?_⟩
  rw [hp₁_xy]
  have hμ_pos : 0 < (μ (a, b)).toReal := by
    obtain ⟨A', B', _, _, hrect⟩ := hq₁
    have := hrect a b (w₀, m₀)
    by_contra hle
    have h0 : (μ (a, b)).toReal = 0 := le_antisymm (le_of_not_gt hle) ENNReal.toReal_nonneg
    rw [h0, zero_mul, zero_mul] at this; linarith
  have hμy_pos : 0 < (μ.map Prod.snd b).toReal :=
    lt_of_lt_of_le hμ_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply μ Prod.snd (a, b)))
  have hμx_pos : 0 < (μ.map Prod.fst a).toReal :=
    lt_of_lt_of_le hμ_pos (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (PMF.le_map_apply μ Prod.fst (a, b)))
  have hprod_le :
      (condXGivenYM r₁ a b (w₀, m₀) / condXGivenY μ a b) *
      (condYGivenXM r₁ a b (w₀, m₀) / condYGivenX μ a b) *
      ((r₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) ^ I *
      |condAdv r₁ h (w₀, m₀)| ^ (-12 * I / deltaConst) ≤
      (2 : ℝ) ^ (γ * M_val + 3 * I * Real.logb 2 Kmax + 750 * I) := by
    have hym_q_pos : 0 < (margYM q₁ (b, (w₀, m₀))).toReal := by
      rw [margYM_apply_toReal]
      exact lt_of_lt_of_le hq_pos
        (Finset.single_le_sum (f := fun a' : A => (q₁ (a', b, (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a))
    have hxm_q_pos : 0 < (margXM q₁ (a, (w₀, m₀))).toReal := by
      rw [margXM_apply_toReal]
      exact lt_of_lt_of_le hq_pos
        (Finset.single_le_sum (f := fun b' : B => (q₁ (a, b', (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b))
    have hcx_pos : 0 < condXGivenYM q₁ a b (w₀, m₀) := div_pos hq_pos hym_q_pos
    have hcy_pos : 0 < condYGivenXM q₁ a b (w₀, m₀) := div_pos hq_pos hxm_q_pos
    have hpx_pos : 0 < condXGivenY μ a b := div_pos hμ_pos hμy_pos
    have hpy_pos : 0 < condYGivenX μ a b := div_pos hμ_pos hμx_pos
    have hadv_w_pos : 0 < |coordCondAdvW q₁ h a w₀ m₀| :=
      abs_pos.mpr (hbound a b w₀ m₀ hmem_q1 (hU'_sub hm₀) (hL'_sub (hB_sub hRB2))).1
    exact subadd_reduce_algebra hI hγ_lo hγ_hi hKmax_ge1 hGm0_pos hGm0_le hRpos hRle1
      hcx_pos hcy_pos hpx_pos hpy_pos (div_pos hq_pos hp_pos) hadv_w_pos hadv_r1_pos
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (by field_simp [hq_pos.ne', hp_pos.ne'])
      hratio_r1 hratio_x hratio_y hadv_r1_lb
      (hbound a b w₀ m₀ hmem_q1 (hU'_sub hm₀) (hL'_sub (hB_sub hRB2))).2
  have hprod_pos : 0 <
      (condXGivenYM r₁ a b (w₀, m₀) / condXGivenY μ a b) *
      (condYGivenXM r₁ a b (w₀, m₀) / condYGivenX μ a b) *
      ((r₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) ^ I *
      |condAdv r₁ h (w₀, m₀)| ^ (-12 * I / deltaConst) := by
    have hr1_pos : 0 < (r₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem_r1
    have hym_pos : 0 < (margYM r₁ (b, (w₀, m₀))).toReal := by
      rw [margYM_apply_toReal]
      exact lt_of_lt_of_le hr1_pos
        (Finset.single_le_sum (f := fun a' : A => (r₁ (a', b, (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a))
    have hxm_pos : 0 < (margXM r₁ (a, (w₀, m₀))).toReal := by
      rw [margXM_apply_toReal]
      exact lt_of_lt_of_le hr1_pos
        (Finset.single_le_sum (f := fun b' : B => (r₁ (a, b', (w₀, m₀))).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b))
    exact mul_pos (mul_pos (mul_pos
      (div_pos (div_pos hr1_pos hym_pos) (div_pos hμ_pos hμy_pos))
      (div_pos (div_pos hr1_pos hxm_pos) (div_pos hμ_pos hμx_pos)))
      (Real.rpow_pos_of_pos (div_pos hr1_pos hp_pos) I))
      (Real.rpow_pos_of_pos hadv_r1_pos _)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hprod_pos hprod_le
  exact hlog.trans_eq (Real.logb_rpow (by norm_num) (by norm_num))

/-- **Single-coordinate subadditivity reduction (`subadd.tex:185-404`)**:
Given `q₁` rectangular w.r.t. `μ = margXY p₁`, `q₁.support ⊆ p₁.support`, sets `L ⊆ G`
(determined by `w = (a, w₀, m₀)`) and `U` (determined by `m₀`) with `q₁(U) ≥ 1/2`,
`q₁(L | m₀, G) ≥ 1/2` on `U`, and pointwise bound `eqn:subadd2` on `U ∩ L`, there exists a
rectangular distribution `r₁` w.r.t. `μ` with
$$\mathsf{M}_I(r_1, p_1, h) \le \gamma M + 3 I \log_2 \max(1, M / I) + 750 I.$$ -/
theorem subadd_reduce_coord {μ : PMF (A × B)} {p₁ q₁ : PMF (A × B × (W₀ × M₀))}
    (hp₁_xy : margXY p₁ = μ) (hq₁ : IsRectangularDist μ q₁) (hsupp : q₁.support ⊆ p₁.support)
    (h : A → B → Bool) {I γ M_val : ℝ} (hI : 1 ≤ I)
    (hγ_lo : 1 / 3 ≤ γ) (hγ_hi : γ ≤ 2 / 3) (hM_nn : 0 ≤ M_val)
    {G L : Set (A × W₀ × M₀)} {U : Set M₀} (hLG : L ⊆ G)
    (hU_mass : (1 / 2 : ℝ) ≤
      ∑ m₀ : M₀, @ite _ (m₀ ∈ U) (Classical.propDecidable _) ((coordMargM0 q₁ m₀).toReal) (0))
    (hL_mass : ∀ m₀ ∈ U, 0 < (coordMargM0 q₁ m₀).toReal →
      0 < coordProbGivenM0 q₁ G m₀ ∧
      (1 / 2 : ℝ) ≤
        (∑ a : A, ∑ w₀ : W₀, @ite _ ((a, w₀,
          m₀) ∈ L) (Classical.propDecidable _) ((coordMargW q₁ (a, w₀, m₀)).toReal) (0)) /
        (∑ a : A, ∑ w₀ : W₀, @ite _ ((a, w₀,
          m₀) ∈ G) (Classical.propDecidable _) ((coordMargW q₁ (a, w₀, m₀)).toReal) (0)))
    (hbound : ∀ (a : A) (b : B) (w₀ : W₀) (m₀ : M₀),
      (a, b, (w₀, m₀)) ∈ q₁.support → m₀ ∈ U → (a, w₀, m₀) ∈ L →
      coordCondAdvW q₁ h a w₀ m₀ ≠ 0 ∧
      |coordCondAdvW q₁ h a w₀ m₀| ^ (-12 * I / deltaConst) *
        ((q₁ (a, b, (w₀, m₀))).toReal / (p₁ (a, b, (w₀, m₀))).toReal) ^ I *
        (condXGivenYM q₁ a b (w₀, m₀) / condXGivenY μ a b) *
        (condYGivenXM q₁ a b (w₀, m₀) / condYGivenX μ a b) ≤
        (2 : ℝ) ^ (γ * M_val) * ((3 : ℝ) * coordProbGivenM0 q₁ G m₀) ^ (12 * γ * I)) :
    ∃ r₁ : PMF (A × B × (W₀ × M₀)), IsRectangularDist μ r₁ ∧
      marginalInfoDist I r₁ p₁ h ≤
        ((γ * M_val + 3 * I * Real.logb 2 (max 1 (M_val / I)) + 750 * I : ℝ) : EReal) := by
  classical
  have hI_pos : 0 < I := by linarith
  obtain ⟨U', L', hU'_sub, hL'_sub, hU'_pos, hL'_pos, hU'_mass, hL'_mass, hadv_lb⟩ :=
    claim_largeadv hq₁ hsupp h hI hγ_lo hγ_hi hM_nn hLG hU_mass hL_mass hbound
  have hL'_G : L' ⊆ G := fun _ hw => hLG (hL'_sub hw)
  -- Step 3: Bucket `w ∈ L'` by `(sign, ⌊-log₂|adv(w)|⌋₊)` (`eqn:bucketbound`, `eq:B-mone-prop`).
  let K_buck : ℕ := Nat.ceil (M_val / I) + 2
  have hK_pos : 0 < K_buck := by dsimp [K_buck]; omega
  have hK_le : (2 * K_buck : ℝ) ≤ 8 * max 1 (M_val / I) := by
    have hceil : (Nat.ceil (M_val / I) : ℝ) ≤ M_val / I + 1 := by
      have := Nat.ceil_lt_add_one (div_nonneg hM_nn hI_pos.le); linarith
    have hnat : (2 * K_buck : ℝ) = 2 * ((Nat.ceil (M_val / I) : ℝ) + 2) := by
      dsimp [K_buck]; push_cast; ring
    rw [hnat]
    rcases le_or_gt (M_val / I) 1 with hle1 | hgt1
    · have hmax : max 1 (M_val / I) = 1 := max_eq_left hle1
      have hc1 : (Nat.ceil (M_val / I) : ℝ) ≤ 1 := by
        have hc1_nat : Nat.ceil (M_val / I) ≤ 1 := Nat.ceil_le.mpr (by simpa using hle1)
        exact_mod_cast hc1_nat
      rw [hmax]; linarith
    · have hmax : max 1 (M_val / I) = M_val / I := max_eq_right hgt1.le
      rw [hmax]; linarith
  let buckIdx (a : A) (w₀ : W₀) (m₀ : M₀) : Bool × Fin K_buck :=
    (decide (0 ≤ coordCondAdvW q₁ h a w₀ m₀),
     ⟨min (K_buck - 1) (Nat.floor (-Real.logb 2 |coordCondAdvW q₁ h a w₀ m₀|)), by omega⟩)
  -- For each `m₁ = (w₀, m₀)`, pick the heaviest bucket in `L'`.
  let buckMass (w₀ : W₀) (m₀ : M₀) (idx : Bool × Fin K_buck) : ℝ :=
    ∑ a : A, if (a, w₀, m₀) ∈ L' ∧ buckIdx a w₀ m₀ = idx then
      (coordMargW q₁ (a, w₀, m₀)).toReal else 0
  have hbest_ex : ∀ (w₀ : W₀) (m₀ : M₀), ∃ idx : Bool × Fin K_buck,
      ∀ idx', buckMass w₀ m₀ idx' ≤ buckMass w₀ m₀ idx := fun w₀ m₀ => by
    obtain ⟨idx, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Bool × Fin K_buck))
      (buckMass w₀ m₀) Finset.univ_nonempty
    exact ⟨idx, fun idx' => hmax idx' (Finset.mem_univ _)⟩
  choose bestIdx hbestIdx using hbest_ex
  let Bset : Set (A × W₀ × M₀) := { w | w ∈ L' ∧ buckIdx w.1 w.2.1 w.2.2 = bestIdx w.2.1 w.2.2 }
  have hB_L' : Bset ⊆ L' := fun _ hw => hw.1
  have hB_density : ∀ (w₀ : W₀) (m₀ : M₀),
      (∑ a : A, if (a, w₀, m₀) ∈ L' then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) /
        (8 * max 1 (M_val / I)) ≤
      ∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0 := by
    intro w₀ m₀
    have hsum_all : (∑ a : A, if (a, w₀, m₀) ∈ L' then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) =
        ∑ idx : Bool × Fin K_buck, buckMass w₀ m₀ idx := by
      simp only [buckMass]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hL' : (a, w₀, m₀) ∈ L'
      · simp [hL']
      · simp [hL']
    have hcard : (Finset.univ : Finset (Bool × Fin K_buck)).card = 2 * K_buck := by
      simp [Fintype.card_prod]
    have hle_sum : (∑ idx : Bool × Fin K_buck, buckMass w₀ m₀ idx) ≤
        (2 * K_buck : ℝ) * buckMass w₀ m₀ (bestIdx w₀ m₀) := by
      calc
        _ ≤ ∑ _idx : Bool × Fin K_buck, buckMass w₀ m₀ (bestIdx w₀ m₀) :=
          Finset.sum_le_sum fun idx _ => hbestIdx w₀ m₀ idx
        _ = (2 * K_buck : ℝ) * buckMass w₀ m₀ (bestIdx w₀ m₀) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    have hB_eq : (∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) =
        buckMass w₀ m₀ (bestIdx w₀ m₀) := rfl
    rw [hB_eq, hsum_all, div_le_iff₀ (by positivity)]
    have hnn : 0 ≤ buckMass w₀ m₀ (bestIdx w₀ m₀) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    calc
      ∑ idx : Bool × Fin K_buck, buckMass w₀ m₀ idx
        ≤ (2 * K_buck : ℝ) * buckMass w₀ m₀ (bestIdx w₀ m₀) := hle_sum
      _ ≤ (8 * max 1 (M_val / I)) * buckMass w₀ m₀ (bestIdx w₀ m₀) :=
          mul_le_mul_of_nonneg_right hK_le hnn
      _ = buckMass w₀ m₀ (bestIdx w₀ m₀) * (8 * max 1 (M_val / I)) := mul_comm _ _
  -- Advantage preservation inside `Bset` (`eq:B-mone-prop`): for every `(a, w₀, m₀) ∈ Bset`
  -- with `m₀ ∈ U'`, `|E_{q₁(a', b' | m₁, Bset)}[(-1)^h]| ≥ (1/2) * |coordCondAdvW q₁ h a w₀ m₀|`.
  let condAdvB (w₀ : W₀) (m₀ : M₀) : ℝ :=
    (∑ a : A, if (a, w₀, m₀) ∈ Bset then
      (coordMargW q₁ (a, w₀, m₀)).toReal * coordCondAdvW q₁ h a w₀ m₀ else 0) /
    (∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0)
  have hB_adv : ∀ (a : A) (w₀ : W₀) (m₀ : M₀), m₀ ∈ U' → (a, w₀, m₀) ∈ Bset →
      (1 / 2 : ℝ) * |coordCondAdvW q₁ h a w₀ m₀| ≤ |condAdvB w₀ m₀| := by
    intro a w₀ m₀ hm₀ hwB
    set qB := ∑ a' : A, if (a', w₀, m₀) ∈ Bset then (coordMargW q₁ (a', w₀, m₀)).toReal else 0
    have hqB_pos : 0 < qB := by
      have hle : (coordMargW q₁ (a, w₀, m₀)).toReal ≤ qB := by
        calc
          (coordMargW q₁ (a, w₀, m₀)).toReal =
              if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0 := by simp [hwB]
          _ ≤ qB := Finset.single_le_sum
            (f := fun a' : A =>
              if (a', w₀, m₀) ∈ Bset then (coordMargW q₁ (a', w₀, m₀)).toReal else 0)
            (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ a)
      linarith [(hL'_pos _ hwB.1)]
    have hidx_eq : ∀ a', (a', w₀, m₀) ∈ Bset → buckIdx a' w₀ m₀ = buckIdx a w₀ m₀ :=
      fun a' ha' => by
      rw [ha'.2, hwB.2]
    let k0 := (buckIdx a w₀ m₀).2.val
    -- Every `a'` in `Bset` has the same sign AND `2^(-(k0+1)) ≤ |adv(a')| ≤ 2^(-k0)`.
    have hval_bounds : ∀ a', (a', w₀, m₀) ∈ Bset →
        (2 : ℝ) ^ (-(k0 : ℝ) - 1) ≤ |coordCondAdvW q₁ h a' w₀ m₀| ∧
        |coordCondAdvW q₁ h a' w₀ m₀| ≤ (2 : ℝ) ^ (-(k0 : ℝ)) := by
      intro a' ha'
      have hle_M := hadv_lb a' w₀ m₀ hm₀ ha'.1
      have hfloor_lt : Nat.floor (-Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀|) < K_buck := by
        have hlt : -Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀| < (K_buck : ℝ) := by
          have hc : M_val / I ≤ (Nat.ceil (M_val / I) : ℝ) := Nat.le_ceil _
          have : (K_buck : ℝ) = (Nat.ceil (M_val / I) : ℝ) + 2 := by dsimp [K_buck]; push_cast; ring
          linarith
        exact (Nat.floor_lt (by
          have hle1 := abs_coordCondAdvW_le_one q₁ h a' w₀ m₀
          have hpos' : 0 < |coordCondAdvW q₁ h a' w₀ m₀| := by
            have := hadv_lb a' w₀ m₀ hm₀ ha'.1
            have : coordCondAdvW q₁ h a' w₀ m₀ ≠ 0 := by
              -- From `hbound` on any `b` in support!
              have hne_b : ∃ b : B, (a', b, (w₀, m₀)) ∈ q₁.support := by
                by_contra hall; push Not at hall
                have h0 : (coordMargW q₁ (a', w₀, m₀)).toReal = 0 := by
                  rw [coordMargW_apply_toReal]
                  exact Finset.sum_eq_zero fun b _ => by
                    rw [(q₁.apply_eq_zero_iff _).mpr (hall b), ENNReal.toReal_zero]
                linarith [(hL'_pos _ ha'.1)]
              obtain ⟨b, hb⟩ := hne_b
              exact (hbound a' b w₀ m₀ hb (hU'_sub hm₀) (hL'_sub ha'.1)).1
            exact abs_pos.mpr this
          have hlog0 : Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀| ≤ 0 := by
            simpa [Real.logb_one] using Real.logb_le_logb_of_le (by norm_num) hpos' hle1
          linarith)).mpr hlt
      have hk0_eq : k0 = Nat.floor (-Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀|) := by
        have heq := congrArg (fun z => z.2.val) (hidx_eq a' ha')
        dsimp [k0, buckIdx] at heq ⊢
        rw [← heq, min_eq_right (by omega)]
      have hpos' : 0 < |coordCondAdvW q₁ h a' w₀ m₀| := by
        have hne_b : ∃ b : B, (a', b, (w₀, m₀)) ∈ q₁.support := by
          by_contra hall; push Not at hall
          have h0 : (coordMargW q₁ (a', w₀, m₀)).toReal = 0 := by
            rw [coordMargW_apply_toReal]
            exact Finset.sum_eq_zero fun b _ => by
              rw [(q₁.apply_eq_zero_iff _).mpr (hall b), ENNReal.toReal_zero]
          linarith [(hL'_pos _ ha'.1)]
        obtain ⟨b, hb⟩ := hne_b
        exact abs_pos.mpr (hbound a' b w₀ m₀ hb (hU'_sub hm₀) (hL'_sub ha'.1)).1
      have hnn' : 0 ≤ -Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀| := by
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos'
          (abs_coordCondAdvW_le_one q₁ h a' w₀ m₀)
        rw [Real.logb_one] at this; linarith
      have hlo_log : (k0 : ℝ) ≤ -Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀| := by
        rw [hk0_eq]; exact Nat.floor_le hnn'
      have hhi_log : -Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀| < (k0 : ℝ) + 1 := by
        rw [hk0_eq]; exact Nat.lt_floor_add_one _
      constructor
      · calc
          (2 : ℝ) ^ (-(k0 : ℝ) - 1) ≤ (2 : ℝ) ^ (Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀|) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = |coordCondAdvW q₁ h a' w₀ m₀| := Real.rpow_logb (by norm_num) (by norm_num) hpos'
      · calc
          |coordCondAdvW q₁ h a' w₀ m₀| = (2 : ℝ) ^ (Real.logb 2 |coordCondAdvW q₁ h a' w₀ m₀|) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hpos').symm
          _ ≤ (2 : ℝ) ^ (-(k0 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    -- Same sign implies `|∑ c_a' * adv(a')| = ∑ c_a' * |adv(a')|`.
    have hsame_sign : |∑ a' : A, if (a', w₀, m₀) ∈ Bset then
        (coordMargW q₁ (a', w₀, m₀)).toReal * coordCondAdvW q₁ h a' w₀ m₀ else 0| =
        ∑ a' : A, if (a', w₀, m₀) ∈ Bset then
          (coordMargW q₁ (a', w₀, m₀)).toReal * |coordCondAdvW q₁ h a' w₀ m₀| else 0 := by
      by_cases hsign : 0 ≤ coordCondAdvW q₁ h a w₀ m₀
      · have hall_nn : ∀ a', (a', w₀, m₀) ∈ Bset → 0 ≤ coordCondAdvW q₁ h a' w₀ m₀ :=
        fun a' ha' => by
          have := congrArg Prod.fst (hidx_eq a' ha')
          dsimp [buckIdx] at this; exact of_decide_eq_true (this.trans (decide_eq_true hsign))
        rw [abs_of_nonneg (Finset.sum_nonneg fun a' _ => by
          split_ifs with ha'
          · exact mul_nonneg ENNReal.toReal_nonneg (hall_nn a' ha')
          · exact le_rfl)]
        refine Finset.sum_congr rfl fun a' _ => ?_
        split_ifs with ha'
        · rw [abs_of_nonneg (hall_nn a' ha')]
        · rfl
      · have hall_np : ∀ a', (a', w₀, m₀) ∈ Bset → coordCondAdvW q₁ h a' w₀ m₀ ≤ 0 :=
        fun a' ha' => by
          have := congrArg Prod.fst (hidx_eq a' ha')
          dsimp [buckIdx] at this
          exact le_of_not_ge (of_decide_eq_false (this.trans (decide_eq_false hsign)))
        rw [← abs_neg, abs_of_nonneg (by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_nonneg fun a' _ => by
            split_ifs with ha'
            · exact neg_nonneg.mpr
                (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (hall_np a' ha'))
            · simp), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a' _ => ?_
        split_ifs with ha'
        · rw [← mul_neg, abs_of_nonpos (hall_np a' ha')]
        · simp
    unfold condAdvB
    rw [abs_div, hsame_sign, abs_of_pos hqB_pos, le_div_iff₀ hqB_pos]
    calc
      (1 / 2 : ℝ) * |coordCondAdvW q₁ h a w₀ m₀| * qB
        ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k0 : ℝ)) * qB := by
          have h1 := mul_le_mul_of_nonneg_left (hval_bounds a hwB).2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          exact mul_le_mul_of_nonneg_right h1 hqB_pos.le
      _ = (2 : ℝ) ^ (-(k0 : ℝ) - 1) * qB := by
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
      _ = ∑ a' : A, if (a', w₀, m₀) ∈ Bset then
            (coordMargW q₁ (a', w₀, m₀)).toReal * (2 : ℝ) ^ (-(k0 : ℝ) - 1) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ a' : A, if (a', w₀, m₀) ∈ Bset then
            (coordMargW q₁ (a', w₀, m₀)).toReal * |coordCondAdvW q₁ h a' w₀ m₀| else 0 := by
          refine Finset.sum_le_sum fun a' _ => ?_
          split_ifs with ha'
          · exact mul_le_mul_of_nonneg_left (hval_bounds a' ha').1 ENNReal.toReal_nonneg
          · exact le_rfl
  -- Step 4: For each `m₁ = (w₀, m₀)` with `q₁(Bset | m₁) > 0`, maximize `q₁(R | m₁, B)^δ * |adv|`
  -- over rectangular `R_m₁ ⊆ B_m₁ ⊆ A × B` (`eq:def-R`).
  -- Build a PMF `qB_slice w₀ m₀` on `A × B × Unit` for each `(w₀, m₀)` with `q₁(B | m₁) > 0`.
  have hB_slice_ne : ∀ (w₀ : W₀) (m₀ : M₀),
      0 < (∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) →
      ∃ t ∈ ({ t : A × B × Unit | (t.1, w₀, m₀) ∈ Bset ∧ (t.1, t.2.1, (w₀, m₀)) ∈ q₁.support }),
        t ∈ (q₁.map fun t => (t.1, t.2.1, ())).support := by
    intro w₀ m₀ hpos
    by_contra hall; push Not at hall
    have h0 : (∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) =
      0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · rw [coordMargW_apply_toReal]
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hmem : (a, b, (w₀, m₀)) ∈ q₁.support
        · exfalso
          have hsup : (a, b, ()) ∈ (q₁.map fun t => (t.1, t.2.1, ())).support := by
            rw [← pmf_toReal_pos_iff, PMF.map_apply_toReal]
            have hq0 : 0 < (q₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
            exact lt_of_lt_of_le hq0
              ((Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
                (Finset.mem_univ (a, b, (w₀, m₀)))).trans' (by simp))
          exact hall (a, b, ()) ⟨ha, hmem⟩ hsup
        · rw [(q₁.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero]
      · rfl
    linarith
  -- Construct `R_slice w₀ m₀ : Set (A × B × Unit)` maximizing `rectAdvObjective` on the slice
  -- distribution `v(a, b, ()) = q₁(a, b | m₁, Bset)`.
  let sliceDist (w₀ : W₀) (m₀ : M₀)
      (hpos : 0 < ∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) :
      PMF (A × B × Unit) := by
    let denom := ∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0
    refine PMF.ofFintype (fun t => ENNReal.ofReal (if (t.1, w₀, m₀) ∈ Bset then
      (q₁ (t.1, t.2.1, (w₀, m₀))).toReal / denom else 0)) ?_
    have hsum1 : ∑ t : A × B × Unit, (if (t.1, w₀, m₀) ∈ Bset then
        (q₁ (t.1, t.2.1, (w₀, m₀))).toReal / denom else 0) = 1 := by
      rw [Fintype.sum_prod_type]
      have : (∑ a : A, ∑ bu : B × Unit, if (a, w₀, m₀) ∈ Bset then
          (q₁ (a, bu.1, (w₀, m₀))).toReal / denom else 0) = denom / denom := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_unique]
        split_ifs with ha
        · rw [← Finset.sum_div, coordMargW_apply_toReal]
        · simp
      rw [this, div_self hpos.ne']
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
      split_ifs <;> [exact div_nonneg ENNReal.toReal_nonneg hpos.le; exact le_rfl]),
      hsum1, ENNReal.ofReal_one]
  -- Pick maximizing rectangular set `R_m1` for each `(w₀, m₀)` with `q₁(B | m₁) > 0`.
  have hR_ex : ∀ (w₀ : W₀) (m₀ : M₀)
      (hpos : 0 < ∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0),
      ∃ R_m : Set (A × B × Unit), IsRectangularSet R_m ∧
        ∀ Q : Set (A × B × Unit), IsRectangularSet Q →
          rectAdvObjective (sliceDist w₀ m₀ hpos) h deltaConst Q ≤
            rectAdvObjective (sliceDist w₀ m₀ hpos) h deltaConst R_m :=
    fun w₀ m₀ hpos => exists_max_rectAdvObjective (sliceDist w₀ m₀ hpos) h deltaConst
  choose R_slice hR_rect hR_max using hR_ex
  -- Collect `Rset ⊆ A × B × (W₀ × M₀)` and verify `r` (`eqn:rdef`) is a rectangular PMF.
  -- First note: for any `m₀ ∈ U'` and `w₀` with `q₁(L' | m₁) > 0`, `q₁(Bset | m₁) > 0`,
  -- and `R_slice w₀ m₀` has positive mass under `sliceDist w₀ m₀`!
  have hR_pos_mass : ∀ (w₀ : W₀) (m₀ : M₀) (hm₀ : m₀ ∈ U')
      (hBpos : 0 < ∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0),
      ∃ t ∈ R_slice w₀ m₀ hBpos, t ∈ (sliceDist w₀ m₀ hBpos).support := by
    intro w₀ m₀ hm₀ hBpos
    -- `rectAdvObjective ... Set.univ = |condAdvB w₀ m₀| > 0`, so `R_slice` has positive objective!
    have hsome_B : ∃ a : A, (a, w₀, m₀) ∈ Bset := by
      by_contra hall; push Not at hall
      have : (∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [hall a]
      linarith
    obtain ⟨a₀, ha₀⟩ := hsome_B
    have hadv_ne : coordCondAdvW q₁ h a₀ w₀ m₀ ≠ 0 := by
      have hne_b : ∃ b : B, (a₀, b, (w₀, m₀)) ∈ q₁.support := by
        by_contra hall; push Not at hall
        have h0 : (coordMargW q₁ (a₀, w₀, m₀)).toReal = 0 := by
          rw [coordMargW_apply_toReal]
          exact Finset.sum_eq_zero fun b _ => by
            rw [(q₁.apply_eq_zero_iff _).mpr (hall b), ENNReal.toReal_zero]
        linarith [(hL'_pos _ ha₀.1)]
      obtain ⟨b, hb⟩ := hne_b
      exact (hbound a₀ b w₀ m₀ hb (hU'_sub hm₀) (hL'_sub ha₀.1)).1
    have hB_adv_pos : 0 < |condAdvB w₀ m₀| :=
      lt_of_lt_of_le (mul_pos (by norm_num) (abs_pos.mpr hadv_ne)) (hB_adv a₀ w₀ m₀ hm₀ ha₀)
    have hU_obj : 0 < rectAdvObjective (sliceDist w₀ m₀ hBpos) h deltaConst Set.univ := by
      have hneU : ∃ t ∈ (Set.univ : Set (A × B × Unit)), t ∈ (sliceDist w₀ m₀ hBpos).support :=
        let ⟨t, ht⟩ := (sliceDist w₀ m₀ hBpos).support_nonempty; ⟨t, Set.mem_univ _, ht⟩
      simp only [rectAdvObjective_eq, hneU, ↓reduceDIte]
      have h1 : ((sliceDist w₀ m₀ hBpos).toOuterMeasure Set.univ).toReal = 1 := by
        rw [PMF.toOuterMeasure_apply_toReal]; simp [PMF.sum_toReal]
      have hf : (sliceDist w₀ m₀ hBpos).filter Set.univ hneU = sliceDist w₀ m₀ hBpos := by
        ext t; have := PMF.filter_apply_toReal (sliceDist w₀ m₀ hBpos) Set.univ hneU t
        simp only [Set.mem_univ, ↓reduceIte, h1, div_one] at this
        exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp this
      rw [h1, Real.one_rpow, one_mul, hf]
      have heq_adv : expectedCondAdv (sliceDist w₀ m₀ hBpos) h = |condAdvB w₀ m₀| :=
        expectedCondAdv_slice_eq q₁ h Bset w₀ m₀ hBpos (fun a ha => hL'_pos _ ha.1)
          (sliceDist w₀ m₀ hBpos) (fun a b => by
            dsimp [sliceDist]; split_ifs with ha
            · exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hBpos.le)
            · simp)
      rw [heq_adv]; exact hB_adv_pos
    have hR_obj := lt_of_lt_of_le hU_obj (hR_max w₀ m₀ hBpos Set.univ isRectangularSet_univ)
    by_contra hno
    simp only [rectAdvObjective_eq, hno, ↓reduceDIte] at hR_obj
    linarith
  -- Now construct the PMF `r` (`eqn:rdef`, `subadd.tex:293-299`).
  let qU' : ℝ := ∑ m₀ : M₀, if m₀ ∈ U' then (coordMargM0 q₁ m₀).toReal else 0
  have hqU'_pos : 0 < qU' := by linarith
  let qL'm (m₀ : M₀) : ℝ :=
    ∑ a : A, ∑ w₀ : W₀, if (a, w₀, m₀) ∈ L' then (coordMargW q₁ (a, w₀, m₀)).toReal else 0
  have hqL'm_pos : ∀ m₀ ∈ U', 0 < qL'm m₀ := fun m₀ hm₀ => by
    obtain ⟨hG_pos, hL_lb⟩ := hL'_mass m₀ hm₀
    have hqGm_pos : 0 < ∑ a : A, ∑ w₀ : W₀,
        if (a, w₀, m₀) ∈ G then (coordMargW q₁ (a, w₀, m₀)).toReal else 0 :=
      (div_pos_iff_of_pos_right (hU'_pos m₀ hm₀)).mp hG_pos
    have hmul := (le_div_iff₀ hqGm_pos).mp hL_lb
    dsimp [qL'm]; linarith
  let qL'm1 (w₀ : W₀) (m₀ : M₀) : ℝ :=
    ∑ a : A, if (a, w₀, m₀) ∈ L' then (coordMargW q₁ (a, w₀, m₀)).toReal else 0
  let qBm1 (w₀ : W₀) (m₀ : M₀) : ℝ :=
    ∑ a : A, if (a, w₀, m₀) ∈ Bset then (coordMargW q₁ (a, w₀, m₀)).toReal else 0
  let r_fn (t : A × B × (W₀ × M₀)) : ℝ :=
    let a := t.1; let b := t.2.1; let w₀ := t.2.2.1; let m₀ := t.2.2.2
    if hm₀ : m₀ ∈ U' then
      if hBpos : 0 < qBm1 w₀ m₀ then
        let R_m := R_slice w₀ m₀ hBpos
        let qRm := ((sliceDist w₀ m₀ hBpos).toOuterMeasure R_m).toReal
        if (a, b, ()) ∈ R_m ∧ (a, w₀, m₀) ∈ Bset then
          ((coordMargM0 q₁ m₀).toReal / qU') * (qL'm1 w₀ m₀ / qL'm m₀) *
            (((q₁ (a, b, (w₀, m₀))).toReal / qBm1 w₀ m₀) / qRm)
        else 0
      else 0
    else 0
  have hr_nn : ∀ t, 0 ≤ r_fn t := fun ⟨a, b, w₀, m₀⟩ => by
    dsimp [r_fn]
    split_ifs <;> positivity
  have hr_sum : ∑ t : A × B × (W₀ × M₀), r_fn t = 1 := by
    rw [Fintype.sum_prod_type]
    rw [sum_reord_four r_fn]
    have hinner : ∀ m₀ : M₀,
        (∑ w₀ : W₀, ∑ a : A, ∑ b : B, r_fn (a, b, (w₀, m₀))) =
        if m₀ ∈ U' then (coordMargM0 q₁ m₀).toReal / qU' else 0 := fun m₀ => by
      by_cases hm₀ : m₀ ∈ U'
      · simp only [hm₀, ↓reduceIte]
        have hstep_w : ∀ w₀ : W₀,
            (∑ a : A, ∑ b : B, r_fn (a, b, (w₀, m₀))) =
            ((coordMargM0 q₁ m₀).toReal / qU') * (qL'm1 w₀ m₀ / qL'm m₀) := fun w₀ => by
          by_cases hBpos : 0 < qBm1 w₀ m₀
          · have hRpos : 0 <
              ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal :=
              (PMF.toOuterMeasure_toReal_pos_iff _ _).mpr (hR_pos_mass w₀ m₀ hm₀ hBpos)
            have hsum_R : ∑ a : A, ∑ b : B,
                (if (a, b, ()) ∈ R_slice w₀ m₀ hBpos ∧ (a, w₀, m₀) ∈ Bset then
                  (q₁ (a, b, (w₀, m₀))).toReal / qBm1 w₀ m₀ else 0) =
                ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal := by
              rw [PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Fintype.sum_prod_type]
              simp only [Fintype.sum_unique]
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hR : (a, b, ()) ∈ R_slice w₀ m₀ hBpos <;>
                by_cases hB : (a, w₀, m₀) ∈ Bset
              · simp only [sliceDist, PMF.ofFintype_apply, PUnit.default_eq_unit, hR, hB, and_self,
                  ↓reduceIte]
                exact (ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hBpos.le)).symm
              · simp [sliceDist, hR, hB]
              · simp [hR, hB]
              · simp [hR, hB]
            dsimp [r_fn]
            simp only [hm₀, hBpos, ↓reduceDIte]
            calc
              _ = ((coordMargM0 q₁ m₀).toReal / qU') * (qL'm1 w₀ m₀ / qL'm m₀) *
                  ((∑ a : A, ∑ b : B, if (a, b, ()) ∈ R_slice w₀ m₀ hBpos ∧ (a, w₀, m₀) ∈ Bset then
                    (q₁ (a, b, (w₀, m₀))).toReal / qBm1 w₀ m₀ else 0) /
                    ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) := by
                symm
                rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun b _ => ?_
                split_ifs <;> ring
              _ = _ := by rw [hsum_R, div_self hRpos.ne', mul_one]
          · have hqL0 : qL'm1 w₀ m₀ = 0 := by
              have hle := hB_density w₀ m₀
              have hB0 : qBm1 w₀ m₀ = 0 := le_antisymm (le_of_not_gt hBpos)
                (Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              have hnn : 0 ≤ qL'm1 w₀ m₀ :=
                Finset.sum_nonneg fun _ _ => by
                  split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
              dsimp [qL'm1, qBm1] at hB0 hnn ⊢
              rw [hB0] at hle
              have h0' := (div_nonpos_iff.mp hle)
              have hden_pos : (0 : ℝ) < 8 * max 1 (M_val / I) := by positivity
              rcases h0' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
            dsimp [r_fn]
            simp [hm₀, hBpos, hqL0]
        simp_rw [hstep_w]
        rw [← Finset.mul_sum, ← Finset.sum_div]
        have hsum_w : ∑ w₀ : W₀, qL'm1 w₀ m₀ = qL'm m₀ := by
          dsimp [qL'm1, qL'm]; exact Finset.sum_comm
        rw [hsum_w, div_self (hqL'm_pos m₀ hm₀).ne', mul_one]
      · simp [r_fn, hm₀]
    simp_rw [hinner]
    have hdiv_if : ∀ m₀ : M₀,
        (if m₀ ∈ U' then (coordMargM0 q₁ m₀).toReal / qU' else 0) =
        (if m₀ ∈ U' then (coordMargM0 q₁ m₀).toReal else 0) / qU' := fun m₀ => by
      split_ifs <;> simp
    simp_rw [hdiv_if, ← Finset.sum_div]
    have : (∑ m₀ : M₀, if m₀ ∈ U' then (coordMargM0 q₁ m₀).toReal else 0) = qU' := rfl
    rw [this, div_self hqU'_pos.ne']
  let r : PMF (A × B × (W₀ × M₀)) := PMF.ofFintype (fun t => ENNReal.ofReal (r_fn t)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hr_nn t), hr_sum, ENNReal.ofReal_one])
  have hr_apply : ∀ t, (r t).toReal = r_fn t := fun t => by
    rw [PMF.ofFintype_apply]; exact ENNReal.toReal_ofReal (hr_nn t)
  -- Check `IsRectangularDist μ r`.
  have hr_rect : IsRectangularDist μ r := by
    obtain ⟨Aq, Bq, hAq, hBq, hq_eq⟩ := hq₁
    -- For each `(w₀, m₀)` with `hBpos`, `R_slice w₀ m₀` is rectangular: `A_R × B_R`.
    have hR_split : ∀ (w₀ : W₀) (m₀ : M₀) (hBpos : 0 < qBm1 w₀ m₀),
        ∃ (AR : Set (A × Unit)) (BR : Set (B × Unit)),
          ∀ a b, (a, b, ()) ∈ R_slice w₀ m₀ hBpos ↔ (a, ()) ∈ AR ∧ (b, ()) ∈ BR :=
        fun w₀ m₀ hBpos =>
      let ⟨AR, BR, h⟩ := hR_rect w₀ m₀ hBpos; ⟨AR, BR, fun a b => h a b ()⟩
    choose AR BR hARBR using hR_split
    refine ⟨fun a m₁ =>
        if hm₀ : m₁.2 ∈ U' then
          if hBpos : 0 < qBm1 m₁.1 m₁.2 then
            if (a, ()) ∈ AR m₁.1 m₁.2 hBpos ∧ (a, m₁.1, m₁.2) ∈ Bset then
              Aq a m₁ * (((coordMargM0 q₁ m₁.2).toReal / qU') * (qL'm1 m₁.1 m₁.2 / qL'm m₁.2) /
                (qBm1 m₁.1 m₁.2 * ((sliceDist m₁.1 m₁.2 hBpos).toOuterMeasure
                  (R_slice m₁.1 m₁.2 hBpos)).toReal))
            else 0
          else 0
        else 0,
      fun b m₁ =>
        if hm₀ : m₁.2 ∈ U' then
          if hBpos : 0 < qBm1 m₁.1 m₁.2 then
            if (b, ()) ∈ BR m₁.1 m₁.2 hBpos then Bq b m₁ else 0
          else 0
        else 0,
      fun a m₁ => by
        dsimp
        split_ifs with hm₀ hBpos
        · exact mul_nonneg (hAq _ _) (div_nonneg (mul_nonneg
            (div_nonneg ENNReal.toReal_nonneg hqU'_pos.le)
            (div_nonneg (Finset.sum_nonneg fun _ _ => by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              (hqL'm_pos _ hm₀).le))
            (mul_nonneg hBpos.le ENNReal.toReal_nonneg))
        · exact le_rfl
        · exact le_rfl
        · exact le_rfl,
      fun b m₁ => by dsimp; split_ifs <;> [exact hBq _ _; exact le_rfl; exact le_rfl; exact le_rfl],
      fun a b ⟨w₀, m₀⟩ => ?_⟩
    rw [hr_apply]
    dsimp [r_fn]
    by_cases hm₀ : m₀ ∈ U'
    · by_cases hBpos : 0 < qBm1 w₀ m₀
      · simp only [hm₀, hBpos, ↓reduceDIte, hARBR w₀ m₀ hBpos a b]
        by_cases h1 : (a, ()) ∈ AR w₀ m₀ hBpos ∧ (a, w₀, m₀) ∈ Bset <;>
          by_cases h2 : (b, ()) ∈ BR w₀ m₀ hBpos
        · simp only [h1, h2, and_self, ↓reduceIte]
          rw [hq_eq a b (w₀, m₀)]; ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [hm₀, hBpos]
    · simp [hm₀]
  -- Pointwise ratio bound `r(t) / q₁(t) ≤ 128 * max 1 (M_val / I) / (q₁(G|m₀) * q₁(R|m₁,B))`
  -- (`eqn:rqratio`).
  have hr_q_ratio : ∀ (a : A) (b : B) (w₀ : W₀) (m₀ : M₀) (hm₀ : m₀ ∈ U')
      (hBpos : 0 < qBm1 w₀ m₀),
      (a, b, ()) ∈ R_slice w₀ m₀ hBpos → (a, w₀, m₀) ∈ Bset → (a, b, (w₀, m₀)) ∈ q₁.support →
      (r (a, b, (w₀, m₀))).toReal / (q₁ (a, b, (w₀, m₀))).toReal ≤
        128 * max 1 (M_val / I) /
          (coordProbGivenM0 q₁ G m₀ *
            ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) := by
    intro a b w₀ m₀ hm₀ hBpos hR hB hmem
    have hq_pos : 0 < (q₁ (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
    have hRpos : 0 < ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal :=
      (PMF.toOuterMeasure_toReal_pos_iff _ _).mpr (hR_pos_mass w₀ m₀ hm₀ hBpos)
    have hGm0_pos : 0 < coordProbGivenM0 q₁ G m₀ := (hL'_mass m₀ hm₀).1
    rw [hr_apply]; dsimp [r_fn]
    simp only [hm₀, hBpos, hR, hB, and_self, ↓reduceDIte, ↓reduceIte]
    have hrew : ((coordMargM0 q₁ m₀).toReal / qU') * (qL'm1 w₀ m₀ / qL'm m₀) *
        ((q₁ (a, b, (w₀, m₀))).toReal / qBm1 w₀ m₀ /
          ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal) /
        (q₁ (a, b, (w₀, m₀))).toReal =
        (1 / qU') * ((coordMargM0 q₁ m₀).toReal / qL'm m₀) * (qL'm1 w₀ m₀ / qBm1 w₀ m₀) /
          ((sliceDist w₀ m₀ hBpos).toOuterMeasure (R_slice w₀ m₀ hBpos)).toReal := by
      field_simp [hq_pos.ne', hqU'_pos.ne', (hqL'm_pos m₀ hm₀).ne', hBpos.ne', hRpos.ne']
    rw [hrew]
    have h1 : 1 / qU' ≤ 4 := by rw [div_le_iff₀ hqU'_pos]; linarith
    have h2 : (coordMargM0 q₁ m₀).toReal / qL'm m₀ ≤ 4 / coordProbGivenM0 q₁ G m₀ := by
      have hLm := (hL'_mass m₀ hm₀).2
      set qGm := ∑ a' : A, ∑ w' : W₀,
        if (a', w', m₀) ∈ G then (coordMargW q₁ (a', w', m₀)).toReal else 0
      have hqGm_pos : 0 < qGm := (div_pos_iff_of_pos_right (hU'_pos m₀ hm₀)).mp hGm0_pos
      have hmul := (le_div_iff₀ hqGm_pos).mp hLm
      change (coordMargM0 q₁ m₀).toReal / qL'm m₀ ≤ 4 / (qGm / (coordMargM0 q₁ m₀).toReal)
      rw [div_le_div_iff₀ (hqL'm_pos m₀ hm₀) (div_pos hqGm_pos (hU'_pos m₀ hm₀))]
      have hcancel : (coordMargM0 q₁ m₀).toReal * (qGm / (coordMargM0 q₁ m₀).toReal) = qGm :=
        mul_div_cancel₀ _ (hU'_pos m₀ hm₀).ne'
      rw [hcancel]
      dsimp [qL'm] at hmul ⊢
      linarith
    have h3 : qL'm1 w₀ m₀ / qBm1 w₀ m₀ ≤ 8 * max 1 (M_val / I) := by
      rw [div_le_iff₀ hBpos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * max 1 (M_val / I))).mp (hB_density w₀ m₀)
      linarith
    have hmul123 : (1 / qU') * ((coordMargM0 q₁ m₀).toReal / qL'm m₀) * (qL'm1 w₀ m₀ / qBm1 w₀ m₀) ≤
        4 * (4 / coordProbGivenM0 q₁ G m₀) * (8 * max 1 (M_val / I)) := by
      have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      exact mul_le_mul h12 h3 (by positivity) (by positivity)
    have hdivR := div_le_div_of_nonneg_right hmul123 hRpos.le
    refine hdivR.trans_eq ?_
    field_simp [hGm0_pos.ne', hRpos.ne']; ring
  -- Step 5–6: Trim `r` via `subadd_trim_coord` to obtain `r₁ = r | T`.
  exact subadd_trim_coord hp₁_xy hq₁ hsupp h hI hγ_lo hγ_hi hbound hU'_sub hU'_pos hL'_sub
    (fun (_ : A × W₀ × M₀) (hw : _ ∈ Bset) => hw.1) (fun m₀ hm₀ => (hL'_mass m₀ hm₀).1)
    qU' qL'm qL'm1 qBm1 hqU'_pos hqL'm_pos
    (fun w₀ m₀ => Finset.sum_le_sum fun a _ => by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact ENNReal.toReal_nonneg
      · exact le_rfl)
    condAdvB hB_adv sliceDist
    (fun w₀ m₀ hBpos a' b' hB' => by
      dsimp [sliceDist]; simp only [hB', ↓reduceIte]
      exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hBpos.le))
    (fun w₀ m₀ hBpos a' b' hB' => by dsimp [sliceDist]; simp [hB'])
    (fun w₀ m₀ hBpos => expectedCondAdv_slice_eq q₁ h Bset w₀ m₀ hBpos (fun a ha => hL'_pos _ ha.1)
      (sliceDist w₀ m₀ hBpos) (fun a b => by
        dsimp [sliceDist]; split_ifs with ha
        · exact ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hBpos.le)
        · simp))
    R_slice hR_rect hR_max hR_pos_mass r hr_rect
    (fun a b w₀ m₀ hmem => by
      have hr_pos : 0 < (r (a, b, (w₀, m₀))).toReal := (pmf_toReal_pos_iff _ _).mpr hmem
      rw [hr_apply] at hr_pos
      have hm₀ : m₀ ∈ U' := by by_contra hc; simp [r_fn, hc] at hr_pos
      have hBpos : 0 < qBm1 w₀ m₀ := by by_contra hc; simp [r_fn, hm₀, hc] at hr_pos
      have hRB : (a, b, ()) ∈ R_slice w₀ m₀ hBpos ∧ (a, w₀, m₀) ∈ Bset := by
        by_contra hc; dsimp [r_fn] at hr_pos; simp [hm₀, hBpos, hc] at hr_pos
      have hmem_q1 : (a, b, (w₀, m₀)) ∈ q₁.support := by
        by_contra hc
        have hq0 : (q₁ (a, b, (w₀, m₀))).toReal = 0 := by
          rw [(q₁.apply_eq_zero_iff _).mpr hc, ENNReal.toReal_zero]
        dsimp [r_fn] at hr_pos; simp [hm₀, hBpos, hRB.1, hRB.2, hq0] at hr_pos
      exact ⟨hm₀, hBpos, hRB.1, hRB.2, hmem_q1⟩)
    (fun a b w₀ m₀ hm₀ hBpos hR hB => by
      rw [hr_apply]; dsimp [r_fn]
      simp only [hm₀, hBpos, hR, hB, and_self, ↓reduceDIte, ↓reduceIte])
    (fun a b w₀ m₀ hm₀ hBpos hnot => by
      rw [hr_apply]; dsimp [r_fn]; simp only [hm₀, hBpos, hnot, ↓reduceDIte, ↓reduceIte])
    hr_q_ratio

end SubaddReduce

end Papers.arxiv_2312_03076
