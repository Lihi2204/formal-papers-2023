module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Anastasios Kyrillidis,
   "Provable Accelerated Convergence of Nesterov's Momentum for Deep ReLU Neural Networks",
   arXiv:2306.08109 (v1), https://arxiv.org/abs/2306.08109. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08109.DeepReluBounds

import PaperLib.Probability.RandomMatrix.ReluFeatureConcentration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Accelerated Convergence of Nesterov's Momentum for Deep ReLU Networks (Full Space)

Deterministic good-event verification (`dnnSubspace_nesterov_of_goodEvent`,
`dnnRot_nesterov_of_goodEvent`), Appendix E.2 finite union bound
(`dnn_nesterov_convergence_of_tail`), unconditional Theorem 5 (`dnn_nesterov_convergence`),
unconditional `n = 1` Theorem 5
(`dnn_nesterov_convergence_single_sample`), and non-degenerate witnesses
(`exists_dnn_nesterov_single_sample_witness`, `exists_dnn_nesterov_two_sample_witness`) for
`arXiv:2306.08109v1` under standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2306_08109

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Appendix E.2 Good-Event Verification (Subspace and Full-Space Unconstrained) -/

private lemma goodEvent_norm_bounds {L n dOut m : ℕ} {dims : Fin (L + 1) → ℕ}
    {cMin cMax δX cY cM δ cAlpha : ℝ}
    (hL : 1 ≤ L) (hcY : 0 < cY) (hcM : 1 ≤ cM) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcAlpha : 0 < cAlpha)
    (hn : 1 ≤ n) (hd0 : 1 ≤ dims 0) (hm : max (dims 0) dOut ≤ m)
    (hMid : ∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m)
    (hLast : cM * m ≤ dims (Fin.last L))
    {X : Matrix (Fin n) (Fin (dims 0)) ℝ} {Y : Matrix (Fin n) (Fin dOut) ℝ}
    (hX : ProbabilityTheory.HasNonDegenerateDataRows cMin cMax δX X)
    (hY : ‖Y‖ ≤ cY * Real.sqrt (n * dOut))
    (hWidth : dnnWidthConst L cMax cY cM δ * (max cAlpha⁻¹ 1) ^ 9 * (n : ℝ) ^ (9 / 2 : ℝ) *
      (m : ℝ) ^ 2 ≤ dims (Fin.last L))
    {W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    {WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ}
    (hW₀_spec : ∀ l : Fin L, (W₀ l).spectralNorm ≤ (Real.sqrt (dims l.castSucc))⁻¹ *
      (Real.sqrt (dims l.castSucc) + Real.sqrt (dims l.succ) + dnnTailU L δ))
    (hWOut₀_spec : WOut₀.spectralNorm ≤ (dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ)) *
      (Real.sqrt (dims (Fin.last L)) + Real.sqrt dOut + dnnTailU L δ))
    (hα₀_lb : cAlpha * Real.sqrt (dims (Fin.last L)) ≤
      (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)) :
    let lam := dnnLam dims m cM δ; let lamMin := dnnLamMin L cM δ
    let lamOut := dnnLamOut dims δ; let u := dnnTailU L δ
    let K := 2 * (2 + u) * Real.sqrt cM; let A := max cAlpha⁻¹ 1
    let sD := Real.sqrt (dims (Fin.last L)); let qD := (dims (Fin.last L) : ℝ) ^ (1 / 4 : ℝ)
    let sn := Real.sqrt n
    0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1) ∧
    0 < lamMin ∧ 0 < lamOut ∧ (∀ l, lamMin ≤ lam l) ∧
    (∀ l, (W₀ l).spectralNorm ≤ lam l / 2) ∧ WOut₀.spectralNorm ≤ lamOut / 2 ∧
    0 ≤ u ∧ 2 * (2 + u) ≤ lamMin ∧ 4 ≤ lamMin ∧
    lamOut = 2 * (2 + u) * qD⁻¹ ∧ lamOut / lamMin ≤ qD⁻¹ ∧
    ‖X‖ * (∏ l, lam l) ≤ cMax * K ^ L * sn * sD ∧
    ‖X‖ * ((∏ l, lam l) * lamOut) ≤ cMax * K ^ L * 2 * (2 + u) * sn * qD ∧
    ‖Y‖ ≤ cY * sn * qD ∧
    (∀ {w : ℝ}, w ≤ dnnWidthConst L cMax cY cM δ →
      w * A ^ 9 * (n : ℝ) ^ 4 * sn * (m : ℝ) ^ 2 ≤ dims (Fin.last L)) := by
  intro lam lamMin lamOut u K A sD qD sn
  have ⟨hcMin, hcMax, _⟩ := (hasNonDegenerateDataRows_iff.mp hX).1
  have hcMax_pos : 0 < cMax := hcMin.trans_le hcMax
  have hm_ge1 : 1 ≤ m := le_trans hd0 ((le_max_left _ _).trans hm)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hd0_pos : (0 : ℝ) < dims 0 := by exact_mod_cast hd0
  have hD_ge1 : (1 : ℝ) ≤ dims (Fin.last L) :=
    ((show (1 : ℝ) ≤ m by exact_mod_cast hm_ge1).trans
      (le_mul_of_one_le_left hm_pos.le hcM)).trans hLast
  have hD_pos : (0 : ℝ) < dims (Fin.last L) := by linarith
  have hα₀_pos : 0 < (Matrix.reluFeatureLayer X W₀).singularValue (n - 1) :=
    lt_of_lt_of_le (mul_pos hcAlpha (Real.sqrt_pos.mpr hD_pos)) hα₀_lb
  have ⟨hlamMin_ge2u, hlamMin_ge4⟩ := dnnLamMin_bounds hL hcM hδ0 hδ1
  have hlamMin_pos : 0 < lamMin := by linarith
  have hu_nn : 0 ≤ u := (dnnTailU_pos hL hδ0 hδ1).le
  have hlamOut_pos : 0 < lamOut := by dsimp [lamOut]; rw [dnnLamOut_def]; positivity
  have hlam_ge : ∀ l, lamMin ≤ lam l := dnnLamMin_le_dnnLam hL hd0 hm hcM hLast hδ0 hδ1
  have hW₀ : ∀ l, (W₀ l).spectralNorm ≤ lam l / 2 :=
    spectralNorm_le_dnnLam_half hL hd0 hm hcM hMid hLast hδ0 hδ1 hW₀_spec
  have hWOut₀ : WOut₀.spectralNorm ≤ lamOut / 2 :=
    spectralNorm_le_dnnLamOut_half hL hd0 hm hcM hLast hδ0 hδ1 hWOut₀_spec
  have hprod_pos : 0 < ∏ l, lam l := Finset.prod_pos fun l _ ↦ hlamMin_pos.trans_le (hlam_ge l)
  have hA_ge1 : 1 ≤ A := le_max_right _ _
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD_pos
  have hqD_pos : 0 < qD := Real.rpow_pos_of_pos hD_pos _
  have hsD_sq : sD ^ 2 = dims (Fin.last L) := Real.sq_sqrt hD_pos.le
  have hqD_sq : qD ^ 2 = sD := by
    dsimp only [qD, sD]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hlamOut_eq : lamOut = 2 * (2 + u) * qD⁻¹ := by
    dsimp only [lamOut, qD, u]; rw [dnnLamOut_def, Real.rpow_neg hD_pos.le]
  have hlamOut_div : lamOut / lamMin ≤ qD⁻¹ := by
    rw [hlamOut_eq]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hlamMin_ge2u).trans_eq ?_
    dsimp only [u]; field_simp [(by positivity : 2 + dnnTailU L δ ≠ 0)]
  have hlam_prod : ∏ l, lam l ≤ K ^ L * (sD / Real.sqrt (dims 0)) := by
    dsimp only [lam, K, sD, u]
    simpa [Real.sqrt_div (Nat.cast_nonneg _)] using prod_dnnLam_le hL hd0 hm hcM hLast hδ0 hδ1
  have hXprod_le : ‖X‖ * (∏ l, lam l) ≤ cMax * K ^ L * sn * sD :=
    (mul_le_mul (frobenius_norm_le_of_nonDegenerateDataRows hX) hlam_prod
      hprod_pos.le (by positivity)).trans_eq
      (by dsimp only [sn]; field_simp [(Real.sqrt_pos.mpr hd0_pos).ne'])
  have hsqD : sD * qD⁻¹ = qD := by rw [← hqD_sq]; field_simp [hqD_pos.ne']
  have hXprod_out : ‖X‖ * ((∏ l, lam l) * lamOut) ≤ cMax * K ^ L * 2 * (2 + u) * sn * qD :=
    ((le_of_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hXprod_le hlamOut_pos.le)).trans_eq
      (by rw [hlamOut_eq, show cMax * K ^ L * sn * sD * (2 * (2 + u) * qD⁻¹) =
        cMax * K ^ L * 2 * (2 + u) * sn * (sD * qD⁻¹) by ring, hsqD])
  have hcw_split : ∀ {w : ℝ}, w ≤ dnnWidthConst L cMax cY cM δ →
      w * A ^ 9 * (n : ℝ) ^ 4 * sn * (m : ℝ) ^ 2 ≤ dims (Fin.last L) := fun {w} hw ↦ by
    have hn92 : (n : ℝ) ^ (9 / 2 : ℝ) = (n : ℝ) ^ 4 * sn := by
      rw [show (9 / 2 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add hn_pos,
        Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hw' : dnnWidthConst L cMax cY cM δ * A ^ 9 * (n : ℝ) ^ 4 * sn * (m : ℝ) ^ 2 ≤
        dims (Fin.last L) := by rw [hn92] at hWidth; exact (le_of_eq (by ring)).trans hWidth
    exact (by gcongr : w * A ^ 9 * (n : ℝ) ^ 4 * sn * (m : ℝ) ^ 2 ≤ _).trans hw'
  have hm2_le_D : (m : ℝ) ^ 2 ≤ dims (Fin.last L) := by
    have h1 : (1 : ℝ) ≤ A ^ 9 * (n : ℝ) ^ 4 * sn :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA_ge1)
        (one_le_pow₀ hn_ge1)) (Real.one_le_sqrt.mpr hn_ge1)
    exact ((le_mul_of_one_le_left (sq_nonneg _) h1).trans_eq (by ring)).trans
      (hcw_split (one_le_dnnWidthConst L cMax cY cM δ))
  have hrt_m : Real.sqrt m ≤ qD := (sq_le_sq₀ (Real.sqrt_nonneg _) hqD_pos.le).mp <| by
    rw [Real.sq_sqrt hm_pos.le, hqD_sq]
    exact (sq_le_sq₀ hm_pos.le hsD_pos.le).mp (by rw [hsD_sq]; exact hm2_le_D)
  have hY_le : ‖Y‖ ≤ cY * sn * qD := calc
    ‖Y‖ ≤ cY * Real.sqrt (n * dOut) := hY
    _ = cY * sn * Real.sqrt dOut := by rw [Real.sqrt_mul hn_pos.le]; ring
    _ ≤ cY * sn * qD := mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (by exact_mod_cast (le_max_right _ _).trans hm)).trans hrt_m)
        (by positivity)
  exact ⟨hα₀_pos, hlamMin_pos, hlamOut_pos, hlam_ge, hW₀, hWOut₀, hu_nn, hlamMin_ge2u,
    hlamMin_ge4, hlamOut_eq, hlamOut_div, hXprod_le, hXprod_out, hY_le, hcw_split⟩

private lemma goodEvent_verify_R1234 {L n dOut m : ℕ} {dims : Fin (L + 1) → ℕ}
    {cMin cMax δX cY cM δ cAlpha : ℝ}
    (hL : 1 ≤ L) (hcY : 0 < cY) (hcM : 1 ≤ cM) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcAlpha : 0 < cAlpha)
    (hn : 1 ≤ n) (hd0 : 1 ≤ dims 0) (hdOut : 1 ≤ dOut) (hm : max (dims 0) dOut ≤ m)
    (hMid : ∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m)
    (hLast : cM * m ≤ dims (Fin.last L))
    {X : Matrix (Fin n) (Fin (dims 0)) ℝ} {Y : Matrix (Fin n) (Fin dOut) ℝ}
    (hX : ProbabilityTheory.HasNonDegenerateDataRows cMin cMax δX X)
    (hY : ‖Y‖ ≤ cY * Real.sqrt (n * dOut))
    (hWidth : dnnWidthConst L cMax cY cM δ * (max cAlpha⁻¹ 1) ^ 9 * (n : ℝ) ^ (9 / 2 : ℝ) *
      (m : ℝ) ^ 2 ≤ dims (Fin.last L))
    {W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    {WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ}
    (hW₀_spec : ∀ l : Fin L, (W₀ l).spectralNorm ≤ (Real.sqrt (dims l.castSucc))⁻¹ *
      (Real.sqrt (dims l.castSucc) + Real.sqrt (dims l.succ) + dnnTailU L δ))
    (hWOut₀_spec : WOut₀.spectralNorm ≤ (dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ)) *
      (Real.sqrt (dims (Fin.last L)) + Real.sqrt dOut + dnnTailU L δ))
    (hLoss₀ : ‖Matrix.reluNetOutput X W₀ WOut₀‖ ^ 2 < 4 / δ * cMax ^ 2 * n)
    (hα₀_lb : cAlpha * Real.sqrt (dims (Fin.last L)) ≤
      (Matrix.reluFeatureLayer X W₀).singularValue (n - 1))
    {b1_use b2_use G₁ G₂ : ℝ}
    (hb1_ge : Real.sqrt (L + 1 : ℕ) * cMax * (2 * (2 + dnnTailU L δ) * Real.sqrt cM) ^ L ≤
      b1_use)
    (hb1_le : b1_use ≤
      3 * Real.sqrt (L + 1 : ℕ) * cMax * (2 * (2 + dnnTailU L δ) * Real.sqrt cM) ^ L)
    (hb2_nn : 0 ≤ b2_use)
    (hb2_le : b2_use ≤
      2 * (8 * cMax * (2 * (2 + dnnTailU L δ) * Real.sqrt cM) ^ L * (2 + dnnTailU L δ) + cY) *
        (Real.sqrt (L + 1 : ℕ) * cMax * (2 * (2 + dnnTailU L δ) * Real.sqrt cM) ^ L))
    (hG₁_sq : G₁ ^ 2 ≤ b1_use ^ 2 * n * Real.sqrt (dims (Fin.last L)))
    (hG₂_sq : G₂ ^ 2 ≤ b2_use ^ 2 * n ^ 2 * (dims (Fin.last L) * Real.sqrt (dims (Fin.last L)))) :
    let lam := dnnLam dims m cM δ; let lamMin := dnnLamMin L cM δ
    let lamOut := dnnLamOut dims δ
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let μ := α₀ ^ 2 / 2; let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2
    let κ := conditionNumber L₁ μ; let η := nesterovConstC / L₁
    let β := nesterovBeta κ nesterovConstC
    let Rx := ENNReal.ofReal (lamOut / 2)
    let Ru := ENNReal.ofReal (lamMin / 2 * min 1
      (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))
    G₁ ^ 4 ≤ nesterovConstC₁ * μ ^ 2 / (1 * (1 + 1) ^ 2) * ((1 - β) / (1 + β)) ^ 3 ∧
    G₁ ^ 2 * G₂ ^ 2 ≤
      nesterovConstC₂ * μ ^ 3 / (1 * (1 + 1) * Real.sqrt κ) * ((1 - β) / (1 + β)) ^ 2 ∧
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ * Real.sqrt (η * (1 + 1) / (1 - β)) *
      Real.sqrt (dnnLoss X Y W₀ WOut₀)) ≤ Rx ∧
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt (dnnLoss X Y W₀ WOut₀)) ≤ ENNReal.ofReal (lamOut / 2) ∧
    ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 / (μ * β * (1 - β) ^ 3)) *
      Real.sqrt (dnnLoss X Y W₀ WOut₀)) ≤ Ru := by
  intro lam lamMin lamOut α₀ μ L₁ κ η β Rx Ru
  obtain ⟨hα₀_pos, hlamMin_pos, hlamOut_pos, hlam_ge, hW₀, _, hu_nn, _, hlamMin_ge4, hlamOut_eq, _,
    hXprod_le, _, hY_le, hcw_split⟩ := goodEvent_norm_bounds hL hcY hcM hδ0 hδ1 hcAlpha hn hd0
      hm hMid hLast hX hY hWidth hW₀_spec hWOut₀_spec hα₀_lb
  have ⟨hcMin, hcMax, _⟩ := (hasNonDegenerateDataRows_iff.mp hX).1
  have hcMax_pos : 0 < cMax := hcMin.trans_le hcMax
  have hm_ge1 : 1 ≤ m := le_trans hd0 ((le_max_left _ _).trans hm)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_ge1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hD_ge1 : (1 : ℝ) ≤ dims (Fin.last L) :=
    ((show (1 : ℝ) ≤ m by exact_mod_cast hm_ge1).trans
      (le_mul_of_one_le_left hm_pos.le hcM)).trans hLast
  have hD_pos : (0 : ℝ) < dims (Fin.last L) := by linarith
  have hprod_pos : 0 < ∏ l, lam l := Finset.prod_pos fun l _ ↦ hlamMin_pos.trans_le (hlam_ge l)
  have ⟨_, _, hX_pos⟩ := pos_and_le_width_of_singularValue_reluFeatureLayer_pos hα₀_pos
  have hL₁_pos : 0 < L₁ := by dsimp [L₁]; positivity
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hα₀_ub : α₀ ≤ ‖X‖ * ∏ l, lam l := by
    have h1 : α₀ ≤ (Matrix.reluFeatureLayer X W₀).spectralNorm := by
      dsimp only [α₀]; rw [← Matrix.singularValue_zero_eq_spectralNorm]
      exact Matrix.singularValue_antitone _ (Nat.zero_le _)
    exact h1.trans <| (Matrix.spectralNorm_le_frobenius_norm _).trans <|
      Matrix.frobenius_norm_reluFeatureLayer_le_of_spectralNorm_le X fun l ↦
        (hW₀ l).trans (by linarith [hlamMin_pos.trans_le (hlam_ge l)])
  have hκ_ge1 : 1 ≤ κ := by
    have hsq := pow_le_pow_left₀ (Matrix.singularValue_nonneg _ _) hα₀_ub 2; rw [mul_pow] at hsq
    dsimp only [κ]; rw [conditionNumber_def]
    exact (one_le_div hμ_pos).mpr (by dsimp [L₁, μ]; linarith)
  set u := dnnTailU L δ; set K := 2 * (2 + u) * Real.sqrt cM; set A := max cAlpha⁻¹ 1
  have hA_ge1 : 1 ≤ A := le_max_right _ _
  have hA_inv : A⁻¹ ≤ cAlpha := (inv_le_comm₀ (by positivity) hcAlpha).mpr (le_max_left _ _)
  set sD := Real.sqrt (dims (Fin.last L)); set qD := (dims (Fin.last L) : ℝ) ^ (1 / 4 : ℝ)
  set sn := Real.sqrt n
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD_pos
  have hqD_pos : 0 < qD := Real.rpow_pos_of_pos hD_pos _
  have hsn_sq : sn ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hsD_sq : sD ^ 2 = dims (Fin.last L) := Real.sq_sqrt hD_pos.le
  have hqD_sq : qD ^ 2 = sD := by
    dsimp only [qD, sD]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  set cK := 2 * cMax ^ 2 * K ^ (2 * L); set cLoss := 4 / δ * cMax ^ 2 + cY ^ 2
  set b1_base := Real.sqrt (L + 1 : ℕ) * cMax * K ^ L
  set b1_rot := 3 * Real.sqrt (L + 1 : ℕ) * cMax * K ^ L
  set b2_rot := 2 * (8 * cMax * K ^ L * (2 + u) + cY) * (Real.sqrt (L + 1 : ℕ) * cMax * K ^ L)
  have hcK_pos : 0 < cK := by have := Real.one_le_sqrt.mpr hcM; positivity
  have hcLoss_pos : 0 < cLoss := by positivity
  have hb1_base_pos : 0 < b1_base := by have := Real.one_le_sqrt.mpr hcM; positivity
  have hb1_pos : 0 < b1_use := lt_of_lt_of_le hb1_base_pos hb1_ge
  have hα₀_ge_A : A⁻¹ * sD ≤ α₀ := (mul_le_mul_of_nonneg_right hA_inv hsD_pos.le).trans hα₀_lb
  have hμ_ge : A⁻¹ ^ 2 / 2 * dims (Fin.last L) ≤ μ := by
    have hsq := pow_le_pow_left₀ (by positivity) hα₀_ge_A 2
    rw [mul_pow, hsD_sq] at hsq; dsimp only [μ]; linarith
  have hL₁_le : L₁ ≤ (cK / 2) * n * dims (Fin.last L) := by
    have hsq := pow_le_pow_left₀ (by positivity) hXprod_le 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hsn_sq, hsD_sq, ← pow_mul] at hsq
    dsimp only [L₁, cK]; rw [mul_comm L 2] at hsq; linarith only [hsq]
  have hsκ_le : Real.sqrt κ ≤ Real.sqrt cK * A * sn := by
    have hκ_le : κ ≤ cK * A ^ 2 * n := by
      dsimp only [κ]; rw [conditionNumber_def, div_le_iff₀ hμ_pos]
      exact hL₁_le.trans <| (le_of_eq (by field_simp [(by positivity : A ≠ 0)])).trans
        (mul_le_mul_of_nonneg_left hμ_ge (by positivity))
    exact (Real.sqrt_le_sqrt hκ_le).trans_eq <| by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
  have hsc_eq : Real.sqrt nesterovConstC = 1 / 400 := by
    rw [nesterovConstC_def, show (1 / 20 : ℝ) ^ 4 = (1 / 400 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨hβ_ge, hβ_lt, _, _, _, _, _, _⟩ :=
    nesterovBeta_bounds hκ_ge1 nesterovConstC_pos (by rw [hsc_eq]; norm_num)
  have h1mβ_ge : 1 / (250 * Real.sqrt κ) ≤ 1 - β := by
    have h85 := one_sub_nesterovBeta_ge_8_5 hκ_ge1 nesterovConstC_pos (by rw [hsc_eq])
    rw [hsc_eq] at h85; exact h85.trans_eq' (by ring)
  have hrat_ge : 1 / (500 * Real.sqrt κ) ≤ (1 - β) / (1 + β) :=
    (show 1 / (500 * Real.sqrt κ) = (1 / (250 * Real.sqrt κ)) / 2 by ring).trans_le
      (div_le_div₀ (by positivity) h1mβ_ge (by linarith) (by linarith))
  have hsκ_pos : 0 < Real.sqrt κ := zero_lt_one.trans_le (Real.one_le_sqrt.mpr hκ_ge1)
  have h1mβ_inv : (1 - β)⁻¹ ≤ 250 * Real.sqrt cK * A * sn :=
    ((inv_anti₀ (by positivity) h1mβ_ge).trans_eq (by field_simp)).trans
      ((mul_le_mul_of_nonneg_left hsκ_le (by positivity)).trans_eq (by ring))
  have hloss₀_nn : 0 ≤ dnnLoss X Y W₀ WOut₀ := by rw [dnnLoss_def]; positivity
  have hloss₀_le : dnnLoss X Y W₀ WOut₀ ≤ cLoss * n * m := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Matrix.reluNetOutput X W₀ WOut₀) Y) 2
    have htri : ‖Matrix.reluNetOutput X W₀ WOut₀ - Y‖ ^ 2 / 2 ≤
        ‖Matrix.reluNetOutput X W₀ WOut₀‖ ^ 2 + ‖Y‖ ^ 2 := by
      nlinarith only [h2, sq_nonneg (‖Matrix.reluNetOutput X W₀ WOut₀‖ - ‖Y‖)]
    have hY_sq' : ‖Y‖ ^ 2 ≤ cY ^ 2 * n * dOut :=
      (pow_le_pow_left₀ (norm_nonneg _) hY 2).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring)
    have hdOut_m_r : (dOut : ℝ) ≤ m := by exact_mod_cast (le_max_right _ _).trans hm
    have h1_m : (1 : ℝ) ≤ m := by exact_mod_cast hm_ge1
    rw [dnnLoss_def]
    exact htri.trans <| (add_le_add (hLoss₀.le.trans (le_mul_of_one_le_right (by positivity) h1_m))
      (hY_sq'.trans (mul_le_mul_of_nonneg_left hdOut_m_r (by positivity)))).trans_eq
      (by dsimp [cLoss]; ring)
  have hlamOut_lb : 4 * sD⁻¹ ≤ (lamOut / 2) ^ 2 := by
    dsimp only [lamOut]; rw [hlamOut_eq, ← hqD_sq]
    calc 4 * (qD ^ 2)⁻¹ = 2 ^ 2 * qD⁻¹ ^ 2 := by ring
      _ ≤ (2 + u) ^ 2 * qD⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hu_nn]) (by positivity)
      _ = (2 * (2 + u) * qD⁻¹ / 2) ^ 2 := by ring
  have hc_pos := nesterovConstC_pos
  have hC₁_pos := nesterovConstC₁_pos
  have hC₂_pos := nesterovConstC₂_pos
  have hb1_le' : b1_use ≤ b1_rot := hb1_le
  have hb2_le' : b2_use ≤ b2_rot := hb2_le
  have hcw1_le : 16 * 500 ^ 3 * cK * Real.sqrt cK * b1_use ^ 4 / nesterovConstC₁ ≤
      dnnWidthConst L cMax cY cM δ := by
    have h0 : 16 * 500 ^ 3 * cK * Real.sqrt cK * b1_use ^ 4 / nesterovConstC₁ ≤
        16 * 500 ^ 3 * cK * Real.sqrt cK * b1_rot ^ 4 / nesterovConstC₁ := by gcongr
    refine h0.trans ?_
    rw [dnnWidthConst_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hcw2_le : 16 * 500 ^ 2 * cK * Real.sqrt cK * b1_use ^ 2 * b2_use ^ 2 / nesterovConstC₂ ≤
      dnnWidthConst L cMax cY cM δ := by
    have h0 : 16 * 500 ^ 2 * cK * Real.sqrt cK * b1_use ^ 2 * b2_use ^ 2 / nesterovConstC₂ ≤
        16 * 500 ^ 2 * cK * Real.sqrt cK * b1_rot ^ 2 * b2_rot ^ 2 / nesterovConstC₂ := by gcongr
    refine h0.trans ?_
    rw [dnnWidthConst_def]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hcw3_le : ((36 / nesterovConstC) ^ 2 * 1000 * nesterovConstC * Real.sqrt cK * cLoss / 4) ^
      2 ≤ dnnWidthConst L cMax cY cM δ := by
    rw [dnnWidthConst_def]
    exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  set m4_use := (36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK * Real.sqrt cK *
    b1_use ^ 2 * cLoss
  set m4_rot := (36 / nesterovConstC) ^ 2 * nesterovConstC * 128 * 250 ^ 3 * cK * Real.sqrt cK *
    b1_rot ^ 2 * cLoss
  have hm4_nn : 0 ≤ m4_use := by dsimp [m4_use]; positivity
  have hm4_le : m4_use ≤ m4_rot := by dsimp [m4_use, m4_rot]; gcongr
  have hcw4_1_le : m4_use / 4 ≤ dnnWidthConst L cMax cY cM δ := by
    refine (div_le_div_of_nonneg_right hm4_le (by norm_num)).trans <|
      (le_max_left (m4_rot / 4) (m4_rot * b1_rot ^ 2)).trans ?_
    rw [dnnWidthConst_def]
    exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hcw4_le : max (m4_use / 4) (m4_use * b1_use ^ 2) ≤ dnnWidthConst L cMax cY cM δ := by
    have h0 : max (m4_use / 4) (m4_use * b1_use ^ 2) ≤
        max (m4_rot / 4) (m4_rot * b1_rot ^ 2) :=
      max_le_max (div_le_div_of_nonneg_right hm4_le (by norm_num)) (by gcongr)
    refine h0.trans ?_
    rw [dnnWidthConst_def]
    exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have hR₁ := goodEvent_R1 hsκ_pos hcK_pos hA_ge1 hn_ge1 (by exact_mod_cast hm_ge1)
    hD_pos hG₁_sq hμ_ge hsκ_le hrat_ge (hcw_split hcw1_le)
  have hR₂ := goodEvent_R2 hsκ_pos hcK_pos (by exact_mod_cast hm_ge1) hD_pos
    (zero_lt_one.trans_le hA_ge1) hn_pos hG₁_sq hG₂_sq hμ_ge hsκ_le hrat_ge (hcw_split hcw2_le)
  have hR₃ := goodEvent_R3 hL₁_pos hμ_pos hκ_ge1 (by linarith only [hβ_lt]) hlamOut_pos.le hcK_pos
    hcLoss_pos hloss₀_nn hA_ge1 hn_ge1 (by exact_mod_cast hm_ge1) hD_pos rfl rfl hloss₀_le hμ_ge
    h1mβ_inv hlamOut_lb (hcw_split hcw3_le)
  have hR₄_lam := goodEvent_R4_lamOut_half hL₁_pos hμ_pos hκ_ge1 hβ_ge hβ_lt hcK_pos hcLoss_pos
    hb1_pos hloss₀_nn hlamOut_pos.le hA_ge1 hn_ge1 (by exact_mod_cast hm_ge1) hD_ge1 rfl rfl
    hG₁_sq hloss₀_le hμ_ge h1mβ_inv hlamOut_lb (hcw_split hcw4_1_le)
  have hμ2_eq : Real.sqrt (2 * μ) = α₀ := by
    dsimp only [μ]; rw [show 2 * (α₀ ^ 2 / 2) = α₀ ^ 2 by ring, Real.sqrt_sq hα₀_pos.le]
  have hden_le : 2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l ≤ 2 * b1_use * sn * sD := by
    have h0 : 2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l ≤ 2 * b1_base * sn * sD := by
      simpa [b1_base, mul_assoc] using mul_le_mul_of_nonneg_left hXprod_le
        (by positivity : 0 ≤ 2 * Real.sqrt (L + 1 : ℕ))
    exact h0.trans (by gcongr)
  have hR₄_sub := goodEvent_R4 hL₁_pos hμ_pos hκ_ge1 hβ_ge hβ_lt hcK_pos hcLoss_pos hb1_pos
    hloss₀_nn hA_ge1 hn_ge1 (by exact_mod_cast hm_ge1) hD_ge1 hlamMin_ge4 (by positivity) rfl rfl
    hG₁_sq hloss₀_le hμ_ge h1mβ_inv hden_le (by rw [hμ2_eq]; exact hα₀_ge_A) (hcw_split hcw4_le)
  rw [hμ2_eq] at hR₄_sub
  exact ⟨hR₁, hR₂, hR₃, hR₄_lam, hR₄_sub⟩

/-- Deterministic verification that any weight tuple `(W₀, WOut₀)` satisfying the Appendix E.2
spectral, initial-loss, and singular-value bounds under the `n ^ (9 / 2) * m ^ 2` width condition
verifies all four requirements (`R₁`–`R₄`) and achieves accelerated subspace Nesterov convergence.
-/
theorem dnnSubspace_nesterov_of_goodEvent {L n dOut m : ℕ} {dims : Fin (L + 1) → ℕ}
    {cMin cMax δX cY cM δ cAlpha : ℝ}
    (hL : 1 ≤ L) (hcY : 0 < cY) (hcM : 1 ≤ cM) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcAlpha : 0 < cAlpha)
    (hn : 1 ≤ n) (hd0 : 1 ≤ dims 0) (hdOut : 1 ≤ dOut) (hm : max (dims 0) dOut ≤ m)
    (hMid : ∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m)
    (hLast : cM * m ≤ dims (Fin.last L)) (hnp : n ≤ dims (Fin.last L))
    {X : Matrix (Fin n) (Fin (dims 0)) ℝ} {Y : Matrix (Fin n) (Fin dOut) ℝ}
    (hX : ProbabilityTheory.HasNonDegenerateDataRows cMin cMax δX X)
    (hY : ‖Y‖ ≤ cY * Real.sqrt (n * dOut))
    (hWidth : dnnWidthConst L cMax cY cM δ * (max cAlpha⁻¹ 1) ^ 9 * (n : ℝ) ^ (9 / 2 : ℝ) *
      (m : ℝ) ^ 2 ≤ dims (Fin.last L))
    {W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    {WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ}
    (hW₀_spec : ∀ l : Fin L, (W₀ l).spectralNorm ≤ (Real.sqrt (dims l.castSucc))⁻¹ *
      (Real.sqrt (dims l.castSucc) + Real.sqrt (dims l.succ) + dnnTailU L δ))
    (hWOut₀_spec : WOut₀.spectralNorm ≤ (dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ)) *
      (Real.sqrt (dims (Fin.last L)) + Real.sqrt dOut + dnnTailU L δ))
    (hLoss₀ : ‖Matrix.reluNetOutput X W₀ WOut₀‖ ^ 2 < 4 / δ * cMax ^ 2 * n)
    (hα₀_lb : cAlpha * Real.sqrt (dims (Fin.last L)) ≤
      (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)) :
    let lam := dnnLam dims m cM δ
    let lamMin := dnnLamMin L cM δ
    let lamOut := dnnLamOut dims δ
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2
    let κ := conditionNumber L₁ (α₀ ^ 2 / 2)
    let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
    let Rx := ENNReal.ofReal (lamOut / 2); let Ru := ENNReal.ofReal (
      lamMin / 2 * min 1 (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l)))
    let f := dnnSubspaceObj hnp X Y W₀ WOut₀; let u₀ := hiddenWeightsEquiv dims W₀
    0 < α₀ ∧
    ∀ k : ℕ,
      nesterovX f η β 0 u₀ k ∈ paramBall 0 Rx ∧ nesterovY f η β 0 u₀ k ∈ paramBall 0 Rx ∧
      nesterovU f η β 0 u₀ k ∈ paramBall u₀ Ru ∧ nesterovV f η β 0 u₀ k ∈ paramBall u₀ Ru ∧
      dnnLoss X Y (dnnSubspaceNesterovHidden hnp X Y W₀ WOut₀ η β k)
        (dnnSubspaceNesterovOut hnp X Y W₀ WOut₀ η β k) ≤
        2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀ := by
  intro lam lamMin lamOut α₀ L₁ κ η β Rx Ru f u₀
  obtain ⟨hα₀_pos, hlamMin_pos, hlamOut_pos, hlam_ge, hW₀, hWOut₀, hu_nn, _, hlamMin_ge4, _,
    hlamOut_div, hXprod_le, hXprod_out, hY_le, _⟩ := goodEvent_norm_bounds hL hcY hcM hδ0 hδ1
      hcAlpha hn hd0 hm hMid hLast hX hY hWidth hW₀_spec hWOut₀_spec hα₀_lb
  have ⟨hcMin, hcMax, _⟩ := (hasNonDegenerateDataRows_iff.mp hX).1
  have hcMax_pos : 0 < cMax := hcMin.trans_le hcMax
  have hD_pos : (0 : ℝ) < dims (Fin.last L) := by exact_mod_cast lt_of_lt_of_le hn hnp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set u := dnnTailU L δ; set K := 2 * (2 + u) * Real.sqrt cM
  set sD := Real.sqrt (dims (Fin.last L)); set qD := (dims (Fin.last L) : ℝ) ^ (1 / 4 : ℝ)
  set sn := Real.sqrt n
  change 0 ≤ u at hu_nn
  have hu2_nn : 0 ≤ 2 + u := by linarith only [hu_nn]
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hqD_pos : 0 < qD := Real.rpow_pos_of_pos hD_pos _
  have hsn_sq : sn ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hqD_sq : qD ^ 2 = sD := by
    dsimp only [qD, sD]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hsD_sq : sD ^ 2 = dims (Fin.last L) := Real.sq_sqrt hD_pos.le
  have hsqD : sD * qD⁻¹ = qD := by rw [← hqD_sq]; field_simp [hqD_pos.ne']
  set b1 := Real.sqrt (L + 1 : ℕ) * cMax * K ^ L
  set b2 := (4 * cMax * K ^ L * (2 + u) + cY) * b1
  set G₁ := Real.sqrt (L + 1 : ℕ) * ‖X‖ * ((∏ l, lam l) * lamOut) / lamMin
  set G₂ := (2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) *
    (Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin)
  have hprod_nn : 0 ≤ ∏ l, lam l :=
    Finset.prod_nonneg fun l _ ↦ (hlamMin_pos.trans_le (hlam_ge l)).le
  have hb1_nn : 0 ≤ b1 := by dsimp [b1]; positivity
  have hb2_nn : 0 ≤ b2 := by dsimp [b2]; positivity
  have hG₁_nn : 0 ≤ G₁ := by dsimp [G₁]; positivity
  have hG₂_nn : 0 ≤ G₂ := by dsimp [G₂]; positivity
  have hG₁_sq : G₁ ^ 2 ≤ b1 ^ 2 * n * sD := by
    have h0 : Real.sqrt (L + 1 : ℕ) * (‖X‖ * ∏ l, lam l) * (lamOut / lamMin) ≤
        Real.sqrt (L + 1 : ℕ) * (cMax * K ^ L * sn * sD) * qD⁻¹ := by
      have h1 : ‖X‖ * ∏ l, lam l ≤ cMax * K ^ L * sn * sD := hXprod_le
      have h2 : lamOut / lamMin ≤ qD⁻¹ := hlamOut_div
      have hXlam_nn : 0 ≤ ‖X‖ * ∏ l, lam l := mul_nonneg (norm_nonneg _) hprod_nn
      gcongr
    have hG₁_le : G₁ ≤ b1 * sn * qD := calc
      G₁ = Real.sqrt (L + 1 : ℕ) * (‖X‖ * ∏ l, lam l) * (lamOut / lamMin) := by
          dsimp only [G₁]; ring
      _ ≤ Real.sqrt (L + 1 : ℕ) * (cMax * K ^ L * sn * sD) * qD⁻¹ := h0
      _ = (Real.sqrt (L + 1 : ℕ) * cMax * K ^ L) * sn * (sD * qD⁻¹) := by ring
      _ = b1 * sn * qD := by rw [hsqD]
    exact (pow_le_pow_left₀ hG₁_nn hG₁_le 2).trans_eq
      (by rw [mul_pow, mul_pow, hsn_sq, hqD_sq])
  have hG₂_sq : G₂ ^ 2 ≤ b2 ^ 2 * n ^ 2 * (dims (Fin.last L) * sD) := by
    have hfac1 : 2 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖ ≤
        (4 * cMax * K ^ L * (2 + u) + cY) * sn * qD := by linarith only [hXprod_out, hY_le]
    have hfac2 : Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin ≤ b1 * sn * sD :=
      (div_le_self (by positivity) (by linarith only [hlamMin_ge4] : 1 ≤ lamMin)).trans <| by
        calc Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l)
            = Real.sqrt (L + 1 : ℕ) * (‖X‖ * ∏ l, lam l) := by ring
          _ ≤ Real.sqrt (L + 1 : ℕ) * (cMax * K ^ L * sn * sD) :=
              mul_le_mul_of_nonneg_left hXprod_le (Real.sqrt_nonneg _)
          _ = b1 * sn * sD := by dsimp only [b1]; ring
    have hterm1 : 0 ≤ (4 * cMax * K ^ L * (2 + u) + cY) * sn * qD := by
      have hqD_nn : 0 ≤ qD := hqD_pos.le; positivity
    have hG₂_le : G₂ ≤ b2 * n * (sD * qD) :=
      (mul_le_mul hfac1 hfac2 (by positivity) hterm1).trans_eq <| by
        dsimp only [b2]; rw [← hsn_sq]; ring
    exact (pow_le_pow_left₀ hG₂_nn hG₂_le 2).trans_eq <| by
      rw [show (b2 * n * (sD * qD)) ^ 2 = b2 ^ 2 * n ^ 2 * (sD ^ 2 * qD ^ 2) by ring, hsD_sq,
        hqD_sq]
  have hb1_le : b1 ≤ 3 * Real.sqrt (L + 1 : ℕ) * cMax * K ^ L :=
    (le_mul_of_one_le_left hb1_nn (by norm_num : (1 : ℝ) ≤ 3)).trans_eq (by dsimp [b1]; ring)
  have hb2_le : b2 ≤ 2 * (8 * cMax * K ^ L * (2 + u) + cY) * b1 := by
    have hterm : 0 ≤ cMax * K ^ L * (2 + u) :=
      mul_nonneg (mul_nonneg hcMax_pos.le (pow_nonneg hK_nn L)) hu2_nn
    have h1 : 4 * cMax * K ^ L * (2 + u) + cY ≤ 2 * (8 * cMax * K ^ L * (2 + u) + cY) := by
      linarith only [hterm, hcY]
    exact mul_le_mul_of_nonneg_right h1 hb1_nn
  obtain ⟨hR₁, hR₂, hR₃, _, hR₄⟩ := goodEvent_verify_R1234 hL hcY hcM hδ0 hδ1 hcAlpha hn hd0 hdOut
    hm hMid hLast hX hY hWidth hW₀_spec hWOut₀_spec hLoss₀ hα₀_lb le_rfl hb1_le hb2_nn
    hb2_le hG₁_sq hG₂_sq
  exact ⟨hα₀_pos, dnnSubspace_nesterov_convergence hdOut hnp X Y W₀ WOut₀ hlamMin_pos hlamOut_pos
    hlam_ge hW₀ hWOut₀ hα₀_pos hR₁ hR₂ hR₃ hR₄⟩

/-- Deterministic verification that any weight tuple `(W₀, WOut₀)` satisfying the Appendix E.2
spectral, initial-loss, and singular-value bounds under the `n ^ (9 / 2) * m ^ 2` width condition
verifies all four rotated requirements (`R₁`–`R₄`) and achieves **unconstrained full-space**
accelerated Nesterov convergence (`dnnObj X Y`, `dnnNesterovHidden`, `dnnNesterovOut`). -/
theorem dnnRot_nesterov_of_goodEvent {L n dOut m : ℕ} {dims : Fin (L + 1) → ℕ}
    {cMin cMax δX cY cM δ cAlpha : ℝ}
    (hL : 1 ≤ L) (hcY : 0 < cY) (hcM : 1 ≤ cM) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcAlpha : 0 < cAlpha)
    (hn : 1 ≤ n) (hd0 : 1 ≤ dims 0) (hdOut : 1 ≤ dOut) (hm : max (dims 0) dOut ≤ m)
    (hMid : ∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m)
    (hLast : cM * m ≤ dims (Fin.last L)) (hnp : n ≤ dims (Fin.last L))
    {X : Matrix (Fin n) (Fin (dims 0)) ℝ} {Y : Matrix (Fin n) (Fin dOut) ℝ}
    (hX : ProbabilityTheory.HasNonDegenerateDataRows cMin cMax δX X)
    (hY : ‖Y‖ ≤ cY * Real.sqrt (n * dOut))
    (hWidth : dnnWidthConst L cMax cY cM δ * (max cAlpha⁻¹ 1) ^ 9 * (n : ℝ) ^ (9 / 2 : ℝ) *
      (m : ℝ) ^ 2 ≤ dims (Fin.last L))
    {W₀ : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ}
    {WOut₀ : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ}
    (hW₀_spec : ∀ l : Fin L, (W₀ l).spectralNorm ≤ (Real.sqrt (dims l.castSucc))⁻¹ *
      (Real.sqrt (dims l.castSucc) + Real.sqrt (dims l.succ) + dnnTailU L δ))
    (hWOut₀_spec : WOut₀.spectralNorm ≤ (dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ)) *
      (Real.sqrt (dims (Fin.last L)) + Real.sqrt dOut + dnnTailU L δ))
    (hLoss₀ : ‖Matrix.reluNetOutput X W₀ WOut₀‖ ^ 2 < 4 / δ * cMax ^ 2 * n)
    (hα₀_lb : cAlpha * Real.sqrt (dims (Fin.last L)) ≤
      (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)) :
    let lam := dnnLam dims m cM δ
    let lamMin := dnnLamMin L cM δ
    let lamOut := dnnLamOut dims δ
    let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
    let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2; let κ := conditionNumber L₁ (α₀ ^ 2 / 2)
    let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
    let Ru := ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
      (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))
    let w₀ := vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀; let uH₀ := hiddenWeightsEquiv dims W₀
    0 < α₀ ∧ ∀ k : ℕ,
      nesterovX (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall w₀ (ENNReal.ofReal lamOut) ∧
      nesterovY (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall w₀ (ENNReal.ofReal lamOut) ∧
      nesterovU (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
      nesterovV (dnnObj X Y) η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
      dnnLoss X Y (dnnNesterovHidden X Y W₀ WOut₀ η β k) (dnnNesterovOut X Y W₀ WOut₀ η β k) ≤
        2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀ := by
  intro lam lamMin lamOut α₀ L₁ κ η β Ru w₀ uH₀
  obtain ⟨hα₀_pos, hlamMin_pos, hlamOut_pos, hlam_ge, hW₀, hWOut₀, hu_nn, _, hlamMin_ge4, _,
    hlamOut_div, hXprod_le, hXprod_out, hY_le, _⟩ := goodEvent_norm_bounds hL hcY hcM hδ0 hδ1
      hcAlpha hn hd0 hm hMid hLast hX hY hWidth hW₀_spec hWOut₀_spec hα₀_lb
  have ⟨hcMin, hcMax, _⟩ := (hasNonDegenerateDataRows_iff.mp hX).1
  have hcMax_pos : 0 < cMax := hcMin.trans_le hcMax
  have hD_pos : (0 : ℝ) < dims (Fin.last L) := by exact_mod_cast lt_of_lt_of_le hn hnp
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set u := dnnTailU L δ; set K := 2 * (2 + u) * Real.sqrt cM
  set sD := Real.sqrt (dims (Fin.last L)); set qD := (dims (Fin.last L) : ℝ) ^ (1 / 4 : ℝ)
  set sn := Real.sqrt n
  change 0 ≤ u at hu_nn
  have hu2_nn : 0 ≤ 2 + u := by linarith only [hu_nn]
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hqD_pos : 0 < qD := Real.rpow_pos_of_pos hD_pos _
  have hsn_sq : sn ^ 2 = n := Real.sq_sqrt hn_pos.le
  have hqD_sq : qD ^ 2 = sD := by
    dsimp only [qD, sD]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hsD_sq : sD ^ 2 = dims (Fin.last L) := Real.sq_sqrt hD_pos.le
  have hsqD : sD * qD⁻¹ = qD := by rw [← hqD_sq]; field_simp [hqD_pos.ne']
  set b1_base := Real.sqrt (L + 1 : ℕ) * cMax * K ^ L
  set b1 := 3 * Real.sqrt (L + 1 : ℕ) * cMax * K ^ L
  set b2 := 2 * (8 * cMax * K ^ L * (2 + u) + cY) * b1_base
  set B_F := Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l) / lamMin
  set G₁ := 3 * B_F * lamOut
  set G₂ := 2 * (4 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) * B_F
  have hb1_base_nn : 0 ≤ b1_base := by dsimp [b1_base]; positivity
  have hb1_nn : 0 ≤ b1 := by dsimp [b1]; positivity
  have hb2_nn : 0 ≤ b2 := by dsimp [b2]; positivity
  have hprod_nn : 0 ≤ ∏ l, lam l :=
    Finset.prod_nonneg fun l _ ↦ (hlamMin_pos.trans_le (hlam_ge l)).le
  have hB_F_nn : 0 ≤ B_F := by dsimp [B_F]; positivity
  have hG₁_nn : 0 ≤ G₁ := by dsimp [G₁]; positivity
  have hG₂_nn : 0 ≤ G₂ := by dsimp [G₂]; positivity
  have hG₁_sq : G₁ ^ 2 ≤ b1 ^ 2 * n * sD := by
    have h0 : Real.sqrt (L + 1 : ℕ) * (‖X‖ * ∏ l, lam l) * (lamOut / lamMin) ≤
        Real.sqrt (L + 1 : ℕ) * (cMax * K ^ L * sn * sD) * qD⁻¹ := by
      have h1 : ‖X‖ * ∏ l, lam l ≤ cMax * K ^ L * sn * sD := hXprod_le
      have h2 : lamOut / lamMin ≤ qD⁻¹ := hlamOut_div
      have hXlam_nn : 0 ≤ ‖X‖ * ∏ l, lam l := mul_nonneg (norm_nonneg _) hprod_nn
      gcongr
    have hG₁_le : G₁ ≤ b1 * sn * qD := calc
      G₁ = 3 * (Real.sqrt (L + 1 : ℕ) * (‖X‖ * ∏ l, lam l) * (lamOut / lamMin)) := by
          dsimp only [G₁, B_F]; ring
      _ ≤ 3 * (Real.sqrt (L + 1 : ℕ) * (cMax * K ^ L * sn * sD) * qD⁻¹) :=
          mul_le_mul_of_nonneg_left h0 (by norm_num)
      _ = (3 * Real.sqrt (L + 1 : ℕ) * cMax * K ^ L) * sn * (sD * qD⁻¹) := by ring
      _ = b1 * sn * qD := by rw [hsqD]
    exact (pow_le_pow_left₀ hG₁_nn hG₁_le 2).trans_eq
      (by rw [mul_pow, mul_pow, hsn_sq, hqD_sq])
  have hG₂_sq : G₂ ^ 2 ≤ b2 ^ 2 * n ^ 2 * (dims (Fin.last L) * sD) := by
    have hfac1 : 4 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖ ≤
        (8 * cMax * K ^ L * (2 + u) + cY) * sn * qD := by linarith only [hXprod_out, hY_le]
    have hfac2 : B_F ≤ b1_base * sn * sD :=
      (div_le_self (by positivity) (by linarith only [hlamMin_ge4] : 1 ≤ lamMin)).trans <| by
        calc Real.sqrt (L + 1 : ℕ) * ‖X‖ * (∏ l, lam l)
            = Real.sqrt (L + 1 : ℕ) * (‖X‖ * ∏ l, lam l) := by ring
          _ ≤ Real.sqrt (L + 1 : ℕ) * (cMax * K ^ L * sn * sD) :=
              mul_le_mul_of_nonneg_left hXprod_le (Real.sqrt_nonneg _)
          _ = b1_base * sn * sD := by dsimp only [b1_base]; ring
    have hG₂_le : G₂ ≤ b2 * n * (sD * qD) := by
      have hterm1 : 0 ≤ (8 * cMax * K ^ L * (2 + u) + cY) * sn * qD := by
        have hqD_nn : 0 ≤ qD := hqD_pos.le; positivity
      calc G₂ = 2 * ((4 * ‖X‖ * ((∏ l, lam l) * lamOut) + ‖Y‖) * B_F) := by
              dsimp only [G₂]; ring
        _ ≤ 2 * (((8 * cMax * K ^ L * (2 + u) + cY) * sn * qD) * (b1_base * sn * sD)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hfac1 hfac2 hB_F_nn hterm1) (by norm_num)
        _ = b2 * sn ^ 2 * (sD * qD) := by dsimp only [b2]; ring
        _ = b2 * n * (sD * qD) := by rw [hsn_sq]
    exact (pow_le_pow_left₀ hG₂_nn hG₂_le 2).trans_eq <| by
      rw [show (b2 * n * (sD * qD)) ^ 2 = b2 ^ 2 * n ^ 2 * (sD ^ 2 * qD ^ 2) by ring, hsD_sq,
        hqD_sq]
  have hb1_ge : b1_base ≤ b1 :=
    (le_mul_of_one_le_left hb1_base_nn (by norm_num : (1 : ℝ) ≤ 3)).trans_eq
      (by dsimp [b1_base, b1]; ring)
  obtain ⟨hR₁, hR₂, hR₃, hR₄_lam, hR₄_sub⟩ := goodEvent_verify_R1234 hL hcY hcM hδ0 hδ1 hcAlpha hn
    hd0 hdOut hm hMid hLast hX hY hWidth hW₀_spec hWOut₀_spec hLoss₀ hα₀_lb hb1_ge le_rfl
    hb2_nn le_rfl hG₁_sq hG₂_sq
  have hR₄ : ENNReal.ofReal (36 / nesterovConstC * Real.sqrt κ *
      Real.sqrt (η * G₁ ^ 2 * 1 * (1 + 1) * (1 + β) ^ 3 /
        ((α₀ ^ 2 / 2) * β * (1 - β) ^ 3)) *
      Real.sqrt (dnnLoss X Y W₀ WOut₀)) ≤ Ru := by
    rcases le_total (lamOut / 2) (lamMin / 2 * min 1
        (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))) with hmin | hmin
    · simpa only [Ru, min_eq_left hmin] using hR₄_lam
    · simpa only [Ru, min_eq_right hmin] using hR₄_sub
  have hconv := dnnRot_nesterov_convergence hdOut hnp X Y W₀ WOut₀ hlamMin_pos hlamOut_pos
    hlam_ge hW₀ hWOut₀ hα₀_pos hR₁ hR₂ hR₃ hR₄
  refine ⟨hα₀_pos, fun k ↦ ?_⟩
  obtain ⟨_, _, _, _, hx_mem, hy_mem, hu_mem, hv_mem, _, _, hloss⟩ := hconv k
  exact ⟨hx_mem, hy_mem, hu_mem, hv_mem, hloss⟩

/-! ### 2. Appendix E.2 Union Bound and Theorem 5 (General and Unconditional `n = 1`) -/

private lemma measurable_reluMatrix {m n : ℕ} :
    Measurable (Matrix.reluMatrix : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
    simp_rw [Matrix.reluMatrix_apply]; exact measurable_const.max Matrix.measurable_apply

private lemma measurable_mul_pair {m n p : ℕ} :
    Measurable (fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ ↦ q.1 * q.2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ Finset.measurable_sum Finset.univ
    fun a _ ↦ ((Matrix.measurable_apply (i := i) (j := a)).comp measurable_fst).mul
      ((Matrix.measurable_apply (i := a) (j := j)).comp measurable_snd)

private lemma measurable_reluFeatureLayer {L n : ℕ} {dims : Fin (L + 1) → ℕ}
    (X : Matrix (Fin n) (Fin (dims 0)) ℝ) :
    Measurable (fun W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ ↦
      Matrix.reluFeatureLayer X W) := by
  induction L with
  | zero => simp_rw [Matrix.reluFeatureLayer_zero]; exact measurable_const
  | succ L ih =>
    simp_rw [Matrix.reluFeatureLayer_succ]
    exact measurable_reluMatrix.comp (measurable_mul_pair.comp
      (((ih (dims := fun l ↦ dims l.castSucc) X).comp
        (measurable_pi_iff.mpr fun l ↦ measurable_pi_apply l.castSucc)).prodMk
        (measurable_pi_apply (Fin.last L))))

private lemma measurable_frobenius_norm_sq {m n : ℕ} :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ ‖A‖ ^ 2) := by
  simp_rw [frobenius_norm_sq_eq_sum_sq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (Matrix.measurable_apply (i := i) (j := j)).pow_const 2

private lemma measurable_singularValue {m n : ℕ} (k : ℕ) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.singularValue k) := by
  let toEuc : Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m × Fin n) :=
    fun A ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ A p.1 p.2
  have htoEuc : Measurable toEuc := (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun p ↦ Matrix.measurable_apply (i := p.1) (j := p.2))
  let svEuc : EuclideanSpace ℝ (Fin m × Fin n) → ℝ :=
    fun x ↦ (Matrix.of fun i j ↦ x.ofLp (i, j)).singularValue k
  have hlip : LipschitzWith 1 svEuc := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, svEuc, dist_eq_norm]
    let D : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (x - y).ofLp (i, j)
    refine (Matrix.abs_singularValue_sub_le _ _ k).trans
      ((Matrix.spectralNorm_le_frobenius_norm D).trans_eq ?_)
    exact (sq_eq_sq₀ (norm_nonneg D) (norm_nonneg _)).mp <| by
      rw [frobenius_norm_sq_eq_sum_sq D, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp [D, Real.norm_eq_abs, sq_abs]
  rw [show (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.singularValue k) = svEuc ∘ toEuc from rfl]
  exact hlip.continuous.measurable.comp htoEuc

private lemma measurable_spectralNorm {m n : ℕ} :
    Measurable (Matrix.spectralNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  rw [show (Matrix.spectralNorm : Matrix (Fin m) (Fin n) ℝ → ℝ) = fun A ↦ A.singularValue 0 from
    funext fun A ↦ (Matrix.singularValue_zero_eq_spectralNorm A).symm]
  exact measurable_singularValue 0

private lemma prod_telescoping_reluHidden {L : ℕ} (dims : Fin (L + 1) → ℕ)
    (hdims : ∀ i, 1 ≤ dims i) :
    (∏ l : Fin L, ((dims l.succ : ℝ) * ((Real.sqrt (dims l.castSucc))⁻¹) ^ 2 / 2)) =
      (1 / 2 : ℝ) ^ L * dims (Fin.last L) / dims 0 := by
  induction L with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, one_mul, Fin.last]
    have h0 : (dims 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdims 0))
    exact (div_self h0).symm
  | succ L ih =>
    have hih : (∏ i : Fin L, ((dims i.castSucc.succ : ℝ) *
        ((Real.sqrt (dims i.castSucc.castSucc))⁻¹) ^ 2 / 2)) =
        (1 / 2 : ℝ) ^ L * dims (Fin.last L).castSucc / dims 0 := by
      have ih' := ih (fun i ↦ dims i.castSucc) (fun i ↦ hdims i.castSucc)
      simp only [Fin.castSucc_zero] at ih'; rw [← ih']
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]
    rw [Fin.prod_univ_castSucc, hih]
    have hpen : (dims (Fin.last L).castSucc : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := hdims (Fin.last L).castSucc; omega)
    have hd0 : (dims 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hdims 0; omega)
    rw [show ((Real.sqrt (dims (Fin.last L).castSucc))⁻¹) ^ 2 = (dims (Fin.last L).castSucc : ℝ)⁻¹
      from by rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)], Fin.succ_last, pow_succ']
    change ((1 / 2 : ℝ) ^ L * dims (Fin.last L).castSucc / dims 0) *
        (dims (Fin.last (L + 1)) * (dims (Fin.last L).castSucc : ℝ)⁻¹ / 2) =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ L * dims (Fin.last (L + 1)) / dims 0
    field_simp [hpen, hd0]

/-- Appendix E.2 high-probability **unconstrained full-space** convergence under any
`(1 - δ / 4)` feature singular-value tail bound `cAlpha * √(dims (Fin.last L)) ≤ α₀` and the
`n ^ (9 / 2) * m ^ 2` width threshold. -/
theorem dnn_nesterov_convergence_of_tail {L n dOut m : ℕ} {dims : Fin (L + 1) → ℕ}
    {cMin cMax δX cY cM δ cAlpha : ℝ}
    (hL : 1 ≤ L) (hcY : 0 < cY) (hcM : 1 ≤ cM) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hcAlpha : 0 < cAlpha)
    (hn : 1 ≤ n) (hd0 : 1 ≤ dims 0) (hdOut : 1 ≤ dOut) (hm : max (dims 0) dOut ≤ m)
    (hMid : ∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m)
    (hLast : cM * m ≤ dims (Fin.last L)) (hnp : n ≤ dims (Fin.last L))
    {X : Matrix (Fin n) (Fin (dims 0)) ℝ} {Y : Matrix (Fin n) (Fin dOut) ℝ}
    (hX : ProbabilityTheory.HasNonDegenerateDataRows cMin cMax δX X)
    (hY : ‖Y‖ ≤ cY * Real.sqrt (n * dOut))
    (hWidth : dnnWidthConst L cMax cY cM δ * (max cAlpha⁻¹ 1) ^ 9 * (n : ℝ) ^ (9 / 2 : ℝ) *
      (m : ℝ) ^ 2 ≤ dims (Fin.last L))
    (hTail : 1 - δ / 4 ≤ (ProbabilityTheory.reluHiddenChainMeasure dims
        (fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹)).real
      {W | cAlpha * Real.sqrt (dims (Fin.last L)) ≤
        (Matrix.reluFeatureLayer X W).singularValue (n - 1)}) :
    let lam := dnnLam dims m cM δ
    let lamMin := dnnLamMin L cM δ
    let lamOut := dnnLamOut dims δ
    1 - δ ≤ (dnnInitMeasure dims).real {p |
      let W₀ := p.1; let WOut₀ := p.2
      let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
      let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2; let κ := conditionNumber L₁ (α₀ ^ 2 / 2)
      let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
      let Ru := ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
        (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))
      let f := dnnObj X Y; let Rx := ENNReal.ofReal lamOut
      let w₀ := vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀; let uH₀ := hiddenWeightsEquiv dims W₀
      0 < α₀ ∧ ∀ k : ℕ,
        nesterovX f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧ nesterovY f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧
        nesterovU f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧ nesterovV f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
        dnnLoss X Y (dnnNesterovHidden X Y W₀ WOut₀ η β k) (dnnNesterovOut X Y W₀ WOut₀ η β k) ≤
          2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀} := by
  dsimp only
  have hcMax_pos : 0 < cMax :=
    (hasNonDegenerateDataRows_iff.mp hX).1.1.trans_le (hasNonDegenerateDataRows_iff.mp hX).1.2.1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0_pos : (0 : ℝ) < dims 0 := by exact_mod_cast hd0
  have hD_pos : (0 : ℝ) < dims (Fin.last L) := by exact_mod_cast (lt_of_lt_of_le hn hnp)
  have hu_nn : 0 ≤ dnnTailU L δ := (dnnTailU_pos hL hδ0 hδ1).le
  have hexp := exp_neg_half_dnnTailU_sq hL hδ0 hδ1
  let σ : Fin L → ℝ := fun l ↦ (Real.sqrt (dims l.castSucc))⁻¹
  let σOut : ℝ := (dims (Fin.last L) : ℝ) ^ (-(3 / 4 : ℝ))
  let μH := reluHiddenChainMeasure dims σ
  let μO := TauCeti.Probability.scaledGaussianMatrix (dims (Fin.last L)) dOut σOut
  let μ : Measure _ := dnnInitMeasure (dOut := dOut) dims
  have hμ_eq : μ = μH.prod μO := dnnInitMeasure_def dims
  let thrH : Fin L → ℝ := fun l ↦
    σ l * (Real.sqrt (dims l.castSucc) + Real.sqrt (dims l.succ) + dnnTailU L δ)
  let thrO : ℝ := σOut * (Real.sqrt (dims (Fin.last L)) + Real.sqrt dOut + dnnTailU L δ)
  let WType := ((l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) ×
    Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ
  let B₁ := ⋃ l ∈ (Finset.univ : Finset (Fin L)), {p : WType | thrH l < (p.1 l).spectralNorm}
  let B₂ := {p : WType | thrO < p.2.spectralNorm}
  let B₃ := {p : WType | 4 / δ * cMax ^ 2 * n ≤ ‖Matrix.reluNetOutput X p.1 p.2‖ ^ 2}
  let B₄ := {p : WType | (Matrix.reluFeatureLayer X p.1).singularValue (n - 1) <
    cAlpha * Real.sqrt (dims (Fin.last L))}
  have hmB₁ : MeasurableSet B₁ := Finset.measurableSet_biUnion Finset.univ fun l _ ↦
    measurableSet_lt measurable_const
      (measurable_spectralNorm.comp ((measurable_pi_apply l).comp measurable_fst))
  have hmB₂ : MeasurableSet B₂ := measurableSet_lt measurable_const
    (measurable_spectralNorm.comp measurable_snd)
  have hmB₃ : MeasurableSet B₃ := measurableSet_le measurable_const <| by
    simp_rw [Matrix.reluNetOutput_def]
    exact measurable_frobenius_norm_sq.comp <| measurable_mul_pair.comp <|
      ((measurable_reluFeatureLayer X).comp measurable_fst).prodMk measurable_snd
  have hmB₄ : MeasurableSet B₄ := measurableSet_lt
    ((measurable_singularValue (n - 1)).comp ((measurable_reluFeatureLayer X).comp measurable_fst))
    measurable_const
  have hB₁_term : ∀ l : Fin L, μ.real {p : WType | thrH l < (p.1 l).spectralNorm} ≤
      δ / (4 * (L + 1 : ℝ)) := fun l ↦ by
    have hmp : MeasurePreserving (fun p : WType ↦ p.1 l) μ
        (TauCeti.Probability.scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (σ l)) := by
      have hev : MeasurePreserving (Function.eval l) μH
          (TauCeti.Probability.scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (σ l)) := by
        dsimp only [μH]; rw [reluHiddenChainMeasure_def]; exact measurePreserving_eval _ l
      rw [hμ_eq]; exact hev.comp measurePreserving_fst
    have hms : MeasurableSet {W : Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ |
        thrH l < W.spectralNorm} := measurableSet_lt measurable_const measurable_spectralNorm
    rw [show μ.real {p : WType | thrH l < (p.1 l).spectralNorm} =
        (TauCeti.Probability.scaledGaussianMatrix (dims l.castSucc) (dims l.succ) (σ l)).real
          {W | thrH l < W.spectralNorm} by
      rw [← hmp.map_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply hmp.measurable hms]; rfl]
    exact (measureReal_spectralNorm_scaledGaussianMatrix_gt_add_le _ _ (by positivity)
      hu_nn).trans_eq hexp
  have hB₁ : μ.real B₁ ≤ (L : ℝ) * (δ / (4 * (L + 1 : ℝ))) :=
    (measureReal_biUnion_finset_le Finset.univ _).trans <|
      (Finset.sum_le_sum fun l _ ↦ hB₁_term l).trans_eq (by simp)
  have hB₂ : μ.real B₂ ≤ δ / (4 * (L + 1 : ℝ)) := by
    have hmp : MeasurePreserving Prod.snd μ μO := by rw [hμ_eq]; exact measurePreserving_snd
    have hms : MeasurableSet {W : Matrix (Fin (dims (Fin.last L))) (Fin dOut) ℝ |
        thrO < W.spectralNorm} := measurableSet_lt measurable_const measurable_spectralNorm
    rw [show μ.real B₂ = μO.real {W | thrO < W.spectralNorm} by
      rw [← hmp.map_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply hmp.measurable hms]; rfl]
    exact (measureReal_spectralNorm_scaledGaussianMatrix_gt_add_le _ _
      (Real.rpow_nonneg hD_pos.le _) hu_nn).trans_eq hexp
  have hB₁₂ : μ.real B₁ + μ.real B₂ ≤ δ / 4 := (add_le_add hB₁ hB₂).trans_eq <| by
    have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hL1]
  have hB₃ : μ.real B₃ ≤ δ / 4 := by
    have ht : 0 < 4 / δ * cMax ^ 2 * n := by positivity
    have hdims : ∀ i : Fin (L + 1), 1 ≤ dims i := Fin.cases hd0 fun l ↦ by
      by_cases hne : l.succ = Fin.last L
      · rw [hne]; omega
      · have := (hMid l hne).1; have : dims 0 ≤ m := (le_max_left _ _).trans hm; omega
    have hn92 : (1 : ℝ) ≤ (n : ℝ) ^ (9 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hm2_le_D : (m : ℝ) ^ 2 ≤ dims (Fin.last L) :=
      (le_mul_of_one_le_left (sq_nonneg (m : ℝ)) (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_dnnWidthConst L cMax cY cM δ)
          (one_le_pow₀ (le_max_right _ _))) hn92)).trans (by simpa [mul_assoc] using hWidth)
    have hdOut_sD : (dOut : ℝ) ≤ Real.sqrt (dims (Fin.last L)) :=
      (by exact_mod_cast (le_max_right (dims 0) dOut).trans hm : (dOut : ℝ) ≤ m).trans
        (Real.le_sqrt_of_sq_le hm2_le_D)
    have hσOut_sq : σOut ^ 2 * dims (Fin.last L) = (Real.sqrt (dims (Fin.last L)))⁻¹ := by
      dsimp only [σOut]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hD_pos.le]
      nth_rw 2 [← Real.rpow_one (dims (Fin.last L) : ℝ)]
      rw [← Real.rpow_add hD_pos, Real.sqrt_eq_rpow, ← Real.rpow_neg hD_pos.le]; congr 1; norm_num
    have hX_sq : ‖X‖ ^ 2 ≤ cMax ^ 2 * n * dims 0 :=
      (pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_le_of_nonDegenerateDataRows hX) 2).trans_eq
        (by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _)])
    have hexp_le : (dOut : ℝ) * σOut ^ 2 *
        (∏ l : Fin L, ((dims l.succ : ℝ) * (σ l) ^ 2 / 2)) * ‖X‖ ^ 2 ≤ cMax ^ 2 * n := by
      rw [prod_telescoping_reluHidden dims hdims]
      calc _ = ((dOut : ℝ) * (σOut ^ 2 * dims (Fin.last L))) *
            ((1 / 2 : ℝ) ^ L * (‖X‖ ^ 2 / dims 0)) := by ring
        _ ≤ 1 * (1 * (cMax ^ 2 * n)) := by
            rw [hσOut_sq]
            exact mul_le_mul ((div_le_one (Real.sqrt_pos.mpr hD_pos)).mpr hdOut_sD)
              (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num))
                ((div_le_iff₀ hd0_pos).mpr hX_sq)
                (by positivity) zero_le_one) (by positivity) zero_le_one
        _ = cMax ^ 2 * n := by ring
    have hmk := measureReal_frobenius_norm_sq_reluNetOutput_ge_le (dOut := dOut) dims σ σOut X ht
    rw [← hμ_eq] at hmk
    exact hmk.trans <| (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq
      (by field_simp [hcMax_pos.ne', hn_pos.ne', hδ0.ne'])
  have hB₄ : μ.real B₄ ≤ δ / 4 := by
    have hmp : MeasurePreserving Prod.fst μ μH := by rw [hμ_eq]; exact measurePreserving_fst
    let G_tail := {W : (l : Fin L) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ |
      cAlpha * Real.sqrt (dims (Fin.last L)) ≤
        (Matrix.reluFeatureLayer X W).singularValue (n - 1)}
    have hmG : MeasurableSet G_tail := measurableSet_le measurable_const
      ((measurable_singularValue (n - 1)).comp (measurable_reluFeatureLayer X))
    have hcompl_eq : G_tailᶜ = {W | (Matrix.reluFeatureLayer X W).singularValue (n - 1) <
        cAlpha * Real.sqrt (dims (Fin.last L))} := by ext W; simp [G_tail, not_le]
    have hsum := measureReal_add_measureReal_compl (μ := μH) hmG
    rw [hcompl_eq, show μH.real Set.univ = 1 by simp [Measure.real_def]] at hsum
    have heq : μ.real B₄ = μH.real G_tailᶜ := by
      rw [← hmp.map_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply hmp.measurable hmG.compl,
        show Prod.fst ⁻¹' G_tailᶜ = B₄ by rw [hcompl_eq]; rfl]
    rw [heq, hcompl_eq]; linarith only [hsum, hTail]
  have hB : μ.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄) ≤ δ := by
    linarith only [measureReal_union_le (μ := μ) B₁ B₂,
      measureReal_union_le (μ := μ) (B₁ ∪ B₂) B₃,
      measureReal_union_le (μ := μ) (B₁ ∪ B₂ ∪ B₃) B₄, hB₁₂, hB₃, hB₄, hδ0]
  have hsum_all := measureReal_add_measureReal_compl (μ := μ)
    (((hmB₁.union hmB₂).union hmB₃).union hmB₄)
  rw [show μ.real Set.univ = 1 by simp [μ, Measure.real_def]] at hsum_all
  refine (by linarith only [hsum_all, hB] : 1 - δ ≤ μ.real (B₁ ∪ B₂ ∪ B₃ ∪ B₄)ᶜ).trans
    (measureReal_mono fun p hp ↦ ?_)
  have hp1 : ∀ l : Fin L, (p.1 l).spectralNorm ≤ thrH l := fun l ↦
    not_lt.mp fun h ↦ hp (Or.inl (Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩))))
  exact dnnRot_nesterov_of_goodEvent hL hcY hcM hδ0 hδ1 hcAlpha hn hd0 hdOut hm hMid
    hLast hnp hX hY hWidth hp1 (not_lt.mp fun h ↦ hp (Or.inl (Or.inl (Or.inr h))))
    (not_le.mp fun h ↦ hp (Or.inl (Or.inr h))) (not_lt.mp fun h ↦ hp (Or.inr h))

/-- **Theorem 5**: unconditionally under standard Lean axioms (via
`ProbabilityTheory.nguyenReluFeatureSingularValue`), for `δ ∈ (0, 1)` and width
`d_ℓ ∈ [m, cM m]`, `d_{Λ-1} ≥ max (WMin n (δ/4)) (⌈CWidth n * n^{9/2} * m²⌉)`, **unconstrained**
Nesterov's momentum on `dnnObj X Y` achieves accelerated convergence with probability at least
`1 - δ`. -/
theorem dnn_nesterov_convergence {L : ℕ} {cMin cMax δX cY cM : ℝ}
    (hL : 1 ≤ L) (hcY : 0 < cY) (hcM : 1 ≤ cM)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (WMin : ℕ → ℝ → ℕ) (CWidth : ℕ → ℝ), (∀ n, 0 < CWidth n) ∧
      ∀ {n dOut m : ℕ} {dims : Fin (L + 1) → ℕ},
        1 ≤ n → 1 ≤ dims 0 → 1 ≤ dOut → max (dims 0) dOut ≤ m →
        (∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m) →
        (∀ l : Fin L, WMin n (δ / 4) ≤ dims l.succ) →
        cM * m ≤ dims (Fin.last L) → n ≤ dims (Fin.last L) →
        Nat.ceil (CWidth n * (n : ℝ) ^ (9 / 2 : ℝ) * (m : ℝ) ^ 2) ≤ dims (Fin.last L) →
        ∀ {X : Matrix (Fin n) (Fin (dims 0)) ℝ} {Y : Matrix (Fin n) (Fin dOut) ℝ},
          ProbabilityTheory.HasNonDegenerateDataRows cMin cMax δX X →
          ‖Y‖ ≤ cY * Real.sqrt (n * dOut) →
          let lam := dnnLam dims m cM δ; let lamMin := dnnLamMin L cM δ
          let lamOut := dnnLamOut dims δ
          1 - δ ≤ (dnnInitMeasure dims).real {p |
            let W₀ := p.1; let WOut₀ := p.2
            let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue (n - 1)
            let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2
            let κ := conditionNumber L₁ (α₀ ^ 2 / 2)
            let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
            let Ru := ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
              (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))
            let f := dnnObj X Y; let Rx := ENNReal.ofReal lamOut
            let w₀ := vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀
            let uH₀ := hiddenWeightsEquiv dims W₀
            0 < α₀ ∧ ∀ k : ℕ,
              nesterovX f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧
              nesterovY f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧
              nesterovU f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
              nesterovV f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
              dnnLoss X Y (dnnNesterovHidden X Y W₀ WOut₀ η β k)
                (dnnNesterovOut X Y W₀ WOut₀ η β k) ≤
                2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀} := by
  obtain ⟨cAlpha, WMin, hcAlpha, hMain⟩ :=
    nguyenReluFeatureSingularValueHypothesis_iff.mp
      (ProbabilityTheory.nguyenReluFeatureSingularValue L cMin cMax δX) hL
  refine ⟨WMin, fun n ↦ dnnWidthConst L cMax cY cM δ * (max (cAlpha n)⁻¹ 1) ^ 9,
    fun n ↦ mul_pos (zero_lt_one.trans_le (one_le_dnnWidthConst _ _ _ _ _))
      (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) 9), ?_⟩
  intro n dOut m dims hn hd0 hdOut hm hMid hWMin hLast hnp hWidth_ceil X Y hX hY
  have hWidth : dnnWidthConst L cMax cY cM δ * (max (cAlpha n)⁻¹ 1) ^ 9 *
      (n : ℝ) ^ (9 / 2 : ℝ) * (m : ℝ) ^ 2 ≤ dims (Fin.last L) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hWidth_ceil)
  have hTail := hMain n (dims 0) hn hd0 (δ / 4) (by linarith) (by linarith) X hX dims rfl hWMin
  rw [show X.submatrix id (finCongr rfl) = X by ext i j; rfl] at hTail
  exact dnn_nesterov_convergence_of_tail hL hcY hcM hδ0 hδ1 (hcAlpha n) hn hd0 hdOut hm hMid
    hLast hnp hX hY hWidth hTail

/-- **Unconditional `n = 1` Theorem 5** under standard Lean axioms only (via
`ProbabilityTheory.nguyenReluFeatureSingularValue_one`), establishing **unconstrained full-space**
accelerated Nesterov convergence on `dnnObj X Y` with terminal width scaling as `m ^ 2`. -/
theorem dnn_nesterov_convergence_single_sample {L : ℕ} {cMin cMax δX cY cM : ℝ}
    (hL : 1 ≤ L) (hcY : 0 < cY) (hcM : 1 ≤ cM) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (WMin : ℝ → ℕ) (CWidth : ℝ), 0 < CWidth ∧
      ∀ {dOut m : ℕ} {dims : Fin (L + 1) → ℕ},
        1 ≤ dims 0 → 1 ≤ dOut → max (dims 0) dOut ≤ m →
        (∀ l : Fin L, l.succ ≠ Fin.last L → m ≤ dims l.succ ∧ (dims l.succ : ℝ) ≤ cM * m) →
        (∀ l : Fin L, WMin (δ / 4) ≤ dims l.succ) →
        cM * m ≤ dims (Fin.last L) → 1 ≤ dims (Fin.last L) →
        Nat.ceil (CWidth * (m : ℝ) ^ 2) ≤ dims (Fin.last L) →
        ∀ {X : Matrix (Fin 1) (Fin (dims 0)) ℝ} {Y : Matrix (Fin 1) (Fin dOut) ℝ},
          ProbabilityTheory.HasNonDegenerateDataRows cMin cMax δX X →
          ‖Y‖ ≤ cY * Real.sqrt (1 * dOut) →
          let lam := dnnLam dims m cM δ; let lamMin := dnnLamMin L cM δ
          let lamOut := dnnLamOut dims δ
          1 - δ ≤ (dnnInitMeasure dims).real {p |
            let W₀ := p.1; let WOut₀ := p.2
            let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue 0
            let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2
            let κ := conditionNumber L₁ (α₀ ^ 2 / 2)
            let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
            let Ru := ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
              (α₀ / (2 * Real.sqrt (L + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))
            let f := dnnObj X Y; let Rx := ENNReal.ofReal lamOut
            let w₀ := vecMatrixEquiv (dims (Fin.last L)) dOut WOut₀
            let uH₀ := hiddenWeightsEquiv dims W₀
            0 < α₀ ∧ ∀ k : ℕ,
              nesterovX f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧
              nesterovY f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧
              nesterovU f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
              nesterovV f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
              dnnLoss X Y (dnnNesterovHidden X Y W₀ WOut₀ η β k)
                (dnnNesterovOut X Y W₀ WOut₀ η β k) ≤
                2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀} := by
  obtain ⟨cAlpha, WMin, hcAlpha, hMain⟩ :=
    ProbabilityTheory.nguyenReluFeatureSingularValue_one L cMin cMax δX
  refine ⟨WMin, dnnWidthConst L cMax cY cM δ * (max cAlpha⁻¹ 1) ^ 9,
    mul_pos (zero_lt_one.trans_le (one_le_dnnWidthConst _ _ _ _ _))
      (pow_pos (zero_lt_one.trans_le (le_max_right _ _)) 9), ?_⟩
  intro dOut m dims hd0 hdOut hm hMid hWMin hLast hnp hWidth_ceil X Y hX hY
  have hWidth : dnnWidthConst L cMax cY cM δ * (max cAlpha⁻¹ 1) ^ 9 *
      ((1 : ℕ) : ℝ) ^ (9 / 2 : ℝ) * (m : ℝ) ^ 2 ≤ dims (Fin.last L) := by
    have hce : dnnWidthConst L cMax cY cM δ * (max cAlpha⁻¹ 1) ^ 9 * (m : ℝ) ^ 2 ≤
        dims (Fin.last L) := (Nat.le_ceil _).trans (by exact_mod_cast hWidth_ceil)
    simpa using hce
  have hTail := hMain (dims 0) hd0 (δ / 4) (by linarith) (by linarith) X hX dims rfl hWMin
  rw [show X.submatrix id (finCongr rfl) = X by ext i j; rfl] at hTail
  have hY' : ‖Y‖ ≤ cY * Real.sqrt (((1 : ℕ) : ℝ) * dOut) := by simpa using hY
  exact dnn_nesterov_convergence_of_tail hL hcY hcM hδ0 hδ1 hcAlpha le_rfl hd0 hdOut hm hMid
    hLast hnp hX hY' hWidth hTail

/-- Unconditional non-degenerate single-sample witness verifying that the hypotheses of
`dnn_nesterov_convergence_single_sample` are jointly satisfiable on a nonzero `1 × 1` input/label
pair `(X, Y)` and yield an initialization weight tuple `(W₀, WOut₀)` achieving full-space
unconstrained accelerated Nesterov convergence with `0 < α₀`. -/
theorem exists_dnn_nesterov_single_sample_witness :
    ∃ (D : ℕ) (X Y : Matrix (Fin 1) (Fin 1) ℝ),
      let dims : Fin 2 → ℕ := ![1, D]
      1 ≤ D ∧ X ≠ 0 ∧ Y ≠ 0 ∧
      ProbabilityTheory.HasNonDegenerateDataRows 1 1 1 X ∧
      ‖Y‖ ≤ 1 * Real.sqrt (1 * 1) ∧
      ∃ p : ((l : Fin 1) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) ×
          Matrix (Fin (dims (Fin.last 1))) (Fin 1) ℝ,
        let W₀ := p.1; let WOut₀ := p.2
        let lam := dnnLam dims 1 1 (1 / 2); let lamMin := dnnLamMin 1 1 (1 / 2)
        let lamOut := dnnLamOut dims (1 / 2)
        let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue 0
        let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2
        let κ := conditionNumber L₁ (α₀ ^ 2 / 2)
        let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
        let Ru := ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
          (α₀ / (2 * Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))
        let f := dnnObj X Y; let Rx := ENNReal.ofReal lamOut
        let w₀ := vecMatrixEquiv (dims (Fin.last 1)) 1 WOut₀
        let uH₀ := hiddenWeightsEquiv dims W₀
        0 < α₀ ∧ ∀ k : ℕ,
          nesterovX f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧ nesterovY f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧
          nesterovU f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
            nesterovV f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
          dnnLoss X Y (dnnNesterovHidden X Y W₀ WOut₀ η β k) (dnnNesterovOut X Y W₀ WOut₀ η β k) ≤
            2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀ := by
  obtain ⟨WMin, CWidth, _, hMain⟩ :=
    dnn_nesterov_convergence_single_sample (L := 1) (cMin := 1) (cMax := 1) (δX := 1)
      (cY := 1) (cM := 1) le_rfl zero_lt_one le_rfl (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let D : ℕ := max 1 (max (WMin ((1 / 2 : ℝ) / 4)) (Nat.ceil (CWidth * (1 : ℝ) ^ 2)))
  let dims : Fin 2 → ℕ := ![1, D]
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have h1D : 1 ≤ D := le_max_left _ _
  have hX_norm : ‖WithLp.toLp 2 (X 0)‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; norm_num [X]
  have hX : ProbabilityTheory.HasNonDegenerateDataRows 1 1 1 X :=
    hasNonDegenerateDataRows_iff.mpr ⟨⟨zero_lt_one, le_rfl, zero_lt_one⟩,
      fun i ↦ by rw [Fin.eq_zero i, hX_norm]; norm_num,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  have hY : ‖Y‖ ≤ 1 * Real.sqrt (1 * 1) := by
    have hY1 : ‖Y‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one]; norm_num [Y]
    rw [hY1]; norm_num
  have hWMin : ∀ l : Fin 1, WMin ((1 / 2 : ℝ) / 4) ≤ dims l.succ := fun l ↦ by
    rw [Subsingleton.elim l 0]
    exact (le_max_left _ _).trans (le_max_right 1 _)
  have hceil : Nat.ceil (CWidth * ((1 : ℕ) : ℝ) ^ 2) ≤ dims (Fin.last 1) := by
    rw [Nat.cast_one]
    exact (le_max_right _ _).trans (le_max_right 1 _)
  have hProb := hMain (dOut := 1) (m := 1) (dims := dims) le_rfl le_rfl le_rfl
    (fun l hne ↦ absurd (Subsingleton.elim l 0 ▸ rfl : l.succ = Fin.last 1) hne)
    hWMin (by change (1 : ℝ) * (1 : ℕ) ≤ (D : ℝ); exact_mod_cast h1D)
    h1D hceil (X := X) (Y := Y) hX (by simpa using hY)
  refine ⟨D, X, Y, h1D,
    fun h ↦ by have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h; simp [X] at this,
    fun h ↦ by have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h; simp [Y] at this,
    hX, hY, ?_⟩
  by_contra hemp
  dsimp only at hProb
  have h0 : 1 - (1 / 2 : ℝ) ≤ (dnnInitMeasure (dOut := 1) dims).real ∅ := by
    convert hProb using 2
    exact (Set.eq_empty_of_forall_notMem fun p hp ↦ hemp ⟨p, hp⟩).symm
  rw [measureReal_empty] at h0; norm_num at h0

/-- Unconditional non-degenerate two-sample witness verifying that the hypotheses of
`dnn_nesterov_convergence` are jointly satisfiable on a non-scalar `2 × 2` input matrix `X` and
yield an initialization weight tuple `(W₀, WOut₀)` achieving full-space unconstrained accelerated
Nesterov convergence with `0 < α₀`. -/
theorem exists_dnn_nesterov_two_sample_witness :
    ∃ (D : ℕ) (X : Matrix (Fin 2) (Fin 2) ℝ) (Y : Matrix (Fin 2) (Fin 1) ℝ),
      let dims : Fin 2 → ℕ := ![2, D]
      2 ≤ D ∧ X ≠ 0 ∧ Y ≠ 0 ∧
      ProbabilityTheory.HasNonDegenerateDataRows 1 1 (Real.sqrt 2) X ∧
      ‖Y‖ ≤ 1 * Real.sqrt (2 * 1) ∧
      ∃ p : ((l : Fin 1) → Matrix (Fin (dims l.castSucc)) (Fin (dims l.succ)) ℝ) ×
          Matrix (Fin (dims (Fin.last 1))) (Fin 1) ℝ,
        let W₀ := p.1; let WOut₀ := p.2
        let lam := dnnLam dims 2 1 (1 / 2); let lamMin := dnnLamMin 1 1 (1 / 2)
        let lamOut := dnnLamOut dims (1 / 2)
        let α₀ := (Matrix.reluFeatureLayer X W₀).singularValue 1
        let L₁ := ‖X‖ ^ 2 * (∏ l, lam l) ^ 2
        let κ := conditionNumber L₁ (α₀ ^ 2 / 2)
        let η := nesterovConstC / L₁; let β := nesterovBeta κ nesterovConstC
        let Ru := ENNReal.ofReal (min (lamOut / 2) (lamMin / 2 * min 1
          (α₀ / (2 * Real.sqrt (1 + 1 : ℕ) * ‖X‖ * ∏ l, lam l))))
        let f := dnnObj X Y; let Rx := ENNReal.ofReal lamOut
        let w₀ := vecMatrixEquiv (dims (Fin.last 1)) 1 WOut₀
        let uH₀ := hiddenWeightsEquiv dims W₀
        0 < α₀ ∧ ∀ k : ℕ,
          nesterovX f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧ nesterovY f η β w₀ uH₀ k ∈ paramBall w₀ Rx ∧
          nesterovU f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
            nesterovV f η β w₀ uH₀ k ∈ paramBall uH₀ Ru ∧
          dnnLoss X Y (dnnNesterovHidden X Y W₀ WOut₀ η β k) (dnnNesterovOut X Y W₀ WOut₀ η β k) ≤
            2 * (1 - nesterovConstC / (4 * Real.sqrt κ)) ^ k * dnnLoss X Y W₀ WOut₀ := by
  obtain ⟨WMin, CWidth, _, hMain⟩ :=
    dnn_nesterov_convergence (L := 1) (cMin := 1) (cMax := 1) (δX := Real.sqrt 2)
      (cY := 1) (cM := 1) le_rfl zero_lt_one le_rfl (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨X, hX⟩ := ProbabilityTheory.exists_hasNonDegenerateDataRows_fin_two
  let Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : ℕ :=
    max 2 (max (WMin 2 ((1 / 2 : ℝ) / 4)) (Nat.ceil (CWidth 2 * (2 : ℝ) ^ (9 / 2 : ℝ) * 2 ^ 2)))
  let dims : Fin 2 → ℕ := ![2, D]
  have h2D : 2 ≤ D := le_max_left _ _
  have hY : ‖Y‖ ≤ 1 * Real.sqrt ((2 : ℕ) * (1 : ℕ)) := by
    have hY_sq : ‖Y‖ ^ 2 = 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one]
      norm_num [Y]
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [hY_sq, one_mul, Real.sq_sqrt (by norm_num)]; norm_num)
  have hWMin : ∀ l : Fin 1, WMin 2 ((1 / 2 : ℝ) / 4) ≤ dims l.succ := fun l ↦ by
    rw [Subsingleton.elim l 0]
    exact (le_max_left _ _).trans (le_max_right 2 _)
  have hceil : Nat.ceil (CWidth 2 * ((2 : ℕ) : ℝ) ^ (9 / 2 : ℝ) * ((2 : ℕ) : ℝ) ^ 2) ≤
      dims (Fin.last 1) := by
    exact (le_max_right _ _).trans (le_max_right 2 _)
  have hProb := hMain (n := 2) (dOut := 1) (m := 2) (dims := dims)
    (by norm_num) (by norm_num [dims]) le_rfl (by norm_num [dims])
    (fun l hne ↦ absurd (Subsingleton.elim l 0 ▸ rfl : l.succ = Fin.last 1) hne)
    hWMin (by change (1 : ℝ) * ((2 : ℕ) : ℝ) ≤ (D : ℝ); exact_mod_cast h2D)
    h2D hceil (X := X) (Y := Y) hX hY
  have hX_ne : X ≠ 0 := by
    intro h0
    have hnorm := (hasNonDegenerateDataRows_iff.mp hX).2.1 0 |>.1
    rw [h0, show WithLp.toLp 2 ((0 : Matrix (Fin 2) (Fin 2) ℝ) 0) = 0 from rfl,
      norm_zero, one_mul] at hnorm
    exact absurd hnorm (not_le_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  refine ⟨D, X, Y, h2D, hX_ne,
    fun h ↦ by have := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h; simp [Y] at this,
    hX, (by simpa using hY), ?_⟩
  by_contra hemp
  dsimp only at hProb
  have h0 : 1 - (1 / 2 : ℝ) ≤ (dnnInitMeasure (dOut := 1) dims).real ∅ := by
    convert hProb using 2
    exact (Set.eq_empty_of_forall_notMem fun p hp ↦ hemp ⟨p, hp⟩).symm
  rw [measureReal_empty] at h0; norm_num at h0

end Papers.arxiv_2306_08109
