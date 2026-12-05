module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Hyder, Quôc Anh Ngô, "On the Hang–Yang
   conjecture for GJMS equations on $${\mathbb {S}}^n$$", arXiv:2307.05401,
   https://arxiv.org/abs/2307.05401, DOI: https://doi.org/10.1007/s00208-023-02678-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05401.CompactnessBlowup

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Sequences
import Papers.arxiv_2307_05401.PohozaevIdentity

/-!
# Pohozaev Regime Contradiction and Uniform Lower Bound (Lemma 3.2)

Proves the Pohozaev specialization (3.10), the Case 2 Pohozaev contradiction
(`α_k → α_∞ > 2m / (2m - n)`), and Lemma 3.2 of Hyder–Ngô together with its
uniform-in-`α` versions, strictly under standard Lean axioms inside
`namespace Papers.arxiv_2307_05401`.

## Main declarations

* `Papers.arxiv_2307_05401.pohozaev_gjms_identity`: specialization (3.10).
* `Papers.arxiv_2307_05401.not_tendsto_zero_of_pohozaev_regime`: Case 2 Pohozaev contradiction.
* `Papers.arxiv_2307_05401.exists_uniform_lower_bound_of_gjmsEq_seq_pos`,
  `Papers.arxiv_2307_05401.exists_uniform_lower_bound_of_gjmsEq_seq_nonneg`: uniform sequence
  lower bounds.
* `Papers.arxiv_2307_05401.inf_min_pos_of_gjmsEq_seq`: exact fixed-`α` Lemma 3.2.
* `Papers.arxiv_2307_05401.exists_uniform_lower_bound_all_gjmsEq_pos`,
  `Papers.arxiv_2307_05401.exists_uniform_lower_bound_all_gjmsEq_nonneg`: all-solutions bounds.

## Source correspondence

`main.tex` (`arXiv:2307.05401`), lines 662–878 (Lemma 3.2,
(3.8)–(3.10), (3.2)–(3.7)).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05401

open Filter MeasureTheory Metric PaperLib Set TauCeti Topology
open scoped ContDiff Gradient InnerProductSpace Manifold

/-! ### Common Elementary, Conformal-Decay, and Inversion Helpers -/

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Sn (n : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
private def pohoWeight {n : ℕ} (x : Rn n) : ℝ := (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)

private lemma continuous_pohoWeight {n : ℕ} : Continuous (pohoWeight (n := n)) :=
  (continuous_const.sub (continuous_norm.pow 2)).div (continuous_const.add (continuous_norm.pow 2))
    fun x ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)

private lemma abs_pohoWeight_le_one {n : ℕ} (x : Rn n) : |pohoWeight x| ≤ 1 := by
  dsimp only [pohoWeight]
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2), div_le_one (by positivity),
    abs_le]
  exact ⟨by linarith [sq_nonneg ‖x‖], by linarith [sq_nonneg ‖x‖]⟩

private lemma pohoWeight_nonneg_of_le_one {n : ℕ} {x : Rn n} (hx : ‖x‖ ≤ 1) : 0 ≤ pohoWeight x :=
  div_nonneg (by nlinarith [norm_nonneg x]) (by positivity)

private lemma norm_inv_smul_eq {n : ℕ} {x : Rn n} (hx : x ≠ 0) : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hx0.ne']

private lemma pohoWeight_inv_smul {n : ℕ} {x : Rn n} (hx : x ≠ 0) :
    pohoWeight ((‖x‖ ^ 2)⁻¹ • x) = -pohoWeight x := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  dsimp only [pohoWeight]; rw [norm_inv_smul_eq hx, inv_pow]
  have h1 : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
  field_simp [h1, h2]; ring

private lemma measurable_inv_smul {n : ℕ} : Measurable (fun x : Rn n ↦ (‖x‖ ^ 2)⁻¹ • x) :=
  ((measurable_norm.pow_const 2).inv).smul measurable_id

private lemma ae_ne_zero {n : ℕ} (hn : 1 ≤ n) : ∀ᵐ x : Rn n ∂volume, x ≠ 0 := by
  have : Nontrivial (Rn n) := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congrArg (fun z : Rn n ↦ z ⟨0, hn⟩) h; simp at h0⟩⟩
  exact Filter.mem_of_superset (compl_mem_ae_iff.mpr (measure_singleton 0)) fun _ h ↦ h

private lemma volume_real_ball_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball (0 : Rn n) r) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne

private lemma volume_real_annulus_pos {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hlt : r₁ < r₂) : 0 < volume.real (ball (0 : Rn n) r₂ \ ball (0 : Rn n) r₁) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdiff : (0 : ℝ) < r₂ ^ n - r₁ ^ n := sub_pos.mpr (pow_lt_pow_left₀ hlt hr₁ (by omega))
  have hvol : volume (ball (0 : Rn n) r₂ \ ball (0 : Rn n) r₁) =
      ENNReal.ofReal (r₂ ^ n - r₁ ^ n) * volume (ball (0 : Rn n) 1) := by
    rw [measure_sdiff (Metric.ball_subset_ball hlt.le) measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Measure.addHaar_ball volume 0 (hr₁.trans hlt.le),
      Measure.addHaar_ball volume 0 hr₁, finrank_euclideanSpace_fin,
      ← ENNReal.sub_mul (fun _ _ ↦ measure_ball_lt_top.ne),
      ← ENNReal.ofReal_sub _ (pow_nonneg hr₁ n)]
  rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdiff.le]
  exact mul_pos hdiff (volume_real_ball_pos hn zero_lt_one)

private lemma const_mul_vol_le_setIntegral {n : ℕ} {s : Set (Rn n)} {f : Rn n → ℝ} {c : ℝ}
    (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) (hf : IntegrableOn f s volume)
    (hle : ∀ x ∈ s, c ≤ f x) : c * volume.real s ≤ ∫ x in s, f x := by
  have h := setIntegral_mono_on (integrableOn_const hfin) hf hs hle
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at h

private lemma setIntegral_le_const_mul_vol {n : ℕ} {s : Set (Rn n)} {f : Rn n → ℝ} {c : ℝ}
    (hs : MeasurableSet s) (hfin : volume s ≠ ⊤) (hf : IntegrableOn f s volume)
    (hle : ∀ x ∈ s, f x ≤ c) : ∫ x in s, f x ≤ c * volume.real s := by
  have h := setIntegral_mono_on hf (integrableOn_const hfin) hs hle
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at h

private lemma add_pow_le_two_pow_mul_poho {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with hab | hba
  · exact (pow_le_pow_left₀ (by linarith) (by linarith : a + b ≤ 2 * b) k).trans
      (by rw [mul_pow]; gcongr; linarith [pow_nonneg ha k])
  · exact (pow_le_pow_left₀ (by linarith) (by linarith : a + b ≤ 2 * a) k).trans
      (by rw [mul_pow]; gcongr; linarith [pow_nonneg hb k])

private lemma norm_sub_pow_le_mul {n : ℕ} (x y : Rn n) (p : ℕ) :
    ‖x - y‖ ^ p ≤ 2 ^ p * (1 + ‖x‖ ^ p) * (1 + ‖y‖ ^ p) := by
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) p).trans
    (add_pow_le_two_pow_mul_poho (norm_nonneg x) (norm_nonneg y) p)
  have h2 : ‖x‖ ^ p + ‖y‖ ^ p ≤ (1 + ‖x‖ ^ p) * (1 + ‖y‖ ^ p) := by
    nlinarith [pow_nonneg (norm_nonneg x) p, pow_nonneg (norm_nonneg y) p]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

private lemma abs_pow_sub_pow_le_poho {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haM : a ≤ M) (hbM : b ≤ M) (k : ℕ) : |a ^ k - b ^ k| ≤ |a - b| * ((k : ℝ) * M ^ (k - 1)) := by
  rcases k with _ | k
  · simp
  · have hM : 0 ≤ M := ha.trans haM
    rw [show a ^ (k + 1) - b ^ (k + 1) = (a - b) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)
      by simpa [mul_comm] using (geom_sum₂_mul a b (k + 1)).symm, abs_mul]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ M ^ k) fun i hi ↦ ?_).trans_eq (by simp)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_of_nonneg (mul_nonneg (pow_nonneg ha i) (pow_nonneg hb (k - i)))]
    exact (mul_le_mul (pow_le_pow_left₀ ha haM i) (pow_le_pow_left₀ hb hbM (k - i))
      (pow_nonneg hb _) (pow_nonneg hM _)).trans_eq (by rw [← pow_add, Nat.add_sub_of_le hik])

private lemma integrable_mul_of_abs_le {n : ℕ} {g w : Rn n → ℝ} {C : ℝ}
    (hg : Integrable g volume) (hw : Continuous w) (hC : ∀ x, |w x| ≤ C) :
    Integrable (fun x ↦ g x * w x) volume :=
  (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _))

private lemma stereoConformalFactor_two_sided {n : ℕ} (x : Rn n) :
    2 * (1 + ‖x‖) ^ (-2 : ℝ) ≤ stereoConformalFactor x ∧
      stereoConformalFactor x ≤ 4 * (1 + ‖x‖) ^ (-2 : ℝ) := by
  have h1x : 0 < 1 + ‖x‖ := by positivity
  rw [stereoConformalFactor_def, Real.rpow_neg h1x.le, Real.rpow_two, ← div_eq_mul_inv,
    ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact ⟨by nlinarith [norm_nonneg x], by nlinarith [sq_nonneg (‖x‖ - 1)]⟩

private lemma stereoConformalFactor_rpow_le_of_nonneg {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Rn n) :
    stereoConformalFactor x ^ s ≤ (4 : ℝ) ^ s * (1 + ‖x‖) ^ (-2 * s) :=
  (Real.rpow_le_rpow (stereoConformalFactor_pos x).le
    (stereoConformalFactor_two_sided x).2 hs).trans_eq
    (by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)])

private lemma stereoConformalFactor_neg_cAlpha_mul_pohoWeight_le {m n : ℕ} (hnm : n < 2 * m)
    {α : ℝ} (hα0 : 0 < α) (hα_le : α ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    {x : Rn n} (hx : ‖x‖ ≤ 1) :
    stereoConformalFactor x ^ (-cAlpha m n α) * pohoWeight x ≤
      (2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2) := by
  have hc_le : -cAlpha m n α ≤ ((n : ℝ) + 2 * m) / 2 := by
    rw [neg_cAlpha_eq]; have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
    nlinarith
  have hfc := (Real.rpow_le_rpow (stereoConformalFactor_pos x).le (stereoConformalFactor_le_two x)
    (neg_nonneg.mpr (cAlpha_nonpos hnm hα_le))).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le)
  simpa only [mul_one] using mul_le_mul hfc ((le_abs_self _).trans (abs_pohoWeight_le_one x))
    (pohoWeight_nonneg_of_le_one hx) (by positivity)

private lemma exists_poly_bounds_uNorth {m n : ℕ} (hnm : n < 2 * m) {v : Sn n → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ x : Rn n,
      c₁ * (1 + ‖x‖) ^ (2 * m - n : ℕ) ≤ uNorth m n v x ∧
        uNorth m n v x ≤ C₁ * (1 + ‖x‖) ^ (2 * m - n : ℕ) := by
  obtain ⟨C, hC, hbds⟩ := exists_conformalBounds_uNorth (m := m) (n := n) hv_cont hv_pos
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hs : ((n : ℝ) - 2 * m) / 2 ≤ 0 := by
    have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hexp : ∀ x : Rn n,
      ((1 + ‖x‖) ^ (-2 : ℝ)) ^ (((n : ℝ) - 2 * m) / 2) = (1 + ‖x‖) ^ (2 * m - n : ℕ) := fun x ↦ by
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast (1 + ‖x‖), Nat.cast_sub hnm.le]
    congr 1; push_cast; ring
  refine ⟨C⁻¹ * (4 : ℝ) ^ (((n : ℝ) - 2 * m) / 2), C * (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2),
    by positivity, by positivity, fun x ↦ ?_⟩
  obtain ⟨hf_lo, hf_hi⟩ := stereoConformalFactor_two_sided x
  have hlo : (4 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * (1 + ‖x‖) ^ (2 * m - n : ℕ) ≤
      stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) := by
    rw [← hexp x, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (stereoConformalFactor_pos x) hf_hi hs
  have hhi : stereoConformalFactor x ^ (((n : ℝ) - 2 * m) / 2) ≤
      (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * (1 + ‖x‖) ^ (2 * m - n : ℕ) := by
    rw [← hexp x, ← Real.mul_rpow (by norm_num) (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hf_lo hs
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hlo (by positivity)).trans (hbds x).1,
    (hbds x).2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhi hC0.le)⟩

private lemma integrable_gjmsNonlinearRHS_parts {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {ε α : ℝ} (hε : 0 ≤ ε) {v : Sn n → ℝ} (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    let F := gjmsNonlinearRHS m n ε α (uNorth m n v)
    Continuous F ∧ Integrable F volume ∧
      Integrable (fun y ↦ ‖y‖ ^ (2 * m - n : ℕ) * F y) volume ∧
      Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * F y) volume := by
  intro F
  have hu_cont : Continuous (uNorth m n v) := continuous_uNorth (m := m) hv_cont
  have hF_pos : ∀ y, 0 < F y := fun y ↦ gjmsNonlinearRHS_pos hε (uNorth_pos hv_pos y)
  have hF_cont : Continuous F := by
    rw [show F = _ from funext (gjmsNonlinearRHS_def m n ε α (uNorth m n v))]
    exact ((continuous_const.mul (continuous_stereoConformalFactor.pow _)).mul hu_cont).add
      ((continuous_stereoConformalFactor.rpow_const fun y ↦
        Or.inl (stereoConformalFactor_pos y).ne').mul
        (hu_cont.rpow_const fun y ↦ Or.inl (uNorth_pos hv_pos y).ne'))
  have hF_wt : Integrable (fun y ↦ (1 + ‖y‖ ^ (2 * m - n : ℕ)) * F y) volume :=
    (integrable_weighted_gjmsNonlinearRHS_uNorth hn hnm ε α hv_cont hv_pos).congr
      (Eventually.of_forall fun y ↦ by dsimp only [F]; rw [Real.norm_of_nonneg (hF_pos y).le])
  exact ⟨hF_cont, hF_wt.mono' hF_cont.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hF_pos y).le]
      nlinarith [(hF_pos y).le, pow_nonneg (norm_nonneg y) (2 * m - n)]),
    hF_wt.mono' ((continuous_norm.pow _).mul hF_cont).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hF_pos y).le)]
        exact mul_le_mul_of_nonneg_right (by linarith) (hF_pos y).le), hF_wt⟩

private lemma pohozaev_terms_bounds_and_integrable {m n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    {v : Sn n → ℝ} (hv_cont : Continuous v) (hv_pos : ∀ p, 0 < v p) :
    (∃ B₁ : ℝ, ∀ x : Rn n, stereoConformalFactor x ^ (2 * m) * (uNorth m n v x) ^ 2 ≤
        B₁ * (1 + ‖x‖) ^ (-(n : ℝ) - n)) ∧
    Integrable (fun x : Rn n ↦ stereoConformalFactor x ^ (2 * m) * (uNorth m n v x) ^ 2) volume ∧
    Integrable (fun x : Rn n ↦
      stereoConformalFactor x ^ (-cAlpha m n α) * (uNorth m n v x) ^ (1 - α)) volume := by
  obtain ⟨C, hC, hbds⟩ := exists_conformalBounds_uNorth (m := m) (n := n) hv_cont hv_pos
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdec := integrable_one_add_norm_rpow_neg (n := n) hn_pos
  have hu_cont : Continuous (uNorth m n v) := continuous_uNorth (m := m) hv_cont
  have hf_n : ∀ x : Rn n,
      stereoConformalFactor x ^ (n : ℝ) ≤ (4 : ℝ) ^ (n : ℝ) * (1 + ‖x‖) ^ (-(n : ℝ) - n) := fun x ↦
    by simpa [show -2 * (n : ℝ) = -(n : ℝ) - n by ring] using
      stereoConformalFactor_rpow_le_of_nonneg (s := (n : ℝ)) (by positivity) x
  have hB₁ : ∀ x : Rn n, stereoConformalFactor x ^ (2 * m) * (uNorth m n v x) ^ 2 ≤
      (C ^ 2 * (4 : ℝ) ^ (n : ℝ)) * (1 + ‖x‖) ^ (-(n : ℝ) - n) := fun x ↦ by
    have hfpos := stereoConformalFactor_pos x
    have hu2 : (uNorth m n v x) ^ 2 ≤ C ^ 2 * stereoConformalFactor x ^ ((n : ℝ) - 2 * m) := by
      have h := pow_le_pow_left₀ (uNorth_pos hv_pos x).le (hbds x).2 2
      rw [mul_pow, ← Real.rpow_natCast (stereoConformalFactor x ^ _), ← Real.rpow_mul hfpos.le] at h
      convert h using 3; push_cast; ring
    have hstep : stereoConformalFactor x ^ (2 * m) * (uNorth m n v x) ^ 2 ≤
        C ^ 2 * stereoConformalFactor x ^ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hu2 (pow_nonneg hfpos.le _)).trans_eq (by
        rw [← Real.rpow_natCast (stereoConformalFactor x), mul_left_comm, ← Real.rpow_add hfpos]
        congr 2; push_cast; ring)
    exact hstep.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf_n x) (sq_nonneg _))
  have hur : ∃ K : ℝ, 0 < K ∧ ∀ x : Rn n, (uNorth m n v x) ^ (1 - α) ≤
      K * stereoConformalFactor x ^ ((((n : ℝ) - 2 * m) / 2) * (1 - α)) := by
    rcases le_or_gt α 1 with hle1 | hgt1
    · refine ⟨C ^ (1 - α), Real.rpow_pos_of_pos hC0 _, fun x ↦
        (Real.rpow_le_rpow (uNorth_pos hv_pos x).le (hbds x).2 (by linarith)).trans_eq ?_⟩
      rw [Real.mul_rpow hC0.le (Real.rpow_nonneg (stereoConformalFactor_pos x).le _),
        ← Real.rpow_mul (stereoConformalFactor_pos x).le]
    · refine ⟨(C⁻¹) ^ (1 - α), Real.rpow_pos_of_pos (inv_pos.mpr hC0) _, fun x ↦
        (Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hC0)
          (Real.rpow_pos_of_pos (stereoConformalFactor_pos x) _)) (hbds x).1
            (by linarith)).trans_eq ?_⟩
      rw [Real.mul_rpow (inv_nonneg.mpr hC0.le)
          (Real.rpow_nonneg (stereoConformalFactor_pos x).le _),
        ← Real.rpow_mul (stereoConformalFactor_pos x).le]
  obtain ⟨K, hK, hKbd⟩ := hur
  refine ⟨⟨_, hB₁⟩,
    (hdec.const_mul _).mono'
      ((continuous_stereoConformalFactor.pow _).mul (hu_cont.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (stereoConformalFactor_pos x).le _)
          (sq_nonneg _))]; exact hB₁ x),
    (hdec.const_mul (K * (4 : ℝ) ^ (n : ℝ))).mono'
      ((continuous_stereoConformalFactor.rpow_const fun x ↦
        Or.inl (stereoConformalFactor_pos x).ne').mul
        (hu_cont.rpow_const fun x ↦ Or.inl (uNorth_pos hv_pos x).ne')).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        have hfpos := stereoConformalFactor_pos x
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hfpos.le _)
          (Real.rpow_nonneg (uNorth_pos hv_pos x).le _))]
        have hstep : stereoConformalFactor x ^ (-cAlpha m n α) * (uNorth m n v x) ^ (1 - α) ≤
            K * stereoConformalFactor x ^ (n : ℝ) :=
          (mul_le_mul_of_nonneg_left (hKbd x) (Real.rpow_nonneg hfpos.le _)).trans_eq (by
            rw [mul_left_comm, ← Real.rpow_add hfpos]; congr 2; rw [cAlpha_def]; ring)
        exact hstep.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hf_n x) hK.le))⟩

/-! ### Section 1: Pohozaev Identity Specialization (3.10) -/

private lemma inner_gradient_rpow_of_pos {n : ℕ} {g : Rn n → ℝ} (s : ℝ)
    (hg : ContDiff ℝ 1 g) (hg_pos : ∀ x, 0 < g x) (x : Rn n) :
    ⟪x, ∇ (fun y ↦ (g y) ^ s) x⟫_ℝ = s * (g x) ^ (s - 1) * ⟪x, ∇ g x⟫_ℝ := by
  have hcomp : HasFDerivAt (fun y ↦ (g y) ^ s) ((s * (g x) ^ (s - 1)) • fderiv ℝ g x) x :=
    (Real.hasDerivAt_rpow_const (p := s) (Or.inl (hg_pos x).ne')).comp_hasFDerivAt x
      (hg.differentiable (by simp) x).hasFDerivAt
  simp only [inner_gradient_right, RCLike.conj_to_real, hcomp.fderiv, smul_apply, smul_eq_mul]

private lemma inner_gradient_stereoConformalFactor_rpow {n : ℕ} (s : ℝ) (x : Rn n) :
    ⟪x, ∇ (fun y : Rn n ↦ stereoConformalFactor y ^ s) x⟫_ℝ =
      s * stereoConformalFactor x ^ s * (-(2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) := by
  have hf_grad : ⟪x, ∇ (stereoConformalFactor (n := n)) x⟫_ℝ =
      stereoConformalFactor x * (-(2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) := by
    simp only [inner_gradient_right, RCLike.conj_to_real,
      (hasFDerivAt_stereoConformalFactor x).fderiv, smul_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul, stereoConformalFactor_def]
    have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  rw [inner_gradient_rpow_of_pos s (contDiff_stereoConformalFactor.of_le (by simp))
    stereoConformalFactor_pos x, hf_grad]
  have hr : stereoConformalFactor x ^ (s - 1) * stereoConformalFactor x =
      stereoConformalFactor x ^ s := by
    rw [← Real.rpow_add_one (stereoConformalFactor_pos x).ne', sub_add_cancel]
  linear_combination s * (-(2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) * hr

private lemma exists_inner_gradient_uNorth_bound {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {ε α : ℝ} (hε : 0 ≤ ε) {v : Sn n → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Rn n,
      |⟪x, ∇ (uNorth m n v) x⟫_ℝ| ≤ C * (1 + ‖x‖) ^ (2 * m - n : ℕ) := by
  have hn1 : 1 ≤ n := by omega
  let k : ℕ := 2 * m - n
  have hk : 1 ≤ k := by omega
  have hcast : (k : ℝ) = (2 * m : ℝ) - n := by rw [Nat.cast_sub hnm.le]; push_cast; ring
  have hγ : 0 < gammaConst m n := gammaConst_pos hodd hn hnm
  obtain ⟨hF_cont, _, _, hF_wt⟩ :=
    integrable_gjmsNonlinearRHS_parts hn1 hnm hε hv.continuous hv_pos
  let g : Rn n → ℝ := fun y ↦ gammaConst m n * gjmsNonlinearRHS m n ε α (uNorth m n v) y
  have hg_cont : Continuous g := continuous_const.mul hF_cont
  have hg_wt : Integrable (fun y ↦ (1 + ‖y‖ ^ k) * ‖g y‖) volume :=
    (hF_wt.const_mul (gammaConst m n)).congr (Eventually.of_forall fun y ↦ by
      dsimp only [g, k]
      rw [Real.norm_of_nonneg (mul_nonneg hγ.le (gjmsNonlinearRHS_pos hε (uNorth_pos hv_pos y)).le)]
      ring)
  have hu_eq : ∀ x, uNorth m n v x = ∫ y, ‖x - y‖ ^ k * g y := fun x ↦ by
    rw [(gjmsEq_imp_integralEq_north hodd hn hnm ε α hv hv_pos hsol).2 x, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [g, k]; ring)
  obtain ⟨_, C₁, _, hC₁, hu_bds⟩ := exists_poly_bounds_uNorth hnm hv.continuous hv_pos
  set I : ℝ := ∫ y, (1 + ‖y‖ ^ k) * ‖g y‖
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  refine ⟨((k : ℝ) / 2) * (C₁ + 2 * 2 ^ k * I), by positivity, fun x ↦ ?_⟩
  rw [inner_gradient_rieszPotential hn1 hnm hg_cont.aestronglyMeasurable hg_wt hu_eq x, ← hcast]
  have hker : ∀ y : Rn n, |(‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y| ≤
      (2 ^ k * (1 + ‖x‖ ^ k)) * ((1 + ‖y‖ ^ k) * ‖g y‖) := fun y ↦ by
    by_cases hxy : x = y
    · subst hxy; simp only [sub_self, zero_mul, abs_zero]; positivity
    · have hd : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hdiff : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
        rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) by ring, abs_mul,
          abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (by positivity)
      have hrpow : ‖x - y‖ ^ ((k : ℝ) - 2) * ‖x - y‖ = ‖x - y‖ ^ (k - 1) := by
        rw [← Real.rpow_add_one hd.ne',
          show ((k : ℝ) - 2) + 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk]; push_cast; ring,
          Real.rpow_natCast]
      have hcomb : (‖x‖ + ‖y‖) * ‖x - y‖ ^ (k - 1) ≤ (‖x‖ + ‖y‖) ^ k :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) _)
          (by positivity)).trans_eq (by conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ'])
      have hprod : ‖x‖ ^ k + ‖y‖ ^ k ≤ (1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k) := by
        nlinarith [pow_nonneg (norm_nonneg x) k, pow_nonneg (norm_nonneg y) k]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hd.le _), ← Real.norm_eq_abs (g y)]
      calc |‖x‖ ^ 2 - ‖y‖ ^ 2| * ‖x - y‖ ^ ((k : ℝ) - 2) * ‖g y‖
          ≤ ((‖x‖ + ‖y‖) * ‖x - y‖) * ‖x - y‖ ^ ((k : ℝ) - 2) * ‖g y‖ := by gcongr
        _ = (‖x‖ + ‖y‖) * (‖x - y‖ ^ ((k : ℝ) - 2) * ‖x - y‖) * ‖g y‖ := by ring
        _ ≤ (‖x‖ + ‖y‖) ^ k * ‖g y‖ := by rw [hrpow]; gcongr
        _ ≤ (2 ^ k * ((1 + ‖x‖ ^ k) * (1 + ‖y‖ ^ k))) * ‖g y‖ := by
              gcongr; exact (add_pow_le_two_pow_mul_poho (norm_nonneg x) (norm_nonneg y) k).trans
                (mul_le_mul_of_nonneg_left hprod (by positivity))
        _ = (2 ^ k * (1 + ‖x‖ ^ k)) * ((1 + ‖y‖ ^ k) * ‖g y‖) := by ring
  have hint : Integrable (fun y ↦ (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y) volume :=
    (hg_wt.const_mul (2 ^ k * (1 + ‖x‖ ^ k))).mono'
      ((((measurable_const.sub (measurable_norm.pow_const 2)).mul
        (((measurable_const.sub measurable_id).norm).pow_const _)).mul
        hg_cont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hker y)
  have hint_bd : |∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y| ≤
      2 ^ k * (2 * (1 + ‖x‖) ^ k) * I := by
    have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
    have h2 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    exact abs_integral_le_integral_abs.trans <|
      ((integral_mono hint.abs (hg_wt.const_mul _) hker).trans_eq (integral_const_mul _ _)).trans <|
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hI_nn
  have hk2 : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hu_abs : |uNorth m n v x| ≤ C₁ * (1 + ‖x‖) ^ k := by
    rw [abs_of_pos (uNorth_pos hv_pos x)]; exact (hu_bds x).2
  have htri : |((k : ℝ) / 2) * uNorth m n v x +
      ((k : ℝ) / 2) * ∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y| ≤
      ((k : ℝ) / 2) * |uNorth m n v x| +
        ((k : ℝ) / 2) * |∫ y, (‖x‖ ^ 2 - ‖y‖ ^ 2) * ‖x - y‖ ^ ((k : ℝ) - 2) * g y| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hk2])
  change _ ≤ ((k : ℝ) / 2) * (C₁ + 2 * 2 ^ k * I) * (1 + ‖x‖) ^ k
  nlinarith [mul_le_mul_of_nonneg_left hu_abs hk2, mul_le_mul_of_nonneg_left hint_bd hk2]

/-- Pohozaev identity specialization (3.10) for any positive smooth solution `v` of
`GjmsEq m n ε α v` with odd `3 ≤ n < 2m`, `ε ≥ 0`, `0 < α ≤ (n + 2m) / (2m - n)`, and `α ≠ 1`. -/
theorem pohozaev_gjms_identity {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {ε α : ℝ} (hε : 0 ≤ ε) (hα0 : 0 < α) (hα1 : α ≠ 1)
    (hα_le : α ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    {v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v) (hv_pos : ∀ p, 0 < v p) (hsol : GjmsEq m n ε α v) :
    ε * (m : ℝ) * (1 - α) *
        ∫ x : EuclideanSpace ℝ (Fin n),
          stereoConformalFactor x ^ (2 * m) * (uNorth m n v x) ^ 2 *
            ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) =
      cAlpha m n α *
        ∫ x : EuclideanSpace ℝ (Fin n),
          stereoConformalFactor x ^ (-cAlpha m n α) * (uNorth m n v x) ^ (1 - α) *
            ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let p : ℕ := 2 * m - n
  have hp_cast : (p : ℝ) = (2 * m : ℝ) - n := by rw [Nat.cast_sub hnm.le]; push_cast; ring
  have hγ : 0 < gammaConst m n := gammaConst_pos hodd hn hnm
  set γ : ℝ := gammaConst m n
  let u : Rn n → ℝ := uNorth m n v
  let f : Rn n → ℝ := stereoConformalFactor
  let ρ : Rn n → ℝ := fun x ↦ -(2 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))
  have hρ_cont : Continuous ρ :=
    ((continuous_const.mul (continuous_norm.pow 2)).div
      (continuous_const.add (continuous_norm.pow 2))
      fun x ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2)).neg
  have hρ_abs : ∀ x, |ρ x| ≤ 2 := fun x ↦ by
    dsimp only [ρ]; rw [abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hρ_add : ∀ x, ρ x + 1 = (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := fun x ↦ by
    dsimp only [ρ]; have hden : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hu_pos : ∀ x, 0 < u x := uNorth_pos hv_pos
  have hu_cd1 : ContDiff ℝ 1 u := (contDiff_uNorth hv).of_le (by simp)
  have hf_cd1 : ContDiff ℝ 1 f := contDiff_stereoConformalFactor.of_le (by simp)
  obtain ⟨c₁, C₁, hc₁, hC₁, hu_bds⟩ := exists_poly_bounds_uNorth hnm hv.continuous hv_pos
  obtain ⟨Cg, hCg, hgrad_u_bd⟩ := exists_inner_gradient_uNorth_bound hodd hn hnm hε hv hv_pos hsol
  obtain ⟨⟨B₁, hB₁⟩, hI1_int, hI2_int⟩ :=
    pohozaev_terms_bounds_and_integrable (m := m) (α := α) hn1 hv.continuous hv_pos
  have hI1ρ_int := integrable_mul_of_abs_le hI1_int hρ_cont hρ_abs
  have hI2ρ_int := integrable_mul_of_abs_le hI2_int hρ_cont hρ_abs
  have hI3_int : Integrable (fun x ↦ f x ^ (2 * m) * u x * ⟪x, ∇ u x⟫_ℝ) volume :=
    ((integrable_one_add_norm_rpow_neg (n := n) hn_pos).const_mul
        ((4 : ℝ) ^ (2 * m) * C₁ * Cg)).mono'
      ((((hf_cd1.continuous.pow _).mul hu_cd1.continuous).mul
        (continuous_id.inner (hu_cd1.continuous_gradient (by simp)))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        have h1x : 0 < 1 + ‖x‖ := by positivity
        have hf2m : f x ^ (2 * m) ≤ (4 : ℝ) ^ (2 * m) * (1 + ‖x‖) ^ (-4 * (m : ℝ)) := by
          have h := stereoConformalFactor_rpow_le_of_nonneg (s := ((2 * m : ℕ) : ℝ))
            (by positivity) x
          rw [Real.rpow_natCast, Real.rpow_natCast] at h; convert h using 3; push_cast; ring
        have hprod : (1 + ‖x‖) ^ p * (1 + ‖x‖) ^ p = (1 + ‖x‖) ^ (2 * ((2 * m : ℝ) - n)) := by
          rw [← Real.rpow_natCast (1 + ‖x‖) p, ← Real.rpow_add h1x, hp_cast]; congr 1; ring
        dsimp only [f, u, p]
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (pow_pos (stereoConformalFactor_pos x) _), abs_of_pos (hu_pos x)]
        exact (mul_le_mul (mul_le_mul hf2m (hu_bds x).2 (hu_pos x).le (by positivity))
          (hgrad_u_bd x) (abs_nonneg _) (by positivity)).trans_eq (by
          rw [show ((4 : ℝ) ^ (2 * m) * (1 + ‖x‖) ^ (-4 * (m : ℝ))) * (C₁ * (1 + ‖x‖) ^ p) *
              (Cg * (1 + ‖x‖) ^ p) = ((4 : ℝ) ^ (2 * m) * C₁ * Cg) *
              ((1 + ‖x‖) ^ (-4 * (m : ℝ)) * ((1 + ‖x‖) ^ p * (1 + ‖x‖) ^ p)) by ring,
            hprod, ← Real.rpow_add h1x]; congr 2; ring))
  have hg_f2m : ∀ x, ⟪x, ∇ (fun y ↦ f y ^ (2 * m)) x⟫_ℝ = (2 * m : ℝ) * f x ^ (2 * m) * ρ x :=
    fun x ↦ by
      have hr := inner_gradient_stereoConformalFactor_rpow ((2 * m : ℕ) : ℝ) x
      simp_rw [Real.rpow_natCast] at hr; simpa [f, ρ, Nat.cast_mul] using hr
  have hibp_u2 : ∫ x, f x ^ (2 * m) * u x * ⟪x, ∇ u x⟫_ℝ =
      -((n : ℝ) / 2) * (∫ x, f x ^ (2 * m) * (u x) ^ 2) -
        (m : ℝ) * ∫ x, f x ^ (2 * m) * (u x) ^ 2 * ρ x := by
    have hh_grad : ∀ x, ⟪x, ∇ (fun y ↦ f y ^ (2 * m) * (u y) ^ 2) x⟫_ℝ =
        (2 * m : ℝ) * (f x ^ (2 * m) * (u x) ^ 2 * ρ x) +
          2 * (f x ^ (2 * m) * u x * ⟪x, ∇ u x⟫_ℝ) := fun x ↦ by
      have hfd : HasFDerivAt (fun y ↦ f y ^ (2 * m) * (u y) ^ 2)
          (f x ^ (2 * m) • fderiv ℝ (fun y ↦ (u y) ^ 2) x +
            (u x) ^ 2 • fderiv ℝ (fun y ↦ f y ^ (2 * m)) x) x :=
        ((hf_cd1.pow (2 * m)).differentiable (by simp) x).hasFDerivAt.mul
          ((hu_cd1.pow 2).differentiable (by simp) x).hasFDerivAt
      have hmul : ⟪x, ∇ (fun y ↦ f y ^ (2 * m) * (u y) ^ 2) x⟫_ℝ =
          f x ^ (2 * m) * ⟪x, ∇ (fun y ↦ (u y) ^ 2) x⟫_ℝ +
            (u x) ^ 2 * ⟪x, ∇ (fun y ↦ f y ^ (2 * m)) x⟫_ℝ := by
        simp only [inner_gradient_right, RCLike.conj_to_real, hfd.fderiv, add_apply, smul_apply,
          smul_eq_mul]
      have h2 : ⟪x, ∇ (fun y ↦ (u y) ^ 2) x⟫_ℝ = 2 * u x * ⟪x, ∇ u x⟫_ℝ := by
        have hr := inner_gradient_rpow_of_pos (2 : ℝ) hu_cd1 hu_pos x
        simp_rw [Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hr; exact hr
      rw [hmul, hg_f2m x, h2]; ring
    have hibp := integral_radial_div_univ_eq_zero_of_decay hn1 ((hf_cd1.pow (2 * m)).mul
        (hu_cd1.pow 2))
      ⟨B₁, (n : ℝ), hn_pos, fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg (stereoConformalFactor_pos x).le _)
          (sq_nonneg _))]; exact hB₁ x⟩
      (((hI1ρ_int.const_mul (2 * m : ℝ)).add (hI3_int.const_mul 2)).congr
        (Eventually.of_forall fun x ↦ (hh_grad x).symm))
    simp_rw [hh_grad] at hibp
    rw [integral_add (hI1ρ_int.const_mul (2 * m : ℝ)) (hI3_int.const_mul 2),
      integral_const_mul, integral_const_mul] at hibp
    linarith
  let Q : Rn n → ℝ := fun x ↦ γ * (ε * f x ^ (2 * m) * (u x) ^ (1 + α) + f x ^ (-cAlpha m n α))
  have hcd1 : ContDiff ℝ 1 (fun y ↦ f y ^ (2 * m)) := hf_cd1.pow (2 * m)
  have hcd2 : ContDiff ℝ 1 (fun y ↦ (u y) ^ (1 + α)) :=
    hu_cd1.rpow_const_of_ne fun x ↦ (hu_pos x).ne'
  have hcd3 : ContDiff ℝ 1 (fun y ↦ f y ^ (-cAlpha m n α)) :=
    hf_cd1.rpow_const_of_ne fun x ↦ (stereoConformalFactor_pos x).ne'
  have hQ_grad_pt : ∀ x, ⟪x, ∇ Q x⟫_ℝ * (u x) ^ (1 - α) =
      γ * ((2 * m : ℝ) * ε * (f x ^ (2 * m) * (u x) ^ 2 * ρ x) +
        (1 + α) * ε * (f x ^ (2 * m) * u x * ⟪x, ∇ u x⟫_ℝ) +
        (-cAlpha m n α) * (f x ^ (-cAlpha m n α) * (u x) ^ (1 - α) * ρ x)) := fun x ↦ by
    have hfd : HasFDerivAt Q (γ • ((ε * f x ^ (2 * m)) • fderiv ℝ (fun y ↦ (u y) ^ (1 + α)) x +
        (u x) ^ (1 + α) • (ε • fderiv ℝ (fun y ↦ f y ^ (2 * m)) x) +
        fderiv ℝ (fun y ↦ f y ^ (-cAlpha m n α)) x)) x :=
      ((((hcd1.differentiable (by simp) x).hasFDerivAt.const_mul ε).mul
        (hcd2.differentiable (by simp) x).hasFDerivAt).add
        (hcd3.differentiable (by simp) x).hasFDerivAt).const_mul γ
    have hsplit : ⟪x, ∇ Q x⟫_ℝ = γ * (ε * f x ^ (2 * m) * ⟪x, ∇ (fun y ↦ (u y) ^ (1 + α)) x⟫_ℝ +
        (u x) ^ (1 + α) * (ε * ⟪x, ∇ (fun y ↦ f y ^ (2 * m)) x⟫_ℝ) +
        ⟪x, ∇ (fun y ↦ f y ^ (-cAlpha m n α)) x⟫_ℝ) := by
      simp only [inner_gradient_right, RCLike.conj_to_real, hfd.fderiv, add_apply, smul_apply,
        smul_eq_mul]
    have hg2 : ⟪x, ∇ (fun y ↦ (u y) ^ (1 + α)) x⟫_ℝ = (1 + α) * (u x) ^ α * ⟪x, ∇ u x⟫_ℝ := by
      simpa [show (1 + α) - 1 = α by ring] using inner_gradient_rpow_of_pos (1 + α) hu_cd1 hu_pos x
    have hu1 : (u x) ^ (1 + α) * (u x) ^ (1 - α) = (u x) ^ 2 := by
      rw [← Real.rpow_add (hu_pos x), show (1 + α) + (1 - α) = (2 : ℝ) by ring, Real.rpow_two]
    have hu2 : (u x) ^ α * (u x) ^ (1 - α) = u x := by
      rw [← Real.rpow_add (hu_pos x), show α + (1 - α) = (1 : ℝ) by ring, Real.rpow_one]
    rw [hsplit, hg_f2m x, hg2, inner_gradient_stereoConformalFactor_rpow (-cAlpha m n α) x]
    linear_combination γ * (2 * m : ℝ) * ε * f x ^ (2 * m) * ρ x * hu1 +
      γ * (1 + α) * ε * f x ^ (2 * m) * ⟪x, ∇ u x⟫_ℝ * hu2
  have hQ_decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ x,
      |Q x| ≤ C * (1 + ‖x‖) ^ (-(n : ℝ) + (α - 1) * ((2 * m : ℝ) - n) - δ) := by
    obtain ⟨C0, hC0, hconf⟩ := exists_conformalBounds_uNorth (m := m) (n := n) hv.continuous hv_pos
    have hC0_pos : 0 < C0 := lt_of_lt_of_le zero_lt_one hC0
    have hc_nn : 0 ≤ -cAlpha m n α := neg_nonneg.mpr (cAlpha_nonpos hnm hα_le)
    refine ⟨γ * (ε * C0 ^ (1 + α) + 1) * (4 : ℝ) ^ (-cAlpha m n α), (n : ℝ), hn_pos, fun x ↦ ?_⟩
    have hfpos := stereoConformalFactor_pos x
    rw [abs_of_nonneg (mul_nonneg hγ.le (add_nonneg (mul_nonneg (mul_nonneg hε
      (pow_nonneg hfpos.le _)) (Real.rpow_nonneg (hu_pos x).le _)) (Real.rpow_nonneg hfpos.le _)))]
    have hu1a : (u x) ^ (1 + α) ≤ C0 ^ (1 + α) * f x ^ ((((n : ℝ) - 2 * m) / 2) * (1 + α)) :=
      (Real.rpow_le_rpow (hu_pos x).le (hconf x).2 (by linarith)).trans_eq
        (by rw [Real.mul_rpow hC0_pos.le (Real.rpow_nonneg hfpos.le _), ← Real.rpow_mul hfpos.le])
    have ht1 : f x ^ (2 * m) * (u x) ^ (1 + α) ≤ C0 ^ (1 + α) * f x ^ (-cAlpha m n α) :=
      (mul_le_mul_of_nonneg_left hu1a (pow_nonneg hfpos.le _)).trans_eq (by
        rw [← Real.rpow_natCast (f x), mul_left_comm, ← Real.rpow_add hfpos]
        congr 2; rw [cAlpha_def]; push_cast; ring)
    have hfc : f x ^ (-cAlpha m n α) ≤ (4 : ℝ) ^ (-cAlpha m n α) *
        (1 + ‖x‖) ^ (-(n : ℝ) + (α - 1) * ((2 * m : ℝ) - n) - n) := by
      convert stereoConformalFactor_rpow_le_of_nonneg hc_nn x using 3; rw [cAlpha_def]; ring
    have hq1 : Q x ≤ γ * (ε * C0 ^ (1 + α) + 1) * f x ^ (-cAlpha m n α) := by
      have := mul_le_mul_of_nonneg_left ht1 hε; dsimp only [Q]; nlinarith [hγ.le]
    exact hq1.trans ((mul_le_mul_of_nonneg_left hfc (by positivity)).trans_eq (by ring))
  have hQ_ie : ∀ x, u x = ∫ y, ‖x - y‖ ^ p * (Q y * (u y) ^ (-α)) := fun x ↦ by
    change uNorth m n v x = _
    rw [(gjmsEq_imp_integralEq_north hodd hn hnm ε α hv hv_pos hsol).2 x, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hu1 : (u y) ^ (1 + α) * (u y) ^ (-α) = u y := by
      rw [← Real.rpow_add (hu_pos y), show (1 + α) + (-α) = 1 by ring, Real.rpow_one]
    dsimp only [Q, p, f, u] at hu1 ⊢; rw [gjmsNonlinearRHS_def]
    linear_combination -γ * ‖x - y‖ ^ (2 * m - n) * ε * stereoConformalFactor y ^ (2 * m) * hu1
  have h12_int : Integrable (fun x ↦ (2 * m : ℝ) * ε * (f x ^ (2 * m) * (u x) ^ 2 * ρ x) +
      (1 + α) * ε * (f x ^ (2 * m) * u x * ⟪x, ∇ u x⟫_ℝ)) volume :=
    (hI1ρ_int.const_mul ((2 * m : ℝ) * ε)).add (hI3_int.const_mul ((1 + α) * ε))
  have hpoho := pohozaev_integral_identity hn2 hnm hα0 hα1
    (contDiff_const.mul (((contDiff_const.mul hcd1).mul hcd2).add hcd3)) hQ_decay hu_pos hu_cd1
    (fun x ↦ by by_contra hnot; linarith [hu_pos x, hQ_ie x, integral_undef hnot]) hQ_ie
    ⟨fun _ ↦ ⟨c₁, hc₁, fun x ↦ (hu_bds x).1⟩, fun _ ↦ ⟨C₁, hC₁, fun x ↦ (hu_bds x).2⟩⟩
    (((h12_int.add (hI2ρ_int.const_mul (-cAlpha m n α))).const_mul γ).congr
      (Eventually.of_forall fun x ↦ (hQ_grad_pt x).symm))
  have hQ_u1a : ∀ x, Q x * (u x) ^ (1 - α) =
      γ * (ε * (f x ^ (2 * m) * (u x) ^ 2) + f x ^ (-cAlpha m n α) * (u x) ^ (1 - α)) := fun x ↦ by
    have hu1 : (u x) ^ (1 + α) * (u x) ^ (1 - α) = (u x) ^ 2 := by
      rw [← Real.rpow_add (hu_pos x), show (1 + α) + (1 - α) = (2 : ℝ) by ring, Real.rpow_two]
    dsimp only [Q]; linear_combination γ * ε * f x ^ (2 * m) * hu1
  rw [integral_congr_ae (Eventually.of_forall hQ_grad_pt),
    integral_congr_ae (Eventually.of_forall hQ_u1a),
    integral_const_mul, integral_add h12_int (hI2ρ_int.const_mul _),
    integral_add (hI1ρ_int.const_mul _) (hI3_int.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_add (hI1_int.const_mul ε) hI2_int, integral_const_mul] at hpoho
  have hcancel :
      (2 * m : ℝ) * ε * (∫ x, f x ^ (2 * m) * (u x) ^ 2 * ρ x) +
        (1 + α) * ε * (∫ x, f x ^ (2 * m) * u x * ⟪x, ∇ u x⟫_ℝ) +
        (-cAlpha m n α) * (∫ x, f x ^ (-cAlpha m n α) * (u x) ^ (1 - α) * ρ x) =
      cAlpha m n α * (ε * (∫ x, f x ^ (2 * m) * (u x) ^ 2) +
        ∫ x, f x ^ (-cAlpha m n α) * (u x) ^ (1 - α)) :=
    mul_left_cancel₀ hγ.ne' (by linear_combination hpoho)
  rw [hibp_u2] at hcancel
  have hsplit_w : ∀ {g : Rn n → ℝ}, Integrable g volume →
      ∫ x, g x * ((1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2)) = (∫ x, g x * ρ x) + ∫ x, g x := fun {g} hg ↦ by
    rw [← integral_add (integrable_mul_of_abs_le hg hρ_cont hρ_abs) hg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [← hρ_add x]; ring)
  rw [hsplit_w hI1_int, hsplit_w hI2_int]
  linear_combination hcancel + ε * (∫ x, f x ^ (2 * m) * (u x) ^ 2) * cAlpha_add_identity m n α

/-! ### Section 2: Case 2 Pohozaev Contradiction (`α_∞ > 2m / (2m - n)`) -/

private lemma tendsto_integral_gjmsRHS_atTop {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {ε α : ℕ → ℝ} {v : ℕ → Sn n → ℝ}
    (hv : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v k)) (hv_pos : ∀ k p, 0 < v k p)
    (hsol : ∀ k, GjmsEq m n (ε k) (α k) (v k)) (hε : ∀ k, 0 ≤ ε k)
    (hα : ∀ k, 0 < α k ∧ α k ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    (hu_zero : Tendsto (fun k ↦ uNorth m n (v k) 0) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ y, gjmsNonlinearRHS m n (ε k) (α k) (uNorth m n (v k)) y) atTop atTop := by
  have hn1 : 1 ≤ n := by omega
  let p : ℕ := 2 * m - n
  have hγ : 0 < gammaConst m n := gammaConst_pos hodd hn hnm
  set γ : ℝ := gammaConst m n
  let S : Set (Rn n) := ball 0 2 \ ball 0 1
  have hS_vol_pos : 0 < volume.real S := volume_real_annulus_pos hn1 zero_le_one one_lt_two
  rw [Filter.tendsto_atTop]; intro B
  set B' : ℝ := max B 1
  set C_B : ℝ := max 1 (γ * (2 ^ p * (1 + 2 ^ p)) * (B' + γ⁻¹))
  set c_B : ℝ := (2 / 5 : ℝ) ^ (((n : ℝ) + 2 * m) / 2) *
    C_B ^ (-(((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)))
  have hC_B_ge1 : 1 ≤ C_B := le_max_left _ _
  have hc_B_pos : 0 < c_B := by positivity
  filter_upwards [hu_zero.eventually (Iio_mem_nhds
    (lt_min zero_lt_one (by positivity) : 0 < min 1 (γ * (c_B * volume.real S))))] with k hk
  have hu0_lt1 : uNorth m n (v k) 0 < 1 := lt_of_lt_of_le hk (min_le_left _ _)
  have hu0_lt2 : uNorth m n (v k) 0 < γ * (c_B * volume.real S) :=
    lt_of_lt_of_le hk (min_le_right _ _)
  by_contra hnot; push Not at hnot
  have hI_le : ∫ y, gjmsNonlinearRHS m n (ε k) (α k) (uNorth m n (v k)) y ≤ B' :=
    hnot.le.trans (le_max_left B 1)
  let u := uNorth m n (v k)
  let F := gjmsNonlinearRHS m n (ε k) (α k) u
  have hF_pos : ∀ y, 0 < F y := fun y ↦ gjmsNonlinearRHS_pos (hε k) (uNorth_pos (hv_pos k) y)
  obtain ⟨_, hF_int, hF_pow, hF_wt⟩ :=
    integrable_gjmsNonlinearRHS_parts hn1 hnm (hε k) (hv k).continuous (hv_pos k)
  have hie := (gjmsEq_imp_integralEq_north hodd hn hnm (ε k) (α k) (hv k) (hv_pos k) (hsol k)).2
  have hmom_eq : ∫ y, ‖y‖ ^ p * F y = γ⁻¹ * u 0 := by
    have h0 := hie 0; simp only [zero_sub, norm_neg] at h0; field_simp [hγ.ne'] at h0 ⊢; linarith
  have hwt_le : ∫ y, (1 + ‖y‖ ^ p) * F y ≤ B' + γ⁻¹ := by
    have hadd : ∫ y, (1 + ‖y‖ ^ p) * F y = (∫ y, F y) + ∫ y, ‖y‖ ^ p * F y := by
      rw [← integral_add hF_int hF_pow]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hadd, hmom_eq]; nlinarith [inv_nonneg.mpr hγ.le]
  have hu_B2 : ∀ y ∈ ball (0 : Rn n) 2, u y ≤ C_B := fun y hy ↦ by
    have hy2 : ‖y‖ ^ p ≤ 2 ^ p := pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le p
    have hriesz_int : Integrable (fun z ↦ ‖y - z‖ ^ p * F z) volume := by
      by_contra hnot'
      have h0 : u y = 0 := by dsimp only [u]; rw [hie y, integral_undef hnot', mul_zero]
      linarith [uNorth_pos (m := m) (hv_pos k) y]
    have h1 := integral_mono hriesz_int (hF_wt.const_mul (2 ^ p * (1 + 2 ^ p))) fun z ↦ by
      have hsub : ‖y - z‖ ^ p ≤ 2 ^ p * (1 + 2 ^ p) * (1 + ‖z‖ ^ p) :=
        (norm_sub_pow_le_mul y z p).trans <| mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      exact (mul_le_mul_of_nonneg_right hsub (hF_pos z).le).trans_eq (by dsimp only [p, F]; ring)
    rw [integral_const_mul] at h1
    calc u y = γ * ∫ z, ‖y - z‖ ^ p * F z := hie y
      _ ≤ γ * (2 ^ p * (1 + 2 ^ p) * (B' + γ⁻¹)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hwt_le (by positivity)))
            hγ.le
      _ = γ * (2 ^ p * (1 + 2 ^ p)) * (B' + γ⁻¹) := by ring
      _ ≤ C_B := le_max_right _ _
  have hF_S : ∀ y ∈ S, c_B ≤ ‖y‖ ^ p * F y := fun y hy ↦ by
    have hy2 : ‖y‖ ≤ 2 := (mem_ball_zero_iff.mp hy.1).le
    have hy1 : 1 ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy.2)
    have hf_ge : (2 / 5 : ℝ) ≤ stereoConformalFactor y := by
      rw [stereoConformalFactor_def]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith [norm_nonneg y])
    have hc_le : -cAlpha m n (α k) ≤ ((n : ℝ) + 2 * m) / 2 := by
      rw [neg_cAlpha_eq]; have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
      nlinarith [(hα k).1]
    have hf_rpow := (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc_le).trans
      (Real.rpow_le_rpow (by norm_num) hf_ge (neg_nonneg.mpr (cAlpha_nonpos hnm (hα k).2)))
    have hu_rpow := (Real.rpow_le_rpow_of_exponent_le hC_B_ge1 (neg_le_neg (hα k).2)).trans
      (Real.rpow_le_rpow_of_nonpos (uNorth_pos (hv_pos k) y) (hu_B2 y hy.1)
        (neg_nonpos.mpr (hα k).1.le))
    have hF_ge : c_B ≤ F y := by
      dsimp only [F, c_B]; rw [gjmsNonlinearRHS_def]
      have h1 : 0 ≤ ε k * stereoConformalFactor y ^ (2 * m) * u y :=
        mul_nonneg (mul_nonneg (hε k) (pow_nonneg (stereoConformalFactor_pos y).le _))
          (uNorth_pos (hv_pos k) y).le
      linarith [mul_le_mul hf_rpow hu_rpow (by positivity) (by positivity)]
    exact (one_mul c_B).symm.trans_le
      (mul_le_mul (one_le_pow₀ hy1) hF_ge hc_B_pos.le (by positivity))
  have hS_int : c_B * volume.real S ≤ γ⁻¹ * u 0 := by
    rw [← hmom_eq]
    exact (const_mul_vol_le_setIntegral (measurableSet_ball.diff measurableSet_ball)
      ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne hF_pow.integrableOn
      hF_S).trans (setIntegral_le_integral (s := S) hF_pow
        (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (hF_pos y).le))
  have hcontra : γ * (c_B * volume.real S) ≤ u 0 :=
    (mul_le_mul_of_nonneg_left hS_int hγ.le).trans_eq (by field_simp [hγ.ne'])
  linarith

private lemma normalized_potential_asymptotics {n p : ℕ} (hp : 1 ≤ p)
    {FTilde uTilde : ℕ → Rn n → ℝ}
    (hF_nonneg : ∀ k y, 0 ≤ FTilde k y) (hF_int : ∀ k, Integrable (FTilde k) volume)
    (hF_pow : ∀ k, Integrable (fun y ↦ ‖y‖ ^ p * FTilde k y) volume)
    (hF_one : ∀ k, ∫ y, FTilde k y = 1)
    (ha_zero : Tendsto (fun k ↦ ∫ y, ‖y‖ ^ p * FTilde k y) atTop (𝓝 0))
    (hu_eq : ∀ k x, uTilde k x = ∫ y, ‖x - y‖ ^ p * FTilde k y) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ k x, |uTilde k x - ‖x‖ ^ p| ≤ d k * (‖x‖ ^ (p - 1) + 1) := by
  have hF_lin : ∀ k, Integrable (fun y ↦ ‖y‖ * FTilde k y) volume := fun k ↦
    ((hF_int k).add (hF_pow k)).mono'
      (continuous_norm.aestronglyMeasurable.mul (hF_int k).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg y) (hF_nonneg k y))]
        have hle : ‖y‖ ≤ 1 + ‖y‖ ^ p := by
          rcases le_or_gt ‖y‖ 1 with hy1 | hy1
          · linarith [pow_nonneg (norm_nonneg y) p]
          · have h1 := pow_le_pow_right₀ hy1.le hp; rw [pow_one] at h1; linarith
        dsimp only [Pi.add_apply]; nlinarith [hF_nonneg k y])
  let a : ℕ → ℝ := fun k ↦ ∫ y, ‖y‖ ^ p * FTilde k y
  let b : ℕ → ℝ := fun k ↦ ∫ y, ‖y‖ * FTilde k y
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦
    integral_nonneg fun y ↦ mul_nonneg (by positivity) (hF_nonneg k y)
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
    integral_nonneg fun y ↦ mul_nonneg (norm_nonneg y) (hF_nonneg k y)
  have hb_zero : Tendsto b atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set t : ℝ := ε / 2
    have ht : 0 < t := by positivity
    have hcoeff : 0 < (t ^ (p - 1))⁻¹ := inv_pos.mpr (pow_pos ht (p - 1))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha_zero (ε / 2 * t ^ (p - 1)) (by positivity)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nn k)]
    have hak : a k < ε / 2 * t ^ (p - 1) := by
      have h := hN k hk; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn k)] at h
    have hb_le : b k ≤ t + (t ^ (p - 1))⁻¹ * a k := by
      have h1 := integral_mono (hF_lin k)
        (((hF_int k).const_mul t).add ((hF_pow k).const_mul (t ^ (p - 1))⁻¹)) fun y ↦ by
          have hlin : ‖y‖ ≤ t + (t ^ (p - 1))⁻¹ * ‖y‖ ^ p := by
            rcases le_or_gt ‖y‖ t with hyt | hyt
            · linarith [mul_nonneg hcoeff.le (pow_nonneg (norm_nonneg y) p)]
            · have h2 : t ^ (p - 1) * ‖y‖ ≤ ‖y‖ ^ p :=
                (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hyt.le (p - 1))
                  (norm_nonneg y)).trans_eq (by conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ])
              have h3 := mul_le_mul_of_nonneg_left h2 hcoeff.le
              rw [← mul_assoc, inv_mul_cancel₀ (pow_pos ht (p - 1)).ne', one_mul] at h3; linarith
          change ‖y‖ * FTilde k y ≤ t * FTilde k y + (t ^ (p - 1))⁻¹ * (‖y‖ ^ p * FTilde k y)
          nlinarith [hF_nonneg k y]
      dsimp only [Pi.add_apply] at h1
      rwa [integral_add ((hF_int k).const_mul t) ((hF_pow k).const_mul _),
        integral_const_mul, integral_const_mul, hF_one k, mul_one] at h1
    have hprod : (t ^ (p - 1))⁻¹ * a k < ε / 2 :=
      (mul_lt_mul_of_pos_left hak hcoeff).trans_eq (by field_simp [(pow_pos ht (p - 1)).ne'])
    dsimp only [t] at hb_le; linarith
  let d : ℕ → ℝ := fun k ↦ (p : ℝ) * 2 ^ (p - 1) * (b k + a k)
  refine ⟨d, by simpa [d] using (hb_zero.add ha_zero).const_mul ((p : ℝ) * 2 ^ (p - 1)),
    fun k x ↦ ?_⟩
  have hker_int : Integrable (fun y ↦ ‖x - y‖ ^ p * FTilde k y) volume :=
    (((hF_int k).add (hF_pow k)).const_mul (2 ^ p * (1 + ‖x‖ ^ p))).mono'
      (((continuous_const.sub continuous_id).norm.pow p).aestronglyMeasurable.mul
        (hF_int k).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hF_nonneg k y))]
        dsimp only [Pi.add_apply]
        exact (mul_le_mul_of_nonneg_right (norm_sub_pow_le_mul x y p) (hF_nonneg k y)).trans_eq
          (by ring))
  have hdiff : uTilde k x - ‖x‖ ^ p = ∫ y, (‖x - y‖ ^ p - ‖x‖ ^ p) * FTilde k y := by
    have hmul : ‖x‖ ^ p = ∫ y, ‖x‖ ^ p * FTilde k y := by rw [integral_const_mul, hF_one k, mul_one]
    conv_lhs => rw [hu_eq k x, hmul]
    rw [← integral_sub hker_int ((hF_int k).const_mul (‖x‖ ^ p))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  rw [hdiff]
  have hle : |∫ y, (‖x - y‖ ^ p - ‖x‖ ^ p) * FTilde k y| ≤
      ∫ y, (p : ℝ) * 2 ^ (p - 1) * (‖x‖ ^ (p - 1) * (‖y‖ * FTilde k y) + ‖y‖ ^ p * FTilde k y) := by
    refine abs_integral_le_integral_abs.trans (integral_mono
      (hker_int.sub ((hF_int k).const_mul (‖x‖ ^ p)) |>.congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)).abs
      ((((hF_lin k).const_mul (‖x‖ ^ (p - 1))).add (hF_pow k)).const_mul _) fun y ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hF_nonneg k y)]
    have h1 := abs_pow_sub_pow_le_poho (norm_nonneg (x - y)) (norm_nonneg x)
      (norm_sub_le x y) (by linarith [norm_nonneg y]) p
    have h2 : |‖x - y‖ - ‖x‖| ≤ ‖y‖ := by
      simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (x - y) x
    have h4 : ‖y‖ * ‖y‖ ^ (p - 1) = ‖y‖ ^ p := by
      conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ']
    have hker : |‖x - y‖ ^ p - ‖x‖ ^ p| ≤
        (p : ℝ) * 2 ^ (p - 1) * (‖x‖ ^ (p - 1) * ‖y‖ + ‖y‖ ^ p) :=
      calc |‖x - y‖ ^ p - ‖x‖ ^ p| ≤ ‖y‖ * ((p : ℝ) * (‖x‖ + ‖y‖) ^ (p - 1)) := h1.trans (by gcongr)
        _ ≤ ‖y‖ * ((p : ℝ) * (2 ^ (p - 1) * (‖x‖ ^ (p - 1) + ‖y‖ ^ (p - 1)))) := by
            gcongr; exact add_pow_le_two_pow_mul_poho (norm_nonneg x) (norm_nonneg y) (p - 1)
        _ = (p : ℝ) * 2 ^ (p - 1) * (‖x‖ ^ (p - 1) * ‖y‖ + ‖y‖ ^ p) := by
            linear_combination (p : ℝ) * 2 ^ (p - 1) * h4
    exact (mul_le_mul_of_nonneg_right hker (hF_nonneg k y)).trans_eq (by ring)
  rw [integral_const_mul, integral_add ((hF_lin k).const_mul _) (hF_pow k),
    integral_const_mul] at hle
  have hsum : ‖x‖ ^ (p - 1) * b k + a k ≤ (b k + a k) * (‖x‖ ^ (p - 1) + 1) := by
    nlinarith [ha_nn k, hb_nn k, pow_nonneg (norm_nonneg x) (p - 1)]
  exact hle.trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [d]; ring))

private lemma uTilde_ball_and_inv_bounds {n p : ℕ} {g : Rn n → ℝ} {c : ℝ}
    (hbd : ∀ y, |g y - ‖y‖ ^ p| ≤ c * (‖y‖ ^ (p - 1) + 1))
    {x : Rn n} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) :
    (‖x‖ ^ p - 2 * c ≤ g x ∧ g x ≤ 1 + 2 * c) ∧
    (1 - 2 * c ≤ ‖x‖ ^ p * g ((‖x‖ ^ 2)⁻¹ • x) ∧ ‖x‖ ^ p * g ((‖x‖ ^ 2)⁻¹ • x) ≤ 1 + 2 * c) := by
  have hc : 0 ≤ c := by
    have := hbd 0; have : (0 : ℝ) < ‖(0 : Rn n)‖ ^ (p - 1) + 1 := by positivity
    nlinarith [abs_nonneg (g 0 - ‖(0 : Rn n)‖ ^ p)]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hb_x := abs_sub_le_iff.mp (hbd x)
  have h1 : ‖x‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1.le
  have h2 : ‖x‖ ^ (p - 1) ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1.le
  set y : Rn n := (‖x‖ ^ 2)⁻¹ • x
  have hy_norm : ‖y‖ = ‖x‖⁻¹ := norm_inv_smul_eq hx0
  have hy_ge1 : 1 ≤ ‖y‖ := by rw [hy_norm]; exact (one_le_inv₀ hx_pos).mpr hx1.le
  have hb_y := abs_sub_le_iff.mp (hbd y)
  have hpm1 : ‖y‖ ^ (p - 1) ≤ ‖y‖ ^ p := pow_le_pow_right₀ hy_ge1 (Nat.sub_le p 1)
  have h1le : (1 : ℝ) ≤ ‖y‖ ^ p := one_le_pow₀ hy_ge1
  have hcancel : ‖x‖ ^ p * ‖y‖ ^ p = 1 := by
    rw [hy_norm, inv_pow, mul_inv_cancel₀ (pow_ne_zero p hx_pos.ne')]
  have hlo : (1 - 2 * c) * ‖y‖ ^ p ≤ g y := by nlinarith
  have hhi : g y ≤ (1 + 2 * c) * ‖y‖ ^ p := by nlinarith
  exact ⟨⟨by nlinarith, by nlinarith⟩,
    (mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq'
      (by linear_combination (1 - 2 * c) * hcancel),
    (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq
      (by linear_combination (1 + 2 * c) * hcancel)⟩

private lemma tendsto_of_uTilde_bound {n p : ℕ} {uTilde : ℕ → Rn n → ℝ}
    {d : ℕ → ℝ} (hd_zero : Tendsto d atTop (𝓝 0))
    (hd_bd : ∀ k x, |uTilde k x - ‖x‖ ^ p| ≤ d k * (‖x‖ ^ (p - 1) + 1)) (y : Rn n) :
    Tendsto (fun k ↦ uTilde k y) atTop (𝓝 (‖y‖ ^ p)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa [Real.norm_eq_abs] using hd_bd k y)
      (by simpa using hd_zero.mul_const (‖y‖ ^ (p - 1) + 1))

private lemma tendsto_inv_scaled_uTilde {n p : ℕ} {uTilde : ℕ → Rn n → ℝ}
    {d : ℕ → ℝ} (hd_zero : Tendsto d atTop (𝓝 0))
    (hd_bd : ∀ k x, |uTilde k x - ‖x‖ ^ p| ≤ d k * (‖x‖ ^ (p - 1) + 1))
    {x : Rn n} (hx : x ≠ 0) :
    Tendsto (fun k ↦ ‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) atTop (𝓝 1) := by
  have h := (tendsto_of_uTilde_bound hd_zero hd_bd ((‖x‖ ^ 2)⁻¹ • x)).const_mul (‖x‖ ^ p)
  rwa [norm_inv_smul_eq hx, inv_pow, mul_inv_cancel₀ (pow_ne_zero p (norm_pos_iff.mpr hx).ne')] at h

private lemma eventually_pohozaev_lhs_neg {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {uTilde : ℕ → Rn n → ℝ} {d : ℕ → ℝ}
    (hu_cont : ∀ k, Continuous (uTilde k)) (hu_pos : ∀ k x, 0 < uTilde k x)
    (hu_int : ∀ k, Integrable (fun x ↦
      stereoConformalFactor x ^ (2 * m) * (uTilde k x) ^ 2 * pohoWeight x) volume)
    (hd_zero : Tendsto d atTop (𝓝 0))
    (hd_bd : ∀ k x, |uTilde k x - ‖x‖ ^ (2 * m - n : ℕ)| ≤ d k * (‖x‖ ^ (2 * m - n - 1 : ℕ) + 1)) :
    ∀ᶠ k in atTop,
      ∫ x, stereoConformalFactor x ^ (2 * m) * (uTilde k x) ^ 2 * pohoWeight x < 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p : ℕ := 2 * m - n
  have hp1 : 1 ≤ p := by omega
  let f : Rn n → ℝ := stereoConformalFactor
  let B1 : Set (Rn n) := ball 0 1
  let H : ℕ → Rn n → ℝ := fun k x ↦ f x ^ (2 * m) * pohoWeight x *
    ((uTilde k x) ^ 2 - (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ 2)
  let H_lim : Rn n → ℝ := fun x ↦ f x ^ (2 * m) * pohoWeight x * (‖x‖ ^ (2 * p) - 1)
  have hf_w_le : ∀ x, f x ^ (2 * m) * |pohoWeight x| ≤ 2 ^ (2 * m) := fun x ↦ by
    simpa only [mul_one] using mul_le_mul (pow_le_pow_left₀ (stereoConformalFactor_pos x).le
      (stereoConformalFactor_le_two x) _) (abs_pohoWeight_le_one x) (abs_nonneg _) (by positivity)
  have hinv_eq : ∀ k, ∫ x, f x ^ (2 * m) * (uTilde k x) ^ 2 * pohoWeight x =
      ∫ x in B1, H k x := fun k ↦ by
    let g := fun x ↦ f x ^ (2 * m) * (uTilde k x) ^ 2 * pohoWeight x
    rw [← integral_add_compl measurableSet_ball (hu_int k),
      setIntegral_compl_ball_eq_ball_inversion hn g]
    have hterm_ae :
        (fun x ↦ ‖x‖ ^ (-2 * (n : ℝ)) * g ((‖x‖ ^ 2)⁻¹ • x)) =ᵐ[volume.restrict B1]
          fun x ↦ -(f x ^ (2 * m) * pohoWeight x *
            (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ 2) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
      refine (ae_ne_zero hn).mono fun x hx _ ↦ ?_
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hf_inv : f ((‖x‖ ^ 2)⁻¹ • x) ^ (2 * m) = ‖x‖ ^ (4 * m) * f x ^ (2 * m) := by
        dsimp only [f]; rw [stereoConformalFactor_inv_smul hx, mul_pow, ← pow_mul]; ring
      have hpow : ‖x‖ ^ (-2 * (n : ℝ)) * ‖x‖ ^ (4 * m) = (‖x‖ ^ p) ^ 2 := by
        rw [← Real.rpow_natCast ‖x‖ (4 * m), ← Real.rpow_add hx0, ← pow_mul,
          ← Real.rpow_natCast ‖x‖ (p * 2)]
        congr 1; dsimp only [p]; push_cast [Nat.cast_sub hnm.le]; ring
      dsimp only [g]; rw [hf_inv, pohoWeight_inv_smul hx, mul_pow]
      linear_combination -(f x ^ (2 * m) * pohoWeight x * (uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ 2) * hpow
    have hinv_int : IntegrableOn (fun x ↦ -(f x ^ (2 * m) * pohoWeight x *
        (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ 2)) B1 volume := by
      refine (integrableOn_const (C := 2 ^ (2 * m) * (1 + 2 * d k) ^ 2)
        measure_ball_lt_top.ne).mono'
        (((((continuous_stereoConformalFactor.pow _).measurable.mul
          continuous_pohoWeight.measurable).mul (((measurable_norm.pow_const p).mul
            ((hu_cont k).measurable.comp measurable_inv_smul)).pow_const 2)).neg
          ).aestronglyMeasurable) ?_
      rw [ae_restrict_iff' measurableSet_ball]
      refine (ae_ne_zero hn).mono fun x hx hxb ↦ ?_
      have hb := uTilde_ball_and_inv_bounds (hd_bd k) hx (mem_ball_zero_iff.mp hxb)
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
        abs_of_pos (pow_pos (stereoConformalFactor_pos x) _),
        abs_of_nonneg (sq_nonneg (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)))]
      exact mul_le_mul (hf_w_le x) (pow_le_pow_left₀ (mul_nonneg (by positivity) (hu_pos k _).le)
        hb.2.2 2) (sq_nonneg _) (by positivity)
    rw [integral_congr_ae hterm_ae, ← integral_add (hu_int k).integrableOn hinv_int]
    exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by dsimp only [g, H]; ring
  have hH_tendsto : Tendsto (fun k ↦ ∫ x in B1, H k x) atTop (𝓝 (∫ x in B1, H_lim x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (2 : ℝ) ^ (2 * m) * 5)
      (Eventually.of_forall fun k ↦
        (((continuous_stereoConformalFactor.pow _).measurable.mul continuous_pohoWeight.measurable
          |>.mul (((hu_cont k).measurable.pow_const 2).sub (((measurable_norm.pow_const p).mul
            ((hu_cont k).measurable.comp measurable_inv_smul)).pow_const 2)))).aestronglyMeasurable)
      ?_ (integrableOn_const measure_ball_lt_top.ne) ?_
    · filter_upwards [hd_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with k hk
      rw [ae_restrict_iff' measurableSet_ball]
      refine (ae_ne_zero hn).mono fun x hx hxb ↦ ?_
      have hb := uTilde_ball_and_inv_bounds (hd_bd k) hx (mem_ball_zero_iff.mp hxb)
      have ha : (uTilde k x) ^ 2 ≤ (3 / 2) ^ 2 :=
        pow_le_pow_left₀ (hu_pos k x).le (by linarith [hb.1.2]) 2
      have hbi : (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ 2 ≤ (3 / 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) (hu_pos k _).le) (by linarith [hb.2.2]) 2
      have hdiff_le : |(uTilde k x) ^ 2 - (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ 2| ≤ 5 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (uTilde k x),
          sq_nonneg (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x))]
      dsimp only [H]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (pow_pos (stereoConformalFactor_pos x) _)]
      exact mul_le_mul (hf_w_le x) hdiff_le (abs_nonneg _) (by positivity)
    · rw [ae_restrict_iff' measurableSet_ball]
      refine (ae_ne_zero hn).mono fun x hx _ ↦ ?_
      have h1 : Tendsto (fun k ↦ (uTilde k x) ^ 2) atTop (𝓝 (‖x‖ ^ (2 * p))) := by
        have h := (tendsto_of_uTilde_bound hd_zero hd_bd x).pow 2
        rwa [← pow_mul, mul_comm p 2] at h
      have h2 : Tendsto (fun k ↦ (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ 2) atTop (𝓝 1) := by
        simpa [one_pow] using (tendsto_inv_scaled_uTilde hd_zero hd_bd hx).pow 2
      exact tendsto_const_nhds.mul (h1.sub h2)
  have hlim_neg : ∫ x in B1, H_lim x < 0 := by
    have hH_neg_int : IntegrableOn (fun x ↦ -H_lim x) B1 volume :=
      (((((continuous_stereoConformalFactor.pow _).mul continuous_pohoWeight).mul
        ((continuous_norm.pow _).sub continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall).neg
    set c₀ : ℝ := (8 / 5 : ℝ) ^ (2 * m) * (3 / 5) * (3 / 4)
    have hsub : ball (0 : Rn n) (1 / 2) ⊆ B1 := Metric.ball_subset_ball (by norm_num)
    have h1 := const_mul_vol_le_setIntegral (c := c₀) measurableSet_ball measure_ball_lt_top.ne
      (hH_neg_int.mono_set hsub) fun x hx ↦ by
        have hx2 : ‖x‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp hx).le
        have hf_ge : (8 / 5 : ℝ) ≤ f x := by
          dsimp only [f]; rw [stereoConformalFactor_def, le_div_iff₀ (by positivity)]
          nlinarith [norm_nonneg x]
        have hw_ge : (3 / 5 : ℝ) ≤ pohoWeight x := by
          dsimp only [pohoWeight]; rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg x]
        have hpow_le : ‖x‖ ^ (2 * p) ≤ 1 / 4 :=
          (pow_le_pow_left₀ (norm_nonneg x) hx2 _).trans <|
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 2 ≤ 2 * p)).trans_eq
              (by norm_num)
        dsimp only [H_lim, c₀]
        rw [show -(f x ^ (2 * m) * pohoWeight x * (‖x‖ ^ (2 * p) - 1)) =
          f x ^ (2 * m) * pohoWeight x * (1 - ‖x‖ ^ (2 * p)) by ring]
        exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) hf_ge _) hw_ge
          (by norm_num) (by positivity)) (by linarith) (by norm_num) (by positivity)
    have hneg_ge := h1.trans (setIntegral_mono_set hH_neg_int
      (ae_restrict_of_forall_mem measurableSet_ball fun x hxb ↦ by
        have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hxb).le
        have hpow1 : ‖x‖ ^ (2 * p) ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
        dsimp only [Pi.zero_apply, H_lim]
        nlinarith [mul_nonneg (pow_nonneg (stereoConformalFactor_pos x).le (2 * m))
          (pohoWeight_nonneg_of_le_one hx1)]) hsub.eventuallySubset)
    rw [integral_neg] at hneg_ge
    have hvol := volume_real_ball_pos hn (by norm_num : (0 : ℝ) < 1 / 2)
    linarith [mul_pos (by positivity : 0 < c₀) hvol]
  filter_upwards [hH_tendsto.eventually (Iio_mem_nhds hlim_neg)] with k hk
  rwa [hinv_eq k]

private lemma eventually_pohozaev_rhs_pos {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 * m)
    {α : ℕ → ℝ} {α_inf : ℝ} {uTilde : ℕ → Rn n → ℝ} {d : ℕ → ℝ}
    (hα_bounds : ∀ k, 0 < α k ∧ α k ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    (hα_lim : Tendsto α atTop (𝓝 α_inf)) (hα_gt1 : 1 < α_inf)
    (hu_cont : ∀ k, Continuous (uTilde k)) (hu_pos : ∀ k x, 0 < uTilde k x)
    (hu_int : ∀ k, Integrable (fun x ↦
      stereoConformalFactor x ^ (-cAlpha m n (α k)) * (uTilde k x) ^ (1 - α k) *
        pohoWeight x) volume)
    (hd_zero : Tendsto d atTop (𝓝 0))
    (hd_bd : ∀ k x, |uTilde k x - ‖x‖ ^ (2 * m - n : ℕ)| ≤ d k * (‖x‖ ^ (2 * m - n - 1 : ℕ) + 1)) :
    ∀ᶠ k in atTop, 0 < ∫ x, stereoConformalFactor x ^ (-cAlpha m n (α k)) *
      (uTilde k x) ^ (1 - α k) * pohoWeight x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p : ℕ := 2 * m - n
  have hp1 : 1 ≤ p := by omega
  have hp_cast : (p : ℝ) = (2 * m : ℝ) - n := by rw [Nat.cast_sub hnm.le]; push_cast; ring
  let A : ℝ := ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)
  let f : Rn n → ℝ := stereoConformalFactor
  let B1 : Set (Rn n) := ball 0 1
  have hc_inf_nn : 0 ≤ -cAlpha m n α_inf := neg_nonneg.mpr
    (cAlpha_nonpos hnm (le_of_tendsto hα_lim (Eventually.of_forall fun k ↦ (hα_bounds k).2)))
  have hneg_exp : (p : ℝ) * (1 - α_inf) < 0 := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp1
    nlinarith
  let neg_lim : Rn n → ℝ := fun x ↦ f x ^ (-cAlpha m n α_inf) * pohoWeight x
  let pos_lim : Rn n → ℝ := fun x ↦ neg_lim x * ‖x‖ ^ ((p : ℝ) * (1 - α_inf))
  have hneg_lim_cont : Continuous neg_lim :=
    (continuous_stereoConformalFactor.rpow_const fun x ↦
      Or.inl (stereoConformalFactor_pos x).ne').mul continuous_pohoWeight
  have hneg_lim_int : IntegrableOn neg_lim B1 volume :=
    (hneg_lim_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hneg_lim_le : ∀ {x}, ‖x‖ ≤ 1 → neg_lim x ≤ (2 : ℝ) ^ (-cAlpha m n α_inf) := fun {x} hx ↦ by
    have h1 := Real.rpow_le_rpow (stereoConformalFactor_pos x).le
      (stereoConformalFactor_le_two x) hc_inf_nn
    simpa only [neg_lim, mul_one] using mul_le_mul h1
      ((le_abs_self _).trans (abs_pohoWeight_le_one x))
      (pohoWeight_nonneg_of_le_one hx) (by positivity)
  let S' : Set (Rn n) := ball 0 (3 / 4) \ ball 0 (1 / 2)
  have h34_gt1 : (1 : ℝ) < (3 / 4 : ℝ) ^ ((p : ℝ) * (1 - α_inf)) := by
    conv_lhs => rw [← Real.one_rpow ((p : ℝ) * (1 - α_inf))]
    exact Real.rpow_lt_rpow_of_neg (by norm_num) (by norm_num) hneg_exp
  set cJ : ℝ := (7 / 32 : ℝ) * ((3 / 4 : ℝ) ^ ((p : ℝ) * (1 - α_inf)) - 1)
  set J : ℝ := cJ * volume.real S'
  have hJ_pos : 0 < J := mul_pos (mul_pos (by norm_num) (sub_pos.mpr h34_gt1))
    (volume_real_annulus_pos hn (by norm_num) (by norm_num))
  have hvol1_pos : (0 : ℝ) < volume.real B1 := volume_real_ball_pos hn zero_lt_one
  set r : ℝ := min (1 / 4) (J / (4 * (2 : ℝ) ^ (-cAlpha m n α_inf) * volume.real B1))
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_le_quarter : r ≤ 1 / 4 := min_le_left _ _
  have hr_lt_half : r < 1 / 2 := lt_of_le_of_lt hr_le_quarter (by norm_num)
  have hr_small : (2 : ℝ) ^ (-cAlpha m n α_inf) * r ^ n * volume.real B1 < J / 2 := by
    have hrn : r ^ n ≤ r := by
      simpa [pow_one] using pow_le_pow_of_le_one hr_pos.le (hr_le_quarter.trans (by norm_num)) hn
    have hle : (2 : ℝ) ^ (-cAlpha m n α_inf) * r ^ n * volume.real B1 ≤ J / 4 :=
      calc (2 : ℝ) ^ (-cAlpha m n α_inf) * r ^ n * volume.real B1
          ≤ (2 : ℝ) ^ (-cAlpha m n α_inf) *
              (J / (4 * (2 : ℝ) ^ (-cAlpha m n α_inf) * volume.real B1)) * volume.real B1 := by
            gcongr; exact hrn.trans (min_le_right _ _)
        _ = J / 4 := by field_simp [hvol1_pos.ne']
    linarith
  let Ann : Set (Rn n) := B1 \ ball 0 r
  have hAnn_meas : MeasurableSet Ann := measurableSet_ball.diff measurableSet_ball
  have hAnn_fin : volume Ann ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hpos_lim_int : IntegrableOn pos_lim Ann volume :=
    (integrableOn_const (C := (2 : ℝ) ^ (-cAlpha m n α_inf) * r ^ ((p : ℝ) * (1 - α_inf)))
      hAnn_fin).mono'
      (hneg_lim_cont.measurable.mul (measurable_norm.pow_const _)).aestronglyMeasurable
      (ae_restrict_of_forall_mem hAnn_meas fun x hx ↦ by
        have hxr : r ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx.2)
        have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx.1).le
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (stereoConformalFactor_pos x).le _) (pohoWeight_nonneg_of_le_one hx1))
          (Real.rpow_nonneg (norm_nonneg x) _))]
        exact mul_le_mul (hneg_lim_le hx1) (Real.rpow_le_rpow_of_nonpos hr_pos hxr hneg_exp.le)
          (Real.rpow_nonneg (norm_nonneg x) _) (by positivity))
  have hgap : J / 2 < (∫ x in Ann, pos_lim x) - ∫ x in B1, neg_lim x := by
    have hsub_r : ball (0 : Rn n) r ⊆ B1 :=
      Metric.ball_subset_ball (hr_lt_half.le.trans (by norm_num))
    have hB1_split : ∫ x in B1, neg_lim x =
        (∫ x in Ann, neg_lim x) + ∫ x in ball (0 : Rn n) r, neg_lim x := by
      rw [← Set.sdiff_union_of_subset hsub_r, setIntegral_union Set.disjoint_sdiff_left
        measurableSet_ball (hneg_lim_int.mono_set Set.sdiff_subset) (hneg_lim_int.mono_set hsub_r)]
    have hBr_le : ∫ x in ball (0 : Rn n) r, neg_lim x < J / 2 := by
      have h1 := setIntegral_le_const_mul_vol measurableSet_ball measure_ball_lt_top.ne
        (hneg_lim_int.mono_set hsub_r)
        fun x hx ↦ hneg_lim_le ((mem_ball_zero_iff.mp hx).le.trans (by linarith))
      rw [Measure.real, Measure.addHaar_ball volume 0 hr_pos.le, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Measure.real,
        ← mul_assoc] at h1
      exact lt_of_le_of_lt h1 hr_small
    have hAnn_ge : J ≤ (∫ x in Ann, pos_lim x) - ∫ x in Ann, neg_lim x := by
      rw [← integral_sub hpos_lim_int (hneg_lim_int.mono_set Set.sdiff_subset)]
      have hS'_sub : S' ⊆ Ann := fun x hx ↦
        ⟨Metric.ball_subset_ball (by norm_num) hx.1,
          fun hxr ↦ hx.2 (Metric.ball_subset_ball hr_lt_half.le hxr)⟩
      have hdiff_int : IntegrableOn (fun x ↦ pos_lim x - neg_lim x) Ann volume :=
        hpos_lim_int.sub (hneg_lim_int.mono_set Set.sdiff_subset)
      have h1 := const_mul_vol_le_setIntegral (measurableSet_ball.diff measurableSet_ball)
        ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne
        (hdiff_int.mono_set hS'_sub) fun x hx ↦ by
          have hx34 : ‖x‖ < 3 / 4 := mem_ball_zero_iff.mp hx.1
          have hx12 : 1 / 2 ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx.2)
          have hf_ge1 : (1 : ℝ) ≤ f x := by
            dsimp only [f]; rw [stereoConformalFactor_def, one_le_div (by positivity)]
            nlinarith [norm_nonneg x]
          have hw_ge : (7 / 32 : ℝ) ≤ pohoWeight x := by
            dsimp only [pohoWeight]; rw [le_div_iff₀ (by positivity)]; nlinarith [norm_nonneg x]
          have hrp := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx12) hx34.le
            hneg_exp.le
          have h12 : (7 / 32 : ℝ) ≤ neg_lim x := by
            simpa only [neg_lim, one_mul] using mul_le_mul (Real.one_le_rpow hf_ge1 hc_inf_nn) hw_ge
              (by norm_num) (by positivity)
          change cJ ≤ neg_lim x * ‖x‖ ^ ((p : ℝ) * (1 - α_inf)) - neg_lim x
          rw [show neg_lim x * ‖x‖ ^ ((p : ℝ) * (1 - α_inf)) - neg_lim x =
            neg_lim x * (‖x‖ ^ ((p : ℝ) * (1 - α_inf)) - 1) by ring]
          exact mul_le_mul h12 (by linarith) (sub_nonneg.mpr h34_gt1.le) (by positivity)
      exact h1.trans (setIntegral_mono_set hdiff_int
        (ae_restrict_of_forall_mem hAnn_meas fun x hx ↦ by
          have hxr : r ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx.2)
          have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.1
          have hrp : (1 : ℝ) ≤ ‖x‖ ^ ((p : ℝ) * (1 - α_inf)) := by
            conv_lhs => rw [← Real.one_rpow ((p : ℝ) * (1 - α_inf))]
            exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hr_pos hxr) hx1.le hneg_exp.le
          have hfac : 0 ≤ neg_lim x := mul_nonneg
            (Real.rpow_nonneg (stereoConformalFactor_pos x).le _)
            (pohoWeight_nonneg_of_le_one hx1.le)
          dsimp only [Pi.zero_apply, pos_lim, neg_lim]; nlinarith) hS'_sub.eventuallySubset)
    linarith
  let pos_k : ℕ → Rn n → ℝ := fun k x ↦
    f x ^ (-cAlpha m n (α k)) * pohoWeight x * (uTilde k x) ^ (1 - α k)
  let neg_k : ℕ → Rn n → ℝ := fun k x ↦
    f x ^ (-cAlpha m n (α k)) * pohoWeight x * (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ (1 - α k)
  have hc_tend : Tendsto (fun k ↦ -cAlpha m n (α k)) atTop (𝓝 (-cAlpha m n α_inf)) := by
    simp_rw [cAlpha_def]; exact ((hα_lim.mul_const _).sub_const _).neg
  have h1a_tend : Tendsto (fun k ↦ 1 - α k) atTop (𝓝 (1 - α_inf)) := tendsto_const_nhds.sub hα_lim
  have hpos_tend : Tendsto (fun k ↦ ∫ x in Ann, pos_k k x) atTop (𝓝 (∫ x in Ann, pos_lim x)) := by
    have hrp2_le1 : r ^ p / 2 ≤ 1 := by
      have : r ^ p ≤ 1 := pow_le_one₀ hr_pos.le (hr_le_quarter.trans (by norm_num)); linarith
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2) * (r ^ p / 2) ^ (1 - A))
      (Eventually.of_forall fun k ↦
        (((continuous_stereoConformalFactor.rpow_const fun x ↦
          Or.inl (stereoConformalFactor_pos x).ne').mul continuous_pohoWeight).mul
          ((hu_cont k).rpow_const fun x ↦ Or.inl (hu_pos k x).ne')).aestronglyMeasurable)
      ?_ (integrableOn_const hAnn_fin) ?_
    · filter_upwards [hα_lim.eventually (Ioi_mem_nhds hα_gt1),
        hd_zero.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < r ^ p / 4))] with k hα1 hk
      refine ae_restrict_of_forall_mem hAnn_meas fun x hx ↦ ?_
      have hxr : r ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx.2)
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx.1
      have hb := uTilde_ball_and_inv_bounds (hd_bd k)
        (norm_pos_iff.mp (lt_of_lt_of_le hr_pos hxr)) hx1
      have hrp : r ^ p ≤ ‖x‖ ^ p := pow_le_pow_left₀ hr_pos.le hxr p
      have hur : (uTilde k x) ^ (1 - α k) ≤ (r ^ p / 2) ^ (1 - A) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hb.1.1]) (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_ge (by positivity) hrp2_le1
            (by linarith [(hα_bounds k).2]))
      dsimp only [pos_k]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (stereoConformalFactor_pos x).le _) (pohoWeight_nonneg_of_le_one hx1.le))
        (Real.rpow_nonneg (hu_pos k x).le _))]
      exact mul_le_mul (stereoConformalFactor_neg_cAlpha_mul_pohoWeight_le hnm (hα_bounds k).1
        (hα_bounds k).2 hx1.le) hur (Real.rpow_nonneg (hu_pos k x).le _) (by positivity)
    · refine ae_restrict_of_forall_mem hAnn_meas fun x hx ↦ ?_
      have hx_pos : 0 < ‖x‖ :=
        lt_of_lt_of_le hr_pos (not_lt.mp (by simpa [mem_ball_zero_iff] using hx.2))
      have h2 : Tendsto (fun k ↦ (uTilde k x) ^ (1 - α k)) atTop
          (𝓝 (‖x‖ ^ ((p : ℝ) * (1 - α_inf)))) := by
        have h := (tendsto_of_uTilde_bound hd_zero hd_bd x).rpow h1a_tend
          (Or.inl (pow_pos hx_pos p).ne')
        rwa [← Real.rpow_natCast ‖x‖ p, ← Real.rpow_mul hx_pos.le] at h
      exact ((tendsto_const_nhds.rpow hc_tend (Or.inl (stereoConformalFactor_pos x).ne')).mul
        tendsto_const_nhds).mul h2
  have hneg_tend : Tendsto (fun k ↦ ∫ x in B1, neg_k k x) atTop (𝓝 (∫ x in B1, neg_lim x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (2 : ℝ) ^ (((n : ℝ) + 2 * m) / 2) * (1 / 2 : ℝ) ^ (1 - A))
      (Eventually.of_forall fun k ↦
        ((((continuous_stereoConformalFactor.rpow_const fun x ↦
          Or.inl (stereoConformalFactor_pos x).ne').measurable.mul
          continuous_pohoWeight.measurable).mul
          (((measurable_norm.pow_const p).mul
            ((hu_cont k).measurable.comp measurable_inv_smul)).pow_const _)
          ).aestronglyMeasurable))
      ?_ (integrableOn_const measure_ball_lt_top.ne) ?_
    · filter_upwards [hα_lim.eventually (Ioi_mem_nhds hα_gt1),
        hd_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with k hα1 hk
      rw [ae_restrict_iff' measurableSet_ball]
      refine (ae_ne_zero hn).mono fun x hx hxb ↦ ?_
      have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hxb
      have hb := uTilde_ball_and_inv_bounds (hd_bd k) hx hx1
      have hrp : (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ (1 - α k) ≤ (1 / 2 : ℝ) ^ (1 - A) :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hb.2.1]) (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            (by linarith [(hα_bounds k).2]))
      dsimp only [neg_k]
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (stereoConformalFactor_pos x).le _) (pohoWeight_nonneg_of_le_one hx1.le))
        (Real.rpow_nonneg (mul_nonneg (by positivity) (hu_pos k _).le) _))]
      exact mul_le_mul (stereoConformalFactor_neg_cAlpha_mul_pohoWeight_le hnm (hα_bounds k).1
        (hα_bounds k).2 hx1.le) hrp
        (Real.rpow_nonneg (mul_nonneg (by positivity) (hu_pos k _).le) _) (by positivity)
    · rw [ae_restrict_iff' measurableSet_ball]
      refine (ae_ne_zero hn).mono fun x hx _ ↦ ?_
      have h2 : Tendsto (fun k ↦ (‖x‖ ^ p * uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ (1 - α k))
          atTop (𝓝 1) := by
        simpa [Real.one_rpow] using
          (tendsto_inv_scaled_uTilde hd_zero hd_bd hx).rpow h1a_tend (Or.inl one_ne_zero)
      simpa only [neg_lim, mul_one] using
        ((tendsto_const_nhds.rpow hc_tend (Or.inl (stereoConformalFactor_pos x).ne')).mul
          tendsto_const_nhds).mul h2
  filter_upwards [(hpos_tend.sub hneg_tend).eventually
    (Ioi_mem_nhds (lt_trans (by positivity) hgap))] with k hk
  let g := fun x ↦ f x ^ (-cAlpha m n (α k)) * (uTilde k x) ^ (1 - α k) * pohoWeight x
  have hsplit : ∫ x, g x = (∫ x in B1, g x) + ∫ x in B1ᶜ, g x :=
    (integral_add_compl measurableSet_ball (hu_int k)).symm
  have hg_pos_eq : ∫ x in B1, g x = ∫ x in B1, pos_k k x :=
    setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by dsimp only [g, pos_k]; ring
  have hpos_ge : ∫ x in Ann, pos_k k x ≤ ∫ x in B1, pos_k k x :=
    setIntegral_mono_set
      ((hu_int k).integrableOn.congr_fun (fun _ _ ↦ by dsimp only [pos_k]; ring) measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (stereoConformalFactor_pos x).le _)
          (pohoWeight_nonneg_of_le_one (mem_ball_zero_iff.mp hx).le))
          (Real.rpow_nonneg (hu_pos k x).le _))
      Set.sdiff_subset.eventuallySubset
  have hcompl_eq : ∫ x in B1ᶜ, g x = -(∫ x in B1, neg_k k x) := by
    rw [setIntegral_compl_ball_eq_ball_inversion hn g, ← integral_neg]
    refine setIntegral_congr_ae measurableSet_ball ((ae_ne_zero hn).mono fun x hx _ ↦ ?_)
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hf_inv : f ((‖x‖ ^ 2)⁻¹ • x) ^ (-cAlpha m n (α k)) =
        ‖x‖ ^ (2 * (-cAlpha m n (α k))) * f x ^ (-cAlpha m n (α k)) := by
      dsimp only [f]; rw [stereoConformalFactor_inv_smul hx,
        Real.mul_rpow (sq_nonneg _) (stereoConformalFactor_pos x).le,
        ← Real.rpow_two ‖x‖, ← Real.rpow_mul hx0.le]
    have hpow : ‖x‖ ^ (-2 * (n : ℝ)) * ‖x‖ ^ (2 * (-cAlpha m n (α k))) =
        (‖x‖ ^ p) ^ (1 - α k) := by
      rw [← Real.rpow_add hx0, show -2 * (n : ℝ) + 2 * (-cAlpha m n (α k)) = (p : ℝ) * (1 - α k)
        by rw [cAlpha_def, hp_cast]; ring, ← Real.rpow_natCast ‖x‖ p, ← Real.rpow_mul hx0.le]
    dsimp only [g, neg_k]; rw [hf_inv, pohoWeight_inv_smul hx,
      Real.mul_rpow (pow_nonneg hx0.le p) (hu_pos k _).le]
    linear_combination -(f x ^ (-cAlpha m n (α k)) * pohoWeight x *
      (uTilde k ((‖x‖ ^ 2)⁻¹ • x)) ^ (1 - α k)) * hpow
  change 0 < ∫ x, g x; rw [hsplit, hg_pos_eq, hcompl_eq]; linarith

/-- Pohozaev regime contradiction (Case 2 of Lemma 3.2, extended uniformly to varying
`α_k → α_∞ > 2m / (2m - n)`): a sequence of positive smooth solutions `v_k` of `GjmsEq m n (ε k)
(α k)` with either `ε_k > 0` for all `k` or `α_k ≤ αMax < (n + 2m) / (2m - n)` for all `k` cannot
satisfy `uNorth m n (v k) 0 → 0`. -/
theorem not_tendsto_zero_of_pohozaev_regime {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {ε α : ℕ → ℝ} {α_inf : ℝ}
    {v : ℕ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hv : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v k))
    (hv_pos : ∀ k p, 0 < v k p)
    (hsol : ∀ k, GjmsEq m n (ε k) (α k) (v k))
    (hε_nonneg : ∀ k, 0 ≤ ε k)
    (hα_bounds : ∀ k, 0 < α k ∧ α k ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    (hα_lim : Tendsto α atTop (𝓝 α_inf))
    (hα_inf_gt : (2 * m : ℝ) / ((2 * m : ℝ) - n) < α_inf)
    (hsign : (∀ k, 0 < ε k) ∨
      (∃ αMax : ℝ, αMax < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) ∧ ∀ k, α k ≤ αMax))
    (hu_zero : Tendsto (fun k ↦ uNorth m n (v k) 0) atTop (𝓝 0)) :
    False := by
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  let p : ℕ := 2 * m - n
  have hp1 : 1 ≤ p := by omega
  have hγ : 0 < gammaConst m n := gammaConst_pos hodd hn hnm
  set γ : ℝ := gammaConst m n
  have hα_gt1 : 1 < α_inf := by
    have hnm' : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hnm
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    exact ((one_lt_div (by linarith)).mpr (by linarith)).trans hα_inf_gt
  let u : ℕ → Rn n → ℝ := fun k ↦ uNorth m n (v k)
  let F : ℕ → Rn n → ℝ := fun k ↦ gjmsNonlinearRHS m n (ε k) (α k) (u k)
  have hI_atTop := tendsto_integral_gjmsRHS_atTop hodd hn hnm hv hv_pos hsol hε_nonneg hα_bounds
    hu_zero
  let I : ℕ → ℝ := fun k ↦ ∫ y, F k y
  let M : ℕ → ℝ := fun k ↦ γ * I k
  have hF_pos : ∀ k y, 0 < F k y := fun k y ↦
    gjmsNonlinearRHS_pos (hε_nonneg k) (uNorth_pos (hv_pos k) y)
  have hF_parts : ∀ k, Continuous (F k) ∧ Integrable (F k) volume ∧
      Integrable (fun y ↦ ‖y‖ ^ p * F k y) volume := fun k ↦ by
    obtain ⟨h1, h2, h3, _⟩ :=
      integrable_gjmsNonlinearRHS_parts hn1 hnm (hε_nonneg k) (hv k).continuous (hv_pos k)
    exact ⟨h1, h2, h3⟩
  have hI_pos : ∀ k, 0 < I k := fun k ↦ by
    obtain ⟨y₀, _, hmin⟩ := (isCompact_closedBall (0 : Rn n) 1).exists_isMinOn
      ⟨0, mem_closedBall_self zero_le_one⟩ (hF_parts k).1.continuousOn
    exact lt_of_lt_of_le (mul_pos (hF_pos k y₀) (volume_real_ball_pos hn1 zero_lt_one)) <|
      (const_mul_vol_le_setIntegral measurableSet_ball measure_ball_lt_top.ne
        (hF_parts k).2.1.integrableOn fun y hy ↦ hmin (ball_subset_closedBall hy)).trans
        (setIntegral_le_integral (s := ball 0 1) (hF_parts k).2.1
          (Eventually.of_forall fun y ↦ (hF_pos k y).le))
  have hM_pos : ∀ k, 0 < M k := fun k ↦ mul_pos hγ (hI_pos k)
  let FTilde : ℕ → Rn n → ℝ := fun k y ↦ F k y / I k
  let uTilde : ℕ → Rn n → ℝ := fun k x ↦ u k x / M k
  have hM_atTop : Tendsto M atTop atTop := Filter.Tendsto.const_mul_atTop hγ hI_atTop
  have ha_zero : Tendsto (fun k ↦ ∫ y, ‖y‖ ^ p * FTilde k y) atTop (𝓝 0) := by
    have hrew : (fun k ↦ ∫ y, ‖y‖ ^ p * FTilde k y) = fun k ↦ uNorth m n (v k) 0 * (M k)⁻¹ := by
      ext k
      have h0 := (gjmsEq_imp_integralEq_north hodd hn hnm (ε k) (α k) (hv k) (hv_pos k)
        (hsol k)).2 0
      simp only [zero_sub, norm_neg] at h0
      have hpull : ∫ y, ‖y‖ ^ p * FTilde k y = (I k)⁻¹ * ∫ y, ‖y‖ ^ p * F k y := by
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [FTilde]; ring)
      rw [hpull]; dsimp only [M, p, F, u] at h0 ⊢; field_simp [hγ.ne', (hI_pos k).ne'] at h0 ⊢
      linarith
    have hinv : Tendsto (fun k ↦ (M k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hM_atTop
    rw [hrew]; simpa only [mul_zero] using hu_zero.mul hinv
  obtain ⟨d, hd_zero, hd_bd⟩ := normalized_potential_asymptotics (uTilde := uTilde) hp1
    (fun k y ↦ div_nonneg (hF_pos k y).le (hI_pos k).le)
    (fun k ↦ (hF_parts k).2.1.div_const (I k))
    (fun k ↦ ((hF_parts k).2.2.div_const (I k)).congr (Eventually.of_forall fun _ ↦ by
      dsimp only [FTilde]; ring))
    (fun k ↦ by change ∫ y, F k y / I k = 1; rw [integral_div]; exact div_self (hI_pos k).ne')
    ha_zero (fun k x ↦ by
      change uNorth m n (v k) x / (γ * I k) = ∫ y, ‖x - y‖ ^ p * (F k y / I k)
      rw [(gjmsEq_imp_integralEq_north hodd hn hnm (ε k) (α k) (hv k) (hv_pos k) (hsol k)).2 x]
      have hpull : ∫ y, ‖x - y‖ ^ p * (F k y / I k) = (I k)⁻¹ * ∫ y, ‖x - y‖ ^ p * F k y := by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [hpull]; dsimp only [F, p, γ, u]
      field_simp [(gammaConst_pos hodd hn hnm).ne', (hI_pos k).ne'])
  have hLR_int : ∀ k,
      Integrable (fun x ↦ stereoConformalFactor x ^ (2 * m) * (uTilde k x) ^ 2 *
        pohoWeight x) volume ∧
      Integrable (fun x ↦ stereoConformalFactor x ^ (-cAlpha m n (α k)) *
        (uTilde k x) ^ (1 - α k) * pohoWeight x) volume := fun k ↦ by
    obtain ⟨_, h1, h2⟩ := pohozaev_terms_bounds_and_integrable (m := m) (α := α k) hn1
      (hv k).continuous (hv_pos k)
    exact ⟨((integrable_mul_of_abs_le h1 continuous_pohoWeight abs_pohoWeight_le_one).const_mul
        ((M k) ^ 2)⁻¹).congr (Eventually.of_forall fun _ ↦ by
          dsimp only [uTilde, u]; field_simp [(hM_pos k).ne']),
      ((integrable_mul_of_abs_le h2 continuous_pohoWeight abs_pohoWeight_le_one).const_mul
        ((M k) ^ (1 - α k))⁻¹).congr (Eventually.of_forall fun x ↦ by
          dsimp only [uTilde, u]
          rw [Real.div_rpow (uNorth_pos (hv_pos k) x).le (hM_pos k).le]
          field_simp [(Real.rpow_pos_of_pos (hM_pos k) (1 - α k)).ne'])⟩
  have hev_L := eventually_pohozaev_lhs_neg hn1 hnm
    (fun k ↦ (continuous_uNorth (m := m) (hv k).continuous).div_const _)
    (fun k x ↦ div_pos (uNorth_pos (hv_pos k) x) (hM_pos k)) (fun k ↦ (hLR_int k).1) hd_zero hd_bd
  have hev_R := eventually_pohozaev_rhs_pos hn1 hnm hα_bounds hα_lim hα_gt1
    (fun k ↦ (continuous_uNorth (m := m) (hv k).continuous).div_const _)
    (fun k x ↦ div_pos (uNorth_pos (hv_pos k) x) (hM_pos k)) (fun k ↦ (hLR_int k).2) hd_zero hd_bd
  obtain ⟨k, hαk_gt1, hLk_neg, hRk_pos⟩ :=
    ((hα_lim.eventually (Ioi_mem_nhds hα_gt1)).and (hev_L.and hev_R)).exists
  have hpoho := pohozaev_gjms_identity hodd hn hnm (hε_nonneg k) (hα_bounds k).1 hαk_gt1.ne'
    (hα_bounds k).2 (hv k) (hv_pos k) (hsol k)
  have hL_scale : ∫ x, stereoConformalFactor x ^ (2 * m) * (u k x) ^ 2 * pohoWeight x =
      (M k) ^ 2 * ∫ x, stereoConformalFactor x ^ (2 * m) * (uTilde k x) ^ 2 * pohoWeight x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only [uTilde]; field_simp [(hM_pos k).ne'])
  have hR_scale : ∫ x, stereoConformalFactor x ^ (-cAlpha m n (α k)) * (u k x) ^ (1 - α k) *
        pohoWeight x =
      (M k) ^ (1 - α k) * ∫ x, stereoConformalFactor x ^ (-cAlpha m n (α k)) *
        (uTilde k x) ^ (1 - α k) * pohoWeight x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      have hu_eq : u k x = M k * uTilde k x := by dsimp only [uTilde]; field_simp [(hM_pos k).ne']
      dsimp only; rw [hu_eq, Real.mul_rpow (hM_pos k).le
        (div_pos (uNorth_pos (hv_pos k) x) (hM_pos k)).le]; ring)
  change ε k * (m : ℝ) * (1 - α k) *
      (∫ x, stereoConformalFactor x ^ (2 * m) * (u k x) ^ 2 * pohoWeight x) =
    cAlpha m n (α k) *
      ∫ x, stereoConformalFactor x ^ (-cAlpha m n (α k)) * (u k x) ^ (1 - α k) * pohoWeight x
    at hpoho
  rw [hL_scale, hR_scale] at hpoho
  have hL_neg := mul_neg_of_pos_of_neg (pow_pos (hM_pos k) 2) hLk_neg
  have hR_pos := mul_pos (Real.rpow_pos_of_pos (hM_pos k) (1 - α k)) hRk_pos
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1a_neg : 1 - α k < 0 := by linarith
  rcases hsign with hε_pos | ⟨αMax, hαMax_lt, hα_le_max⟩
  · have := mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (hε_pos k) hm_pos) h1a_neg) hL_neg
    have := mul_nonpos_of_nonpos_of_nonneg (cAlpha_nonpos hnm (hα_bounds k).2) hR_pos.le
    linarith
  · have := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hε_nonneg k) hm_pos.le) h1a_neg.le) hL_neg.le
    have := mul_neg_of_neg_of_pos (cAlpha_neg hnm ((hα_le_max k).trans_lt hαMax_lt)) hR_pos
    linarith

/-! ### Section 3: Main Uniform Lower-Bound Theorems (Lemma 3.2) -/

private theorem exists_uniform_lower_bound_of_gjmsEq_seq_core
    {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {εStar : ℝ} (hεStar : εStar < 1) {ε α : ℕ → ℝ} {v : ℕ → Sn n → ℝ}
    (hε : ∀ k, 0 ≤ ε k ∧ ε k ≤ εStar)
    (hα : ∀ k, 0 < α k ∧ α k ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    (hsign : (∀ k, 0 < ε k) ∨
      (∃ αMax : ℝ, αMax < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) ∧ ∀ k, α k ≤ αMax))
    (hv : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v k))
    (hv_pos : ∀ k p, 0 < v k p) (hsol : ∀ k, GjmsEq m n (ε k) (α k) (v k)) :
    ∃ c : ℝ, 0 < c ∧ ∀ k p, c ≤ v k p := by
  by_contra hnot; push Not at hnot
  choose idx pt hpt using fun j : ℕ ↦ hnot (1 / ((j : ℝ) + 1)) (by positivity)
  have hrot : ∀ j : ℕ, ∃ w : Sn n → ℝ,
      ContMDiff (𝓡 n) 𝓘(ℝ) ∞ w ∧ (∀ p, 0 < w p) ∧ GjmsEq m n (ε (idx j)) (α (idx j)) w ∧
      (∀ p, w (southPole n) ≤ v (idx j) p) ∧
      (∀ x : Rn n, uNorth m n w 0 ≤ uNorth m n w x) ∧
      uNorth m n w 0 = (2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2) * w (southPole n) := fun j ↦ by
    obtain ⟨w, hw1, hw2, hw3, _, _, hw6, hw7, hw8⟩ :=
      exists_rot_min_at_southPole hnm (hv (idx j)) (hv_pos (idx j)) (hsol (idx j))
    exact ⟨w, hw1, hw2, hw3, hw6, hw7, hw8⟩
  choose w hw_cd hw_pos hw_sol hw_le hw_umin hw_u0 using hrot
  have hw_south_zero : Tendsto (fun j ↦ w j (southPole n)) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ (hw_pos j (southPole n)).le)
      (fun j ↦ ((hw_le j (pt j)).trans_lt (hpt j)).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_zero : Tendsto (fun j ↦ uNorth m n (w j) 0) atTop (𝓝 0) := by
    simp_rw [hw_u0]
    simpa only [mul_zero] using hw_south_zero.const_mul ((2 : ℝ) ^ (((n : ℝ) - 2 * m) / 2))
  obtain ⟨α_inf, _, φ, hφ_mono, hα_lim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun j ↦ α (idx j))
      (fun j ↦ ⟨(hα (idx j)).1.le, (hα (idx j)).2⟩)
  rcases le_or_gt α_inf ((2 * m : ℝ) / ((2 * m : ℝ) - n)) with hle | hgt
  · exact not_tendsto_zero_of_blowup_regime hodd hn hnm hεStar
      (fun j ↦ hε (idx (φ j))) (fun j ↦ hα (idx (φ j))) hα_lim hle
      (fun j ↦ continuous_uNorth (hw_cd (φ j)).continuous)
      (fun j ↦ uNorth_pos (hw_pos (φ j))) (fun j ↦ hw_umin (φ j))
      (fun j ↦ (gjmsEq_imp_integralEq_north hodd hn hnm (ε (idx (φ j))) (α (idx (φ j)))
        (hw_cd (φ j)) (hw_pos (φ j)) (hw_sol (φ j))).2)
      (hu_zero.comp hφ_mono.tendsto_atTop)
  · exact not_tendsto_zero_of_pohozaev_regime hodd hn hnm
      (fun j ↦ hw_cd (φ j)) (fun j ↦ hw_pos (φ j)) (fun j ↦ hw_sol (φ j))
      (fun j ↦ (hε (idx (φ j))).1) (fun j ↦ hα (idx (φ j))) hα_lim hgt
      (hsign.imp (fun h j ↦ h (idx (φ j)))
        (fun ⟨αMax, hlt, hle'⟩ ↦ ⟨αMax, hlt, fun j ↦ hle' (idx (φ j))⟩))
      (hu_zero.comp hφ_mono.tendsto_atTop)

/-- Uniform-in-`α_k` sequence lower bound for `ε_k ∈ (0, εStar]` (`εStar < 1`) and
`α_k ∈ (0, (n + 2m) / (2m - n)]`. -/
theorem exists_uniform_lower_bound_of_gjmsEq_seq_pos {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {εStar : ℝ} (hεStar : εStar < 1)
    {ε α : ℕ → ℝ} {v : ℕ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hε : ∀ k, 0 < ε k ∧ ε k ≤ εStar)
    (hα : ∀ k, 0 < α k ∧ α k ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    (hv : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v k)) (hv_pos : ∀ k p, 0 < v k p)
    (hsol : ∀ k, GjmsEq m n (ε k) (α k) (v k)) : ∃ c : ℝ, 0 < c ∧ ∀ k p, c ≤ v k p :=
  exists_uniform_lower_bound_of_gjmsEq_seq_core hodd hn hnm hεStar
    (fun k ↦ ⟨(hε k).1.le, (hε k).2⟩) hα (Or.inl fun k ↦ (hε k).1) hv hv_pos hsol

/-- Uniform-in-`α_k` sequence lower bound for `ε_k ∈ [0, εStar]` (`εStar < 1`) and subcritical
`α_k ∈ (0, αMax]` (`αMax < (n + 2m) / (2m - n)`). -/
theorem exists_uniform_lower_bound_of_gjmsEq_seq_nonneg {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {εStar αMax : ℝ} (hεStar : εStar < 1)
    (hαMax : αMax < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    {ε α : ℕ → ℝ} {v : ℕ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hε : ∀ k, 0 ≤ ε k ∧ ε k ≤ εStar) (hα : ∀ k, 0 < α k ∧ α k ≤ αMax)
    (hv : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v k)) (hv_pos : ∀ k p, 0 < v k p)
    (hsol : ∀ k, GjmsEq m n (ε k) (α k) (v k)) : ∃ c : ℝ, 0 < c ∧ ∀ k p, c ≤ v k p :=
  exists_uniform_lower_bound_of_gjmsEq_seq_core hodd hn hnm hεStar
    hε (fun k ↦ ⟨(hα k).1, (hα k).2.trans hαMax.le⟩)
    (Or.inr ⟨αMax, hαMax, fun k ↦ (hα k).2⟩) hv hv_pos hsol

/-- Lemma 3.2 of Hyder–Ngô: for odd `3 ≤ n < 2m`, fixed `εStar ∈ (0, 1)`, fixed
`α ∈ (0, (n + 2m) / (2m - n)]`, and any sequence of positive smooth solutions `v_k` to
`GjmsEq m n (ε k) α` with either `ε_k ∈ (0, εStar)` or (`α < (n + 2m) / (2m - n)` and
`ε_k ∈ [0, εStar)`), we have `0 < ⨅ k, ⨅ p, v k p` and `∃ c > 0, ∀ k p, c ≤ v k p`. -/
theorem inf_min_pos_of_gjmsEq_seq {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hnm : n < 2 * m)
    {εStar α : ℝ} (hεStar : εStar ∈ Set.Ioo (0 : ℝ) 1)
    (hα0 : 0 < α) (hα_le : α ≤ ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n))
    {ε : ℕ → ℝ} {v : ℕ → sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hε : (∀ k, ε k ∈ Set.Ioo 0 εStar) ∨
      (α < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n) ∧ ∀ k, ε k ∈ Set.Ico 0 εStar))
    (hv : ∀ k, ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (v k)) (hv_pos : ∀ k p, 0 < v k p)
    (hsol : ∀ k, GjmsEq m n (ε k) α (v k)) :
    (0 < ⨅ k, ⨅ p, v k p) ∧ ∃ c : ℝ, 0 < c ∧ ∀ k p, c ≤ v k p := by
  have hbd : ∃ c : ℝ, 0 < c ∧ ∀ k p, c ≤ v k p := by
    rcases hε with hpos | ⟨hα_lt, hnonneg⟩
    · exact exists_uniform_lower_bound_of_gjmsEq_seq_pos hodd hn hnm hεStar.2
        (fun k ↦ ⟨(hpos k).1, (hpos k).2.le⟩) (fun _ ↦ ⟨hα0, hα_le⟩) hv hv_pos hsol
    · exact exists_uniform_lower_bound_of_gjmsEq_seq_nonneg hodd hn hnm hεStar.2 hα_lt
        (fun k ↦ ⟨(hnonneg k).1, (hnonneg k).2.le⟩) (fun _ ↦ ⟨hα0, le_rfl⟩) hv hv_pos hsol
  obtain ⟨c, hc, hcle⟩ := hbd
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := ⟨southPole n⟩
  exact ⟨lt_of_lt_of_le hc (le_ciInf fun k ↦ le_ciInf fun p ↦ hcle k p), c, hc, hcle⟩

/-- Uniform lower bound over ALL positive smooth solutions `v` of `GjmsEq m n ε α` for
`ε ∈ (0, εStar]` (`εStar < 1`) and `α ∈ (0, (n + 2m) / (2m - n)]`. -/
theorem exists_uniform_lower_bound_all_gjmsEq_pos {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {εStar : ℝ} (hεStar : εStar < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε ∈ Set.Ioc 0 εStar,
      ∀ α ∈ Set.Ioc 0 (((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)),
      ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → (∀ p, 0 < v p) → GjmsEq m n ε α v → ∀ p, c ≤ v p := by
  by_contra hnot; push Not at hnot
  choose ε hε α hα v hv hv_pos hsol p hp using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨c, hc, hcle⟩ :=
    exists_uniform_lower_bound_of_gjmsEq_seq_pos hodd hn hnm hεStar hε hα hv hv_pos hsol
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
  linarith [hcle k (p k), hp k]

/-- Uniform lower bound over ALL positive smooth solutions `v` of `GjmsEq m n ε α` for
`ε ∈ [0, εStar]` (`εStar < 1`) and subcritical `α ∈ (0, αMax]`
(`αMax < (n + 2m) / (2m - n)`). -/
theorem exists_uniform_lower_bound_all_gjmsEq_nonneg {m n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    (hnm : n < 2 * m) {εStar αMax : ℝ} (hεStar : εStar < 1)
    (hαMax : αMax < ((n : ℝ) + 2 * m) / ((2 * m : ℝ) - n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε ∈ Set.Icc 0 εStar, ∀ α ∈ Set.Ioc 0 αMax,
      ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ,
        ContMDiff (𝓡 n) 𝓘(ℝ) ∞ v → (∀ p, 0 < v p) → GjmsEq m n ε α v → ∀ p, c ≤ v p := by
  by_contra hnot; push Not at hnot
  choose ε hε α hα v hv hv_pos hsol p hp using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨c, hc, hcle⟩ :=
    exists_uniform_lower_bound_of_gjmsEq_seq_nonneg hodd hn hnm hεStar hαMax hε hα hv hv_pos hsol
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hc
  linarith [hcle k (p k), hp k]

end Papers.arxiv_2307_05401

end
