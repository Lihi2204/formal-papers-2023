module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariia O. Savchenko, Igor I. Skrypnik,
   Yevgeniia A. Yevgenieva, "A note on the weak Harnack inequality for unbounded minimizers of
   elliptic functionals with generalized Orlicz growth", arXiv:2304.04499,
   https://arxiv.org/abs/2304.04499, DOI: https://doi.org/10.1007/s10231-025-01553-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04499.Defs
public import Papers.arxiv_2304_04499.LocalClustering
public import Papers.arxiv_2304_04499.EnergyAndPositivity
public import Mathlib.MeasureTheory.Function.EssSup
import PaperLib.Analysis.Sobolev.LocalClustering
import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Papers.arxiv_2304_04499.SubcubeCover
import TauCeti.Analysis.Sobolev.W1p.Restriction

/-! # Section 3: Quantitative Lower Bound (`lem3_1`)

Formalizes Lemma 3.1 (`lem3_1`) of Savchenko–Skrypnik–Yevgenieva (`arXiv:2304.04499`):
under `(Φ)`, `(Φ_λ)`, `(λ)`, `u ∈ DG^-_Φ(Ω)`, `u ≥ 0`, `(∫_{B_{2ρ}(x₀)} u^s)^{1/s} ≤ d`, and
`|{B_{ρ/2}(x₀) : u ≥ N}| ≥ α |B_{ρ/2}(x₀)|`, there exist `τ > 0` depending only on the structural
data `(n, p, qDG, s, A, c, b)` and `C₂ > 0` depending on the structural data and `d` such that
either `α ^ τ ≤ C₂ * ρ / (N * λ(ρ))` or
`α ^ τ ≤ (C₂ / (N * λ(ρ))) * essInf u (volume.restrict (ball x₀ (ρ / 2)))`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04499

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Topology

private lemma volume_real_ball_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]

private lemma volume_real_ball_unit_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

private lemma measureReal_restrict_lt_add_le_aux {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_fin : volume S < ∞)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) (t : ℝ) :
    (volume.restrict S).real {x | f x < t} + (volume.restrict S).real {x | t ≤ f x} =
      volume.real S := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS_fin.ne
  have hge : MeasurableSet {x | t ≤ f x} := measurableSet_le measurable_const hf
  have hdisj : Disjoint {x | f x < t} {x | t ≤ f x} :=
    Set.disjoint_left.2 fun _ hx1 hx2 => by simp only [mem_ofPred_eq] at hx1 hx2; linarith
  have hunion : {x | f x < t} ∪ {x | t ≤ f x} = Set.univ := by ext x; simp [lt_or_ge]
  rw [← measureReal_union hdisj hge, hunion, measureReal_def, Measure.restrict_apply_univ,
    ← measureReal_def]

private lemma setIntegral_norm_le_rpow_mul_measureReal_rpow {G E : Type*} [NormedAddCommGroup G]
    [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    (S : Set E) {g : E → G} (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ x in S, ‖g x‖ ∂μ ≤ (∫ x, ‖g x‖ ^ p ∂μ) ^ (1 / p) * (μ.real S) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hhol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h1p hg.aestronglyMeasurable.restrict
    (μ := μ.restrict S)
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable.restrict,
    ← ofReal_integral_norm_eq_lintegral_eNorm (hg.integrable h1p).integrableOn,
    show (μ.restrict S) Set.univ = μ S by simp] at hhol
  have hint_p : Integrable (fun x => ‖g x‖ ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.2 hp0) ENNReal.ofReal_ne_top
  have h1 : eLpNorm (fun x => ‖g x‖ ^ p) 1 μ = eLpNorm g (ENNReal.ofReal p) μ ^ p := by
    simpa using eLpNorm_norm_rpow (p := (1 : ℝ≥0∞)) g hg.aestronglyMeasurable hp0
  have heLp : (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ p = ∫ x, ‖g x‖ ^ p ∂μ := by
    rw [ENNReal.toReal_rpow, ← h1, eLpNorm_one_eq_lintegral_eNorm hint_p.aestronglyMeasurable,
      lintegral_congr fun x => Real.eNorm_eq_ofReal (by positivity),
      ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun _ => by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => by positivity)]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg
      (by rw [div_one, one_div, sub_nonneg]; exact inv_le_one_of_one_le₀ hp.le)
      (measure_ne_top μ S))) (hhol.trans (mul_le_mul_of_nonneg_right
      (eLpNorm_mono_measure g Measure.restrict_le_self) (by simp)))
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← measureReal_def, show (eLpNorm g (ENNReal.ofReal p) μ).toReal =
      (∫ x, ‖g x‖ ^ p ∂μ) ^ (1 / p) by
    rw [← heLp, one_div, Real.rpow_rpow_inv ENNReal.toReal_nonneg hp0.ne']] at hreal
  simpa only [one_div, inv_one] using hreal

private lemma essInf_ball_ge_of_ae_le {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 < r) {f : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (ball x₀ r), m ≤ f x) :
    m ≤ essInf f (volume.restrict (ball x₀ r)) := by
  have hne : volume.restrict (ball x₀ r) ≠ 0 := by
    intro h0
    have := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => μ (ball x₀ r)) h0
    rw [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] at this
    exact (measure_ball_pos volume x₀ hr).ne' this
  exact le_essInf_of_ae_le m h (isCoboundedUnder_ge_ae_of_ne_zero hne f)

private lemma rpow_neg_log_div_log_two {η : ℝ} (hη0 : 0 < η) :
    (2 : ℝ) ^ (-(Real.log (1 / η) / Real.log 2)) = η := by
  rw [Real.rpow_def_of_pos two_pos, mul_neg, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    one_div, Real.log_inv, neg_neg, Real.exp_log hη0]

private lemma exists_two_pow_mul_ge_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ j : ℕ, 0 < j ∧ b ≤ 2 ^ j * a ∧ 2 ^ (j - 1) * a < b := by
  classical
  have hex : ∃ m : ℕ, b ≤ 2 ^ m * a := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (b / a) one_lt_two
    exact ⟨m, (div_lt_iff₀ ha).1 hm |>.le⟩
  let j : ℕ := Nat.find hex
  have hj_ge : b ≤ 2 ^ j * a := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra h0
    have : j = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, pow_zero, one_mul] at hj_ge
    linarith
  exact ⟨j, hj_pos, hj_ge, lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hj_pos zero_lt_one))⟩

/-! ## Section 3: Lemma 3.1 (`lem3_1`) -/

private lemma lem3_1_dense_subball {n : ℕ} [NeZero n] {p qΦ qDG s A c : ℝ}
    (hp : 1 < p) (hs : 0 < s)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
    {x₀ z_Φ : EuclideanSpace ℝ (Fin n)} {ρ N α : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hPhiLam : HasPhiLambda Φ Ω s R lam A)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hρ : 0 < ρ) (h8R : ball x₀ (8 * ρ) ⊆ ball z_Φ R) (hzΩ : ball z_Φ R ⊆ (Ω : Set _))
    (hρ_lt_R : ρ < R) (hlam_ρ : 0 < lam ρ) (hlam_ρ_le : lam ρ ≤ 1)
    (hN : 0 < N) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hmeas : α * volume.real (ball x₀ (ρ / 2)) ≤
      (volume.restrict (ball x₀ (ρ / 2))).real {x | N ≤ W1p.value u x})
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hcube : ∀ (c : Fin n → ℝ) {r : ℝ}, 0 < r →
      ∀ (u : W1p volume (openCube c r) 1) {k α K ξ ν : ℝ},
        0 < k → α ∈ Ioo 0 1 → 0 < K → ξ ∈ Ioo 0 1 → ν ∈ Ioo 0 1 →
        (∫ x in (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | W1p.value u x < k},
          ‖W1p.gradient u x‖ ∂volume ≤ K * k * (2 * r) ^ (n - 1)) →
        α * volume.real (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ≤
          (volume.restrict (openCube c r : Set (EuclideanSpace ℝ (Fin n)))).real
            {x | k ≤ W1p.value u x} →
        let rBar : ℝ := δ₀ * α ^ 2 * ((1 - ξ) * ν / max K 1) * r
        ∃ xBar ∈ (openCube c r : Set (EuclideanSpace ℝ (Fin n))),
          (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n))) ⊆
            (openCube c r : Set (EuclideanSpace ℝ (Fin n))) ∧
          (1 - ν) * volume.real (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n))) ≤
            (volume.restrict (openCube xBar.ofLp rBar : Set (EuclideanSpace ℝ (Fin n)))).real
              {x | ξ * k ≤ W1p.value u x})
    {m_cov : ℕ} (hm_cov_pos : 0 < m_cov) (h16sqrt_lt : 16 * Real.sqrt n < m_cov)
    {c_n C_en K_lc c_r dTilde ε : ℝ}
    (hc_n_eq : c_n = volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n)
    (hc_n_pos : 0 < c_n) (hc_n_le : c_n ≤ 1)
    (hC_en_eq : C_en = A * (1 + c) * (1 / 4 : ℝ) ^ (-qDG))
    (hK_lc_eq : K_lc = (C_en * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ^ (1 / p) *
      (m_cov : ℝ) ^ n + 1)
    (hK_lc_pos : 0 < K_lc)
    (hc_r_eq : c_r = δ₀ * c_n ^ 2 * ((3 / 4 : ℝ) * ((1 / 4 : ℝ) * c_n) / max K_lc 1) /
      (2 * m_cov))
    (hc_r_lt : c_r < 1 / 64)
    (hdTilde_nn : 0 ≤ dTilde)
    (hε_eq : ε = (1 + dTilde)⁻¹ * (4 : ℝ) ^ (-(n : ℝ) / s) * α ^ (1 / s))
    (hε_pos : 0 < ε) (hm_lower : ρ ≤ lam ρ * ε * N)
    (hm_upper : lam ρ * ε * N ≤ ρ ^ (-(n : ℝ) / s)) :
    ∃ xBar : EuclideanSpace ℝ (Fin n),
      dist xBar x₀ < 9 * ρ / 16 ∧
      (3 / 4 : ℝ) * volume.real (ball xBar (c_r * α ^ 2 * ρ)) ≤
        (volume.restrict (ball xBar (c_r * α ^ 2 * ρ))).real
          {x | (lam (c_r * α ^ 2 * ρ) / 4) * ε * N ≤ W1p.value u x} := by
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := volume_real_ball_unit_pos n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hm_cov_real : (1 : ℝ) ≤ m_cov := by exact_mod_cast hm_cov_pos
  have h8Ω : ball x₀ (8 * ρ) ⊆ (Ω : Set _) := h8R.trans hzΩ
  have hbρR : ball x₀ ρ ⊆ ball z_Φ R := (ball_subset_ball (by linarith)).trans h8R
  let k_lc : ℝ := lam ρ * ε * N
  have hk_lc_pos : 0 < k_lc := hρ.trans_le hm_lower
  have hk_lc_le_N : k_lc ≤ N := by
    have h1 : ε ≤ 1 := by
      rw [hε_eq]
      have h4le : (4 : ℝ) ^ (-(n : ℝ) / s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hn_pos.le) hs.le)
      have hαle : α ^ (1 / s) ≤ 1 := Real.rpow_le_one hα.1.le hα.2.le (by positivity)
      have hd1 : (1 + dTilde)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hhd : (1 + dTilde)⁻¹ * (4 : ℝ) ^ (-(n : ℝ) / s) ≤ 1 :=
        (mul_le_mul hd1 h4le (Real.rpow_nonneg (by norm_num) _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul hhd hαle (Real.rpow_nonneg hα.1.le _) zero_le_one).trans_eq (one_mul 1)
    calc k_lc = (lam ρ * ε) * N := rfl
      _ ≤ (1 * 1) * N := mul_le_mul_of_nonneg_right (mul_le_mul hlam_ρ_le h1 hε_pos.le
          zero_le_one) hN.le
      _ = N := by ring
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hge_m : MeasurableSet {x | N ≤ W1p.value u x} := measurableSet_le measurable_const hm_u
  have hlt_m : MeasurableSet {x | W1p.value u x < k_lc} := measurableSet_lt hm_u measurable_const
  let s_cov : ℝ := (ρ / 2) / m_cov
  have hs_cov_pos : 0 < s_cov := div_pos (half_pos hρ) (by positivity)
  obtain ⟨c_i, z_cov, ⟨hz_Qi, hz_B⟩, hQi_ball, hQi_dense⟩ := exists_dense_openCube_of_ball
    x₀ (half_pos hρ) hm_cov_pos hge_m hα.1 hmeas
  let QiO : Opens (EuclideanSpace ℝ (Fin n)) := openCube c_i s_cov
  let QiS : Set (EuclideanSpace ℝ (Fin n)) := (QiO : Set _)
  have hdiam_lt : 2 * Real.sqrt n * s_cov < ρ / 16 := by
    dsimp only [s_cov]
    calc 2 * Real.sqrt n * (ρ / 2 / m_cov) = Real.sqrt n * ρ / m_cov := by ring
      _ < Real.sqrt n * ρ / (16 * Real.sqrt n) := by gcongr
      _ = ρ / 16 := by field_simp [(Real.sqrt_pos.2 hn_pos).ne']
  have hQi_sub_916 : QiS ⊆ ball x₀ (9 * ρ / 16) := fun x hx => by
    have h1 := mem_ball.1 (hQi_ball hx)
    have h2 := mem_ball.1 hz_B
    rw [mem_ball]; linarith [dist_triangle x z_cov x₀]
  have hQi_sub_34 : QiS ⊆ ball x₀ (3 * ρ / 4) :=
    hQi_sub_916.trans (ball_subset_ball (by linarith))
  have hQi_sub_Ω : QiO ≤ Ω :=
    hQi_sub_34.trans ((ball_subset_ball (by linarith)).trans h8Ω)
  obtain ⟨hmem_en, hen_le⟩ := lem2_2_part2 hΦ hDG hPhiLam hu_nn hρ hρ_lt_R subset_rfl h8Ω
    hbρR hzΩ (hm_lower.trans_eq (mul_assoc _ _ _))
    ((mul_assoc _ _ _).symm.trans_le hm_upper) (σ := (1 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩
  rw [show ρ * (1 - 1 / 4 : ℝ) = 3 * ρ / 4 by ring,
    show lam ρ * (ε * N) = k_lc by dsimp only [k_lc]; ring] at hmem_en hen_le
  let g_en : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    {x | W1p.value u x < k_lc}.indicator (W1p.gradient u)
  have : IsFiniteMeasure (volume.restrict (ball x₀ (3 * ρ / 4))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hhol := setIntegral_norm_le_rpow_mul_measureReal_rpow hp QiS hmem_en
  let v : W1p volume QiO 1 := W1p.restrictL hQi_sub_Ω u
  have hv_ae : ⇑(W1p.value v) =ᵐ[volume.restrict QiS] W1p.value u :=
    W1p.value_restrictL_ae hQi_sub_Ω u
  have hgv_ae : ⇑(W1p.gradient v) =ᵐ[volume.restrict QiS] W1p.gradient u :=
    W1p.gradient_restrictL_ae hQi_sub_Ω u
  have hv_grad_eq : ∫ x in QiS ∩ {x | W1p.value v x < k_lc}, ‖W1p.gradient v x‖ ∂volume =
      ∫ x in QiS, ‖g_en x‖ ∂volume.restrict (ball x₀ (3 * ρ / 4)) := by
    have hm_v : Measurable (W1p.value v : EuclideanSpace ℝ (Fin n) → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value v)).measurable
    have hlt_ae : {x | W1p.value v x < k_lc} =ᵐ[volume.restrict QiS] {x | W1p.value u x < k_lc} :=
      by filter_upwards [hv_ae] with x hx; simp [hx]
    have h1 : ∫ x in QiS ∩ {x | W1p.value v x < k_lc}, ‖W1p.gradient v x‖ ∂volume =
        ∫ x in QiS ∩ {x | W1p.value u x < k_lc}, ‖W1p.gradient u x‖ ∂volume := by
      rw [inter_comm _ {x | W1p.value v x < k_lc},
        ← Measure.restrict_restrict (measurableSet_lt hm_v measurable_const),
        inter_comm _ {x | W1p.value u x < k_lc}, ← Measure.restrict_restrict hlt_m,
        setIntegral_congr_set hlt_ae]
      exact integral_congr_ae (ae_restrict_of_ae (by filter_upwards [hgv_ae] with x hx; rw [hx]))
    have h2 : ∫ x in QiS ∩ {x | W1p.value u x < k_lc}, ‖W1p.gradient u x‖ ∂volume =
        ∫ x in QiS, ‖g_en x‖ ∂volume := by
      have hfn : (fun x => ‖g_en x‖) =
          {x | W1p.value u x < k_lc}.indicator (fun x => ‖W1p.gradient u x‖) := by
        ext x; dsimp only [g_en]; rw [norm_indicator_eq_indicator_norm]
      rw [hfn, integral_indicator hlt_m, Measure.restrict_restrict hlt_m, inter_comm]
    rw [h1, h2, Measure.restrict_restrict QiO.isOpen.measurableSet, inter_eq_left.mpr hQi_sub_34]
  have hen_full : ∫ x, ‖g_en x‖ ^ p ∂volume.restrict (ball x₀ (3 * ρ / 4)) ≤
      C_en * (k_lc / ρ) ^ p * (ω * ρ ^ n) := by
    have hfn : (fun x => ‖g_en x‖ ^ p) =
        {x | W1p.value u x < k_lc}.indicator (fun x => ‖W1p.gradient u x‖ ^ p) := by
      ext x; dsimp only [g_en]
      by_cases hx : W1p.value u x < k_lc
      · simp [hx]
      · simp [hx, Real.zero_rpow hΦ.hp_pos.ne']
    rw [hfn, integral_indicator hlt_m, Measure.restrict_restrict hlt_m, inter_comm]
    have hvol_ball : (volume.restrict (ball x₀ ρ)).real {x | W1p.value u x < k_lc} ≤ ω * ρ ^ n := by
      have : IsFiniteMeasure (volume.restrict (ball x₀ ρ)) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      rw [measureReal_restrict_apply hlt_m]
      refine (measureReal_mono inter_subset_right measure_ball_lt_top.ne).trans_eq ?_
      rw [volume_real_ball_eq x₀ hρ]; ring
    refine hen_le.trans ?_
    rw [← hC_en_eq]
    exact mul_le_mul_of_nonneg_left hvol_ball
      (mul_nonneg (by rw [hC_en_eq]; positivity [hPhiLam.hA, hDG.hc])
        (Real.rpow_nonneg (div_nonneg hk_lc_pos.le hρ.le) p))
  have hvolQi : volume.real QiS = (2 * s_cov) ^ n := by
    dsimp only [QiS, QiO]
    rw [measureReal_def, volume_openCube c_i hs_cov_pos, ENNReal.toReal_ofReal (by positivity)]
  have hmeas_Qi : (volume.restrict (ball x₀ (3 * ρ / 4))).real QiS = (2 * s_cov) ^ n := by
    rw [measureReal_def, Measure.restrict_apply QiO.isOpen.measurableSet,
      inter_eq_left.mpr hQi_sub_34, ← measureReal_def, hvolQi]
  have hgrad_Qi : ∫ x in QiS ∩ {x | W1p.value v x < k_lc}, ‖W1p.gradient v x‖ ∂volume ≤
      K_lc * k_lc * (2 * s_cov) ^ (n - 1) := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.2 ((div_le_one hp0).2 hp.le)
    have h2s_pos : 0 < 2 * s_cov := by positivity
    have hρ_eq : ρ = m_cov * (2 * s_cov) := by dsimp only [s_cov]; field_simp
    have hC_en_nn : 0 ≤ C_en := by rw [hC_en_eq]; positivity [hPhiLam.hA, hDG.hc]
    have hrhs1 : (∫ x, ‖g_en x‖ ^ p ∂volume.restrict (ball x₀ (3 * ρ / 4))) ^ (1 / p) ≤
        (C_en * ω) ^ (1 / p) * (k_lc / ρ) * ρ ^ ((n : ℝ) / p) := by
      refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hen_full
        (one_div_nonneg.2 hp0.le)).trans_eq ?_
      rw [show C_en * (k_lc / ρ) ^ p * (ω * ρ ^ n) =
            (C_en * ω) * (k_lc / ρ) ^ p * ρ ^ n by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (div_nonneg hk_lc_pos.le hρ.le), mul_one_div_cancel hp0.ne',
        Real.rpow_one, ← Real.rpow_natCast ρ n, ← Real.rpow_mul hρ.le, mul_one_div]
    have hrhs2 : ((volume.restrict (ball x₀ (3 * ρ / 4))).real QiS) ^ (1 - 1 / p) =
        (2 * s_cov) ^ ((n : ℝ) - (n : ℝ) / p) := by
      rw [hmeas_Qi, ← Real.rpow_natCast (2 * s_cov) n, ← Real.rpow_mul h2s_pos.le]
      congr 1; ring
    have hpow_alg : (k_lc / ρ) * ρ ^ ((n : ℝ) / p) * (2 * s_cov) ^ ((n : ℝ) - (n : ℝ) / p) =
        (m_cov : ℝ) ^ ((n : ℝ) / p - 1) * k_lc * (2 * s_cov) ^ (n - 1) := by
      have h1 : k_lc / ρ * ρ ^ ((n : ℝ) / p) = k_lc * ρ ^ ((n : ℝ) / p - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, mul_comm (ρ ^ (-1 : ℝ)),
          ← Real.rpow_add hρ, sub_eq_add_neg]
      rw [h1, hρ_eq, Real.mul_rpow (by positivity) h2s_pos.le, mul_assoc k_lc,
        mul_assoc ((m_cov : ℝ) ^ _), ← Real.rpow_add h2s_pos,
        show (n : ℝ) / p - 1 + ((n : ℝ) - (n : ℝ) / p) = ((n - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (NeZero.pos n), Nat.cast_one]; ring,
        Real.rpow_natCast]
      ring
    have hm_le : (m_cov : ℝ) ^ ((n : ℝ) / p - 1) ≤ (m_cov : ℝ) ^ n := by
      rw [← Real.rpow_natCast (m_cov : ℝ) n]
      refine Real.rpow_le_rpow_of_exponent_le hm_cov_real ?_
      have hnp : (n : ℝ) / p ≤ n := div_le_self hn_pos.le hp.le
      linarith
    rw [hv_grad_eq]
    refine hhol.trans ((mul_le_mul hrhs1 hrhs2.le (by positivity) (by positivity)).trans ?_)
    rw [mul_assoc ((C_en * ω) ^ (1 / p)), mul_assoc ((C_en * ω) ^ (1 / p)), hpow_alg]
    have hK_bd : (C_en * ω) ^ (1 / p) * (m_cov : ℝ) ^ ((n : ℝ) / p - 1) ≤ K_lc := by
      rw [hK_lc_eq]
      have : (C_en * ω) ^ (1 / p) * (m_cov : ℝ) ^ ((n : ℝ) / p - 1) ≤
          (C_en * ω) ^ (1 / p) * (m_cov : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hm_le (Real.rpow_nonneg (mul_nonneg hC_en_nn hω.le) _)
      linarith
    calc (C_en * ω) ^ (1 / p) * ((m_cov : ℝ) ^ ((n : ℝ) / p - 1) * k_lc * (2 * s_cov) ^ (n - 1))
        = ((C_en * ω) ^ (1 / p) * (m_cov : ℝ) ^ ((n : ℝ) / p - 1)) *
            (k_lc * (2 * s_cov) ^ (n - 1)) := by ring
      _ ≤ K_lc * (k_lc * (2 * s_cov) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right hK_bd (by positivity)
      _ = _ := by ring
  let α_lc : ℝ := α * c_n
  have hα_lc : α_lc ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity [hα.1], (mul_le_of_le_one_right hα.1.le hc_n_le).trans_lt hα.2⟩
  let ν_lc : ℝ := (1 / 4 : ℝ) * c_n
  have hν_lc : ν_lc ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by dsimp only [ν_lc]; linarith⟩
  have hν_sub : 1 - ν_lc * (2 ^ n / ω) = 3 / 4 := by
    dsimp only [ν_lc]; rw [hc_n_eq]; field_simp [hω.ne']; ring
  have hv_meas_ge : α_lc * volume.real QiS ≤
      (volume.restrict QiS).real {x | k_lc ≤ W1p.value v x} := by
    have : IsFiniteMeasure (volume.restrict QiS) :=
      isFiniteMeasure_restrict.2 (isBounded_openCube _ _).measure_lt_top.ne
    have hcongr_v : (volume.restrict QiS).real {x | N ≤ W1p.value u x} =
        (volume.restrict QiS).real {x | N ≤ W1p.value v x} :=
      measureReal_congr (by filter_upwards [hv_ae] with x hx; simp [hx])
    have hmono1 : (volume.restrict QiS).real (ball x₀ (ρ / 2) ∩ {x | N ≤ W1p.value u x}) ≤
        (volume.restrict QiS).real {x | N ≤ W1p.value u x} :=
      measureReal_mono inter_subset_right (measure_ne_top _ _)
    have hmono2 : (volume.restrict QiS).real {x | N ≤ W1p.value v x} ≤
        (volume.restrict QiS).real {x | k_lc ≤ W1p.value v x} :=
      measureReal_mono (fun _ hx => hk_lc_le_N.trans hx) (measure_ne_top _ _)
    have h_qi : α_lc * volume.real QiS = (α * ω / 2 ^ n) * volume.real QiS := by
      dsimp only [α_lc]; rw [hc_n_eq]; ring
    exact h_qi ▸ hQi_dense.trans (hmono1.trans (hcongr_v ▸ hmono2))
  obtain ⟨xBar, hxBar_Qi, hQBar_sub_Qi, hQBar_meas⟩ := hcube c_i hs_cov_pos v hk_lc_pos
    hα_lc hK_lc_pos (ξ := (1 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩ hν_lc hgrad_Qi hv_meas_ge
  have hrBar_eq : δ₀ * α_lc ^ 2 * ((1 - (1 / 4 : ℝ)) * ν_lc / max K_lc 1) * s_cov =
      c_r * α ^ 2 * ρ := by
    have hρ2 : s_cov = ρ / (2 * m_cov) := by dsimp only [s_cov]; ring
    dsimp only [α_lc, ν_lc]
    rw [hc_r_eq, hρ2, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]; ring
  rw [hrBar_eq] at hQBar_sub_Qi hQBar_meas
  have hc_r_pos : 0 < c_r := by
    rw [hc_r_eq]; positivity [hK_lc_pos]
  have hrBar_pos : 0 < c_r * α ^ 2 * ρ := by positivity [hα.1]
  have hrBar_lt : c_r * α ^ 2 * ρ < ρ / 64 := by
    have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα.1.le hα.2.le
    calc c_r * α ^ 2 * ρ ≤ c_r * 1 * ρ := by gcongr
      _ < (1 / 64) * ρ := by rw [mul_one]; exact mul_lt_mul_of_pos_right hc_r_lt hρ
      _ = ρ / 64 := by ring
  let QBar : Set (EuclideanSpace ℝ (Fin n)) := (openCube xBar.ofLp (c_r * α ^ 2 * ρ) : Set _)
  let BBar : Set (EuclideanSpace ℝ (Fin n)) := ball xBar (c_r * α ^ 2 * ρ)
  have hBBar_sub_QBar : BBar ⊆ QBar := ball_subset_openCube_ofLp xBar _
  have hm_v : Measurable (W1p.value v : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable _).measurable
  have : IsFiniteMeasure (volume.restrict QBar) :=
    isFiniteMeasure_restrict.2 (isBounded_openCube _ _).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict BBar) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hQBar_lt : (volume.restrict QBar).real {x | W1p.value v x < (1 / 4 : ℝ) * k_lc} ≤
      ν_lc * volume.real QBar := by
    have hadd := measureReal_restrict_lt_add_le_aux
      (isBounded_openCube xBar.ofLp (c_r * α ^ 2 * ρ)).measure_lt_top hm_v ((1 / 4 : ℝ) * k_lc)
    linarith
  have hvol_QBar : volume.real QBar = (2 ^ n / ω) * volume.real BBar := by
    have h1 : volume.real QBar = (2 * (c_r * α ^ 2 * ρ)) ^ n := by
      rw [measureReal_def, volume_openCube xBar.ofLp hrBar_pos,
        ENNReal.toReal_ofReal (by positivity)]
    have h2 : volume.real BBar = ω * (c_r * α ^ 2 * ρ) ^ n := by
      dsimp only [BBar]; rw [volume_real_ball_eq xBar hrBar_pos]; ring
    rw [h1, h2, mul_pow]; field_simp [hω.ne']
  have hres := Measure.restrict_mono (hBBar_sub_QBar.trans hQBar_sub_Qi) le_rfl (μ := volume)
  have hcongr : (volume.restrict BBar).real {x | W1p.value u x < (1 / 4 : ℝ) * k_lc} =
      (volume.restrict BBar).real {x | W1p.value v x < (1 / 4 : ℝ) * k_lc} :=
    measureReal_congr (by filter_upwards [hv_ae.filter_mono (ae_mono hres)] with x hx; simp [hx])
  have hBBar_lt : (volume.restrict BBar).real {x | W1p.value u x < (1 / 4 : ℝ) * k_lc} ≤
      (1 / 4 : ℝ) * volume.real BBar := by
    have hmono : (volume.restrict BBar).real {x | W1p.value v x < (1 / 4 : ℝ) * k_lc} ≤
        (volume.restrict QBar).real {x | W1p.value v x < (1 / 4 : ℝ) * k_lc} := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_mono hBBar_sub_QBar le_rfl _)
    calc (volume.restrict BBar).real {x | W1p.value u x < (1 / 4 : ℝ) * k_lc}
        ≤ (volume.restrict QBar).real {x | W1p.value v x < (1 / 4 : ℝ) * k_lc} :=
          hcongr.trans_le hmono
      _ ≤ ν_lc * ((2 ^ n / ω) * volume.real BBar) := hQBar_lt.trans_eq (by rw [hvol_QBar])
      _ = (1 / 4 : ℝ) * volume.real BBar := by
          dsimp only [ν_lc]; rw [hc_n_eq]; field_simp [hω.ne']; ring
  have hlam_le : lam (c_r * α ^ 2 * ρ) ≤ lam ρ := hPhiLam.lam_le_of_le
    ⟨hrBar_pos, (hrBar_lt.trans (by linarith)).trans hρ_lt_R⟩ ⟨hρ, hρ_lt_R⟩ (by linarith)
  have hBBar_lt' : (volume.restrict BBar).real {x | W1p.value u x <
      (lam (c_r * α ^ 2 * ρ) / 4) * ε * N} ≤ (1 / 4 : ℝ) * volume.real BBar := by
    have hsub_set : {x | W1p.value u x < (lam (c_r * α ^ 2 * ρ) / 4) * ε * N} ⊆
        {x | W1p.value u x < (1 / 4 : ℝ) * k_lc} := fun _ hx => by
      simp only [mem_ofPred_eq] at hx ⊢
      refine lt_of_lt_of_le hx ?_
      calc (lam (c_r * α ^ 2 * ρ) / 4) * ε * N ≤ (lam ρ / 4) * ε * N := by gcongr
        _ = (1 / 4 : ℝ) * k_lc := by dsimp only [k_lc]; ring
    exact (measureReal_mono hsub_set (measure_ne_top _ _)).trans hBBar_lt
  have hadd := measureReal_restrict_lt_add_le_aux
    (measure_ball_lt_top (x := xBar) (r := c_r * α ^ 2 * ρ)) hm_u
    ((lam (c_r * α ^ 2 * ρ) / 4) * ε * N)
  exact ⟨xBar, mem_ball.1 (hQi_sub_916 hxBar_Qi), by linarith⟩

private lemma lem3_1_expand_chain {n : ℕ} [NeZero n] {p qΦ qDG s A c : ℝ} (hs : 0 < s)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
    {x₀ z_Φ xBar : EuclideanSpace ℝ (Fin n)} {ρ N rBar : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hPhiLam : HasPhiLambda Φ Ω s R lam A)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hρ : 0 < ρ) (h8R : ball x₀ (8 * ρ) ⊆ ball z_Φ R) (hzΩ : ball z_Φ R ⊆ (Ω : Set _))
    (hρ_lt_R : ρ < R) (hlam_ρ : 0 < lam ρ) (hN : 0 < N)
    {η₀ η_f ε : ℝ} (hη₀ : η₀ ∈ Ioo (0 : ℝ) 1)
    (hlem23_dbl : ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {xBar ρCenter z : EuclideanSpace ℝ (Fin n)} {r ρ k : ℝ},
        IsGenOrliczGrowth Φ Ω p qΦ → IsDeGiorgiMinus Φ Ω c qDG u →
        HasPhiLambda Φ Ω s R lam A →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) →
        0 < r → ball xBar r ⊆ ball ρCenter ρ → ball ρCenter (8 * ρ) ⊆ (Ω : Set _) →
        ball xBar (3 * r / 2) ⊆ ball z R → ball z R ⊆ (Ω : Set _) →
        0 < k → lam r * k ≤ r ^ (-(n : ℝ) / s) →
        (3 / 4 : ℝ) * volume.real (ball xBar (r / 2)) ≤
          (volume.restrict (ball xBar (r / 2))).real {x | lam r * k ≤ W1p.value u x} →
        lam r * k ≤ r / η₀ ∨
          ∀ᵐ x ∂volume.restrict (ball xBar r), η₀ * (lam r * k) ≤ W1p.value u x)
    (hε_pos : 0 < ε) (hm_upper : lam ρ * ε * N ≤ ρ ^ (-(n : ℝ) / s))
    (hxBar_dist : dist xBar x₀ < 9 * ρ / 16)
    (hrBar_pos : 0 < rBar) (hrBar_lt : rBar < ρ / 64)
    (hBBar_dens : (3 / 4 : ℝ) * volume.real (ball xBar rBar) ≤
      (volume.restrict (ball xBar rBar)).real {x | (lam rBar / 4) * ε * N ≤ W1p.value u x})
    {j : ℕ} (hj_lt : (2 : ℝ) ^ j * (2 * rBar) < 3 * ρ / 8)
    (hρ_lt_min : ρ < min η₀ η_f * (η₀ ^ (j + 1) * ((lam rBar / 4) * ε * N))) :
    ∀ t ≤ j,
      ∀ᵐ x ∂volume.restrict (ball xBar ((2 : ℝ) ^ t * (2 * rBar))),
        η₀ ^ (t + 1) * ((lam rBar / 4) * ε * N) ≤ W1p.value u x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h8Ω : ball x₀ (8 * ρ) ⊆ (Ω : Set _) := h8R.trans hzΩ
  let r_init : ℝ := 2 * rBar
  have hr_init_pos : 0 < r_init := by positivity
  have hr_init_lt : r_init < 3 * ρ / 16 := by dsimp only [r_init]; linarith
  have hr_init_lt_ρ : r_init < ρ := hr_init_lt.trans (by linarith)
  let m₀_step : ℝ := (lam rBar / 4) * ε * N
  have hm₀_step_pos : 0 < m₀_step := by
    have h1 : 0 < lam rBar := hPhiLam.lam_pos
      ⟨hrBar_pos, (hrBar_lt.trans (by linarith)).trans hρ_lt_R⟩
    positivity
  have hlam_rBar_le : lam rBar ≤ lam ρ := hPhiLam.lam_le_of_le
    ⟨hrBar_pos, (hrBar_lt.trans (by linarith)).trans hρ_lt_R⟩ ⟨hρ, hρ_lt_R⟩ (by linarith)
  have hm_lt_min : ρ < min η₀ η_f * (η₀ ^ (j + 1) * m₀_step) := hρ_lt_min
  intro t ht
  induction t with
  | zero =>
    have hlam_0 : 0 < lam r_init := hPhiLam.lam_pos
      ⟨hr_init_pos, (hr_init_lt.trans (by linarith)).trans hρ_lt_R⟩
    have hk_0 : 0 < m₀_step / lam r_init := div_pos hm₀_step_pos hlam_0
    have hsub_0 : ball xBar r_init ⊆ ball x₀ ρ := fun y hy => by
      rw [mem_ball] at hy ⊢; linarith [dist_triangle y xBar x₀]
    have h32_0 : ball xBar (3 * r_init / 2) ⊆ ball z_Φ R := fun y hy => h8R <| by
      rw [mem_ball] at hy ⊢; linarith [dist_triangle y xBar x₀]
    have hup_0 : lam r_init * (m₀_step / lam r_init) ≤ r_init ^ (-(n : ℝ) / s) := by
      rw [mul_div_cancel₀ _ hlam_0.ne']
      have h2 : m₀_step ≤ lam ρ * ε * N := by
        dsimp only [m₀_step]
        calc (lam rBar / 4) * ε * N ≤ (lam ρ / 4) * ε * N := by gcongr
          _ ≤ lam ρ * ε * N := by gcongr; linarith [hlam_ρ]
      have h3 : ρ ^ (-(n : ℝ) / s) ≤ r_init ^ (-(n : ℝ) / s) :=
        Real.rpow_le_rpow_of_nonpos hr_init_pos hr_init_lt_ρ.le
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hn_pos.le) hs.le)
      exact h2.trans (hm_upper.trans h3)
    have hdens_0 : (3 / 4 : ℝ) * volume.real (ball xBar (r_init / 2)) ≤
        (volume.restrict (ball xBar (r_init / 2))).real
          {x | lam r_init * (m₀_step / lam r_init) ≤ W1p.value u x} := by
      rw [mul_div_cancel₀ _ hlam_0.ne', show r_init / 2 = rBar by dsimp only [r_init]; ring]
      exact hBBar_dens
    rcases hlem23_dbl hΦ hDG hPhiLam hu_nn hr_init_pos hsub_0 h8Ω h32_0 hzΩ hk_0 hup_0
        hdens_0 with hbad | hgood
    · rw [mul_div_cancel₀ _ hlam_0.ne'] at hbad
      have hηm : η₀ * m₀_step ≤ r_init := (le_div_iff₀' hη₀.1).1 hbad
      have hpow_le : η₀ ^ (j + 1) ≤ η₀ := by
        simpa only [pow_one] using pow_le_pow_of_le_one hη₀.1.le hη₀.2.le
          (Nat.succ_le_succ (Nat.zero_le j))
      have hm_min : min η₀ η_f ≤ 1 := (min_le_left _ _).trans hη₀.2.le
      have hcon : min η₀ η_f * (η₀ ^ (j + 1) * m₀_step) ≤ η₀ * m₀_step :=
        (mul_le_of_le_one_left (mul_nonneg (pow_nonneg hη₀.1.le _) hm₀_step_pos.le) hm_min).trans
          (mul_le_mul_of_nonneg_right hpow_le hm₀_step_pos.le)
      linarith
    · rw [mul_div_cancel₀ _ hlam_0.ne'] at hgood
      simpa only [pow_zero, one_mul, zero_add, pow_one] using hgood
  | succ k ih =>
    have hk_prev := ih (Nat.le_of_succ_le ht)
    let r_s := (2 : ℝ) ^ (k + 1) * r_init
    let m_s := η₀ ^ (k + 1) * m₀_step
    have hr_s_pos : 0 < r_s := by positivity
    have hr_s_lt : r_s < 3 * ρ / 8 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two ht) hr_init_pos.le).trans_lt hj_lt
    have hr_s_lt_ρ : r_s < ρ := hr_s_lt.trans (by linarith)
    have hm_s_pos : 0 < m_s := mul_pos (pow_pos hη₀.1 _) hm₀_step_pos
    have hlam_s : 0 < lam r_s := hPhiLam.lam_pos
      ⟨hr_s_pos, hr_s_lt_ρ.trans hρ_lt_R⟩
    have hsub_s : ball xBar r_s ⊆ ball x₀ ρ := fun y hy => by
      rw [mem_ball] at hy ⊢; linarith [dist_triangle y xBar x₀]
    have h32_s : ball xBar (3 * r_s / 2) ⊆ ball z_Φ R := fun y hy => h8R <| by
      rw [mem_ball] at hy ⊢; linarith [dist_triangle y xBar x₀]
    have hup_s : lam r_s * (m_s / lam r_s) ≤ r_s ^ (-(n : ℝ) / s) := by
      rw [mul_div_cancel₀ _ hlam_s.ne']
      have hη1 : η₀ ^ (k + 1) ≤ 1 := pow_le_one₀ hη₀.1.le hη₀.2.le
      have h2 : m_s ≤ lam ρ * ε * N := by
        calc η₀ ^ (k + 1) * ((lam rBar / 4) * ε * N)
            ≤ 1 * ((lam ρ / 4) * ε * N) := by gcongr
          _ ≤ lam ρ * ε * N := by rw [one_mul]; gcongr; linarith [hlam_ρ]
      have h3 : ρ ^ (-(n : ℝ) / s) ≤ r_s ^ (-(n : ℝ) / s) :=
        Real.rpow_le_rpow_of_nonpos hr_s_pos hr_s_lt_ρ.le
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hn_pos.le) hs.le)
      exact h2.trans (hm_upper.trans h3)
    have hhalf_s : r_s / 2 = (2 : ℝ) ^ k * r_init := by
      dsimp only [r_s]; rw [pow_succ]; ring
    have hdens_s : (3 / 4 : ℝ) * volume.real (ball xBar (r_s / 2)) ≤
        (volume.restrict (ball xBar (r_s / 2))).real
          {x | lam r_s * (m_s / lam r_s) ≤ W1p.value u x} := by
      rw [mul_div_cancel₀ _ hlam_s.ne', hhalf_s]
      have : IsFiniteMeasure (volume.restrict (ball xBar ((2 : ℝ) ^ k * r_init))) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have hfull : (volume.restrict (ball xBar ((2 : ℝ) ^ k * r_init))).real
          {x | m_s ≤ W1p.value u x} = volume.real (ball xBar ((2 : ℝ) ^ k * r_init)) := by
        rw [measureReal_congr (s := {x | m_s ≤ W1p.value u x}) (t := univ)
          (hk_prev.mono fun x hx => ⟨fun _ => mem_univ x, fun _ => hx⟩),
          measureReal_restrict_apply_univ]
      rw [hfull]
      have hvol_pos : 0 < volume.real (ball xBar ((2 : ℝ) ^ k * r_init)) := by
        rw [volume_real_ball_eq xBar (by positivity)]
        exact mul_pos (pow_pos (by positivity) n) (volume_real_ball_unit_pos n)
      linarith
    rcases hlem23_dbl hΦ hDG hPhiLam hu_nn hr_s_pos hsub_s h8Ω h32_s hzΩ
        (div_pos hm_s_pos hlam_s) hup_s hdens_s with hbad | hgood
    · rw [mul_div_cancel₀ _ hlam_s.ne'] at hbad
      have hηm : η₀ * m_s ≤ r_s := (le_div_iff₀' hη₀.1).1 hbad
      have hpow_le : η₀ ^ (j + 1) ≤ η₀ ^ (k + 2) :=
        pow_le_pow_of_le_one hη₀.1.le hη₀.2.le (by omega)
      have hm_min : min η₀ η_f ≤ 1 := (min_le_left _ _).trans hη₀.2.le
      have hcon : min η₀ η_f * (η₀ ^ (j + 1) * m₀_step) ≤ η₀ * m_s := by
        calc min η₀ η_f * (η₀ ^ (j + 1) * m₀_step)
            ≤ 1 * (η₀ ^ (j + 1) * m₀_step) :=
              mul_le_mul_of_nonneg_right hm_min (mul_nonneg (pow_nonneg hη₀.1.le _) hm₀_step_pos.le)
          _ ≤ η₀ ^ (k + 2) * m₀_step := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right hpow_le hm₀_step_pos.le
          _ = η₀ * m_s := by dsimp only [m_s]; rw [pow_succ]; ring
      linarith
    · rw [mul_div_cancel₀ _ hlam_s.ne'] at hgood
      exact hgood.mono fun x hx => hx.trans_eq' (by dsimp only [m_s, pow_succ]; ring)

private lemma lem3_1_expand {n : ℕ} [NeZero n] {p qΦ qDG s A c b : ℝ} (hs : 0 < s)
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
    {x₀ z_Φ xBar : EuclideanSpace ℝ (Fin n)} {ρ N α rBar : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hPhiLam : HasPhiLambda Φ Ω s R lam A) (hLamDec : HasLambdaDecay R lam b)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hρ : 0 < ρ) (h8R : ball x₀ (8 * ρ) ⊆ ball z_Φ R) (hzΩ : ball z_Φ R ⊆ (Ω : Set _))
    (hρ_lt_R : ρ < R) (hlam_ρ : 0 < lam ρ) (hN : 0 < N) (hα : α ∈ Ioo (0 : ℝ) 1)
    {η₀ η_f α_fin c_r τ_η τ dTilde K_base C₂ ε : ℝ}
    (hη₀ : η₀ ∈ Ioo (0 : ℝ) 1) (hη_f : η_f ∈ Ioo (0 : ℝ) 1)
    (hlem23_dbl : ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {xBar ρCenter z : EuclideanSpace ℝ (Fin n)} {r ρ k : ℝ},
        IsGenOrliczGrowth Φ Ω p qΦ → IsDeGiorgiMinus Φ Ω c qDG u →
        HasPhiLambda Φ Ω s R lam A →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) →
        0 < r → ball xBar r ⊆ ball ρCenter ρ → ball ρCenter (8 * ρ) ⊆ (Ω : Set _) →
        ball xBar (3 * r / 2) ⊆ ball z R → ball z R ⊆ (Ω : Set _) →
        0 < k → lam r * k ≤ r ^ (-(n : ℝ) / s) →
        (3 / 4 : ℝ) * volume.real (ball xBar (r / 2)) ≤
          (volume.restrict (ball xBar (r / 2))).real {x | lam r * k ≤ W1p.value u x} →
        lam r * k ≤ r / η₀ ∨
          ∀ᵐ x ∂volume.restrict (ball xBar r), η₀ * (lam r * k) ≤ W1p.value u x)
    (hlem23_fin : ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
        {Ω : Opens (EuclideanSpace ℝ (Fin n))} {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {xBar ρCenter z : EuclideanSpace ℝ (Fin n)} {r ρ k : ℝ},
        IsGenOrliczGrowth Φ Ω p qΦ → IsDeGiorgiMinus Φ Ω c qDG u →
        HasPhiLambda Φ Ω s R lam A →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) →
        0 < r → ball xBar r ⊆ ball ρCenter ρ → ball ρCenter (8 * ρ) ⊆ (Ω : Set _) →
        ball xBar (3 * r / 2) ⊆ ball z R → ball z R ⊆ (Ω : Set _) →
        0 < k → lam r * k ≤ r ^ (-(n : ℝ) / s) →
        α_fin * volume.real (ball xBar (r / 2)) ≤
          (volume.restrict (ball xBar (r / 2))).real {x | lam r * k ≤ W1p.value u x} →
        lam r * k ≤ r / η_f ∨
          ∀ᵐ x ∂volume.restrict (ball xBar r), η_f * (lam r * k) ≤ W1p.value u x)
    (hc_r_pos : 0 < c_r) (hτ_η_pos : 0 < τ_η) (hτ_η_eq : τ_η = Real.log (1 / η₀) / Real.log 2)
    (hτ_eq : τ = 2 * τ_η + 2 * b + 1 / s)
    (hK_base_pos : 0 < K_base)
    (hK_base_eq : K_base = min η₀ η_f * η₀ * c_r ^ τ_η * (1 / 4 : ℝ) * c_r ^ b *
      (1 + dTilde)⁻¹ * (4 : ℝ) ^ (-(n : ℝ) / s))
    (hC₂_pos : 0 < C₂) (hK_le : 1 ≤ K_base * C₂)
    (hlow_mul : C₂ * ρ < α ^ τ * N * lam ρ)
    (hε_pos : 0 < ε) (hε_eq : ε = (1 + dTilde)⁻¹ * (4 : ℝ) ^ (-(n : ℝ) / s) * α ^ (1 / s))
    (hm_upper : lam ρ * ε * N ≤ ρ ^ (-(n : ℝ) / s))
    (hα_fin_eq : α_fin = (1 / 10 : ℝ) ^ n)
    (hxBar_dist : dist xBar x₀ < 9 * ρ / 16)
    (hrBar_eq : rBar = c_r * α ^ 2 * ρ) (hrBar_pos : 0 < rBar) (hrBar_lt : rBar < ρ / 64)
    (hBBar_dens : (3 / 4 : ℝ) * volume.real (ball xBar rBar) ≤
      (volume.restrict (ball xBar rBar)).real {x | (lam rBar / 4) * ε * N ≤ W1p.value u x}) :
    α ^ τ ≤ (C₂ / (N * lam ρ)) *
      essInf (W1p.value u) (volume.restrict (ball x₀ (ρ / 2))) := by
  have h8Ω : ball x₀ (8 * ρ) ⊆ (Ω : Set _) := h8R.trans hzΩ
  let r_init : ℝ := 2 * rBar
  have hr_init_pos : 0 < r_init := by positivity
  have hr_init_lt : r_init < 3 * ρ / 16 := by dsimp only [r_init]; linarith
  obtain ⟨j, hj_pos, hj_ge, hj_prev⟩ := exists_two_pow_mul_ge_lt hr_init_pos hr_init_lt
  have hj_lt : 2 ^ j * r_init < 3 * ρ / 8 := by
    have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hj_pos]
    rw [h2, mul_assoc]; linarith
  have h2j_lt : (2 : ℝ) ^ j < ρ / rBar := by
    dsimp only [r_init] at hj_lt
    rw [lt_div_iff₀ hrBar_pos]; linarith
  have hη_pow : (c_r * α ^ 2) ^ τ_η ≤ (η₀ : ℝ) ^ j := by
    have hr_ratio : c_r * α ^ 2 ≤ ((2 : ℝ) ^ j)⁻¹ := by
      have h1 : rBar / ρ < ((2 : ℝ) ^ j)⁻¹ := by
        rw [← one_div, lt_div_iff₀ (pow_pos two_pos j), div_mul_eq_mul_div, div_lt_one hρ,
          mul_comm]
        exact (lt_div_iff₀ hrBar_pos).1 h2j_lt
      calc c_r * α ^ 2 = rBar / ρ := by rw [hrBar_eq]; exact (mul_div_cancel_right₀ _ hρ.ne').symm
        _ ≤ _ := h1.le
    calc (c_r * α ^ 2) ^ τ_η ≤ (((2 : ℝ) ^ j)⁻¹) ^ τ_η :=
          Real.rpow_le_rpow (by positivity [hα.1]) hr_ratio hτ_η_pos.le
      _ = ((2 : ℝ) ^ (-τ_η)) ^ j := by
          rw [Real.inv_rpow (pow_nonneg zero_le_two j), ← Real.rpow_natCast (2 : ℝ) j,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-τ_η)) j, ← Real.rpow_mul zero_le_two]
          congr 1; ring
      _ = η₀ ^ j := by rw [hτ_η_eq, rpow_neg_log_div_log_two hη₀.1]
  have hlam_rBar : lam ρ * (c_r * α ^ 2) ^ b ≤ lam rBar := by
    have hlt1 : rBar < ρ := hrBar_lt.trans (by linarith)
    have h2 := ((hasLambdaDecay_iff _ _ _).mp hLamDec).2 hrBar_pos hlt1 hρ_lt_R
    simpa only [hrBar_eq, mul_div_cancel_right₀ _ hρ.ne'] using h2
  have h_final_bound : K_base * (α ^ τ * N * lam ρ) ≤
      min η₀ η_f * (η₀ ^ (j + 1) * ((lam rBar / 4) * ε * N)) := by
    have hα_split : α ^ τ = α ^ (2 * τ_η) * α ^ (2 * b) * α ^ (1 / s) := by
      rw [hτ_eq, Real.rpow_add hα.1, Real.rpow_add hα.1]
    have hη_mul : c_r ^ τ_η * α ^ (2 * τ_η) ≤ η₀ ^ j := by
      refine (le_of_eq ?_).trans hη_pow
      rw [Real.mul_rpow hc_r_pos.le (sq_nonneg α), ← Real.rpow_natCast α 2,
        ← Real.rpow_mul hα.1.le, Nat.cast_ofNat, mul_comm (2 : ℝ) τ_η]
    have hlam_mul : lam ρ * (c_r ^ b * α ^ (2 * b)) ≤ lam rBar := by
      refine (le_of_eq ?_).trans hlam_rBar
      rw [Real.mul_rpow hc_r_pos.le (sq_nonneg α), ← Real.rpow_natCast α 2,
        ← Real.rpow_mul hα.1.le, Nat.cast_ofNat, mul_comm (2 : ℝ) b]
    calc K_base * (α ^ τ * N * lam ρ)
        = (min η₀ η_f * η₀) * (c_r ^ τ_η * α ^ (2 * τ_η)) *
            (lam ρ * (c_r ^ b * α ^ (2 * b)) / 4) *
            ((1 + dTilde)⁻¹ * (4 : ℝ) ^ (-(n : ℝ) / s) * α ^ (1 / s)) * N := by
          rw [hK_base_eq, hα_split]; ring
      _ ≤ (min η₀ η_f * η₀) * η₀ ^ j * (lam rBar / 4) * ε * N := by
          rw [← hε_eq]
          have hm1 : 0 ≤ min η₀ η_f * η₀ := mul_nonneg (le_min hη₀.1.le hη_f.1.le) hη₀.1.le
          have hlam4 : lam ρ * (c_r ^ b * α ^ (2 * b)) / 4 ≤ lam rBar / 4 :=
            div_le_div_of_nonneg_right hlam_mul (by norm_num)
          have h12 : (min η₀ η_f * η₀) * (c_r ^ τ_η * α ^ (2 * τ_η)) *
              (lam ρ * (c_r ^ b * α ^ (2 * b)) / 4) ≤
              (min η₀ η_f * η₀) * η₀ ^ j * (lam rBar / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hη_mul hm1) hlam4
              (div_nonneg (mul_nonneg hlam_ρ.le (mul_nonneg (Real.rpow_nonneg hc_r_pos.le b)
                (Real.rpow_nonneg hα.1.le _))) (by norm_num))
              (mul_nonneg hm1 (pow_nonneg hη₀.1.le j))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hε_pos.le) hN.le
      _ = min η₀ η_f * (η₀ ^ (j + 1) * ((lam rBar / 4) * ε * N)) := by
          rw [pow_succ]; ring
  have hρ_lt_min : ρ < min η₀ η_f * (η₀ ^ (j + 1) * ((lam rBar / 4) * ε * N)) := by
    have h1 : ρ ≤ K_base * (C₂ * ρ) := by
      calc ρ = 1 * ρ := (one_mul ρ).symm
        _ ≤ (K_base * C₂) * ρ := mul_le_mul_of_nonneg_right hK_le hρ.le
        _ = K_base * (C₂ * ρ) := by ring
    exact (h1.trans_lt (mul_lt_mul_of_pos_left hlow_mul hK_base_pos)).trans_le h_final_bound
  have hball_j := lem3_1_expand_chain hs hΦ hDG hPhiLam hu_nn hρ h8R hzΩ hρ_lt_R hlam_ρ hN hη₀
    hlem23_dbl hε_pos hm_upper hxBar_dist hrBar_pos hrBar_lt hBBar_dens hj_lt hρ_lt_min j le_rfl
  let m_after : ℝ := η₀ ^ (j + 1) * ((lam rBar / 4) * ε * N)
  have hlam_rBar_pos : 0 < lam rBar := hPhiLam.lam_pos
    ⟨hrBar_pos, (hrBar_lt.trans (by linarith)).trans hρ_lt_R⟩
  have hm_after_pos : 0 < m_after := by
    dsimp only [m_after]
    exact mul_pos (pow_pos hη₀.1 _)
      (mul_pos (mul_pos (div_pos hlam_rBar_pos (by norm_num)) hε_pos) hN)
  let y₀ : EuclideanSpace ℝ (Fin n) := x₀ + (4 / 5 : ℝ) • (xBar - x₀)
  have hy₀_half : ball y₀ (ρ / 20) ⊆ ball x₀ (ρ / 2) := fun y hy => by
    have hy₀_sub : y₀ - x₀ = (4 / 5 : ℝ) • (xBar - x₀) := by simp [y₀]
    have hd : dist y₀ x₀ < 9 * ρ / 20 := by
      rw [dist_eq_norm, hy₀_sub, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
      linarith
    rw [mem_ball] at hy ⊢; linarith [dist_triangle y y₀ x₀]
  have hy₀_j : ball y₀ (ρ / 20) ⊆ ball xBar ((2 : ℝ) ^ j * (2 * rBar)) := fun y hy => by
    have hy₀_sub2 : y₀ - xBar = (-(1 / 5 : ℝ)) • (xBar - x₀) := by
      dsimp only [y₀]
      rw [add_sub_right_comm, show x₀ - xBar = (-1 : ℝ) • (xBar - x₀) by
        rw [neg_one_smul, neg_sub], ← add_smul]
      norm_num
    have hd : dist y₀ xBar < 9 * ρ / 80 := by
      rw [dist_eq_norm, hy₀_sub2, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num),
        ← dist_eq_norm]
      linarith
    rw [mem_ball] at hy ⊢
    change 3 * ρ / 16 ≤ (2 : ℝ) ^ j * (2 * rBar) at hj_ge
    linarith [dist_triangle y y₀ xBar]
  have hdens_fin : α_fin * volume.real (ball x₀ (ρ / 2)) ≤
      (volume.restrict (ball x₀ (ρ / 2))).real
        {x | lam ρ * (m_after / lam ρ) ≤ W1p.value u x} := by
    rw [mul_div_cancel₀ _ hlam_ρ.ne']
    have : IsFiniteMeasure (volume.restrict (ball x₀ (ρ / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (ball y₀ (ρ / 20))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hfull_y₀ : (volume.restrict (ball y₀ (ρ / 20))).real {x | m_after ≤ W1p.value u x} =
        volume.real (ball y₀ (ρ / 20)) := by
      rw [measureReal_congr (s := {x | m_after ≤ W1p.value u x}) (t := univ)
        ((ae_restrict_of_ae_restrict_of_subset hy₀_j hball_j).mono fun x hx =>
          ⟨fun _ => mem_univ x, fun _ => hx⟩),
        measureReal_restrict_apply_univ]
    have hvol_ratio : volume.real (ball y₀ (ρ / 20)) = α_fin * volume.real (ball x₀ (ρ / 2)) := by
      rw [volume_real_ball_eq y₀ (by positivity), volume_real_ball_eq x₀ (half_pos hρ),
        hα_fin_eq, show ρ / 20 = (1 / 10 : ℝ) * (ρ / 2) by ring, mul_pow]
      ring
    rw [← hvol_ratio, ← hfull_y₀, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_mono hy₀_half le_rfl _)
  have hup_fin : lam ρ * (m_after / lam ρ) ≤ ρ ^ (-(n : ℝ) / s) := by
    rw [mul_div_cancel₀ _ hlam_ρ.ne']
    have h1 : lam rBar ≤ lam ρ := hPhiLam.lam_le_of_le
      ⟨hrBar_pos, (hrBar_lt.trans (by linarith)).trans hρ_lt_R⟩ ⟨hρ, hρ_lt_R⟩ (by linarith)
    have hη1 : η₀ ^ (j + 1) ≤ 1 := pow_le_one₀ hη₀.1.le hη₀.2.le
    have h2 : m_after ≤ lam ρ * ε * N := by
      calc η₀ ^ (j + 1) * ((lam rBar / 4) * ε * N)
          ≤ 1 * ((lam ρ / 4) * ε * N) :=
            mul_le_mul hη1 (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (by norm_num)) hε_pos.le)
              hN.le) (by positivity [hlam_rBar_pos]) zero_le_one
        _ ≤ lam ρ * ε * N := by rw [one_mul]; gcongr; linarith [hlam_ρ]
    exact h2.trans hm_upper
  have h32_fin : ball x₀ (3 * ρ / 2) ⊆ ball z_Φ R := (ball_subset_ball (by linarith)).trans h8R
  rcases hlem23_fin hΦ hDG hPhiLam hu_nn hρ subset_rfl h8Ω h32_fin hzΩ
      (div_pos hm_after_pos hlam_ρ) hup_fin hdens_fin with hbad | hgood
  · rw [mul_div_cancel₀ _ hlam_ρ.ne'] at hbad
    have hηm : η_f * m_after ≤ ρ := (le_div_iff₀' hη_f.1).1 hbad
    have hm_after_lt : ρ < min η₀ η_f * m_after := hρ_lt_min
    have hcon : min η₀ η_f * m_after ≤ η_f * m_after :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hm_after_pos.le
    linarith
  · rw [mul_div_cancel₀ _ hlam_ρ.ne'] at hgood
    have h_ae_half : ∀ᵐ x ∂volume.restrict (ball x₀ (ρ / 2)), η_f * m_after ≤ W1p.value u x :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hgood
    have hess := essInf_ball_ge_of_ae_le x₀ (half_pos hρ) h_ae_half
    have hlow_ess : α ^ τ * (N * lam ρ) / C₂ ≤
        essInf (W1p.value u) (volume.restrict (ball x₀ (ρ / 2))) := by
      have hC_inv : C₂⁻¹ ≤ K_base := by
        rw [inv_eq_one_div, div_le_iff₀ hC₂_pos]
        linarith [hK_le]
      calc α ^ τ * (N * lam ρ) / C₂ = C₂⁻¹ * (α ^ τ * N * lam ρ) := by ring
        _ ≤ K_base * (α ^ τ * N * lam ρ) := by gcongr; positivity [hα.1]
        _ ≤ min η₀ η_f * m_after := h_final_bound
        _ ≤ η_f * m_after := mul_le_mul_of_nonneg_right (min_le_right _ _) hm_after_pos.le
        _ ≤ essInf (W1p.value u) (volume.restrict (ball x₀ (ρ / 2))) := hess
    rw [div_le_iff₀ hC₂_pos] at hlow_ess
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hN hlam_ρ)]
    linarith

/-- **Lemma 3.1**: under `(Φ)`, `(Φ_λ)`, `(λ)`, `u ∈ DG^-_Φ(Ω)`, `u ≥ 0`,
`(∫_{B_{2ρ}(x₀)} u^s)^{1/s} ≤ d`, and `|{B_{ρ/2}(x₀) : u ≥ N}| ≥ α |B_{ρ/2}(x₀)|`, there exist
`τ > 0` depending only on the structural data `(n, p, qDG, s, A, c, b)` and `C₂ > 0` depending
on the structural data and `d` such that either `α ^ τ ≤ C₂ * ρ / (N * λ(ρ))` or
`α ^ τ ≤ (C₂ / (N * λ(ρ))) * essInf u (volume.restrict (ball x₀ (ρ / 2)))`. -/
theorem lem3_1 {n : ℕ} [NeZero n] {p qΦ qDG s A c b : ℝ}
    (hp : 1 < p) (hqDG : 1 < qDG) (hs : 0 < s) (hA : 0 < A) (hc : 0 < c) (hb : 0 ≤ b) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {d : ℝ}, 0 ≤ d → ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
        {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {x₀ z_Φ : EuclideanSpace ℝ (Fin n)} {ρ N α : ℝ},
        IsGenOrliczGrowth Φ Ω p qΦ →
        IsDeGiorgiMinus Φ Ω c qDG u →
        HasPhiLambda Φ Ω s R lam A →
        HasLambdaDecay R lam b →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) →
        0 < ρ →
        ball x₀ (8 * ρ) ⊆ ball z_Φ R →
        ball z_Φ R ⊆ (Ω : Set _) →
        IntegrableOn (fun x => (W1p.value u x) ^ s) (ball x₀ (2 * ρ)) volume →
        (∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume) ^ (1 / s) ≤ d →
        0 < N →
        α ∈ Ioo (0 : ℝ) 1 →
        α * volume.real (ball x₀ (ρ / 2)) ≤
          (volume.restrict (ball x₀ (ρ / 2))).real {x | N ≤ W1p.value u x} →
        α ^ τ ≤ C₂ * ρ / (N * lam ρ) ∨
          α ^ τ ≤ (C₂ / (N * lam ρ)) *
            essInf (W1p.value u) (volume.restrict (ball x₀ (ρ / 2))) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hcube⟩ := MeasureTheory.localClustering_openCube (n := n)
  obtain ⟨η₀, hη₀, hlem23_dbl⟩ := lem2_3 (n := n) (p := p) (qΦ := qΦ) (qDG := qDG)
    (s := s) (A := A) (c := c) (α₀ := (3 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩ hp hqDG hA hc
  let α_fin : ℝ := (1 / 10 : ℝ) ^ n
  have hα_fin : α_fin ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (NeZero.ne n)⟩
  obtain ⟨η_f, hη_f, hlem23_fin⟩ := lem2_3 (n := n) (p := p) (qΦ := qΦ) (qDG := qDG)
    (s := s) (A := A) (c := c) hα_fin hp hqDG hA hc
  let ω := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω : 0 < ω := volume_real_ball_unit_pos n
  let c_n : ℝ := ω / 2 ^ n
  have hc_n_pos : 0 < c_n := by positivity
  have hc_n_le : c_n ≤ 1 := (div_le_one (by positivity)).2 (real_volume_ball_unit_le_two_pow n)
  let m_cov : ℕ := Nat.ceil (16 * Real.sqrt n) + 1
  have hm_cov_pos : 0 < m_cov := Nat.succ_pos _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h16sqrt_lt : 16 * Real.sqrt n < m_cov := by
    dsimp only [m_cov]; push_cast; linarith [Nat.le_ceil (16 * Real.sqrt n)]
  let C_en : ℝ := A * (1 + c) * (1 / 4 : ℝ) ^ (-qDG)
  let K_lc : ℝ := (C_en * ω) ^ (1 / p) * (m_cov : ℝ) ^ n + 1
  have hK_lc_pos : 0 < K_lc := by positivity
  let c_r : ℝ := δ₀ * c_n ^ 2 * ((3 / 4 : ℝ) * ((1 / 4 : ℝ) * c_n) / max K_lc 1) / (2 * m_cov)
  have hc_r_pos : 0 < c_r := by positivity
  have hc_r_lt : c_r < 1 / 64 := by
    have h1 : (3 / 4 : ℝ) * ((1 / 4 : ℝ) * c_n) / max K_lc 1 ≤ 3 / 16 := by
      rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right K_lc 1))]
      have h3 : (3 / 4 : ℝ) * ((1 / 4 : ℝ) * c_n) ≤ 3 / 16 * 1 := by linarith
      exact h3.trans (mul_le_mul_of_nonneg_left (le_max_right K_lc 1) (by norm_num))
    have hm16 : (16 : ℝ) < m_cov := lt_of_le_of_lt (by
      have : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.pos n)
      linarith) h16sqrt_lt
    have h2 : δ₀ * c_n ^ 2 ≤ 1 :=
      (mul_le_mul hδ₀_lt.le (pow_le_one₀ hc_n_pos.le hc_n_le)
        (pow_nonneg hc_n_pos.le 2) zero_le_one).trans_eq (one_mul 1)
    calc c_r ≤ 1 * (3 / 16) / (2 * 16) := by
          dsimp only [c_r]
          refine div_le_div₀ (by positivity) (mul_le_mul h2 h1 (by positivity) zero_le_one)
            (by norm_num) (by linarith)
      _ = 3 / 512 := by norm_num
      _ < 1 / 64 := by norm_num
  let τ_η : ℝ := Real.log (1 / η₀) / Real.log 2
  have hτ_η_pos : 0 < τ_η :=
    div_pos (Real.log_pos ((one_lt_div hη₀.1).2 hη₀.2)) (Real.log_pos one_lt_two)
  let τ : ℝ := 2 * τ_η + 2 * b + 1 / s
  have hτ_pos : 0 < τ := by positivity
  refine ⟨τ, hτ_pos, fun {d} hd => ?_⟩
  let dTilde : ℝ := d * (ω * 2 ^ n) ^ (-(1 / s))
  have hdTilde_nn : 0 ≤ dTilde := mul_nonneg hd (Real.rpow_nonneg (by positivity) _)
  let c_1 : ℝ := (1 + dTilde) * (4 : ℝ) ^ ((n : ℝ) / s)
  let K_base : ℝ := min η₀ η_f * η₀ * c_r ^ τ_η * (1 / 4 : ℝ) * c_r ^ b *
    (1 + dTilde)⁻¹ * (4 : ℝ) ^ (-(n : ℝ) / s)
  have hK_base_pos : 0 < K_base := by
    have hmin : 0 < min η₀ η_f := lt_min hη₀.1 hη_f.1
    have h1 : 0 < (1 + dTilde)⁻¹ := inv_pos.2 (by linarith)
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hmin hη₀.1)
      (Real.rpow_pos_of_pos hc_r_pos τ_η)) (by norm_num))
      (Real.rpow_pos_of_pos hc_r_pos b)) h1) (Real.rpow_pos_of_pos (by norm_num) _)
  let C₂ : ℝ := max c_1 K_base⁻¹
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (inv_pos.2 hK_base_pos) (le_max_right _ _)
  refine ⟨C₂, hC₂_pos, fun {Φ Ω R lam u x₀ z_Φ ρ N α} hΦ hDG hPhiLam hLamDec hu_nn
      hρ h8R hzΩ hint_s hd_le hN hα hmeas => ?_⟩
  have h8ρ_R : dist x₀ z_Φ + 8 * ρ ≤ R :=
    dist_add_le_of_ball_subset_ball (mul_pos (by norm_num) hρ) h8R
  have hρ_lt_R : ρ < R := by linarith [dist_nonneg (x := x₀) (y := z_Φ)]
  have hlam_ρ : 0 < lam ρ := hPhiLam.lam_pos ⟨hρ, hρ_lt_R⟩
  have hlam_ρ_le : lam ρ ≤ 1 := hPhiLam.lam_le_one ⟨hρ, hρ_lt_R⟩
  by_cases hlow : α ^ τ ≤ C₂ * ρ / (N * lam ρ)
  · exact Or.inl hlow
  push Not at hlow
  right
  have hlow_mul : C₂ * ρ < α ^ τ * N * lam ρ := by
    rw [div_lt_iff₀ (mul_pos hN hlam_ρ)] at hlow; linarith
  have h8Ω : ball x₀ (8 * ρ) ⊆ (Ω : Set _) := h8R.trans hzΩ
  have hb2ρ_sub : ball x₀ (2 * ρ) ⊆ (Ω : Set _) :=
    (ball_subset_ball (by linarith)).trans h8Ω
  let ε : ℝ := (1 + dTilde)⁻¹ * (4 : ℝ) ^ (-(n : ℝ) / s) * α ^ (1 / s)
  have hε_pos : 0 < ε := by positivity [hα.1]
  have hατ_le_s : α ^ τ ≤ α ^ (1 / s) :=
    Real.rpow_le_rpow_of_exponent_ge hα.1 hα.2.le (by linarith [hτ_η_pos, hb])
  have hls_36 : (4 : ℝ) ^ (-(n : ℝ) / s) * α ^ (1 / s) * N ≤
      (∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume) ^ (1 / s) /
        (ω * (2 * ρ) ^ n) ^ (1 / s) := by
    have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value u)).measurable
    have hge_m : MeasurableSet {x | N ≤ W1p.value u x} := measurableSet_le measurable_const hm_u
    have hvol_half : volume.real (ball x₀ (ρ / 2)) = ω * (ρ / 2) ^ n := by
      rw [volume_real_ball_eq x₀ (half_pos hρ)]; ring
    have hsub_s : ball x₀ (ρ / 2) ∩ {x | N ≤ W1p.value u x} ⊆ ball x₀ (2 * ρ) :=
      inter_subset_left.trans (ball_subset_ball (by linarith))
    have hint_ae : 0 ≤ᵐ[volume.restrict (ball x₀ (2 * ρ))] fun x => (W1p.value u x) ^ s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hb2ρ_sub hu_nn] with x hx
      exact Real.rpow_nonneg hx s
    have hN_pow : N ^ s * (volume.restrict (ball x₀ (ρ / 2))).real {x | N ≤ W1p.value u x} ≤
        ∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume := by
      have h1 : N ^ s * (volume.restrict (ball x₀ (ρ / 2))).real {x | N ≤ W1p.value u x} =
          ∫ _x in ball x₀ (ρ / 2) ∩ {x | N ≤ W1p.value u x}, N ^ s ∂volume := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_restrict_apply hge_m, inter_comm]
      have h2 : ∫ _x in ball x₀ (ρ / 2) ∩ {x | N ≤ W1p.value u x}, N ^ s ∂volume ≤
          ∫ x in ball x₀ (ρ / 2) ∩ {x | N ≤ W1p.value u x}, (W1p.value u x) ^ s ∂volume := by
        refine integral_mono_ae (integrableOn_const ((measure_mono inter_subset_left).trans_lt
          measure_ball_lt_top).ne) (hint_s.mono_set hsub_s) ?_
        filter_upwards [ae_restrict_mem (measurableSet_ball.inter hge_m)] with x hx
        exact Real.rpow_le_rpow hN.le hx.2 hs.le
      have h3 : ∫ x in ball x₀ (ρ / 2) ∩ {x | N ≤ W1p.value u x}, (W1p.value u x) ^ s ∂volume ≤
          ∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume :=
        setIntegral_mono_set hint_s hint_ae hsub_s.eventuallySubset
      exact h1.trans_le (h2.trans h3)
    have h4 : α * ω * (ρ / 2) ^ n * N ^ s ≤
        ∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume := by
      calc α * ω * (ρ / 2) ^ n * N ^ s
          = N ^ s * (α * volume.real (ball x₀ (ρ / 2))) := by rw [hvol_half]; ring
        _ ≤ N ^ s * (volume.restrict (ball x₀ (ρ / 2))).real {x | N ≤ W1p.value u x} :=
            mul_le_mul_of_nonneg_left hmeas (Real.rpow_nonneg hN.le s)
        _ ≤ _ := hN_pow
    have hdiv_s : (4 : ℝ) ^ (-n : ℝ) * α * N ^ s ≤
        (∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume) / (ω * (2 * ρ) ^ n) := by
      have h4eq : (2 * ρ) ^ n = (4 : ℝ) ^ n * (ρ / 2) ^ n := by
        rw [← mul_pow]; congr 1; ring
      rw [le_div_iff₀ (by positivity)]
      calc (4 : ℝ) ^ (-n : ℝ) * α * N ^ s * (ω * (2 * ρ) ^ n)
          = ((4 : ℝ) ^ (-n : ℝ) * (4 : ℝ) ^ (n : ℝ)) * (α * ω * (ρ / 2) ^ n * N ^ s) := by
            rw [h4eq, Real.rpow_natCast]; ring
        _ = α * ω * (ρ / 2) ^ n * N ^ s := by
            rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := h4
    have hrp := Real.rpow_le_rpow (by positivity [hα.1]) hdiv_s (one_div_nonneg.2 hs.le)
    refine le_trans ?_ (hrp.trans_eq (Real.div_rpow (integral_nonneg_of_ae hint_ae) (by positivity)
      (1 / s)))
    rw [Real.mul_rpow (by positivity [hα.1]) (Real.rpow_nonneg hN.le s),
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) (-n : ℝ)) hα.1.le,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hN.le,
      mul_one_div_cancel hs.ne', Real.rpow_one,
      show (-n : ℝ) * (1 / s) = -(n : ℝ) / s by ring]
  have hm_upper : lam ρ * ε * N ≤ ρ ^ (-(n : ℝ) / s) := by
    have h2 : (∫ x in ball x₀ (2 * ρ), (W1p.value u x) ^ s ∂volume) ^ (1 / s) /
          (ω * (2 * ρ) ^ n) ^ (1 / s) ≤ dTilde * ρ ^ (-(n : ℝ) / s) := by
      have hden : (ω * (2 * ρ) ^ n) ^ (-(1 / s)) =
          (ω * 2 ^ n) ^ (-(1 / s)) * ρ ^ (-(n : ℝ) / s) := by
        rw [mul_pow, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast ρ n, ← Real.rpow_mul hρ.le,
          show (n : ℝ) * -(1 / s) = -(n : ℝ) / s by ring]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      exact (mul_le_mul_of_nonneg_right hd_le (by positivity)).trans_eq (by
        dsimp only [dTilde]; rw [hden]; ring)
    have h3 : (4 : ℝ) ^ (-(n : ℝ) / s) * α ^ (1 / s) * N ≤ dTilde * ρ ^ (-(n : ℝ) / s) :=
      hls_36.trans h2
    calc lam ρ * ε * N
        ≤ 1 * ((1 + dTilde)⁻¹ * ((4 : ℝ) ^ (-(n : ℝ) / s) * α ^ (1 / s) * N)) := by
          dsimp only [ε]; rw [show lam ρ * ((1 + dTilde)⁻¹ * (4 : ℝ) ^ (-(n : ℝ) / s) *
            α ^ (1 / s)) * N = lam ρ * ((1 + dTilde)⁻¹ * ((4 : ℝ) ^ (-(n : ℝ) / s) *
            α ^ (1 / s) * N)) by ring]
          exact mul_le_mul_of_nonneg_right hlam_ρ_le (by positivity [hα.1])
      _ ≤ (1 + dTilde)⁻¹ * (dTilde * ρ ^ (-(n : ℝ) / s)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (dTilde / (1 + dTilde)) * ρ ^ (-(n : ℝ) / s) := by ring
      _ ≤ 1 * ρ ^ (-(n : ℝ) / s) := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2
          (by linarith)) (Real.rpow_nonneg hρ.le _)
      _ = _ := one_mul _
  have hm_lower : ρ ≤ lam ρ * ε * N := by
    have hc1_le : (1 + dTilde) * (4 : ℝ) ^ ((n : ℝ) / s) ≤ C₂ := le_max_left _ _
    have hc1_mul : (1 + dTilde) * (4 : ℝ) ^ ((n : ℝ) / s) * ρ ≤ α ^ (1 / s) * N * lam ρ :=
      ((mul_le_mul_of_nonneg_right hc1_le hρ.le).trans hlow_mul.le).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hατ_le_s hN.le) hlam_ρ.le)
    rw [show lam ρ * ε * N = (α ^ (1 / s) * N * lam ρ) *
        ((1 + dTilde) * (4 : ℝ) ^ ((n : ℝ) / s))⁻¹ by
      dsimp only [ε]
      rw [show (-(n : ℝ) / s) = -((n : ℝ) / s) by ring, Real.rpow_neg (by norm_num), mul_inv]
      ring]
    exact (le_mul_inv_iff₀ (by positivity)).2 (by linarith [hc1_mul])
  obtain ⟨xBar, hxBar_dist, hBBar_dens⟩ := lem3_1_dense_subball hp hs hΦ hDG hPhiLam hu_nn hρ
    h8R hzΩ hρ_lt_R hlam_ρ hlam_ρ_le hN hα hmeas hδ₀_pos hcube hm_cov_pos h16sqrt_lt rfl
    hc_n_pos hc_n_le rfl rfl hK_lc_pos rfl hc_r_lt hdTilde_nn rfl hε_pos hm_lower hm_upper
  let rBar : ℝ := c_r * α ^ 2 * ρ
  have hrBar_pos : 0 < rBar := by positivity [hα.1]
  have hrBar_lt : rBar < ρ / 64 := by
    have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα.1.le hα.2.le
    calc rBar = c_r * α ^ 2 * ρ := rfl
      _ ≤ c_r * 1 * ρ := by gcongr
      _ < (1 / 64) * ρ := by rw [mul_one]; exact mul_lt_mul_of_pos_right hc_r_lt hρ
      _ = ρ / 64 := by ring
  have hK_le : 1 ≤ K_base * C₂ :=
    calc (1 : ℝ) = K_base * K_base⁻¹ := (mul_inv_cancel₀ hK_base_pos.ne').symm
      _ ≤ K_base * C₂ := mul_le_mul_of_nonneg_left (le_max_right _ _) hK_base_pos.le
  exact lem3_1_expand hs hΦ hDG hPhiLam hLamDec hu_nn hρ h8R hzΩ hρ_lt_R hlam_ρ hN hα
    hη₀ hη_f hlem23_dbl hlem23_fin hc_r_pos hτ_η_pos rfl rfl hK_base_pos rfl hC₂_pos hK_le
    hlow_mul hε_pos rfl hm_upper rfl hxBar_dist rfl hrBar_pos hrBar_lt hBBar_dens

end Papers.arxiv_2304_04499
