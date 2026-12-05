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
import PaperLib.Analysis.PDE.DeGiorgiClassExt
import Papers.arxiv_2304_04499.LocalClustering

/-! # Section 2.2–2.3: Local Energy Estimates and Expansion of Positivity

Formalizes Sections 2.2 and 2.3 of Savchenko–Skrypnik–Yevgenieva (`arXiv:2304.04499`):
- `lem2_2_part1_cleared`, `lem2_2_part1`, `lem2_2_part2`: cleared, guarded, and `(Φ_λ)`-controlled
  `L^p` energy estimates (Lemma 2.2).
- `lem2_3`: expansion of positivity on balls (Lemma 2.3), via
  `PDE.exists_deGiorgi_expansion_of_positivity_ball`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04499

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Topology

/-! ## Section 2.2: Local Energy Estimates (Lemma 2.2) -/

private lemma integrableOn_grad_rpow_of_pos_phiInf {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p qΦ c qDG : ℝ} {u : W1p volume Ω 1} {xBar : EuclideanSpace ℝ (Fin n)} {r m σ : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hr : 0 < r) (hb8 : ball xBar (8 * r) ⊆ (Ω : Set _)) (hm : 0 < m) (hσ : σ ∈ Ioo 0 1)
    (hsup : BddAbove ((fun x => Φ x (m / r)) '' ball xBar r))
    (hinf_pos : 0 < phiInf Φ (ball xBar r) (m / r)) :
    IntegrableOn (fun x => ‖W1p.gradient u x‖ ^ p)
      (ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m}) volume := by
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hlt_m : MeasurableSet {x | W1p.value u x < m} := measurableSet_lt hm_u measurable_const
  have hbr_sub : ball xBar r ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans hb8
  have hbrσ_sub : ball xBar (r * (1 - σ)) ⊆ ball xBar r :=
    ball_subset_ball (mul_le_of_le_one_right hr.le (by linarith [hσ.1]))
  have hmr : 0 < m / r := div_pos hm hr
  have hint_Φ : IntegrableOn (fun x => Φ x ‖W1p.gradient u x‖)
      (ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m}) volume :=
    ((memW1Phi_iff _ _ _).mp hDG.memW1Phi).mono_set
      (inter_subset_left.trans (hbrσ_sub.trans hbr_sub))
  have hint_const : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin n) => phiSup Φ (ball xBar r) (m / r))
      (ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m}) volume :=
    integrableOn_const ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hint_rhs : IntegrableOn (fun x =>
      (phiInf Φ (ball xBar r) (m / r))⁻¹ * (m / r) ^ p *
        (phiSup Φ (ball xBar r) (m / r) + Φ x ‖W1p.gradient u x‖))
      (ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m}) volume :=
    (hint_const.add hint_Φ).const_mul _
  have hgrad_aes : AEStronglyMeasurable (fun x => ‖W1p.gradient u x‖ ^ p)
      (volume.restrict (ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m})) :=
    (((Lp.stronglyMeasurable (W1p.gradient u)).measurable.norm.pow_const p).aestronglyMeasurable
      ).mono_measure
      (Measure.restrict_mono (inter_subset_left.trans (hbrσ_sub.trans hbr_sub)) le_rfl)
  refine hint_rhs.mono' hgrad_aes ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x ⟨hxb, _⟩
  have hx_sub := hbrσ_sub hxb
  have hbd_below : BddBelow ((fun x => Φ x (m / r)) '' ball xBar r) :=
    ⟨0, fun _ ⟨y, hy, hfy⟩ => hfy ▸ hΦ.nonneg y (hbr_sub hy) _ hmr.le⟩
  have hyoung := hΦ.young_orlicz (hbr_sub hx_sub) hmr (norm_nonneg (W1p.gradient u x))
  have hmul : (m / r) ^ p * ((m / r) ^ (-p) * Φ x (m / r) * ‖W1p.gradient u x‖ ^ p) ≤
      (m / r) ^ p * (Φ x (m / r) + Φ x ‖W1p.gradient u x‖) :=
    mul_le_mul_of_nonneg_left hyoung (Real.rpow_nonneg hmr.le p)
  rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hmr, add_neg_cancel, Real.rpow_zero,
    one_mul] at hmul
  have hleft : phiInf Φ (ball xBar r) (m / r) * ‖W1p.gradient u x‖ ^ p ≤
      (m / r) ^ p * (phiSup Φ (ball xBar r) (m / r) + Φ x ‖W1p.gradient u x‖) :=
    (mul_le_mul_of_nonneg_right (phiInf_le hbd_below hx_sub) (by positivity)).trans
      (hmul.trans (mul_le_mul_of_nonneg_left
        (add_le_add (le_phiSup hsup hx_sub) le_rfl) (Real.rpow_nonneg hmr.le p)))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p), mul_assoc]
  exact (le_inv_mul_iff₀ hinf_pos).mpr hleft

private lemma memLp_indicator_of_pos_phiInf {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p qΦ c qDG : ℝ} {u : W1p volume Ω 1} {xBar : EuclideanSpace ℝ (Fin n)} {r m σ : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hr : 0 < r) (hb8 : ball xBar (8 * r) ⊆ (Ω : Set _)) (hm : 0 < m) (hσ : σ ∈ Ioo 0 1)
    (hsup : BddAbove ((fun x => Φ x (m / r)) '' ball xBar r))
    (hinf_pos : 0 < phiInf Φ (ball xBar r) (m / r)) :
    MemLp (fun x => {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
      (ENNReal.ofReal p) (volume.restrict (ball xBar (r * (1 - σ)))) := by
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hlt_m : MeasurableSet {x | W1p.value u x < m} := measurableSet_lt hm_u measurable_const
  have hbr_sub : ball xBar (r * (1 - σ)) ⊆ (Ω : Set _) :=
    ((ball_subset_ball (mul_le_of_le_one_right hr.le (by linarith [hσ.1]))).trans
      (ball_subset_ball (by linarith))).trans hb8
  have haes : AEStronglyMeasurable
      (fun x => {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
      (volume.restrict (ball xBar (r * (1 - σ)))) :=
    ((Lp.aestronglyMeasurable (W1p.gradient u)).indicator hlt_m).mono_measure
      (Measure.restrict_mono hbr_sub le_rfl)
  rw [← integrable_norm_rpow_iff haes (ENNReal.ofReal_pos.mpr hΦ.hp_pos).ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hΦ.hp_pos.le]
  have hint_set := integrableOn_grad_rpow_of_pos_phiInf hΦ hDG hr hb8 hm hσ hsup hinf_pos
  have heq : (fun x => ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p) =
      {x | W1p.value u x < m}.indicator (fun x => ‖W1p.gradient u x‖ ^ p) := by
    ext x
    by_cases hx : W1p.value u x < m
    · simp [hx]
    · simp [hx, Real.zero_rpow hΦ.hp_pos.ne']
  rw [heq, integrable_indicator_iff hlt_m, IntegrableOn, Measure.restrict_restrict hlt_m,
    inter_comm]
  exact hint_set

private lemma energy_cleared_of_ball_eight {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p qΦ c qDG : ℝ} {u : W1p volume Ω 1} {xBar : EuclideanSpace ℝ (Fin n)} {r m σ : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hr : 0 < r) (hb8 : ball xBar (8 * r) ⊆ (Ω : Set _)) (hm : 0 < m) (hσ : σ ∈ Ioo 0 1)
    (hsup : BddAbove ((fun x => Φ x (m / r)) '' ball xBar r)) :
    phiInf Φ (ball xBar r) (m / r) *
        ∫ x in ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m}, ‖W1p.gradient u x‖ ^ p ∂volume ≤
      (1 + c) * σ ^ (-qDG) * phiSup Φ (ball xBar r) (m / r) * (m / r) ^ p *
        (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} := by
  have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (Lp.stronglyMeasurable (W1p.value u)).measurable
  have hlt_m : MeasurableSet {x | W1p.value u x < m} := measurableSet_lt hm_u measurable_const
  have hbr_sub : ball xBar r ⊆ (Ω : Set _) := (ball_subset_ball (by linarith)).trans hb8
  have hbrσ_sub : ball xBar (r * (1 - σ)) ⊆ ball xBar r :=
    ball_subset_ball (mul_le_of_le_one_right hr.le (by linarith [hσ.1]))
  have hinf_nn : 0 ≤ phiInf Φ (ball xBar r) (m / r) :=
    phiInf_nonneg fun x hx => hΦ.nonneg x (hbr_sub hx) _ (div_nonneg hm.le hr.le)
  have hsup_nn : 0 ≤ phiSup Φ (ball xBar r) (m / r) :=
    phiSup_nonneg fun x hx => hΦ.nonneg x (hbr_sub hx) _ (div_nonneg hm.le hr.le)
  have hrhs_nn : 0 ≤ (1 + c) * σ ^ (-qDG) * phiSup Φ (ball xBar r) (m / r) * (m / r) ^ p *
      (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} := by
    have hc := hDG.hc; have hσp := Real.rpow_nonneg hσ.1.le (-qDG)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hσp) hsup_nn)
      (Real.rpow_nonneg (div_nonneg hm.le hr.le) p)) measureReal_nonneg
  rcases eq_or_lt_of_le hinf_nn with hinf0 | hinf_pos
  · rw [← hinf0, zero_mul]; exact hrhs_nn
  have hmr : 0 < m / r := div_pos hm hr
  let S := ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m}
  have hint_grad_p := integrableOn_grad_rpow_of_pos_phiInf hΦ hDG hr hb8 hm hσ hsup hinf_pos
  have hint_Φ : IntegrableOn (fun x => Φ x ‖W1p.gradient u x‖) S volume :=
    ((memW1Phi_iff _ _ _).mp hDG.memW1Phi).mono_set
      (inter_subset_left.trans (hbrσ_sub.trans hbr_sub))
  have hint_const : IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin n) => phiSup Φ (ball xBar r) (m / r)) S volume :=
    integrableOn_const ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have h1 : phiInf Φ (ball xBar r) (m / r) * ∫ x in S, ‖W1p.gradient u x‖ ^ p ∂volume ≤
      (m / r) ^ p * (phiSup Φ (ball xBar r) (m / r) *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} +
        ∫ x in S, Φ x ‖W1p.gradient u x‖ ∂volume) := by
    rw [← integral_const_mul]
    have hpt : ∀ᵐ x ∂volume.restrict S,
        phiInf Φ (ball xBar r) (m / r) * ‖W1p.gradient u x‖ ^ p ≤
          (m / r) ^ p * (phiSup Φ (ball xBar r) (m / r) + Φ x ‖W1p.gradient u x‖) := by
      filter_upwards [ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x ⟨hxb, _⟩
      have hx_sub := hbrσ_sub hxb
      have hbd_below : BddBelow ((fun x => Φ x (m / r)) '' ball xBar r) :=
        ⟨0, fun _ ⟨y, hy, hfy⟩ => hfy ▸ hΦ.nonneg y (hbr_sub hy) _ hmr.le⟩
      have hyoung := hΦ.young_orlicz (hbr_sub hx_sub) hmr (norm_nonneg (W1p.gradient u x))
      have hmul : Φ x (m / r) * ‖W1p.gradient u x‖ ^ p ≤
          (m / r) ^ p * (Φ x (m / r) + Φ x ‖W1p.gradient u x‖) := by
        have := mul_le_mul_of_nonneg_left hyoung (Real.rpow_nonneg hmr.le p)
        rwa [← mul_assoc, ← mul_assoc, ← Real.rpow_add hmr, add_neg_cancel, Real.rpow_zero,
          one_mul] at this
      exact (mul_le_mul_of_nonneg_right (phiInf_le hbd_below hx_sub) (by positivity)).trans
        (hmul.trans (mul_le_mul_of_nonneg_left
          (add_le_add (le_phiSup hsup hx_sub) le_rfl) (Real.rpow_nonneg hmr.le p)))
    refine (integral_mono_ae (hint_grad_p.const_mul _) ((hint_const.add hint_Φ).const_mul _)
      hpt).trans ?_
    dsimp only [S, Pi.add_apply] at hint_const hint_Φ ⊢
    rw [integral_const_mul, integral_add hint_const hint_Φ, setIntegral_const, smul_eq_mul,
      mul_comm _ (phiSup Φ (ball xBar r) (m / r))]
    have hvol_le :
        volume.real S ≤ (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} := by
      have : IsFiniteMeasure (volume.restrict (ball xBar r)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      rw [measureReal_restrict_apply hlt_m, inter_comm]
      exact measureReal_mono (inter_subset_inter_left _ hbrσ_sub)
        ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hvol_le hsup_nn) le_rfl) (Real.rpow_nonneg hmr.le p)
  have h2 : ∫ x in S, Φ x ‖W1p.gradient u x‖ ∂volume ≤
      (c / σ ^ qDG) * (phiSup Φ (ball xBar r) (m / r) *
        (volume.restrict (ball xBar r)).real {x | W1p.value u x < m}) := by
    have henergy := hDG.energy_le hr hb8 m hσ
    have haes_g : AEStronglyMeasurable (fun x => max (m - W1p.value u x) 0 / r)
        (volume.restrict (Ω : Set _)) :=
      (((hm_u.const_sub m).max measurable_const).div_const r).aestronglyMeasurable
    have hcomp_aes : AEStronglyMeasurable (fun x => Φ x (max (m - W1p.value u x) 0 / r))
        (volume.restrict (ball xBar r ∩ {x | W1p.value u x < m})) :=
      (hΦ.aestronglyMeasurable_comp haes_g
        (.of_forall fun _ => div_nonneg (le_max_right _ _) hr.le)).mono_measure
        (Measure.restrict_mono (inter_subset_left.trans hbr_sub) le_rfl)
    have hbd_ae : ∀ᵐ x ∂volume.restrict (ball xBar r ∩ {x | W1p.value u x < m}),
        ‖Φ x (max (m - W1p.value u x) 0 / r)‖ ≤ phiSup Φ (ball xBar r) (m / r) := by
      have hu_res := ae_restrict_of_ae_restrict_of_subset
        (s := ball xBar r ∩ {x | W1p.value u x < m}) (inter_subset_left.trans hbr_sub) hu_nn
      filter_upwards [hu_res, ae_restrict_mem (measurableSet_ball.inter hlt_m)] with x hxu ⟨hxb, _⟩
      have harg_nn : 0 ≤ max (m - W1p.value u x) 0 / r := div_nonneg (le_max_right _ _) hr.le
      have harg_le : max (m - W1p.value u x) 0 / r ≤ m / r :=
        div_le_div_of_nonneg_right (max_le (by linarith) hm.le) hr.le
      rw [Real.norm_of_nonneg (hΦ.nonneg x (hbr_sub hxb) _ harg_nn)]
      exact (hΦ.mono x (hbr_sub hxb) harg_nn hmr.le harg_le).trans (le_phiSup hsup hxb)
    have hint_rhs : IntegrableOn (fun x => Φ x (max (m - W1p.value u x) 0 / r))
        (ball xBar r ∩ {x | W1p.value u x < m}) volume :=
      IntegrableOn.of_bound ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)
        hcomp_aes _ hbd_ae
    have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) => phiSup Φ (ball xBar r) (m / r))
        (ball xBar r ∩ {x | W1p.value u x < m}) volume :=
      integrableOn_const ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
    have hpt_rhs : ∀ᵐ x ∂volume.restrict (ball xBar r ∩ {x | W1p.value u x < m}),
        Φ x (max (m - W1p.value u x) 0 / r) ≤ phiSup Φ (ball xBar r) (m / r) :=
      hbd_ae.mono fun x hx => (le_abs_self _).trans hx
    have hint_le : ∫ x in ball xBar r ∩ {x | W1p.value u x < m},
        Φ x (max (m - W1p.value u x) 0 / r) ∂volume ≤
        phiSup Φ (ball xBar r) (m / r) *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} := by
      refine (integral_mono_ae hint_rhs hint_c hpt_rhs).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_restrict_apply hlt_m, inter_comm]
    exact henergy.trans (mul_le_mul_of_nonneg_left hint_le
      (div_nonneg hDG.hc.le (Real.rpow_nonneg hσ.1.le _)))
  have h1_le_σ : 1 ≤ σ ^ (-qDG) := by
    rw [Real.rpow_neg hσ.1.le, one_le_inv₀ (Real.rpow_pos_of_pos hσ.1 qDG)]
    exact Real.rpow_le_one hσ.1.le hσ.2.le (by linarith [hDG.one_lt_q])
  have hcoeff : 1 + c / σ ^ qDG ≤ (1 + c) * σ ^ (-qDG) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hσ.1.le, add_mul, one_mul]
    exact add_le_add h1_le_σ le_rfl
  refine h1.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl h2)
    (Real.rpow_nonneg hmr.le p)).trans ?_)
  calc (m / r) ^ p * (phiSup Φ (ball xBar r) (m / r) *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} +
          (c / σ ^ qDG) * (phiSup Φ (ball xBar r) (m / r) *
            (volume.restrict (ball xBar r)).real {x | W1p.value u x < m}))
      = (1 + c / σ ^ qDG) * phiSup Φ (ball xBar r) (m / r) * (m / r) ^ p *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} := by ring
    _ ≤ (1 + c) * σ ^ (-qDG) * phiSup Φ (ball xBar r) (m / r) * (m / r) ^ p *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} := by
        gcongr

/-- **Lemma 2.2, part 1 (cleared denominator)**: under `(Φ)`, `u ∈ DG^-_Φ(Ω)`, `u ≥ 0`, and upper
boundedness of `Φ(·, λ(r)k/r)` on `B_r(\bar x)`, the cleared-denominator `L^p` energy bound holds
without assuming `0 < Φ^-`. -/
theorem lem2_2_part1_cleared {n : ℕ} [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p qΦ c qDG : ℝ} {u : W1p volume Ω 1} {xBar ρCenter : EuclideanSpace ℝ (Fin n)}
    {r ρ k σ : ℝ} {lam : ℝ → ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hr : 0 < r) (hsub : ball xBar r ⊆ ball ρCenter ρ) (hΩ : ball ρCenter (8 * ρ) ⊆ (Ω : Set _))
    (hlam : 0 < lam r) (hk : 0 < k) (hσ : σ ∈ Ioo 0 1)
    (hsup : BddAbove ((fun x => Φ x (lam r * k / r)) '' ball xBar r)) :
    phiInf Φ (ball xBar r) (lam r * k / r) *
        ∫ x in ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < lam r * k},
          ‖W1p.gradient u x‖ ^ p ∂volume ≤
      (1 + c) * σ ^ (-qDG) * phiSup Φ (ball xBar r) (lam r * k / r) * (lam r * k / r) ^ p *
        (volume.restrict (ball xBar r)).real {x | W1p.value u x < lam r * k} :=
  energy_cleared_of_ball_eight hΦ hDG hu_nn hr
    (ball_eight_subset_of_subset_ball_eight hr hsub hΩ) (mul_pos hlam hk) hσ hsup

/-- **Lemma 2.2, part 1 (guarded `(2.3)`)**: when `0 < Φ^-_{B_r(\bar x)}(λ(r)k/r)` and
`Φ^+_{B_r(\bar x)}(λ(r)k/r) < ∞`, `∇(u - λ(r)k)_- ∈ L^p(B_{r(1-σ)}(\bar x))` and `(2.3)` holds
with constant `1 + c`. -/
theorem lem2_2_part1 {n : ℕ} [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p qΦ c qDG : ℝ} {u : W1p volume Ω 1} {xBar ρCenter : EuclideanSpace ℝ (Fin n)}
    {r ρ k σ : ℝ} {lam : ℝ → ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hr : 0 < r) (hsub : ball xBar r ⊆ ball ρCenter ρ) (hΩ : ball ρCenter (8 * ρ) ⊆ (Ω : Set _))
    (hlam : 0 < lam r) (hk : 0 < k) (hσ : σ ∈ Ioo 0 1)
    (hsup : BddAbove ((fun x => Φ x (lam r * k / r)) '' ball xBar r))
    (hinf_pos : 0 < phiInf Φ (ball xBar r) (lam r * k / r)) :
    MemLp (fun x => {x | W1p.value u x < lam r * k}.indicator (W1p.gradient u) x)
        (ENNReal.ofReal p) (volume.restrict (ball xBar (r * (1 - σ)))) ∧
      ∫ x in ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < lam r * k},
          ‖W1p.gradient u x‖ ^ p ∂volume ≤
        (1 + c) * σ ^ (-qDG) *
          (phiSup Φ (ball xBar r) (lam r * k / r) / phiInf Φ (ball xBar r) (lam r * k / r)) *
          (lam r * k / r) ^ p *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < lam r * k} := by
  have hb8 := ball_eight_subset_of_subset_ball_eight hr hsub hΩ
  refine ⟨memLp_indicator_of_pos_phiInf hΦ hDG hr hb8 (mul_pos hlam hk) hσ hsup hinf_pos, ?_⟩
  have hcl := energy_cleared_of_ball_eight hΦ hDG hu_nn hr hb8 (mul_pos hlam hk) hσ hsup
  rw [mul_comm (phiInf _ _ _)] at hcl
  refine (le_div_iff₀ hinf_pos).mpr hcl |>.trans_eq ?_
  ring

private lemma energy_hasPhiLambda_of_ball_eight {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p qΦ c qDG s R A : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
    {xBar z : EuclideanSpace ℝ (Fin n)} {r m σ : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hPhiLam : HasPhiLambda Φ Ω s R lam A)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hr0 : 0 < r) (hrR : r < R) (hb8 : ball xBar (8 * r) ⊆ (Ω : Set _))
    (hyz : ball xBar r ⊆ ball z R) (hzΩ : ball z R ⊆ (Ω : Set _))
    (hlo : r ≤ m) (hhi : m ≤ r ^ (-(n : ℝ) / s)) (hσ : σ ∈ Ioo 0 1) :
    MemLp (fun x => {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
        (ENNReal.ofReal p) (volume.restrict (ball xBar (r * (1 - σ)))) ∧
      ∫ x in ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m},
          ‖W1p.gradient u x‖ ^ p ∂volume ≤
        A * (1 + c) * σ ^ (-qDG) * (m / r) ^ p *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} := by
  have hm : 0 < m := hr0.trans_le hlo
  have hlam := hPhiLam.lam_pos ⟨hr0, hrR⟩
  let v := r ^ ((n : ℝ) / s) * m / lam r
  have hmv : lam r * v = r ^ ((n : ℝ) / s) * m := by
    dsimp only [v]; field_simp [hlam.ne']
  have hlo' : r ^ (1 + (n : ℝ) / s) ≤ lam r * v := by
    rw [hmv, Real.rpow_add hr0, Real.rpow_one, mul_comm r]
    exact mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg hr0.le _)
  have hhi' : lam r * v ≤ 1 := by
    rw [hmv]
    rw [show -(n : ℝ) / s = -((n : ℝ) / s) by ring] at hhi
    calc r ^ ((n : ℝ) / s) * m
        ≤ r ^ ((n : ℝ) / s) * r ^ (-((n : ℝ) / s)) :=
          mul_le_mul_of_nonneg_left hhi (Real.rpow_nonneg hr0.le _)
      _ = 1 := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  have hdiv_eq : lam r * v / r ^ (1 + (n : ℝ) / s) = m / r := by
    rw [hmv, Real.rpow_add hr0, Real.rpow_one]
    field_simp [hr0.ne', (Real.rpow_pos_of_pos hr0 ((n : ℝ) / s)).ne']
  have hsup := hPhiLam.bddAbove_ball hr0 hrR hyz hzΩ hlo' hhi'
  have hinf := hPhiLam.pos_phiInf_ball hΦ hr0 hrR hyz hzΩ hlo' hhi'
  have hsup_le := hPhiLam.phiSup_le_mul_phiInf hr0 hrR hyz hzΩ hlo' hhi'
  rw [hdiv_eq] at hsup hinf hsup_le
  refine ⟨memLp_indicator_of_pos_phiInf hΦ hDG hr0 hb8 hm hσ hsup hinf, ?_⟩
  have hcl := energy_cleared_of_ball_eight hΦ hDG hu_nn hr0 hb8 hm hσ hsup
  have h1 : phiInf Φ (ball xBar r) (m / r) *
      ∫ x in ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < m},
        ‖W1p.gradient u x‖ ^ p ∂volume ≤
      phiInf Φ (ball xBar r) (m / r) * (A * (1 + c) * σ ^ (-qDG) * (m / r) ^ p *
        (volume.restrict (ball xBar r)).real {x | W1p.value u x < m}) := by
    refine hcl.trans ?_
    calc (1 + c) * σ ^ (-qDG) * phiSup Φ (ball xBar r) (m / r) * (m / r) ^ p *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < m}
        ≤ (1 + c) * σ ^ (-qDG) * (A * phiInf Φ (ball xBar r) (m / r)) * (m / r) ^ p *
            (volume.restrict (ball xBar r)).real {x | W1p.value u x < m} := by
          gcongr
          exact mul_nonneg (by linarith [hDG.hc]) (Real.rpow_nonneg hσ.1.le _)
      _ = phiInf Φ (ball xBar r) (m / r) * (A * (1 + c) * σ ^ (-qDG) * (m / r) ^ p *
            (volume.restrict (ball xBar r)).real {x | W1p.value u x < m}) := by ring
  exact le_of_mul_le_mul_left h1 hinf

/-- **Lemma 2.2, part 2 (`(2.5)`)**: under `(Φ)` and `(Φ_λ)`, when `r ≤ λ(r)k ≤ r^{-n/s}` and
`B_r(\bar x) ⊂ B_R(z) ⊂ Ω`, `(2.5)` holds with `Γ = A (1 + c)` and
`1_{u < λ(r)k} ∇u ∈ L^p(B_{r(1-σ)}(\bar x))`. -/
theorem lem2_2_part2 {n : ℕ} [NeZero n]
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p qΦ c qDG s R A : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
    {xBar ρCenter z : EuclideanSpace ℝ (Fin n)} {r ρ k σ : ℝ}
    (hΦ : IsGenOrliczGrowth Φ Ω p qΦ) (hDG : IsDeGiorgiMinus Φ Ω c qDG u)
    (hPhiLam : HasPhiLambda Φ Ω s R lam A)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x)
    (hr0 : 0 < r) (hrR : r < R) (hsub : ball xBar r ⊆ ball ρCenter ρ)
    (hΩ : ball ρCenter (8 * ρ) ⊆ (Ω : Set _))
    (hyz : ball xBar r ⊆ ball z R) (hzΩ : ball z R ⊆ (Ω : Set _))
    (hlo : r ≤ lam r * k) (hhi : lam r * k ≤ r ^ (-(n : ℝ) / s))
    (hσ : σ ∈ Ioo 0 1) :
    MemLp (fun x => {x | W1p.value u x < lam r * k}.indicator (W1p.gradient u) x)
        (ENNReal.ofReal p) (volume.restrict (ball xBar (r * (1 - σ)))) ∧
      ∫ x in ball xBar (r * (1 - σ)) ∩ {x | W1p.value u x < lam r * k},
          ‖W1p.gradient u x‖ ^ p ∂volume ≤
        A * (1 + c) * σ ^ (-qDG) * (lam r * k / r) ^ p *
          (volume.restrict (ball xBar r)).real {x | W1p.value u x < lam r * k} :=
  energy_hasPhiLambda_of_ball_eight hΦ hDG hPhiLam hu_nn hr0 hrR
    (ball_eight_subset_of_subset_ball_eight hr0 hsub hΩ) hyz hzΩ hlo hhi hσ

/-! ## Section 2.3: Expansion of Positivity (Lemma 2.3) -/

/-- **Lemma 2.3 (expansion of positivity)**: if `u ∈ DG^-_Φ(Ω)` satisfies `(Φ)`, `(Φ_λ)`,
`λ(r) k ≤ r^{-n/s}`, and `|{u ≥ λ(r) k} ∩ B_{r/2}(\bar x)| ≥ α₀ |B_{r/2}(\bar x)|`, then for a
constant `η₀ ∈ (0, 1)` depending only on `n, p, qDG, A, c, α₀`, either `λ(r) k ≤ r / η₀` or
`u ≥ η₀ λ(r) k` a.e. on `B_r(\bar x)`. -/
theorem lem2_3 {n : ℕ} [NeZero n] {p qΦ qDG s A c α₀ : ℝ}
    (hα₀ : α₀ ∈ Ioo (0 : ℝ) 1) (hp : 1 < p) (hqDG : 1 < qDG) (hA : 0 < A) (hc : 0 < c) :
    ∃ η₀ ∈ Ioo (0 : ℝ) 1,
      ∀ {Φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
        {R : ℝ} {lam : ℝ → ℝ} {u : W1p volume Ω 1}
        {xBar ρCenter z : EuclideanSpace ℝ (Fin n)} {r ρ k : ℝ},
        IsGenOrliczGrowth Φ Ω p qΦ →
        IsDeGiorgiMinus Φ Ω c qDG u →
        HasPhiLambda Φ Ω s R lam A →
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value u x) →
        0 < r → ball xBar r ⊆ ball ρCenter ρ → ball ρCenter (8 * ρ) ⊆ (Ω : Set _) →
        ball xBar (3 * r / 2) ⊆ ball z R → ball z R ⊆ (Ω : Set _) →
        0 < k → lam r * k ≤ r ^ (-(n : ℝ) / s) →
        α₀ * volume.real (ball xBar (r / 2)) ≤
          (volume.restrict (ball xBar (r / 2))).real {x | lam r * k ≤ W1p.value u x} →
        lam r * k ≤ r / η₀ ∨
          ∀ᵐ x ∂volume.restrict (ball xBar r), η₀ * (lam r * k) ≤ W1p.value u x := by
  obtain ⟨η₀, hη₀, hexp⟩ := PDE.exists_deGiorgi_expansion_of_positivity_ball (n := n) hp
    (by linarith : 0 ≤ qDG) (Γ := A * (1 + c)) (by positivity) hα₀
  refine ⟨η₀, hη₀, fun {Φ Ω R lam u xBar ρCenter z r ρ k} hΦ hDG hPhiLam hu_nn hr
      hsub_ρ hΩ hsub_R hzΩ _hk hhi halpha => ?_⟩
  by_cases hlow : lam r * k ≤ r / η₀
  · exact Or.inl hlow
  push Not at hlow
  right
  let m₀ := lam r * k
  have hm₀ : 0 < m₀ := (div_pos hr hη₀.1).trans hlow
  have hm₀_lo : r < η₀ * m₀ := (div_lt_iff₀' hη₀.1).mp hlow
  have hrR : 3 * r / 2 ≤ R :=
    (le_add_of_nonneg_left (dist_nonneg : 0 ≤ dist xBar z)).trans
      (dist_add_le_of_ball_subset_ball (by positivity) hsub_R)
  have hb8_xBar : ball xBar (8 * r) ⊆ (Ω : Set _) :=
    ball_eight_subset_of_subset_ball_eight hr hsub_ρ hΩ
  have h32_Ω : ball xBar (3 * r / 2) ⊆ (Ω : Set _) :=
    (ball_subset_ball (by linarith)).trans hb8_xBar
  have hstep : ∀ {y : EuclideanSpace ℝ (Fin n)} {s' m σ : ℝ},
      s' ∈ Icc (r / 8) r → m ∈ Icc (η₀ * m₀) m₀ → σ ∈ Ioo 0 1 →
      ball y (8 * s') ⊆ (Ω : Set _) → ball y s' ⊆ ball z R →
      MemLp (fun x => {x | W1p.value u x < m}.indicator (W1p.gradient u) x)
          (ENNReal.ofReal p) (volume.restrict (ball y (s' * (1 - σ)))) ∧
        ∫ x in ball y (s' * (1 - σ)),
          ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p ∂volume ≤
          A * (1 + c) * σ ^ (-qDG) * (m / s') ^ p *
            (volume.restrict (ball y s')).real {x | W1p.value u x < m} := by
    intro y s' m σ hs' hm hσ hy8 hyR
    have hs'_pos : 0 < s' := lt_of_lt_of_le (by linarith) hs'.1
    have hs'_R : s' < R := hs'.2.trans_lt (by linarith)
    have hsm_lo : s' ≤ m := (hs'.2.trans hm₀_lo.le).trans hm.1
    have hsm_hi : m ≤ s' ^ (-(n : ℝ) / s) := by
      refine hm.2.trans (hhi.trans ?_)
      rw [show -(n : ℝ) / s = -((n : ℝ) / s) by ring]
      exact Real.rpow_le_rpow_of_nonpos hs'_pos hs'.2 (neg_nonpos.mpr
        (div_nonneg (Nat.cast_nonneg n) hPhiLam.hs.le))
    obtain ⟨hmem, hint⟩ := energy_hasPhiLambda_of_ball_eight hΦ hDG hPhiLam hu_nn hs'_pos hs'_R
      hy8 hyR hzΩ hsm_lo hsm_hi hσ
    refine ⟨hmem, ?_⟩
    have hm_u : Measurable (W1p.value u : EuclideanSpace ℝ (Fin n) → ℝ) :=
      (Lp.stronglyMeasurable (W1p.value u)).measurable
    have hlt_m : MeasurableSet {x | W1p.value u x < m} := measurableSet_lt hm_u measurable_const
    have heq : ∫ x in ball y (s' * (1 - σ)),
        ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p ∂volume =
        ∫ x in ball y (s' * (1 - σ)) ∩ {x | W1p.value u x < m},
          ‖W1p.gradient u x‖ ^ p ∂volume := by
      have hfn : (fun x => ‖{x | W1p.value u x < m}.indicator (W1p.gradient u) x‖ ^ p) =
          {x | W1p.value u x < m}.indicator (fun x => ‖W1p.gradient u x‖ ^ p) := by
        ext x
        by_cases hx : W1p.value u x < m
        · simp [hx]
        · simp [hx, Real.zero_rpow hΦ.hp_pos.ne']
      rw [hfn, integral_indicator hlt_m, Measure.restrict_restrict hlt_m, inter_comm]
    exact heq ▸ hint
  refine hexp hr h32_Ω hm₀ u ?_ ?_ ?_ ?_ halpha
  · intro m hm
    rw [show r / 2 = r * (1 - 1 / 2) by ring]
    exact (hstep ⟨by linarith, le_rfl⟩ hm ⟨by norm_num, by norm_num⟩ hb8_xBar
      ((ball_subset_ball (by linarith)).trans hsub_R)).1
  · intro s' hs' m hm σ hσ
    exact (hstep ⟨by linarith [hs'.1], hs'.2⟩ hm hσ
      ((ball_subset_ball (by linarith [hs'.2])).trans hb8_xBar)
      ((ball_subset_ball (by linarith [hs'.2])).trans hsub_R)).2
  · intro y hy m hm
    rw [show r / 4 = (r / 2) * (1 - 1 / 2) by ring]
    have hy8 : ball y (8 * (r / 2)) ⊆ (Ω : Set _) := fun w hw => hb8_xBar <| by
      rw [mem_ball] at hy hw ⊢; linarith [dist_triangle w y xBar]
    have hyR : ball y (r / 2) ⊆ ball z R := fun w hw => hsub_R <| by
      rw [mem_ball] at hy hw ⊢; linarith [dist_triangle w y xBar]
    exact (hstep ⟨by linarith, by linarith⟩ hm ⟨by norm_num, by norm_num⟩ hy8 hyR).1
  · intro y hy s' hs' m hm σ hσ
    have hy8 : ball y (8 * s') ⊆ (Ω : Set _) := fun w hw => hb8_xBar <| by
      rw [mem_ball] at hy hw ⊢; linarith [dist_triangle w y xBar, hs'.2]
    have hyR : ball y s' ⊆ ball z R := fun w hw => hsub_R <| by
      rw [mem_ball] at hy hw ⊢; linarith [dist_triangle w y xBar, hs'.2]
    exact (hstep ⟨hs'.1, by linarith [hs'.2]⟩ hm hσ hy8 hyR).2

end Papers.arxiv_2304_04499
