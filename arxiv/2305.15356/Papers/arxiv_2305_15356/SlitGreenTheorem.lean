module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Bieganowski, Tomasz Cieślak, Jakub
   Siemianowski, "Time-zero limits of Kaden's spirals and 2D Euler", arXiv:2305.15356,
   https://arxiv.org/abs/2305.15356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15356.SlitPolarCoords

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes

/-!
# Slit Annulus Green Theorem and Circle Integrability Bounds

Divergence theorem on a slit planar annulus $B(0, R) \setminus (\overline{B(0, r)} \cup \Sigma)$
and circular $L^2$/$L^1$ trace bounds for steady vortex sheets in
Bieganowski–Cieślak–Siemianowski (`arXiv:2305.15356`):

* `integral_annulus_pointwiseDiv_eq`: Green / divergence identity equating the integral of
  $\mathrm{div}\,F$ over $B(0, R) \setminus \overline{B(0, r)}$ for a compactly supported field
  $F \in C^1(\mathbb{R}^2 \setminus \Sigma)$ with continuous one-sided slit traces $F^\pm$ to the
  inner circle flux minus the slit jump integral $\int_r^\infty (F^+_2(s) - F^-_2(s))\,ds$.
* `integrableOn_circle_v_and_norm_sq`: uniform a.e. bound and interval integrability of
  $r \|v(r e^{i\theta})\|^2$ and $r \|v(r e^{i\theta})\|$ on $[0, 2\pi]$ for every $r > 0$.
* `abs_integral_annulus_inner_gradient_le`: quantitative annulus-to-circle Green bound for
  $\int_{B(0, R) \setminus \overline{B(0, r)}} \langle v, \nabla \psi \rangle\,dx$ when $v^+_2 = 0$
  along the slit.

## Source correspondence

* Section 2: slit annulus integration by parts in Lemma 2.1
  and circular $L^2$ trace estimate in Corollary 2.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15356

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Interval Real ENNReal

/-! ### Slit-limit helper and slit annulus divergence theorem -/

private lemma tendsto_intervalIntegral_polarFormS
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {FExt : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {FTrace : ℝ → EuclideanSpace ℝ (Fin 2)}
    {U : Set (ℝ × ℝ)} (hfs_smooth : ContDiffOn ℝ 1 (polarFormS F) U)
    {r R M : ℝ} (hrR : r < R) (hM : 0 ≤ M)
    {θ : ℕ → ℝ} (hθ_tendsto : Tendsto θ atTop (𝓝 0))
    (hθ_sub : ∀ n, (fun s ↦ (s, θ n)) '' Icc r R ⊆ U)
    (hF_ext : ∀ n, ∀ s ∈ Ioc r R, F (polarPoint (s, θ n)) = FExt (polarPoint (s, θ n)))
    (hF_bound : ∀ n, ∀ s ∈ Ioc r R, ‖FExt (polarPoint (s, θ n))‖ ≤ M)
    (hF_lim : ∀ s ∈ Ioc r R, Tendsto (fun n ↦ FExt (polarPoint (s, θ n))) atTop (𝓝 (FTrace s))) :
    Tendsto (fun n ↦ ∫ s in r..R, polarFormS F (s, θ n)) atTop
      (𝓝 (∫ s in Ioc r R, -(FTrace s 1))) := by
  simp_rw [intervalIntegral.integral_of_le hrR.le]
  have hmeas : ∀ n, AEStronglyMeasurable (fun s ↦ polarFormS F (s, θ n))
      (volume.restrict (Ioc r R)) := fun n ↦ by
    have hcont : ContinuousOn (fun s ↦ polarFormS F (s, θ n)) (Icc r R) :=
      hfs_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs ↦ hθ_sub n ⟨s, hs, rfl⟩)
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
    hmeas (integrableOn_const (by simp)) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hnorm : ‖F (polarPoint (s, θ n))‖ ≤ M := by
      rw [hF_ext n s hs]
      exact hF_bound n s hs
    have hc0 : |F (polarPoint (s, θ n)) 0| ≤ M := (abs_coord_le_norm _ 0).trans hnorm
    have hc1 : |F (polarPoint (s, θ n)) 1| ≤ M := (abs_coord_le_norm _ 1).trans hnorm
    rw [Real.norm_eq_abs, polarFormS_def]
    calc |F (polarPoint (s, θ n)) 0 * Real.sin (θ n) -
            F (polarPoint (s, θ n)) 1 * Real.cos (θ n)|
        ≤ |F (polarPoint (s, θ n)) 0 * Real.sin (θ n)| +
            |F (polarPoint (s, θ n)) 1 * Real.cos (θ n)| := abs_sub _ _
      _ = |F (polarPoint (s, θ n)) 0| * |Real.sin (θ n)| +
            |F (polarPoint (s, θ n)) 1| * |Real.cos (θ n)| := by simp [abs_mul]
      _ ≤ M * 1 + M * 1 :=
            add_le_add (mul_le_mul hc0 (Real.abs_sin_le_one _) (abs_nonneg _) hM)
              (mul_le_mul hc1 (Real.abs_cos_le_one _) (abs_nonneg _) hM)
      _ = 2 * M := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hcos_lim : Tendsto (fun n ↦ Real.cos (θ n)) atTop (𝓝 1) :=
      Real.cos_zero ▸ (Real.continuous_cos.tendsto 0).comp hθ_tendsto
    have hsin_lim : Tendsto (fun n ↦ Real.sin (θ n)) atTop (𝓝 0) :=
      Real.sin_zero ▸ (Real.continuous_sin.tendsto 0).comp hθ_tendsto
    have hF_lim' : Tendsto (fun n ↦ F (polarPoint (s, θ n))) atTop (𝓝 (FTrace s)) :=
      (hF_lim s hs).congr fun n ↦ (hF_ext n s hs).symm
    have h0_lim : Tendsto (fun n ↦ F (polarPoint (s, θ n)) 0) atTop (𝓝 (FTrace s 0)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto _).comp hF_lim'
    have h1_lim : Tendsto (fun n ↦ F (polarPoint (s, θ n)) 1) atTop (𝓝 (FTrace s 1)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.tendsto _).comp hF_lim'
    have hsub := (h0_lim.mul hsin_lim).sub (h1_lim.mul hcos_lim)
    simp_rw [polarFormS_def]
    simpa using hsub

/-- Divergence theorem on a slit planar annulus $B(0, R) \setminus (\overline{B(0, r)} \cup \Sigma)$
for a vector field $F \in C^1(\mathbb{R}^2 \setminus \Sigma)$ supported inside $B(0, R)$ with
continuous one-sided traces $F^\pm$ up to $(0, \infty) \times \{0\}$. -/
theorem integral_annulus_pointwiseDiv_eq
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {FPlus FMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hF_smooth : ContDiffOn ℝ 1 F halfLineSlitᶜ)
    (hF_upper : ContinuousOn (upperSlitExt F FPlus) {x | 0 < x 0 ∧ 0 ≤ x 1})
    (hF_lower : ContinuousOn (lowerSlitExt F FMinus) {x | 0 < x 0 ∧ x 1 ≤ 0})
    (hF_supp : ∀ x, R ≤ ‖x‖ → F x = 0)
    (hF_slit_supp : ∀ s ≥ R, FPlus s = 0 ∧ FMinus s = 0)
    (hF_div_int : IntegrableOn (TauCeti.PDE.pointwiseDiv F)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r)) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r,
        TauCeti.PDE.pointwiseDiv F x) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ⟪F (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ) -
      ∫ s in Ioi r, (FPlus s 1 - FMinus s 1) := by
  let U : Set (ℝ × ℝ) := polarPoint ⁻¹' halfLineSlitᶜ
  have hU_open : IsOpen U := isOpen_halfLineSlit_compl.preimage contDiff_polarPoint.continuous
  have hFP_smooth : ContDiffOn ℝ 1 (F ∘ polarPoint) U :=
    hF_smooth.comp (contDiff_polarPoint.of_le (by simp)).contDiffOn (fun _ hx ↦ hx)
  have hfs_smooth : ContDiffOn ℝ 1 (polarFormS F) U := contDiffOn_polarFormS hFP_smooth
  have hft_smooth : ContDiffOn ℝ 1 (polarFormTheta F) U := contDiffOn_polarFormTheta hFP_smooth
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have hδ_le_half : ∀ n, δ n ≤ 1 / 2 := fun n ↦ by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hδ_lt_pi : ∀ n, δ n < Real.pi := fun n ↦ by
    linarith [hδ_le_half n, Real.two_le_pi]
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hneg_δ_tendsto : Tendsto (fun n ↦ -δ n) atTop (𝓝 0) := by
    simpa using hδ_tendsto.neg
  have hrect_upper : ∀ n, Icc (r, δ n) (R, Real.pi) ⊆ U := by
    rintro n ⟨s, θ⟩ ⟨⟨hs1, hθ1⟩, ⟨_, hθ2⟩⟩
    exact polarPoint_mem_halfLineSlit_compl (hr.trans_le hs1)
      (by linarith [hδ_pos n]) hθ2 (lt_of_lt_of_le (hδ_pos n) hθ1).ne'
  have hrect_lower : ∀ n, Icc (r, -Real.pi) (R, -δ n) ⊆ U := by
    rintro n ⟨s, θ⟩ ⟨⟨hs1, hθ1⟩, ⟨_, hθ2⟩⟩
    exact polarPoint_mem_halfLineSlit_compl (hr.trans_le hs1)
      hθ1 (by linarith [hδ_pos n]) (lt_of_le_of_lt hθ2 (neg_lt_zero.mpr (hδ_pos n))).ne
  have hgreen_sum : ∀ n : ℕ,
      (∫ p in Icc (r, δ n) (R, Real.pi), p.1 * TauCeti.PDE.pointwiseDiv F (polarPoint p)) +
      (∫ p in Icc (r, -Real.pi) (R, -δ n), p.1 * TauCeti.PDE.pointwiseDiv F (polarPoint p)) =
      ((∫ s in r..R, polarFormS F (s, δ n)) - ∫ s in r..R, polarFormS F (s, -δ n)) -
      ((∫ θ in δ n..Real.pi, polarFormTheta F (r, θ)) +
        ∫ θ in (-Real.pi)..(-δ n), polarFormTheta F (r, θ)) := by
    intro n
    have hg1 := TauCeti.integral_fderiv_sub_fderiv_Icc hU_open hfs_smooth hft_smooth
      (⟨hrR.le, (hδ_lt_pi n).le⟩ : (r, δ n) ≤ (R, Real.pi)) (hrect_upper n)
    have hg2 := TauCeti.integral_fderiv_sub_fderiv_Icc hU_open hfs_smooth hft_smooth
      (⟨hrR.le, by linarith [hδ_lt_pi n]⟩ : (r, -Real.pi) ≤ (R, -δ n)) (hrect_lower n)
    have hcongr1 : (∫ p in Icc (r, δ n) (R, Real.pi),
        (fderiv ℝ (polarFormTheta F) p (1, 0) - fderiv ℝ (polarFormS F) p (0, 1))) =
        ∫ p in Icc (r, δ n) (R, Real.pi), p.1 * TauCeti.PDE.pointwiseDiv F (polarPoint p) :=
      setIntegral_congr_fun measurableSet_Icc fun p hp ↦
        fderiv_polarFormTheta_sub_polarFormS
          ((hF_smooth.differentiableOn (by simp)).differentiableAt
            (isOpen_halfLineSlit_compl.mem_nhds (hrect_upper n hp)))
    have hcongr2 : (∫ p in Icc (r, -Real.pi) (R, -δ n),
        (fderiv ℝ (polarFormTheta F) p (1, 0) - fderiv ℝ (polarFormS F) p (0, 1))) =
        ∫ p in Icc (r, -Real.pi) (R, -δ n), p.1 * TauCeti.PDE.pointwiseDiv F (polarPoint p) :=
      setIntegral_congr_fun measurableSet_Icc fun p hp ↦
        fderiv_polarFormTheta_sub_polarFormS
          ((hF_smooth.differentiableOn (by simp)).differentiableAt
            (isOpen_halfLineSlit_compl.mem_nhds (hrect_lower n hp)))
    rw [hcongr1] at hg1
    rw [hcongr2] at hg2
    have hR_vanish : ∀ θ : ℝ, polarFormTheta F (R, θ) = 0 := fun θ ↦ by
      have hnorm : R ≤ ‖polarPoint (R, θ)‖ := by
        rw [norm_polarPoint, abs_of_pos (hr.trans hrR)]
      rw [polarFormTheta_def, hF_supp _ hnorm]
      simp
    have hR1 : (∫ θ in δ n..Real.pi, polarFormTheta F (R, θ)) = 0 := by simp [hR_vanish]
    have hR2 : (∫ θ in (-Real.pi)..(-δ n), polarFormTheta F (R, θ)) = 0 := by simp [hR_vanish]
    have hseam : (∫ s in r..R, polarFormS F (s, -Real.pi)) =
        ∫ s in r..R, polarFormS F (s, Real.pi) :=
      intervalIntegral.integral_congr fun s _ ↦ polarFormS_periodic F s
    rw [hg1, hg2, hR1, hR2, hseam]
    ring
  -- Step 1: Convergence of LHS as n → ∞ to the annulus integral
  let fullRect : Set (ℝ × ℝ) := Icc (r, -Real.pi) (R, Real.pi)
  let integ : ℝ × ℝ → ℝ := fun p ↦ p.1 * TauCeti.PDE.pointwiseDiv F (polarPoint p)
  have hint_full : IntegrableOn integ fullRect :=
    integrableOn_polarRect_of_annulus hr hF_div_int
  let midRect : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (r, -δ n) (R, δ n)
  have hmid_tendsto : Tendsto (fun n ↦ ∫ p in midRect n, integ p) atTop (𝓝 0) := by
    have h_anti : Antitone midRect := by
      intro m n hmn
      have hδ_le : δ n ≤ δ m := by dsimp [δ]; gcongr
      exact Icc_subset_Icc ⟨le_rfl, neg_le_neg hδ_le⟩ ⟨le_rfl, hδ_le⟩
    have h_inter : (⋂ n, midRect n) = Icc r R ×ˢ ({0} : Set ℝ) := by
      ext p
      simp only [midRect, mem_iInter, mem_Icc, Prod.le_def, mem_prod, mem_singleton_iff]
      constructor
      · intro hp
        refine ⟨⟨(hp 0).1.1, (hp 0).2.1⟩, le_antisymm ?_ ?_⟩
        · exact ge_of_tendsto' hδ_tendsto fun n ↦ (hp n).2.2
        · exact le_of_tendsto' hneg_δ_tendsto fun n ↦ (hp n).1.2
      · rintro ⟨⟨hs1, hs2⟩, hp2⟩ n
        exact ⟨⟨hs1, by rw [hp2]; exact neg_nonpos.mpr (hδ_pos n).le⟩,
          ⟨hs2, by rw [hp2]; exact (hδ_pos n).le⟩⟩
    have h_vol : volume (⋂ n, midRect n) = 0 := by
      rw [h_inter, Measure.volume_eq_prod, Measure.prod_prod]
      simp [measure_singleton]
    have h := MeasureTheory.tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Icc) h_anti
      ⟨0, hint_full.mono_set (Icc_subset_Icc ⟨le_rfl, by linarith [hδ_lt_pi 0]⟩
        ⟨le_rfl, (hδ_lt_pi 0).le⟩)⟩
    change Tendsto (fun n ↦ ∫ p in midRect n, integ p) atTop
      (𝓝 (∫ p in ⋂ n, midRect n, integ p)) at h
    rw [setIntegral_measure_zero _ h_vol] at h
    exact h
  have h_lhs_tendsto : Tendsto (fun n ↦
      (∫ p in Icc (r, δ n) (R, Real.pi), integ p) +
      (∫ p in Icc (r, -Real.pi) (R, -δ n), integ p)) atTop
      (𝓝 (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r,
        TauCeti.PDE.pointwiseDiv F x)) := by
    rw [setIntegral_annulus_eq_polarRect (TauCeti.PDE.pointwiseDiv F) hr]
    have hsplit : ∀ n, (∫ p in fullRect, integ p) =
        (∫ p in Icc (r, δ n) (R, Real.pi), integ p) +
        (∫ p in Icc (r, -Real.pi) (R, -δ n), integ p) +
        (∫ p in midRect n, integ p) := by
      intro n
      let S1 : Set (ℝ × ℝ) := Icc r R ×ˢ Ico (-Real.pi) (-δ n)
      let S2 : Set (ℝ × ℝ) := Icc r R ×ˢ Ico (-δ n) (δ n)
      let S3 : Set (ℝ × ℝ) := Icc r R ×ˢ Icc (δ n) Real.pi
      have hfull_eq : fullRect = (S1 ∪ S2) ∪ S3 := by
        ext ⟨s, θ⟩
        simp only [fullRect, S1, S2, S3, mem_union, mem_Icc, mem_Ico, mem_prod, Prod.le_def]
        constructor
        · rintro ⟨⟨hs1, hθ1⟩, ⟨hs2, hθ2⟩⟩
          rcases lt_or_ge θ (-δ n) with h1 | h1
          · exact Or.inl (Or.inl ⟨⟨hs1, hs2⟩, ⟨hθ1, h1⟩⟩)
          · rcases lt_or_ge θ (δ n) with h2 | h2
            · exact Or.inl (Or.inr ⟨⟨hs1, hs2⟩, ⟨h1, h2⟩⟩)
            · exact Or.inr ⟨⟨hs1, hs2⟩, ⟨h2, hθ2⟩⟩
        · rintro ((⟨⟨hs1, hs2⟩, ⟨hθ1, hθ2⟩⟩ | ⟨⟨hs1, hs2⟩, ⟨hθ1, hθ2⟩⟩) |
            ⟨⟨hs1, hs2⟩, ⟨hθ1, hθ2⟩⟩)
          · exact ⟨⟨hs1, hθ1⟩, ⟨hs2, hθ2.le.trans (by linarith [hδ_pos n])⟩⟩
          · exact ⟨⟨hs1, by linarith [hδ_lt_pi n]⟩, ⟨hs2, hθ2.le.trans (hδ_lt_pi n).le⟩⟩
          · exact ⟨⟨hs1, by linarith [hδ_pos n, Real.pi_pos]⟩, ⟨hs2, hθ2⟩⟩
      have hdisj12 : Disjoint S1 S2 :=
        disjoint_prod.mpr (Or.inr Ico_disjoint_Ico_same)
      have hdisj123 : Disjoint (S1 ∪ S2) S3 := by
        rw [Set.disjoint_left]
        rintro ⟨s, θ⟩ (⟨_, h1⟩ | ⟨_, h1⟩) ⟨_, h2⟩ <;> linarith [h1.2, h2.1, hδ_pos n]
      have hS1_eq : (∫ p in S1, integ p) = ∫ p in Icc (r, -Real.pi) (R, -δ n), integ p := by
        rw [← Set.Icc_prod_Icc]
        refine setIntegral_congr_set ?_
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 ⟨h.1.1, h.1.2.1, h.1.2.2.le⟩))
          measure_empty, ?_⟩
        have hsub : (Icc r R ×ˢ Icc (-Real.pi) (-δ n)) \ S1 ⊆ univ ×ˢ ({-δ n} : Set ℝ) := by
          rintro ⟨s, θ⟩ ⟨⟨hs, hθ1, hθ2⟩, hnot⟩
          refine ⟨mem_univ _, mem_singleton_iff.mpr (le_antisymm hθ2 ?_)⟩
          by_contra hlt
          push Not at hlt
          exact hnot ⟨hs, hθ1, hlt⟩
        refine measure_mono_null hsub ?_
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        simp [measure_singleton]
      have hS2_eq : (∫ p in S2, integ p) = ∫ p in midRect n, integ p := by
        dsimp only [midRect]
        rw [← Set.Icc_prod_Icc]
        refine setIntegral_congr_set ?_
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun _ h ↦ False.elim (h.2 ⟨h.1.1, h.1.2.1, h.1.2.2.le⟩))
          measure_empty, ?_⟩
        have hsub : (Icc r R ×ˢ Icc (-δ n) (δ n)) \ S2 ⊆ univ ×ˢ ({δ n} : Set ℝ) := by
          rintro ⟨s, θ⟩ ⟨⟨hs, hθ1, hθ2⟩, hnot⟩
          refine ⟨mem_univ _, mem_singleton_iff.mpr (le_antisymm hθ2 ?_)⟩
          by_contra hlt
          push Not at hlt
          exact hnot ⟨hs, hθ1, hlt⟩
        refine measure_mono_null hsub ?_
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        simp [measure_singleton]
      have hS3_eq : (∫ p in S3, integ p) = ∫ p in Icc (r, δ n) (R, Real.pi), integ p := by
        rw [← Set.Icc_prod_Icc]
      have hsub12 : S1 ∪ S2 ⊆ fullRect := by
        rw [hfull_eq]; exact subset_union_left
      have hsub3 : S3 ⊆ fullRect := by
        rw [hfull_eq]; exact subset_union_right
      have hint12 : IntegrableOn integ (S1 ∪ S2) := hint_full.mono_set hsub12
      rw [hfull_eq,
        setIntegral_union hdisj123 (measurableSet_Icc.prod measurableSet_Icc)
          hint12 (hint_full.mono_set hsub3),
        setIntegral_union hdisj12 (measurableSet_Icc.prod measurableSet_Ico)
          (hint12.mono_set subset_union_left) (hint12.mono_set subset_union_right),
        hS1_eq, hS2_eq, hS3_eq]
      ring
    have hlim : Tendsto (fun n ↦ (∫ p in fullRect, integ p) - (∫ p in midRect n, integ p))
        atTop (𝓝 (∫ p in fullRect, integ p)) := by
      simpa using tendsto_const_nhds.sub hmid_tendsto
    refine hlim.congr fun n ↦ ?_
    rw [hsplit n]
    ring
  -- Step 2: Uniform bounds on F near the upper and lower slit and away from the slit
  let S_upper : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | r / 2 ≤ x 0 ∧ x 0 ≤ R + 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ R + 1}
  let S_lower : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | r / 2 ≤ x 0 ∧ x 0 ≤ R + 1 ∧ -(R + 1) ≤ x 1 ∧ x 1 ≤ 0}
  obtain ⟨M₁, hM₁⟩ := (isCompact_box (r / 2) (R + 1) 0 (R + 1)).exists_bound_of_continuousOn
    (hF_upper.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2.2.1⟩)
  obtain ⟨M₂, hM₂⟩ := (isCompact_box (r / 2) (R + 1) (-(R + 1)) 0).exists_bound_of_continuousOn
    (hF_lower.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2.2.2⟩)
  have hcos_ge : ∀ n, (1 / 2 : ℝ) ≤ Real.cos (δ n) := fun n ↦
    Real.cos_pi_div_three.symm.trans_le
      (Real.cos_le_cos_of_nonneg_of_le_pi (hδ_pos n).le
        (by linarith [Real.two_le_pi]) (by linarith [hδ_le_half n, Real.two_le_pi]))
  have hsin_pos : ∀ n, 0 < Real.sin (δ n) := fun n ↦
    Real.sin_pos_of_pos_of_lt_pi (hδ_pos n) (hδ_lt_pi n)
  have hsin_le : ∀ n, Real.sin (δ n) ≤ 1 := fun n ↦ Real.sin_le_one (δ n)
  have hupper_mem : ∀ n {s : ℝ}, s ∈ Icc r R → polarPoint (s, δ n) ∈ S_upper := by
    intro n s hs
    have hs_pos : 0 < s := hr.trans_le hs.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [polarPoint_apply_zero]; nlinarith [hs.1, hcos_ge n]
    · rw [polarPoint_apply_zero]; nlinarith [hs.2, Real.cos_le_one (δ n)]
    · rw [polarPoint_apply_one]; exact mul_nonneg hs_pos.le (hsin_pos n).le
    · rw [polarPoint_apply_one]; nlinarith [hs.2, hsin_le n]
  have hlower_mem : ∀ n {s : ℝ}, s ∈ Icc r R → polarPoint (s, -δ n) ∈ S_lower := by
    intro n s hs
    have hs_pos : 0 < s := hr.trans_le hs.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [polarPoint_apply_zero, Real.cos_neg]; nlinarith [hs.1, hcos_ge n]
    · rw [polarPoint_apply_zero, Real.cos_neg]; nlinarith [hs.2, Real.cos_le_one (δ n)]
    · rw [polarPoint_apply_one, Real.sin_neg]; nlinarith [hs.2, hsin_le n]
    · rw [polarPoint_apply_one, Real.sin_neg]; nlinarith [hs.1, hsin_pos n]
  -- Step 3: Convergence of slit integrals as n → ∞
  have hslit_upper_tendsto : Tendsto (fun n ↦ ∫ s in r..R, polarFormS F (s, δ n)) atTop
      (𝓝 (∫ s in Ioc r R, -(FPlus s 1))) := by
    refine tendsto_intervalIntegral_polarFormS (FExt := upperSlitExt F FPlus)
      hfs_smooth hrR (le_max_right M₁ 0) hδ_tendsto ?_ ?_ ?_ ?_
    · rintro n _ ⟨s, hs, rfl⟩
      exact polarPoint_mem_halfLineSlit_compl (hr.trans_le hs.1)
        (by linarith [hδ_pos n, Real.pi_pos]) (hδ_lt_pi n).le (hδ_pos n).ne'
    · intro n s hs
      have hsnz : polarPoint (s, δ n) 1 ≠ 0 := by
        rw [polarPoint_apply_one]
        exact mul_ne_zero (hr.trans hs.1).ne' (hsin_pos n).ne'
      exact (upperSlitExt_of_ne hsnz).symm
    · intro n s hs
      exact (hM₁ _ (hupper_mem n (Ioc_subset_Icc_self hs))).trans (le_max_left _ _)
    · intro s hs
      have hp_lim : Tendsto (fun n ↦ polarPoint (s, δ n)) atTop (𝓝 (!₂[s, 0])) := by
        refine tendsto_euclideanFinTwo ?_ ?_
        · simpa [polarPoint_apply_zero, Real.cos_zero] using
            ((Real.continuous_cos.tendsto 0).comp hδ_tendsto).const_mul s
        · simpa [polarPoint_apply_one, Real.sin_zero] using
            ((Real.continuous_sin.tendsto 0).comp hδ_tendsto).const_mul s
      have hwithin : Tendsto (fun n ↦ polarPoint (s, δ n)) atTop
          (𝓝[{x | 0 < x 0 ∧ 0 ≤ x 1}] (!₂[s, 0])) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hp_lim, Filter.Eventually.of_forall fun n ↦ ?_⟩
        have hmem := hupper_mem n (Ioc_subset_Icc_self hs)
        exact ⟨by linarith [hmem.1], hmem.2.2.1⟩
      have hcont : Tendsto (upperSlitExt F FPlus)
          (𝓝[{x | 0 < x 0 ∧ 0 ≤ x 1}] (!₂[s, 0])) (𝓝 (FPlus s)) := by
        have h0 : upperSlitExt F FPlus !₂[s, 0] = FPlus s := upperSlitExt_of_zero rfl
        rw [← h0]
        exact hF_upper (!₂[s, 0]) ⟨by simp [hr.trans hs.1], by simp⟩
      exact hcont.comp hwithin
  have hslit_lower_tendsto : Tendsto (fun n ↦ ∫ s in r..R, polarFormS F (s, -δ n)) atTop
      (𝓝 (∫ s in Ioc r R, -(FMinus s 1))) := by
    refine tendsto_intervalIntegral_polarFormS (FExt := lowerSlitExt F FMinus)
      hfs_smooth hrR (le_max_right M₂ 0) hneg_δ_tendsto ?_ ?_ ?_ ?_
    · rintro n _ ⟨s, hs, rfl⟩
      exact polarPoint_mem_halfLineSlit_compl (hr.trans_le hs.1)
        (by linarith [hδ_lt_pi n]) (by linarith [hδ_pos n, Real.pi_pos])
        (neg_ne_zero.mpr (hδ_pos n).ne')
    · intro n s hs
      have hsnz : polarPoint (s, -δ n) 1 ≠ 0 := by
        rw [polarPoint_apply_one, Real.sin_neg]
        exact mul_ne_zero (hr.trans hs.1).ne' (neg_ne_zero.mpr (hsin_pos n).ne')
      exact (lowerSlitExt_of_ne hsnz).symm
    · intro n s hs
      exact (hM₂ _ (hlower_mem n (Ioc_subset_Icc_self hs))).trans (le_max_left _ _)
    · intro s hs
      have hp_lim : Tendsto (fun n ↦ polarPoint (s, -δ n)) atTop (𝓝 (!₂[s, 0])) := by
        refine tendsto_euclideanFinTwo ?_ ?_
        · simpa [polarPoint_apply_zero, Real.cos_zero] using
            ((Real.continuous_cos.tendsto 0).comp hneg_δ_tendsto).const_mul s
        · simpa [polarPoint_apply_one, Real.sin_zero] using
            ((Real.continuous_sin.tendsto 0).comp hneg_δ_tendsto).const_mul s
      have hwithin : Tendsto (fun n ↦ polarPoint (s, -δ n)) atTop
          (𝓝[{x | 0 < x 0 ∧ x 1 ≤ 0}] (!₂[s, 0])) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hp_lim, Filter.Eventually.of_forall fun n ↦ ?_⟩
        have hmem := hlower_mem n (Ioc_subset_Icc_self hs)
        exact ⟨by linarith [hmem.1], hmem.2.2.2⟩
      have hcont : Tendsto (lowerSlitExt F FMinus)
          (𝓝[{x | 0 < x 0 ∧ x 1 ≤ 0}] (!₂[s, 0])) (𝓝 (FMinus s)) := by
        have h0 : lowerSlitExt F FMinus !₂[s, 0] = FMinus s := lowerSlitExt_of_zero rfl
        rw [← h0]
        exact hF_lower (!₂[s, 0]) ⟨by simp [hr.trans hs.1], by simp⟩
      exact hcont.comp hwithin
  have hslit_eq_Ioi : (∫ s in Ioc r R, -(FPlus s 1)) - (∫ s in Ioc r R, -(FMinus s 1)) =
      -∫ s in Ioi r, (FPlus s 1 - FMinus s 1) := by
    have hint_p : IntegrableOn (fun s ↦ -(FPlus s 1)) (Ioc r R) := by
      have hcont : ContinuousOn (fun s ↦ -(FPlus s 1)) (Icc r R) := by
        have hcomp : (fun s ↦ -(FPlus s 1)) =
            fun s ↦ -((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
              (upperSlitExt F FPlus (!₂[s, 0]))) := by
          ext s; simp [upperSlitExt_of_zero]
        rw [hcomp]
        refine ContinuousOn.neg
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
            (hF_upper.comp ?_ fun s hs ↦ ⟨by simp [hr.trans_le hs.1], by simp⟩))
        simp_rw [finTwo_fst_eq_smul]; fun_prop
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hint_m : IntegrableOn (fun s ↦ -(FMinus s 1)) (Ioc r R) := by
      have hcont : ContinuousOn (fun s ↦ -(FMinus s 1)) (Icc r R) := by
        have hcomp : (fun s ↦ -(FMinus s 1)) =
            fun s ↦ -((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
              (lowerSlitExt F FMinus (!₂[s, 0]))) := by
          ext s; simp [lowerSlitExt_of_zero]
        rw [hcomp]
        refine ContinuousOn.neg
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
            (hF_lower.comp ?_ fun s hs ↦ ⟨by simp [hr.trans_le hs.1], by simp⟩))
        simp_rw [finTwo_fst_eq_smul]; fun_prop
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← integral_sub hint_p hint_m, ← integral_neg]
    have hcongr : EqOn (fun s ↦ -(FPlus s 1) - -(FMinus s 1))
        (fun s ↦ -(FPlus s 1 - FMinus s 1)) (Ioc r R) := fun s _ ↦ by ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    have hint_ioc : IntegrableOn (fun s ↦ -(FPlus s 1 - FMinus s 1)) (Ioc r R) :=
      (hint_p.sub hint_m).congr_fun hcongr measurableSet_Ioc
    have hzero_ioi : EqOn (fun s ↦ -(FPlus s 1 - FMinus s 1)) 0 (Ioi R) := fun s hs ↦ by
      simp [(hF_slit_supp s (mem_Ioi.mp hs).le).1, (hF_slit_supp s (mem_Ioi.mp hs).le).2]
    have hint_ioi : IntegrableOn (fun s ↦ -(FPlus s 1 - FMinus s 1)) (Ioi R) :=
      (integrableOn_zero (μ := volume) (s := Ioi R)).congr_fun hzero_ioi.symm measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hrR.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_ioc hint_ioi,
      setIntegral_eq_zero_of_forall_eq_zero hzero_ioi, add_zero]
  -- Step 4: Convergence of inner circle integrals as n → ∞
  let S_left : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ≤ 0 ∧ r / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R + 1} ∪
    {x | 0 ≤ x 0 ∧ x 0 ≤ r / 2 ∧ r / 4 ≤ |x 1| ∧ ‖x‖ ≤ R + 1}
  have hS_left_compact : IsCompact S_left := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      dsimp only [S_left]
      simp only [Set.ofPred_and]
      refine IsClosed.union ?_ ?_
      · exact (isClosed_le hc0 continuous_const).inter
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const))
      · exact (isClosed_le continuous_const hc0).inter
          ((isClosed_le hc0 continuous_const).inter
            ((isClosed_le continuous_const (continuous_abs.comp hc1)).inter
              (isClosed_le continuous_norm continuous_const)))
    · rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
      refine ⟨R + 1, ?_⟩
      rintro _ (hx | hx)
      · simpa [dist_zero_right] using hx.2.2
      · simpa [dist_zero_right] using hx.2.2.2
  have hS_left_sub : S_left ⊆ halfLineSlitᶜ := by
    rintro x (hx | hx) hmem
    · obtain ⟨hx0, hx1⟩ := mem_halfLineSlit_iff.mp hmem
      have h0 : x 0 = 0 := le_antisymm hx.1 hx0
      have hxzero : x = 0 := euclideanFinTwo_ext h0 hx1
      have hnorm := hx.2.1
      rw [hxzero, norm_zero] at hnorm
      linarith
    · obtain ⟨_, hx1⟩ := mem_halfLineSlit_iff.mp hmem
      have hge := hx.2.2.1
      rw [hx1, abs_zero] at hge
      linarith
  obtain ⟨M₃, hM₃⟩ := hS_left_compact.exists_bound_of_continuousOn
    (hF_smooth.continuousOn.mono hS_left_sub)
  let M_circ : ℝ := 2 * r * (max M₁ 0 + max M₂ 0 + max M₃ 0)
  have hcirc_ae_bound : ∀ᵐ θ ∂volume.restrict (Ioc (-Real.pi) Real.pi),
      ‖polarFormTheta F (r, θ)‖ ≤ M_circ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with θ hθ0 hθI
    simp only [mem_compl_iff, mem_singleton_iff] at hθ0
    have hnorm_p : ‖polarPoint (r, θ)‖ = r := by rw [norm_polarPoint, abs_of_pos hr]
    have hF_le : ‖F (polarPoint (r, θ))‖ ≤ max M₁ 0 + max M₂ 0 + max M₃ 0 := by
      by_cases hcos : (1 / 2 : ℝ) ≤ Real.cos θ
      · have hpi_ne : θ ≠ Real.pi := fun h ↦ by rw [h, Real.cos_pi] at hcos; linarith
        rcases lt_or_gt_of_ne hθ0 with hlt | hgt
        · have hsin_neg : Real.sin θ < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [hθI.1])
          have hmem : polarPoint (r, θ) ∈ S_lower := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [polarPoint_apply_zero]; nlinarith
            · rw [polarPoint_apply_zero]; nlinarith [Real.cos_le_one θ]
            · rw [polarPoint_apply_one]; nlinarith [abs_le.mp (Real.abs_sin_le_one θ)]
            · rw [polarPoint_apply_one]; nlinarith
          have hsnz : polarPoint (r, θ) 1 ≠ 0 := by
            rw [polarPoint_apply_one]; exact mul_ne_zero hr.ne' hsin_neg.ne
          have hFeq : F (polarPoint (r, θ)) = lowerSlitExt F FMinus (polarPoint (r, θ)) :=
            (lowerSlitExt_of_ne hsnz).symm
          have hle : ‖F (polarPoint (r, θ))‖ ≤ max M₂ 0 :=
            hFeq ▸ (hM₂ _ hmem).trans (le_max_left _ _)
          linarith [le_max_right M₁ 0, le_max_right M₃ 0]
        · have hsin_pos : 0 < Real.sin θ :=
            Real.sin_pos_of_pos_of_lt_pi hgt (lt_of_le_of_ne hθI.2 hpi_ne)
          have hmem : polarPoint (r, θ) ∈ S_upper := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [polarPoint_apply_zero]; nlinarith
            · rw [polarPoint_apply_zero]; nlinarith [Real.cos_le_one θ]
            · rw [polarPoint_apply_one]; exact mul_nonneg hr.le hsin_pos.le
            · rw [polarPoint_apply_one]; nlinarith [Real.sin_le_one θ]
          have hsnz : polarPoint (r, θ) 1 ≠ 0 := by
            rw [polarPoint_apply_one]; exact mul_ne_zero hr.ne' hsin_pos.ne'
          have hFeq : F (polarPoint (r, θ)) = upperSlitExt F FPlus (polarPoint (r, θ)) :=
            (upperSlitExt_of_ne hsnz).symm
          have hle : ‖F (polarPoint (r, θ))‖ ≤ max M₁ 0 :=
            hFeq ▸ (hM₁ _ hmem).trans (le_max_left _ _)
          linarith [le_max_right M₂ 0, le_max_right M₃ 0]
      · push Not at hcos
        have hmem : polarPoint (r, θ) ∈ S_left := by
          by_cases hcos0 : Real.cos θ ≤ 0
          · apply Or.inl
            refine ⟨?_, ?_, ?_⟩
            · rw [polarPoint_apply_zero]; exact mul_nonpos_of_nonneg_of_nonpos hr.le hcos0
            · rw [hnorm_p]; linarith
            · rw [hnorm_p]; linarith
          · push Not at hcos0
            apply Or.inr
            have hsin_sq : (1 / 4 : ℝ) ^ 2 ≤ Real.sin θ ^ 2 := by
              have hsc := Real.sin_sq_add_cos_sq θ
              nlinarith
            have habs_sin : 1 / 4 ≤ |Real.sin θ| := by
              have h := sq_le_sq.mp hsin_sq
              rwa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [polarPoint_apply_zero]; positivity
            · rw [polarPoint_apply_zero]; nlinarith
            · rw [polarPoint_apply_one, abs_mul, abs_of_pos hr]; nlinarith
            · rw [hnorm_p]; linarith
        have hle : ‖F (polarPoint (r, θ))‖ ≤ max M₃ 0 := (hM₃ _ hmem).trans (le_max_left _ _)
        linarith [le_max_right M₁ 0, le_max_right M₂ 0]
    have hc0 : |F (polarPoint (r, θ)) 0| ≤ max M₁ 0 + max M₂ 0 + max M₃ 0 :=
      (abs_coord_le_norm _ 0).trans hF_le
    have hc1 : |F (polarPoint (r, θ)) 1| ≤ max M₁ 0 + max M₂ 0 + max M₃ 0 :=
      (abs_coord_le_norm _ 1).trans hF_le
    rw [Real.norm_eq_abs, polarFormTheta_def, abs_mul, abs_of_pos hr]
    have hsum_le : |F (polarPoint (r, θ)) 0 * Real.cos θ + F (polarPoint (r, θ)) 1 * Real.sin θ| ≤
        2 * (max M₁ 0 + max M₂ 0 + max M₃ 0) := by
      calc |F (polarPoint (r, θ)) 0 * Real.cos θ + F (polarPoint (r, θ)) 1 * Real.sin θ|
          ≤ |F (polarPoint (r, θ)) 0 * Real.cos θ| +
              |F (polarPoint (r, θ)) 1 * Real.sin θ| := abs_add_le _ _
        _ = |F (polarPoint (r, θ)) 0| * |Real.cos θ| +
              |F (polarPoint (r, θ)) 1| * |Real.sin θ| := by simp [abs_mul]
        _ ≤ (max M₁ 0 + max M₂ 0 + max M₃ 0) * 1 + (max M₁ 0 + max M₂ 0 + max M₃ 0) * 1 := by
              have hnn : 0 ≤ max M₁ 0 + max M₂ 0 + max M₃ 0 := by
                linarith [le_max_right M₁ 0, le_max_right M₂ 0, le_max_right M₃ 0]
              exact add_le_add (mul_le_mul hc0 (Real.abs_cos_le_one _) (abs_nonneg _) hnn)
                (mul_le_mul hc1 (Real.abs_sin_le_one _) (abs_nonneg _) hnn)
        _ = 2 * (max M₁ 0 + max M₂ 0 + max M₃ 0) := by ring
    dsimp [M_circ]
    nlinarith
  have hcirc_meas : AEStronglyMeasurable (fun θ ↦ polarFormTheta F (r, θ))
      (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    have hae : (Ioc (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume] Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi := by
      rw [ae_eq_set]
      refine ⟨?_, ?_⟩
      · have hsub : Ioc (-Real.pi) Real.pi \ (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) ⊆ {0, Real.pi} := by
          rintro θ ⟨⟨h1, h2⟩, hnot⟩
          simp only [mem_insert_iff, mem_singleton_iff]
          by_contra hne
          push Not at hne
          apply hnot
          rcases lt_or_gt_of_ne hne.1 with hlt | hgt
          · exact Or.inl ⟨h1, hlt⟩
          · exact Or.inr ⟨hgt, lt_of_le_of_ne h2 hne.2⟩
        exact measure_mono_null hsub ((Set.toFinite ({0, Real.pi} : Set ℝ)).measure_zero volume)
      · have hsub : (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) \ Ioc (-Real.pi) Real.pi = ∅ := by
          ext θ
          simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioc, mem_empty_iff_false, iff_false]
          rintro ⟨h1 | h2, hnot⟩ <;> apply hnot
          · exact ⟨h1.1, h1.2.le.trans Real.pi_pos.le⟩
          · exact ⟨by linarith [Real.pi_pos, h2.1], h2.2.le⟩
        rw [hsub]; simp
    rw [Measure.restrict_congr_set hae]
    have hcont : ContinuousOn (fun θ ↦ polarFormTheta F (r, θ))
        (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) := by
      have hsub : (fun θ ↦ (r, θ)) '' (Ioo (-Real.pi) 0 ∪ Ioo 0 Real.pi) ⊆ U := by
        rintro _ ⟨θ, hθ, rfl⟩
        rcases hθ with hθ | hθ
        · exact polarPoint_mem_halfLineSlit_compl hr hθ.1.le (hθ.2.trans Real.pi_pos).le hθ.2.ne
        · exact polarPoint_mem_halfLineSlit_compl hr (by linarith [Real.pi_pos, hθ.1])
            hθ.2.le hθ.1.ne'
      exact hft_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun θ hθ ↦ hsub ⟨θ, hθ, rfl⟩)
    exact hcont.aestronglyMeasurable (isOpen_Ioo.union isOpen_Ioo).measurableSet
  have hcirc_tendsto : Tendsto (fun n ↦
      (∫ θ in δ n..Real.pi, polarFormTheta F (r, θ)) +
      (∫ θ in (-Real.pi)..(-δ n), polarFormTheta F (r, θ))) atTop
      (𝓝 (∫ θ in (-Real.pi)..Real.pi, polarFormTheta F (r, θ))) := by
    let S_n : ℕ → Set ℝ := fun n ↦ Ioc (-Real.pi) (-δ n) ∪ Ioc (δ n) Real.pi
    have hS_meas : ∀ n, MeasurableSet (S_n n) := fun _ ↦ measurableSet_Ioc.union measurableSet_Ioc
    have hcirc_int : IntegrableOn (fun θ ↦ polarFormTheta F (r, θ)) (Ioc (-Real.pi) Real.pi) :=
      ⟨hcirc_meas, HasFiniteIntegral.of_bounded hcirc_ae_bound⟩
    have hsum_ind : ∀ n,
        (∫ θ in δ n..Real.pi, polarFormTheta F (r, θ)) +
        (∫ θ in (-Real.pi)..(-δ n), polarFormTheta F (r, θ)) =
        ∫ θ in Ioc (-Real.pi) Real.pi, (S_n n).indicator (fun θ ↦ polarFormTheta F (r, θ)) θ := by
      intro n
      have h1 : (∫ θ in δ n..Real.pi, polarFormTheta F (r, θ)) =
          ∫ θ in Ioc (δ n) Real.pi, polarFormTheta F (r, θ) :=
        intervalIntegral.integral_of_le (hδ_lt_pi n).le
      have h2 : (∫ θ in (-Real.pi)..(-δ n), polarFormTheta F (r, θ)) =
          ∫ θ in Ioc (-Real.pi) (-δ n), polarFormTheta F (r, θ) :=
        intervalIntegral.integral_of_le (by linarith [hδ_lt_pi n])
      have hsub_s : S_n n ⊆ Ioc (-Real.pi) Real.pi := by
        rintro θ (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
        · exact ⟨h1', h2'.trans (by linarith [hδ_pos n])⟩
        · exact ⟨by linarith [Real.pi_pos, hδ_pos n, h1'], h2'⟩
      have hdisj : Disjoint (Ioc (-Real.pi) (-δ n)) (Ioc (δ n) Real.pi) := by
        rw [Set.disjoint_left]
        intro θ h1' h2'
        linarith [h1'.2, h2'.1, hδ_pos n]
      have hint_sub : IntegrableOn (fun θ ↦ polarFormTheta F (r, θ)) (S_n n) :=
        hcirc_int.mono_set hsub_s
      rw [h1, h2, setIntegral_indicator (hS_meas n), inter_eq_self_of_subset_right hsub_s,
        setIntegral_union hdisj measurableSet_Ioc
          (hint_sub.mono_set subset_union_left) (hint_sub.mono_set subset_union_right),
        add_comm]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    refine (MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M_circ)
      (fun n ↦ hcirc_meas.indicator (hS_meas n)) (integrableOn_const (by simp))
      (fun n ↦ ?_) ?_).congr (fun n ↦ (hsum_ind n).symm)
    · filter_upwards [hcirc_ae_bound] with θ hθ
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le' (fun _ _ ↦ hθ) (fun _ _ ↦ by
        dsimp [M_circ]
        have hnn : 0 ≤ max M₁ 0 + max M₂ 0 + max M₃ 0 := by
          linarith [le_max_right M₁ 0, le_max_right M₂ 0, le_max_right M₃ 0]
        nlinarith) θ
    · rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with θ hθ0 hθI
      simp only [mem_compl_iff, mem_singleton_iff] at hθ0
      have hev : ∀ᶠ n in atTop, θ ∈ S_n n := by
        rcases lt_or_gt_of_ne hθ0 with hlt | hgt
        · filter_upwards [hneg_δ_tendsto.eventually (Ioi_mem_nhds hlt)] with n hn
          exact Or.inl ⟨hθI.1, hn.le⟩
        · filter_upwards [hneg_δ_tendsto.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hgt))] with n hn
          exact Or.inr ⟨by linarith, hθI.2⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦ by simp [S_n, hn])
  have hcirc_period : -(∫ θ in (-Real.pi)..Real.pi, polarFormTheta F (r, θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ⟪F (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    have hper := (polarFormTheta_periodic F r).intervalIntegral_add_eq (-Real.pi) 0
    have hpi2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h02 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
    rw [hpi2, h02] at hper
    rw [hper]
    exact intervalIntegral.integral_congr fun θ _ ↦ polarFormTheta_eq_neg_inner F r θ
  have h_rhs_tendsto : Tendsto (fun n ↦
      ((∫ s in r..R, polarFormS F (s, δ n)) - ∫ s in r..R, polarFormS F (s, -δ n)) -
      ((∫ θ in δ n..Real.pi, polarFormTheta F (r, θ)) +
        ∫ θ in (-Real.pi)..(-δ n), polarFormTheta F (r, θ))) atTop
      (𝓝 ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ⟪F (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ) -
        ∫ s in Ioi r, (FPlus s 1 - FMinus s 1))) := by
    have h := (hslit_upper_tendsto.sub hslit_lower_tendsto).sub hcirc_tendsto
    rw [hslit_eq_Ioi] at h
    have heq_lim : (-∫ s in Ioi r, (FPlus s 1 - FMinus s 1)) -
        (∫ θ in (-Real.pi)..Real.pi, polarFormTheta F (r, θ)) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          r * ⟪F (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ) -
        ∫ s in Ioi r, (FPlus s 1 - FMinus s 1) := by
      rw [sub_eq_add_neg, add_comm, ← hcirc_period, ← sub_eq_add_neg]
    rwa [heq_lim] at h
  exact tendsto_nhds_unique (h_lhs_tendsto.congr fun n ↦ hgreen_sum n) h_rhs_tendsto

/-! ### Circular trace integrability and quantitative annulus-to-circle Green bound -/

/-- For a steady slit vortex sheet `v` and any radius $r > 0$, $\theta \mapsto v(r e^{i\theta})$
is a.e.-bounded on $(0, 2\pi]$, and both $\theta \mapsto r \|v(r e^{i\theta})\|^2$ and
$\theta \mapsto r \|v(r e^{i\theta})\|$ are interval integrable on $[0, 2\pi]$. -/
theorem integrableOn_circle_v_and_norm_sq
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsheet : SlitVortexSheet v vPlus vMinus) {r : ℝ} (hr : 0 < r) :
    ∃ B ≥ (0 : ℝ),
      AEStronglyMeasurable (fun θ ↦ v (ofComplex (circleMap 0 r θ)))
        (volume.restrict (Ioc 0 (2 * Real.pi))) ∧
      (∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
        ‖v (ofComplex (circleMap 0 r θ))‖ ≤ B) ∧
      IntervalIntegrable (fun θ ↦ r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2)
        volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (fun θ ↦ r * ‖v (ofComplex (circleMap 0 r θ))‖)
        volume 0 (2 * Real.pi) := by
  obtain ⟨hv_smooth, _, hv_upper, hv_lower, _, _, _⟩ := (slitVortexSheet_iff _ _ _).mp hsheet
  have hae : (Ioc 0 (2 * Real.pi) : Set ℝ) =ᵐ[volume]
      Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi) := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : Ioc 0 (2 * Real.pi) \ (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi)) ⊆
          {Real.pi, 2 * Real.pi} := by
        rintro θ ⟨⟨h1, h2⟩, hnot⟩
        simp only [mem_insert_iff, mem_singleton_iff]
        by_contra hne
        push Not at hne
        apply hnot
        rcases lt_or_gt_of_ne hne.1 with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hgt, lt_of_le_of_ne h2 hne.2⟩
      exact measure_mono_null hsub
        ((Set.toFinite ({Real.pi, 2 * Real.pi} : Set ℝ)).measure_zero volume)
    · have hsub : (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi)) \ Ioc 0 (2 * Real.pi) = ∅ := by
        ext θ
        simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioc, mem_empty_iff_false, iff_false]
        rintro ⟨h1 | h2, hnot⟩ <;> apply hnot
        · exact ⟨h1.1, h1.2.le.trans (by linarith [Real.pi_pos])⟩
        · exact ⟨by linarith [Real.pi_pos, h2.1], h2.2.le⟩
      rw [hsub]; simp
  have hmem_compl : ∀ θ ∈ Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi),
      polarPoint (r, θ) ∈ halfLineSlitᶜ := by
    rintro θ (hθ | hθ)
    · exact polarPoint_mem_halfLineSlit_compl hr (by linarith [Real.pi_pos, hθ.1])
        hθ.2.le hθ.1.ne'
    · apply mem_halfLineSlit_compl_of_snd_ne_zero
      rw [polarPoint_apply_one]
      have hsin_neg : Real.sin θ < 0 := by
        have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ - 2 * Real.pi)
          (by linarith [hθ.2]) (by linarith [hθ.1])
        simpa [Real.sin_sub_two_pi] using h
      exact mul_ne_zero hr.ne' hsin_neg.ne
  have hpolar_cont : Continuous (fun θ ↦ polarPoint (r, θ)) :=
    contDiff_polarPoint.continuous.comp (continuous_const.prodMk continuous_id)
  have haesm_v : AEStronglyMeasurable (fun θ ↦ v (ofComplex (circleMap 0 r θ)))
      (volume.restrict (Ioc 0 (2 * Real.pi))) := by
    have heq_fn : (fun θ ↦ v (ofComplex (circleMap 0 r θ))) = fun θ ↦ v (polarPoint (r, θ)) :=
      funext fun θ ↦ by rw [polarPoint_def]
    rw [heq_fn, Measure.restrict_congr_set hae]
    have hcont : ContinuousOn (fun θ ↦ v (polarPoint (r, θ)))
        (Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi)) :=
      hv_smooth.continuousOn.comp hpolar_cont.continuousOn hmem_compl
    exact hcont.aestronglyMeasurable (isOpen_Ioo.union isOpen_Ioo).measurableSet
  have hcos_quarter : 0 < Real.cos (Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 4)).exists_bound_of_continuousOn
    (hv_upper.comp hpolar_cont.continuousOn
      fun θ hθ ↦ ⟨by
        rw [polarPoint_apply_zero]; dsimp only
        exact mul_pos hr (hcos_quarter.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi hθ.1
          (by linarith [Real.pi_pos]) hθ.2)),
        by
        rw [polarPoint_apply_one]; dsimp only
        exact mul_nonneg hr.le
          (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos, hθ.2]))⟩)
  obtain ⟨B₂, hB₂⟩ :=
    (isCompact_Icc (a := Real.pi / 4) (b := 7 * Real.pi / 4)).exists_bound_of_continuousOn
      (hv_smooth.continuousOn.comp hpolar_cont.continuousOn
        fun θ hθ hmem ↦ by
          obtain ⟨hx0, hx1⟩ := mem_halfLineSlit_iff.mp hmem
          rw [polarPoint_apply_zero] at hx0
          rw [polarPoint_apply_one] at hx1
          have hcos0 : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right hx0 hr
          have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp hx1).resolve_left hr.ne'
          rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
          have hk_lt : (0 : ℤ) < k := by
            have : (0 : ℝ) < (k : ℝ) * Real.pi := by linarith [Real.pi_pos, hθ.1]
            exact Int.cast_pos.mp (pos_of_mul_pos_left this Real.pi_pos.le)
          have hk_lt2 : k < 2 := by
            have : (k : ℝ) * Real.pi < 2 * Real.pi := by linarith [Real.pi_pos, hθ.2]
            exact Int.cast_lt.mp (lt_of_mul_lt_mul_right this Real.pi_pos.le)
          have hk1 : k = 1 := by omega
          subst hk1
          simp only [Int.cast_one, one_mul] at hk
          rw [← hk, Real.cos_pi] at hcos0
          linarith)
  obtain ⟨B₃, hB₃⟩ :=
    (isCompact_Icc (a := 7 * Real.pi / 4) (b := 2 * Real.pi)).exists_bound_of_continuousOn
      (hv_lower.comp hpolar_cont.continuousOn
        fun θ hθ ↦ ⟨by
          rw [polarPoint_apply_zero]; dsimp only
          have hcos_eq : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
            rw [Real.cos_two_pi_sub]
          rw [hcos_eq]
          exact mul_pos hr (hcos_quarter.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi
            (by linarith [hθ.2]) (by linarith [Real.pi_pos])
            (by linarith [hθ.1, Real.pi_pos]))),
          by
          rw [polarPoint_apply_one]; dsimp only
          have hsin_eq : Real.sin θ = -Real.sin (2 * Real.pi - θ) := by
            rw [Real.sin_two_pi_sub, neg_neg]
          rw [hsin_eq]
          exact mul_nonpos_of_nonneg_of_nonpos hr.le (neg_nonpos.mpr
            (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
              (by linarith [hθ.1, Real.pi_pos])))⟩)
  let B : ℝ := max B₁ 0 + max B₂ 0 + max B₃ 0
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    linarith [le_max_right B₁ 0, le_max_right B₂ 0, le_max_right B₃ 0]
  have hbound : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      ‖v (ofComplex (circleMap 0 r θ))‖ ≤ B := by
    rw [Measure.restrict_congr_set hae,
      ae_restrict_iff' (isOpen_Ioo.union isOpen_Ioo).measurableSet]
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [← polarPoint_def (r, θ)]
    have hθI : θ ∈ Icc 0 (2 * Real.pi) := by
      rcases hθ with h1 | h2
      · exact ⟨h1.1.le, h1.2.le.trans (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Real.pi_pos, h2.1], h2.2.le⟩
    rcases le_or_gt θ (Real.pi / 4) with h1 | h1
    · have hsnz : polarPoint (r, θ) 1 ≠ 0 := by
        rcases hθ with h1' | h2'
        · rw [polarPoint_apply_one]
          exact mul_ne_zero hr.ne' (Real.sin_pos_of_pos_of_lt_pi h1'.1 h1'.2).ne'
        · linarith [Real.pi_pos, h2'.1]
      have heq : v (polarPoint (r, θ)) = upperSlitExt v vPlus (polarPoint (r, θ)) :=
        (upperSlitExt_of_ne hsnz).symm
      have hle : ‖v (polarPoint (r, θ))‖ ≤ max B₁ 0 :=
        heq ▸ (hB₁ θ ⟨hθI.1, h1⟩).trans (le_max_left _ _)
      dsimp [B]; linarith [le_max_right B₂ 0, le_max_right B₃ 0]
    · rcases le_or_gt θ (7 * Real.pi / 4) with h2 | h2
      · have hle : ‖v (polarPoint (r, θ))‖ ≤ max B₂ 0 :=
          (hB₂ θ ⟨h1.le, h2⟩).trans (le_max_left _ _)
        dsimp [B]; linarith [le_max_right B₁ 0, le_max_right B₃ 0]
      · have hsnz : polarPoint (r, θ) 1 ≠ 0 := by
          rcases hθ with h1' | h2'
          · linarith [Real.pi_pos, h1'.2]
          · rw [polarPoint_apply_one]
            have hsin_neg : Real.sin θ < 0 := by
              have h := Real.sin_neg_of_neg_of_neg_pi_lt (x := θ - 2 * Real.pi)
                (by linarith [h2'.2]) (by linarith [h2'.1])
              simpa [Real.sin_sub_two_pi] using h
            exact mul_ne_zero hr.ne' hsin_neg.ne
        have heq : v (polarPoint (r, θ)) = lowerSlitExt v vMinus (polarPoint (r, θ)) :=
          (lowerSlitExt_of_ne hsnz).symm
        have hle : ‖v (polarPoint (r, θ))‖ ≤ max B₃ 0 :=
          heq ▸ (hB₃ θ ⟨h2.le, hθI.2⟩).trans (le_max_left _ _)
        dsimp [B]; linarith [le_max_right B₁ 0, le_max_right B₂ 0]
  refine ⟨B, hB_nn, haesm_v, hbound, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := r * B ^ 2)).mono'
      ((haesm_v.norm.pow 2).const_mul r) ?_
    filter_upwards [hbound] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hB_nn])) hr.le
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := r * B)).mono'
      (haesm_v.norm.const_mul r) ?_
    filter_upwards [hbound] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left hθ hr.le

/-- Quantitative annulus-to-circle Green bound for $\langle v, \nabla \psi \rangle$: for a steady
slit vortex sheet `v` with vanishing normal trace $v^+_2(s) = 0$ along $(0, \infty)$ and a test
function $\psi \in \mathcal{D}(\mathbb{R}^2, \mathbb{R})$ supported in $B(0, R)$ with
$|\psi| \le M_\psi$, for every $0 < r < R$,
$$\left|\int_{B(0, R) \setminus \overline{B(0, r)}} \langle v(x), \nabla \psi(x) \rangle\,dx\right|
  \le M_\psi \left(\int_0^{2\pi} r \|v(r e^{i\theta})\|^2\,d\theta + 2\pi r\right).$$ -/
theorem abs_integral_annulus_inner_gradient_le
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vPlus vMinus : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hsheet : SlitVortexSheet v vPlus vMinus)
    (hv_norm_match : ∀ s > 0, vPlus s 1 = 0)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 2))), ℝ))
    {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (htsupp_R : tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.ball 0 R)
    {M_ψ : ℝ} (hM_ψ : ∀ x, |ψ x| ≤ M_ψ) :
    |∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r,
        ⟪v x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ| ≤
      M_ψ * ((∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2) + 2 * Real.pi * r) := by
  obtain ⟨hv_smooth, hv_dc, hv_upper, hv_lower, hv_eq_norm, hv_loc, _⟩ :=
    (slitVortexSheet_iff _ _ _).mp hsheet
  have hM_ψ_nn : 0 ≤ M_ψ := (abs_nonneg (ψ 0)).trans (hM_ψ 0)
  have hR_pos : 0 < R := hr.trans hrR
  let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ ψ x • v x
  let GPlus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ψ !₂[s, 0] • vPlus s
  let GMinus : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ ψ !₂[s, 0] • vMinus s
  have hG_smooth : ContDiffOn ℝ 1 G halfLineSlitᶜ :=
    (ψ.contDiff.of_le (by simp)).contDiffOn.smul (hv_smooth.of_le (by simp))
  have hG_upper : ContinuousOn (upperSlitExt G GPlus) {x | 0 < x 0 ∧ 0 ≤ x 1} := by
    have heq : EqOn (upperSlitExt G GPlus)
        (fun x ↦ ψ x • upperSlitExt v vPlus x) {x | 0 < x 0 ∧ 0 ≤ x 1} := by
      intro x _
      dsimp only
      by_cases hx1 : x 1 = 0
      · have hxeq : x = !₂[x 0, 0] := euclideanFinTwo_ext rfl hx1
        rw [upperSlitExt_of_zero hx1, upperSlitExt_of_zero hx1]
        dsimp only [GPlus]
        rw [← hxeq]
      · rw [upperSlitExt_of_ne hx1, upperSlitExt_of_ne hx1]
    exact (ψ.continuous.continuousOn.smul hv_upper).congr heq
  have hG_lower : ContinuousOn (lowerSlitExt G GMinus) {x | 0 < x 0 ∧ x 1 ≤ 0} := by
    have heq : EqOn (lowerSlitExt G GMinus)
        (fun x ↦ ψ x • lowerSlitExt v vMinus x) {x | 0 < x 0 ∧ x 1 ≤ 0} := by
      intro x _
      dsimp only
      by_cases hx1 : x 1 = 0
      · have hxeq : x = !₂[x 0, 0] := euclideanFinTwo_ext rfl hx1
        rw [lowerSlitExt_of_zero hx1, lowerSlitExt_of_zero hx1]
        dsimp only [GMinus]
        rw [← hxeq]
      · rw [lowerSlitExt_of_ne hx1, lowerSlitExt_of_ne hx1]
    exact (ψ.continuous.continuousOn.smul hv_lower).congr heq
  have hG_supp : ∀ x, R ≤ ‖x‖ → G x = 0 := by
    intro x hxR
    have hx_not : x ∉ tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      intro hx
      have hb := htsupp_R hx
      rw [Metric.mem_ball, dist_zero_right] at hb
      linarith
    simp [G, image_eq_zero_of_notMem_tsupport hx_not]
  have hG_slit_supp : ∀ s ≥ R, GPlus s = 0 ∧ GMinus s = 0 := by
    intro s hsR
    have hx_not : (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) ∉
        tsupport (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      intro hx
      have hb := htsupp_R hx
      rw [Metric.mem_ball, dist_zero_right, norm_finTwo_fst, abs_of_nonneg (hR_pos.le.trans hsR)]
        at hb
      linarith
    simp [GPlus, GMinus, image_eq_zero_of_notMem_tsupport hx_not]
  let I_inc : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ⟪v x, ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ
  have hint_inc : IntegrableOn I_inc
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r) := by
    have hgrad_cont : Continuous (∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
      have heq : ∇ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) =
          fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
            (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) x) := rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        (ψ.contDiff.continuous_fderiv (by simp))
    let hcb : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
      isCompact_closedBall 0 R
    obtain ⟨M_g0, hM_g0⟩ := hcb.exists_bound_of_continuousOn hgrad_cont.continuousOn
    let M_g : ℝ := max M_g0 0
    have hM_g_nn : 0 ≤ M_g := le_max_right _ _
    have hv_aesm : AEStronglyMeasurable v
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
      (aestronglyMeasurable_of_continuousOn_halfLineSlit_compl hv_smooth.continuousOn).mono_measure
        Measure.restrict_le_self
    have haesm : AEStronglyMeasurable I_inc
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
      continuous_inner.comp_aestronglyMeasurable (hv_aesm.prodMk hgrad_cont.aestronglyMeasurable)
    have hdom : IntegrableOn (fun x ↦ M_g * (‖v x‖ ^ 2 + 1))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
      ((hv_loc.integrableOn_isCompact hcb).add
        (integrableOn_const (hs := hcb.measure_lt_top.ne))).const_mul M_g
    have hint_closed : IntegrableOn I_inc
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
      refine hdom.mono' haesm ?_
      rw [ae_restrict_iff' measurableSet_closedBall]
      refine Eventually.of_forall fun x hx ↦ ?_
      rw [Real.norm_eq_abs]
      have h1 : |I_inc x| ≤ ‖v x‖ * M_g :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hM_g0 x hx).trans (le_max_left _ _)) (norm_nonneg _))
      have h2 : ‖v x‖ ≤ ‖v x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖v x‖ - 1)]
      calc |I_inc x|
          ≤ ‖v x‖ * M_g := h1
        _ ≤ (‖v x‖ ^ 2 + 1) * M_g := mul_le_mul_of_nonneg_right h2 hM_g_nn
        _ = M_g * (‖v x‖ ^ 2 + 1) := by ring
    exact hint_closed.mono_set (Set.sdiff_subset.trans Metric.ball_subset_closedBall)
  have hmeas_ann : MeasurableSet
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hae_div : (TauCeti.PDE.pointwiseDiv G) =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r)] I_inc := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hmeas_ann]
    filter_upwards [ae_mem_halfLineSlit_compl] with x hx _
    exact pointwiseDiv_smul_testFunction ψ
      ((hv_smooth.differentiableOn (by simp)).differentiableAt
        (isOpen_halfLineSlit_compl.mem_nhds hx)) (hv_dc x hx).1
  have hG_div_int : IntegrableOn (TauCeti.PDE.pointwiseDiv G)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r) :=
    hint_inc.congr hae_div.symm
  change |∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, I_inc x| ≤ _
  rw [MeasureTheory.integral_congr_ae hae_div.symm,
    integral_annulus_pointwiseDiv_eq hr hrR
      hG_smooth hG_upper hG_lower hG_supp hG_slit_supp hG_div_int]
  have hslit0 : (∫ s in Ioi r, (GPlus s 1 - GMinus s 1)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs_pos : 0 < s := hr.trans (mem_Ioi.mp hs)
    have hvm : vMinus s 1 = 0 := (hv_eq_norm s hs_pos).symm.trans (hv_norm_match s hs_pos)
    simp [GPlus, GMinus, hv_norm_match s hs_pos, hvm]
  rw [hslit0, sub_zero]
  obtain ⟨B, _, haesm_v, hbound_v, hint2, _⟩ :=
    integrableOn_circle_v_and_norm_sq hsheet hr
  have hx_cont : Continuous (fun θ ↦ ofComplex (circleMap 0 r θ)) := by
    have h : (fun θ ↦ ofComplex (circleMap 0 r θ)) = fun θ ↦ polarPoint (r, θ) :=
      funext fun θ ↦ (polarPoint_def (r, θ)).symm
    rw [h]; exact contDiff_polarPoint.continuous.comp (continuous_const.prodMk continuous_id)
  have he_cont : Continuous (fun θ ↦ ofComplex (circleMap 0 1 θ)) := by
    have h : (fun θ ↦ ofComplex (circleMap 0 1 θ)) = fun θ ↦ polarPoint (1, θ) :=
      funext fun θ ↦ (polarPoint_def (1, θ)).symm
    rw [h]; exact contDiff_polarPoint.continuous.comp (continuous_const.prodMk continuous_id)
  have hint_lhs : IntervalIntegrable (fun θ ↦
      r * ⟪G (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ)
      volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    have haesm_G : AEStronglyMeasurable (fun θ ↦ G (ofComplex (circleMap 0 r θ)))
        (volume.restrict (Ioc 0 (2 * Real.pi))) :=
      (ψ.continuous.comp hx_cont).aestronglyMeasurable.smul haesm_v
    have haesm : AEStronglyMeasurable (fun θ ↦
        r * ⟪G (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ)
        (volume.restrict (Ioc 0 (2 * Real.pi))) :=
      (continuous_inner.comp_aestronglyMeasurable
        (haesm_G.prodMk he_cont.neg.aestronglyMeasurable)).const_mul r
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := M_ψ * (r * B))).mono' haesm ?_
    filter_upwards [hbound_v] with θ hθ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr]
    have he_norm : ‖-ofComplex (circleMap 0 1 θ)‖ = 1 := by
      rw [norm_neg, norm_ofComplex, norm_circleMap_zero, abs_one]
    have hψ_le : |ψ (ofComplex (circleMap 0 r θ))| ≤ M_ψ := hM_ψ _
    have hinner : |⟪G (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ| ≤
        M_ψ * B := by
      dsimp only [G]
      rw [inner_smul_left, RCLike.conj_to_real, abs_mul]
      have h2 : |⟪v (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ| ≤ B := by
        simpa [he_norm] using (abs_real_inner_le_norm (v (ofComplex (circleMap 0 r θ)))
          (-ofComplex (circleMap 0 1 θ))).trans
          (mul_le_mul_of_nonneg_right hθ (by simp [he_norm]))
      exact mul_le_mul hψ_le h2 (abs_nonneg _) hM_ψ_nn
    calc r * |⟪G (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ|
        ≤ r * (M_ψ * B) := mul_le_mul_of_nonneg_left hinner hr.le
      _ = M_ψ * (r * B) := by ring
  have hr_const_int : IntervalIntegrable (fun _ : ℝ ↦ r) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hr_const_eq : (∫ _ in (0 : ℝ)..(2 * Real.pi), r) = 2 * Real.pi * r := by
    simp [mul_comm]
  rw [← hr_const_eq, ← intervalIntegral.integral_add hint2 hr_const_int,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
  refine intervalIntegral.integral_mono_on (by positivity)
    hint_lhs.abs ((hint2.add hr_const_int).const_mul M_ψ) fun θ _ ↦ ?_
  rw [abs_mul, abs_of_pos hr]
  have he_norm : ‖-ofComplex (circleMap 0 1 θ)‖ = 1 := by
    rw [norm_neg, norm_ofComplex, norm_circleMap_zero, abs_one]
  have hψ_le : |ψ (ofComplex (circleMap 0 r θ))| ≤ M_ψ := hM_ψ _
  have hinner : |⟪G (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ| ≤
      M_ψ * ‖v (ofComplex (circleMap 0 r θ))‖ := by
    dsimp only [G]
    rw [inner_smul_left, RCLike.conj_to_real, abs_mul]
    have h2 : |⟪v (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ| ≤
        ‖v (ofComplex (circleMap 0 r θ))‖ := by
      simpa [he_norm] using abs_real_inner_le_norm (v (ofComplex (circleMap 0 r θ)))
        (-ofComplex (circleMap 0 1 θ))
    exact mul_le_mul hψ_le h2 (abs_nonneg _) hM_ψ_nn
  have hsq : ‖v (ofComplex (circleMap 0 r θ))‖ ≤
      ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2 + 1 := by
    nlinarith [sq_nonneg (‖v (ofComplex (circleMap 0 r θ))‖ - 1)]
  calc r * |⟪G (ofComplex (circleMap 0 r θ)), -ofComplex (circleMap 0 1 θ)⟫_ℝ|
      ≤ r * (M_ψ * ‖v (ofComplex (circleMap 0 r θ))‖) :=
        mul_le_mul_of_nonneg_left hinner hr.le
    _ ≤ r * (M_ψ * (‖v (ofComplex (circleMap 0 r θ))‖ ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hM_ψ_nn) hr.le
    _ = M_ψ * (r * ‖v (ofComplex (circleMap 0 r θ))‖ ^ 2 + r) := by ring

end Papers.arxiv_2305_15356
