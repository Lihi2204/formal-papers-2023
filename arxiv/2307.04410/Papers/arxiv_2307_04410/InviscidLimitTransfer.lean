module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi C. Berselli, Stefanos Georgiadis,
   "Three results on the Energy conservation for the 3D Euler equations", arXiv:2307.04410,
   https://arxiv.org/abs/2307.04410, DOI: https://doi.org/10.1007/s00030-024-00924-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04410.InviscidLimitExtraction
public import Papers.arxiv_2307_04410.WeaklyContinuousEuler

import PaperLib.Analysis.Sobolev.BanachAubinLions
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Inviscid Limit Convergence Transfer to Weak Euler Solutions and Energy Conservation

Upgrades space-time $L^2((0, T) \times \mathbb{T}^3)$ convergence of Leray–Hopf Navier–Stokes
weak solutions to strong $L^p(0, T; H)$ convergence for all $1 \le p < \infty$, passes the weak PDE
formulation and fixed-$\varepsilon$ mollified commutator integrals to the limit, and combines with
the weakly continuous Euler representative to establish energy conservation at every $t \in [0, T]$.

## Source correspondence

* Section 4 (`main.tex`, lines 789–808):
  `tendsto_LpH_of_tendsto_spaceTime_L2`, `isWeakEulerSolution_of_lerayHopf_tendsto`,
  `tendsto_commutator_integral_of_tendsto_spaceTime_L2`,
  `lerayHopf_inviscid_limit_of_equiconvergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Space-Time $L^p(0, T; H)$ Convergence Upgrade -/

/-- Strong $L^2((0, T) \times \mathbb{T}^3)$ convergence of uniformly $L^\infty(0, T; H)$-bounded
vector fields upgrades to strong $L^p(0, T; H)$ convergence for every $1 \le p < \infty$. -/
theorem tendsto_LpH_of_tendsto_spaceTime_L2 {T C₀ : ℝ}
    {u : ℕ → ℝ → Torus3 → Vec3} {u_lim : ℝ → Torus3 → Vec3}
    (hu_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (u n))
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hlim_meas : AEStronglyMeasurable (Function.uncurry u_lim)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hu_bd : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (u n t) ∧ ∫ z, ‖u n t z‖ ^ 2 ∂μT ≤ C₀)
    (htend2 : Tendsto (fun n ↦ eLpNorm (fun p : ℝ × Torus3 ↦
        u n p.1 p.2 - u_lim p.1 p.2) 2 ((volume.restrict (Set.Ioo 0 T)).prod μT))
      atTop (𝓝 0))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) :
    Tendsto (fun n ↦ eLpNorm (fun t ↦ Real.sqrt (∫ z, ‖u n t z - u_lim t z‖ ^ 2 ∂μT))
        p (volume.restrict (Set.Ioo 0 T)))
      atTop (𝓝 0) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hlim_bd := memDivFreeH_and_l2_bd_of_tendsto_spaceTime_L2 hu_meas hlim_meas hu_bd htend2
  let d (n : ℕ) (t : ℝ) : ℝ := Real.sqrt (∫ z, ‖u n t z - u_lim t z‖ ^ 2 ∂μT)
  have hd_meas (n : ℕ) : AEStronglyMeasurable (d n) μI :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      ((((hu_meas n).sub hlim_meas).norm.pow 2).integral_prod_right')
  have hd_tend2 : Tendsto (fun n ↦ eLpNorm (d n) 2 μI) atTop (𝓝 0) := by
    have heq (n : ℕ) : eLpNorm (d n) 2 μI =
        eLpNorm (fun p : ℝ × Torus3 ↦ u n p.1 p.2 - u_lim p.1 p.2) 2 (μI.prod μT) := by
      have h_int_ae : ∀ᵐ t ∂μI,
          ‖d n t‖ₑ ^ (2 : ℝ) = ∫⁻ z : Torus3, ‖u n t z - u_lim t z‖ₑ ^ (2 : ℝ) ∂μT := by
        filter_upwards [hu_bd n, hlim_bd] with t ⟨ht1, _⟩ ⟨ht2, _⟩
        have hsub2 : MemLp (fun z ↦ u n t z - u_lim t z) 2 μT := ht1.memLp.sub ht2.memLp
        rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          ofReal_integral_eq_lintegral_ofReal (hsub2.integrable_norm_pow two_ne_zero)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun z ↦ ?_
        rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hprod_eq :
          (∫⁻ p : ℝ × Torus3, ‖u n p.1 p.2 - u_lim p.1 p.2‖ₑ ^ (2 : ℝ) ∂(μI.prod μT)) =
            ∫⁻ t, ∫⁻ z : Torus3, ‖u n t z - u_lim t z‖ₑ ^ (2 : ℝ) ∂μT ∂μI := by
        simpa only [] using lintegral_prod
          (fun p : ℝ × Torus3 ↦ ‖u n p.1 p.2 - u_lim p.1 p.2‖ₑ ^ (2 : ℝ))
          (((hu_meas n).sub hlim_meas).eNorm.pow_const 2)
      have hdiff_meas :
          AEStronglyMeasurable (fun p : ℝ × Torus3 ↦ u n p.1 p.2 - u_lim p.1 p.2)
            (μI.prod μT) := (hu_meas n).sub hlim_meas
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hd_meas n),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdiff_meas,
        ENNReal.toReal_ofNat, lintegral_congr_ae h_int_ae, ← hprod_eq]
    exact htend2.congr fun n ↦ (heq n).symm
  let M : ℝ := 2 * Real.sqrt (max C₀ 0)
  have hd_inf (n : ℕ) : eLpNorm (d n) ⊤ μI ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top (hd_meas n)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hu_bd n, hlim_bd] with t ⟨ht1, hbd1⟩ ⟨ht2, hbd2⟩
    rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    have hi1 : Integrable (fun z ↦ 2 * ‖u n t z‖ ^ 2) μT :=
      (ht1.memLp.integrable_norm_pow two_ne_zero).const_mul 2
    have hi2 : Integrable (fun z ↦ 2 * ‖u_lim t z‖ ^ 2) μT :=
      (ht2.memLp.integrable_norm_pow two_ne_zero).const_mul 2
    calc ∫ z, ‖u n t z - u_lim t z‖ ^ 2 ∂μT
        ≤ ∫ z, (2 * ‖u n t z‖ ^ 2 + 2 * ‖u_lim t z‖ ^ 2) ∂μT := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (hi1.add hi2) (Eventually.of_forall fun z ↦ ?_)
          have htri : ‖u n t z - u_lim t z‖ ≤ ‖u n t z‖ + ‖u_lim t z‖ := norm_sub_le _ _
          nlinarith [norm_nonneg (u n t z - u_lim t z),
            sq_nonneg (‖u n t z‖ - ‖u_lim t z‖)]
      _ = 2 * (∫ z, ‖u n t z‖ ^ 2 ∂μT) + 2 * (∫ z, ‖u_lim t z‖ ^ 2 ∂μT) := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * max C₀ 0 + 2 * max C₀ 0 := by linarith [le_max_left C₀ 0]
      _ = M ^ 2 := by
          dsimp only [M]; rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]; ring
  simpa only [sub_zero] using TauCeti.tendsto_eLpNorm_of_tendsto_eLpNorm_two_of_eLpNorm_le
    hp1 (lt_top_iff_ne_top.2 hp_top) (u := d) (u_lim := fun _ ↦ 0)
    (by simpa only [sub_zero] using hd_tend2) ENNReal.ofReal_ne_top hd_inf (by simp)

/-! ### 2. Weak Formulation Passage to the Inviscid Limit -/

private lemma continuous_prod_torus_of_continuous_lift {F : Type*} [TopologicalSpace F]
    {f : ℝ → Torus3 → F} (hf : Continuous fun p : ℝ × Vec3 ↦ f p.1 (toTorus3 p.2)) :
    Continuous fun p : ℝ × Torus3 ↦ f p.1 p.2 := by
  rw [continuous_iff_continuousAt]; intro ⟨t₀, z₀⟩
  have hp0 : principalLift (0 : Torus3) = 0 := by
    rw [← principalLift_toTorus3_of_norm_lt_pi (y := 0) (by simpa using Real.pi_pos), map_zero]
  have harg : ContinuousAt
      (fun p : ℝ × Torus3 ↦ (p.1, principalLift z₀ + principalLift (p.2 - z₀))) (t₀, z₀) := by
    refine continuousAt_fst.prodMk (continuousAt_const.add (Metric.continuousAt_iff.2 fun η hη ↦
      ⟨η / (2 * Real.pi * Real.sqrt 3 + 1), div_pos hη (by positivity), fun p hp ↦ ?_⟩))
    rw [sub_self, hp0, dist_zero_right]
    have hd : ‖p.2 - z₀‖ < η / (2 * Real.pi * Real.sqrt 3 + 1) := by
      simpa [Prod.dist_eq, dist_eq_norm] using (max_lt_iff.1 (Metric.mem_ball.1 hp)).2
    calc ‖principalLift (p.2 - z₀)‖ ≤ (2 * Real.pi * Real.sqrt 3 + 1) * ‖p.2 - z₀‖ :=
          (norm_principalLift_le _).trans (by gcongr; linarith)
      _ < _ := (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
  exact ((hf.continuousAt (x := (t₀, principalLift z₀))).comp_of_eq harg (by simp [hp0])).congr
    (Eventually.of_forall fun p ↦ by simp [map_add, toTorus3_principalLift])

private lemma continuous_testField_dt {T : ℝ} {φ : ℝ → Torus3 → Vec3}
    (hφ : IsTestFieldT T φ) :
    Continuous (fun p : ℝ × Torus3 ↦ deriv (fun s ↦ φ s p.2) p.1) := by
  obtain ⟨hφ_sm, -, -⟩ := isTestFieldT_iff.1 hφ
  have hderiv_lift (t : ℝ) (x : Vec3) : deriv (fun s ↦ φ s (toTorus3 x)) t =
      fderiv ℝ (fun q : ℝ × Vec3 ↦ φ q.1 (toTorus3 q.2)) (t, x) (1, 0) :=
    (((hφ_sm.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t
      (show HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Vec3)) t from
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  refine continuous_prod_torus_of_continuous_lift (f := fun t z ↦ deriv (fun s ↦ φ s z) t) ?_
  simp_rw [hderiv_lift]
  exact (ContinuousLinearMap.apply ℝ Vec3 (1, 0)).continuous.comp
    (hφ_sm.continuous_fderiv (by simp))

private lemma continuous_testField_grad {T : ℝ} {φ : ℝ → Torus3 → Vec3}
    (hφ : IsTestFieldT T φ) :
    Continuous (fun p : ℝ × Torus3 ↦ torusSpatialGrad (φ p.1) p.2) := by
  obtain ⟨hφ_sm, -, -⟩ := isTestFieldT_iff.1 hφ
  refine continuous_prod_torus_of_continuous_lift (f := fun t z ↦ torusSpatialGrad (φ t) z) ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × Fin 3 ↦ ℝ)).symm.continuous.comp ?_
  refine continuous_pi fun q ↦ ?_
  let projq : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) q.1
  have heval (p : ℝ × Vec3) :
      torusSpatialGrad (φ p.1) (toTorus3 p.2) q =
        fderiv ℝ (projq ∘ fun r : ℝ × Vec3 ↦ φ r.1 (toTorus3 r.2)) p
          (0, EuclideanSpace.single q.2 (1 : ℝ)) := by
    rw [torusSpatialGrad_apply, torusPartialDeriv_def]
    let g : Vec3 → ℝ × Vec3 := fun h ↦ (p.1, p.2 + h)
    have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ ℝ Vec3) 0 := by
      have hg1 : HasFDerivAt (fun _ : Vec3 ↦ p.1) (0 : Vec3 →L[ℝ] ℝ) 0 := hasFDerivAt_const _ _
      have hg2 : HasFDerivAt (fun h : Vec3 ↦ p.2 + h) (ContinuousLinearMap.id ℝ Vec3) 0 :=
        (hasFDerivAt_id 0).const_add p.2
      exact hg1.prodMk hg2
    have hcomp :
        (fun h : Vec3 ↦ φ p.1 (toTorus3 p.2 + toTorus3 h) q.1) =
          (projq ∘ fun r : ℝ × Vec3 ↦ φ r.1 (toTorus3 r.2)) ∘ g := by
      ext h; simp [g, projq, map_add]
    rw [hcomp]
    have hfd := ((projq.contDiff.comp hφ_sm).differentiable (by simp)
      (g 0)).hasFDerivAt.comp 0 hg
    rw [show g 0 = p by simp [g]] at hfd
    rw [hfd.fderiv]; rfl
  simp_rw [heval]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), EuclideanSpace.single q.2 (1 : ℝ))).continuous.comp
    ((projq.contDiff.comp hφ_sm).continuous_fderiv (by simp))

/-- Any sequence of Leray–Hopf weak solutions to the 3D Navier–Stokes equations with
positive viscosities $\nu_n \to 0$ and strong $L^2((0, T) \times \mathbb{T}^3)$ convergence
to $v_{\lim}$ yields a weak solution to the 3D Euler equations. -/
theorem isWeakEulerSolution_of_lerayHopf_tendsto {T : ℝ} (hT : 0 < T) {v₀ : Torus3 → Vec3}
    {νs : ℕ → ℝ} (hν_pos : ∀ n, 0 < νs n) (hν_tend : Tendsto νs atTop (𝓝 0))
    {v : ℕ → ℝ → Torus3 → Vec3} (hv : ∀ n, IsLerayHopfWeakSolution T (νs n) v₀ (v n))
    {v_lim : ℝ → Torus3 → Vec3}
    (hlim_meas : AEStronglyMeasurable (Function.uncurry v_lim)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (htend2 : Tendsto (fun n ↦ eLpNorm (fun p : ℝ × Torus3 ↦
        v n p.1 p.2 - v_lim p.1 p.2) 2 ((volume.restrict (Set.Ioo 0 T)).prod μT))
      atTop (𝓝 0)) :
    IsWeakEulerSolution T v₀ v_lim := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let C₀ : ℝ := ∫ z, ‖v₀ z‖ ^ 2 ∂μT
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hv₀_df : MemDivFreeH v₀ := (isLerayHopfWeakSolution_iff.1 (hv 0)).1
  have hv_bd (n : ℕ) := lerayHopf_ae_l2_le (hν_pos n).le (hv n)
  have hv_meas (n : ℕ) := (isLerayHopfWeakSolution_iff.1 (hv n)).2.1
  have hlim_bd := memDivFreeH_and_l2_bd_of_tendsto_spaceTime_L2 hv_meas hlim_meas hv_bd htend2
  have hv_mem (n : ℕ) : MemLp (Function.uncurry (v n)) 2 (μI.prod μT) :=
    memLp_prod_two_of_ae_l2_le (hv_meas n) ((hv_bd n).mono fun _ h ↦ h.1.memLp)
      ((hv_bd n).mono fun _ h ↦ h.2)
  have hlim_mem : MemLp (Function.uncurry v_lim) 2 (μI.prod μT) :=
    memLp_prod_two_of_ae_l2_le hlim_meas (hlim_bd.mono fun _ h ↦ h.1.memLp)
      (hlim_bd.mono fun _ h ↦ h.2)
  refine isWeakEulerSolution_iff.2 ⟨hv₀_df, hlim_meas, ⟨C₀, hlim_bd⟩, fun φ hφ ↦ ?_⟩
  have hdt_cont := continuous_testField_dt hφ
  have hgr_cont := continuous_testField_grad hφ
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (Set.univ : Set Torus3))
    ).exists_bound_of_continuousOn hdt_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (Set.univ : Set Torus3))
    ).exists_bound_of_continuousOn hgr_cont.continuousOn
  let M_dt : ℝ := max M₁ 0; let M_gr : ℝ := max M₂ 0
  have hM_dt (t : ℝ) (ht : t ∈ Set.Ioo 0 T) (z : Torus3) :
      ‖deriv (fun s ↦ φ s z) t‖ ≤ M_dt :=
    (hM₁ (t, z) ⟨Set.Ioo_subset_Icc_self ht, Set.mem_univ _⟩).trans (le_max_left _ _)
  have hM_gr (t : ℝ) (ht : t ∈ Set.Ioo 0 T) (z : Torus3) :
      ‖torusSpatialGrad (φ t) z‖ ≤ M_gr :=
    (hM₂ (t, z) ⟨Set.Ioo_subset_Icc_self ht, Set.mem_univ _⟩).trans (le_max_left _ _)
  let K_prod := μI.prod μT
  have hK_fin : IsFiniteMeasure K_prod := inferInstance
  have h_prod_int (w : ℝ → Torus3 → Vec3)
      (hw_mem : MemLp (Function.uncurry w) 2 K_prod) :
      Integrable (fun p : ℝ × Torus3 ↦
        ⟪w p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
          ⟪outerVec3 (w p.1 p.2) (w p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) K_prod := by
    have hi1 : Integrable (fun p : ℝ × Torus3 ↦ ⟪w p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ)
        K_prod := by
      refine ((hw_mem.integrable one_le_two).norm.const_mul M_dt).mono'
        (hw_mem.aestronglyMeasurable.inner hdt_cont.aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      rw [Real.norm_eq_abs, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hM_dt p.1 hp p.2) (norm_nonneg _))
    have hi2 : Integrable (fun p : ℝ × Torus3 ↦
        ⟪outerVec3 (w p.1 p.2) (w p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) K_prod := by
      refine ((hw_mem.integrable_norm_pow two_ne_zero).const_mul M_gr).mono'
        ((continuous_outerVec3.comp_aestronglyMeasurable
          (hw_mem.aestronglyMeasurable.prodMk hw_mem.aestronglyMeasurable)).inner
            hgr_cont.aestronglyMeasurable) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)]
        with p hp
      rw [Real.norm_eq_abs, mul_comm]
      exact (abs_inner_outerVec3_le _ _ _).trans
        (by rw [← sq]; exact mul_le_mul_of_nonneg_left (hM_gr p.1 hp p.2) (sq_nonneg _))
    exact hi1.add hi2
  have hK_real : K_prod.real Set.univ = T * μT.real Set.univ := by
    dsimp only [K_prod]
    rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def, show μI.real Set.univ = T by
        rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hT.le]]
  let lhs_n (n : ℕ) : ℝ := ∫ t in Set.Ioo 0 T, ∫ z,
    (⟪v n t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
      ⟪outerVec3 (v n t z) (v n t z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT
  let lhs_lim : ℝ := ∫ t in Set.Ioo 0 T, ∫ z,
    (⟪v_lim t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
      ⟪outerVec3 (v_lim t z) (v_lim t z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT
  have hdiff_tend : Tendsto (fun n ↦ |lhs_n n - lhs_lim|) atTop (𝓝 0) := by
    have hprod_sq_le {w : ℝ → Torus3 → Vec3} (hw_mem : MemLp (Function.uncurry w) 2 K_prod)
        (hw_bd : ∀ᵐ t ∂μI, MemDivFreeH (w t) ∧ ∫ z, ‖w t z‖ ^ 2 ∂μT ≤ C₀) :
        (eLpNorm (Function.uncurry w) 2 K_prod).toReal ≤ Real.sqrt (T * C₀) := by
      have hsq_eq : (eLpNorm (Function.uncurry w) 2 K_prod).toReal ^ 2 =
          ∫ p : ℝ × Torus3, ‖Function.uncurry w p‖ ^ 2 ∂K_prod := by
        have hp : eLpNorm (Function.uncurry w) 2 K_prod ^ (2 : ℝ) =
            ENNReal.ofReal (∫ p : ℝ × Torus3, ‖Function.uncurry w p‖ ^ 2 ∂K_prod) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              hw_mem.aestronglyMeasurable,
            show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.rpow_mul,
            one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
            ofReal_integral_eq_lintegral_ofReal (hw_mem.integrable_norm_pow two_ne_zero)
              (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact lintegral_congr fun p ↦ by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
        rw [← ENNReal.toReal_pow, ← ENNReal.rpow_two, hp,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
      rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [integral_prod (fun p : ℝ × Torus3 ↦ ‖Function.uncurry w p‖ ^ 2)
        (hw_mem.integrable_norm_pow two_ne_zero)]
      calc ∫ t, ∫ z, ‖w t z‖ ^ 2 ∂μT ∂μI
          ≤ ∫ _t, C₀ ∂μI := integral_mono_ae
            (hw_mem.integrable_norm_pow two_ne_zero).integral_prod_left (integrable_const C₀)
            (hw_bd.mono fun _ h ↦ h.2)
        _ = T * C₀ := by
            rw [integral_const, smul_eq_mul, Measure.real_def,
              show μI Set.univ = ENNReal.ofReal T by simp [μI, Real.volume_Ioo],
              ENNReal.toReal_ofReal hT.le]
    have hvn_norm (n : ℕ) := hprod_sq_le (hv_mem n) (hv_bd n)
    have hlim_norm := hprod_sq_le hlim_mem hlim_bd
    let C_lip : ℝ := M_dt * K_prod.real Set.univ ^ (1 / 2 : ℝ) + M_gr * (2 * Real.sqrt (T * C₀))
    have htend_rhs : Tendsto (fun n ↦ C_lip * (eLpNorm (fun p : ℝ × Torus3 ↦
        v n p.1 p.2 - v_lim p.1 p.2) 2 K_prod).toReal) atTop (𝓝 0) := by
      have ht := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend2)
      rw [Function.comp_def, ENNReal.toReal_zero] at ht
      simpa only [mul_zero] using ht.const_mul C_lip
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) htend_rhs
    have hin_n := h_prod_int (v n) (hv_mem n)
    have hin_lim := h_prod_int v_lim hlim_mem
    rw [show lhs_n n = ∫ p, (⟪v n p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
        ⟪outerVec3 (v n p.1 p.2) (v n p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) ∂K_prod from
        (integral_prod _ hin_n).symm,
      show lhs_lim = ∫ p, (⟪v_lim p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
        ⟪outerVec3 (v_lim p.1 p.2) (v_lim p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) ∂K_prod from
        (integral_prod _ hin_lim).symm,
      ← integral_sub hin_n hin_lim, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    let f_diff : ℝ × Torus3 → Vec3 := fun p ↦ v n p.1 p.2 - v_lim p.1 p.2
    have hdiff_mem : MemLp f_diff 2 K_prod := (hv_mem n).sub hlim_mem
    have hdiff_l1 : Integrable (fun p ↦ M_dt * ‖f_diff p‖) K_prod :=
      (hdiff_mem.integrable one_le_two).norm.const_mul M_dt
    have hprod_sum : MemLp (fun p : ℝ × Torus3 ↦ ‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) 2 K_prod :=
      (hv_mem n).norm.add hlim_mem.norm
    have hquad_l1 : Integrable (fun p : ℝ × Torus3 ↦
        M_gr * (‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖))) K_prod :=
      (memLp_one_iff_integrable.1 (hdiff_mem.norm.mul hprod_sum)).const_mul M_gr
    have hbound1 : ∫ p, ‖f_diff p‖ ∂K_prod ≤
        K_prod.real Set.univ ^ (1 / 2 : ℝ) * (eLpNorm f_diff 2 K_prod).toReal := by
      have h := hdiff_mem.integral_norm_le_mul_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      rw [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← ENNReal.toReal_rpow, ← Measure.real_def] at h
      exact h
    have hbound2 : ∫ p : ℝ × Torus3, ‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) ∂K_prod ≤
        (2 * Real.sqrt (T * C₀)) * (eLpNorm f_diff 2 K_prod).toReal := by
      have he_mul := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := K_prod) (p := 2)
        (q := 2) (r := 1) (f := f_diff) (g := fun p ↦ ‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖)
        (fun x y ↦ ‖x‖ * y) 1 ((continuous_norm.comp continuous_fst).mul continuous_snd)
        (Eventually.of_forall fun p ↦ by
          rw [norm_mul, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
            abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), NNReal.coe_one, one_mul])
        zero_lt_one
      simp only [one_mul, ENNReal.coe_one] at he_mul
      have h_int_enn : ∫⁻ p, ‖‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖)‖ₑ ∂K_prod ≤
          eLpNorm f_diff 2 K_prod * eLpNorm (fun p ↦ ‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) 2 K_prod :=
        (lintegral_eNorm_le_eLpNorm_one).trans he_mul
      have hsum_le : (eLpNorm (fun p : ℝ × Torus3 ↦
            ‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) 2 K_prod).toReal ≤ 2 * Real.sqrt (T * C₀) := by
        have h1 : eLpNorm (fun p : ℝ × Torus3 ↦ ‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) 2 K_prod ≤
            eLpNorm (Function.uncurry (v n)) 2 K_prod +
              eLpNorm (Function.uncurry v_lim) 2 K_prod := by
          refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_)
          · exact (eLpNorm_norm _ (hv_mem n).aestronglyMeasurable).le
          · exact (eLpNorm_norm _ hlim_mem.aestronglyMeasurable).le
        have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2
          ⟨(hv_mem n).eLpNorm_lt_top.ne, hlim_mem.eLpNorm_lt_top.ne⟩) h1
        rw [ENNReal.toReal_add (hv_mem n).eLpNorm_lt_top.ne hlim_mem.eLpNorm_lt_top.ne] at hr
        linarith [hvn_norm n, hlim_norm]
      have hne_rhs : (eLpNorm f_diff 2 K_prod *
          eLpNorm (fun p : ℝ × Torus3 ↦ ‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) 2 K_prod) ≠ ⊤ :=
        ENNReal.mul_ne_top hdiff_mem.eLpNorm_lt_top.ne hprod_sum.eLpNorm_lt_top.ne
      have hint_mul : Integrable (fun p : ℝ × Torus3 ↦
          ‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖)) K_prod :=
        memLp_one_iff_integrable.1 (hdiff_mem.norm.mul hprod_sum)
      have h_int_ofReal : ∫⁻ p, ‖‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖)‖ₑ ∂K_prod =
          ENNReal.ofReal (∫ p, ‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) ∂K_prod) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_mul
          (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _)
            (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
        exact lintegral_congr fun _ ↦ Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      rw [h_int_ofReal] at h_int_enn
      have hr2 := ENNReal.toReal_mono hne_rhs h_int_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
        mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))] at hr2
      calc ∫ p : ℝ × Torus3, ‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) ∂K_prod
          ≤ (eLpNorm f_diff 2 K_prod).toReal *
              (eLpNorm (fun p : ℝ × Torus3 ↦ ‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) 2 K_prod).toReal :=
            by simpa using hr2
        _ ≤ (eLpNorm f_diff 2 K_prod).toReal * (2 * Real.sqrt (T * C₀)) :=
            mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg
        _ = (2 * Real.sqrt (T * C₀)) * (eLpNorm f_diff 2 K_prod).toReal := mul_comm _ _
    calc ∫ p, ‖(⟪v n p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
          ⟪outerVec3 (v n p.1 p.2) (v n p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) -
          (⟪v_lim p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
          ⟪outerVec3 (v_lim p.1 p.2) (v_lim p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ)‖ ∂K_prod
        ≤ ∫ p, (M_dt * ‖f_diff p‖ +
            M_gr * (‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖))) ∂K_prod := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hdiff_l1.add hquad_l1) ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae
            (ae_restrict_mem measurableSet_Ioo)] with p hp
          have hlin : ⟪v n p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ -
              ⟪v_lim p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ =
              ⟪f_diff p, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ := (inner_sub_left _ _ _).symm
          have hquad : outerVec3 (v n p.1 p.2) (v n p.1 p.2) -
              outerVec3 (v_lim p.1 p.2) (v_lim p.1 p.2) =
              outerVec3 (f_diff p) (v n p.1 p.2) + outerVec3 (v_lim p.1 p.2) (f_diff p) := by
            ext ⟨i, j⟩; simp [f_diff]; ring
          have heq_p :
              (⟪v n p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
                ⟪outerVec3 (v n p.1 p.2) (v n p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) -
              (⟪v_lim p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
                ⟪outerVec3 (v_lim p.1 p.2) (v_lim p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) =
              ⟪f_diff p, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
                ⟪outerVec3 (f_diff p) (v n p.1 p.2) + outerVec3 (v_lim p.1 p.2) (f_diff p),
                  torusSpatialGrad (φ p.1) p.2⟫_ℝ := by
            have hquad_in : ⟪outerVec3 (f_diff p) (v n p.1 p.2) +
                outerVec3 (v_lim p.1 p.2) (f_diff p), torusSpatialGrad (φ p.1) p.2⟫_ℝ =
                ⟪outerVec3 (v n p.1 p.2) (v n p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ -
                ⟪outerVec3 (v_lim p.1 p.2) (v_lim p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ := by
              rw [← hquad, inner_sub_left]
            rw [← hlin, hquad_in]; ring
          rw [Real.norm_eq_abs, heq_p]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · calc |⟪f_diff p, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ|
                ≤ ‖f_diff p‖ * ‖deriv (fun s ↦ φ s p.2) p.1‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖f_diff p‖ * M_dt := mul_le_mul_of_nonneg_left (hM_dt p.1 hp p.2) (norm_nonneg _)
              _ = M_dt * ‖f_diff p‖ := mul_comm _ _
          · calc |⟪outerVec3 (f_diff p) (v n p.1 p.2) + outerVec3 (v_lim p.1 p.2) (f_diff p),
                  torusSpatialGrad (φ p.1) p.2⟫_ℝ|
                ≤ ‖outerVec3 (f_diff p) (v n p.1 p.2) + outerVec3 (v_lim p.1 p.2) (f_diff p)‖ *
                    ‖torusSpatialGrad (φ p.1) p.2‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖f_diff p‖ * ‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖ * ‖f_diff p‖) * M_gr := by
                  refine mul_le_mul ((norm_add_le _ _).trans_eq (by rw [norm_outerVec3,
                    norm_outerVec3])) (hM_gr p.1 hp p.2) (norm_nonneg _) (by positivity)
              _ = M_gr * (‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖)) := by ring
      _ = M_dt * (∫ p, ‖f_diff p‖ ∂K_prod) +
            M_gr * ∫ p : ℝ × Torus3, ‖f_diff p‖ * (‖v n p.1 p.2‖ + ‖v_lim p.1 p.2‖) ∂K_prod := by
          rw [integral_add hdiff_l1 hquad_l1, integral_const_mul, integral_const_mul]
      _ ≤ M_dt * (K_prod.real Set.univ ^ (1 / 2 : ℝ) * (eLpNorm f_diff 2 K_prod).toReal) +
            M_gr * ((2 * Real.sqrt (T * C₀)) * (eLpNorm f_diff 2 K_prod).toReal) :=
          add_le_add (mul_le_mul_of_nonneg_left hbound1 (le_max_right _ _))
            (mul_le_mul_of_nonneg_left hbound2 (le_max_right _ _))
      _ = C_lip * (eLpNorm f_diff 2 K_prod).toReal := by dsimp only [C_lip]; ring
  have hvisc_tend : Tendsto (fun n ↦ lhs_n n + ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT) atTop (𝓝 0) := by
    have h_visc_bd (n : ℕ) : |lhs_n n + ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT| ≤
        Real.sqrt (νs n) * (M_gr / 2 * (C₀ / 2 + T * μT.real Set.univ)) := by
      obtain ⟨-, -, -, ⟨G, hG_meas, hG_mem, hG_int, hG_weak, hG_en⟩, -⟩ :=
        isLerayHopfWeakSolution_iff.1 (hv n)
      have hG_tot : νs n * ∫ τ in Set.Ioo 0 T, ∫ z, ‖G τ z‖ ^ 2 ∂μT ≤ C₀ / 2 := by
        obtain ⟨_, hT_en⟩ := hG_en T (Set.right_mem_Icc.2 hT.le)
        linarith [integral_nonneg (μ := μT) fun z ↦ sq_nonneg (‖v n T z‖)]
      have hg_sq : Integrable (fun p : ℝ × Torus3 ↦ ‖G p.1 p.2‖ ^ 2) K_prod := by
        have hsm : AEStronglyMeasurable (fun p : ℝ × Torus3 ↦ ‖G p.1 p.2‖ ^ 2) K_prod :=
          hG_meas.norm.pow 2
        rw [integrable_prod_iff hsm]
        refine ⟨hG_mem.mono fun t ⟨_, hg2⟩ ↦ hg2.integrable_norm_pow two_ne_zero, ?_⟩
        refine (hG_int : Integrable (fun t ↦ ∫ z, ‖G t z‖ ^ 2 ∂μT) μI).congr ?_
        exact Eventually.of_forall fun t ↦ integral_congr_ae (Eventually.of_forall fun z ↦
          (Real.norm_of_nonneg (sq_nonneg _)).symm)
      have hdom : Integrable (fun p : ℝ × Torus3 ↦
          M_gr * (Real.sqrt (νs n) / 2 * (νs n * ‖G p.1 p.2‖ ^ 2 + 1))) K_prod :=
        (((hg_sq.const_mul (νs n)).add (integrable_const 1)).const_mul
          (Real.sqrt (νs n) / 2)).const_mul M_gr
      have hpt_visc : ∀ᵐ p ∂K_prod,
          ‖νs n * ⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ‖ ≤
            M_gr * (Real.sqrt (νs n) / 2 * (νs n * ‖G p.1 p.2‖ ^ 2 + 1)) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem measurableSet_Ioo)] with p hp
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hν_pos n)]
        have h1 : νs n * |⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ| ≤
            νs n * (‖G p.1 p.2‖ * M_gr) :=
          mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hM_gr p.1 hp p.2) (norm_nonneg _))) (hν_pos n).le
        have h2 : νs n * ‖G p.1 p.2‖ ≤
            Real.sqrt (νs n) / 2 * (νs n * ‖G p.1 p.2‖ ^ 2 + 1) := by
          have hsq : 2 * (Real.sqrt (νs n) * ‖G p.1 p.2‖) ≤
              νs n * ‖G p.1 p.2‖ ^ 2 + 1 := by
            nlinarith [sq_nonneg (Real.sqrt (νs n) * ‖G p.1 p.2‖ - 1),
              Real.sq_sqrt (hν_pos n).le]
          calc νs n * ‖G p.1 p.2‖ = Real.sqrt (νs n) * (Real.sqrt (νs n) * ‖G p.1 p.2‖) := by
                rw [← mul_assoc, Real.mul_self_sqrt (hν_pos n).le]
            _ ≤ Real.sqrt (νs n) * ((νs n * ‖G p.1 p.2‖ ^ 2 + 1) / 2) :=
                mul_le_mul_of_nonneg_left (by linarith [hsq]) (Real.sqrt_nonneg _)
            _ = Real.sqrt (νs n) / 2 * (νs n * ‖G p.1 p.2‖ ^ 2 + 1) := by ring
        calc νs n * |⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ|
            ≤ M_gr * (νs n * ‖G p.1 p.2‖) := h1.trans_eq (by ring)
          _ ≤ M_gr * (Real.sqrt (νs n) / 2 * (νs n * ‖G p.1 p.2‖ ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      have hg_int_prod : Integrable (fun p : ℝ × Torus3 ↦
          νs n * ⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ) K_prod :=
        hdom.mono' ((hG_meas.inner hgr_cont.aestronglyMeasurable).const_mul (νs n)) hpt_visc
      have heq_visc : lhs_n n + ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT =
          ∫ p : ℝ × Torus3, νs n * ⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ ∂K_prod := by
        have hin_n := h_prod_int (v n) (hv_mem n)
        have hwk := hG_weak φ hφ
        have hLHS_eq : (∫ t in Set.Ioo 0 T, ∫ z, (⟪v n t z, deriv (fun s ↦ φ s z) t⟫_ℝ -
            νs n * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ +
            ⟪outerVec3 (v n t z) (v n t z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT) =
          lhs_n n -
            ∫ p : ℝ × Torus3, νs n * ⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ ∂K_prod := by
          have hsub : (∫ t in Set.Ioo 0 T, ∫ z, (⟪v n t z, deriv (fun s ↦ φ s z) t⟫_ℝ -
              νs n * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ +
              ⟪outerVec3 (v n t z) (v n t z), torusSpatialGrad (φ t) z⟫_ℝ) ∂μT) =
            ∫ p : ℝ × Torus3, ((⟪v n p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
              ⟪outerVec3 (v n p.1 p.2) (v n p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) -
              νs n * ⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ) ∂K_prod := by
            rw [integral_prod (fun p : ℝ × Torus3 ↦ (⟪v n p.1 p.2, deriv (fun s ↦ φ s p.2) p.1⟫_ℝ +
                ⟪outerVec3 (v n p.1 p.2) (v n p.1 p.2), torusSpatialGrad (φ p.1) p.2⟫_ℝ) -
                νs n * ⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ) (hin_n.sub hg_int_prod)]
            refine integral_congr_ae (Eventually.of_forall fun t ↦ integral_congr_ae
              (Eventually.of_forall fun z ↦ by dsimp only; ring))
          rw [hsub, integral_sub hin_n hg_int_prod, integral_prod _ hin_n]
        rw [hLHS_eq] at hwk
        linarith
      rw [heq_visc, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      calc ∫ p : ℝ × Torus3, ‖νs n * ⟪G p.1 p.2, torusSpatialGrad (φ p.1) p.2⟫_ℝ‖ ∂K_prod
          ≤ ∫ p : ℝ × Torus3,
              M_gr * (Real.sqrt (νs n) / 2 * (νs n * ‖G p.1 p.2‖ ^ 2 + 1)) ∂K_prod :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom hpt_visc
        _ = M_gr * (Real.sqrt (νs n) / 2 *
              (νs n * (∫ τ in Set.Ioo 0 T, ∫ z, ‖G τ z‖ ^ 2 ∂μT) + T * μT.real Set.univ)) := by
            rw [integral_const_mul, integral_const_mul, integral_add (hg_sq.const_mul _)
              (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, mul_one,
              hK_real, integral_prod _ hg_sq]
        _ ≤ Real.sqrt (νs n) * (M_gr / 2 * (C₀ / 2 + T * μT.real Set.univ)) := by
            have hle : M_gr * (Real.sqrt (νs n) / 2 *
                (νs n * (∫ τ in Set.Ioo 0 T, ∫ z, ‖G τ z‖ ^ 2 ∂μT) + T * μT.real Set.univ)) ≤
                M_gr * (Real.sqrt (νs n) / 2 * (C₀ / 2 + T * μT.real Set.univ)) := by
              gcongr
            exact hle.trans_eq (by ring)
    have ht_zero : Tendsto (fun n ↦ Real.sqrt (νs n) *
        (M_gr / 2 * (C₀ / 2 + T * μT.real Set.univ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
        ((Real.continuous_sqrt.continuousAt.tendsto.comp hν_tend).mul_const _)
    exact (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero (fun _ ↦ abs_nonneg _) h_visc_bd ht_zero)
  have hlim_zero : lhs_lim + ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT = 0 := by
    have hdiff_zero := (tendsto_zero_iff_abs_tendsto_zero _).2 hdiff_tend
    have hconst : Tendsto (fun _ : ℕ ↦ lhs_lim + ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT) atTop
        (𝓝 (0 - 0)) := by
      refine (hvisc_tend.sub hdiff_zero).congr fun n ↦ ?_
      ring
    rw [sub_zero] at hconst
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  dsimp only [lhs_lim] at hlim_zero
  linarith

/-! ### 3. Commutator Integral Passage and Conditional Energy Conservation -/

private lemma torusSpatialGrad_sub_smooth {f g : Torus3 → Vec3}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) (z : Torus3) :
    torusSpatialGrad f z - torusSpatialGrad g z = torusSpatialGrad (f - g) z := by
  ext ⟨i, j⟩
  have hd (u : Torus3 → Vec3) (hu : IsSmoothTorus u) :
      DifferentiableAt ℝ (fun h : Vec3 ↦ u (z + toTorus3 h) i) 0 := by
    rw [show (fun h : Vec3 ↦ u (z + toTorus3 h) i) =
        fun h : Vec3 ↦ periodicLift (fun w ↦ u w i) (principalLift z + h) from
      funext fun h ↦ by simp [periodicLift_apply, map_add, toTorus3_principalLift]]
    exact ((isSmoothTorus_iff.1 (hu.coord i)).differentiable (by simp)).differentiableAt.comp 0
      ((differentiableAt_const _).add differentiableAt_id)
  simp only [PiLp.sub_apply, torusSpatialGrad_apply, torusPartialDeriv_def]
  change (fderiv ℝ (fun h : Vec3 ↦ f (z + toTorus3 h) i) 0) (EuclideanSpace.single j 1) -
      (fderiv ℝ (fun h : Vec3 ↦ g (z + toTorus3 h) i) 0) (EuclideanSpace.single j 1) =
    (fderiv ℝ (fun h : Vec3 ↦ f (z + toTorus3 h) i - g (z + toTorus3 h) i) 0)
      (EuclideanSpace.single j 1)
  rw [show (fun h : Vec3 ↦ f (z + toTorus3 h) i - g (z + toTorus3 h) i) =
    (fun h : Vec3 ↦ f (z + toTorus3 h) i) - (fun h : Vec3 ↦ g (z + toTorus3 h) i) from rfl,
    fderiv_sub (hd f hf) (hd g hg), sub_apply]

private lemma norm_torusSpatialGrad_periodicMollify_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ (j : Fin 3) (z : Torus3), |torusPartialDeriv j (periodizedKernel ρ ε) z| ≤ CK)
    {u : Torus3 → Vec3} (hu1 : MemLp u 1 μT) (z : Torus3) :
    ‖torusSpatialGrad (periodicMollify ρ ε u) z‖ ≤ 3 * CK * ∫ w, ‖u w‖ ∂μT := by
  have hint_u : Integrable (fun w ↦ ‖u w‖) μT := (hu1.integrable le_rfl).norm
  have hcoord (p : Fin 3 × Fin 3) :
      |torusSpatialGrad (periodicMollify ρ ε u) z p| ≤ CK * ∫ w, ‖u w‖ ∂μT := by
    have hpi : MemLp (fun w ↦ u w p.1) 1 μT := (EuclideanSpace.proj (𝕜 := ℝ) p.1).comp_memLp' hu1
    rw [torusSpatialGrad_apply, show (fun w ↦ periodicMollify ρ ε u w p.1) =
        periodicMollify ρ ε (fun w ↦ u w p.1) from funext fun w ↦
          periodicMollify_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) p.1) hρ hε0 hu1 w,
      torusPartialDeriv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hpi p.2 z,
      ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hint_m : Integrable (fun w ↦ CK * ‖u (z - w)‖) μT :=
      ((hu1.comp_measurePreserving (Measure.measurePreserving_sub_left μT z)).integrable
        le_rfl).norm.const_mul CK
    calc ∫ w, ‖torusPartialDeriv p.2 (periodizedKernel ρ ε) w • u (z - w) p.1‖ ∂μT
        ≤ ∫ w, CK * ‖u (z - w)‖ ∂μT := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            hint_m (Eventually.of_forall fun w ↦ ?_)
          dsimp only; rw [smul_eq_mul, norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (hCK p.2 w)
            ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (u (z - w)) p.1))
            (abs_nonneg _) hCK0
      _ = CK * ∫ w, ‖u (z - w)‖ ∂μT := integral_const_mul _ _
      _ = CK * ∫ w, ‖u w‖ ∂μT := by
          congr 1; exact integral_sub_left_eq_self (fun w ↦ ‖u w‖) μT z
  have hsq : ‖torusSpatialGrad (periodicMollify ρ ε u) z‖ ^ 2 ≤ (3 * CK * ∫ w, ‖u w‖ ∂μT) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ p : Fin 3 × Fin 3, ‖torusSpatialGrad (periodicMollify ρ ε u) z p‖ ^ 2
        ≤ ∑ _p : Fin 3 × Fin 3, (CK * ∫ w, ‖u w‖ ∂μT) ^ 2 := Finset.sum_le_sum fun p _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord p) 2
      _ = (3 * CK * ∫ w, ‖u w‖ ∂μT) ^ 2 := by simp; ring
  have hnn : 0 ≤ 3 * CK * ∫ w, ‖u w‖ ∂μT :=
    mul_nonneg (mul_nonneg (by norm_num) hCK0) (integral_nonneg fun _ ↦ norm_nonneg _)
  nlinarith [norm_nonneg (torusSpatialGrad (periodicMollify ρ ε u) z), hnn]

private lemma norm_torusSpatialGrad_periodicMollify_sub_le {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {CK : ℝ} (hCK0 : 0 ≤ CK)
    (hCK : ∀ (j : Fin 3) (z : Torus3), |torusPartialDeriv j (periodizedKernel ρ ε) z| ≤ CK)
    {u v : Torus3 → Vec3} (hu1 : MemLp u 1 μT) (hv1 : MemLp v 1 μT) (z : Torus3) :
    ‖torusSpatialGrad (periodicMollify ρ ε u) z -
        torusSpatialGrad (periodicMollify ρ ε v) z‖ ≤
      3 * CK * ∫ w, ‖u w - v w‖ ∂μT := by
  have hsm_u := isSmoothTorus_periodicMollify hρ hε0 hu1
  have hsm_v := isSmoothTorus_periodicMollify hρ hε0 hv1
  have hsub_moll : periodicMollify ρ ε u - periodicMollify ρ ε v =
      periodicMollify ρ ε (fun w ↦ u w - v w) :=
    funext fun w ↦ (periodicMollify_sub hρ hε0 hu1 hv1 w).symm
  rw [torusSpatialGrad_sub_smooth hsm_u hsm_v z, hsub_moll]
  exact norm_torusSpatialGrad_periodicMollify_le hρ hε0 hε1 hCK0 hCK (hu1.sub hv1) z

private lemma norm_periodicMollify_outerVec3_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {MK : ℝ} (_hMK0 : 0 ≤ MK)
    (hMK : ∀ z : Torus3, |periodizedKernel ρ ε z| ≤ MK) {u : Torus3 → Vec3}
    (hu2 : MemLp u 2 μT) (z : Torus3) :
    ‖periodicMollify ρ ε (fun x ↦ outerVec3 (u x) (u x)) z‖ ≤ MK * ∫ w, ‖u w‖ ^ 2 ∂μT := by
  rw [periodicMollify_eq_torusIntegral hρ hε0 hε1 _ z]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hint_m : Integrable (fun w ↦ MK * ‖u (z - w)‖ ^ 2) μT := by
    have h2 : MemLp (fun w ↦ u (z - w)) 2 μT :=
      hu2.comp_measurePreserving (Measure.measurePreserving_sub_left μT z)
    exact (h2.integrable_norm_pow two_ne_zero).const_mul MK
  calc ∫ w, ‖periodizedKernel ρ ε w • outerVec3 (u (z - w)) (u (z - w))‖ ∂μT
      ≤ ∫ w, MK * ‖u (z - w)‖ ^ 2 ∂μT := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_m
          (Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, norm_outerVec3, ← sq]
        exact mul_le_mul_of_nonneg_right (hMK w) (sq_nonneg _)
    _ = MK * ∫ w, ‖u (z - w)‖ ^ 2 ∂μT := integral_const_mul _ _
    _ = MK * ∫ w, ‖u w‖ ^ 2 ∂μT := by
        congr 1; exact integral_sub_left_eq_self (fun w ↦ ‖u w‖ ^ 2) μT z

private lemma norm_periodicMollify_outerVec3_sub_le {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {MK : ℝ} (hMK0 : 0 ≤ MK)
    (hMK : ∀ z : Torus3, |periodizedKernel ρ ε z| ≤ MK) {u v : Torus3 → Vec3}
    (hu2 : MemLp u 2 μT) (hv2 : MemLp v 2 μT) (z : Torus3) :
    ‖periodicMollify ρ ε (fun x ↦ outerVec3 (u x) (u x)) z -
        periodicMollify ρ ε (fun x ↦ outerVec3 (v x) (v x)) z‖ ≤
      MK * ∫ w, ‖u w - v w‖ * (‖u w‖ + ‖v w‖) ∂μT := by
  rw [← periodicMollify_sub hρ hε0 (memLp_outerVec3_self hu2) (memLp_outerVec3_self hv2) z,
    periodicMollify_eq_torusIntegral hρ hε0 hε1 _ z]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hint_m : Integrable (fun w ↦ MK * (‖u (z - w) - v (z - w)‖ *
      (‖u (z - w)‖ + ‖v (z - w)‖))) μT := by
    have hmp := Measure.measurePreserving_sub_left μT z
    have hu_s : MemLp (fun w ↦ u (z - w)) 2 μT := hu2.comp_measurePreserving hmp
    have hv_s : MemLp (fun w ↦ v (z - w)) 2 μT := hv2.comp_measurePreserving hmp
    exact (memLp_one_iff_integrable.1 ((hu_s.sub hv_s).norm.mul (hu_s.norm.add hv_s.norm))
      ).const_mul MK
  calc ∫ w, ‖periodizedKernel ρ ε w •
        (outerVec3 (u (z - w)) (u (z - w)) - outerVec3 (v (z - w)) (v (z - w)))‖ ∂μT
      ≤ ∫ w, MK * (‖u (z - w) - v (z - w)‖ * (‖u (z - w)‖ + ‖v (z - w)‖)) ∂μT := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_m
          (Eventually.of_forall fun w ↦ ?_)
        dsimp only; rw [norm_smul, Real.norm_eq_abs]
        have hdiff : outerVec3 (u (z - w)) (u (z - w)) - outerVec3 (v (z - w)) (v (z - w)) =
            outerVec3 (u (z - w) - v (z - w)) (u (z - w)) +
              outerVec3 (v (z - w)) (u (z - w) - v (z - w)) := by
          ext ⟨i, j⟩; simp; ring
        have hno : ‖outerVec3 (u (z - w)) (u (z - w)) - outerVec3 (v (z - w)) (v (z - w))‖ ≤
            ‖u (z - w) - v (z - w)‖ * (‖u (z - w)‖ + ‖v (z - w)‖) := by
          rw [hdiff]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_outerVec3, norm_outerVec3]; ring
        exact mul_le_mul (hMK w) hno (norm_nonneg _) hMK0
    _ = MK * ∫ w, ‖u (z - w) - v (z - w)‖ * (‖u (z - w)‖ + ‖v (z - w)‖) ∂μT :=
        integral_const_mul _ _
    _ = MK * ∫ w, ‖u w - v w‖ * (‖u w‖ + ‖v w‖) ∂μT := by
        congr 1
        exact integral_sub_left_eq_self (fun w ↦ ‖u w - v w‖ * (‖u w‖ + ‖v w‖)) μT z

private lemma qmp_conv_slice_left {T : ℝ} :
    QuasiMeasurePreserving (fun r : (ℝ × Torus3) × Torus3 ↦ (r.1.1, r.2))
      (((volume.restrict (Set.Ioo 0 T)).prod μT).prod μT)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hm : Measurable (fun r : (ℝ × Torus3) × Torus3 ↦ (r.1.1, r.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hs.preimage hm)]
  have hpre (r : ℝ × Torus3) :
      μT (Prod.mk r ⁻¹' ((fun q : (ℝ × Torus3) × Torus3 ↦ (q.1.1, q.2)) ⁻¹' s)) =
        μT (Prod.mk r.1 ⁻¹' s) := rfl
  simp_rw [hpre]
  rw [Measure.prod_apply hs] at hμs
  have hae1 : (fun t : ℝ ↦ μT (Prod.mk t ⁻¹' s)) =ᵐ[μI] 0 :=
    (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hs).aemeasurable).1 hμs
  exact (lintegral_congr_ae
    ((Measure.quasiMeasurePreserving_fst (μ := μI) (ν := μT)).ae hae1)).trans lintegral_zero

private lemma aestronglyMeasurable_mollify_outerVec3_prod {T : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → Torus3 → Vec3}
    (hw : AEStronglyMeasurable (Function.uncurry w)
      ((volume.restrict (Set.Ioo 0 T)).prod μT)) :
    AEStronglyMeasurable (fun q : ℝ × Torus3 ↦
        periodicMollify ρ ε (fun x ↦ outerVec3 (w q.1 x) (w q.1 x)) q.2)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hK : Continuous (periodizedKernel ρ ε) :=
    (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous
  let F : (ℝ × Torus3) → Torus3 → Mat3 :=
    fun q y ↦ periodizedKernel ρ ε (q.2 - y) • outerVec3 (w q.1 y) (w q.1 y)
  have hF : AEStronglyMeasurable (Function.uncurry F) ((μI.prod μT).prod μT) :=
    (hK.comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable.smul
      ((continuous_outerVec3.comp_aestronglyMeasurable (hw.prodMk hw)).comp_quasiMeasurePreserving
        qmp_conv_slice_left)
  refine hF.integral_prod_right'.congr (Eventually.of_forall fun q ↦ ?_)
  exact (periodicMollify_eq_torusIntegral_sub hρ hε0 hε1 _ q.2).symm

private lemma aestronglyMeasurable_grad_mollify_prod {T : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {w : ℝ → Torus3 → Vec3}
    (hw : AEStronglyMeasurable (Function.uncurry w)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hw2 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (w s) 2 μT) :
    AEStronglyMeasurable (fun q : ℝ × Torus3 ↦
        torusSpatialGrad (periodicMollify ρ ε (w q.1)) q.2)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let G_coord (p : Fin 3 × Fin 3) (q : ℝ × Torus3) : ℝ :=
    ∫ y : Torus3, torusPartialDeriv p.2 (periodizedKernel ρ ε) (q.2 - y) * w q.1 y p.1 ∂μT
  have hK_cont (j : Fin 3) : Continuous (torusPartialDeriv j (periodizedKernel ρ ε)) :=
    ((isSmoothTorus_periodizedKernel hρ hε0 hε1).partialDeriv j).continuous
  have hG_coord (p : Fin 3 × Fin 3) : AEStronglyMeasurable (G_coord p) (μI.prod μT) := by
    let F (q : ℝ × Torus3) (y : Torus3) : ℝ :=
      torusPartialDeriv p.2 (periodizedKernel ρ ε) (q.2 - y) * w q.1 y p.1
    have hF : AEStronglyMeasurable (Function.uncurry F) ((μI.prod μT).prod μT) :=
      ((hK_cont p.2).comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp_aestronglyMeasurable
          hw).comp_quasiMeasurePreserving qmp_conv_slice_left)
    exact hF.integral_prod_right'
  let G_mol (q : ℝ × Torus3) : Mat3 :=
    ∑ p : Fin 3 × Fin 3, G_coord p q • EuclideanSpace.single p (1 : ℝ)
  have hG_meas : AEStronglyMeasurable G_mol (μI.prod μT) :=
    Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦ (hG_coord p).smul_const _
  refine hG_meas.congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hw2] with q hq2
  ext ⟨i, j⟩
  have hq1 : MemLp (w q.1) 1 μT := hq2.mono_exponent one_le_two
  have hpi : MemLp (fun y ↦ w q.1 y i) 1 μT := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hq1
  rw [show G_mol q (i, j) = G_coord (i, j) q by simp [G_mol, Pi.single_apply],
    torusSpatialGrad_apply,
    show (fun y ↦ periodicMollify ρ ε (w q.1) y i) =
      periodicMollify ρ ε (fun y ↦ w q.1 y i) from funext fun y ↦
        periodicMollify_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i) hρ hε0 hq1 y,
    torusPartialDeriv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hpi j q.2]
  simpa [G_coord, smul_eq_mul, sub_sub_cancel] using integral_sub_left_eq_self
    (fun y : Torus3 ↦ torusPartialDeriv j (periodizedKernel ρ ε) y * w q.1 (q.2 - y) i) μT q.2

/-- Fixed-$\varepsilon$ passage of the Constantin–E–Titi commutator integrals under strong
$L^2((0, T) \times \mathbb{T}^3)$ convergence of uniformly $L^\infty(0, T; H)$-bounded fields. -/
theorem tendsto_commutator_integral_of_tendsto_spaceTime_L2 {T C₀ : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {u : ℕ → ℝ → Torus3 → Vec3} {u_lim : ℝ → Torus3 → Vec3}
    (hu_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (u n))
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hlim_meas : AEStronglyMeasurable (Function.uncurry u_lim)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hu_bd : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (u n t) ∧ ∫ z, ‖u n t z‖ ^ 2 ∂μT ≤ C₀)
    (htend2 : Tendsto (fun n ↦ eLpNorm (fun p : ℝ × Torus3 ↦
        u n p.1 p.2 - u_lim p.1 p.2) 2 ((volume.restrict (Set.Ioo 0 T)).prod μT))
      atTop (𝓝 0))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Tendsto (fun n ↦
      ∫ s in Set.Ioo 0 t,
        (∫ z, ⟪cetRemainder ρ ε (u n s) z,
            torusSpatialGrad (periodicMollify ρ ε (u n s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (u n s z - periodicMollify ρ ε (u n s) z)
              (u n s z - periodicMollify ρ ε (u n s) z),
            torusSpatialGrad (periodicMollify ρ ε (u n s)) z⟫_ℝ ∂μT))
      atTop
      (𝓝 (∫ s in Set.Ioo 0 t,
        (∫ z, ⟪cetRemainder ρ ε (u_lim s) z,
            torusSpatialGrad (periodicMollify ρ ε (u_lim s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (u_lim s z - periodicMollify ρ ε (u_lim s) z)
              (u_lim s z - periodicMollify ρ ε (u_lim s) z),
            torusSpatialGrad (periodicMollify ρ ε (u_lim s)) z⟫_ℝ ∂μT))) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let K_prod := μI.prod μT
  have hK_fin : IsFiniteMeasure K_prod := inferInstance
  have hlim_bd := memDivFreeH_and_l2_bd_of_tendsto_spaceTime_L2 hu_meas hlim_meas hu_bd htend2
  let K_sm := isSmoothTorus_periodizedKernel hρ hε0 hε1
  obtain ⟨K₀, hK₀⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
    K_sm.continuous.continuousOn
  let MK : ℝ := max K₀ 0
  have hMK0 : 0 ≤ MK := le_max_right _ _
  have hMK (z : Torus3) : |periodizedKernel ρ ε z| ≤ MK :=
    (Real.norm_eq_abs _).symm.le.trans ((hK₀ z (Set.mem_univ _)).trans (le_max_left _ _))
  have hCK_ex : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ (j : Fin 3) (z : Torus3),
      |torusPartialDeriv j (periodizedKernel ρ ε) z| ≤ CK := by
    have hbd (j : Fin 3) := IsCompact.exists_bound_of_continuousOn isCompact_univ
      (K_sm.partialDeriv j).continuous.continuousOn
    let b (j : Fin 3) : ℝ := (hbd j).choose
    refine ⟨∑ j : Fin 3, max 0 (b j), Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _, fun j z ↦ ?_⟩
    exact ((hbd j).choose_spec z (Set.mem_univ _)).trans
      ((le_max_right 0 (b j)).trans
        (Finset.single_le_sum (fun i _ ↦ le_max_left 0 (b i)) (Finset.mem_univ j)))
  obtain ⟨CK, hCK0, hCK⟩ := hCK_ex
  let B_mol (w : ℝ → Torus3 → Vec3) (s : ℝ) (z : Torus3) : Mat3 :=
    periodicMollify ρ ε (fun x ↦ outerVec3 (w s x) (w s x)) z
  let G_mol (w : ℝ → Torus3 → Vec3) (s : ℝ) (z : Torus3) : Mat3 :=
    torusSpatialGrad (periodicMollify ρ ε (w s)) z
  let pair_s (w : ℝ → Torus3 → Vec3) (s : ℝ) : ℝ :=
    ∫ z, ⟪B_mol w s z, G_mol w s z⟫_ℝ ∂μT
  have heq_n (n : ℕ) :
      (∫ s in Set.Ioo 0 t,
        (∫ z, ⟪cetRemainder ρ ε (u n s) z,
            torusSpatialGrad (periodicMollify ρ ε (u n s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (u n s z - periodicMollify ρ ε (u n s) z)
              (u n s z - periodicMollify ρ ε (u n s) z),
            torusSpatialGrad (periodicMollify ρ ε (u n s)) z⟫_ℝ ∂μT)) =
        ∫ s in Set.Ioo 0 t, pair_s (u n) s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
      (hu_bd n)] with s ⟨hs_df, _⟩
    exact (integral_inner_periodicMollify_outerVec3_eq_commutator hρ hε0 hε1 hs_df).symm
  have heq_lim :
      (∫ s in Set.Ioo 0 t,
        (∫ z, ⟪cetRemainder ρ ε (u_lim s) z,
            torusSpatialGrad (periodicMollify ρ ε (u_lim s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (u_lim s z - periodicMollify ρ ε (u_lim s) z)
              (u_lim s z - periodicMollify ρ ε (u_lim s) z),
            torusSpatialGrad (periodicMollify ρ ε (u_lim s)) z⟫_ℝ ∂μT)) =
        ∫ s in Set.Ioo 0 t, pair_s u_lim s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
      hlim_bd] with s ⟨hs_df, _⟩
    exact (integral_inner_periodicMollify_outerVec3_eq_commutator hρ hε0 hε1 hs_df).symm
  simp_rw [heq_n]
  rw [heq_lim]
  let C₀' : ℝ := max C₀ 0
  let V : ℝ := μT.real Set.univ
  have hC₀'_nn : 0 ≤ C₀' := le_max_right _ _
  have hV_nn : 0 ≤ V := MeasureTheory.measureReal_nonneg
  have hint_l1_le {w : Torus3 → Vec3} (hw2 : MemLp w 2 μT) (hw_bd : ∫ x, ‖w x‖ ^ 2 ∂μT ≤ C₀) :
      ∫ x, ‖w x‖ ∂μT ≤ Real.sqrt V * Real.sqrt C₀' := by
    have h1 := hw2.integral_norm_le_mul_eLpNorm one_le_two
    rw [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ← Measure.real_def, ← Real.sqrt_eq_rpow] at h1
    have h2 : (eLpNorm w 2 μT).toReal ≤ Real.sqrt C₀' := by
      have hsq_eq : (eLpNorm w 2 μT).toReal ^ 2 = ∫ x, ‖w x‖ ^ 2 ∂μT := by
        have hp : eLpNorm w 2 μT ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖w x‖ ^ 2 ∂μT) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              hw2.aestronglyMeasurable,
            show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.rpow_mul,
            one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
            ofReal_integral_eq_lintegral_ofReal (hw2.integrable_norm_pow two_ne_zero)
              (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact lintegral_congr fun z ↦ by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
        rw [← ENNReal.toReal_pow, ← ENNReal.rpow_two, hp,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
      rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq_eq]
      exact Real.sqrt_le_sqrt (hw_bd.trans (le_max_left _ _))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  let M_B : ℝ := MK * C₀'
  let M_G : ℝ := 3 * CK * (Real.sqrt V * Real.sqrt C₀')
  have hM_B : 0 ≤ M_B := mul_nonneg hMK0 hC₀'_nn
  have hM_G : 0 ≤ M_G := mul_nonneg (mul_nonneg (by norm_num) hCK0)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hpair_int (w : ℝ → Torus3 → Vec3)
      (hw_meas : AEStronglyMeasurable (Function.uncurry w) K_prod)
      (hw_bd : ∀ᵐ s ∂μI, MemDivFreeH (w s) ∧ ∫ z, ‖w s z‖ ^ 2 ∂μT ≤ C₀) :
      Integrable (pair_s w) μI := by
    have hB := aestronglyMeasurable_mollify_outerVec3_prod (T := T) hρ hε0 hε1 hw_meas
    have hG := aestronglyMeasurable_grad_mollify_prod (T := T) hρ hε0 hε1 hw_meas
      (hw_bd.mono fun _ h ↦ h.1.memLp)
    have hpair_meas : AEStronglyMeasurable (pair_s w) μI :=
      (hB.inner hG : AEStronglyMeasurable
        (Function.uncurry fun s z ↦ ⟪B_mol w s z, G_mol w s z⟫_ℝ) K_prod).integral_prod_right'
    refine (integrable_const (V * (M_B * M_G))).mono' hpair_meas ?_
    filter_upwards [hw_bd] with s ⟨hs_df, hs_bd⟩
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    calc ∫ z, ‖⟪B_mol w s z, G_mol w s z⟫_ℝ‖ ∂μT
        ≤ ∫ _z, M_B * M_G ∂μT := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs]
          have hBz : ‖B_mol w s z‖ ≤ M_B :=
            (norm_periodicMollify_outerVec3_le hρ hε0 hε1 hMK0 hMK hs_df.memLp z).trans
              (mul_le_mul_of_nonneg_left (hs_bd.trans (le_max_left _ _)) hMK0)
          have hGz : ‖G_mol w s z‖ ≤ M_G :=
            (norm_torusSpatialGrad_periodicMollify_le hρ hε0 hε1 hCK0 hCK
              (hs_df.memLp.mono_exponent one_le_two) z).trans
              (mul_le_mul_of_nonneg_left (hint_l1_le hs_df.memLp hs_bd)
                (mul_nonneg (by norm_num) hCK0))
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hBz hGz (norm_nonneg _) hM_B)
      _ = V * (M_B * M_G) := by rw [integral_const, smul_eq_mul]
  have hu_mem (n : ℕ) : MemLp (Function.uncurry (u n)) 2 K_prod :=
    memLp_prod_two_of_ae_l2_le (hu_meas n) ((hu_bd n).mono fun _ h ↦ h.1.memLp)
      ((hu_bd n).mono fun _ h ↦ h.2)
  have hlim_mem : MemLp (Function.uncurry u_lim) 2 K_prod :=
    memLp_prod_two_of_ae_l2_le hlim_meas (hlim_bd.mono fun _ h ↦ h.1.memLp)
      (hlim_bd.mono fun _ h ↦ h.2)
  have hprod_sq_le {w : ℝ → Torus3 → Vec3} (hw_mem : MemLp (Function.uncurry w) 2 K_prod)
      (hw_bd : ∀ᵐ s ∂μI, MemDivFreeH (w s) ∧ ∫ z, ‖w s z‖ ^ 2 ∂μT ≤ C₀) :
      (eLpNorm (Function.uncurry w) 2 K_prod).toReal ≤ Real.sqrt (μI.real Set.univ * C₀') := by
    have hsq_eq : (eLpNorm (Function.uncurry w) 2 K_prod).toReal ^ 2 =
        ∫ p : ℝ × Torus3, ‖Function.uncurry w p‖ ^ 2 ∂K_prod := by
      have hp : eLpNorm (Function.uncurry w) 2 K_prod ^ (2 : ℝ) =
          ENNReal.ofReal (∫ p : ℝ × Torus3, ‖Function.uncurry w p‖ ^ 2 ∂K_prod) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
            hw_mem.aestronglyMeasurable,
          show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.rpow_mul,
          one_div_mul_cancel two_ne_zero, ENNReal.rpow_one,
          ofReal_integral_eq_lintegral_ofReal (hw_mem.integrable_norm_pow two_ne_zero)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact lintegral_congr fun p ↦ by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
      rw [← ENNReal.toReal_pow, ← ENNReal.rpow_two, hp,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hsq_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [integral_prod (fun p : ℝ × Torus3 ↦ ‖Function.uncurry w p‖ ^ 2)
      (hw_mem.integrable_norm_pow two_ne_zero)]
    calc ∫ s, ∫ z, ‖w s z‖ ^ 2 ∂μT ∂μI
        ≤ ∫ _s, C₀' ∂μI := integral_mono_ae
          (hw_mem.integrable_norm_pow two_ne_zero).integral_prod_left (integrable_const C₀')
          (hw_bd.mono fun _ h ↦ h.2.trans (le_max_left _ _))
      _ = μI.real Set.univ * C₀' := by rw [integral_const, smul_eq_mul]
  let C_lip : ℝ := V * M_G * MK * (2 * Real.sqrt (μI.real Set.univ * C₀')) +
    V * M_B * (3 * CK) * K_prod.real Set.univ ^ (1 / 2 : ℝ)
  have htend_rhs : Tendsto (fun n ↦ C_lip * (eLpNorm (fun p : ℝ × Torus3 ↦
      u n p.1 p.2 - u_lim p.1 p.2) 2 K_prod).toReal) atTop (𝓝 0) := by
    have ht0 := ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend2)
    rw [Function.comp_def, ENNReal.toReal_zero] at ht0
    simpa only [mul_zero] using ht0.const_mul C_lip
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) htend_rhs
  have hin_n : IntegrableOn (pair_s (u n)) (Set.Ioo 0 t) volume :=
    IntegrableOn.mono_set (hpair_int (u n) (hu_meas n) (hu_bd n)) (Set.Ioo_subset_Ioo_right ht.2)
  have hin_lim : IntegrableOn (pair_s u_lim) (Set.Ioo 0 t) volume :=
    IntegrableOn.mono_set (hpair_int u_lim hlim_meas hlim_bd) (Set.Ioo_subset_Ioo_right ht.2)
  let f_diff : ℝ × Torus3 → Vec3 := fun p ↦ u n p.1 p.2 - u_lim p.1 p.2
  have hdiff_mem : MemLp f_diff 2 K_prod := (hu_mem n).sub hlim_mem
  have hprod_sum : MemLp (fun p : ℝ × Torus3 ↦ ‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) 2 K_prod :=
    (hu_mem n).norm.add hlim_mem.norm
  have hint_l1 : Integrable (fun p : ℝ × Torus3 ↦ ‖f_diff p‖) K_prod :=
    (hdiff_mem.integrable one_le_two).norm
  have hint_quad : Integrable (fun p : ℝ × Torus3 ↦
      ‖f_diff p‖ * (‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖)) K_prod :=
    memLp_one_iff_integrable.1 (hdiff_mem.norm.mul hprod_sum)
  have hbound1 : ∫ p : ℝ × Torus3, ‖f_diff p‖ ∂K_prod ≤
      K_prod.real Set.univ ^ (1 / 2 : ℝ) * (eLpNorm f_diff 2 K_prod).toReal := by
    have h := hdiff_mem.integral_norm_le_mul_eLpNorm one_le_two
    rw [ENNReal.toReal_ofNat, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← ENNReal.toReal_rpow, ← Measure.real_def] at h
    exact h
  have hbound2 : ∫ p : ℝ × Torus3, ‖f_diff p‖ * (‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) ∂K_prod ≤
      (2 * Real.sqrt (μI.real Set.univ * C₀')) * (eLpNorm f_diff 2 K_prod).toReal := by
    have he_mul := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := K_prod) (p := 2)
      (q := 2) (r := 1) (f := f_diff) (g := fun p ↦ ‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖)
      (fun x y ↦ ‖x‖ * y) 1 ((continuous_norm.comp continuous_fst).mul continuous_snd)
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), NNReal.coe_one, one_mul])
      zero_lt_one
    simp only [one_mul, ENNReal.coe_one] at he_mul
    have h_int_enn : ∫⁻ p, ‖‖f_diff p‖ * (‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖)‖ₑ ∂K_prod ≤
        eLpNorm f_diff 2 K_prod * eLpNorm (fun p ↦ ‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) 2 K_prod :=
      (lintegral_eNorm_le_eLpNorm_one).trans he_mul
    have hsum_le : (eLpNorm (fun p : ℝ × Torus3 ↦
          ‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) 2 K_prod).toReal ≤
        2 * Real.sqrt (μI.real Set.univ * C₀') := by
      have h1 : eLpNorm (fun p : ℝ × Torus3 ↦ ‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) 2 K_prod ≤
          eLpNorm (Function.uncurry (u n)) 2 K_prod +
            eLpNorm (Function.uncurry u_lim) 2 K_prod :=
        (eLpNorm_add_le one_le_two).trans (add_le_add
          (eLpNorm_norm _ (hu_mem n).aestronglyMeasurable).le
          (eLpNorm_norm _ hlim_mem.aestronglyMeasurable).le)
      have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨(hu_mem n).eLpNorm_lt_top.ne, hlim_mem.eLpNorm_lt_top.ne⟩) h1
      rw [ENNReal.toReal_add (hu_mem n).eLpNorm_lt_top.ne hlim_mem.eLpNorm_lt_top.ne] at hr
      linarith [hprod_sq_le (hu_mem n) (hu_bd n), hprod_sq_le hlim_mem hlim_bd]
    have hne_rhs : (eLpNorm f_diff 2 K_prod *
        eLpNorm (fun p : ℝ × Torus3 ↦ ‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) 2 K_prod) ≠ ⊤ :=
      ENNReal.mul_ne_top hdiff_mem.eLpNorm_lt_top.ne hprod_sum.eLpNorm_lt_top.ne
    have h_int_ofReal : ∫⁻ p, ‖‖f_diff p‖ * (‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖)‖ₑ ∂K_prod =
        ENNReal.ofReal (∫ p, ‖f_diff p‖ * (‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) ∂K_prod) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_quad
        (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact lintegral_congr fun _ ↦ Real.eNorm_of_nonneg (mul_nonneg (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [h_int_ofReal] at h_int_enn
    have hr2 := ENNReal.toReal_mono hne_rhs h_int_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦
      mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))] at hr2
    calc ∫ p : ℝ × Torus3, ‖f_diff p‖ * (‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) ∂K_prod
        ≤ (eLpNorm f_diff 2 K_prod).toReal *
            (eLpNorm (fun p : ℝ × Torus3 ↦ ‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) 2 K_prod).toReal :=
          by simpa using hr2
      _ ≤ (eLpNorm f_diff 2 K_prod).toReal * (2 * Real.sqrt (μI.real Set.univ * C₀')) :=
          mul_le_mul_of_nonneg_left hsum_le ENNReal.toReal_nonneg
      _ = (2 * Real.sqrt (μI.real Set.univ * C₀')) * (eLpNorm f_diff 2 K_prod).toReal :=
          mul_comm _ _
  let D_s : ℝ → ℝ := fun s ↦
    V * M_G * MK * (∫ x, ‖u n s x - u_lim s x‖ * (‖u n s x‖ + ‖u_lim s x‖) ∂μT) +
      V * M_B * (3 * CK) * (∫ x, ‖u n s x - u_lim s x‖ ∂μT)
  have hD_int : Integrable D_s μI :=
    ((hint_quad.integral_prod_left).const_mul (V * M_G * MK)).add
      ((hint_l1.integral_prod_left).const_mul (V * M_B * (3 * CK)))
  have h_ae_slice : ∀ᵐ s ∂μI, ‖pair_s (u n) s - pair_s u_lim s‖ ≤ D_s s := by
    filter_upwards [hu_bd n, hlim_bd] with s ⟨hs_un, hbd_n⟩ ⟨hs_lim, hbd_l⟩
    have hc_n : Continuous (fun z ↦ ⟪B_mol (u n) s z, G_mol (u n) s z⟫_ℝ) :=
      (isSmoothTorus_periodicMollify hρ hε0 (memLp_outerVec3_self hs_un.memLp)).continuous.inner
        (isSmoothTorus_periodicMollify hρ hε0
          (hs_un.memLp.mono_exponent one_le_two)).spatialGrad.continuous
    have hc_l : Continuous (fun z ↦ ⟪B_mol u_lim s z, G_mol u_lim s z⟫_ℝ) :=
      (isSmoothTorus_periodicMollify hρ hε0 (memLp_outerVec3_self hs_lim.memLp)).continuous.inner
        (isSmoothTorus_periodicMollify hρ hε0
          (hs_lim.memLp.mono_exponent one_le_two)).spatialGrad.continuous
    have hi_n := hc_n.integrable_of_hasCompactSupport (μ := μT) (.of_compactSpace _)
    have hi_l := hc_l.integrable_of_hasCompactSupport (μ := μT) (.of_compactSpace _)
    have hsub_eq : pair_s (u n) s - pair_s u_lim s =
        ∫ z, (⟪B_mol (u n) s z, G_mol (u n) s z⟫_ℝ - ⟪B_mol u_lim s z, G_mol u_lim s z⟫_ℝ) ∂μT :=
      (integral_sub hi_n hi_l).symm
    rw [hsub_eq]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    let R_z : ℝ :=
      M_G * (MK * ∫ x, ‖u n s x - u_lim s x‖ * (‖u n s x‖ + ‖u_lim s x‖) ∂μT) +
        M_B * (3 * CK * ∫ x, ‖u n s x - u_lim s x‖ ∂μT)
    have hpt (z : Torus3) :
        ‖⟪B_mol (u n) s z, G_mol (u n) s z⟫_ℝ - ⟪B_mol u_lim s z, G_mol u_lim s z⟫_ℝ‖ ≤ R_z := by
      have hid : ⟪B_mol (u n) s z, G_mol (u n) s z⟫_ℝ - ⟪B_mol u_lim s z, G_mol u_lim s z⟫_ℝ =
          ⟪B_mol (u n) s z - B_mol u_lim s z, G_mol (u n) s z⟫_ℝ +
            ⟪B_mol u_lim s z, G_mol (u n) s z - G_mol u_lim s z⟫_ℝ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [Real.norm_eq_abs, hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have hB_diff := norm_periodicMollify_outerVec3_sub_le hρ hε0 hε1 hMK0 hMK
          hs_un.memLp hs_lim.memLp z
        have hG_bd : ‖G_mol (u n) s z‖ ≤ M_G :=
          (norm_torusSpatialGrad_periodicMollify_le hρ hε0 hε1 hCK0 hCK
            (hs_un.memLp.mono_exponent one_le_two) z).trans
            (mul_le_mul_of_nonneg_left (hint_l1_le hs_un.memLp hbd_n)
              (mul_nonneg (by norm_num) hCK0))
        calc |⟪B_mol (u n) s z - B_mol u_lim s z, G_mol (u n) s z⟫_ℝ|
            ≤ ‖B_mol (u n) s z - B_mol u_lim s z‖ * ‖G_mol (u n) s z‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (MK * ∫ x, ‖u n s x - u_lim s x‖ * (‖u n s x‖ + ‖u_lim s x‖) ∂μT) * M_G :=
              mul_le_mul hB_diff hG_bd (norm_nonneg _) (mul_nonneg hMK0
                (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _)
                  (add_nonneg (norm_nonneg _) (norm_nonneg _))))
          _ = M_G * (MK * ∫ x, ‖u n s x - u_lim s x‖ * (‖u n s x‖ + ‖u_lim s x‖) ∂μT) :=
              mul_comm _ _
      · have hB_bd : ‖B_mol u_lim s z‖ ≤ M_B :=
          (norm_periodicMollify_outerVec3_le hρ hε0 hε1 hMK0 hMK hs_lim.memLp z).trans
            (mul_le_mul_of_nonneg_left (hbd_l.trans (le_max_left _ _)) hMK0)
        have hG_diff := norm_torusSpatialGrad_periodicMollify_sub_le hρ hε0 hε1 hCK0 hCK
          (hs_un.memLp.mono_exponent one_le_two) (hs_lim.memLp.mono_exponent one_le_two) z
        calc |⟪B_mol u_lim s z, G_mol (u n) s z - G_mol u_lim s z⟫_ℝ|
            ≤ ‖B_mol u_lim s z‖ * ‖G_mol (u n) s z - G_mol u_lim s z‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ M_B * (3 * CK * ∫ x, ‖u n s x - u_lim s x‖ ∂μT) :=
              mul_le_mul hB_bd hG_diff (norm_nonneg _) hM_B
    calc ∫ z, ‖⟪B_mol (u n) s z, G_mol (u n) s z⟫_ℝ - ⟪B_mol u_lim s z, G_mol u_lim s z⟫_ℝ‖ ∂μT
        ≤ ∫ _z, R_z ∂μT := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall hpt)
      _ = V * R_z := by rw [integral_const, smul_eq_mul]
      _ = D_s s := by dsimp only [R_z, D_s]; ring
  rw [← integral_sub hin_n hin_lim]
  calc ‖∫ s in Set.Ioo 0 t, (pair_s (u n) s - pair_s u_lim s)‖
      ≤ ∫ s in Set.Ioo 0 t, ‖pair_s (u n) s - pair_s u_lim s‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioo 0 T, ‖pair_s (u n) s - pair_s u_lim s‖ :=
        setIntegral_mono_set
          ((hpair_int (u n) (hu_meas n) (hu_bd n)).sub
            (hpair_int u_lim hlim_meas hlim_bd)).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Set.Ioo_subset_Ioo_right ht.2).eventuallySubset
    _ ≤ ∫ s, D_s s ∂μI := integral_mono_ae (hpair_int (u n) (hu_meas n) (hu_bd n) |>.sub
        (hpair_int u_lim hlim_meas hlim_bd)).norm hD_int h_ae_slice
    _ = V * M_G * MK *
          ∫ p : ℝ × Torus3, ‖f_diff p‖ * (‖u n p.1 p.2‖ + ‖u_lim p.1 p.2‖) ∂K_prod +
          V * M_B * (3 * CK) * ∫ p : ℝ × Torus3, ‖f_diff p‖ ∂K_prod := by
        dsimp only [D_s]
        rw [integral_add ((hint_quad.integral_prod_left).const_mul (V * M_G * MK))
            ((hint_l1.integral_prod_left).const_mul (V * M_B * (3 * CK))),
          integral_const_mul, integral_const_mul,
          ← integral_prod _ hint_quad, ← integral_prod _ hint_l1]
    _ ≤ V * M_G * MK *
          ((2 * Real.sqrt (μI.real Set.univ * C₀')) * (eLpNorm f_diff 2 K_prod).toReal) +
          V * M_B * (3 * CK) *
            (K_prod.real Set.univ ^ (1 / 2 : ℝ) * (eLpNorm f_diff 2 K_prod).toReal) :=
        add_le_add (mul_le_mul_of_nonneg_left hbound2 (mul_nonneg (mul_nonneg hV_nn hM_G) hMK0))
          (mul_le_mul_of_nonneg_left hbound1 (mul_nonneg (mul_nonneg hV_nn hM_B)
            (mul_nonneg (by norm_num) hCK0)))
    _ = C_lip * (eLpNorm f_diff 2 K_prod).toReal := by dsimp only [C_lip]; ring

private lemma tendsto_integral_norm_sq_periodicMollify {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {u : Torus3 → Vec3} (hu2 : MemLp u 2 μT) :
    Tendsto (fun ε : ℝ ↦ ∫ z, ‖periodicMollify ρ ε u z‖ ^ 2 ∂μT)
      (𝓝[>] 0) (𝓝 (∫ z, ‖u z‖ ^ 2 ∂μT)) := by
  have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (tendsto_eLpNorm_periodicMollify_sub hρ one_le_two ENNReal.ofNat_ne_top hu2)
  dsimp only [Function.comp_def] at hcomp; rw [ENNReal.toReal_zero] at hcomp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [zero_mul] using hcomp.mul_const (2 * (eLpNorm u 2 μT).toReal))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hm2 : MemLp (periodicMollify ρ ε u) 2 μT :=
    (isSmoothTorus_periodicMollify hρ hε0 (hu2.mono_exponent one_le_two)).memLp 2
  let dε : Torus3 → Vec3 := fun z ↦ periodicMollify ρ ε u z - u z
  let sε : Torus3 → ℝ := fun z ↦ ‖periodicMollify ρ ε u z‖ + ‖u z‖
  rw [Real.norm_eq_abs, ← integral_sub (hm2.integrable_norm_pow two_ne_zero)
    (hu2.integrable_norm_pow two_ne_zero)]
  have hcs : ‖∫ z, (‖periodicMollify ρ ε u z‖ ^ 2 - ‖u z‖ ^ 2) ∂μT‖ₑ ≤
      eLpNorm dε 2 μT * eLpNorm sε 2 μT := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun z ↦ ?_).trans
      ((lintegral_eNorm_le_eLpNorm_one (f := fun z ↦ ‖dε z‖ * sε z) (μ := μT)).trans ?_))
    · rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_of_nonneg
        (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [sq_sub_sq, abs_mul, mul_comm, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · simpa only [one_mul, ENNReal.coe_one] using
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (μ := μT) (p := 2) (q := 2) (r := 1)
          (f := dε) (g := sε) (fun x y ↦ ‖x‖ * y) 1
          ((continuous_norm.comp continuous_fst).mul continuous_snd)
          (Eventually.of_forall fun z ↦ by
            rw [norm_mul, Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
              abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), NNReal.coe_one, one_mul])
          zero_lt_one
  have hsum_le : eLpNorm sε 2 μT ≤ 2 * eLpNorm u 2 μT := (eLpNorm_add_le one_le_two).trans
    ((add_le_add ((eLpNorm_norm _ hm2.aestronglyMeasurable).trans_le
      (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hu2.aestronglyMeasurable))
      (eLpNorm_norm _ hu2.aestronglyMeasurable).le).trans_eq (two_mul _).symm)
  have hne1 : eLpNorm dε 2 μT ≠ ⊤ := (hm2.sub hu2).eLpNorm_lt_top.ne
  have hcs2 := hcs.trans (mul_le_mul_of_nonneg_left hsum_le bot_le)
  rw [← ENNReal.ofReal_toReal hne1,
    ← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (by simp) hu2.eLpNorm_lt_top.ne),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, Real.eNorm_eq_ofReal_abs] at hcs2
  simpa [ENNReal.toReal_mul] using (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)).1 hcs2

/-- Unified inviscid-limit extraction and energy-conservation transfer from a sequence of
Leray–Hopf Navier–Stokes weak solutions satisfying uniform mollifier equiconvergence and a
uniform vanishing-commutator envelope `Φ ε → 0`. -/
theorem lerayHopf_inviscid_limit_of_equiconvergence
    {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {v₀ : Torus3 → Vec3}
    {νs : ℕ → ℝ} (hν_mem : ∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1) (hν_tend : Tendsto νs atTop (𝓝 0))
    {v : ℕ → ℝ → Torus3 → Vec3} (hv : ∀ n, IsLerayHopfWeakSolution T (νs n) v₀ (v n))
    (hequi : ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∀ n : ℕ,
      eLpNorm (fun p : ℝ × Torus3 ↦
        v n p.1 p.2 - periodicMollify ρ (1 / ((k : ℝ) + 1)) (v n p.1) p.2) 2
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ≤ ENNReal.ofReal η)
    (Φ : ℝ → ℝ) (hΦ_tend : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hΦ_bd : ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ t ∈ Set.Icc 0 T,
      |∫ s in Set.Ioo 0 t,
        (∫ z, ⟪cetRemainder ρ ε (v n s) z,
            torusSpatialGrad (periodicMollify ρ ε (v n s)) z⟫_ℝ ∂μT -
          ∫ z, ⟪outerVec3 (v n s z - periodicMollify ρ ε (v n s) z)
              (v n s z - periodicMollify ρ ε (v n s) z),
            torusSpatialGrad (periodicMollify ρ ε (v n s)) z⟫_ℝ ∂μT)| ≤ Φ ε) :
    ∃ (φ : ℕ → ℕ) (v_lim : ℝ → Torus3 → Vec3),
      StrictMono φ ∧
      AEStronglyMeasurable (Function.uncurry v_lim)
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      Tendsto (fun m ↦ eLpNorm (fun p : ℝ × Torus3 ↦
          v (φ m) p.1 p.2 - v_lim p.1 p.2) 2
          ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
        Tendsto (fun m ↦ eLpNorm (fun t ↦ Real.sqrt (∫ z, ‖v (φ m) t z - v_lim t z‖ ^ 2 ∂μT))
          p (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0)) ∧
      IsWeakEulerSolution T v₀ v_lim ∧
      ConservesKineticEnergy T v₀ v_lim ∧
      ∃ vtilde : ℝ → Torus3 → Vec3,
        vtilde 0 = v₀ ∧
        vtilde =ᵐ[volume.restrict (Set.Ioo 0 T)] v_lim ∧
        (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
          ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
        ConservesKineticEnergyEverywhere T v₀ vtilde := by
  classical
  obtain ⟨φ, v_lim, hφ_mono, hlim_meas, htend2⟩ :=
    exists_subseq_tendsto_spaceTime_L2_of_equiconvergence hT hρ hν_mem hv hequi
  have hsub_meas (m : ℕ) := (isLerayHopfWeakSolution_iff.1 (hv (φ m))).2.1
  have hsub_bd (m : ℕ) := lerayHopf_ae_l2_le (hν_mem (φ m)).1.le (hv (φ m))
  have hLp : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      Tendsto (fun m ↦ eLpNorm (fun t ↦ Real.sqrt (∫ z, ‖v (φ m) t z - v_lim t z‖ ^ 2 ∂μT))
        p (volume.restrict (Set.Ioo 0 T))) atTop (𝓝 0) := fun p hp1 hp_top ↦
    tendsto_LpH_of_tendsto_spaceTime_L2 hsub_meas hlim_meas hsub_bd htend2 hp1 hp_top
  have hwe : IsWeakEulerSolution T v₀ v_lim :=
    isWeakEulerSolution_of_lerayHopf_tendsto hT (fun m ↦ (hν_mem (φ m)).1)
      (hν_tend.comp hφ_mono.tendsto_atTop) (fun m ↦ hv (φ m)) hlim_meas htend2
  have hv₀_df : MemDivFreeH v₀ := (isWeakEulerSolution_iff.1 hwe).1
  obtain ⟨w, hw0, hw_df, hw_ae, hw_wcont, -, hw_en⟩ := exists_weaklyContinuous_euler_rep hT hwe
  have hw_eq_en : ∀ t ∈ Set.Icc 0 T, ∫ z, ‖w t z‖ ^ 2 ∂μT = ∫ z, ‖v₀ z‖ ^ 2 ∂μT := by
    intro t ht
    have hL_tend := (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul
      (tendsto_integral_norm_sq_periodicMollify hρ (hw_df t ht).memLp)).sub
      (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul
        (tendsto_integral_norm_sq_periodicMollify hρ hv₀_df.memLp))
    have hcomm_bd {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
        |(1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε (w t) z‖ ^ 2 ∂μT -
          (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT| ≤ Φ ε := by
      rw [hw_en hρ hε0 hε1 ht]
      have hcomm_tend := tendsto_commutator_integral_of_tendsto_spaceTime_L2 hρ hε0 hε1
        hsub_meas hlim_meas hsub_bd htend2 ht
      exact le_of_tendsto ((continuous_abs.continuousAt.tendsto).comp hcomm_tend)
        (Eventually.of_forall fun m ↦ hΦ_bd (φ m) hε0 hε1 t ht)
    have hL_zero : Tendsto (fun ε : ℝ ↦
        (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε (w t) z‖ ^ 2 ∂μT -
          (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hΦ_tend
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      rw [sub_zero, Real.norm_eq_abs]
      exact hcomm_bd hε0 hε1
    linarith [tendsto_nhds_unique hL_tend hL_zero]
  let vtilde : ℝ → Torus3 → Vec3 := fun t ↦
    if t ∈ Set.Ioo 0 T ∧ w t =ᵐ[μT] v_lim t then v_lim t else w t
  have hvtilde_ae_t (t : ℝ) : vtilde t =ᵐ[μT] w t := by
    dsimp only [vtilde]; split_ifs with h; exacts [h.2.symm, EventuallyEq.rfl]
  refine ⟨φ, v_lim, hφ_mono, hlim_meas, htend2, hLp, hwe, ?_, vtilde, ?_, ?_, ?_, ?_⟩
  · rw [conservesKineticEnergy_iff]
    filter_upwards [hw_ae, ae_restrict_mem measurableSet_Ioo] with t hwt ht
    exact (integral_congr_ae (hwt.symm.mono fun z hz ↦ by rw [hz])).trans
      (hw_eq_en t (Set.Ioo_subset_Icc_self ht))
  · exact (ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl 0 h.1.1)).trans hw0
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_ae] with t ht hwt
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ht, hwt⟩)
  · exact fun ψ hψ ↦ (hw_wcont ψ hψ).congr fun t _ ↦
      integral_congr_ae ((hvtilde_ae_t t).mono fun z hz ↦ congrArg (⟪·, ψ z⟫_ℝ) hz)
  · rw [conservesKineticEnergyEverywhere_iff]
    refine fun t ht ↦ ⟨memDivFreeH_iff.2 ?_, (integral_congr_ae ((hvtilde_ae_t t).mono
      fun z hz ↦ congrArg (‖·‖ ^ 2) hz)).trans (hw_eq_en t ht)⟩
    rcases memDivFreeH_iff.1 (hw_df t ht) with ⟨hm2, hmem⟩
    have hm2' : MemLp (vtilde t) 2 μT := hm2.ae_eq (hvtilde_ae_t t).symm
    exact ⟨hm2', by
      rwa [Lp.ext (hm2'.coeFn_toLp.trans ((hvtilde_ae_t t).trans hm2.coeFn_toLp.symm))]⟩

end Papers.arxiv_2307_04410

end
