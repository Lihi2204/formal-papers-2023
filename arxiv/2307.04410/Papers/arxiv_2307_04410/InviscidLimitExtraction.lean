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

public import Papers.arxiv_2307_04410.LerayHopfIdentity
public import Papers.arxiv_2307_04410.MollifierEstimates
public import Papers.arxiv_2307_04410.PeriodicSobolevBridge

import PaperLib.Analysis.Sobolev.BanachAubinLions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Inviscid Limit Mollified Compactness and Diagonal Subsequence Extraction

Extracts $L^2((0, T) \times \mathbb{T}^3)$ convergent subsequences from Leray–Hopf Navier–Stokes
weak solutions satisfying uniform mollifier equiconvergence via fixed-$\varepsilon$ periodic
Aubin–Lions compactness (`exists_subseq_mollified_cauchy`) and Cantor diagonalization
(`exists_subseq_tendsto_spaceTime_L2_of_equiconvergence`), and passes the $L^\infty(0, T; H)$
divergence-free slice property to the strong space-time limit.

## Source correspondence

* Section 4 (`main.tex`, lines 718–804):
  `exists_subseq_tendsto_spaceTime_L2_of_equiconvergence`,
  `memDivFreeH_and_l2_bd_of_tendsto_spaceTime_L2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Hilbert-Space Norm Bound and Smooth Divergence-Free Span Helper -/

private lemma eLpNorm_two_sq_eq_int' {F : Type*} [NormedAddCommGroup F] {u : Torus3 → F}
    (hu : MemLp u 2 μT) :
    (eLpNorm u 2 μT).toReal ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂μT := by
  rw [← hu.norm_toLp_sq, Lp.norm_def, eLpNorm_congr_ae hu.coeFn_toLp]

private lemma torusPartialDeriv_smul_loc' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : Torus3 → F} (hf : IsSmoothTorus f) (j : Fin 3) (z : Torus3) :
    torusPartialDeriv j (fun w ↦ c • f w) z = c • torusPartialDeriv j f z := by
  have hd : DifferentiableAt ℝ (fun h : Vec3 ↦ f (z + toTorus3 h)) 0 := by
    have hfn : (fun h : Vec3 ↦ f (z + toTorus3 h)) =
        fun h : Vec3 ↦ periodicLift f (principalLift z + h) := by
      ext h; simp [periodicLift_apply, map_add, toTorus3_principalLift]
    rw [hfn]
    exact ((isSmoothTorus_iff.1 hf).differentiable (by simp)).differentiableAt.comp 0
      ((differentiableAt_const _).add differentiableAt_id)
  rw [torusPartialDeriv_def, torusPartialDeriv_def]
  change (fderiv ℝ (c • fun h : Vec3 ↦ f (z + toTorus3 h)) 0) (EuclideanSpace.single j 1) = _
  rw [(hd.hasFDerivAt.const_smul c).fderiv, smul_apply]

private lemma exists_isSmoothDivFree_of_mem_smoothDivFreeL2 {f : Lp Vec3 2 μT}
    (hf : f ∈ smoothDivFreeL2Submodule) :
    ∃ u : Torus3 → Vec3, IsSmoothDivFree u ∧ (f : Torus3 → Vec3) =ᵐ[μT] u := by
  rw [smoothDivFreeL2Submodule_def] at hf
  refine Submodule.span_induction (fun _ ⟨u, hu, hgu⟩ ↦ ⟨u, hu, hgu⟩) ?_ ?_ ?_ hf
  · refine ⟨0, isSmoothDivFree_iff.2 ⟨?_, fun _ ↦ ?_⟩, Lp.coeFn_zero Vec3 2 μT⟩
    · rw [isSmoothTorus_iff, show periodicLift (0 : Torus3 → Vec3) = fun _ ↦ 0 from
        funext fun x ↦ by simp [periodicLift_apply]]
      exact contDiff_const
    · rw [torusDiv_def]; simp [torusPartialDeriv_def]
  · rintro a b _ _ ⟨u₁, hu₁, ha⟩ ⟨u₂, hu₂, hb⟩
    have h₁ := isSmoothDivFree_iff.1 hu₁; have h₂ := isSmoothDivFree_iff.1 hu₂
    refine ⟨u₁ + u₂, isSmoothDivFree_iff.2 ⟨?_, fun z ↦ ?_⟩, (Lp.coeFn_add a b).trans (ha.add hb)⟩
    · rw [isSmoothTorus_iff, show periodicLift (u₁ + u₂) = periodicLift u₁ + periodicLift u₂ from
        funext fun x ↦ by simp [periodicLift_apply]]
      exact (isSmoothTorus_iff.1 h₁.1).add (isSmoothTorus_iff.1 h₂.1)
    · rw [torusDiv_def]
      have hlin (i : Fin 3) : torusPartialDeriv i (fun w ↦ (u₁ + u₂) w i) z =
          torusPartialDeriv i (fun w ↦ u₁ w i) z + torusPartialDeriv i (fun w ↦ u₂ w i) z := by
        have hd (u : Torus3 → Vec3) (hu : IsSmoothTorus u) :
            DifferentiableAt ℝ (fun h : Vec3 ↦ u (z + toTorus3 h) i) 0 := by
          rw [show (fun h : Vec3 ↦ u (z + toTorus3 h) i) =
              fun h : Vec3 ↦ periodicLift (fun w ↦ u w i) (principalLift z + h) from
            funext fun h ↦ by simp [periodicLift_apply, map_add, toTorus3_principalLift]]
          exact ((isSmoothTorus_iff.1 (hu.coord i)).differentiable (by simp)).differentiableAt.comp
            0 ((differentiableAt_const _).add differentiableAt_id)
        rw [torusPartialDeriv_def, torusPartialDeriv_def, torusPartialDeriv_def]
        change (fderiv ℝ ((fun h : Vec3 ↦ u₁ (z + toTorus3 h) i) +
            (fun h : Vec3 ↦ u₂ (z + toTorus3 h) i)) 0) _ = _
        rw [fderiv_add (hd u₁ h₁.1) (hd u₂ h₂.1), add_apply]
      simp_rw [hlin, Finset.sum_add_distrib, ← torusDiv_def, h₁.2 z, h₂.2 z, add_zero]
  · rintro r a _ ⟨u, hu, ha⟩
    have hu' := isSmoothDivFree_iff.1 hu
    refine ⟨fun z ↦ r • u z, isSmoothDivFree_iff.2 ⟨?_, fun z ↦ ?_⟩,
      (Lp.coeFn_smul r a).trans (ha.mono fun z hz ↦ by simp [hz])⟩
    · rw [isSmoothTorus_iff, show periodicLift (fun z ↦ r • u z) = fun x ↦ r • periodicLift u x
        from funext fun x ↦ by simp [periodicLift_apply]]
      exact (isSmoothTorus_iff.1 hu'.1).const_smul r
    · rw [torusDiv_def]
      have hcoord (i : Fin 3) : (fun w ↦ (r • u w) i) = fun w ↦ r • u w i :=
        funext fun w ↦ by simp [smul_eq_mul]
      simp_rw [hcoord, torusPartialDeriv_smul_loc' r (hu'.1.coord _) _ z, smul_eq_mul,
        ← Finset.mul_sum, ← torusDiv_def, hu'.2 z, mul_zero]

private lemma norm_le_of_inner_smooth_le {d : divFreeHSubmodule} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (ψ : Torus3 → Vec3) (hψ : IsSmoothDivFree ψ),
      |⟪(d : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ| ≤
        C * ‖((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ‖) :
    ‖d‖ ≤ C := by
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0]; exact hC
  have hdense : ∀ f ∈ smoothDivFreeL2Submodule, |⟪(d : Lp Vec3 2 μT), f⟫_ℝ| ≤ C * ‖f‖ := by
    intro f hf
    obtain ⟨u, hu, hae⟩ := exists_isSmoothDivFree_of_mem_smoothDivFreeL2 hf
    have heq : f = ((isSmoothDivFree_iff.1 hu).1.memLp 2).toLp u :=
      Lp.ext (hae.trans ((isSmoothDivFree_iff.1 hu).1.memLp 2).coeFn_toLp.symm)
    rw [heq]; exact h u hu
  have hmem : (d : Lp Vec3 2 μT) ∈ closure (smoothDivFreeL2Submodule : Set (Lp Vec3 2 μT)) := by
    have hcoe : (divFreeHSubmodule : Set (Lp Vec3 2 μT)) =
        closure (smoothDivFreeL2Submodule : Set (Lp Vec3 2 μT)) :=
      (congrArg (fun S : Submodule ℝ (Lp Vec3 2 μT) ↦ (S : Set (Lp Vec3 2 μT)))
        divFreeHSubmodule_def).trans (Submodule.topologicalClosure_coe _)
    exact hcoe ▸ d.2
  have hsq : ‖d‖ ^ 2 ≤ C * ‖d‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * (‖d‖ + C + 1))
    have hδ : 0 < δ := div_pos hε (by positivity [norm_nonneg d])
    obtain ⟨f, hf_mem, hdf⟩ := Metric.mem_closure_iff.1 hmem δ hδ
    have hnf : ‖(d : Lp Vec3 2 μT) - f‖ < δ := by rwa [← dist_eq_norm]
    have hfn : ‖f‖ ≤ ‖d‖ + δ := by
      calc ‖f‖ = ‖(d : Lp Vec3 2 μT) - ((d : Lp Vec3 2 μT) - f)‖ := by abel_nf
        _ ≤ ‖(d : Lp Vec3 2 μT)‖ + ‖(d : Lp Vec3 2 μT) - f‖ := norm_sub_le _ _
        _ ≤ ‖d‖ + δ := add_le_add le_rfl hnf.le
    calc ‖d‖ ^ 2 = ⟪(d : Lp Vec3 2 μT), (d : Lp Vec3 2 μT)⟫_ℝ :=
          (real_inner_self_eq_norm_sq (d : Lp Vec3 2 μT)).symm
      _ = ⟪(d : Lp Vec3 2 μT), f⟫_ℝ + ⟪(d : Lp Vec3 2 μT), (d : Lp Vec3 2 μT) - f⟫_ℝ := by
          rw [← inner_add_right, add_sub_cancel]
      _ ≤ |⟪(d : Lp Vec3 2 μT), f⟫_ℝ| + |⟪(d : Lp Vec3 2 μT), (d : Lp Vec3 2 μT) - f⟫_ℝ| :=
          add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ C * ‖f‖ + ‖d‖ * ‖(d : Lp Vec3 2 μT) - f‖ :=
          add_le_add (hdense f hf_mem) (abs_real_inner_le_norm _ _)
      _ ≤ C * (‖d‖ + δ) + ‖d‖ * δ :=
          add_le_add (mul_le_mul_of_nonneg_left hfn hC)
            (mul_le_mul_of_nonneg_left hnf.le (norm_nonneg d))
      _ = C * ‖d‖ + (‖d‖ + C) * δ := by ring
      _ ≤ C * ‖d‖ + ε := by
          gcongr
          calc (‖d‖ + C) * δ
              ≤ (‖d‖ + C + 1) * (ε / (2 * (‖d‖ + C + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith) hδ.le
            _ = ε / 2 := by field_simp [show ‖d‖ + C + 1 ≠ 0 by positivity [norm_nonneg d]]
            _ ≤ ε := by linarith
  have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
  nlinarith

private lemma qmp_conv_slice {T : ℝ} :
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

private lemma aestronglyMeasurable_mollify_spaceTime {T : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {u : ℝ → Torus3 → Vec3}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hu1 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (u s) 1 μT) :
    AEStronglyMeasurable (Function.uncurry fun s z ↦ periodicMollify ρ ε (u s) z)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hK := (isSmoothTorus_periodizedKernel hρ hε0 hε1).continuous
  let F : ℝ × Torus3 → Torus3 → Vec3 := fun q w ↦ periodizedKernel ρ ε (q.2 - w) • u q.1 w
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) ((μI.prod μT).prod μT) :=
    ((hK.comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable).smul
      (hu_meas.comp_quasiMeasurePreserving (qmp_conv_slice (T := T)))
  refine hF_meas.integral_prod_right'.congr ?_
  have hsub : ∀ᵐ q : ℝ × Torus3 ∂(μI.prod μT), MemLp (u q.1) 1 μT :=
    (Measure.quasiMeasurePreserving_fst (μ := μI) (ν := μT)).ae hu1
  refine hsub.mono fun q _ ↦ ?_
  dsimp only [F, Function.uncurry_apply_pair]
  exact (periodicMollify_eq_torusIntegral_sub hρ hε0 hε1 (u q.1) q.2).symm

private lemma aestronglyMeasurable_grad_mollify_norm_sq' {T : ℝ} {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {u : ℝ → Torus3 → Vec3}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hu1 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), MemLp (u s) 1 μT) :
    AEStronglyMeasurable
      (fun s ↦ ∫ z, ‖torusSpatialGrad (periodicMollify ρ ε (u s)) z‖ ^ 2 ∂μT)
      (volume.restrict (Set.Ioo 0 T)) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have hK_cont (j : Fin 3) : Continuous (torusPartialDeriv j (periodizedKernel ρ ε)) :=
    ((isSmoothTorus_periodizedKernel hρ hε0 hε1).partialDeriv j).continuous
  let G_coord (p : Fin 3 × Fin 3) (q : ℝ × Torus3) : ℝ :=
    ∫ w : Torus3, torusPartialDeriv p.2 (periodizedKernel ρ ε) (q.2 - w) * u q.1 w p.1 ∂μT
  have hG_coord (p : Fin 3 × Fin 3) : AEStronglyMeasurable (G_coord p) (μI.prod μT) :=
    (((hK_cont p.2).comp (continuous_fst.snd.sub continuous_snd)).aestronglyMeasurable.mul
      (((EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp_aestronglyMeasurable
        hu_meas).comp_quasiMeasurePreserving (qmp_conv_slice (T := T)))).integral_prod_right'
  let G_mol (q : ℝ × Torus3) : Mat3 :=
    ∑ p : Fin 3 × Fin 3, G_coord p q • EuclideanSpace.single p (1 : ℝ)
  have hG_meas : AEStronglyMeasurable G_mol (μI.prod μT) :=
    Finset.aestronglyMeasurable_fun_sum _ fun p _ ↦ (hG_coord p).smul_const _
  refine (hG_meas.norm.pow 2).integral_prod_right'.congr ?_
  filter_upwards [hu1] with s hs1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hG_eq : G_mol (s, z) = torusSpatialGrad (periodicMollify ρ ε (u s)) z := by
    ext ⟨i, j⟩
    have hsi : MemLp (fun w ↦ u s w i) 1 μT := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hs1
    rw [show G_mol (s, z) (i, j) = G_coord (i, j) (s, z) by simp [G_mol, Pi.single_apply],
      torusSpatialGrad_apply,
      show (fun w ↦ periodicMollify ρ ε (u s) w i) = periodicMollify ρ ε (fun w ↦ u s w i) from
        funext fun w ↦ periodicMollify_comp_clm (EuclideanSpace.proj (𝕜 := ℝ) i) hρ hε0 hs1 w,
      torusPartialDeriv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hsi j z]
    simpa [G_coord, smul_eq_mul, sub_sub_cancel] using integral_sub_left_eq_self
      (fun w : Torus3 ↦ torusPartialDeriv j (periodizedKernel ρ ε) w * u s (z - w) i) μT z
  dsimp only [Pi.pow_apply]
  rw [hG_eq]

private lemma exists_subseq_mollified_cauchy {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ}
    (hρ : IsRadialMollifier ρ) {v₀ : Torus3 → Vec3} {νs : ℕ → ℝ}
    (hν_mem : ∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1) {v : ℕ → ℝ → Torus3 → Vec3}
    (hv : ∀ n, IsLerayHopfWeakSolution T (νs n) v₀ (v n))
    (k : ℕ) (φ₀ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ m₁ ≥ M, ∀ m₂ ≥ M,
        eLpNorm (fun p : ℝ × Torus3 ↦
            periodicMollify ρ (1 / ((k : ℝ) + 1)) (v (φ₀ (ψ m₁)) p.1) p.2 -
              periodicMollify ρ (1 / ((k : ℝ) + 1)) (v (φ₀ (ψ m₂)) p.1) p.2)
          2 ((volume.restrict (Set.Ioo 0 T)).prod μT) ≤ ENNReal.ofReal η := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let C₀ : ℝ := ∫ z, ‖v₀ z‖ ^ 2 ∂μT
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨Cg, hCg0, hCg⟩ := exists_const_torusSpatialGrad_periodicMollify_le hρ
  let K_sm (j : Fin 3) := (isSmoothTorus_periodizedKernel hρ hε0 hε1).partialDeriv j
  have hK_bd : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ (j : Fin 3) (z : Torus3),
      |torusPartialDeriv j (periodizedKernel ρ ε) z| ≤ CK := by
    have hbd (j : Fin 3) := IsCompact.exists_bound_of_continuousOn isCompact_univ
      (K_sm j).continuous.continuousOn
    let b (j : Fin 3) : ℝ := (hbd j).choose
    refine ⟨∑ j : Fin 3, max 0 (b j), Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _, fun j z ↦ ?_⟩
    exact ((hbd j).choose_spec z (Set.mem_univ _)).trans
      ((le_max_right 0 (b j)).trans
        (Finset.single_le_sum (fun i _ ↦ le_max_left 0 (b i)) (Finset.mem_univ j)))
  obtain ⟨CK, hCK0, hCK⟩ := hK_bd
  have hvol_nn : 0 ≤ μT.real Set.univ := MeasureTheory.measureReal_nonneg
  let Cproj : ℝ := 9 * CK * Real.sqrt (μT.real Set.univ)
  have hCproj_nn : 0 ≤ Cproj := by positivity
  have hper_m (m : ℕ) : ∃ W_rep D_rep : ℝ → divFreeHSubmodule,
      IntegrableOn D_rep (Set.Ioo 0 T) volume ∧
      (∀ t ∈ Set.Icc 0 T,
        W_rep t = mollifiedDivFreeH hρ hε0 hε1 (isLerayHopfWeakSolution_iff.1 (hv (φ₀ m))).1 +
          ∫ s in (0 : ℝ)..t, D_rep s) ∧
      (∀ᵐ t ∂μI, ∃ ht : MemDivFreeH (v (φ₀ m) t), W_rep t = mollifiedDivFreeH hρ hε0 hε1 ht) ∧
      (∫ s in Set.Ioo 0 T, ‖D_rep s‖ ^ 2 ≤
        Cproj ^ 2 * (2 * T * C₀ ^ 2 + 2 * μT.real Set.univ * (C₀ / 2))) ∧
      MemLp (fun s ↦ (D_rep s : Lp Vec3 2 μT)) 2 μI := by
    let ν := νs (φ₀ m)
    have hν0 : 0 < ν := (hν_mem (φ₀ m)).1
    have hν1 : ν ≤ 1 := (hν_mem (φ₀ m)).2
    obtain ⟨hv₀, hv_meas, _, ⟨G, hG_meas, hG_mem, hG_int, hG_weak, h_en⟩, _⟩ :=
      isLerayHopfWeakSolution_iff.1 (hv (φ₀ m))
    have hv_bd : ∀ᵐ t ∂μI, MemDivFreeH (v (φ₀ m) t) ∧ ∫ z, ‖v (φ₀ m) t z‖ ^ 2 ∂μT ≤ C₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨ht_df, ht_en⟩ := h_en t (Set.Ioo_subset_Icc_self ht)
      have hd_nn : 0 ≤ ν * ∫ τ in Set.Ioo 0 t, ∫ z, ‖G τ z‖ ^ 2 ∂μT :=
        mul_nonneg hν0.le (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _)
      exact ⟨ht_df, by linarith⟩
    have hG_tot : ν * ∫ τ in Set.Ioo 0 T, ∫ z, ‖G τ z‖ ^ 2 ∂μT ≤ C₀ / 2 := by
      obtain ⟨_, hT_en⟩ := h_en T (Set.right_mem_Icc.2 hT.le)
      have hvT_nn : 0 ≤ ∫ z, ‖v (φ₀ m) T z‖ ^ 2 ∂μT := integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    let A : ℝ → Torus3 → Mat3 := fun t z ↦ outerVec3 (v (φ₀ m) t z) (v (φ₀ m) t z) - ν • G t z
    have hA_meas : AEStronglyMeasurable (Function.uncurry A) (μI.prod μT) :=
      (continuous_outerVec3.comp_aestronglyMeasurable (hv_meas.prodMk hv_meas)).sub
        (hG_meas.const_smul ν)
    have hA_mem : ∀ᵐ t ∂μI, MemLp (A t) 1 μT := by
      filter_upwards [hv_bd, hG_mem] with t ⟨ht_df, _⟩ ⟨_, hG2⟩
      exact (memLp_outerVec3_self ht_df.memLp).sub ((hG2.mono_exponent one_le_two).const_smul ν)
    have hA_int_bd (t : ℝ) (ht_df : MemDivFreeH (v (φ₀ m) t))
        (ht_bd : ∫ z, ‖v (φ₀ m) t z‖ ^ 2 ∂μT ≤ C₀) (hG2 : MemLp (G t) 2 μT) :
        ∫ z, ‖A t z‖ ∂μT ≤ C₀ + Real.sqrt (μT.real Set.univ) * ν *
          Real.sqrt (∫ z, ‖G t z‖ ^ 2 ∂μT) := by
      have hi1 : Integrable (fun z ↦ ‖v (φ₀ m) t z‖ ^ 2) μT := by
        simpa only [norm_outerVec3, sq] using
          ((memLp_outerVec3_self ht_df.memLp).integrable le_rfl).norm
      have hi2 : Integrable (fun z ↦ ν * ‖G t z‖) μT :=
        (hG2.integrable one_le_two).norm.const_mul ν
      have hG_cs : ∫ z, ‖G t z‖ ∂μT ≤
          Real.sqrt (μT.real Set.univ) * Real.sqrt (∫ z, ‖G t z‖ ^ 2 ∂μT) := by
        have h1_mem : MemLp (fun _ : Torus3 ↦ (1 : ℝ)) 2 μT := memLp_const _
        have hgn_mem : MemLp (fun z ↦ ‖G t z‖) 2 μT := hG2.norm
        have hin : ∫ z, ‖G t z‖ ∂μT = ⟪h1_mem.toLp _, hgn_mem.toLp _⟫_ℝ := by
          rw [L2.inner_def]
          exact (integral_congr_ae ((h1_mem.coeFn_toLp.and hgn_mem.coeFn_toLp).mono fun z
            ⟨hz1, hz2⟩ ↦ by
            simp only [RCLike.inner_apply, conj_trivial] at *; rw [hz2, hz1, mul_one])).symm
        rw [hin]
        refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h1_mem.coeFn_toLp,
          eLpNorm_congr_ae hgn_mem.coeFn_toLp]
        have h1sq : (eLpNorm (fun _ : Torus3 ↦ (1 : ℝ)) 2 μT).toReal =
            Real.sqrt (μT.real Set.univ) := by
          rw [← Real.sqrt_sq ENNReal.toReal_nonneg, eLpNorm_two_sq_eq_int' h1_mem]
          simp [integral_const, smul_eq_mul, mul_one]
        have h2sq : (eLpNorm (fun z ↦ ‖G t z‖) 2 μT).toReal =
            Real.sqrt (∫ z, ‖G t z‖ ^ 2 ∂μT) := by
          rw [← Real.sqrt_sq ENNReal.toReal_nonneg, eLpNorm_two_sq_eq_int' hgn_mem]
          congr 1; exact integral_congr_ae (Eventually.of_forall fun z ↦ by
            dsimp only; rw [norm_norm])
        rw [h1sq, h2sq]
      calc ∫ z, ‖A t z‖ ∂μT
          ≤ ∫ z, (‖v (φ₀ m) t z‖ ^ 2 + ν * ‖G t z‖) ∂μT := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (hi1.add hi2) (Eventually.of_forall fun z ↦ ?_)
            dsimp only [A]; refine (norm_sub_le _ _).trans ?_
            rw [norm_outerVec3, sq, norm_smul, Real.norm_of_nonneg hν0.le]
        _ = (∫ z, ‖v (φ₀ m) t z‖ ^ 2 ∂μT) + ν * ∫ z, ‖G t z‖ ∂μT := by
            rw [integral_add hi1 hi2, integral_const_mul]
        _ ≤ C₀ + Real.sqrt (μT.real Set.univ) * ν * Real.sqrt (∫ z, ‖G t z‖ ^ 2 ∂μT) := by
            nlinarith [hG_cs]
    have hA_int : IntegrableOn (fun t ↦ ∫ z, ‖A t z‖ ∂μT) (Set.Ioo 0 T) volume := by
      refine ((integrable_const (C₀ + Real.sqrt (μT.real Set.univ) * ν)).add
        (hG_int.const_mul (Real.sqrt (μT.real Set.univ) * ν))).mono'
        hA_meas.norm.integral_prod_right' ?_
      filter_upwards [hv_bd, hG_mem] with t ⟨ht_df, ht_bd⟩ ⟨_, hG2⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hsq : Real.sqrt (∫ z, ‖G t z‖ ^ 2 ∂μT) ≤ 1 + ∫ z, ‖G t z‖ ^ 2 ∂μT := by
        nlinarith [sq_nonneg (Real.sqrt (∫ z, ‖G t z‖ ^ 2 ∂μT) - 1),
          Real.sq_sqrt (integral_nonneg (μ := μT) fun z ↦ sq_nonneg (‖G t z‖))]
      calc ∫ z, ‖A t z‖ ∂μT
          ≤ C₀ + Real.sqrt (μT.real Set.univ) * ν * Real.sqrt (∫ z, ‖G t z‖ ^ 2 ∂μT) :=
            hA_int_bd t ht_df ht_bd hG2
        _ ≤ C₀ + Real.sqrt (μT.real Set.univ) * ν * (1 + ∫ z, ‖G t z‖ ^ 2 ∂μT) := by gcongr
        _ = (C₀ + Real.sqrt (μT.real Set.univ) * ν) +
              (Real.sqrt (μT.real Set.univ) * ν) * ∫ z, ‖G t z‖ ^ 2 ∂μT := by ring
    have hweak : ∀ φ : ℝ → Torus3 → Vec3, IsTestFieldT T φ →
        ∫ t in Set.Ioo 0 T, ∫ z,
          (⟪v (φ₀ m) t z, deriv (fun s ↦ φ s z) t⟫_ℝ +
            ⟪A t z, torusSpatialGrad (φ t) z⟫_ℝ) ∂μT =
          - ∫ z, ⟪v₀ z, φ 0 z⟫_ℝ ∂μT := by
      intro φ hφ
      have hpw (t : ℝ) (z : Torus3) :
          ⟪v (φ₀ m) t z, deriv (fun s ↦ φ s z) t⟫_ℝ + ⟪A t z, torusSpatialGrad (φ t) z⟫_ℝ =
            ⟪v (φ₀ m) t z, deriv (fun s ↦ φ s z) t⟫_ℝ - ν * ⟪G t z, torusSpatialGrad (φ t) z⟫_ℝ +
              ⟪outerVec3 (v (φ₀ m) t z) (v (φ₀ m) t z), torusSpatialGrad (φ t) z⟫_ℝ := by
        dsimp only [A]; rw [inner_sub_left, inner_smul_left]; simp; ring
      simp_rw [hpw]; exact hG_weak φ hφ
    obtain ⟨W_rep, D_rep, hD_int, _, _, hW_int, hW_ae, hD_weak, _⟩ :=
      exists_continuous_mollified_pde_rep hT hρ hε0 hε1 hv₀ hv_meas ⟨C₀, hv_bd⟩
        hA_meas hA_mem hA_int hweak
    have hD_pw : ∀ᵐ s ∂μI, ‖D_rep s‖ ≤ Cproj * ∫ z, ‖A s z‖ ∂μT := by
      filter_upwards [hD_weak, hA_mem] with s hDw hsA
      refine norm_le_of_inner_smooth_le (mul_nonneg hCproj_nn (integral_nonneg fun _ ↦
        norm_nonneg _)) fun ψ hψ ↦ ?_
      rw [hDw ψ hψ]
      let ψL : Lp Vec3 2 μT := ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ
      have hψ_pt (z : Torus3) : ‖torusSpatialGrad (periodicMollify ρ ε ψ) z‖ ≤ Cproj * ‖ψL‖ := by
        have hψ2 : MemLp ψ 2 μT := (isSmoothDivFree_iff.1 hψ).1.memLp 2
        have hψ1 : MemLp ψ 1 μT := (isSmoothDivFree_iff.1 hψ).1.memLp 1
        have h_l1 : ∫ w, ‖ψ w‖ ∂μT ≤ Real.sqrt (μT.real Set.univ) * ‖ψL‖ := by
          have h1_mem : MemLp (fun _ : Torus3 ↦ (1 : ℝ)) 2 μT := memLp_const _
          have hgn_mem : MemLp (fun w ↦ ‖ψ w‖) 2 μT := hψ2.norm
          have hin : ∫ w, ‖ψ w‖ ∂μT = ⟪h1_mem.toLp _, hgn_mem.toLp _⟫_ℝ := by
            rw [L2.inner_def]
            exact (integral_congr_ae ((h1_mem.coeFn_toLp.and hgn_mem.coeFn_toLp).mono fun w
              ⟨hw1, hw2⟩ ↦ by
              simp only [RCLike.inner_apply, conj_trivial] at *; rw [hw2, hw1, mul_one])).symm
          have h1n : ‖h1_mem.toLp (fun _ : Torus3 ↦ (1 : ℝ))‖ = Real.sqrt (μT.real Set.univ) := by
            rw [← Real.sqrt_sq (norm_nonneg _), h1_mem.norm_toLp_sq]
            simp [integral_const, smul_eq_mul]
          have h2n : ‖hgn_mem.toLp (fun w ↦ ‖ψ w‖)‖ = ‖ψL‖ := by
            rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgn_mem.coeFn_toLp,
              eLpNorm_congr_ae hψ2.coeFn_toLp]
            congr 1; exact eLpNorm_norm _ hψ2.aestronglyMeasurable
          rw [hin, ← h1n, ← h2n]
          exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        have h_coord (p : Fin 3 × Fin 3) :
            |torusSpatialGrad (periodicMollify ρ ε ψ) z p| ≤
              CK * (Real.sqrt (μT.real Set.univ) * ‖ψL‖) := by
          have hpi : MemLp (fun w ↦ ψ w p.1) 1 μT :=
            (EuclideanSpace.proj (𝕜 := ℝ) p.1).comp_memLp' hψ1
          rw [torusSpatialGrad_apply,
            show (fun w ↦ periodicMollify ρ ε ψ w p.1) = periodicMollify ρ ε (fun w ↦ ψ w p.1)
              from funext fun w ↦ periodicMollify_comp_clm (EuclideanSpace.proj p.1) hρ hε0 hψ1 w,
            torusPartialDeriv_periodicMollify_eq_torusIntegral hρ hε0 hε1 hpi p.2 z,
            ← Real.norm_eq_abs]
          refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
          have hint_m : Integrable (fun w ↦ CK * ‖ψ (z - w)‖) μT :=
            (continuous_const.mul ((isSmoothDivFree_iff.1 hψ).1.continuous.comp
              (continuous_const.sub continuous_id)).norm).integrable_of_hasCompactSupport
              (.of_compactSpace _)
          calc ∫ w, ‖torusPartialDeriv p.2 (periodizedKernel ρ ε) w • ψ (z - w) p.1‖ ∂μT
              ≤ ∫ w, CK * ‖ψ (z - w)‖ ∂μT := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  hint_m (Eventually.of_forall fun w ↦ ?_)
                dsimp only; rw [smul_eq_mul, norm_mul, Real.norm_eq_abs]
                exact mul_le_mul (hCK p.2 w)
                  ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (ψ (z - w)) p.1))
                  (abs_nonneg _) hCK0
            _ = CK * ∫ w, ‖ψ (z - w)‖ ∂μT := integral_const_mul _ _
            _ = CK * ∫ w, ‖ψ w‖ ∂μT := by
                congr 1; exact integral_sub_left_eq_self (fun w ↦ ‖ψ w‖) μT z
            _ ≤ CK * (Real.sqrt (μT.real Set.univ) * ‖ψL‖) :=
                mul_le_mul_of_nonneg_left h_l1 hCK0
        have hsq : ‖torusSpatialGrad (periodicMollify ρ ε ψ) z‖ ^ 2 ≤
            (Cproj * ‖ψL‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ p : Fin 3 × Fin 3, ‖torusSpatialGrad (periodicMollify ρ ε ψ) z p‖ ^ 2
              ≤ ∑ _p : Fin 3 × Fin 3, (CK * (Real.sqrt (μT.real Set.univ) * ‖ψL‖)) ^ 2 := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (h_coord p) 2
            _ = 9 * (CK * (Real.sqrt (μT.real Set.univ) * ‖ψL‖)) ^ 2 := by simp
            _ ≤ (Cproj * ‖ψL‖) ^ 2 := by
                have hnn_sq : 0 ≤ (CK * Real.sqrt (μT.real Set.univ) * ‖ψL‖) ^ 2 := sq_nonneg _
                dsimp only [Cproj]; ring_nf; nlinarith [hnn_sq]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hCproj_nn (norm_nonneg _))
          (by norm_num : 2 ≠ 0)).1 hsq
      rw [← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hint_dom : Integrable (fun z ↦ ‖A s z‖ * (Cproj * ‖ψL‖)) μT :=
        (hsA.integrable le_rfl).norm.mul_const _
      calc ∫ z, ‖⟪A s z, torusSpatialGrad (periodicMollify ρ ε ψ) z⟫_ℝ‖ ∂μT
          ≤ ∫ z, ‖A s z‖ * (Cproj * ‖ψL‖) ∂μT := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              hint_dom (Eventually.of_forall fun z ↦ ?_)
            dsimp only; rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hψ_pt z) (norm_nonneg _))
        _ = (Cproj * ∫ z, ‖A s z‖ ∂μT) * ‖ψL‖ := by rw [integral_mul_const]; ring
    have hD_sq_maj : ∀ᵐ s ∂μI, ‖D_rep s‖ ^ 2 ≤
        Cproj ^ 2 * (2 * C₀ ^ 2 + 2 * μT.real Set.univ * ν * ∫ z, ‖G s z‖ ^ 2 ∂μT) := by
      filter_upwards [hD_pw, hv_bd, hG_mem] with s hDs ⟨hs_df, hs_bd⟩ ⟨_, hG2⟩
      have hAs := hA_int_bd s hs_df hs_bd hG2
      have hAs_nn : 0 ≤ ∫ z, ‖A s z‖ ∂μT := integral_nonneg fun _ ↦ norm_nonneg _
      have hG_sq_nn : 0 ≤ ∫ z, ‖G s z‖ ^ 2 ∂μT := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq1 : ‖D_rep s‖ ^ 2 ≤ Cproj ^ 2 * (∫ z, ‖A s z‖ ∂μT) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) hDs 2).trans_eq (mul_pow _ _ 2)
      have hsq2 : (∫ z, ‖A s z‖ ∂μT) ^ 2 ≤
          2 * C₀ ^ 2 + 2 * μT.real Set.univ * ν * ∫ z, ‖G s z‖ ^ 2 ∂μT := by
        have h_ab : (C₀ + Real.sqrt (μT.real Set.univ) * ν *
            Real.sqrt (∫ z, ‖G s z‖ ^ 2 ∂μT)) ^ 2 ≤
            2 * C₀ ^ 2 + 2 * (Real.sqrt (μT.real Set.univ) * ν *
              Real.sqrt (∫ z, ‖G s z‖ ^ 2 ∂μT)) ^ 2 := by
          nlinarith [sq_nonneg (C₀ - Real.sqrt (μT.real Set.univ) * ν *
            Real.sqrt (∫ z, ‖G s z‖ ^ 2 ∂μT))]
        have h_sim : (Real.sqrt (μT.real Set.univ) * ν *
            Real.sqrt (∫ z, ‖G s z‖ ^ 2 ∂μT)) ^ 2 ≤
            μT.real Set.univ * ν * ∫ z, ‖G s z‖ ^ 2 ∂μT := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hvol_nn, Real.sq_sqrt hG_sq_nn]
          have hν_sq : ν ^ 2 ≤ ν := by nlinarith [hν0, hν1]
          calc μT.real Set.univ * ν ^ 2 * ∫ z, ‖G s z‖ ^ 2 ∂μT
              _ ≤ μT.real Set.univ * ν * ∫ z, ‖G s z‖ ^ 2 ∂μT := by gcongr
        refine (pow_le_pow_left₀ hAs_nn hAs 2).trans (h_ab.trans ?_)
        nlinarith [h_sim]
      exact hsq1.trans (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _))
    have hD_sq_int : Integrable (fun s ↦ ‖(D_rep s : Lp Vec3 2 μT)‖ ^ 2) μI := by
      have hm_dom : Integrable (fun s ↦
          Cproj ^ 2 * (2 * C₀ ^ 2 + 2 * μT.real Set.univ * ν * ∫ z, ‖G s z‖ ^ 2 ∂μT)) μI :=
        ((integrable_const (2 * C₀ ^ 2)).add
          (hG_int.const_mul (2 * μT.real Set.univ * ν))).const_mul _
      refine hm_dom.mono' (hD_int.aestronglyMeasurable.norm.pow 2) ?_
      filter_upwards [hD_sq_maj] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hs
    have hD_mem : MemLp (fun s ↦ (D_rep s : Lp Vec3 2 μT)) 2 μI :=
      (memLp_two_iff_integrable_sq_norm
        (divFreeHSubmodule.subtypeL.continuous.comp_aestronglyMeasurable
          hD_int.aestronglyMeasurable)).2 hD_sq_int
    have hD_bd : ∫ s in Set.Ioo 0 T, ‖(D_rep s : Lp Vec3 2 μT)‖ ^ 2 ≤
        Cproj ^ 2 * (2 * T * C₀ ^ 2 + 2 * μT.real Set.univ * (C₀ / 2)) := by
      have hm_dom : Integrable (fun s ↦
          Cproj ^ 2 * (2 * C₀ ^ 2 + 2 * μT.real Set.univ * ν * ∫ z, ‖G s z‖ ^ 2 ∂μT)) μI :=
        ((integrable_const (2 * C₀ ^ 2)).add
          (hG_int.const_mul (2 * μT.real Set.univ * ν))).const_mul _
      refine (integral_mono_ae hD_sq_int hm_dom hD_sq_maj).trans ?_
      rw [integral_const_mul, integral_add (integrable_const _) (hG_int.const_mul _),
        integral_const, smul_eq_mul, show μI.real Set.univ = T by
          simp [μI, Measure.real_def, Real.volume_Ioo, hT.le],
        integral_const_mul]
      calc Cproj ^ 2 * (T * (2 * C₀ ^ 2) + 2 * μT.real Set.univ * ν * ∫ τ in Set.Ioo 0 T,
              ∫ z, ‖G τ z‖ ^ 2 ∂μT)
          = Cproj ^ 2 * (2 * T * C₀ ^ 2 + 2 * μT.real Set.univ *
              (ν * ∫ τ in Set.Ioo 0 T, ∫ z, ‖G τ z‖ ^ 2 ∂μT)) := by ring
        _ ≤ Cproj ^ 2 * (2 * T * C₀ ^ 2 + 2 * μT.real Set.univ * (C₀ / 2)) := by gcongr
    refine ⟨W_rep, D_rep, hD_int, hW_int, hW_ae, ?_, hD_mem⟩
    exact hD_bd
  choose W_rep D_rep hD_int hW_int hW_ae hD_bd hDW_mem using hper_m
  let W_fn (m : ℕ) (t : ℝ) (z : Torus3) : Vec3 := periodicMollify ρ ε (v (φ₀ m) t) z
  let DW (m : ℕ) (s : ℝ) : Lp Vec3 2 μT := (D_rep m s : Lp Vec3 2 μT)
  have hW_meas (m : ℕ) : AEStronglyMeasurable (Function.uncurry (W_fn m)) (μI.prod μT) := by
    obtain ⟨_, hv_meas, _, ⟨_, _, _, _, _, h_en⟩, _⟩ :=
      isLerayHopfWeakSolution_iff.1 (hv (φ₀ m))
    have hu1 : ∀ᵐ t ∂μI, MemLp (v (φ₀ m) t) 1 μT :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        (h_en t (Set.Ioo_subset_Icc_self ht)).1.memLp.mono_exponent one_le_two
    exact aestronglyMeasurable_mollify_spaceTime hρ hε0 hε1 hv_meas hu1
  have hW_sm (m : ℕ) : ∀ᵐ t ∂μI, IsSmoothTorus (W_fn m t) := by
    obtain ⟨_, _, _, ⟨_, _, _, _, _, h_en⟩, _⟩ := isLerayHopfWeakSolution_iff.1 (hv (φ₀ m))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1
      (h_en t (Set.Ioo_subset_Icc_self ht)).1)).1
  have hW_bd_all (m : ℕ) :
      IntegrableOn (fun t ↦ (∫ z, ‖W_fn m t z‖ ^ 2 ∂μT) +
          ∫ z, ‖torusSpatialGrad (W_fn m t) z‖ ^ 2 ∂μT) (Set.Ioo 0 T) volume ∧
        ∫ t in Set.Ioo 0 T,
          ((∫ z, ‖W_fn m t z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad (W_fn m t) z‖ ^ 2 ∂μT) ≤
          T * (C₀ + (Cg * ε⁻¹) ^ 2 * C₀) := by
    obtain ⟨_, hv_meas, _, ⟨G, _, _, _, _, h_en⟩, _⟩ :=
      isLerayHopfWeakSolution_iff.1 (hv (φ₀ m))
    have hu1 : ∀ᵐ t ∂μI, MemLp (v (φ₀ m) t) 1 μT :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        (h_en t (Set.Ioo_subset_Icc_self ht)).1.memLp.mono_exponent one_le_two
    have hm1 := ((hW_meas m).norm.pow 2).integral_prod_right'
    have hm2 := aestronglyMeasurable_grad_mollify_norm_sq' hρ hε0 hε1 hv_meas hu1
    have hpw : ∀ᵐ t ∂μI,
        (∫ z, ‖W_fn m t z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad (W_fn m t) z‖ ^ 2 ∂μT ≤
          C₀ + (Cg * ε⁻¹) ^ 2 * C₀ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      obtain ⟨ht_df, ht_en⟩ := h_en t (Set.Ioo_subset_Icc_self ht)
      have hν_nn : 0 ≤ νs (φ₀ m) * ∫ τ in Set.Ioo 0 t, ∫ z, ‖G τ z‖ ^ 2 ∂μT :=
        mul_nonneg (hν_mem (φ₀ m)).1.le
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      have ht_C0 : ∫ z, ‖v (φ₀ m) t z‖ ^ 2 ∂μT ≤ C₀ := by linarith
      have hw2 : MemLp (W_fn m t) 2 μT :=
        (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 ht_df)).1.memLp 2
      have hg2 : MemLp (torusSpatialGrad (W_fn m t)) 2 μT :=
        ((isSmoothDivFree_iff.1
          (isSmoothDivFree_periodicMollify hρ hε0 hε1 ht_df)).1.spatialGrad).memLp 2
      have h1 : ∫ z, ‖W_fn m t z‖ ^ 2 ∂μT ≤ C₀ := by
        rw [← eLpNorm_two_sq_eq_int' hw2]
        have hr := ENNReal.toReal_mono ht_df.memLp.eLpNorm_lt_top.ne
          (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two ht_df.memLp.aestronglyMeasurable)
        exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2).trans
          ((eLpNorm_two_sq_eq_int' ht_df.memLp).symm ▸ ht_C0)
      have h2 : ∫ z, ‖torusSpatialGrad (W_fn m t) z‖ ^ 2 ∂μT ≤ (Cg * ε⁻¹) ^ 2 * C₀ := by
        have hraw := hCg hε0 one_le_two ht_df.memLp
        have hm_top :
            (ENNReal.ofReal (Cg * ε⁻¹) * eLpNorm (v (φ₀ m) t) 2 μT) ≠ (∞ : ℝ≥0∞) :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht_df.memLp.eLpNorm_lt_top.ne
        have hr := ENNReal.toReal_mono hm_top hraw
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hCg0.le (inv_nonneg.2 hε0.le))]
          at hr
        rw [← eLpNorm_two_sq_eq_int' hg2]
        calc (eLpNorm (torusSpatialGrad (W_fn m t)) 2 μT).toReal ^ 2
            ≤ ((Cg * ε⁻¹) * (eLpNorm (v (φ₀ m) t) 2 μT).toReal) ^ 2 :=
              pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
          _ = (Cg * ε⁻¹) ^ 2 * ∫ z, ‖v (φ₀ m) t z‖ ^ 2 ∂μT := by
              rw [mul_pow, eLpNorm_two_sq_eq_int' ht_df.memLp]
          _ ≤ (Cg * ε⁻¹) ^ 2 * C₀ := mul_le_mul_of_nonneg_left ht_C0 (sq_nonneg _)
      exact add_le_add h1 h2
    have hint : IntegrableOn (fun t ↦ (∫ z, ‖W_fn m t z‖ ^ 2 ∂μT) +
        ∫ z, ‖torusSpatialGrad (W_fn m t) z‖ ^ 2 ∂μT) (Set.Ioo 0 T) volume := by
      refine (integrable_const (C₀ + (Cg * ε⁻¹) ^ 2 * C₀)).mono' (hm1.add hm2) ?_
      filter_upwards [hpw] with t ht
      have hnn : 0 ≤ (∫ z, ‖W_fn m t z‖ ^ 2 ∂μT) +
          ∫ z, ‖torusSpatialGrad (W_fn m t) z‖ ^ 2 ∂μT :=
        add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      exact ht
    refine ⟨hint, ?_⟩
    calc ∫ t in Set.Ioo 0 T,
          ((∫ z, ‖W_fn m t z‖ ^ 2 ∂μT) + ∫ z, ‖torusSpatialGrad (W_fn m t) z‖ ^ 2 ∂μT)
        ≤ ∫ _t in Set.Ioo 0 T, (C₀ + (Cg * ε⁻¹) ^ 2 * C₀) :=
          setIntegral_mono_ae_restrict hint (integrable_const _) hpw
      _ = T * (C₀ + (Cg * ε⁻¹) ^ 2 * C₀) := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
  have hanti (m : ℕ) : ∃ c : Lp Vec3 2 μT, ∀ᵐ t ∂μI,
      ∃ ht : MemLp (W_fn m t) 2 μT, ht.toLp (W_fn m t) = c + ∫ s in (0 : ℝ)..t, DW m s := by
    let hv₀_df := (isLerayHopfWeakSolution_iff.1 (hv (φ₀ m))).1
    refine ⟨(mollifiedDivFreeH hρ hε0 hε1 hv₀_df : Lp Vec3 2 μT), ?_⟩
    have hD_ii : IntervalIntegrable (D_rep m) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (hD_int m)
    filter_upwards [hW_ae m, ae_restrict_mem measurableSet_Ioo] with t ⟨ht_df, hwt⟩ ht_Ioo
    have hw_sm2 : MemLp (W_fn m t) 2 μT :=
      (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 ht_df)).1.memLp 2
    refine ⟨hw_sm2, ?_⟩
    have htoLp : hw_sm2.toLp (W_fn m t) = (mollifiedDivFreeH hρ hε0 hε1 ht_df : Lp Vec3 2 μT) :=
      Lp.ext (hw_sm2.coeFn_toLp.trans (coeFn_mollifiedDivFreeH hρ hε0 hε1 ht_df).symm)
    rw [htoLp, ← congrArg Subtype.val hwt, hW_int m t (Set.Ioo_subset_Icc_self ht_Ioo)]
    have hD_sub : IntervalIntegrable (D_rep m) volume 0 t :=
      hD_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (Icc_subset_uIcc (Set.Ioo_subset_Icc_self ht_Ioo)))
    change divFreeHSubmodule.subtypeL
        (mollifiedDivFreeH hρ hε0 hε1 hv₀_df + ∫ s in (0 : ℝ)..t, D_rep m s) = _
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm divFreeHSubmodule.subtypeL hD_sub]
    rfl
  obtain ⟨ψ, w_lim, hψ_mono, _, hψ_tend⟩ := exists_subseq_tendsto_spaceTime_L2_of_H1_bound hT
    hW_meas hW_sm (fun m ↦ (hW_bd_all m).1)
    ⟨T * (C₀ + (Cg * ε⁻¹) ^ 2 * C₀), fun m ↦ (hW_bd_all m).2⟩
    hDW_mem ⟨Cproj ^ 2 * (2 * T * C₀ ^ 2 + 2 * μT.real Set.univ * (C₀ / 2)), hD_bd⟩ hanti
  refine ⟨ψ, hψ_mono, fun η hη ↦ ?_⟩
  have hη2 : 0 < η / 2 := half_pos hη
  have hlt : Set.Iio (ENNReal.ofReal (η / 2)) ∈ 𝓝 (0 : ℝ≥0∞) :=
    Iio_mem_nhds (ENNReal.ofReal_pos.2 hη2)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hψ_tend hlt)
  refine ⟨M, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  have hdiff_eq : (fun p : ℝ × Torus3 ↦ W_fn (ψ m₁) p.1 p.2 - W_fn (ψ m₂) p.1 p.2) =
      (fun p : ℝ × Torus3 ↦ W_fn (ψ m₁) p.1 p.2 - w_lim p.1 p.2) -
        (fun p : ℝ × Torus3 ↦ W_fn (ψ m₂) p.1 p.2 - w_lim p.1 p.2) := by
    ext p; dsimp only [Pi.sub_apply]; abel_nf
  calc eLpNorm (fun p : ℝ × Torus3 ↦ W_fn (ψ m₁) p.1 p.2 - W_fn (ψ m₂) p.1 p.2) 2 (μI.prod μT)
      = eLpNorm ((fun p : ℝ × Torus3 ↦ W_fn (ψ m₁) p.1 p.2 - w_lim p.1 p.2) -
          (fun p : ℝ × Torus3 ↦ W_fn (ψ m₂) p.1 p.2 - w_lim p.1 p.2)) 2 (μI.prod μT) := by
        rw [hdiff_eq]
    _ ≤ eLpNorm (fun p : ℝ × Torus3 ↦ W_fn (ψ m₁) p.1 p.2 - w_lim p.1 p.2) 2 (μI.prod μT) +
          eLpNorm (fun p : ℝ × Torus3 ↦ W_fn (ψ m₂) p.1 p.2 - w_lim p.1 p.2) 2 (μI.prod μT) :=
        eLpNorm_sub_le one_le_two
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add (hM m₁ hm₁).le (hM m₂ hm₂).le
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη2.le hη2.le, add_halves]

/-! ### 2. Space-Time $L^2$ Embedding, Diagonalization, and Limit Slice Property -/

/-- Any Leray–Hopf Navier–Stokes weak solution with viscosity $\nu \ge 0$ satisfies
$v(t) \in H$ and $\|v(t)\|_{L^2}^2 \le \|v_0\|_{L^2}^2$ for a.e. $t \in (0, T)$. -/
theorem lerayHopf_ae_l2_le {T ν : ℝ} (hν : 0 ≤ ν) {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3}
    (hv : IsLerayHopfWeakSolution T ν v₀ v) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (v t) ∧ ∫ z, ‖v t z‖ ^ 2 ∂μT ≤ ∫ z, ‖v₀ z‖ ^ 2 ∂μT := by
  obtain ⟨_, _, _, ⟨G, _, _, _, _, h_en⟩, _⟩ := isLerayHopfWeakSolution_iff.1 hv
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨ht_df, ht_en⟩ := h_en t (Set.Ioo_subset_Icc_self ht)
  have hd_nn : 0 ≤ ν * ∫ τ in Set.Ioo 0 t, ∫ z, ‖G τ z‖ ^ 2 ∂μT :=
    mul_nonneg hν (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)
  exact ⟨ht_df, by linarith⟩

/-- A jointly measurable space-time vector field with uniformly $L^2(\mathbb{T}^3)$-bounded time
slices lies in $L^2((0, T) \times \mathbb{T}^3)$. -/
theorem memLp_prod_two_of_ae_l2_le {T C₀ : ℝ} {u : ℝ → Torus3 → Vec3}
    (hu_meas : AEStronglyMeasurable (Function.uncurry u)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (u t) 2 μT)
    (hu_bd : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), ∫ z, ‖u t z‖ ^ 2 ∂μT ≤ C₀) :
    MemLp (Function.uncurry u) 2 ((volume.restrict (Set.Ioo 0 T)).prod μT) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu_meas,
    ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hprod_meas : AEMeasurable (fun p : ℝ × Torus3 ↦ ‖Function.uncurry u p‖ₑ ^ (2 : ℝ))
      (μI.prod μT) := hu_meas.eNorm.pow_const 2
  rw [lintegral_prod _ hprod_meas]
  have hslice : ∀ᵐ t ∂μI, ∫⁻ z : Torus3, ‖u t z‖ₑ ^ (2 : ℝ) ∂μT ≤ ENNReal.ofReal (max C₀ 0) := by
    filter_upwards [hu_mem, hu_bd] with t ht2 htb
    have h_int : ∫⁻ z : Torus3, ‖u t z‖ₑ ^ (2 : ℝ) ∂μT =
        ENNReal.ofReal (∫ z, ‖u t z‖ ^ 2 ∂μT) := by
      rw [ofReal_integral_eq_lintegral_ofReal (ht2.integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun z ↦ ?_
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h_int]
    exact ENNReal.ofReal_le_ofReal (htb.trans (le_max_left _ _))
  exact (lintegral_mono_ae hslice).trans_lt
    (((lintegral_const (ENNReal.ofReal (max C₀ 0))).trans (mul_comm _ _)).trans_lt
      (ENNReal.mul_lt_top (measure_lt_top μI _) ENNReal.ofReal_lt_top))

/-- **Cantor diagonal compactness**: extracts a strongly convergent subsequence in
$L^2((0, T) \times \mathbb{T}^3)$ from a sequence of Leray–Hopf Navier–Stokes weak solutions
satisfying uniform mollifier equiconvergence in $L^2((0, T) \times \mathbb{T}^3)$. -/
theorem exists_subseq_tendsto_spaceTime_L2_of_equiconvergence
    {T : ℝ} (hT : 0 < T) {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {v₀ : Torus3 → Vec3}
    {νs : ℕ → ℝ} (hν_mem : ∀ n, νs n ∈ Set.Ioc (0 : ℝ) 1)
    {v : ℕ → ℝ → Torus3 → Vec3} (hv : ∀ n, IsLerayHopfWeakSolution T (νs n) v₀ (v n))
    (hequi : ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∀ n : ℕ,
      eLpNorm (fun p : ℝ × Torus3 ↦
        v n p.1 p.2 - periodicMollify ρ (1 / ((k : ℝ) + 1)) (v n p.1) p.2) 2
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ≤ ENNReal.ofReal η) :
    ∃ (φ : ℕ → ℕ) (v_lim : ℝ → Torus3 → Vec3),
      StrictMono φ ∧
      AEStronglyMeasurable (Function.uncurry v_lim)
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ∧
      Tendsto (fun m ↦ eLpNorm (fun p : ℝ × Torus3 ↦
          v (φ m) p.1 p.2 - v_lim p.1 p.2) 2
          ((volume.restrict (Set.Ioo 0 T)).prod μT)) atTop (𝓝 0) := by
  classical
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have h_step (k : ℕ) (φ₀ : ℕ → ℕ) :=
    exists_subseq_mollified_cauchy hT hρ hν_mem hv k φ₀
  let stepψ : ℕ → (ℕ → ℕ) → (ℕ → ℕ) := fun k φ₀ ↦ (h_step k φ₀).choose
  let seq : ℕ → (ℕ → ℕ) := Nat.rec id fun k prev ↦ prev ∘ stepψ k prev
  have hseq_mono : ∀ k, StrictMono (seq k) :=
    Nat.rec strictMono_id fun k ih ↦ ih.comp (h_step k (seq k)).choose_spec.1
  let φ : ℕ → ℕ := fun m ↦ seq m m
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
    (hseq_mono m (Nat.lt_succ_self m)).trans_le
      ((hseq_mono m).monotone ((h_step m (seq m)).choose_spec.1.id_le (m + 1)))
  have htail (k d m : ℕ) : ∃ j : ℕ, m ≤ j ∧ seq (k + d) m = seq k j := by
    induction d generalizing m with
    | zero => exact ⟨m, le_rfl, rfl⟩
    | succ d ih =>
      obtain ⟨j, hj1, hj2⟩ := ih (stepψ (k + d) (seq (k + d)) m)
      exact ⟨j, ((h_step (k + d) (seq (k + d))).choose_spec.1.id_le m).trans hj1, hj2⟩
  have hU_mem (n : ℕ) : MemLp (Function.uncurry (v n)) 2 (μI.prod μT) := by
    have hv_bd := lerayHopf_ae_l2_le (hν_mem n).1.le (hv n)
    exact memLp_prod_two_of_ae_l2_le (isLerayHopfWeakSolution_iff.1 (hv n)).2.1
      (hv_bd.mono fun _ h ↦ h.1.memLp) (hv_bd.mono fun _ h ↦ h.2)
  let U (n : ℕ) : Lp Vec3 2 (μI.prod μT) := (hU_mem n).toLp (Function.uncurry (v n))
  have hU_cau : CauchySeq fun m ↦ U (φ m) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨k, hk⟩ := hequi (η / 4) (by positivity)
    obtain ⟨M, hM⟩ := (h_step k (seq k)).choose_spec.2 (η / 4) (by positivity)
    refine ⟨max (k + 1) M, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    have hm₁_k : k + 1 ≤ m₁ := (le_max_left _ _).trans hm₁
    have hm₂_k : k + 1 ≤ m₂ := (le_max_left _ _).trans hm₂
    have hm₁_M : M ≤ m₁ := (le_max_right _ _).trans hm₁
    have hm₂_M : M ≤ m₂ := (le_max_right _ _).trans hm₂
    obtain ⟨j₁, hj₁_ge, hj₁_eq⟩ := htail (k + 1) (m₁ - (k + 1)) m₁
    obtain ⟨j₂, hj₂_ge, hj₂_eq⟩ := htail (k + 1) (m₂ - (k + 1)) m₂
    rw [Nat.add_sub_cancel' hm₁_k] at hj₁_eq
    rw [Nat.add_sub_cancel' hm₂_k] at hj₂_eq
    let εk : ℝ := 1 / ((k : ℝ) + 1)
    let f₁ : ℝ × Torus3 → Vec3 := fun p ↦ v (φ m₁) p.1 p.2
    let f₂ : ℝ × Torus3 → Vec3 := fun p ↦ v (φ m₂) p.1 p.2
    let g₁ : ℝ × Torus3 → Vec3 := fun p ↦ periodicMollify ρ εk (v (φ m₁) p.1) p.2
    let g₂ : ℝ × Torus3 → Vec3 := fun p ↦ periodicMollify ρ εk (v (φ m₂) p.1) p.2
    have hsplit : f₁ - f₂ = (f₁ - g₁) + (g₁ - g₂) - (f₂ - g₂) := by
      ext p; dsimp only [Pi.sub_apply, Pi.add_apply]; abel_nf
    have hmid : eLpNorm (g₁ - g₂) 2 (μI.prod μT) ≤ ENNReal.ofReal (η / 4) := by
      have hsub1 : φ m₁ = seq k (stepψ k (seq k) j₁) := hj₁_eq
      have hsub2 : φ m₂ = seq k (stepψ k (seq k) j₂) := hj₂_eq
      change eLpNorm (fun p : ℝ × Torus3 ↦
        periodicMollify ρ εk (v (φ m₁) p.1) p.2 - periodicMollify ρ εk (v (φ m₂) p.1) p.2) 2
        (μI.prod μT) ≤ _
      rw [hsub1, hsub2]
      exact hM j₁ (hm₁_M.trans hj₁_ge) j₂ (hm₂_M.trans hj₂_ge)
    have hnorm_le : eLpNorm (f₁ - f₂) 2 (μI.prod μT) ≤ ENNReal.ofReal (3 * η / 4) := by
      rw [hsplit]
      calc eLpNorm ((f₁ - g₁) + (g₁ - g₂) - (f₂ - g₂)) 2 (μI.prod μT)
          ≤ eLpNorm ((f₁ - g₁) + (g₁ - g₂)) 2 (μI.prod μT) +
              eLpNorm (f₂ - g₂) 2 (μI.prod μT) := eLpNorm_sub_le one_le_two
        _ ≤ (eLpNorm (f₁ - g₁) 2 (μI.prod μT) + eLpNorm (g₁ - g₂) 2 (μI.prod μT)) +
              eLpNorm (f₂ - g₂) 2 (μI.prod μT) :=
            add_le_add (eLpNorm_add_le one_le_two) le_rfl
        _ ≤ (ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4)) + ENNReal.ofReal (η / 4) :=
            add_le_add (add_le_add (hk (φ m₁)) hmid) (hk (φ m₂))
        _ = ENNReal.ofReal (3 * η / 4) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hdist_eq : dist (U (φ m₁)) (U (φ m₂)) = (eLpNorm (f₁ - f₂) 2 (μI.prod μT)).toReal := by
      rw [dist_eq_norm, Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      exact (Lp.coeFn_sub (U (φ m₁)) (U (φ m₂))).trans
        (((hU_mem (φ m₁)).coeFn_toLp.and (hU_mem (φ m₂)).coeFn_toLp).mono fun p ⟨h1, h2⟩ ↦ by
          dsimp only [Pi.sub_apply, f₁, f₂] at *; rw [h1, h2]; rfl)
    rw [hdist_eq]
    have hreal : (eLpNorm (f₁ - f₂) 2 (μI.prod μT)).toReal ≤ 3 * η / 4 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    linarith
  obtain ⟨U_lim, hU_lim⟩ := cauchySeq_tendsto_of_complete hU_cau
  refine ⟨φ, fun t z ↦ (U_lim : ℝ × Torus3 → Vec3) (t, z), hφ_mono,
    Lp.aestronglyMeasurable U_lim, ?_⟩
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun m ↦ U (φ m)) U_lim).1 hU_lim).congr fun m ↦ ?_
  refine eLpNorm_congr_ae ((hU_mem (φ m)).coeFn_toLp.mono fun p hp ↦ ?_)
  dsimp only [Pi.sub_apply]; rw [hp]; rfl

private lemma ae_memLp_slice_of_memLp_prod {T : ℝ} {w : ℝ → Torus3 → Vec3}
    (hw_meas : AEStronglyMeasurable (Function.uncurry w)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hw_lp : MemLp (Function.uncurry w) 2 ((volume.restrict (Set.Ioo 0 T)).prod μT)) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (w t) 2 μT := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let g := hw_meas.mk (Function.uncurry w)
  have hg_sm := hw_meas.stronglyMeasurable_mk
  have hae_slice : ∀ᵐ t ∂μI, w t =ᵐ[μT] fun z ↦ g (t, z) :=
    Measure.ae_ae_of_ae_prod hw_meas.ae_eq_mk
  have hprod_lt :
      ∫⁻ p : ℝ × Torus3, ‖Function.uncurry w p‖ₑ ^ (2 : ℝ) ∂(μI.prod μT) < (∞ : ℝ≥0∞) := by
    have h := hw_lp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hw_meas,
      ENNReal.toReal_ofNat] at h
    by_contra htop
    have heq :
        ∫⁻ p : ℝ × Torus3, ‖Function.uncurry w p‖ₑ ^ (2 : ℝ) ∂(μI.prod μT) = (∞ : ℝ≥0∞) :=
      top_le_iff.1 (not_lt.1 htop)
    rw [heq, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact lt_irrefl (∞ : ℝ≥0∞) h
  have hprod_meas : AEMeasurable (fun p : ℝ × Torus3 ↦ ‖Function.uncurry w p‖ₑ ^ (2 : ℝ))
      (μI.prod μT) := hw_meas.eNorm.pow_const 2
  rw [lintegral_prod _ hprod_meas] at hprod_lt
  have hslice_lt : ∀ᵐ t ∂μI, ∫⁻ z : Torus3, ‖w t z‖ₑ ^ (2 : ℝ) ∂μT < (∞ : ℝ≥0∞) :=
    ae_lt_top' hprod_meas.lintegral_prod_right' hprod_lt.ne
  filter_upwards [hae_slice, hslice_lt] with t hts htlt
  have hmeas_t : AEStronglyMeasurable (w t) μT :=
    (hg_sm.comp_measurable measurable_prodMk_left).aestronglyMeasurable.congr hts.symm
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_t,
    ENNReal.toReal_ofNat]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) htlt.ne

private lemma memDivFreeH_limit_of_l2_tendsto {C₀ : ℝ} {uk : ℕ → Torus3 → Vec3}
    {w : Torus3 → Vec3} (hw2 : MemLp w 2 μT)
    (huk : ∀ k, MemDivFreeH (uk k) ∧ ∫ z, ‖uk k z‖ ^ 2 ∂μT ≤ C₀)
    (htend : Tendsto (fun k ↦ ∫ z, ‖uk k z - w z‖ ^ 2 ∂μT) atTop (𝓝 0)) :
    MemDivFreeH w ∧ ∫ z, ‖w z‖ ^ 2 ∂μT ≤ C₀ := by
  let Uk : ℕ → Lp Vec3 2 μT := fun k ↦ (huk k).1.memLp.toLp (uk k)
  let W : Lp Vec3 2 μT := hw2.toLp w
  have hUk_norm_sub (k : ℕ) : ‖Uk k - W‖ ^ 2 = ∫ z, ‖uk k z - w z‖ ^ 2 ∂μT := by
    have hsub := (huk k).1.memLp.sub hw2
    have hdiff_lp : Uk k - W = hsub.toLp (uk k - w) :=
      Lp.ext ((Lp.coeFn_sub _ _).trans (((huk k).1.memLp.coeFn_toLp.and hw2.coeFn_toLp).mono
        fun z ⟨h1, h2⟩ ↦ by dsimp only [Pi.sub_apply] at *; rw [h1, h2]) |>.trans
        hsub.coeFn_toLp.symm)
    rw [hdiff_lp, hsub.norm_toLp_sq]; rfl
  have hUk_tend : Tendsto Uk atTop (𝓝 W) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), hUk_norm_sub k]) ?_
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp htend).congr'
      (Eventually.of_forall fun _ ↦ rfl) |>.trans_eq (by rw [Real.sqrt_zero])
  have hW_mem : W ∈ divFreeHSubmodule := by
    have hcoe : (divFreeHSubmodule : Set (Lp Vec3 2 μT)) =
        closure (smoothDivFreeL2Submodule : Set (Lp Vec3 2 μT)) :=
      (congrArg (fun S : Submodule ℝ (Lp Vec3 2 μT) ↦ (S : Set (Lp Vec3 2 μT)))
        divFreeHSubmodule_def).trans (Submodule.topologicalClosure_coe _)
    have hcl : IsClosed (divFreeHSubmodule : Set (Lp Vec3 2 μT)) := by
      rw [hcoe]; exact isClosed_closure
    refine hcl.mem_of_tendsto hUk_tend (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨_, hk_in⟩ := memDivFreeH_iff.1 (huk k).1
    exact hk_in
  refine ⟨memDivFreeH_iff.2 ⟨hw2, hW_mem⟩, ?_⟩
  rw [← hw2.norm_toLp_sq]
  refine le_of_tendsto ((continuous_norm.pow 2).continuousAt.tendsto.comp hUk_tend)
    (Eventually.of_forall fun k ↦ ?_)
  change ‖Uk k‖ ^ 2 ≤ C₀
  rw [(huk k).1.memLp.norm_toLp_sq]
  exact (huk k).2

private lemma eLpNorm_one_slice_sq_eq_spaceTime {T : ℝ} {u v : ℝ → Torus3 → Vec3}
    (hdiff_meas : AEStronglyMeasurable (fun p : ℝ × Torus3 ↦ u p.1 p.2 - v p.1 p.2)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hu_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (u t) 2 μT)
    (hv_slice : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (v t) 2 μT) :
    eLpNorm (fun t ↦ ∫ z, ‖u t z - v t z‖ ^ 2 ∂μT) 1 (volume.restrict (Set.Ioo 0 T)) =
      eLpNorm (fun p : ℝ × Torus3 ↦ u p.1 p.2 - v p.1 p.2) 2
        ((volume.restrict (Set.Ioo 0 T)).prod μT) ^ (2 : ℝ) := by
  have hd_meas : AEStronglyMeasurable (fun t ↦ ∫ z, ‖u t z - v t z‖ ^ 2 ∂μT)
      (volume.restrict (Set.Ioo 0 T)) :=
    (hdiff_meas.norm.pow 2).integral_prod_right'
  have h_int_ae : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ‖∫ z, ‖u t z - v t z‖ ^ 2 ∂μT‖ₑ = ∫⁻ z : Torus3, ‖u t z - v t z‖ₑ ^ (2 : ℝ) ∂μT := by
    filter_upwards [hu_slice, hv_slice] with t ht1 ht2
    have hsub2 : MemLp (fun z ↦ u t z - v t z) 2 μT := ht1.sub ht2
    rw [Real.eNorm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal (hsub2.integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hprod :
      (∫⁻ p : ℝ × Torus3, ‖u p.1 p.2 - v p.1 p.2‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict (Set.Ioo 0 T)).prod μT)) =
        ∫⁻ t, ∫⁻ z : Torus3, ‖u t z - v t z‖ₑ ^ (2 : ℝ) ∂μT ∂volume.restrict (Set.Ioo 0 T) :=
    lintegral_prod (fun p : ℝ × Torus3 ↦ ‖u p.1 p.2 - v p.1 p.2‖ₑ ^ (2 : ℝ))
      (hdiff_meas.eNorm.pow_const 2)
  have hpow :
      eLpNorm (fun p : ℝ × Torus3 ↦ u p.1 p.2 - v p.1 p.2) 2
          ((volume.restrict (Set.Ioo 0 T)).prod μT) ^ (2 : ℝ) =
        ∫⁻ p : ℝ × Torus3, ‖u p.1 p.2 - v p.1 p.2‖ₑ ^ (2 : ℝ)
          ∂((volume.restrict (Set.Ioo 0 T)).prod μT) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hdiff_meas,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  rw [eLpNorm_one_eq_lintegral_eNorm hd_meas, lintegral_congr_ae h_int_ae, ← hprod, hpow]

/-- Strong $L^2((0, T) \times \mathbb{T}^3)$ convergence of a sequence of divergence-free fields
satisfying uniform a.e. $L^2(\mathbb{T}^3)$ norm bounds transfers `MemDivFreeH` and the $L^2$
norm bound to a.e. time slice of the limit. -/
theorem memDivFreeH_and_l2_bd_of_tendsto_spaceTime_L2 {T C₀ : ℝ}
    {u : ℕ → ℝ → Torus3 → Vec3} {u_lim : ℝ → Torus3 → Vec3}
    (hu_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (u n))
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hlim_meas : AEStronglyMeasurable (Function.uncurry u_lim)
      ((volume.restrict (Set.Ioo 0 T)).prod μT))
    (hu_bd : ∀ n, ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (u n t) ∧ ∫ z, ‖u n t z‖ ^ 2 ∂μT ≤ C₀)
    (htend2 : Tendsto (fun n ↦ eLpNorm (fun p : ℝ × Torus3 ↦
        u n p.1 p.2 - u_lim p.1 p.2) 2 ((volume.restrict (Set.Ioo 0 T)).prod μT))
      atTop (𝓝 0)) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      MemDivFreeH (u_lim t) ∧ ∫ z, ‖u_lim t z‖ ^ 2 ∂μT ≤ C₀ := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend2 (Iio_mem_nhds (ENNReal.ofReal_pos.2 zero_lt_one)))
  have huN_mem : MemLp (Function.uncurry (u N)) 2 (μI.prod μT) :=
    memLp_prod_two_of_ae_l2_le (hu_meas N) ((hu_bd N).mono fun _ h ↦ h.1.memLp)
      ((hu_bd N).mono fun _ h ↦ h.2)
  have hdiff_mem : MemLp (fun p : ℝ × Torus3 ↦ u N p.1 p.2 - u_lim p.1 p.2) 2 (μI.prod μT) :=
    (hN N le_rfl).trans ENNReal.ofReal_lt_top
  have hlim_prod : MemLp (Function.uncurry u_lim) 2 (μI.prod μT) :=
    (huN_mem.sub hdiff_mem).ae_eq (Eventually.of_forall fun p ↦ sub_sub_cancel _ _)
  have hlim_slice_2 : ∀ᵐ t ∂μI, MemLp (u_lim t) 2 μT :=
    ae_memLp_slice_of_memLp_prod hlim_meas hlim_prod
  have hd_tend1 : Tendsto (fun n ↦ eLpNorm (fun t ↦ ∫ z, ‖u n t z - u_lim t z‖ ^ 2 ∂μT) 1 μI)
      atTop (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0
    exact (hrpow.comp htend2).congr fun n ↦ (eLpNorm_one_slice_sq_eq_spaceTime (T := T)
      (u := u n) (v := u_lim) ((hu_meas n).sub hlim_meas)
      ((hu_bd n).mono fun _ h ↦ h.1.memLp) hlim_slice_2).symm
  have hd_tend1' : Tendsto (fun n ↦ eLpNorm ((fun k t ↦ ∫ z, ‖u k t z - u_lim t z‖ ^ 2 ∂μT) n -
      (fun _ ↦ (0 : ℝ))) 1 μI) atTop (𝓝 0) :=
    hd_tend1.congr fun n ↦ by congr 1; funext t; exact (sub_zero _).symm
  obtain ⟨ψ, _, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (f := fun k t ↦ ∫ z, ‖u k t z - u_lim t z‖ ^ 2 ∂μT)
      (g := fun _ ↦ (0 : ℝ)) one_ne_zero hd_tend1').exists_seq_tendsto_ae
  filter_upwards [hlim_slice_2, hψ_ae, ae_all_iff.2 fun k ↦ hu_bd (ψ k)] with
    t ht_2 ht_tend ht_u
  exact memDivFreeH_limit_of_l2_tendsto (uk := fun k ↦ u (ψ k) t) ht_2 ht_u ht_tend

end Papers.arxiv_2307_04410

end


