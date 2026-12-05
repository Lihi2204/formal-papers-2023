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

public import Papers.arxiv_2307_04410.EnergyIdentity

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Weakly Continuous Representative of Weak 3D Euler Solutions

Constructs the canonical weakly continuous representative $\tilde{v} \in C_w([0, T]; H)$ of any
weak Euler solution `IsWeakEulerSolution T v₀ v`, preserving initial datum $\tilde{v}(0) = v_0$,
matching $v$ a.e. in time, and satisfying the mollified Constantin–E–Titi identity at every
$t \in [0, T]$.

## Source correspondence

* Section 3 (`main.tex`, lines 489–506, 615–620):
  * Weakly continuous Euler representative in $C_w([0, T]; H)$:
    `exists_weaklyContinuous_euler_rep`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_04410

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal RealInnerProductSpace

private lemma torusPartialDeriv_smul_loc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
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

private lemma torusSpatialGrad_add_smooth {ψ₁ ψ₂ : Torus3 → Vec3}
    (h₁ : IsSmoothTorus ψ₁) (h₂ : IsSmoothTorus ψ₂) (z : Torus3) :
    torusSpatialGrad (ψ₁ + ψ₂) z = torusSpatialGrad ψ₁ z + torusSpatialGrad ψ₂ z := by
  ext ⟨i, j⟩
  have hlift : (fun h : Vec3 ↦ (ψ₁ + ψ₂) (z + toTorus3 h) i) =
      (fun h : Vec3 ↦ ψ₁ (z + toTorus3 h) i) + (fun h : Vec3 ↦ ψ₂ (z + toTorus3 h) i) := rfl
  have hd (u : Torus3 → Vec3) (hu : IsSmoothTorus u) :
      DifferentiableAt ℝ (fun h : Vec3 ↦ u (z + toTorus3 h) i) 0 := by
    have hl : (fun h : Vec3 ↦ u (z + toTorus3 h) i) =
        fun h : Vec3 ↦ periodicLift (fun w ↦ u w i) (principalLift z + h) := by
      ext h; simp [periodicLift_apply, map_add, toTorus3_principalLift]
    rw [hl]
    exact ((isSmoothTorus_iff.1 (hu.coord i)).differentiable (by simp)).differentiableAt.comp 0
      ((differentiableAt_const _).add differentiableAt_id)
  simp only [torusSpatialGrad_apply, torusPartialDeriv_def, PiLp.add_apply]
  change (fderiv ℝ (fun h : Vec3 ↦ (ψ₁ + ψ₂) (z + toTorus3 h) i) 0) _ = _
  rw [hlift, fderiv_add (hd ψ₁ h₁) (hd ψ₂ h₂), add_apply]

private lemma torusSpatialGrad_smul_smooth (c : ℝ) {ψ : Torus3 → Vec3}
    (hψ : IsSmoothTorus ψ) (z : Torus3) :
    torusSpatialGrad (fun w ↦ c • ψ w) z = c • torusSpatialGrad ψ z := by
  ext ⟨i, j⟩
  have hfn : (fun w ↦ (c • ψ w) i) = fun w ↦ c • ψ w i := by ext w; simp [smul_eq_mul]
  rw [torusSpatialGrad_apply, hfn, torusPartialDeriv_smul_loc c (hψ.coord i) j z,
    PiLp.smul_apply, torusSpatialGrad_apply]

private lemma tendsto_sup_norm_periodicMollify_sub {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ)
    {F : Torus3 → Mat3} (hF : Continuous F) :
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, ∀ z : Torus3,
      ‖periodicMollify ρ (1 / ((n : ℝ) + 1)) F z - F z‖ ≤ η := by
  intro η hη
  let K : Set (Torus3 × Vec3) := Set.univ ×ˢ Metric.closedBall 0 1
  let Φ : Torus3 × Vec3 → Mat3 := fun p ↦ F (p.1 - toTorus3 p.2) - F p.1
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 1)
  have hΦ : Continuous Φ := (hF.comp (continuous_fst.sub (continuous_toTorus3.comp
    continuous_snd))).sub (hF.comp continuous_fst)
  obtain ⟨δ, hδ0, hδ⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hΦ.continuousOn) η hη
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ0 zero_lt_one)
  refine ⟨N, fun n hn z ↦ ?_⟩
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε0 : 0 < ε := by positivity
  have hε_lt : ε < min δ 1 :=
    (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hN
  have hint_ker : Integrable (MeasureTheory.rescaledMollifier ρ ε) volume :=
    MeasureTheory.integrable_rescaledMollifier hε0 hρ.integrable
  have hFz : F z = ∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y • F z := by
    rw [integral_smul_const, MeasureTheory.integral_rescaledMollifier hε0, hρ.integral_eq_one,
      one_smul]
  have hi1 := integrable_rescaledMollifier_smul_sub hρ hε0
    (hF.memLp_of_hasCompactSupport (.of_compactSpace _)) z
  have hi2 : Integrable (fun y : Vec3 ↦ MeasureTheory.rescaledMollifier ρ ε y • F z) volume :=
    hint_ker.smul_const (F z)
  rw [periodicMollify_apply, hFz, ← integral_sub hi1 hi2]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  calc ∫ y : Vec3, ‖MeasureTheory.rescaledMollifier ρ ε y • F (z - toTorus3 y) -
        MeasureTheory.rescaledMollifier ρ ε y • F z‖
      ≤ ∫ y : Vec3, MeasureTheory.rescaledMollifier ρ ε y * η := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_ker.mul_const η) (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [← smul_sub]
        have hnn : 0 ≤ MeasureTheory.rescaledMollifier ρ ε y :=
          MeasureTheory.rescaledMollifier_nonneg hε0.le hρ.nonneg y
        by_cases hy : ε ≤ ‖y‖
        · rw [MeasureTheory.rescaledMollifier_eq_zero_of_le_norm hε0
            (fun _ hw ↦ hρ.eq_zero_of_one_le_norm hw) hy, zero_smul, norm_zero, zero_mul]
        · push Not at hy
          rw [norm_smul, Real.norm_of_nonneg hnn]
          refine mul_le_mul_of_nonneg_left ?_ hnn
          have hy1 : ‖y‖ ≤ 1 := (hy.trans (hε_lt.trans_le (min_le_right _ _))).le
          have hyδ : ‖y‖ < δ := hy.trans (hε_lt.trans_le (min_le_left _ _))
          have hdist : dist (z, y) (z, (0 : Vec3)) < δ := by
            rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg y)]
            exact hyδ
          have hle := (hδ (z, y) ⟨Set.mem_univ z, mem_closedBall_zero_iff.2 hy1⟩
            (z, 0) ⟨Set.mem_univ z, mem_closedBall_zero_iff.2 (by simp)⟩ hdist).le
          simpa [Φ, dist_zero_right] using hle
    _ = η := by
        rw [integral_mul_const, MeasureTheory.integral_rescaledMollifier hε0,
          hρ.integral_eq_one, one_mul]

private lemma exists_isSmoothDivFree_of_mem_smoothDivFreeL2Submodule {f : Lp Vec3 2 μT}
    (hf : f ∈ smoothDivFreeL2Submodule) :
    ∃ u : Torus3 → Vec3, IsSmoothDivFree u ∧ (f : Torus3 → Vec3) =ᵐ[μT] u := by
  rw [smoothDivFreeL2Submodule_def] at hf
  refine Submodule.span_induction (fun g ⟨u, hu, hgu⟩ ↦ ⟨u, hu, hgu⟩) ?_ ?_ ?_ hf
  · refine ⟨0, isSmoothDivFree_iff.2 ⟨?_, fun _ ↦ ?_⟩, Lp.coeFn_zero Vec3 2 μT⟩
    · rw [isSmoothTorus_iff, show periodicLift (0 : Torus3 → Vec3) = fun _ ↦ 0 from
        funext fun x ↦ by simp [periodicLift_apply]]
      exact contDiff_const
    · rw [torusDiv_def]; simp [torusPartialDeriv_def]
  · rintro a b _ _ ⟨u₁, hu₁, ha⟩ ⟨u₂, hu₂, hb⟩
    have h₁ := isSmoothDivFree_iff.1 hu₁
    have h₂ := isSmoothDivFree_iff.1 hu₂
    refine ⟨u₁ + u₂, isSmoothDivFree_iff.2 ⟨?_, fun z ↦ ?_⟩, (Lp.coeFn_add a b).trans (ha.add hb)⟩
    · rw [isSmoothTorus_iff]
      have hlift : periodicLift (u₁ + u₂) = periodicLift u₁ + periodicLift u₂ :=
        funext fun x ↦ by simp [periodicLift_apply]
      rw [hlift]; exact (isSmoothTorus_iff.1 h₁.1).add (isSmoothTorus_iff.1 h₂.1)
    · rw [torusDiv_def]
      have hlin (i : Fin 3) :
          torusPartialDeriv i (fun w ↦ (u₁ + u₂) w i) z =
            torusPartialDeriv i (fun w ↦ u₁ w i) z +
              torusPartialDeriv i (fun w ↦ u₂ w i) z := by
        have hlift : (fun h : Vec3 ↦ (u₁ + u₂) (z + toTorus3 h) i) =
            (fun h : Vec3 ↦ u₁ (z + toTorus3 h) i) +
              (fun h : Vec3 ↦ u₂ (z + toTorus3 h) i) := rfl
        have hd (u : Torus3 → Vec3) (hu : IsSmoothTorus u) :
            DifferentiableAt ℝ (fun h : Vec3 ↦ u (z + toTorus3 h) i) 0 := by
          have hl : (fun h : Vec3 ↦ u (z + toTorus3 h) i) =
              fun h : Vec3 ↦ periodicLift (fun w ↦ u w i) (principalLift z + h) := by
            ext h; simp [periodicLift_apply, map_add, toTorus3_principalLift]
          rw [hl]
          exact ((isSmoothTorus_iff.1 (hu.coord i)).differentiable (by simp)).differentiableAt.comp
            0 ((differentiableAt_const _).add differentiableAt_id)
        rw [torusPartialDeriv_def, torusPartialDeriv_def, torusPartialDeriv_def,
          show (fun h : Vec3 ↦ (u₁ + u₂) (z + toTorus3 h) i) = _ from hlift,
          fderiv_add (hd u₁ h₁.1) (hd u₂ h₂.1), add_apply]
      simp_rw [hlin, Finset.sum_add_distrib, ← torusDiv_def, h₁.2 z, h₂.2 z, add_zero]
  · rintro r a _ ⟨u, hu, ha⟩
    have hu' := isSmoothDivFree_iff.1 hu
    refine ⟨fun z ↦ r • u z, isSmoothDivFree_iff.2 ⟨?_, fun z ↦ ?_⟩,
      (Lp.coeFn_smul r a).trans (ha.mono fun z hz ↦ by simp [hz])⟩
    · rw [isSmoothTorus_iff]
      have hlift : periodicLift (fun z ↦ r • u z) = fun x ↦ r • periodicLift u x :=
        funext fun x ↦ by simp [periodicLift_apply]
      rw [hlift]; exact (isSmoothTorus_iff.1 hu'.1).const_smul r
    · rw [torusDiv_def]
      have hcoord (i : Fin 3) : (fun w ↦ (r • u w) i) = fun w ↦ r • u w i := by
        ext w; simp [smul_eq_mul]
      simp_rw [hcoord, torusPartialDeriv_smul_loc r (hu'.1.coord _) _ z, smul_eq_mul,
        ← Finset.mul_sum, ← torusDiv_def, hu'.2 z, mul_zero]

/-- Weakly continuous representative $\tilde{v} \in C_w([0, T]; H)$ of any weak Euler solution,
preserving initial datum $\tilde{v}(0) = v_0$, matching $v$ a.e. in time, and satisfying the
mollified Constantin–E–Titi identity at every $t \in [0, T]$. -/
theorem exists_weaklyContinuous_euler_rep {T : ℝ} (hT : 0 < T)
    {v₀ : Torus3 → Vec3} {v : ℝ → Torus3 → Vec3} (hv : IsWeakEulerSolution T v₀ v) :
    ∃ vtilde : ℝ → Torus3 → Vec3,
      vtilde 0 = v₀ ∧
      (∀ t ∈ Set.Icc 0 T, MemDivFreeH (vtilde t)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), vtilde t =ᵐ[μT] v t) ∧
      (∀ ψ : Torus3 → Vec3, IsSmoothDivFree ψ →
        ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ψ z⟫_ℝ ∂μT) (Set.Icc 0 T)) ∧
      (∀ h : divFreeHSubmodule,
        ContinuousOn (fun t ↦ ∫ z, ⟪vtilde t z, ((h : Lp Vec3 2 μT) : Torus3 → Vec3) z⟫_ℝ ∂μT)
          (Set.Icc 0 T)) ∧
      (∀ {ρ : Vec3 → ℝ}, IsRadialMollifier ρ → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
        (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε (vtilde t) z‖ ^ 2 ∂μT -
            (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT =
          ∫ s in Set.Ioo 0 t,
            (∫ z, ⟪cetRemainder ρ ε (v s) z,
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
              ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                  (v s z - periodicMollify ρ ε (v s) z),
                torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)) := by
  classical
  obtain ⟨hv₀, hv_meas, ⟨C, hv_bd⟩, hv_weak⟩ := isWeakEulerSolution_iff.1 hv
  let A : ℝ → Torus3 → Mat3 := fun t z ↦ outerVec3 (v t z) (v t z)
  have hA_meas : AEStronglyMeasurable (Function.uncurry A)
      ((volume.restrict (Set.Ioo 0 T)).prod μT) :=
    continuous_outerVec3.comp_aestronglyMeasurable (hv_meas.prodMk hv_meas)
  have hA_mem : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), MemLp (A t) 1 μT :=
    hv_bd.mono fun t ⟨ht_df, _⟩ ↦ memLp_outerVec3_self ht_df.memLp
  have hA_int : IntegrableOn (fun t ↦ ∫ z, ‖A t z‖ ∂μT) (Set.Ioo 0 T) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    refine (integrable_const (max C 0)).mono' hA_meas.norm.integral_prod_right' ?_
    filter_upwards [hv_bd] with t ⟨_, hbd⟩
    have hnn : 0 ≤ ∫ z, ‖A t z‖ ∂μT := integral_nonneg fun _ ↦ norm_nonneg _
    have h_eq : ∫ z, ‖A t z‖ ∂μT = ∫ z, ‖v t z‖ ^ 2 ∂μT := by
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [A]; rw [norm_outerVec3, sq]
    rw [Real.norm_of_nonneg hnn, h_eq]; exact hbd.trans (le_max_left _ _)
  let M : ℝ := Real.sqrt (max C 0)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hW_bd_fn : ∀ {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1),
      ∃ W D : ℝ → divFreeHSubmodule,
        IntegrableOn D (Set.Ioo 0 T) volume ∧
        ContinuousOn W (Set.Icc 0 T) ∧
        W 0 = mollifiedDivFreeH hρ hε0 hε1 hv₀ ∧
        (∀ t ∈ Set.Icc 0 T, W t = mollifiedDivFreeH hρ hε0 hε1 hv₀ + ∫ s in (0 : ℝ)..t, D s) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
          ∃ ht : MemDivFreeH (v t), W t = mollifiedDivFreeH hρ hε0 hε1 ht) ∧
        (∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∀ (ψ : Torus3 → Vec3) (hψ : IsSmoothDivFree ψ),
          ⟪(D s : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ =
            ∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ ε ψ) z⟫_ℝ ∂μT) ∧
        (∀ t ∈ Set.Icc 0 T,
          (1 / 2 : ℝ) * ‖W t‖ ^ 2 - (1 / 2 : ℝ) * ∫ z, ‖periodicMollify ρ ε v₀ z‖ ^ 2 ∂μT =
            ∫ s in Set.Ioo 0 t,
              (∫ z, ⟪cetRemainder ρ ε (v s) z,
                  torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT -
                ∫ z, ⟪outerVec3 (v s z - periodicMollify ρ ε (v s) z)
                    (v s z - periodicMollify ρ ε (v s) z),
                  torusSpatialGrad (periodicMollify ρ ε (v s)) z⟫_ℝ ∂μT)) ∧
        (∀ t ∈ Set.Icc 0 T, ‖W t‖ ≤ M) := by
    intro ρ hρ ε hε0 hε1
    obtain ⟨W, D, hD_int, hW_cont, hW0, hW_int, hW_ae, hD_weak, hW_en⟩ :=
      exists_continuous_mollified_pde_rep hT hρ hε0 hε1 hv₀ hv_meas ⟨C, hv_bd⟩
        hA_meas hA_mem hA_int hv_weak
    refine ⟨W, D, hD_int, hW_cont, hW0, hW_int, hW_ae, hD_weak, fun t ht ↦ ?_,
      continuousOn_norm_le_of_ae_Ioo hT hW_cont ?_⟩
    · rw [hW_en t ht]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
        hv_bd] with s ⟨hs_df, _⟩
      exact integral_inner_periodicMollify_outerVec3_eq_commutator hρ hε0 hε1 hs_df
    · filter_upwards [hW_ae, hv_bd] with t ⟨ht_df, hwt⟩ ⟨_, hbd⟩
      refine Real.le_sqrt_of_sq_le ?_
      rw [hwt, norm_sq_mollifiedDivFreeH]
      have hv2 := ht_df.memLp
      have hm2 :=
        (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1 ht_df)).1.memLp 2
      have hnr : ‖hm2.toLp (periodicMollify ρ ε (v t))‖ ≤ ‖hv2.toLp (v t)‖ := by
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hm2.coeFn_toLp,
          eLpNorm_congr_ae hv2.coeFn_toLp]
        exact ENNReal.toReal_mono hv2.eLpNorm_lt_top.ne
          (eLpNorm_periodicMollify_le_self hρ hε0 hε1 one_le_two hv2.aestronglyMeasurable)
      have hsq : ∫ z, ‖periodicMollify ρ ε (v t) z‖ ^ 2 ∂μT ≤ ∫ z, ‖v t z‖ ^ 2 ∂μT := by
        rw [← hm2.norm_toLp_sq, ← hv2.norm_toLp_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hnr 2
      exact hsq.trans (hbd.trans (le_max_left _ _))
  let G (ψ : Torus3 → Vec3) (t : ℝ) : ℝ :=
    ∫ z, ⟪v₀ z, ψ z⟫_ℝ ∂μT +
      ∫ s in (0 : ℝ)..t, ∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT
  have hG_int (ψ : Torus3 → Vec3) (hψ : IsSmoothTorus ψ) :
      IntegrableOn (fun s ↦ ∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT) (Set.Ioo 0 T) volume := by
    obtain ⟨Mg, hMg⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
      hψ.spatialGrad.continuous.continuousOn
    have hmeas_prod : AEStronglyMeasurable
        (fun p : ℝ × Torus3 ↦ ⟪A p.1 p.2, torusSpatialGrad ψ p.2⟫_ℝ)
        ((volume.restrict (Set.Ioo 0 T)).prod μT) :=
      hA_meas.inner hψ.spatialGrad.continuous.aestronglyMeasurable.comp_snd
    have hmeas : AEStronglyMeasurable (fun s ↦ ∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT)
        (volume.restrict (Set.Ioo 0 T)) :=
      hmeas_prod.integral_prod_right'
    refine (hA_int.const_mul Mg).mono' hmeas ?_
    filter_upwards [hA_mem] with s hs
    rw [Real.norm_eq_abs, mul_comm]
    calc |∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT|
        ≤ ∫ z, ‖⟪A s z, torusSpatialGrad ψ z⟫_ℝ‖ ∂μT := by
          rw [← Real.norm_eq_abs]; exact MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖A s z‖ * Mg ∂μT := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hs.integrable le_rfl).norm.mul_const Mg) (Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hMg z (Set.mem_univ _)) (norm_nonneg _))
      _ = (∫ z, ‖A s z‖ ∂μT) * Mg := integral_mul_const _ _
  have hG_cont (ψ : Torus3 → Vec3) (hψ : IsSmoothTorus ψ) : ContinuousOn (G ψ) (Set.Icc 0 T) :=
    continuousOn_const.add
      (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
        (hG_int ψ hψ) (Set.left_mem_Icc.2 hT.le))
  have hWG {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
      (W D : ℝ → divFreeHSubmodule) (hD_int : IntegrableOn D (Set.Ioo 0 T) volume)
      (hW_int : ∀ t ∈ Set.Icc 0 T,
        W t = mollifiedDivFreeH hρ hε0 hε1 hv₀ + ∫ s in (0 : ℝ)..t, D s)
      (hD_weak : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
        ∀ (ψ : Torus3 → Vec3) (hψ : IsSmoothDivFree ψ),
        ⟪(D s : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ =
          ∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ ε ψ) z⟫_ℝ ∂μT)
      {t : ℝ} (ht : t ∈ Set.Icc 0 T) {ψ : Torus3 → Vec3} (hψ : IsSmoothDivFree ψ) :
      ⟪(W t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ =
        G (periodicMollify ρ ε ψ) t := by
    let ψL : Lp Vec3 2 μT := ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ
    let Lψ : divFreeHSubmodule →L[ℝ] ℝ := ((innerSL ℝ).flip ψL).comp divFreeHSubmodule.subtypeL
    have hLψ (u : divFreeHSubmodule) : Lψ u = ⟪(u : Lp Vec3 2 μT), ψL⟫_ℝ := rfl
    rw [← hLψ, hW_int t ht, map_add,
      ← Lψ.intervalIntegral_comp_comm ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        (hD_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)))]
    have h0 : Lψ (mollifiedDivFreeH hρ hε0 hε1 hv₀) =
        ∫ z, ⟪v₀ z, periodicMollify ρ ε ψ z⟫_ℝ ∂μT := by
      rw [hLψ, L2.inner_def]
      have heq : ∫ z, ⟪((mollifiedDivFreeH hρ hε0 hε1 hv₀ : Lp Vec3 2 μT) : Torus3 → Vec3) z,
          (ψL : Torus3 → Vec3) z⟫_ℝ ∂μT = ∫ z, ⟪periodicMollify ρ ε v₀ z, ψ z⟫_ℝ ∂μT :=
        integral_congr_ae ((coeFn_mollifiedDivFreeH hρ hε0 hε1 hv₀).mp
          (((isSmoothDivFree_iff.1 hψ).1.memLp 2).coeFn_toLp.mono fun z hz2 hz1 ↦ by
            dsimp only; rw [hz1, hz2]))
      rw [heq, integral_inner_periodicMollify hρ hε0 hε1 (hv₀.memLp.mono_exponent one_le_two)
        ((isSmoothDivFree_iff.1 hψ).1.memLp ⊤)]
    have hint_eq : ∫ s in (0 : ℝ)..t, Lψ (D s) =
        ∫ s in (0 : ℝ)..t, ∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ ε ψ) z⟫_ℝ ∂μT := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
        hD_weak] with s hs
      exact hs ψ hψ
    rw [h0, hint_eq]
  have hG_bd {ψ : Torus3 → Vec3} (hψ : IsSmoothDivFree ψ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      |G ψ t| ≤ M * ‖((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ‖ := by
    let ψL : Lp Vec3 2 μT := ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ
    let ρ := canonicalMollifier
    have hρ := isRadialMollifier_canonicalMollifier
    have htend1 : Tendsto (fun n : ℕ ↦
        ∫ z, ⟪v₀ z, periodicMollify ρ (1 / ((n : ℝ) + 1)) ψ z⟫_ℝ ∂μT)
        atTop (𝓝 (∫ z, ⟪v₀ z, ψ z⟫_ℝ ∂μT)) := by
      have hsub := tendsto_eLpNorm_periodicMollify_sub hρ one_le_two ENNReal.ofNat_ne_top
        ((isSmoothDivFree_iff.1 hψ).1.memLp 2)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (f := fun n : ℕ ↦
          ‖∫ z, ⟪v₀ z, periodicMollify ρ (1 / ((n : ℝ) + 1)) ψ z⟫_ℝ ∂μT -
            ∫ z, ⟪v₀ z, ψ z⟫_ℝ ∂μT‖)
        (g := fun n : ℕ ↦ (eLpNorm v₀ 2 μT).toReal *
          (eLpNorm (fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) ψ z - ψ z) 2 μT).toReal)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
      · let εn : ℝ := 1 / ((n : ℝ) + 1)
        have hε0 : 0 < εn := by positivity
        have hi1 : Integrable (fun z ↦ ⟪v₀ z, periodicMollify ρ εn ψ z⟫_ℝ) μT := by
          have hm := (isSmoothTorus_periodicMollify hρ hε0
            ((isSmoothDivFree_iff.1 hψ).1.memLp 1)).memLp 2
          exact (hv₀.memLp.norm.integrable_mul hm.norm).mono'
            (hv₀.memLp.aestronglyMeasurable.inner hm.aestronglyMeasurable)
            (Eventually.of_forall fun z ↦ by
              dsimp only [Pi.mul_apply, ρ]
              simpa only [Real.norm_eq_abs, norm_mul, norm_norm] using
                abs_real_inner_le_norm (v₀ z) (periodicMollify canonicalMollifier εn ψ z))
        have hi2 : Integrable (fun z ↦ ⟪v₀ z, ψ z⟫_ℝ) μT :=
          (hv₀.memLp.norm.integrable_mul ((isSmoothDivFree_iff.1 hψ).1.memLp 2).norm).mono'
            (hv₀.memLp.aestronglyMeasurable.inner
              (isSmoothDivFree_iff.1 hψ).1.continuous.aestronglyMeasurable)
            (Eventually.of_forall fun z ↦ by
              dsimp only [Pi.mul_apply]
              simpa only [Real.norm_eq_abs, norm_mul, norm_norm] using
                abs_real_inner_le_norm (v₀ z) (ψ z))
        rw [Real.norm_eq_abs, ← integral_sub hi1 hi2]
        have hm2 := (memLp_periodicMollify hρ hε0 one_le_two
          ((isSmoothDivFree_iff.1 hψ).1.memLp 2)).sub ((isSmoothDivFree_iff.1 hψ).1.memLp 2)
        have heq_in :
            ∫ z, ⟪v₀ z, periodicMollify ρ εn ψ z⟫_ℝ - ⟪v₀ z, ψ z⟫_ℝ ∂μT =
              ⟪hv₀.memLp.toLp v₀, hm2.toLp (periodicMollify ρ εn ψ - ψ)⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae ((hv₀.memLp.coeFn_toLp.and hm2.coeFn_toLp).mono
            fun z ⟨h1, h2⟩ ↦ ?_)
          dsimp only; rw [h1, h2, Pi.sub_apply, inner_sub_right]
        rw [heq_in]
        refine (abs_real_inner_le_norm _ _).trans_eq ?_
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hv₀.memLp.coeFn_toLp,
          eLpNorm_congr_ae hm2.coeFn_toLp]
        rfl
      · have hzero : Tendsto (fun n : ℕ ↦
            (eLpNorm (fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) ψ z - ψ z) 2 μT).toReal)
            atTop (𝓝 0) := by
          have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
            (hsub.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
              Eventually.of_forall fun _ ↦ mem_Ioi.2 (by positivity)⟩))
          dsimp only [Function.comp_def] at hcomp
          simpa only [ρ, one_div, ENNReal.toReal_zero] using hcomp
        simpa only [mul_zero] using (tendsto_const_nhds (x := (eLpNorm v₀ 2 μT).toReal)).mul hzero
    have htend2 : Tendsto (fun n : ℕ ↦
        ∫ s in (0 : ℝ)..t, ∫ z, ⟪A s z,
          torusSpatialGrad (periodicMollify ρ (1 / ((n : ℝ) + 1)) ψ) z⟫_ℝ ∂μT)
        atTop (𝓝 (∫ s in (0 : ℝ)..t, ∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      let CA : ℝ := ∫ s in Set.Ioo 0 T, ∫ z, ‖A s z‖ ∂μT
      have hCA0 : 0 ≤ CA := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        integral_nonneg fun _ ↦ norm_nonneg _
      obtain ⟨N, hN⟩ := tendsto_sup_norm_periodicMollify_sub hρ
        (isSmoothDivFree_iff.1 hψ).1.spatialGrad.continuous (η / (2 * (CA + 1))) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      let εn : ℝ := 1 / ((n : ℝ) + 1)
      have hε0 : 0 < εn := by positivity
      have hε1 : εn ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hsub_grad (z : Torus3) : torusSpatialGrad (periodicMollify ρ εn ψ) z -
          torusSpatialGrad ψ z = periodicMollify ρ εn (torusSpatialGrad ψ) z -
          torusSpatialGrad ψ z := by
        rw [torusSpatialGrad_periodicMollify_eq_periodicMollify hρ hε0 hε1
          (isSmoothDivFree_iff.1 hψ).1.hasTorusWeakGrad z]
      have hi_diff : IntegrableOn (fun s ↦
          (∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ εn ψ) z⟫_ℝ ∂μT) -
            (∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT)) (Set.Ioo 0 t) volume :=
        ((hG_int _ (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1
          hψ.memDivFreeH)).1).sub (hG_int ψ (isSmoothDivFree_iff.1 hψ).1)).mono_set
          (Set.Ioo_subset_Ioo_right ht.2)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
          ((hG_int _ (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1
            hψ.memDivFreeH)).1).mono_set (Set.Ioo_subset_Ioo_right ht.2)))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
          ((hG_int ψ (isSmoothDivFree_iff.1 hψ).1).mono_set (Set.Ioo_subset_Ioo_right ht.2))),
        intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, ← Real.norm_eq_abs]
      calc ‖∫ s in Set.Ioo 0 t,
            ((∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ εn ψ) z⟫_ℝ ∂μT) -
              ∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT)‖
          ≤ ∫ s in Set.Ioo 0 t,
              ‖(∫ z, ⟪A s z, torusSpatialGrad (periodicMollify ρ εn ψ) z⟫_ℝ ∂μT) -
                ∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioo 0 t, (η / (2 * (CA + 1))) * ∫ z, ‖A s z‖ ∂μT := by
            refine setIntegral_mono_ae_restrict hi_diff.norm
              ((hA_int.mono_set (Set.Ioo_subset_Ioo_right ht.2)).const_mul _) ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2)
              hA_mem] with s hs
            have hi1 : Integrable (fun z ↦
                ⟪A s z, torusSpatialGrad (periodicMollify ρ εn ψ) z⟫_ℝ) μT := by
              obtain ⟨M₁, hM₁⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
                (isSmoothDivFree_iff.1 (isSmoothDivFree_periodicMollify hρ hε0 hε1
                  hψ.memDivFreeH)).1.spatialGrad.continuous.continuousOn
              refine ((hs.integrable le_rfl).norm.const_mul M₁).mono'
                (hs.aestronglyMeasurable.inner (isSmoothDivFree_iff.1
                  (isSmoothDivFree_periodicMollify hρ hε0 hε1
                    hψ.memDivFreeH)).1.spatialGrad.continuous.aestronglyMeasurable)
                (Eventually.of_forall fun z ↦ ?_)
              rw [Real.norm_eq_abs, mul_comm]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hM₁ z (Set.mem_univ _)) (norm_nonneg _))
            have hi2 : Integrable (fun z ↦ ⟪A s z, torusSpatialGrad ψ z⟫_ℝ) μT := by
              obtain ⟨M₂, hM₂⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
                (isSmoothDivFree_iff.1 hψ).1.spatialGrad.continuous.continuousOn
              refine ((hs.integrable le_rfl).norm.const_mul M₂).mono'
                (hs.aestronglyMeasurable.inner
                  (isSmoothDivFree_iff.1 hψ).1.spatialGrad.continuous.aestronglyMeasurable)
                (Eventually.of_forall fun z ↦ ?_)
              rw [Real.norm_eq_abs, mul_comm]
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_left (hM₂ z (Set.mem_univ _)) (norm_nonneg _))
            rw [← integral_sub hi1 hi2]
            simp_rw [← inner_sub_right, hsub_grad]
            refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
            rw [← integral_const_mul]
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((hs.integrable le_rfl).norm.const_mul _) (Eventually.of_forall fun z ↦ ?_)
            dsimp only; rw [Real.norm_eq_abs, mul_comm (η / (2 * (CA + 1)))]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hN n hn z) (norm_nonneg _))
        _ ≤ (η / (2 * (CA + 1))) * CA := by
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hA_int
              (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
              (Set.Ioo_subset_Ioo_right ht.2).eventuallySubset) (by positivity)
        _ ≤ η / 2 := by
            have hle : CA / (2 * (CA + 1)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            calc (η / (2 * (CA + 1))) * CA = η * (CA / (2 * (CA + 1))) := by ring
              _ ≤ η * (1 / 2) := mul_le_mul_of_nonneg_left hle hη.le
              _ = η / 2 := by ring
        _ < η := by linarith
    have htendG : Tendsto (fun n : ℕ ↦
        G (periodicMollify ρ (1 / ((n : ℝ) + 1)) ψ) t) atTop (𝓝 (G ψ t)) :=
      htend1.add htend2
    have hbd_n (n : ℕ) : |G (periodicMollify ρ (1 / ((n : ℝ) + 1)) ψ) t| ≤ M * ‖ψL‖ := by
      let εn : ℝ := 1 / ((n : ℝ) + 1)
      have hε0 : 0 < εn := by positivity
      have hε1 : εn ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨Wn, Dn, hDn_int, _, _, hWn_int, _, hDn_weak, _, hWn_bd⟩ := hW_bd_fn hρ hε0 hε1
      rw [← hWG hρ hε0 hε1 Wn Dn hDn_int hWn_int hDn_weak ht hψ]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hWn_bd t ht)
        (norm_nonneg _))
    exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htendG)
      (Eventually.of_forall hbd_n)
  have hG_add {ψ₁ ψ₂ : Torus3 → Vec3} (h₁ : IsSmoothTorus ψ₁) (h₂ : IsSmoothTorus ψ₂)
      {t : ℝ} (ht : t ∈ Set.Icc 0 T) : G (ψ₁ + ψ₂) t = G ψ₁ t + G ψ₂ t := by
    have hi0₁ : Integrable (fun z ↦ ⟪v₀ z, ψ₁ z⟫_ℝ) μT :=
      (hv₀.memLp.norm.integrable_mul (h₁.memLp 2).norm).mono'
        (hv₀.memLp.aestronglyMeasurable.inner h₁.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have hi0₂ : Integrable (fun z ↦ ⟪v₀ z, ψ₂ z⟫_ℝ) μT :=
      (hv₀.memLp.norm.integrable_mul (h₂.memLp 2).norm).mono'
        (hv₀.memLp.aestronglyMeasurable.inner h₂.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have h0 : ∫ z, ⟪v₀ z, (ψ₁ + ψ₂) z⟫_ℝ ∂μT =
        (∫ z, ⟪v₀ z, ψ₁ z⟫_ℝ ∂μT) + ∫ z, ⟪v₀ z, ψ₂ z⟫_ℝ ∂μT := by
      simp_rw [Pi.add_apply, inner_add_right, integral_add hi0₁ hi0₂]
    have hspatial : (fun s ↦ ∫ z, ⟪A s z, torusSpatialGrad (ψ₁ + ψ₂) z⟫_ℝ ∂μT)
        =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun s ↦ (∫ z, ⟪A s z, torusSpatialGrad ψ₁ z⟫_ℝ ∂μT) +
          ∫ z, ⟪A s z, torusSpatialGrad ψ₂ z⟫_ℝ ∂μT := by
      filter_upwards [hA_mem] with s hs
      have hia (u : Torus3 → Vec3) (hu : IsSmoothTorus u) :
          Integrable (fun z ↦ ⟪A s z, torusSpatialGrad u z⟫_ℝ) μT := by
        obtain ⟨Mu, hMu⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
          hu.spatialGrad.continuous.continuousOn
        refine ((hs.integrable le_rfl).norm.const_mul Mu).mono'
          (hs.aestronglyMeasurable.inner hu.spatialGrad.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hMu z (Set.mem_univ _)) (norm_nonneg _))
      simp_rw [torusSpatialGrad_add_smooth h₁ h₂, inner_add_right,
        integral_add (hia ψ₁ h₁) (hia ψ₂ h₂)]
    have hae1 : ∫ s in (0 : ℝ)..t, ∫ z, ⟪A s z, torusSpatialGrad (ψ₁ + ψ₂) z⟫_ℝ ∂μT =
        ∫ s in (0 : ℝ)..t, ((∫ z, ⟪A s z, torusSpatialGrad ψ₁ z⟫_ℝ ∂μT) +
          ∫ z, ⟪A s z, torusSpatialGrad ψ₂ z⟫_ℝ ∂μT) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) hspatial)
    dsimp only [G]
    rw [h0, hae1, intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        ((hG_int ψ₁ h₁).mono_set (Set.Ioo_subset_Ioo_right ht.2)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2
        ((hG_int ψ₂ h₂).mono_set (Set.Ioo_subset_Ioo_right ht.2)))]
    ring
  have hG_smul (c : ℝ) {ψ : Torus3 → Vec3} (hψ : IsSmoothTorus ψ)
      {t : ℝ} (ht : t ∈ Set.Icc 0 T) : G (fun z ↦ c • ψ z) t = c * G ψ t := by
    have h0 : ∫ z, ⟪v₀ z, c • ψ z⟫_ℝ ∂μT = c * ∫ z, ⟪v₀ z, ψ z⟫_ℝ ∂μT := by
      simp_rw [inner_smul_right, integral_const_mul]
    have hspatial : (fun s ↦ ∫ z, ⟪A s z, torusSpatialGrad (fun w ↦ c • ψ w) z⟫_ℝ ∂μT)
        =ᵐ[volume.restrict (Set.Ioo 0 T)]
        fun s ↦ c * ∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT := by
      filter_upwards with s
      simp_rw [torusSpatialGrad_smul_smooth c hψ, inner_smul_right, integral_const_mul]
    have hae1 : ∫ s in (0 : ℝ)..t, ∫ z, ⟪A s z, torusSpatialGrad (fun w ↦ c • ψ w) z⟫_ℝ ∂μT =
        ∫ s in (0 : ℝ)..t, c * ∫ z, ⟪A s z, torusSpatialGrad ψ z⟫_ℝ ∂μT := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae
        (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right ht.2) hspatial)
    dsimp only [G]
    rw [h0, hae1, intervalIntegral.integral_const_mul]; ring
  have hG_eq_of_ae {ψ₁ ψ₂ : Torus3 → Vec3} (h₁ : IsSmoothDivFree ψ₁) (h₂ : IsSmoothDivFree ψ₂)
      (hae : ψ₁ =ᵐ[μT] ψ₂) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : G ψ₁ t = G ψ₂ t := by
    have h1' := isSmoothDivFree_iff.1 h₁
    have h2' := isSmoothDivFree_iff.1 h₂
    have h12 : IsSmoothDivFree (ψ₁ - ψ₂) := by
      refine isSmoothDivFree_iff.2 ⟨?_, fun z ↦ ?_⟩
      · rw [isSmoothTorus_iff]
        have hlift : periodicLift (ψ₁ - ψ₂) = periodicLift ψ₁ - periodicLift ψ₂ :=
          funext fun x ↦ by simp [periodicLift_apply]
        rw [hlift]; exact (isSmoothTorus_iff.1 h1'.1).sub (isSmoothTorus_iff.1 h2'.1)
      · have hsub_eq : ψ₁ - ψ₂ = ψ₁ + fun w ↦ (-1 : ℝ) • ψ₂ w := by ext w i; simp; ring
        have hneg_sm : IsSmoothTorus (fun w ↦ (-1 : ℝ) • ψ₂ w) := by
          rw [isSmoothTorus_iff, show periodicLift (fun w ↦ (-1 : ℝ) • ψ₂ w) =
            fun x ↦ (-1 : ℝ) • periodicLift ψ₂ x from funext fun x ↦ by simp [periodicLift_apply]]
          exact (isSmoothTorus_iff.1 h2'.1).const_smul (-1)
        have hlin : torusSpatialGrad (ψ₁ - ψ₂) z =
            torusSpatialGrad ψ₁ z + (-1 : ℝ) • torusSpatialGrad ψ₂ z := by
          rw [hsub_eq, torusSpatialGrad_add_smooth h1'.1 hneg_sm,
            torusSpatialGrad_smul_smooth (-1) h2'.1]
        rw [torusDiv_def]
        have hdiv_eq (u : Torus3 → Vec3) (w : Torus3) :
            torusDiv u w = ∑ i : Fin 3, torusSpatialGrad u w (i, i) := by
          rw [torusDiv_def]; simp_rw [torusSpatialGrad_apply]
        have hsum_eq : (∑ i : Fin 3, torusPartialDeriv i (fun w ↦ (ψ₁ - ψ₂) w i) z) =
            ∑ i : Fin 3, torusSpatialGrad (ψ₁ - ψ₂) z (i, i) := by
          simp_rw [torusSpatialGrad_apply]
        rw [hsum_eq, hlin]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← hdiv_eq, h1'.2 z, h2'.2 z, mul_zero, add_zero]
    have hadd : G ψ₁ t = G (ψ₁ - ψ₂) t + G ψ₂ t := by
      have hsum : ψ₁ = (ψ₁ - ψ₂) + ψ₂ := by ext w i; simp
      conv_lhs => rw [hsum]
      exact hG_add (isSmoothDivFree_iff.1 h12).1 h2'.1 ht
    have h0 : ‖((isSmoothDivFree_iff.1 h12).1.memLp 2).toLp (ψ₁ - ψ₂)‖ = 0 := by
      rw [norm_eq_zero]
      have hzero_ae : (ψ₁ - ψ₂) =ᵐ[μT] (0 : Torus3 → Vec3) :=
        hae.mono fun z hz ↦ by simp [hz]
      exact Lp.ext (((isSmoothDivFree_iff.1 h12).1.memLp 2).coeFn_toLp.trans
        (hzero_ae.trans (Lp.coeFn_zero Vec3 2 μT).symm))
    have hzero : G (ψ₁ - ψ₂) t = 0 := by
      have hb := hG_bd h12 ht
      rw [h0, mul_zero] at hb
      exact abs_eq_zero.1 (le_antisymm hb (abs_nonneg _))
    linarith [hadd, hzero]
  let ιLM : smoothDivFreeL2Submodule →ₗ[ℝ] divFreeHSubmodule :=
    Submodule.inclusion (divFreeHSubmodule_def ▸ smoothDivFreeL2Submodule.le_topologicalClosure)
  let ι : smoothDivFreeL2Submodule →L[ℝ] divFreeHSubmodule :=
    ιLM.mkContinuous 1 fun x ↦ by simp [ιLM]
  have hι_iso : Isometry ι := fun x y ↦ rfl
  have hι_dense : DenseRange ι := by
    rw [DenseRange, dense_iff_closure_eq]; ext y
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]; intro r hr
    have hy : (y : Lp Vec3 2 μT) ∈ closure (smoothDivFreeL2Submodule : Set (Lp Vec3 2 μT)) := by
      have hy' : (y : Lp Vec3 2 μT) ∈ smoothDivFreeL2Submodule.topologicalClosure :=
        divFreeHSubmodule_def ▸ y.2
      exact hy'
    obtain ⟨x, hx, hdx⟩ := Metric.mem_closure_iff.1 hy r hr
    exact ⟨ι ⟨x, hx⟩, Set.mem_range_self _, hdx⟩
  let rep (f : smoothDivFreeL2Submodule) : Torus3 → Vec3 :=
    Classical.choose (exists_isSmoothDivFree_of_mem_smoothDivFreeL2Submodule f.2)
  have hrep_df (f : smoothDivFreeL2Submodule) : IsSmoothDivFree (rep f) :=
    (Classical.choose_spec (exists_isSmoothDivFree_of_mem_smoothDivFreeL2Submodule f.2)).1
  have hrep_ae (f : smoothDivFreeL2Submodule) : ((f : Lp Vec3 2 μT) : Torus3 → Vec3) =ᵐ[μT] rep f :=
    (Classical.choose_spec (exists_isSmoothDivFree_of_mem_smoothDivFreeL2Submodule f.2)).2
  let L₀ (t : ℝ) (ht : t ∈ Set.Icc 0 T) : smoothDivFreeL2Submodule →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ G (rep f) t
        map_add' := fun f g ↦ by
          have hf' := isSmoothDivFree_iff.1 (hrep_df f)
          have hg' := isSmoothDivFree_iff.1 (hrep_df g)
          have hae : rep (f + g) =ᵐ[μT] rep f + rep g :=
            (hrep_ae (f + g)).symm.trans ((Lp.coeFn_add (f : Lp Vec3 2 μT) g).trans
              ((hrep_ae f).add (hrep_ae g)))
          have hadd_df : IsSmoothDivFree (rep f + rep g) := by
            refine isSmoothDivFree_iff.2 ⟨?_, fun z ↦ ?_⟩
            · rw [isSmoothTorus_iff]
              have hlift : periodicLift (rep f + rep g) =
                  periodicLift (rep f) + periodicLift (rep g) :=
                funext fun x ↦ by simp [periodicLift_apply]
              rw [hlift]; exact (isSmoothTorus_iff.1 hf'.1).add
                (isSmoothTorus_iff.1 hg'.1)
            · have hdiv_eq (u : Torus3 → Vec3) (w : Torus3) :
                  torusDiv u w = ∑ i : Fin 3, torusSpatialGrad u w (i, i) := by
                rw [torusDiv_def]; simp_rw [torusSpatialGrad_apply]
              have hsum_eq : (∑ i : Fin 3, torusPartialDeriv i (fun w ↦ (rep f + rep g) w i) z) =
                  ∑ i : Fin 3, torusSpatialGrad (rep f + rep g) z (i, i) := by
                simp_rw [torusSpatialGrad_apply]
              rw [torusDiv_def, hsum_eq, torusSpatialGrad_add_smooth hf'.1 hg'.1]
              simp only [PiLp.add_apply, Finset.sum_add_distrib, ← hdiv_eq,
                hf'.2 z, hg'.2 z, add_zero]
          exact (hG_eq_of_ae (hrep_df (f + g)) hadd_df hae ht).trans
            (hG_add hf'.1 hg'.1 ht)
        map_smul' := fun c f ↦ by
          have hf' := isSmoothDivFree_iff.1 (hrep_df f)
          have hae : rep (c • f) =ᵐ[μT] fun z ↦ c • rep f z :=
            (hrep_ae (c • f)).symm.trans ((Lp.coeFn_smul c (f : Lp Vec3 2 μT)).trans
              ((hrep_ae f).mono fun z hz ↦ by simp [hz]))
          have hsm_df : IsSmoothDivFree (fun z ↦ c • rep f z) := by
            refine isSmoothDivFree_iff.2 ⟨?_, fun z ↦ ?_⟩
            · rw [isSmoothTorus_iff]
              have hlift : periodicLift (fun z ↦ c • rep f z) =
                  fun x ↦ c • periodicLift (rep f) x :=
                funext fun x ↦ by simp [periodicLift_apply]
              rw [hlift]; exact (isSmoothTorus_iff.1 hf'.1).const_smul c
            · have hdiv_eq (u : Torus3 → Vec3) (w : Torus3) :
                  torusDiv u w = ∑ i : Fin 3, torusSpatialGrad u w (i, i) := by
                rw [torusDiv_def]; simp_rw [torusSpatialGrad_apply]
              have hsum_eq : (∑ i : Fin 3, torusPartialDeriv i (fun w ↦ (c • rep f w) i) z) =
                  ∑ i : Fin 3, torusSpatialGrad (fun w ↦ c • rep f w) z (i, i) := by
                simp_rw [torusSpatialGrad_apply]
              rw [torusDiv_def, hsum_eq, torusSpatialGrad_smul_smooth c hf'.1]
              simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hdiv_eq,
                hf'.2 z, mul_zero]
          exact (hG_eq_of_ae (hrep_df (c • f)) hsm_df hae ht).trans
            (hG_smul c hf'.1 ht) }
      M fun f ↦ by
        rw [Real.norm_eq_abs]
        have h_eq : ((isSmoothDivFree_iff.1 (hrep_df f)).1.memLp 2).toLp (rep f) =
            (f : Lp Vec3 2 μT) :=
          Lp.ext (((isSmoothDivFree_iff.1 (hrep_df f)).1.memLp 2).coeFn_toLp.trans
            (hrep_ae f).symm)
        change |G (rep f) t| ≤ M * ‖f‖
        have hb := hG_bd (hrep_df f) ht
        rwa [h_eq] at hb
  let V : ℝ → divFreeHSubmodule := fun t ↦
    if ht : t ∈ Set.Icc 0 T then
      (InnerProductSpace.toDual ℝ divFreeHSubmodule).symm ((L₀ t ht).extend ι)
    else 0
  have hV_inner {t : ℝ} (ht : t ∈ Set.Icc 0 T) {ψ : Torus3 → Vec3} (hψ : IsSmoothDivFree ψ) :
      ⟪(V t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ = G ψ t := by
    let ψL : Lp Vec3 2 μT := ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ
    have hψL : ψL ∈ smoothDivFreeL2Submodule := by
      rw [smoothDivFreeL2Submodule_def]
      exact Submodule.subset_span ⟨ψ, hψ, ((isSmoothDivFree_iff.1 hψ).1.memLp 2).coeFn_toLp⟩
    let ψH : smoothDivFreeL2Submodule := ⟨ψL, hψL⟩
    change ⟪V t, ι ψH⟫_ℝ = G ψ t
    rw [show V t = (InnerProductSpace.toDual ℝ divFreeHSubmodule).symm ((L₀ t ht).extend ι) by
      dsimp only [V]; rw [dite_eq_left ht],
      InnerProductSpace.toDual_symm_apply,
      (L₀ t ht).extend_eq hι_dense hι_iso.isUniformInducing ψH]
    change G (rep ψH) t = G ψ t
    exact hG_eq_of_ae (hrep_df ψH) hψ
      ((hrep_ae ψH).symm.trans ((isSmoothDivFree_iff.1 hψ).1.memLp 2).coeFn_toLp) ht
  have hV_bd {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ‖V t‖ ≤ M := by
    let L := (L₀ t ht).extend ι
    have hbd_all : ∀ x : divFreeHSubmodule, |L x| ≤ M * ‖x‖ := by
      have hclosed : IsClosed {x : divFreeHSubmodule | |L x| ≤ M * ‖x‖} :=
        isClosed_le (continuous_abs.comp L.continuous) (continuous_const.mul continuous_norm)
      have hsub : Set.range ι ⊆ {x : divFreeHSubmodule | |L x| ≤ M * ‖x‖} := by
        rintro _ ⟨y, rfl⟩
        change |L (ι y)| ≤ M * ‖ι y‖
        rw [ContinuousLinearMap.extend_eq _ hι_dense hι_iso.isUniformInducing y, ← Real.norm_eq_abs]
        exact ((L₀ t ht).le_opNorm y).trans
          (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hM0 _) (norm_nonneg _))
      exact fun x ↦ hclosed.closure_subset_iff.2 hsub (hι_dense.closure_range ▸ Set.mem_univ x)
    have hVt_eq : V t = (InnerProductSpace.toDual ℝ divFreeHSubmodule).symm L := by
      dsimp only [V, L]; rw [dite_eq_left ht]
    have hsq : ‖V t‖ ^ 2 ≤ M * ‖V t‖ := by
      rw [← real_inner_self_eq_norm_sq, hVt_eq, InnerProductSpace.toDual_symm_apply]
      exact (le_abs_self _).trans ((hbd_all _).trans_eq (by rw [← hVt_eq]))
    by_cases hv0 : ‖V t‖ = 0
    · rw [hv0]; exact hM0
    · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0))
  have hV0 : V 0 = ⟨hv₀.memLp.toLp v₀, (memDivFreeH_iff.1 hv₀).2⟩ := by
    refine divFreeHSubmodule_eq_of_inner_smooth fun ψ hψ ↦ ?_
    rw [hV_inner (Set.left_mem_Icc.2 hT.le) hψ, L2.inner_def]
    dsimp only [G]
    rw [intervalIntegral.integral_same, add_zero]
    exact (integral_congr_ae ((hv₀.memLp.coeFn_toLp.and
      ((isSmoothDivFree_iff.1 hψ).1.memLp 2).coeFn_toLp).mono fun z ⟨hz1, hz2⟩ ↦ by
        rw [hz1, hz2])).symm
  have hV_cont_smooth {ψ : Torus3 → Vec3} (hψ : IsSmoothDivFree ψ) :
      ContinuousOn (fun t ↦ ⟪(V t : Lp Vec3 2 μT),
        ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ) (Set.Icc 0 T) := by
    refine (hG_cont ψ (isSmoothDivFree_iff.1 hψ).1).congr fun t ht ↦ ?_
    exact hV_inner ht hψ
  have hV_cont (h : divFreeHSubmodule) :
      ContinuousOn (fun t ↦ ⟪V t, h⟫_ℝ) (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    have hh_mem : h ∈ closure (Set.range ι) := hι_dense.closure_range ▸ Set.mem_univ h
    obtain ⟨_, ⟨y, rfl⟩, hdy⟩ := Metric.mem_closure_iff.1 hh_mem (ε / (3 * (M + 1))) (by positivity)
    have hnorm_y : ‖h - ι y‖ < ε / (3 * (M + 1)) := by
      rw [← dist_eq_norm]; exact hdy
    have hcont_y : ContinuousOn (fun t ↦ ⟪V t, ι y⟫_ℝ) (Set.Icc 0 T) := by
      have hψL_eq : ((ι y : divFreeHSubmodule) : Lp Vec3 2 μT) =
          ((isSmoothDivFree_iff.1 (hrep_df y)).1.memLp 2).toLp (rep y) :=
        Lp.ext ((hrep_ae y).trans ((isSmoothDivFree_iff.1 (hrep_df y)).1.memLp 2).coeFn_toLp.symm)
      refine (hV_cont_smooth (hrep_df y)).congr fun t _ ↦ ?_
      change ⟪(V t : Lp Vec3 2 μT), ((ι y : divFreeHSubmodule) : Lp Vec3 2 μT)⟫_ℝ = _
      rw [hψL_eq]
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousOn_iff.1 hcont_y t₀ ht₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ0, fun t ht hdt ↦ ?_⟩
    have herr (s : ℝ) (hs : s ∈ Set.Icc 0 T) : |⟪V s, h⟫_ℝ - ⟪V s, ι y⟫_ℝ| < ε / 3 := by
      rw [← inner_sub_right]
      calc |⟪V s, h - ι y⟫_ℝ|
          ≤ ‖V s‖ * ‖h - ι y‖ := abs_real_inner_le_norm _ _
        _ ≤ M * ‖h - ι y‖ := mul_le_mul_of_nonneg_right (hV_bd hs) (norm_nonneg _)
        _ ≤ M * (ε / (3 * (M + 1))) := mul_le_mul_of_nonneg_left hnorm_y.le hM0
        _ = (M / (M + 1)) * (ε / 3) := by field_simp [show M + 1 ≠ 0 by positivity]
        _ < 1 * (ε / 3) := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            rw [div_lt_one (by positivity)]; linarith
        _ = ε / 3 := one_mul _
    have h1 := herr t ht
    have h2 := hδ t ht hdt
    have h3 : |⟪V t₀, ι y⟫_ℝ - ⟪V t₀, h⟫_ℝ| < ε / 3 := by
      rw [abs_sub_comm]; exact herr t₀ ht₀
    rw [Real.dist_eq] at h2 ⊢
    linarith [abs_sub_le (⟪V t, h⟫_ℝ) (⟪V t, ι y⟫_ℝ) (⟪V t₀, h⟫_ℝ),
      abs_sub_le (⟪V t, ι y⟫_ℝ) (⟪V t₀, ι y⟫_ℝ) (⟪V t₀, h⟫_ℝ)]
  let vtilde : ℝ → Torus3 → Vec3 := fun t ↦
    if t = 0 then v₀ else ((V t : Lp Vec3 2 μT) : Torus3 → Vec3)
  have hvtilde_ae {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      ((V t : Lp Vec3 2 μT) : Torus3 → Vec3) =ᵐ[μT] vtilde t := by
    by_cases ht0 : t = 0
    · subst ht0; simp only [vtilde, ↓reduceIte, hV0]; exact hv₀.memLp.coeFn_toLp
    · simp only [vtilde, ht0, ↓reduceIte]; rfl
  have hvtilde_df (t : ℝ) (ht : t ∈ Set.Icc 0 T) : MemDivFreeH (vtilde t) := by
    by_cases ht0 : t = 0
    · subst ht0; simpa only [vtilde, ↓reduceIte] using hv₀
    · have hv_lp : MemLp (vtilde t) 2 μT := (Lp.memLp (V t : Lp Vec3 2 μT)).ae_eq (hvtilde_ae ht)
      refine memDivFreeH_iff.2 ⟨hv_lp, ?_⟩
      have heq : hv_lp.toLp (vtilde t) = (V t : Lp Vec3 2 μT) :=
        Lp.ext (hv_lp.coeFn_toLp.trans (hvtilde_ae ht).symm)
      rw [heq]; exact (V t).2
  have hmoll_eq_W {ρ : Vec3 → ℝ} (hρ : IsRadialMollifier ρ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
      (W : ℝ → divFreeHSubmodule)
      (hWG_W : ∀ {t : ℝ} (_ : t ∈ Set.Icc 0 T) {ψ : Torus3 → Vec3} (hψ : IsSmoothDivFree ψ),
        ⟪(W t : Lp Vec3 2 μT), ((isSmoothDivFree_iff.1 hψ).1.memLp 2).toLp ψ⟫_ℝ =
          G (periodicMollify ρ ε ψ) t)
      {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
      mollifiedDivFreeH hρ hε0 hε1 (hvtilde_df t ht) = W t := by
    refine divFreeHSubmodule_eq_of_inner_smooth fun ψ hψ ↦ ?_
    have hψ_sm := (isSmoothDivFree_iff.1 hψ).1
    have hψε := isSmoothDivFree_periodicMollify hρ hε0 hε1 hψ.memDivFreeH
    have hψε_sm := (isSmoothDivFree_iff.1 hψε).1
    rw [L2.inner_def]
    have hlhs : ∫ z, ⟪((mollifiedDivFreeH hρ hε0 hε1 (hvtilde_df t ht) : Lp Vec3 2 μT) :
        Torus3 → Vec3) z, (((hψ_sm.memLp 2).toLp ψ : Lp Vec3 2 μT) : Torus3 → Vec3) z⟫_ℝ ∂μT =
        ∫ z, ⟪periodicMollify ρ ε (vtilde t) z, ψ z⟫_ℝ ∂μT :=
      integral_congr_ae ((coeFn_mollifiedDivFreeH hρ hε0 hε1 (hvtilde_df t ht)).mp
        ((hψ_sm.memLp 2).coeFn_toLp.mono fun z hz2 hz1 ↦ by dsimp only; rw [hz1, hz2]))
    have hadj : ∫ z, ⟪periodicMollify ρ ε (vtilde t) z, ψ z⟫_ℝ ∂μT =
        ∫ z, ⟪vtilde t z, periodicMollify ρ ε ψ z⟫_ℝ ∂μT :=
      integral_inner_periodicMollify hρ hε0 hε1
        ((hvtilde_df t ht).memLp.mono_exponent one_le_two) (hψ_sm.memLp ⊤)
    have hVt : ∫ z, ⟪vtilde t z, periodicMollify ρ ε ψ z⟫_ℝ ∂μT =
        ⟪(V t : Lp Vec3 2 μT), (hψε_sm.memLp 2).toLp (periodicMollify ρ ε ψ)⟫_ℝ := by
      rw [L2.inner_def]
      exact (integral_congr_ae ((hvtilde_ae ht).mp
        ((hψε_sm.memLp 2).coeFn_toLp.mono fun z hz2 hz1 ↦ by rw [hz1, hz2]))).symm
    rw [hlhs, hadj, hVt, hV_inner ht hψε, hWG_W ht hψ]
  refine ⟨vtilde, by simp [vtilde], hvtilde_df, ?_, ?_, ?_, ?_⟩
  · let ρ := canonicalMollifier
    have hρ := isRadialMollifier_canonicalMollifier
    have hstep (n : ℕ) : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
        ∃ ht : MemDivFreeH (v t),
          periodicMollify ρ (1 / ((n : ℝ) + 1)) (vtilde t) =ᵐ[μT]
            periodicMollify ρ (1 / ((n : ℝ) + 1)) (v t) := by
      let εn : ℝ := 1 / ((n : ℝ) + 1)
      have hε0 : 0 < εn := by positivity
      have hε1 : εn ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
      obtain ⟨Wn, Dn, hDn_int, _, _, hWn_int, hWn_ae, hDn_weak, _, _⟩ := hW_bd_fn hρ hε0 hε1
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hWn_ae] with t ht ⟨ht_df, hwt⟩
      refine ⟨ht_df, ?_⟩
      have hm_eq : mollifiedDivFreeH hρ hε0 hε1 (hvtilde_df t (Set.Ioo_subset_Icc_self ht)) =
          mollifiedDivFreeH hρ hε0 hε1 ht_df := by
        rw [← hwt]
        exact hmoll_eq_W hρ hε0 hε1 Wn (fun {t'} ht' {ψ'} hψ' ↦
          hWG hρ hε0 hε1 Wn Dn hDn_int hWn_int hDn_weak ht' hψ') (Set.Ioo_subset_Icc_self ht)
      have hcoe : ((mollifiedDivFreeH hρ hε0 hε1 (hvtilde_df t (Set.Ioo_subset_Icc_self ht)) :
          Lp Vec3 2 μT) : Torus3 → Vec3) =ᵐ[μT]
          ((mollifiedDivFreeH hρ hε0 hε1 ht_df : Lp Vec3 2 μT) : Torus3 → Vec3) := by
        rw [hm_eq]
      exact (coeFn_mollifiedDivFreeH hρ hε0 hε1
        (hvtilde_df t (Set.Ioo_subset_Icc_self ht))).symm.trans
        (hcoe.trans (coeFn_mollifiedDivFreeH hρ hε0 hε1 ht_df))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.2 hstep] with t ht htn
    have ht_cc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
    have hvtilde_2 : MemLp (vtilde t) 2 μT := (hvtilde_df t ht_cc).memLp
    have hv_2 : MemLp (v t) 2 μT := (htn 0).choose.memLp
    have ht1 := tendsto_eLpNorm_periodicMollify_sub hρ one_le_two ENNReal.ofNat_ne_top hvtilde_2
    have ht2 := tendsto_eLpNorm_periodicMollify_sub hρ one_le_two ENNReal.ofNat_ne_top hv_2
    have ht_seq (u : Torus3 → Vec3) (hu : MemLp u 2 μT)
        (htend : Tendsto (fun ε ↦ eLpNorm (fun z ↦ periodicMollify ρ ε u z - u z) 2 μT)
          (𝓝[>] 0) (𝓝 0)) :
        Tendsto (fun n : ℕ ↦ eLpNorm (fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) u z - u z)
          2 μT) atTop (𝓝 0) :=
      htend.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun _ ↦ mem_Ioi.2 (by positivity)⟩)
    have htend_sum : Tendsto (fun n : ℕ ↦
        eLpNorm (fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) (vtilde t) z - vtilde t z) 2 μT +
        eLpNorm (fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) (v t) z - v t z) 2 μT)
        atTop (𝓝 (0 + 0)) :=
      (ht_seq _ hvtilde_2 ht1).add (ht_seq _ hv_2 ht2)
    rw [zero_add] at htend_sum
    have htri (n : ℕ) : eLpNorm (fun z ↦ vtilde t z - v t z) 2 μT ≤
        eLpNorm (fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) (vtilde t) z - vtilde t z) 2 μT +
        eLpNorm (fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) (v t) z - v t z) 2 μT := by
      have hae_sub : (fun z ↦ vtilde t z - v t z) =ᵐ[μT]
          fun z ↦ -(periodicMollify ρ (1 / ((n : ℝ) + 1)) (vtilde t) z - vtilde t z) +
            (periodicMollify ρ (1 / ((n : ℝ) + 1)) (v t) z - v t z) := by
        filter_upwards [(htn n).choose_spec] with z hz
        rw [hz]; abel
      calc eLpNorm (fun z ↦ vtilde t z - v t z) 2 μT
          = eLpNorm (fun z ↦ -(periodicMollify ρ (1 / ((n : ℝ) + 1)) (vtilde t) z - vtilde t z) +
              (periodicMollify ρ (1 / ((n : ℝ) + 1)) (v t) z - v t z)) 2 μT :=
            eLpNorm_congr_ae hae_sub
        _ ≤ eLpNorm (fun z ↦ -(periodicMollify ρ (1 / ((n : ℝ) + 1)) (vtilde t) z - vtilde t z))
              2 μT +
            eLpNorm (fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) (v t) z - v t z) 2 μT :=
            eLpNorm_add_le one_le_two
        _ = _ := by
            rw [show (fun z ↦ -(periodicMollify ρ (1 / ((n : ℝ) + 1)) (vtilde t) z - vtilde t z)) =
              -(fun z ↦ periodicMollify ρ (1 / ((n : ℝ) + 1)) (vtilde t) z - vtilde t z) from rfl,
              eLpNorm_neg]
    have h0 : eLpNorm (fun z ↦ vtilde t z - v t z) 2 μT = 0 :=
      le_antisymm (ge_of_tendsto htend_sum (Eventually.of_forall htri)) bot_le
    have hdiff_ae := (eLpNorm_eq_zero_iff (f := fun z ↦ vtilde t z - v t z) two_ne_zero).1 h0
    exact hdiff_ae.mono fun z hz ↦ sub_eq_zero.1 hz
  · intro ψ hψ
    refine (hV_cont_smooth hψ).congr fun t ht ↦ ?_
    dsimp only
    rw [L2.inner_def]
    exact integral_congr_ae ((hvtilde_ae ht).mp
      (((isSmoothDivFree_iff.1 hψ).1.memLp 2).coeFn_toLp.mono fun z hz2 hz1 ↦ by
        dsimp only; rw [← hz1, hz2]))
  · intro h
    refine (hV_cont h).congr fun t ht ↦ ?_
    dsimp only
    have h_in : ⟪V t, h⟫_ℝ = ⟪(V t : Lp Vec3 2 μT), (h : Lp Vec3 2 μT)⟫_ℝ := rfl
    rw [h_in, L2.inner_def]
    exact (integral_congr_ae ((hvtilde_ae ht).mono fun z hz ↦ by rw [hz])).symm
  · intro ρ hρ ε hε0 hε1 t ht
    obtain ⟨W, D, hD_int, _, _, hW_int, _, hD_weak, hW_en, _⟩ := hW_bd_fn hρ hε0 hε1
    have h1 := hW_en t ht
    rw [← hmoll_eq_W hρ hε0 hε1 W (fun {t'} ht' {ψ'} hψ' ↦
      hWG hρ hε0 hε1 W D hD_int hW_int hD_weak ht' hψ') ht, norm_sq_mollifiedDivFreeH] at h1
    exact h1

end Papers.arxiv_2307_04410

end
