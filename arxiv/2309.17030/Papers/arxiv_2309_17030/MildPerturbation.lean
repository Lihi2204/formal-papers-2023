module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Magal, "A return-to-home model with
   commuting people and workers", arXiv:2309.17030, https://arxiv.org/abs/2309.17030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.ResolventPerturbation
public import Papers.arxiv_2309_17030.Basic
public import Papers.arxiv_2309_17030.Convection
public import Papers.arxiv_2309_17030.ConvectionSmoothing
public import Papers.arxiv_2309_17030.Diffusion
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import PaperLib.Analysis.UnboundedOperator.Hille
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Domain Inclusions, `PROP3.7` Erratum & Repair, and Combined Generator `A + B_y` (Section 3.3)

Formalizes the domain-inclusion and perturbation-operator setup of Section 3.3
(`Magal-article.tex:853-900`):

1. **Erratum on `PROP3.7` `(3.20)` and sharp repair `(3.21)`**:
   - `prop3_7_inclusion_false` disproves the literal claim `D(B_y) ⊂ D(A)` at
     `Magal-article.tex:855` using `C = 0` (`D(B_0) = ⊤` while `D(A) ≠ ⊤` by closed-graph +
     rescaled bump functions).
   - `domain_diffGen_le_convGen` establishes the true direction `D(A) ⊆ D(B_y)` used throughout the
     paper (`Magal-article.tex:882-885`), and `norm_convGen_diffResolvent_le` proves `(3.21)`.
2. **Combined operator `diffConvGen := A + B_y` and mild solutions (`DE3.8`)**: `D(A + B_y) = D(A)`
   and `IsFullMildSol` (`TauCeti.Semigroups.IsMildSolution (diffConvGen hε C hC)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2309_17030

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped ENNReal InnerProductSpace NNReal Laplacian

/-! ### Section 1: Erratum on `PROP3.7` `(3.20)` and sharp repair `(3.21)` -/

private lemma isAdmissibleVelocity_zero : IsAdmissibleVelocity (0 : R2 → R2) where
  uniformContinuous := uniformContinuous_const
  bounded := ⟨0, fun _ ↦ by simp⟩
  contDiff := contDiff_const
  partial_uniformContinuous i := by
    have hf : (fun x : R2 ↦ fderiv ℝ (0 : R2 → R2) x (EuclideanSpace.single i 1)) =
        fun _ ↦ 0 := funext fun x ↦ by
      change fderiv ℝ (fun _ : R2 ↦ (0 : R2)) x (EuclideanSpace.single i 1) = 0
      rw [(hasFDerivAt_const (0 : R2) x).fderiv]
      rfl
    rw [hf]
    exact uniformContinuous_const
  partial_bounded _ := ⟨0, fun _ ↦ by simp⟩

private lemma convOp_zero (t : ℝ) :
    convOp (0 : R2 → R2) isAdmissibleVelocity_zero t = ContinuousLinearMap.id ℝ L1R2 := by
  by_cases ht : 0 ≤ t
  · ext1 u
    rw [ContinuousLinearMap.id_apply]
    apply Lp.ext
    filter_upwards [convOp_ae_eq (0 : R2 → R2) isAdmissibleVelocity_zero ht u] with x hx
    rw [hx, convOpFun_def]
    have hfl : charFlow 0 isAdmissibleVelocity_zero x (-t) = x := by
      have hd : ∀ s : ℝ, HasDerivAt (charFlow 0 isAdmissibleVelocity_zero x) 0 s := fun s ↦ by
        simpa using hasDerivAt_charFlow 0 isAdmissibleVelocity_zero x s
      have hcc := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
        (fun s ↦ (hd s).deriv) (-t) 0
      simpa [charFlow_zero] using hcc
    have hdiv :
        ∀ s : ℝ, divR2 (0 : R2 → R2) (charFlow 0 isAdmissibleVelocity_zero x (-s)) = 0 :=
      fun _ ↦ by rw [divR2_def]; simp
    simp [convWeight_def, hfl, hdiv]
  · rw [convOp_def, StronglyContinuousSemigroup.realOperator_of_nonpos _ (le_of_not_ge ht)]

private lemma convGen_zero_domain_eq_top :
    (convGen (0 : R2 → R2) isAdmissibleVelocity_zero).domain = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro u
  rw [convGen_domain_eq, StronglyContinuousSemigroup.mem_domain_iff_tendsto]
  refine ⟨0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [← convOp_def, convOp_zero]

private lemma diffGen_domain_ne_top {ε : ℝ} (hε : 0 < ε) :
    (diffGen ε).domain ≠ ⊤ := by
  intro htop
  let L : L1R2 →ₗ[ℝ] L1R2 :=
    { toFun := fun u ↦ diffGen ε ⟨u, htop ▸ Submodule.mem_top⟩
      map_add' := fun u v ↦ by
        have h : (⟨u + v, htop ▸ Submodule.mem_top⟩ : (diffGen ε).domain) =
            ⟨u, htop ▸ Submodule.mem_top⟩ + ⟨v, htop ▸ Submodule.mem_top⟩ := by ext; rfl
        rw [h, (diffGen ε).map_add]
      map_smul' := fun c u ↦ by
        have h : (⟨c • u, htop ▸ Submodule.mem_top⟩ : (diffGen ε).domain) =
            c • ⟨u, htop ▸ Submodule.mem_top⟩ := by ext; rfl
        rw [h, (diffGen ε).map_smul, RingHom.id_apply] }
  have hclosed : IsClosed (L.graph : Set (L1R2 × L1R2)) := by
    have heq : (L.graph : Set (L1R2 × L1R2)) = ((diffGen ε).graph : Set (L1R2 × L1R2)) := by
      ext ⟨u, w⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
      constructor
      · intro h; exact ⟨⟨u, htop ▸ Submodule.mem_top⟩, rfl, h.symm⟩
      · rintro ⟨⟨u', _⟩, h1, h2⟩
        dsimp only at h1 h2
        subst h1
        exact h2.symm
    rw [heq]
    exact isClosed_diffGen ε
  have hcont : Continuous L := L.continuous_of_isClosed_graph hclosed
  let CL : L1R2 →L[ℝ] L1R2 := ⟨L, hcont⟩
  let M : ℝ := ‖CL‖
  have hbd : ∀ u : L1R2, ‖L u‖ ≤ M * ‖u‖ := CL.le_opNorm
  let b : ContDiffBump (0 : R2) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb_cd : ContDiff ℝ 2 (b : R2 → ℝ) := (b.contDiff (n := (⊤ : ℕ∞))).of_le (by simp)
  let mkFun : ℝ → R2 → ℝ := fun r x ↦ r ^ 2 * b (r • x)
  have hmk_cd : ∀ r : ℝ, ContDiff ℝ 2 (mkFun r) := fun r ↦
    contDiff_const.mul (hb_cd.comp (contDiff_const_smul r))
  have hmk_supp : ∀ {r : ℝ}, 0 < r → HasCompactSupport (mkFun r) := fun {r} hr ↦
    (b.hasCompactSupport.comp_smul hr.ne').comp_left (mul_zero _)
  have hmk_mem : ∀ {r : ℝ} (hr : 0 < r), MemLp (mkFun r) 1 volume := fun {r} hr ↦
    (hmk_cd r).continuous.memLp_of_hasCompactSupport (hmk_supp hr)
  let mkLp : ∀ (r : ℝ) (hr : 0 < r), L1R2 := fun r hr ↦ (hmk_mem hr).toLp (mkFun r)
  let u₁ : L1R2 := mkLp 1 zero_lt_one
  have hu₁_norm_pos : 0 < ‖u₁‖ := by
    rw [norm_pos_iff]
    intro hzero
    have hae : (u₁ : R2 → ℝ) =ᵐ[volume] 0 := by rw [hzero]; exact Lp.coeFn_zero _ _ _
    have hpos_ball : volume (Metric.ball (0 : R2) 1) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
    have hne : NeBot (ae (volume.restrict (Metric.ball (0 : R2) 1))) :=
      ae_neBot.mpr (by simp [Measure.restrict_eq_zero, hpos_ball])
    have hcontra : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : R2) 1)), (1 : ℝ) = 0 := by
      filter_upwards [ae_restrict_of_ae (hmk_mem zero_lt_one).coeFn_toLp, ae_restrict_of_ae hae,
        ae_restrict_mem measurableSet_ball] with x h1 h2 hx
      have hx_cb : x ∈ Metric.closedBall (0 : R2) b.rIn := by
        rw [Metric.mem_closedBall]
        exact (Metric.mem_ball.mp hx).le
      have hbx : b x = 1 := b.one_of_mem_closedBall hx_cb
      simp only [Pi.zero_apply] at h2
      rw [← h2, h1]
      dsimp only [mkFun]
      rw [one_smul, hbx]
      norm_num
    obtain ⟨_, h10⟩ := @Filter.Eventually.exists _ _ _ hne hcontra
    norm_num at h10
  have hLu₁_ne : L u₁ ≠ 0 := by
    intro hzero
    have hconst : ∀ t : ℝ, 0 ≤ t → diffOp ε t u₁ = u₁ := fun t ht ↦ by
      have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ diffOp ε r u₁) 0 (Ici 0) s :=
        fun s hs ↦ by
          have hmem : u₁ ∈ (diffSemigroup ε).toStronglyContinuousSemigroup.domain := by
            rw [← diffGen_domain_eq]; exact htop ▸ Submodule.mem_top
          have hderiv :=
            (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator_hasDerivWithinAt_Ici
              ⟨u₁, hmem⟩ hs
          have hmem_s : diffOp ε s u₁ ∈ (diffGen ε).domain := htop ▸ Submodule.mem_top
          have hmem_s' : (diffSemigroup ε).toStronglyContinuousSemigroup.realOperator s u₁ ∈
              (diffSemigroup ε).toStronglyContinuousSemigroup.generator.domain := by
            rw [StronglyContinuousSemigroup.generator_domain, ← diffGen_domain_eq, ← diffOp_def]
            exact hmem_s
          have hgen0 :
              (diffSemigroup ε).toStronglyContinuousSemigroup.generator
                ⟨(diffSemigroup ε).toStronglyContinuousSemigroup.realOperator s u₁, hmem_s'⟩ =
                0 := by
            have hcongr : ∀ (A B : L1R2 →ₗ.[ℝ] L1R2), A = B → ∀ (x y : L1R2)
                (hx : x ∈ A.domain) (hy : y ∈ B.domain), x = y →
                A ⟨x, hx⟩ = B ⟨y, hy⟩ := by
              rintro A B rfl x y hx hy rfl; rfl
            have heq1 :
                (diffSemigroup ε).toStronglyContinuousSemigroup.generator
                  ⟨(diffSemigroup ε).toStronglyContinuousSemigroup.realOperator s u₁, hmem_s'⟩ =
                  diffGen ε ⟨diffOp ε s u₁, hmem_s⟩ :=
              hcongr _ _ (diffGen_def ε).symm _ _ hmem_s' hmem_s
                (congrArg (fun T : L1R2 →L[ℝ] L1R2 ↦ T u₁) (diffOp_def ε s).symm)
            have heq2 : diffGen ε ⟨diffOp ε s u₁, hmem_s⟩ =
                diffOp ε s (diffGen ε ⟨u₁, htop ▸ Submodule.mem_top⟩) :=
              diffGen_diffOp_apply ε s ⟨u₁, htop ▸ Submodule.mem_top⟩
            rw [heq1, heq2]
            change diffOp ε s (L u₁) = 0
            rw [hzero, map_zero]
          simpa only [diffOp_def, hgen0] using hderiv
      have hcc := IsPreconnected.eq_of_hasDerivWithinAt_zero isPreconnected_Ici hd
        (by simp : (0 : ℝ) ∈ Ici 0) ht
      simpa [diffOp_zero_apply] using hcc.symm
    obtain ⟨t, ht0, ht_small⟩ : ∃ t : ℝ, 0 < t ∧ (4 * Real.pi * ε ^ 2 * t)⁻¹ * ‖u₁‖ < 1 / 2 := by
      refine ⟨max 1 (‖u₁‖ / (Real.pi * ε ^ 2) + 1), by positivity, ?_⟩
      have hdenom : 4 * Real.pi * ε ^ 2 * max 1 (‖u₁‖ / (Real.pi * ε ^ 2) + 1) > 2 * ‖u₁‖ := by
        have hpi : 0 < Real.pi * ε ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hε)
        have hle : ‖u₁‖ / (Real.pi * ε ^ 2) + 1 ≤ max 1 (‖u₁‖ / (Real.pi * ε ^ 2) + 1) :=
          le_max_right _ _
        calc 2 * ‖u₁‖ < 4 * ‖u₁‖ + 4 * Real.pi * ε ^ 2 := by linarith [hu₁_norm_pos]
          _ = 4 * Real.pi * ε ^ 2 * (‖u₁‖ / (Real.pi * ε ^ 2) + 1) := by field_simp
          _ ≤ 4 * Real.pi * ε ^ 2 * max 1 (‖u₁‖ / (Real.pi * ε ^ 2) + 1) := by gcongr
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith
    have hae_le : ∀ x : R2, ‖diffSmoothRep ε t u₁ x‖ ≤ 1 / 2 := fun x ↦ by
      rw [diffSmoothRep_def, convolution_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hker : ∀ y : R2, TauCeti.heatKernel (ε ^ 2 * t) y ≤ (4 * Real.pi * ε ^ 2 * t)⁻¹ :=
        fun y ↦ by
          have hk := TauCeti.heatKernel_le (E := R2) (mul_pos (sq_pos_of_pos hε) ht0) y
          have hfin : -(Module.finrank ℝ R2 : ℝ) / 2 = -1 := by
            rw [finrank_euclideanSpace_fin]; norm_num
          rw [hfin, Real.rpow_neg_one] at hk
          simpa [mul_assoc] using hk
      have hker0 : ∀ y : R2, 0 ≤ TauCeti.heatKernel (ε ^ 2 * t) y := fun y ↦
        (TauCeti.heatKernel_pos (mul_pos (sq_pos_of_pos hε) ht0) y).le
      have hint_u :
          Integrable fun y : R2 ↦ (4 * Real.pi * ε ^ 2 * t)⁻¹ * ‖(u₁ : R2 → ℝ) (x - y)‖ :=
        ((memLp_one_iff_integrable.mp (Lp.memLp u₁)).norm.comp_sub_left x).const_mul _
      have hdom_int : Integrable fun y : R2 ↦
          ‖TauCeti.heatKernel (ε ^ 2 * t) y • (u₁ : R2 → ℝ) (x - y)‖ := by
        have h := (TauCeti.memLp_heatKernel (mul_pos (sq_pos_of_pos hε) ht0)
          (q := ∞)).norm.integrable_mul
          (memLp_one_iff_integrable.mpr
            ((memLp_one_iff_integrable.mp (Lp.memLp u₁)).norm.comp_sub_left x))
        refine h.congr (ae_of_all _ fun y ↦ ?_)
        simp
      calc ∫ y : R2, ‖TauCeti.heatKernel (ε ^ 2 * t) y • (u₁ : R2 → ℝ) (x - y)‖
          ≤ ∫ y : R2, (4 * Real.pi * ε ^ 2 * t)⁻¹ * ‖(u₁ : R2 → ℝ) (x - y)‖ := by
            refine integral_mono hdom_int hint_u fun y ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hker0 y)]
            exact mul_le_mul_of_nonneg_right (hker y) (norm_nonneg _)
        _ = (4 * Real.pi * ε ^ 2 * t)⁻¹ * ∫ y : R2, ‖(u₁ : R2 → ℝ) y‖ := by
            rw [integral_const_mul, integral_sub_left_eq_self (fun z ↦ ‖(u₁ : R2 → ℝ) z‖) volume x]
        _ = (4 * Real.pi * ε ^ 2 * t)⁻¹ * ‖u₁‖ := by rw [← norm_l1_eq_integral]
        _ ≤ 1 / 2 := ht_small.le
    have hae_eq : (u₁ : R2 → ℝ) =ᵐ[volume] diffSmoothRep ε t u₁ :=
      (Lp.ext_iff.mp (hconst t ht0.le).symm).trans (diffOp_ae_eq_diffSmoothRep hε ht0 u₁)
    have hpos_ball : volume (Metric.ball (0 : R2) 1) ≠ 0 :=
      (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).ne'
    have hne : NeBot (ae (volume.restrict (Metric.ball (0 : R2) 1))) :=
      ae_neBot.mpr (by simp [Measure.restrict_eq_zero, hpos_ball])
    have hcontra : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : R2) 1)), (1 : ℝ) ≤ 1 / 2 := by
      filter_upwards [ae_restrict_of_ae (hmk_mem zero_lt_one).coeFn_toLp, ae_restrict_of_ae hae_eq,
        ae_restrict_mem measurableSet_ball] with x h1 h2 hx
      have hx_cb : x ∈ Metric.closedBall (0 : R2) b.rIn := by
        rw [Metric.mem_closedBall]
        exact (Metric.mem_ball.mp hx).le
      have hbx : b x = 1 := b.one_of_mem_closedBall hx_cb
      have hv1 : (u₁ : R2 → ℝ) x = 1 := by
        rw [h1]
        dsimp only [mkFun]
        rw [one_smul, hbx]
        norm_num
      calc (1 : ℝ) = (u₁ : R2 → ℝ) x := hv1.symm
        _ = diffSmoothRep ε t u₁ x := h2
        _ ≤ ‖diffSmoothRep ε t u₁ x‖ := le_abs_self _
        _ ≤ 1 / 2 := hae_le x
    obtain ⟨_, h12⟩ := @Filter.Eventually.exists _ _ _ hne hcontra
    linarith
  have hnorm_mk : ∀ {r : ℝ} (hr : 0 < r), ‖mkLp r hr‖ = ‖u₁‖ := by
    have hbase : ∀ {r : ℝ} (hr : 0 < r), ‖mkLp r hr‖ = ∫ y : R2, ‖(b y : ℝ)‖ := fun {r} hr ↦ by
      rw [norm_l1_eq_integral, integral_congr_ae ((hmk_mem hr).coeFn_toLp.mono fun x hx ↦
        congrArg norm hx)]
      calc ∫ x : R2, ‖mkFun r x‖
          = ∫ x : R2, r ^ 2 * ‖b (r • x)‖ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only [mkFun]
            rw [norm_mul, Real.norm_of_nonneg (sq_nonneg r)]
        _ = r ^ 2 * ∫ x : R2, ‖b (r • x)‖ := integral_const_mul _ _
        _ = r ^ 2 * ((r ^ Module.finrank ℝ R2)⁻¹ * ∫ y : R2, ‖(b y : ℝ)‖) := by
            rw [Measure.integral_comp_smul_of_nonneg volume (fun y : R2 ↦ ‖(b y : ℝ)‖) r
              (hR := hr.le), smul_eq_mul]
        _ = ∫ y : R2, ‖(b y : ℝ)‖ := by
            rw [finrank_euclideanSpace_fin]
            field_simp [hr.ne']
    intro r hr
    exact (hbase hr).trans (hbase zero_lt_one).symm
  have hlap_mk : ∀ {r : ℝ} (hr : 0 < r) (x : R2),
      ε ^ 2 * Δ (mkFun r) x = r ^ 4 * (ε ^ 2 * Δ (b : R2 → ℝ) (r • x)) := fun {r} hr x ↦ by
    have h1 : Δ (mkFun r) x = r ^ 2 * Δ (fun z : R2 ↦ b (r • z)) x := by
      have hfun : mkFun r = (r ^ 2) • fun z : R2 ↦ b (r • z) := rfl
      rw [hfun]
      exact InnerProductSpace.laplacian_smul (r ^ 2)
        ((hb_cd.comp (contDiff_const_smul r)).contDiffAt)
    have h2 := congrFun (TauCeti.laplacian_comp_smul_right r (b : R2 → ℝ)) x
    rw [h1, h2, smul_eq_mul]
    ring
  have hnorm_L : ∀ {r : ℝ} (hr : 0 < r), ‖L (mkLp r hr)‖ = r ^ 2 * ‖L u₁‖ := by
    have hbase : ∀ {r : ℝ} (hr : 0 < r),
        ‖L (mkLp r hr)‖ = r ^ 2 * ∫ y : R2, ‖ε ^ 2 * Δ (b : R2 → ℝ) y‖ := fun {r} hr ↦ by
      let w : R2 → ℝ := fun x ↦ ε ^ 2 * Δ (mkFun r) x
      have hw_mem : MemLp w 1 volume :=
        (((hmk_cd r).continuous_laplacian.const_mul (ε ^ 2)).memLp_of_hasCompactSupport
          ((hmk_supp hr).laplacian.comp_left (mul_zero _)))
      let g : L1R2 := hw_mem.toLp w
      have hLg : L (mkLp r hr) = g :=
        diffGen_apply_of_contDiff_hasCompactSupport hε (hmk_cd r) (hmk_supp hr)
          (hmk_mem hr).coeFn_toLp hw_mem.coeFn_toLp
      rw [hLg, norm_l1_eq_integral, integral_congr_ae (hw_mem.coeFn_toLp.mono fun x hx ↦
        congrArg norm hx)]
      calc ∫ x : R2, ‖w x‖
          = ∫ x : R2, r ^ 4 * ‖ε ^ 2 * Δ (b : R2 → ℝ) (r • x)‖ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only [w]
            rw [hlap_mk hr x, norm_mul, Real.norm_of_nonneg (by positivity)]
        _ = r ^ 4 * ∫ x : R2, ‖ε ^ 2 * Δ (b : R2 → ℝ) (r • x)‖ := integral_const_mul _ _
        _ = r ^ 4 * ((r ^ Module.finrank ℝ R2)⁻¹ * ∫ y : R2, ‖ε ^ 2 * Δ (b : R2 → ℝ) y‖) := by
            rw [Measure.integral_comp_smul_of_nonneg volume
              (fun y : R2 ↦ ‖ε ^ 2 * Δ (b : R2 → ℝ) y‖) r (hR := hr.le), smul_eq_mul]
        _ = r ^ 2 * ∫ y : R2, ‖ε ^ 2 * Δ (b : R2 → ℝ) y‖ := by
            rw [finrank_euclideanSpace_fin]
            field_simp [hr.ne']
    intro r hr
    rw [hbase hr, hbase zero_lt_one, one_pow, one_mul]
  let r : ℝ := max 1 (M * ‖u₁‖ / ‖L u₁‖ + 1)
  have hr : 0 < r := by positivity
  have h1r : 1 ≤ r := le_max_left _ _
  have hLpos : 0 < ‖L u₁‖ := norm_pos_iff.mpr hLu₁_ne
  have hbound := hbd (mkLp r hr)
  rw [hnorm_L hr, hnorm_mk hr] at hbound
  have hbig : M * ‖u₁‖ < r * ‖L u₁‖ := by
    have hlt : M * ‖u₁‖ / ‖L u₁‖ < r :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    exact (div_lt_iff₀ hLpos).mp hlt
  have hsq : r * ‖L u₁‖ ≤ r ^ 2 * ‖L u₁‖ := by
    calc r * ‖L u₁‖ = 1 * (r * ‖L u₁‖) := (one_mul _).symm
      _ ≤ r * (r * ‖L u₁‖) := mul_le_mul_of_nonneg_right h1r (by positivity)
      _ = r ^ 2 * ‖L u₁‖ := by ring
  linarith

/-- Disproof of the literal `PROP3.7` inclusion `D(B_y) ⊂ D(A)` at `Magal-article.tex:855`:
for `C = 0`, `(convGen 0 _).domain = ⊤` while `(diffGen ε).domain ≠ ⊤`. -/
theorem prop3_7_inclusion_false {ε : ℝ} (hε : 0 < ε) :
    ¬ (∀ (C : R2 → R2) (hC : IsAdmissibleVelocity C),
      (convGen C hC).domain ≤ (diffGen ε).domain) := by
  intro h
  have htop := h (0 : R2 → R2) isAdmissibleVelocity_zero
  rw [convGen_zero_domain_eq_top, top_le_iff] at htop
  exact diffGen_domain_ne_top hε htop

private lemma isClosed_convGen (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    (convGen C hC).IsClosed := by
  rw [convGen_def]
  exact (convSemigroup C hC).toStronglyContinuousSemigroup.isClosed_generator

private lemma integrableOn_inv_sqrt_mul_exp {ε lambda : ℝ} (hlam : 0 < lambda) :
    IntegrableOn (fun t : ℝ ↦ ε⁻¹ * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lambda * t))))
      (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ)) (b := lambda)
    (by norm_num) zero_lt_one hlam
  refine IntegrableOn.congr_fun (hi.const_mul ε⁻¹) ?_ measurableSet_Ioi
  intro t _
  simp only [Real.rpow_one, neg_mul]
  ring_nf

private lemma integrableOn_exp_neg_mul {lambda : ℝ} (hlam : 0 < lambda) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lambda * t))) (Ioi 0) :=
  IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlam) 0)
    (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi

private lemma convDiffKernel_mul_exp_eq {ε lambda t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1) =
      ε⁻¹ * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lambda * t))) +
        Real.exp (-(lambda * t)) := by
  have hsqrt : Real.sqrt (ε ^ 2 * t) = ε * Real.sqrt t := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  have hpow : (Real.sqrt t)⁻¹ = t ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]
    norm_num
  have hinv : 1 / (ε * Real.sqrt t) = ε⁻¹ * (Real.sqrt t)⁻¹ := by
    rw [div_eq_mul_inv, one_mul, mul_inv_rev, mul_comm]
  rw [hsqrt, hinv, hpow]
  ring

theorem integrableOn_exp_mul_convDiffKernel {ε lambda : ℝ} (hε : 0 < ε) (hlam : 0 < lambda) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1))
      (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_inv_sqrt_mul_exp (ε := ε) hlam).add (integrableOn_exp_neg_mul hlam))
    (fun _ ht ↦ (convDiffKernel_mul_exp_eq hε ht).symm) measurableSet_Ioi

theorem integral_convDiffKernel_mul_exp {ε lambda : ℝ} (hε : 0 < ε) (hlam : 0 < lambda) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1) =
      Real.sqrt Real.pi / (ε * Real.sqrt lambda) + 1 / lambda := by
  have hint1 := integrableOn_inv_sqrt_mul_exp (ε := ε) hlam
  have hint2 := integrableOn_exp_neg_mul hlam
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ convDiffKernel_mul_exp_eq hε ht),
    integral_add hint1 hint2, integral_const_mul]
  have hi1 : ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(lambda * t)) =
      (1 / lambda) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hlam
  have hi2 : ∫ t in Ioi (0 : ℝ), Real.exp (-(lambda * t)) = 1 / lambda := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := lambda) zero_lt_one hlam
    simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] using h
  rw [hi1, hi2, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one,
    Real.sqrt_one]
  ring

theorem integrableOn_exp_mul_convCompDiffOpFun {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (u : L1R2) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lambda * t)) • convCompDiffOpFun hε C hC t u)
      (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-(lambda * t)) • convCompDiffOpFun hε C hC t u)
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id').neg).continuousOn.smul
      (continuousOn_convCompDiffOpFun_apply hε C hC u)
  have hint_sc :
      IntegrableOn
        (fun t : ℝ ↦ convCompDiffKappa C hC * ‖u‖ *
          (Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1))) (Ioi 0) :=
    (integrableOn_exp_mul_convDiffKernel hε hlam).const_mul (convCompDiffKappa C hC * ‖u‖)
  refine hint_sc.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle := ((convCompDiffOpFun hε C hC t).le_of_opNorm_le
    (norm_convCompDiffOpFun_le hε C hC ht) u)
  calc Real.exp (-(lambda * t)) * ‖convCompDiffOpFun hε C hC t u‖
      ≤ Real.exp (-(lambda * t)) *
          (convCompDiffKappa C hC * (1 / Real.sqrt (ε ^ 2 * t) + 1) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = convCompDiffKappa C hC * ‖u‖ *
          (Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1)) := by ring

private lemma diffResolvent_hille_data {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (u : L1R2) :
    let g : ℝ → L1R2 := fun t ↦ if _ : 0 < t then Real.exp (-(lambda * t)) • diffOp ε t u else 0
    ∃ hg_mem : ∀ t : ℝ, g t ∈ (convGen C hC).domain,
      IntegrableOn g (Ioi 0) ∧
        IntegrableOn (fun t ↦ convGen C hC ⟨g t, hg_mem t⟩) (Ioi 0) ∧
        ∫ t in Ioi (0 : ℝ), g t = diffResolvent ε lambda hlam u ∧
        ∫ t in Ioi (0 : ℝ), convGen C hC ⟨g t, hg_mem t⟩ =
          ∫ t in Ioi (0 : ℝ), Real.exp (-(lambda * t)) • convCompDiffOpFun hε C hC t u := by
  intro g
  have hg_mem : ∀ t : ℝ, g t ∈ (convGen C hC).domain := fun t ↦ by
    dsimp only [g]
    split_ifs with ht
    · exact Submodule.smul_mem _ _ (diffOp_mem_domain_convGen hε hC ht u)
    · exact (convGen C hC).domain.zero_mem
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hi := (diffSemigroup ε).toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
      (diffSemigroup ε).hasGrowthBound lambda (by simpa using hlam) u
    refine IntegrableOn.congr_fun hi ?_ measurableSet_Ioi
    intro t (ht : 0 < t)
    dsimp only [g]
    rw [diffOp_def]
    simp [ht]
  have heq_on : Set.EqOn (fun t ↦ convGen C hC ⟨g t, hg_mem t⟩)
      (fun t ↦ Real.exp (-(lambda * t)) • convCompDiffOpFun hε C hC t u) (Ioi 0) := by
    intro t (ht : 0 < t)
    have hgt : g t = Real.exp (-(lambda * t)) • diffOp ε t u := by simp [g, ht]
    have heq : (⟨g t, hg_mem t⟩ : (convGen C hC).domain) =
        Real.exp (-(lambda * t)) •
          ⟨diffOp ε t u, diffOp_mem_domain_convGen hε hC ht u⟩ := Subtype.ext hgt
    dsimp only
    rw [heq, (convGen C hC).map_smul, ← convCompDiffOp_apply hε C hC ht u,
      ← convCompDiffOpFun_of_pos hε C hC ht]
  have hAg_int : IntegrableOn (fun t ↦ convGen C hC ⟨g t, hg_mem t⟩) (Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_exp_mul_convCompDiffOpFun hε C hC hlam u) heq_on.symm
      measurableSet_Ioi
  have heq_int : ∫ t in Ioi (0 : ℝ), g t = diffResolvent ε lambda hlam u := by
    rw [diffResolvent_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    simp [g, ht]
  exact ⟨hg_mem, hg_int, hAg_int, heq_int, setIntegral_congr_fun measurableSet_Ioi heq_on⟩

/-- Hille closed-operator identity on the diffusive resolvent (`Magal-article.tex:868-878`):
`R(λ, A) u ∈ D(B_y)` and `B_y R(λ, A) u = ∫₀^∞ e^{-λ t} B_y T_{ε²Δ}(t) u dt` for `λ > 0`. -/
theorem diffResolvent_mem_domain_convGen {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (u : L1R2) :
    diffResolvent ε lambda hlam u ∈ (convGen C hC).domain := by
  obtain ⟨hg_mem, hg_int, hAg_int, heq_int, _⟩ := diffResolvent_hille_data hε C hC hlam u
  rw [← heq_int]
  exact PaperLib.LinearPMap.IsClosed.hille_setIntegral_mem_domain
    (isClosed_convGen C hC) hg_mem hg_int hAg_int

theorem convGen_diffResolvent_eq_integral {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (u : L1R2) :
    convGen C hC
        ⟨diffResolvent ε lambda hlam u, diffResolvent_mem_domain_convGen hε C hC hlam u⟩ =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lambda * t)) • convCompDiffOpFun hε C hC t u := by
  obtain ⟨hg_mem, hg_int, hAg_int, heq_int, heq_Ag⟩ := diffResolvent_hille_data hε C hC hlam u
  have hmem := PaperLib.LinearPMap.IsClosed.hille_setIntegral_mem_domain
    (isClosed_convGen C hC) hg_mem hg_int hAg_int
  have hleft :
      convGen C hC
          ⟨diffResolvent ε lambda hlam u, diffResolvent_mem_domain_convGen hε C hC hlam u⟩ =
        convGen C hC ⟨∫ t in Ioi (0 : ℝ), _, hmem⟩ :=
    congrArg (convGen C hC) (Subtype.ext heq_int.symm)
  rw [hleft, PaperLib.LinearPMap.IsClosed.hille_setIntegral_eq
    (isClosed_convGen C hC) hg_mem hg_int hAg_int, heq_Ag]

/-- Repaired domain inclusion of `PROP3.7` (`Magal-article.tex:882`): `D(A) ⊆ D(B_y)`. -/
theorem domain_diffGen_le_convGen {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) :
    (diffGen ε).domain ≤ (convGen C hC).domain := by
  intro u hu
  have hinv := diffResolvent_leftInv ε 1 zero_lt_one ⟨u, hu⟩
  rw [one_smul] at hinv
  change diffResolvent ε 1 zero_lt_one (u - diffGen ε ⟨u, hu⟩) = u at hinv
  rw [← hinv]
  exact diffResolvent_mem_domain_convGen hε C hC zero_lt_one (u - diffGen ε ⟨u, hu⟩)

/-- Operator bound `(3.21)` of `PROP3.7` (`Magal-article.tex:860`): for `λ > 0`,
`‖B_y (λ I - A)⁻¹ u‖ ≤ κ (√π / (ε √λ) + 1 / λ) ‖u‖`. -/
theorem norm_convGen_diffResolvent_le {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) (u : L1R2) :
    ‖convGen C hC
        ⟨diffResolvent ε lambda hlam u, diffResolvent_mem_domain_convGen hε C hC hlam u⟩‖ ≤
      convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt lambda) + 1 / lambda) * ‖u‖ := by
  rw [convGen_diffResolvent_eq_integral hε C hC hlam u]
  have hint := integrableOn_exp_mul_convCompDiffOpFun hε C hC hlam u
  have hint_sc : IntegrableOn
      (fun t : ℝ ↦ (convCompDiffKappa C hC * ‖u‖) *
        (Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1))) (Ioi 0) :=
    (integrableOn_exp_mul_convDiffKernel hε hlam).const_mul (convCompDiffKappa C hC * ‖u‖)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ t in Ioi (0 : ℝ), ‖Real.exp (-(lambda * t)) • convCompDiffOpFun hε C hC t u‖
      ≤ ∫ t in Ioi (0 : ℝ), (convCompDiffKappa C hC * ‖u‖) *
          (Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1)) := by
        refine setIntegral_mono_ae_restrict hint.norm hint_sc ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hle := (convCompDiffOpFun hε C hC t).le_of_opNorm_le
          (norm_convCompDiffOpFun_le hε C hC ht) u
        calc Real.exp (-(lambda * t)) * ‖convCompDiffOpFun hε C hC t u‖
            ≤ Real.exp (-(lambda * t)) *
                (convCompDiffKappa C hC * (1 / Real.sqrt (ε ^ 2 * t) + 1) * ‖u‖) :=
              mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
          _ = convCompDiffKappa C hC * ‖u‖ *
                (Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1)) := by ring
    _ = convCompDiffKappa C hC * ‖u‖ *
          ∫ t in Ioi (0 : ℝ), Real.exp (-(lambda * t)) * (1 / Real.sqrt (ε ^ 2 * t) + 1) :=
        integral_const_mul _ _
    _ = convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt lambda) + 1 / lambda) *
          ‖u‖ := by
        rw [integral_convDiffKernel_mul_exp hε hlam]; ring

theorem continuous_convGen_compResolvent_diffGen {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    Continuous ((diffGen ε).compResolventMap (convGen C hC) lambda
      (mem_resolventSet_diffGen ε lambda hlam) (domain_diffGen_le_convGen hε C hC)) := by
  refine (diffGen ε).continuous_compResolventMap_of_bound (convGen C hC) lambda
    (mem_resolventSet_diffGen ε lambda hlam) (domain_diffGen_le_convGen hε C hC)
    (c := convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt lambda) + 1 / lambda))
    fun u ↦ ?_
  have hres : LinearPMap.resolvent (diffGen ε) lambda u = diffResolvent ε lambda hlam u := by
    rw [linearPMap_resolvent_diffGen_eq]
  have heq :
      (diffGen ε).compResolventMap (convGen C hC) lambda (mem_resolventSet_diffGen ε lambda hlam)
        (domain_diffGen_le_convGen hε C hC) u =
      convGen C hC
        ⟨diffResolvent ε lambda hlam u, diffResolvent_mem_domain_convGen hε C hC hlam u⟩ := by
    rw [LinearPMap.compResolventMap_apply]
    exact congrArg (convGen C hC) (Subtype.ext hres)
  rw [heq]
  exact norm_convGen_diffResolvent_le hε C hC hlam u

theorem norm_convGen_compResolvent_diffGen_le {ε lambda : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) (hlam : 0 < lambda) :
    ‖(diffGen ε).compResolvent (convGen C hC) lambda (mem_resolventSet_diffGen ε lambda hlam)
        (domain_diffGen_le_convGen hε C hC)
        (continuous_convGen_compResolvent_diffGen hε C hC hlam)‖ ≤
      convCompDiffKappa C hC * (Real.sqrt Real.pi / (ε * Real.sqrt lambda) + 1 / lambda) := by
  refine (diffGen ε).norm_compResolvent_le (convGen C hC) lambda
    (mem_resolventSet_diffGen ε lambda hlam) (domain_diffGen_le_convGen hε C hC)
    (continuous_convGen_compResolvent_diffGen hε C hC hlam)
    (by have := convCompDiffKappa_pos C hC; positivity) fun u ↦ ?_
  have hres : LinearPMap.resolvent (diffGen ε) lambda u = diffResolvent ε lambda hlam u := by
    rw [linearPMap_resolvent_diffGen_eq]
  have heq :
      (diffGen ε).compResolventMap (convGen C hC) lambda (mem_resolventSet_diffGen ε lambda hlam)
        (domain_diffGen_le_convGen hε C hC) u =
      convGen C hC
        ⟨diffResolvent ε lambda hlam u, diffResolvent_mem_domain_convGen hε C hC hlam u⟩ := by
    rw [LinearPMap.compResolventMap_apply]
    exact congrArg (convGen C hC) (Subtype.ext hres)
  rw [heq]
  exact norm_convGen_diffResolvent_le hε C hC hlam u

/-! ### Section 2: Combined operator `diffConvGen` (`A + B_y`) and mild solutions (`DE3.8`) -/

/-- Combined diffusion–convection operator `A + B_y` (`Magal-article.tex:882-885`), whose domain
equals `D(A)`. -/
def diffConvGen {ε : ℝ} (_hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    L1R2 →ₗ.[ℝ] L1R2 :=
  diffGen ε + convGen C hC

theorem diffConvGen_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    diffConvGen hε C hC = diffGen ε + convGen C hC :=
  (rfl)

theorem diffConvGen_domain_eq {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C) :
    (diffConvGen hε C hC).domain = (diffGen ε).domain :=
  LinearPMap.add_domain_eq_left (domain_diffGen_le_convGen hε C hC)

theorem dense_diffConvGen_domain {ε : ℝ} (hε : 0 < ε) (C : R2 → R2)
    (hC : IsAdmissibleVelocity C) : Dense ((diffConvGen hε C hC).domain : Set L1R2) := by
  rw [diffConvGen_domain_eq hε C hC]
  exact dense_diffGen_domain ε

theorem diffConvGen_apply {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    {u : L1R2} (hu : u ∈ (diffGen ε).domain) :
    diffConvGen hε C hC ⟨u, (diffConvGen_domain_eq hε C hC).symm ▸ hu⟩ =
      diffGen ε ⟨u, hu⟩ + convGen C hC ⟨u, domain_diffGen_le_convGen hε C hC hu⟩ := by
  have hu' : u ∈ (diffGen ε + convGen C hC).domain :=
    ⟨hu, domain_diffGen_le_convGen hε C hC hu⟩
  change (diffGen ε + convGen C hC) ⟨u, hu'⟩ = _
  exact LinearPMap.add_apply (diffGen ε) (convGen C hC) ⟨u, hu'⟩

/-- Mild solution of the full diffusion–convection problem `(3.14)` (`DE3.8`,
`Magal-article.tex:886-895`). -/
def IsFullMildSol {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (v₀ : L1R2) (v : ℝ → L1R2) : Prop :=
  IsMildSolution (diffConvGen hε C hC) v₀ v

theorem isFullMildSol_def {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (v₀ : L1R2) (v : ℝ → L1R2) :
    IsFullMildSol hε C hC v₀ v = IsMildSolution (diffConvGen hε C hC) v₀ v :=
  (rfl)

@[simp]
theorem isFullMildSol_iff {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (v₀ : L1R2) (v : ℝ → L1R2) :
    IsFullMildSol hε C hC v₀ v ↔ IsMildSolution (diffConvGen hε C hC) v₀ v :=
  Iff.rfl

theorem isFullMildSol_iff_expanded {ε : ℝ} (hε : 0 < ε) (C : R2 → R2) (hC : IsAdmissibleVelocity C)
    (v₀ : L1R2) (v : ℝ → L1R2) :
    IsFullMildSol hε C hC v₀ v ↔
      ContinuousOn v (Set.Ici 0) ∧ v 0 = v₀ ∧
        ∀ t : ℝ, 0 ≤ t → ∃ ht : (∫ s in Set.Ioc 0 t, v s) ∈ (diffGen ε).domain,
          v t = v₀ + diffGen ε ⟨∫ s in Set.Ioc 0 t, v s, ht⟩ +
            convGen C hC ⟨∫ s in Set.Ioc 0 t, v s, domain_diffGen_le_convGen hε C hC ht⟩ := by
  rw [isFullMildSol_def, isMildSolution_iff]
  refine ⟨fun ⟨_, hc, h0, hint⟩ ↦ ⟨hc, h0, fun t ht ↦ ?_⟩,
    fun ⟨hc, h0, hint⟩ ↦ ⟨inferInstance, hc, h0, fun t ht ↦ ?_⟩⟩
  · obtain ⟨hut, heq⟩ := hint t ht
    have hmem : (∫ s in Set.Ioc 0 t, v s) ∈ (diffGen ε).domain := by
      rwa [← diffConvGen_domain_eq hε C hC]
    refine ⟨hmem, ?_⟩
    have heq' : diffConvGen hε C hC ⟨∫ s in Set.Ioc 0 t, v s, hut⟩ =
        diffGen ε ⟨∫ s in Set.Ioc 0 t, v s, hmem⟩ +
          convGen C hC ⟨∫ s in Set.Ioc 0 t, v s, domain_diffGen_le_convGen hε C hC hmem⟩ := by
      simpa using diffConvGen_apply hε C hC hmem
    rw [heq'] at heq
    rw [← eq_sub_iff_add_eq.mp heq]
    abel
  · obtain ⟨hmem, heq⟩ := hint t ht
    have hut : (∫ s in Set.Ioc 0 t, v s) ∈ (diffConvGen hε C hC).domain := by
      rwa [diffConvGen_domain_eq hε C hC]
    refine ⟨hut, ?_⟩
    have heq' : diffConvGen hε C hC ⟨∫ s in Set.Ioc 0 t, v s, hut⟩ =
        diffGen ε ⟨∫ s in Set.Ioc 0 t, v s, hmem⟩ +
          convGen C hC ⟨∫ s in Set.Ioc 0 t, v s, domain_diffGen_le_convGen hε C hC hmem⟩ := by
      simpa using diffConvGen_apply hε C hC hmem
    rw [heq', heq]
    abel

end Papers.arxiv_2309_17030

end
