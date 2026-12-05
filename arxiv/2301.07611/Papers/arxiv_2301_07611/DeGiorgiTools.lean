module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.MetricSpace.Holder
public import Papers.arxiv_2301_07611.CampanatoCaccioppoli
public import Papers.arxiv_2301_07611.Defs
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2301_07611.PeriodicLift
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.PDE.Regularity.Oscillation
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.SpecificLimits.DecayIteration
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# De Giorgi Regularity, Divergence-Form Estimates, and Iteration Lemma

This module formalizes the second half of Appendix B of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`,
`thm:De_Giorgi_hom` through `lemma:std_H_1_est_unif_ell_op`, lines 1968–2096) under standard Lean
axioms, building on `CampanatoCaccioppoli`.

## Main declarations

* `de_Giorgi_hom`, `campanato_formulation_hom_DG`, `campanato_formulation_hom_DG_torus`:
  De Giorgi's interior Hölder regularity theorem and its Campanato gradient-decay formulation.
* `errata_campanato_div_counterexample`, `campanato_div_apriori_estimate`,
  `campanato_div_apriori_estimate_integral`: counterexample showing the necessity of squaring
  $\|F\|_{L^q}$ in the divergence-form a priori estimate, together with the repaired estimate.
* `technical_lemma_inhom_DG`: inhomogeneous De Giorgi–Campanato decay iteration lemma.
* `std_H_1_est_unif_ell_op_sharp`, `std_H_1_est_unif_ell_op`: global $\mathring{H}^1(\mathbb{T}^3)$
  a priori estimates for uniformly elliptic operators in divergence form.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set TopologicalSpace Topology UnitAddTorus
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

private lemma inner_toEuclideanCLM_dg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪η, Matrix.toEuclideanCLM (𝕜 := ℝ) A ξ⟫_ℝ = dotProduct η (A *ᵥ ξ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]; rfl

private lemma aestronglyMeasurable_comp_toTorus_dg {E : Type*} [TopologicalSpace E]
    {f : T3 → E} (hf : AEStronglyMeasurable f torusMeasure) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    AEStronglyMeasurable (fun x ↦ f (toTorus x)) (volume.restrict S) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_toTorus.mono_left
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))

private lemma memLp_gradH1_torus_dg (u : H1Torus) : MemLp (gradH1 u) 2 torusMeasure :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_gradH1 u)).2
    (by simpa only [real_inner_self_eq_norm_sq, sq] using integrable_inner_gradH1 u u)

private lemma memLp_matrixCLM_gradH1_dg {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ}
    (hA : IsUniformlyElliptic Set.univ A θ Λ) (hA_meas : AEStronglyMeasurable A torusMeasure)
    (u : H1Torus) :
    MemLp (fun z : T3 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z)) 2 torusMeasure := by
  have hgm : AEStronglyMeasurable (fun z : T3 ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 u z))
      torusMeasure :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((Matrix.continuous_toEuclideanCLM.comp_aestronglyMeasurable hA_meas).prodMk
        (aestronglyMeasurable_gradH1 u))
  refine (memLp_two_iff_integrable_sq_norm hgm).2
    (((memLp_gradH1_torus_dg u).norm.integrable_sq.const_mul (Λ ^ 2)).mono' (hgm.norm.pow 2)
      (Eventually.of_forall fun z ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((Matrix.toEuclideanCLM (𝕜 := ℝ) (A z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hA.opNorm_le z) (norm_nonneg _))) 2

/-! ### 1. De Giorgi Regularity and Campanato Formulation -/

/-- **De Giorgi's interior Hölder regularity theorem**: if `u ∈ H¹(Ω)` solves `-∇ · (A ∇u) = 0`
weakly on `Ω ⊆ ℝ^d` (`d ≥ 1`) with `A` uniformly elliptic (`θ, Λ > 0`), then `u =ᵐ ũ` and
`|ũ(x) - ũ(x₀)| ≤ C |x - x₀|^α ‖u‖_{L²(B(x₀, 2))}` on `B(x₀, 1/4)` whenever `B(x₀, 2) ⊆ Ω`. -/
theorem de_Giorgi_hom (d : ℕ) (θ Λ : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin d))}
        {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {u : TauCeti.W1p volume Omega 2} {x₀ : EuclideanSpace ℝ (Fin d)},
        IsUniformlyElliptic (Omega : Set _) A θ Λ →
        AEStronglyMeasurable A (volume.restrict Omega) →
        (∀ v : TauCeti.W1p0 volume Omega 2,
          TauCeti.PDE.energyFormH1 A 0 0 u (v : TauCeti.W1p volume Omega 2) = 0) →
        Metric.ball x₀ 2 ⊆ (Omega : Set _) →
        let u_tilde := TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u)
        TauCeti.W1p.value u =ᵐ[volume.restrict Omega] u_tilde ∧
        HolderOnWith (Real.toNNReal (C * √(∫ y in Metric.ball x₀ 2, TauCeti.W1p.value u y ^ 2)))
          (Real.toNNReal α) u_tilde (Metric.ball x₀ (1 / 4)) ∧
        ∀ x ∈ Metric.ball x₀ (1 / 4),
          |u_tilde x - u_tilde x₀| ≤
            C * dist x x₀ ^ α * √(∫ y in Metric.ball x₀ 2, TauCeti.W1p.value u y ^ 2) := by
  obtain ⟨α₀, C₀, hα₀, hα₀1, hC₀, hdg⟩ :=
    TauCeti.PDE.exists_holderOnWith_preciseRepresentative
      (ι := Fin d) (mu := volume) (lam := θ) (Lam := max θ Λ)
  let α : ℝ := (α₀ : ℝ) / 2
  have hα : 0 < α := half_pos hα₀
  have hα₀_le : (α₀ : ℝ) ≤ 1 := hα₀1
  have hα1 : α < 1 := by dsimp only [α]; linarith
  let C : ℝ := C₀ * (3 / 2 : ℝ) ^ (-(α₀ : ℝ)) * (3 / 2 : ℝ) ^ (-(d : ℝ) / 2)
  refine ⟨α, hα, hα1, C, by positivity, fun {Omega A u x₀} hA hA_meas hu hball ↦ ?_⟩
  let u_tilde := TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u)
  let B₂ : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x₀ 2, Metric.isOpen_ball⟩
  have hB₂ : B₂ ≤ Omega := hball
  let u₂ : TauCeti.W1p volume B₂ 2 := TauCeti.W1p.restrictL hB₂ u
  have hu₂ : ∀ v : TauCeti.W1p0 volume B₂ 2,
      TauCeti.PDE.energyFormH1 A 0 0 u₂ (v : TauCeti.W1p volume B₂ 2) = 0 := fun v ↦ by
    rw [TauCeti.PDE.energyFormH1_restrictL]; exact hu (TauCeti.W1p0.extendByZeroL hB₂ v)
  have hcth : Metric.cthickening (3 / 2 : ℝ) (Metric.closedBall x₀ (1 / 4)) ⊆
      (B₂ : Set (EuclideanSpace ℝ (Fin d))) := fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1
      (Metric.cthickening_subset_thickening (δ₁ := (3 / 2 : ℝ≥0)) (δ₂ := 7 / 4)
        (by norm_num) _ hy)
    change y ∈ Metric.ball x₀ 2; rw [Metric.mem_ball]
    linarith [dist_triangle y z x₀, Metric.mem_closedBall.1 hz]
  have hhol_raw := hdg (Omega := B₂) (a := A) (u := u₂)
    (K := Metric.closedBall x₀ (1 / 4)) (R := 3 / 2) (hA.mono_set hball).toUniformlyEllipticOn_max
    (hA_meas.mono_measure (Measure.restrict_mono hball le_rfl)) hu₂ (by norm_num) hcth
  have hu_eq : Set.EqOn
      (TauCeti.MeasureTheory.preciseRepresentative volume (TauCeti.W1p.value u₂))
      u_tilde (Metric.closedBall x₀ (1 / 4)) := fun x hx ↦
    TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by norm_num) hx))
      (TauCeti.W1p.value_restrictL_ae hB₂ u)
  have hint_eq : ∫ y in B₂, TauCeti.W1p.value u₂ y ^ 2 =
      ∫ y in Metric.ball x₀ 2, TauCeti.W1p.value u y ^ 2 :=
    integral_congr_ae ((TauCeti.W1p.value_restrictL_ae hB₂ u).mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx])
  have hhol_α : HolderOnWith
      (Real.toNNReal (C * √(∫ y in Metric.ball x₀ 2, TauCeti.W1p.value u y ^ 2)))
      (Real.toNNReal α) u_tilde (Metric.ball x₀ (1 / 4)) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hd := hhol_raw.dist_le
      (Metric.ball_subset_closedBall hx) (Metric.ball_subset_closedBall hy)
    rw [hu_eq (Metric.ball_subset_closedBall hx), hu_eq (Metric.ball_subset_closedBall hy),
      hint_eq, Fintype.card_fin] at hd
    have hxy1 : dist x y ≤ 1 := by
      linarith [dist_triangle_right x y x₀, Metric.mem_ball.1 hx, Metric.mem_ball.1 hy]
    have hrpow : dist x y ^ (α₀ : ℝ) ≤ dist x y ^ (Real.toNNReal α : ℝ) := by
      rw [Real.coe_toNNReal _ hα.le]
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
      · simp [← hd0, Real.zero_rpow (NNReal.coe_ne_zero.2 hα₀.ne'), Real.zero_rpow hα.ne']
      · exact Real.rpow_le_rpow_of_exponent_ge hdpos hxy1
          (by dsimp only [α]; linarith [α₀.coe_nonneg])
    refine hd.trans ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      show C₀ * (3 / 2 : ℝ) ^ (-(α₀ : ℝ)) * ((3 / 2 : ℝ) ^ (-(d : ℝ) / 2) *
          √(∫ y in Metric.ball x₀ 2, TauCeti.W1p.value u y ^ 2)) =
          C * √(∫ y in Metric.ball x₀ 2, TauCeti.W1p.value u y ^ 2) by dsimp only [C]; ring]
    gcongr
  refine ⟨TauCeti.W1p.ae_eq_preciseRepresentative u, hhol_α, fun x hx ↦ ?_⟩
  have hd := hhol_α.dist_le hx (Metric.mem_ball_self (by norm_num))
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hα.le] at hd
  exact hd.trans_eq (by ring)

/-- **Campanato formulation of De Giorgi's theorem (Euclidean domains)**: there exist
`α = α(d, θ, Λ) ∈ (0, 1)` and `C = C(d, θ, Λ) > 0` such that any weak solution `w ∈ H¹(Ω)`
of `-∇ · (A ∇w) = 0` satisfies for every `B(x₀, R) ⊆ Ω` and `0 < ρ ≤ R`,
`∫_{B(x₀, ρ)} ‖∇w‖² ≤ C (ρ / R)^{d - 2 + 2α} ∫_{B(x₀, R)} ‖∇w‖²`. -/
theorem campanato_formulation_hom_DG (d : ℕ) [NeZero d] {θ Λ : ℝ} (hθ : 0 < θ) (hΛ : 0 < Λ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin d))}
        {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {w : TauCeti.W1p volume Omega 2} {x₀ : EuclideanSpace ℝ (Fin d)} {ρ R : ℝ},
        IsUniformlyElliptic (Omega : Set _) A θ Λ →
        AEStronglyMeasurable A (volume.restrict Omega) →
        (∀ v : TauCeti.W1p0 volume Omega 2,
          TauCeti.PDE.energyFormH1 A 0 0 w (v : TauCeti.W1p volume Omega 2) = 0) →
        0 < ρ → ρ ≤ R → Metric.ball x₀ R ⊆ (Omega : Set _) →
        ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
          C * (ρ / R) ^ ((d : ℝ) - 2 + 2 * α) *
            ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w x‖ ^ 2 := by
  obtain ⟨α₀, C_osc, hα₀, hα₀1, _, hosc⟩ :=
    TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral
      (ι := Fin d) (mu := volume) (lam := θ) (Lam := max θ Λ)
  obtain ⟨C_cac, _, hcac⟩ := cor_Caccioppoli_euclidean d
  obtain ⟨C_poin, _, hpoin⟩ := scaling_Poincare_constant_euclidean d
  let α : ℝ := α₀ / 2
  have hα : 0 < α := half_pos hα₀
  have hα1 : α < 1 := by dsimp only [α]; linarith
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol0 : 0 < vol0 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C_triv : ℝ := max 1 (4 ^ ((d : ℝ) - 2 + 2 * α))
  let C_main : ℝ := C_cac * Λ ^ 2 / θ ^ 2 * (2 ^ d * vol0 * C_osc ^ 2 * 2 ^ (2 * α₀) * C_poin)
  refine ⟨α, hα, hα1, max C_triv C_main, lt_max_of_lt_left (lt_max_of_lt_left zero_lt_one),
    fun {Omega A w x₀ ρ R} hA hA_meas hw hρ hρR hball ↦ ?_⟩
  have hR : 0 < R := hρ.trans_le hρR
  have hint_pos : 0 ≤ ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w x‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases lt_or_ge (R / 4) ρ with hbig | hsmall
  · have hmono : ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 ≤
        ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w x‖ ^ 2 :=
      setIntegral_mono_set ((Lp.memLp (TauCeti.W1p.gradient w)).norm.integrable_sq.mono_measure
        (Measure.restrict_mono hball le_rfl)) (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Metric.ball_subset_ball hρR).eventuallySubset
    have hpow : 1 ≤ max C_triv C_main * (ρ / R) ^ ((d : ℝ) - 2 + 2 * α) := by
      rcases le_or_gt 0 ((d : ℝ) - 2 + 2 * α) with hexp | hexp
      · have hp : (1 / 4 : ℝ) ^ ((d : ℝ) - 2 + 2 * α) ≤ (ρ / R) ^ ((d : ℝ) - 2 + 2 * α) :=
          Real.rpow_le_rpow (by norm_num) ((div_le_div_iff₀ (by norm_num) hR).2 (by linarith)) hexp
        rw [← show (4 : ℝ) ^ ((d : ℝ) - 2 + 2 * α) * (1 / 4 : ℝ) ^ ((d : ℝ) - 2 + 2 * α) = 1 by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; simp]
        exact mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) hp (by positivity)
          (by positivity)
      · exact one_le_mul_of_one_le_of_one_le ((le_max_left _ _).trans (le_max_left _ _))
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hρ hR) ((div_le_one hR).2 hρR)
            hexp.le)
    exact hmono.trans ((le_mul_of_one_le_left hint_pos hpow).trans_eq (by ring))
  · let B_R : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
    have hB_R : B_R ≤ Omega := hball
    have : IsFiniteMeasure (volume.restrict (B_R : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    let a := ⨍ y in Metric.ball x₀ R, TauCeti.W1p.value w y
    let u := TauCeti.W1p.restrictL hB_R w + TauCeti.W1p.const (-a)
    have hu : ∀ v : TauCeti.W1p0 volume B_R 2,
        TauCeti.PDE.energyFormH1 A 0 0 u (v : TauCeti.W1p volume B_R 2) = 0 := fun v ↦ by
      rw [TauCeti.PDE.energyFormH1_add_const_left, TauCeti.PDE.energyFormH1_restrictL]
      exact hw (TauCeti.W1p0.extendByZeroL hB_R v)
    have hA_R : AEStronglyMeasurable A (volume.restrict B_R) :=
      hA_meas.mono_measure (Measure.restrict_mono hball le_rfl)
    obtain ⟨m', hm'⟩ := hosc (Omega := B_R) (a := A) (u := u) (x₀ := x₀) (R := R) (r := 2 * ρ)
      (hA.mono_set hball).toUniformlyEllipticOn_max hA_R hu (by linarith) (by linarith) subset_rfl
    rw [Fintype.card_fin] at hm'
    let L : ℝ := C_osc * (2 * ρ / R) ^ α₀ *
      (R ^ (-(d : ℝ) / 2) * √(∫ y in Metric.ball x₀ R, TauCeti.W1p.value u y ^ 2))
    have hgw : TauCeti.W1p.gradient u =ᵐ[volume.restrict (B_R : Set (EuclideanSpace ℝ (Fin d)))]
        TauCeti.W1p.gradient w := by
      rw [TauCeti.W1p.gradient_add_const]; exact TauCeti.W1p.gradient_restrictL_ae hB_R w
    have hg_u : ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2 =
        ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient w x‖ ^ 2 :=
      integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_ball hρR : Metric.ball x₀ ρ ⊆ (B_R : Set _)) hgw).mono
        fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
    have hv_u : ∫ y in Metric.ball x₀ R, TauCeti.W1p.value u y ^ 2 =
        ∫ y in Metric.ball x₀ R, (TauCeti.W1p.value w y - a) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_add_const_ae (TauCeti.W1p.restrictL hB_R w) (-a),
        TauCeti.W1p.value_restrictL_ae hB_R w] with y h1 h2
      rw [h1, h2, sub_eq_add_neg]
    have h2ρ_int : ∫ x in Metric.ball x₀ (2 * ρ), (TauCeti.W1p.value u x - m') ^ 2 ≤
        ((2 * ρ) ^ d * vol0) * L ^ 2 := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball x₀ (2 * ρ))) :=
        isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
      have hint_u : IntegrableOn (fun x ↦ (TauCeti.W1p.value u x - m') ^ 2)
          (Metric.ball x₀ (2 * ρ)) volume :=
        (((Lp.memLp (TauCeti.W1p.value u)).mono_measure
          (Measure.restrict_mono (Metric.ball_subset_ball (by linarith)) le_rfl)).sub
          (memLp_const m')).integrable_sq
      refine (integral_mono_ae hint_u (integrableOn_const (C := L ^ 2) measure_ball_lt_top.ne)
        (hm'.mono fun x hx ↦ pow_le_pow_left₀ (sub_nonneg.2 hx.1)
          (by dsimp only [L]; linarith [hx.2]) 2)).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul,
        Measure.addHaar_real_ball_of_pos volume x₀ (by linarith), finrank_euclideanSpace_fin]
    have hL2 : L ^ 2 = C_osc ^ 2 * (2 * ρ / R) ^ (2 * α₀) *
        R ^ (-(d : ℝ)) * ∫ y in Metric.ball x₀ R, TauCeti.W1p.value u y ^ 2 := by
      have h1 : (R ^ (-(d : ℝ) / 2)) ^ 2 = R ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast (R ^ _), ← Real.rpow_mul hR.le]; congr 1; ring
      have h2 : ((2 * ρ / R) ^ α₀) ^ 2 = (2 * ρ / R) ^ (2 * α₀) := by
        rw [← Real.rpow_natCast ((2 * ρ / R) ^ _), ← Real.rpow_mul (by positivity)]; congr 1; ring
      simp only [L, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), h1, h2]; ring
    have hpow_alg : ρ ^ (-2 : ℝ) * ρ ^ d * (2 * ρ / R) ^ (2 * α₀) * R ^ (-(d : ℝ)) * R ^ 2 =
        2 ^ (2 * α₀) * (ρ / R) ^ ((d : ℝ) - 2 + 2 * α₀) := by
      have hd_eq : ρ ^ d * R ^ (-(d : ℝ)) = (ρ / R) ^ (d : ℝ) := by
        rw [← Real.rpow_natCast ρ d, Real.rpow_neg hR.le, Real.div_rpow hρ.le hR.le, div_eq_mul_inv]
      have h2_eq : ρ ^ (-2 : ℝ) * R ^ 2 = (ρ / R) ^ (-2 : ℝ) := by
        rw [Real.div_rpow hρ.le hR.le, Real.rpow_neg hR.le, div_inv_eq_mul,
          ← Real.rpow_natCast R 2, Nat.cast_ofNat]
      rw [mul_div_assoc, Real.mul_rpow zero_le_two (div_nonneg hρ.le hR.le), sub_eq_add_neg,
        Real.rpow_add (div_pos hρ hR), Real.rpow_add (div_pos hρ hR), ← hd_eq, ← h2_eq]
      ring
    have hcac0 := hcac (hA.mono_set hball) hA_R hu (x₀ := x₀) (r := ρ) (R := 2 * ρ) (by linarith)
      (Metric.ball_subset_ball (by linarith)) m'
    rw [show 2 * ρ - ρ = ρ by ring] at hcac0
    have hcac_u := hcac0.trans (mul_le_mul_of_nonneg_left h2ρ_int (by positivity))
    have hrpow_comp : (ρ / R) ^ ((d : ℝ) - 2 + 2 * α₀) ≤ (ρ / R) ^ ((d : ℝ) - 2 + 2 * α) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hR) ((div_le_one hR).2 hρR)
        (by dsimp only [α]; linarith)
    rw [← hg_u]
    calc ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient u x‖ ^ 2
        ≤ C_cac * Λ ^ 2 / θ ^ 2 * (2 ^ d * vol0 * C_osc ^ 2 *
            (ρ ^ (-2 : ℝ) * ρ ^ d * (2 * ρ / R) ^ (2 * α₀) * R ^ (-(d : ℝ)))) *
            ∫ y in Metric.ball x₀ R, (TauCeti.W1p.value w y - a) ^ 2 := by
          refine hcac_u.trans_eq ?_
          rw [hL2, hv_u, mul_pow, Real.rpow_neg hρ.le, Real.rpow_two]; ring
      _ ≤ C_cac * Λ ^ 2 / θ ^ 2 * (2 ^ d * vol0 * C_osc ^ 2 *
            (ρ ^ (-2 : ℝ) * ρ ^ d * (2 * ρ / R) ^ (2 * α₀) * R ^ (-(d : ℝ)))) *
            (C_poin * R ^ 2 * ∫ y in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w y‖ ^ 2) := by
          gcongr; exact hpoin (Omega := Omega) hball w
      _ = C_main * (ρ / R) ^ ((d : ℝ) - 2 + 2 * α₀) *
            ∫ y in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w y‖ ^ 2 := by
          rw [show C_main * (ρ / R) ^ ((d : ℝ) - 2 + 2 * α₀) =
            C_cac * Λ ^ 2 / θ ^ 2 * (2 ^ d * vol0 * C_osc ^ 2 * C_poin *
              (2 ^ (2 * α₀) * (ρ / R) ^ ((d : ℝ) - 2 + 2 * α₀))) by dsimp only [C_main]; ring,
            ← hpow_alg]; ring
      _ ≤ max C_triv C_main * (ρ / R) ^ ((d : ℝ) - 2 + 2 * α) *
            ∫ y in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w y‖ ^ 2 := by
          gcongr; exact le_max_right _ _

/-- **Campanato formulation of De Giorgi's theorem ($\mathbb{T}^3$)**: periodic version for
weak solutions `w : H1Torus` of `-∇ · (A ∇w) = 0` on $\mathbb{T}^3$. -/
theorem campanato_formulation_hom_DG_torus {θ Λ : ℝ} (hθ : 0 < θ) (hΛ : 0 < Λ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {w : H1Torus}
        {x₀ : EuclideanSpace ℝ (Fin 3)} {ρ R : ℝ},
        IsUniformlyElliptic Set.univ A θ Λ →
        AEStronglyMeasurable A torusMeasure →
        (∀ ψ : ZeroMeanH1Dot,
          ∫ z : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A z) (gradH1 w z), gradH1 ψ.toH1 z⟫_ℝ
            ∂torusMeasure = 0) →
        0 < ρ → ρ ≤ R →
        ∫ x in Metric.ball x₀ ρ, ‖liftTorusVec (gradH1 w) x‖ ^ 2 ≤
          C * (ρ / R) ^ ((3 : ℝ) - 2 + 2 * α) *
            ∫ x in Metric.ball x₀ R, ‖liftTorusVec (gradH1 w) x‖ ^ 2 := by
  obtain ⟨α, hα, hα1, C, hC, hdg⟩ := campanato_formulation_hom_DG 3 hθ hΛ
  refine ⟨α, hα, hα1, C, hC, fun {A w x₀ ρ R} hA hA_meas hw hρ hρR ↦ ?_⟩
  let B : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩
  let wB := liftW1p (Omega := B) Metric.isBounded_ball w
  have hg := liftW1p_gradient_ae (Omega := B) Metric.isBounded_ball w
  have hd := hdg (Omega := B) (A := fun x ↦ A (toTorus x)) (w := wB) (x₀ := x₀) (ρ := ρ)
    (R := R) (hA.comp_toTorus.mono_set (Set.subset_univ _))
    (aestronglyMeasurable_comp_toTorus_dg hA_meas B)
    (liftW1p_energyFormH1_eq_zero hA hA_meas hw Metric.isBounded_ball) hρ hρR subset_rfl
  have hlhs : ∫ x in Metric.ball x₀ ρ, ‖TauCeti.W1p.gradient wB x‖ ^ 2 =
      ∫ x in Metric.ball x₀ ρ, ‖liftTorusVec (gradH1 w) x‖ ^ 2 :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball hρR : Metric.ball x₀ ρ ⊆ (B : Set _))
      (hg.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]))
  have hrhs : ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient wB x‖ ^ 2 =
      ∫ x in Metric.ball x₀ R, ‖liftTorusVec (gradH1 w) x‖ ^ 2 :=
    integral_congr_ae (hg.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
  rwa [hlhs, hrhs] at hd

/-! ### 2. Divergence-Form A Priori Estimate and Formalization Note #3 -/

private def unitBallTestPhi (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 - ‖x‖ ^ 2

private lemma grad_unitBallTestPhi (x : EuclideanSpace ℝ (Fin 3)) :
    ∇ unitBallTestPhi x = (-2 : ℝ) • x := by
  have hφ_eq : unitBallTestPhi = fun y : EuclideanSpace ℝ (Fin 3) ↦ (-2 : ℝ) / 2 * ‖y‖ ^ 2 + 1 := by
    ext y; simp only [unitBallTestPhi]; ring
  rw [hφ_eq, TauCeti.gradient_mul_norm_sq_add (-2 : ℝ) 1 x]

private lemma matrixBilinearForm_one_eq_inner_dg {d : ℕ} (η ξ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin d) (Fin d) ℝ) η ξ = ⟪ξ, η⟫_ℝ := by
  rw [TauCeti.PDE.matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]

private lemma unitBall_w1p0_witness (B : Opens (EuclideanSpace ℝ (Fin 3)))
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) = Metric.ball 0 1) :
    ∃ w₁ : TauCeti.W1p0 volume B 2,
      (TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume B 2) =ᵐ[volume.restrict
        (Metric.ball 0 1)] ∇ unitBallTestPhi) ∧
      0 < ∫ x in Metric.ball 0 1,
        ‖TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume B 2) x‖ ^ 2 := by
  have hφ_diff : ContDiff ℝ 1 unitBallTestPhi := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hB_sub : (B : Set (EuclideanSpace ℝ (Fin 3))) ⊆ Metric.closedBall 0 1 := by
    rw [hB]; exact Metric.ball_subset_closedBall
  obtain ⟨w_raw, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (Omega := B)
      (p := 2) isOpen_univ hφ_diff.contDiffOn (isCompact_closedBall 0 1) hB_sub (Set.subset_univ _)
  have hB_bd : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hB]; exact Metric.isBounded_ball
  have hw0 : w_raw ∈ TauCeti.w1p0Submodule volume B 2 :=
    TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hB_bd
      hφ_diff.continuous.continuousOn (fun x hx ↦ by
        rw [hB, frontier_ball 0 one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
        simp [unitBallTestPhi, hx]) hw_val
  have hw_grad' : TauCeti.W1p.gradient w_raw =ᵐ[volume.restrict (Metric.ball 0 1)]
      ∇ unitBallTestPhi := by
    simpa only [hB] using hw_grad
  refine ⟨⟨w_raw, hw0⟩, hw_grad', ?_⟩
  have heq : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖TauCeti.W1p.gradient w_raw x‖ ^ 2 =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (4 : ℝ) * ‖x‖ ^ 2 :=
    integral_congr_ae (hw_grad'.mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, grad_unitBallTestPhi, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos,
        mul_pow]
      norm_num)
  let S : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1 \ Metric.closedBall 0 (1 / 2)
  have hS_lt : volume S < ⊤ := (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have hS_pos : 0 < volume.real S := ENNReal.toReal_pos
    ((Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume
      ⟨(3 / 4 : ℝ) • EuclideanSpace.single 0 1, by
        simp [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, norm_smul]; norm_num⟩).ne'
    hS_lt.ne
  have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ (4 : ℝ) * ‖x‖ ^ 2)
      (Metric.ball 0 1) volume :=
    ((continuous_const.mul (continuous_norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  rw [heq]
  calc (0 : ℝ) < volume.real S := hS_pos
    _ = ∫ _ in S, (1 : ℝ) := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x in S, (4 : ℝ) * ‖x‖ ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const hS_lt.ne) (hint.mono_set Set.sdiff_subset)
          (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet fun x hx ↦ ?_
        have hnorm : 1 / 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
        linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hnorm.le 2]
    _ ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, (4 : ℝ) * ‖x‖ ^ 2 :=
        setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ by positivity)
          Set.sdiff_subset.eventuallySubset

private lemma unitBall_div_witness (B : Opens (EuclideanSpace ℝ (Fin 3)))
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) = Metric.ball 0 1) :
    ∃ (w₁ : TauCeti.W1p0 volume B 2) (F₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      MemLp F₁ (ENNReal.ofReal 4) (volume.restrict (Metric.ball 0 1)) ∧
      0 < (∫ x in Metric.ball 0 1,
        ‖TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume B 2) x‖ ^ 2) ∧
      ∀ v : TauCeti.W1p0 volume B 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
          (w₁ : TauCeti.W1p volume B 2) (v : TauCeti.W1p volume B 2) =
          -∫ x in Metric.ball 0 1,
            ⟪F₁ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x⟫_ℝ := by
  obtain ⟨w₁, hw_grad', hI_pos⟩ := unitBall_w1p0_witness B hB
  let F₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ (2 : ℝ) • x
  have hF₁_mem : MemLp F₁ (ENNReal.ofReal 4) (volume.restrict (Metric.ball 0 1)) :=
    (continuous_id.const_smul (2 : ℝ)).continuousOn.memLp_restrict_of_subset_isCompact
      (isCompact_closedBall 0 1) Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall _
  have hB_ae : (B : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[volume] Metric.ball 0 1 := by rw [hB]
  refine ⟨w₁, F₁, hF₁_mem, hI_pos, fun v ↦ ?_⟩
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
    setIntegral_congr_set hB_ae, ← integral_neg]
  refine integral_congr_ae (hw_grad'.mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [matrixBilinearForm_one_eq_inner_dg, hx, grad_unitBallTestPhi]
  dsimp only [F₁]
  simp only [real_inner_smul_left]
  ring

private lemma errata_campanato_div_counterexample_on
    (B : Opens (EuclideanSpace ℝ (Fin 3)))
    (hB : (B : Set (EuclideanSpace ℝ (Fin 3))) = Metric.ball 0 1)
    {α C : ℝ} (hC : 0 < C)
    (hbound : ∀ (w : TauCeti.W1p0 volume B 2)
        (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        MemLp F (ENNReal.ofReal 4) (volume.restrict (Metric.ball 0 1)) →
        (∀ v : TauCeti.W1p0 volume B 2,
          TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
            (w : TauCeti.W1p volume B 2) (v : TauCeti.W1p volume B 2) =
            -∫ x in Metric.ball 0 1, ⟪F x, TauCeti.W1p.gradient
              (v : TauCeti.W1p volume B 2) x⟫_ℝ) →
        ∫ x in Metric.ball 0 1, ‖TauCeti.W1p.gradient
            (w : TauCeti.W1p volume B 2) x‖ ^ 2 ≤
          C * (eLpNorm F (ENNReal.ofReal 4) (volume.restrict (Metric.ball 0 1))).toReal *
            (1 : ℝ) ^ ((3 : ℝ) - 2 + 2 * α)) : False := by
  obtain ⟨w₁, F₁, hF₁_mem, hI_pos, hsol₁⟩ := unitBall_div_witness B hB
  let I_w : ℝ := ∫ x in Metric.ball 0 1,
    ‖TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume B 2) x‖ ^ 2
  let N_F : ℝ := (eLpNorm F₁ (ENNReal.ofReal 4) (volume.restrict (Metric.ball 0 1))).toReal
  let t : ℝ := (C * N_F + 1) / I_w
  have ht_pos : 0 < t := div_pos (by positivity) hI_pos
  have hsol_t (v : TauCeti.W1p0 volume B 2) :
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        ((t • w₁ : TauCeti.W1p0 volume B 2) : TauCeti.W1p volume B 2)
        (v : TauCeti.W1p volume B 2) = -∫ x in Metric.ball 0 1,
          ⟪t • F₁ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume B 2) x⟫_ℝ := by
    change TauCeti.PDE.energyFormH1 _ 0 0 (t • (w₁ : TauCeti.W1p volume B 2)) _ = _
    rw [TauCeti.PDE.energyFormH1_smul_left, hsol₁ v, mul_neg, ← integral_const_mul]
    exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun _ ↦ by
      simp [inner_smul_left]))
  have hbd_t := hbound (t • w₁) (fun x ↦ t • F₁ x) (hF₁_mem.const_smul t) hsol_t
  have hgrad_smul : TauCeti.W1p.gradient (t • (w₁ : TauCeti.W1p volume B 2)) =
      t • TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume B 2) := by
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  have hnorm_t : ‖TauCeti.W1p.gradient (t • (w₁ : TauCeti.W1p volume B 2))‖ ^ 2 =
      t ^ 2 * ‖TauCeti.W1p.gradient (w₁ : TauCeti.W1p volume B 2)‖ ^ 2 := by
    rw [hgrad_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hlhs_t : ∫ x in Metric.ball 0 1,
      ‖TauCeti.W1p.gradient ((t • w₁ : TauCeti.W1p0 volume B 2) :
        TauCeti.W1p volume B 2) x‖ ^ 2 = t ^ 2 * I_w := by
    have hsm : ((t • w₁ : TauCeti.W1p0 volume B 2) : TauCeti.W1p volume B 2) =
        t • (w₁ : TauCeti.W1p volume B 2) := rfl
    have hB_ae : (B : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[volume] Metric.ball 0 1 := by rw [hB]
    rw [hsm, ← setIntegral_congr_set hB_ae,
      TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, hnorm_t,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      setIntegral_congr_set hB_ae]
  have hrhs_t : (eLpNorm (fun x ↦ t • F₁ x) (ENNReal.ofReal 4)
      (volume.restrict (Metric.ball 0 1))).toReal = t * N_F := by
    rw [show (fun x ↦ t • F₁ x) = t • F₁ from rfl, eLpNorm_const_smul, ENNReal.toReal_mul,
      Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg t), abs_of_pos ht_pos]
  rw [hlhs_t, hrhs_t, Real.one_rpow, mul_one] at hbd_t
  have heq_t : t ^ 2 * I_w = t * (C * N_F + 1) := by dsimp only [t]; field_simp [hI_pos.ne']
  linarith only [hbd_t, heq_t, mul_lt_mul_of_pos_left (lt_add_one (C * N_F)) ht_pos,
    show C * (t * N_F) = t * (C * N_F) by ring]

/-- **Counterexample to the un-squared divergence-form a priori estimate**: on the unit ball
$B(0, 1) \subseteq \mathbb{R}^3$ with $A = I$ and $q = 4 > 3$, the family
$w_\lambda(x) = \lambda (1 - |x|^2) \in H_0^1(B(0, 1))$ solves $-\Delta w_\lambda = \nabla \cdot
F_\lambda$ for $F_\lambda(x) = 2\lambda x$, whose $H^1$ energy scales as $\lambda^2$ while
$\|F_\lambda\|_{L^4}$ scales as $\lambda$. -/
theorem errata_campanato_div_counterexample :
    ¬ ∃ (α C : ℝ), 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (w : TauCeti.W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Metric.isOpen_ball⟩ 2)
        (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        MemLp F (ENNReal.ofReal 4) (volume.restrict (Metric.ball 0 1)) →
        (∀ v : TauCeti.W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
            Metric.isOpen_ball⟩ 2,
          TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
            (w : TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
              Metric.isOpen_ball⟩ 2)
            (v : TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
              Metric.isOpen_ball⟩ 2) =
            -∫ x in Metric.ball 0 1, ⟪F x, TauCeti.W1p.gradient
              (v : TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
                Metric.isOpen_ball⟩ 2) x⟫_ℝ) →
        ∫ x in Metric.ball 0 1, ‖TauCeti.W1p.gradient
            (w : TauCeti.W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
              Metric.isOpen_ball⟩ 2) x‖ ^ 2 ≤
          C * (eLpNorm F (ENNReal.ofReal 4) (volume.restrict (Metric.ball 0 1))).toReal *
            (1 : ℝ) ^ ((3 : ℝ) - 2 + 2 * α) := by
  rintro ⟨α, C, _, _, hC, hbound⟩
  exact errata_campanato_div_counterexample_on ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ rfl hC hbound

/-- **Repaired Campanato-type a priori estimate for forcing in divergence form**: for `d > 1`,
`q > d`, `α = 1 - d / q ∈ (0, 1)`, and any `w ∈ H_0¹(B(x₀, R))` solving `-∇ · (A ∇w) = ∇ · F`,
`∫_{B(x₀, R)} ‖∇w‖² ≤ C ‖F‖_{L^q(B(x₀, R))}^2 R^{d - 2 + 2α}`. -/
theorem campanato_div_apriori_estimate {d : ℕ} (hd : 1 < d) {q : ℝ} (hq : (d : ℝ) < q)
    {θ : ℝ} (Λ : ℝ) (hθ : 0 < θ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin d))}
        {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
        (w : TauCeti.W1p0 volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2)
        (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsUniformlyElliptic (Omega : Set _) A θ Λ →
        AEStronglyMeasurable A (volume.restrict (Metric.ball x₀ R)) →
        Metric.ball x₀ R ⊆ (Omega : Set _) → 0 < R →
        MemLp F (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ R)) →
        (∀ v : TauCeti.W1p0 volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2,
          TauCeti.PDE.energyFormH1 A 0 0
            (w : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2)
            (v : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) =
            -∫ x in Metric.ball x₀ R, ⟪F x, TauCeti.W1p.gradient
              (v : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) x⟫_ℝ) →
        ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient
            (w : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) x‖ ^ 2 ≤
          C * (eLpNorm F (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ R))).toReal ^ 2 *
            R ^ ((d : ℝ) - 2 + 2 * α) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hq_pos : 0 < q := hd_pos.trans hq
  have h2_le_q : (2 : ℝ) ≤ q := (by exact_mod_cast hd : (2 : ℝ) ≤ d).trans hq.le
  let α : ℝ := 1 - (d : ℝ) / q
  let vol0 : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hvol0 : 0 < vol0 :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  let C : ℝ := vol0 ^ (1 - 2 / q) / θ ^ 2
  refine ⟨α, sub_pos.2 ((div_lt_one hq_pos).2 hq), sub_lt_self _ (div_pos hd_pos hq_pos),
    C, div_pos (Real.rpow_pos_of_pos hvol0 _) (pow_pos hθ 2),
    fun {Omega A x₀ R} w F hA hA_meas hball hR hFq hsol ↦ ?_⟩
  have : NeZero d := ⟨by omega⟩
  have hAB : TauCeti.PDE.UniformlyEllipticOn
      ((⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ : Opens _) : Set _) A θ Λ :=
    (hA.mono_set hball).toUniformlyEllipticOn ⟨x₀, Metric.mem_ball_self hR⟩
  have hel := Measure.eLpNorm_ball_le_mul_rpow volume (f := F) (p₀ := 2) (p := q)
    (x₀ := x₀) (R := R) two_pos h2_le_q hFq.aestronglyMeasurable
  rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num, finrank_euclideanSpace_fin] at hel
  have hF2 : MemLp F 2 (volume.restrict (Metric.ball x₀ R)) := by
    rw [memLp_iff]
    exact hel.trans_lt (ENNReal.mul_lt_top hFq.eLpNorm_lt_top ENNReal.ofReal_lt_top)
  let w' : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2 := w
  let N_2 : ℝ := (eLpNorm F 2 (volume.restrict (Metric.ball x₀ R))).toReal
  let N_q : ℝ := (eLpNorm F (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ R))).toReal
  let G : ℝ := √(∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w' x‖ ^ 2)
  have hGsq : ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w' x‖ ^ 2 = G ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have he2_real : N_2 ≤ N_q * (R ^ d * vol0) ^ (1 / 2 - 1 / q) := by
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hFq.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top) hel
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr
  have hcoer : θ * G ^ 2 ≤ TauCeti.PDE.energyFormH1 A 0 0 w' w' := by
    have hmc := hAB.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift
      (b := 0) (c := 0) (gamma := 0) hA_meas aestronglyMeasurable_const
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) w'
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hmc
    change θ * ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient w' x‖ ^ 2 ≤ _ at hmc
    rwa [hGsq] at hmc
  have hrhs_le : TauCeti.PDE.energyFormH1 A 0 0 w' w' ≤ N_2 * G := by
    have hsolw := hsol w; dsimp only [w']; rw [hsolw]
    have heq : ∫ x in Metric.ball x₀ R, ⟪F x, TauCeti.W1p.gradient w' x⟫_ℝ =
        ∫ x in Metric.ball x₀ R, ⟪hF2.toLp F x, TauCeti.W1p.gradient w' x⟫_ℝ :=
      integral_congr_ae (hF2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hin : -∫ x in Metric.ball x₀ R, ⟪F x, TauCeti.W1p.gradient w' x⟫_ℝ ≤
        |⟪hF2.toLp F, TauCeti.W1p.gradient w'⟫_ℝ| := by
      rw [heq, ← L2.inner_def]; exact neg_le_abs _
    refine hin.trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
    rw [Lp.norm_toLp, ← Real.sqrt_sq (norm_nonneg (TauCeti.W1p.gradient _)),
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]; rfl
  have hlin_G : θ * G ≤ N_2 := by
    have h1 := hcoer.trans hrhs_le
    rcases (Real.sqrt_nonneg _).eq_or_lt with h0 | hpos
    · rw [show G = 0 from h0.symm, mul_zero]; exact ENNReal.toReal_nonneg
    · rw [sq, ← mul_assoc] at h1; exact le_of_mul_le_mul_right h1 hpos
  have hsq_G : G ^ 2 ≤ N_2 ^ 2 / θ ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((le_div_iff₀ hθ).2 (by rw [mul_comm]; exact hlin_G)) 2
  rw [show ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume
      ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) x‖ ^ 2 = G ^ 2 from hGsq]
  refine hsq_G.trans ?_
  calc N_2 ^ 2 / θ ^ 2 ≤ (N_q * (R ^ d * vol0) ^ (1 / 2 - 1 / q)) ^ 2 / θ ^ 2 := by gcongr
    _ = C * N_q ^ 2 * R ^ ((d : ℝ) - 2 + 2 * α) := by
        have hpow_v : ((R ^ d * vol0) ^ (1 / 2 - 1 / q)) ^ 2 =
            vol0 ^ (1 - 2 / q) * R ^ ((d : ℝ) - 2 + 2 * α) := by
          rw [← Real.rpow_natCast ((R ^ d * vol0) ^ _) 2, ← Real.rpow_mul (by positivity),
            Nat.cast_ofNat, show (1 / 2 - 1 / q) * 2 = 1 - 2 / q by ring,
            Real.mul_rpow (by positivity) hvol0.le, ← Real.rpow_natCast R d,
            ← Real.rpow_mul hR.le,
            show (d : ℝ) * (1 - 2 / q) = (d : ℝ) - 2 + 2 * (1 - (d : ℝ) / q) by ring, mul_comm]
        rw [mul_pow, hpow_v]; dsimp only [C]; ring

/-- Integral $L^q$-norm form of `campanato_div_apriori_estimate`, matching
$\left(\int_{B(x_0, R)} |F|^q\right)^{2/q} R^{d - 2 + 2\alpha}$. -/
theorem campanato_div_apriori_estimate_integral {d : ℕ} (hd : 1 < d) {q : ℝ} (hq : (d : ℝ) < q)
    {θ : ℝ} (Λ : ℝ) (hθ : 0 < θ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin d))}
        {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
        {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
        (w : TauCeti.W1p0 volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2)
        (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsUniformlyElliptic (Omega : Set _) A θ Λ →
        AEStronglyMeasurable A (volume.restrict (Metric.ball x₀ R)) →
        Metric.ball x₀ R ⊆ (Omega : Set _) → 0 < R →
        MemLp F (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ R)) →
        (∀ v : TauCeti.W1p0 volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2,
          TauCeti.PDE.energyFormH1 A 0 0
            (w : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2)
            (v : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) =
            -∫ x in Metric.ball x₀ R, ⟪F x, TauCeti.W1p.gradient
              (v : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) x⟫_ℝ) →
        ∫ x in Metric.ball x₀ R, ‖TauCeti.W1p.gradient
            (w : TauCeti.W1p volume ⟨Metric.ball x₀ R, Metric.isOpen_ball⟩ 2) x‖ ^ 2 ≤
          C * (∫ x in Metric.ball x₀ R, ‖F x‖ ^ q) ^ (2 / q) *
            R ^ ((d : ℝ) - 2 + 2 * α) := by
  obtain ⟨α, hα0, hα1, C, hC, hmain⟩ := campanato_div_apriori_estimate hd hq Λ hθ
  refine ⟨α, hα0, hα1, C, hC, fun {Omega A x₀ R} w F hA hA_meas hball hR hFq hsol ↦ ?_⟩
  have hq0 : 0 < q := (by positivity : (0 : ℝ) < d).trans hq
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hq_int : IntegrableOn (fun x ↦ ‖F x‖ ^ q) (Metric.ball x₀ R) volume := by
    simpa only [IntegrableOn, ENNReal.toReal_ofReal hq0.le] using
      hFq.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  have hnorm_eq : (eLpNorm F (ENNReal.ofReal q) (volume.restrict (Metric.ball x₀ R))).toReal ^ 2 =
      (∫ x in Metric.ball x₀ R, ‖F x‖ ^ q) ^ (2 / q) := by
    have hlin : (∫⁻ x in Metric.ball x₀ R, ‖F x‖ₑ ^ q) =
        ENNReal.ofReal (∫ x in Metric.ball x₀ R, ‖F x‖ ^ q) := by
      simp_rw [fun x ↦ show ‖F x‖ₑ ^ q = ENNReal.ofReal (‖F x‖ ^ q) by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]]
      exact (ofReal_integral_eq_lintegral_ofReal hq_int
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)).symm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hFq.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow, hlin,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_natCast (_ ^ (1 / q)),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      Nat.cast_ofNat]
    congr 1; ring
  rw [← hnorm_eq]; exact hmain w F hA hA_meas hball hR hFq hsol

/-! ### 3. Inhomogeneous Decay Iteration and Global $\mathring{H}^1$ Estimate -/

/-- **Inhomogeneous De Giorgi iteration lemma**: if a nonnegative nondecreasing function `φ` on
`(0, R₀]` satisfies `φ ρ ≤ A (ρ / r)^γ φ r + B r^β` for `0 < ρ ≤ r ≤ R₀` with `β < γ` and
`δ < γ`, then `φ ρ ≤ C ((ρ / r)^δ φ r + B ρ^β)` with `C = C(A, β, γ, δ) > 0`. -/
theorem technical_lemma_inhom_DG {A β γ δ : ℝ} (hA : 0 ≤ A) (hβγ : β < γ) (hδγ : δ < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℝ → ℝ} {R₀ B : ℝ}, 0 ≤ B →
      MonotoneOn φ (Set.Ioc 0 R₀) → (∀ r ∈ Set.Ioc 0 R₀, 0 ≤ φ r) →
      (∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R₀ → φ ρ ≤ A * (ρ / r) ^ γ * φ r + B * r ^ β) →
      ∀ ρ r, 0 < ρ → ρ ≤ r → r ≤ R₀ → φ ρ ≤ C * ((ρ / r) ^ δ * φ r + B * ρ ^ β) := by
  obtain ⟨ε₀, C, hε₀, hC, hiter⟩ :=
    TauCeti.exists_le_mul_div_rpow_mul_add_mul_rpow_of_le_mul_add hA hβγ hδγ
  refine ⟨C, hC, fun {φ R₀ B} hB hmono hnonneg hstep ρ r hρ hρr hrR ↦ ?_⟩
  exact hiter hB hε₀.le hmono hnonneg (fun ρ' r' h1 h2 h3 ↦ by
    simpa only [add_zero] using hstep ρ' r' h1 h2 h3) ρ r hρ hρr hrR

/-- **Sharp $\mathring{H}^1$ estimate for uniformly elliptic operators on $\mathbb{T}^3$**:
if `u : ZeroMeanH1Dot` solves `-∇ · (A ∇u) = ∇ · F` weakly on $\mathbb{T}^3$, then
`‖u‖ ≤ (1 / θ) √(∫ ‖F‖²)`. -/
theorem std_H_1_est_unif_ell_op_sharp {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ}
    (hA : IsUniformlyElliptic Set.univ A θ Λ) (hA_meas : AEStronglyMeasurable A torusMeasure)
    {F : T3 → EuclideanSpace ℝ (Fin 3)} (hF : MemLp F 2 torusMeasure)
    {u : ZeroMeanH1Dot}
    (hu : ∀ φ : ZeroMeanH1Dot,
      ∫ x : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) (gradH1 u.toH1 x), gradH1 φ.toH1 x⟫_ℝ
        ∂torusMeasure =
        -∫ x : T3, ⟪F x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) :
    ‖u‖ ≤ (1 / θ) * √(∫ x : T3, ‖F x‖ ^ 2 ∂torusMeasure) := by
  have hθ : 0 < θ := hA.pos_theta
  have hgrad_mem : MemLp (gradH1 u.toH1) 2 torusMeasure := memLp_gradH1_torus_dg u.toH1
  have hAud_int : Integrable (fun x : T3 ↦
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) (gradH1 u.toH1 x), gradH1 u.toH1 x⟫_ℝ)
      torusMeasure := by
    refine (hgrad_mem.norm.integrable_sq.const_mul Λ).mono'
      ((memLp_matrixCLM_gradH1_dg hA hA_meas u.toH1).aestronglyMeasurable.inner
        (aestronglyMeasurable_gradH1 u.toH1)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, real_inner_comm, inner_toEuclideanCLM_dg]
    exact (hA.upper_bound x _ _).trans_eq (by rw [mul_assoc, ← sq])
  have hcoer : θ * ‖u‖ ^ 2 ≤ ∫ x : T3,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) (gradH1 u.toH1 x), gradH1 u.toH1 x⟫_ℝ
        ∂torusMeasure := by
    rw [ZeroMeanH1Dot.norm_sq_eq_integral, ← integral_const_mul]
    refine integral_mono (hgrad_mem.norm.integrable_sq.const_mul θ) hAud_int fun x ↦ ?_
    rw [real_inner_comm, inner_toEuclideanCLM_dg]
    exact hA.lower_bound (Set.mem_univ x) (gradH1 u.toH1 x)
  have hcs_int : -∫ x : T3, ⟪F x, gradH1 u.toH1 x⟫_ℝ ∂torusMeasure ≤
      √(∫ x : T3, ‖F x‖ ^ 2 ∂torusMeasure) * ‖u‖ := by
    have hin : -∫ x : T3, ⟪F x, gradH1 u.toH1 x⟫_ℝ ∂torusMeasure ≤
        |⟪hF.toLp F, hgrad_mem.toLp (gradH1 u.toH1)⟫_ℝ| := by
      have heq : ∫ x : T3, ⟪F x, gradH1 u.toH1 x⟫_ℝ ∂torusMeasure =
          ∫ x : T3, ⟪hF.toLp F x, hgrad_mem.toLp (gradH1 u.toH1) x⟫_ℝ ∂torusMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [hF.coeFn_toLp, hgrad_mem.coeFn_toLp] with x h1 h2
        rw [h1, h2]
      rw [heq, ← L2.inner_def]
      exact neg_le_abs _
    refine hin.trans ((abs_real_inner_le_norm _ _).trans_eq ?_)
    rw [← Real.sqrt_sq (norm_nonneg (hF.toLp F)), hF.norm_toLp_sq,
      ← Real.sqrt_sq (norm_nonneg (hgrad_mem.toLp (gradH1 u.toH1))), hgrad_mem.norm_toLp_sq,
      ← ZeroMeanH1Dot.norm_sq_eq_integral, Real.sqrt_sq (norm_nonneg u)]
  have hquad : θ * ‖u‖ ^ 2 ≤ √(∫ x : T3, ‖F x‖ ^ 2 ∂torusMeasure) * ‖u‖ :=
    hcoer.trans ((hu u).symm ▸ hcs_int)
  have hlin : θ * ‖u‖ ≤ √(∫ x : T3, ‖F x‖ ^ 2 ∂torusMeasure) := by
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact Real.sqrt_nonneg _
    · rw [sq, ← mul_assoc] at hquad; exact le_of_mul_le_mul_right hquad hpos
  rw [one_div_mul_eq_div]
  exact (le_div_iff₀ hθ).2 (by rw [mul_comm]; exact hlin)

/-- **Standard $\mathring{H}^1$ estimate for uniformly elliptic operators on $\mathbb{T}^3$**:
if `u : ZeroMeanH1Dot` solves `-∇ · (A ∇u) = ∇ · F` weakly on $\mathbb{T}^3$, then
`‖u‖ ≤ (2 / θ) √(∫ ‖F‖²)`. -/
theorem std_H_1_est_unif_ell_op {A : T3 → Matrix (Fin 3) (Fin 3) ℝ} {θ Λ : ℝ}
    (hA : IsUniformlyElliptic Set.univ A θ Λ) (hA_meas : AEStronglyMeasurable A torusMeasure)
    {F : T3 → EuclideanSpace ℝ (Fin 3)} (hF : MemLp F 2 torusMeasure)
    {u : ZeroMeanH1Dot}
    (hu : ∀ φ : ZeroMeanH1Dot,
      ∫ x : T3, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) (gradH1 u.toH1 x), gradH1 φ.toH1 x⟫_ℝ
        ∂torusMeasure =
        -∫ x : T3, ⟪F x, gradH1 φ.toH1 x⟫_ℝ ∂torusMeasure) :
    ‖u‖ ≤ (2 / θ) * √(∫ x : T3, ‖F x‖ ^ 2 ∂torusMeasure) :=
  (std_H_1_est_unif_ell_op_sharp hA hA_meas hF hu).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right one_le_two hA.pos_theta.le) (Real.sqrt_nonneg _))

end Papers.arxiv_2301_07611
