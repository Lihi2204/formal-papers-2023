module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.PseudofunctionsSingularSupport1D
public import TauCeti.Analysis.Distribution.LinearEquiv
public import TauCeti.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.Distribution.TensorProduct
public import TauCeti.Analysis.Distribution.TestFunction.Translation

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Constancy.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Stationary Lifts, 1D Wave Operator, and Lorentz Pullbacks

1+1D spacetime distribution infrastructure for Section 4 of Heiko Gimperlein and Michael
Oberguggenberger, *"Solutions to semilinear wave equations of very low regularity"*
(`arXiv:2302.13772`), upstream of `AnomalousWavePropagation1D`: stationary lifts `stationaryLift1D`,
wave operator `waveOp1D = ∂_t^2 - ∂_x^2`, `H^s_loc` and singular-support invariance, and Lorentz
pullbacks `lorentzBoost1D` (`det L = +1`) / `lorentzExchangeBoost1D` (`det L' = -1`) correcting
the `Section 4` (line 370) pullback signs.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section AnomalousWave1D

/-- Euclidean 1+1D spacetime `(x, t) ∈ WithLp 2 (ℝ × ℝ)`. -/
abbrev Spacetime1D := WithLp 2 (ℝ × ℝ)

/-- Spatial basis vector `(1, 0)` in `Spacetime1D`. -/
def spaceUnit1D : Spacetime1D := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))

/-- Time basis vector `(0, 1)` in `Spacetime1D`. -/
def timeUnit1D : Spacetime1D := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))

/-- Constant distribution `1` on `ℝ`. -/
def constOneDistr1D : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.ofFun (⊤ : Opens ℝ) (fun _ : ℝ ↦ (1 : ℂ)) volume ⊤

theorem constOneDistr1D_def :
    constOneDistr1D = Distribution.ofFun (⊤ : Opens ℝ) (fun _ : ℝ ↦ (1 : ℂ)) volume ⊤ :=
  rfl

/-- The derivative of the constant distribution `1` on `ℝ` is zero. -/
theorem lineDerivOp_constOneDistr1D (w : ℝ) : ∂_{w} constOneDistr1D = 0 :=
  Distribution.lineDerivOp_ofFun_const volume (1 : ℂ) w

/-- Transporting a distribution along a continuous linear equivalence intertwines directional
derivatives: `∂_{v} (e_* T) = e_* (∂_{e v} T)`. -/
theorem lineDerivOp_transportCLM {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E' ≃L[ℝ] E)
    (T : 𝓓'((⊤ : Opens E), ℂ)) (v : E') :
    ∂_{v} (Distribution.transportCLM (Ω' := (⊤ : Opens E')) (V := (⊤ : Opens E)) e
      (mapsTo_univ _ _) T) =
      Distribution.transportCLM (Ω' := (⊤ : Opens E')) (V := (⊤ : Opens E)) e
        (mapsTo_univ _ _) (∂_{e v} T) := by
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, Distribution.transportCLM_apply,
    Distribution.transportCLM_apply, Distribution.lineDerivOp_apply_apply, map_neg]
  congr 2; ext y
  rw [TestFunction.lineDerivOp_apply_eq_fderiv]
  have hfn : (⇑(e.transportTestFunction (V := (⊤ : Opens E')) (Ω := (⊤ : Opens E))
      (fun _ _ ↦ trivial) φ) : E → ℝ) = (φ : E' → ℝ) ∘ (e.symm : E → E') := by
    ext z; exact ContinuousLinearEquiv.transportTestFunction_apply _ _ _ _
  rw [hfn, fderiv_comp y (φ.contDiff.differentiable (by simp) (e.symm y))
    e.symm.differentiableAt, ContinuousLinearEquiv.transportTestFunction_apply,
    TestFunction.lineDerivOp_apply_eq_fderiv]
  simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

/-- Pulling back a distribution along a continuous linear automorphism intertwines directional
derivatives: `∂_{v} (e^* T) = e^* (∂_{e v} T)`. -/
theorem lineDerivOp_compCLMOfContinuousLinearEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E ≃L[ℝ] E) (T : 𝓓'((⊤ : Opens E), ℂ)) (v : E) :
    ∂_{v} (Distribution.compCLMOfContinuousLinearEquiv (V := (⊤ : Opens E))
      (Ω := (⊤ : Opens E)) e (mapsTo_univ _ _) T) =
      Distribution.compCLMOfContinuousLinearEquiv (V := (⊤ : Opens E))
        (Ω := (⊤ : Opens E)) e (mapsTo_univ _ _) (∂_{e v} T) := by
  rw [Distribution.compCLMOfContinuousLinearEquiv_eq_smul_transportCLM e (mapsTo_univ _ _),
    smul_apply, smul_apply]
  ext φ
  simp only [smul_apply, Distribution.lineDerivOp_apply_apply]
  rw [← Distribution.lineDerivOp_apply_apply, lineDerivOp_transportCLM]

/-- Stationary lift of a spatial tempered distribution `u₀ : 𝓢'(ℝ, ℂ)` to a time-independent
spacetime distribution `u(x, t) ≡ u₀(x)` in `𝓓'((⊤ : Opens Spacetime1D), ℂ)`. -/
def stationaryLift1D (u₀ : 𝓢'(ℝ, ℂ)) : 𝓓'((⊤ : Opens Spacetime1D), ℂ) :=
  Distribution.transportCLM (Ω' := (⊤ : Opens Spacetime1D)) (V := (⊤ : Opens (ℝ × ℝ)))
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) (mapsTo_univ _ _)
    (Distribution.tensorProduct (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
      constOneDistr1D (by simp))

/-- Spatial directional derivative commutes with `stationaryLift1D`:
`∂_{(1, 0)} (stationaryLift1D u₀) = stationaryLift1D (∂_{1} u₀)`. -/
theorem lineDerivOp_space_stationaryLift1D (u₀ : 𝓢'(ℝ, ℂ)) :
    ∂_{spaceUnit1D} (stationaryLift1D u₀) = stationaryLift1D (∂_{(1 : ℝ)} u₀) := by
  unfold stationaryLift1D
  rw [lineDerivOp_transportCLM]
  have he : WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ spaceUnit1D = ((1 : ℝ), (0 : ℝ)) := rfl
  have htz : Distribution.tensorProduct (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
      (0 : 𝓓'((⊤ : Opens ℝ), ℂ))
      (by simp : (⊤ : Opens (ℝ × ℝ)).carrier ⊆ (⊤ : Opens ℝ).carrier ×ˢ (⊤ : Opens ℝ).carrier) =
        0 := by
    simpa using Distribution.tensorProduct_smul
      (S := TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
      (T := (0 : 𝓓'((⊤ : Opens ℝ), ℂ)))
      (hV := (by simp : (⊤ : Opens (ℝ × ℝ)).carrier ⊆
        (⊤ : Opens ℝ).carrier ×ˢ (⊤ : Opens ℝ).carrier)) (0 : ℂ)
  rw [he, Distribution.lineDerivOp_tensorProduct, lineDerivOp_constOneDistr1D, htz, add_zero,
    ← TemperedDistribution.toDistribution_lineDerivOp]

/-- Time directional derivative annihilates `stationaryLift1D`:
`∂_{(0, 1)} (stationaryLift1D u₀) = 0`. -/
theorem lineDerivOp_time_stationaryLift1D (u₀ : 𝓢'(ℝ, ℂ)) :
    ∂_{timeUnit1D} (stationaryLift1D u₀) = 0 := by
  unfold stationaryLift1D
  rw [lineDerivOp_transportCLM]
  have he : WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ timeUnit1D = ((0 : ℝ), (1 : ℝ)) := rfl
  have hV : (⊤ : Opens (ℝ × ℝ)).carrier ⊆ (⊤ : Opens ℝ).carrier ×ˢ (⊤ : Opens ℝ).carrier := by simp
  have htz : Distribution.tensorProduct (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
      (0 : 𝓓'((⊤ : Opens ℝ), ℂ)) hV = 0 := by
    simpa using Distribution.tensorProduct_smul
      (S := TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
      (T := (0 : 𝓓'((⊤ : Opens ℝ), ℂ))) (hV := hV) (0 : ℂ)
  have hzt : Distribution.tensorProduct
      (∂_{(0 : ℝ)} (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)) constOneDistr1D hV =
        0 := by
    have hz0 : ∂_{(0 : ℝ)} (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀) = 0 := by
      ext φ; rw [Distribution.lineDerivOp_apply_apply]; simp
    rw [hz0]
    simpa using Distribution.smul_tensorProduct (S := (0 : 𝓓'((⊤ : Opens ℝ), ℂ)))
      (T := constOneDistr1D) (hV := hV) (0 : ℂ)
  rw [he, Distribution.lineDerivOp_tensorProduct, lineDerivOp_constOneDistr1D, htz, hzt, add_zero,
    map_zero]

/-- The 1+1D distributional wave operator `□ = ∂_t^2 - ∂_x^2` on
`𝓓'((⊤ : Opens Spacetime1D), ℂ)`. -/
def waveOp1D : 𝓓'((⊤ : Opens Spacetime1D), ℂ) →ₗ[ℝ] 𝓓'((⊤ : Opens Spacetime1D), ℂ) where
  toFun U := ∂_{timeUnit1D} (∂_{timeUnit1D} U) - ∂_{spaceUnit1D} (∂_{spaceUnit1D} U)
  map_add' U V := by
    ext φ
    simp only [add_apply, sub_apply, Distribution.lineDerivOp_apply_apply, map_neg]
    ring
  map_smul' r U := by
    ext φ
    simp only [smul_apply, sub_apply, Distribution.lineDerivOp_apply_apply, map_neg,
      RingHom.id_apply, Complex.real_smul]
    ring

/-- Pointwise evaluation of `waveOp1D`. -/
theorem waveOp1D_apply (U : 𝓓'((⊤ : Opens Spacetime1D), ℂ)) :
    waveOp1D U = ∂_{timeUnit1D} (∂_{timeUnit1D} U) - ∂_{spaceUnit1D} (∂_{spaceUnit1D} U) :=
  rfl

/-- Pullback of a global distribution along a continuous linear automorphism. -/
abbrev globalPullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (U : 𝓓'((⊤ : Opens E), ℂ)) : 𝓓'((⊤ : Opens E), ℂ) :=
  Distribution.compCLMOfContinuousLinearEquiv (V := (⊤ : Opens E)) (Ω := (⊤ : Opens E))
    e (mapsTo_univ _ _) U

theorem globalPullback_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) (U : 𝓓'((⊤ : Opens E), ℂ)) :
    globalPullback e U =
      Distribution.compCLMOfContinuousLinearEquiv (V := (⊤ : Opens E)) (Ω := (⊤ : Opens E))
        e (mapsTo_univ _ _) U :=
  rfl

/-- On a stationary lift `u(x, t) ≡ u₀(x)`, `□ u = - stationaryLift1D (∂_x^2 u₀)`. -/
theorem waveOp1D_stationaryLift1D (u₀ : 𝓢'(ℝ, ℂ)) :
    waveOp1D (stationaryLift1D u₀) = -stationaryLift1D (∂_{(1 : ℝ)} (∂_{(1 : ℝ)} u₀)) := by
  have hzero : ∂_{timeUnit1D} (0 : 𝓓'((⊤ : Opens Spacetime1D), ℂ)) = 0 := by
    ext φ; rw [Distribution.lineDerivOp_apply_apply]; simp
  rw [waveOp1D_apply, lineDerivOp_time_stationaryLift1D, hzero,
    lineDerivOp_space_stationaryLift1D, lineDerivOp_space_stationaryLift1D, zero_sub]

/-- Stationary wave equation (`Section 4`, Equation `\eqref{eq:NLW1D}`, lines 324–326):
For any integer `p ≥ 2` and `λ = 2 / (1 - p)`, `u(x, t) ≡ (x + i0)^λ` satisfies
`∂_t^2 u - ∂_x^2 u = -λ(λ - 1) u^p` in the sense of distributions and Fourier products. -/
theorem stationaryLift1D_xPlusI0_solves_NLW1D {p : ℕ} (hp : 2 ≤ p) :
    let lam : ℝ := 2 / (1 - (p : ℝ))
    waveOp1D (stationaryLift1D (xPlusI0Tempered lam)) =
      (-(lam * (lam - 1) : ℝ) : ℂ) • stationaryLift1D (xPlusI0FourierPow lam p) := by
  intro lam
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1p : (1 : ℝ) - (p : ℝ) ≠ 0 := by linarith
  have hlam : lam < 0 := by
    dsimp [lam]
    exact div_neg_of_pos_of_neg zero_lt_two (by linarith)
  have hexp : lam - 2 = (p : ℝ) * lam := by
    dsimp [lam]
    field_simp [h1p]
    ring
  have hpow : xPlusI0FourierPow lam p = xPlusI0Tempered ((p : ℝ) * lam) :=
    ((rem_xplusi0 hlam).2 p (by omega)).1
  rw [waveOp1D_stationaryLift1D, iteratedLineDerivOp_two_xPlusI0Tempered hlam, hexp, ← hpow]
  unfold stationaryLift1D
  rw [map_smul, Distribution.smul_tensorProduct]
  ext φ
  simp only [neg_apply, smul_apply, Distribution.transportCLM_apply, smul_eq_mul]
  push_cast
  ring

/-- Euclidean norm bound on `WithLp 2 (ℝ × ℝ)`. -/
private lemma norm_toLp_prod_le (x y : ℝ) :
    ‖(WithLp.toLp 2 (x, y) : Spacetime1D)‖ ≤ ‖x‖ + ‖y‖ := by
  have hsq : ‖(WithLp.toLp 2 (x, y) : Spacetime1D)‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2
    nlinarith [norm_nonneg x, norm_nonneg y]
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, y) : Spacetime1D), norm_nonneg x, norm_nonneg y]

private lemma mem_closedBall_coords_of_norm_le {p : Spacetime1D} {R : ℝ} (hp : ‖p‖ ≤ R)
    (hR : 0 ≤ R) :
    p.ofLp.1 ∈ Metric.closedBall (0 : ℝ) R ∧ p.ofLp.2 ∈ Metric.closedBall (0 : ℝ) R := by
  have hsq : p.ofLp.1 ^ 2 + p.ofLp.2 ^ 2 = ‖p‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using (WithLp.prod_norm_sq_eq_of_L2 p).symm
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.ofLp.2, norm_nonneg p]) hR,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.ofLp.1, norm_nonneg p]) hR⟩

/-- Singular support of the stationary lift `u(x, t) ≡ (x + i0)^λ` (`Section 4`,
Proposition `\ref{prop:NLW1D}`, line 327): for `λ < 0`,
`\mathrm{sing\,supp}(u) = \{(0, t) : t \in \mathbb{R}\}`. -/
theorem singularSupport_stationaryLift1D_xPlusI0 {lam : ℝ} (hlam : lam < 0) :
    (stationaryLift1D (xPlusI0Tempered lam)).singularSupport =
      {q : Spacetime1D | q.ofLp.1 = 0} := by
  ext q
  simp only [Distribution.mem_singularSupport_iff, Opens.mem_top, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hnot_smooth
    by_contra hq1
    apply hnot_smooth
    refine ⟨{p : Spacetime1D | p.ofLp.1 ≠ 0}, isOpen_ne.preimage
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.fst), hq1,
      fun p : Spacetime1D ↦ xPlusI0Fun (lam : ℂ) p.ofLp.1, ?_, fun φ hφ0 ↦ ?_⟩
    · exact (contDiffOn_xPlusI0Fun_ne_zero lam).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff.fst.contDiffOn
        fun _ hp ↦ hp
    · unfold stationaryLift1D
      rw [Distribution.transportCLM_apply, Distribution.tensorProduct_apply (D := ℝ)]
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
      let ψ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) := e.transportTestFunction (mapsTo_univ _ _) φ
      have hψ_sub : tsupport ψ ⊆ {z : ℝ × ℝ | z.1 ≠ 0} := fun z hz ↦ by
        have hcoe : (ψ : ℝ × ℝ → ℝ) = φ ∘ e.symm := by ext w; simp [ψ]
        rw [hcoe] at hz
        exact hφ0 (tsupport_comp_subset_preimage φ e.symm.continuous hz)
      have hV : (⊤ : Opens (ℝ × ℝ)).carrier ⊆ (⊤ : Opens ℝ).carrier ×ˢ (⊤ : Opens ℝ).carrier := by
        simp
      have hpart : ∀ x : ℝ, constOneDistr1D.partialPairing hV ψ x =
          ((∫ t : ℝ, ψ (x, t) : ℝ) : ℂ) := fun x ↦ by
        rw [Distribution.partialPairing_apply, constOneDistr1D, Distribution.ofFun_apply
          (locallyIntegrableOn_const (1 : ℂ))]
        simp [Complex.real_smul, TestFunction.sliceRight_apply, integral_complex_ofReal]
      have hpart_supp : tsupport (constOneDistr1D.partialPairing hV ψ) ⊆
          {x : ℝ | x ≠ 0} :=
        (Distribution.tsupport_partialPairing_subset constOneDistr1D ψ).trans
          (by rintro x ⟨z, hz, rfl⟩; exact hψ_sub hz)
      let χ_re : 𝓓((⊤ : Opens ℝ), ℝ) :=
        ⟨fun x ↦ (constOneDistr1D.partialPairing hV ψ x).re,
          Complex.reCLM.contDiff.comp (constOneDistr1D.partialPairing hV ψ).contDiff,
          (constOneDistr1D.partialPairing hV ψ).hasCompactSupport.comp_left
            Complex.reCLM.map_zero, fun _ _ ↦ trivial⟩
      have hχ_re_supp : tsupport χ_re ⊆ {x : ℝ | x ≠ 0} :=
        (tsupport_comp_subset (g := Complex.reCLM) Complex.reCLM.map_zero _).trans hpart_supp
      have hpair_eq :
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ)
            (xPlusI0Tempered lam)).complexPairing (constOneDistr1D.partialPairing hV ψ) =
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) χ_re := by
        rw [Distribution.complexPairing_apply]
        have hre_id : TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
            (constOneDistr1D.partialPairing hV ψ) = χ_re := by
          ext x; rfl
        have him_zero : TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM
            (constOneDistr1D.partialPairing hV ψ) = 0 := by
          ext x; simp [TestFunction.postcompCLM_apply, hpart x]
        rw [hre_id, him_zero, map_zero, mul_zero, add_zero]
      rw [hpair_eq, xPlusI0Tempered_eq_integral_of_tsupport_subset_ne_zero lam χ_re hχ_re_supp]
      have hχ_val : ∀ x : ℝ, χ_re x = ∫ t : ℝ, ψ (x, t) := fun x ↦ by
        change (constOneDistr1D.partialPairing hV ψ x).re = _; rw [hpart x]; simp
      have hprod_int : Integrable (fun z : ℝ × ℝ ↦ ψ z • xPlusI0Fun (lam : ℂ) z.1) volume := by
        have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ ψ z • xPlusI0Fun (lam : ℂ) z.1)
            {z : ℝ × ℝ | z.1 ≠ 0} :=
          (Complex.continuous_ofReal.comp ψ.continuous).continuousOn.smul
            ((contDiffOn_xPlusI0Fun_ne_zero lam).continuousOn.comp continuous_fst.continuousOn
              fun _ hz ↦ hz)
        have htsupp_sub : tsupport (fun z : ℝ × ℝ ↦ ψ z • xPlusI0Fun (lam : ℂ) z.1) ⊆
            {z : ℝ × ℝ | z.1 ≠ 0} :=
          (tsupport_smul_subset_left (⇑ψ) _).trans hψ_sub
        refine Integrable.congr
          ((ContinuousOn.integrableOn_compact ψ.hasCompactSupport.smul_right
            (hcont.mono htsupp_sub)).integrable_indicator
            (isClosed_tsupport _).measurableSet) ?_
        filter_upwards with z
        by_cases hz : z ∈ tsupport (⇑ψ • fun z : ℝ × ℝ ↦ xPlusI0Fun (lam : ℂ) z.1)
        · rw [Set.indicator_of_mem hz]
        · rw [Set.indicator_of_notMem hz]
          by_contra hne
          exact hz (subset_tsupport (⇑ψ • fun z : ℝ × ℝ ↦ xPlusI0Fun (lam : ℂ) z.1) (Ne.symm hne))
      have hfub : (∫ z : ℝ × ℝ, ψ z • xPlusI0Fun (lam : ℂ) z.1) =
          ∫ x : ℝ, χ_re x • xPlusI0Fun (lam : ℂ) x := by
        have hprod_int' : Integrable (fun z : ℝ × ℝ ↦ ψ z • xPlusI0Fun (lam : ℂ) z.1)
            (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod_int']
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [hχ_val x, ← integral_smul_const]
      rw [← hfub]
      have hmp : MeasurePreserving (e : Spacetime1D → ℝ × ℝ) volume volume :=
        WithLp.volume_preserving_ofLp ℝ ℝ
      rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding
        (fun z : ℝ × ℝ ↦ ψ z • xPlusI0Fun (lam : ℂ) z.1)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by simp [ψ, e])
  · intro hq1 hsmooth
    have hq_eq : q = WithLp.toLp 2 ((0 : ℝ), q.ofLp.2) :=
      WithLp.ofLp_injective (p := 2) (Prod.ext hq1 rfl)
    rw [hq_eq] at hsmooth
    obtain ⟨U, hUo, hqU, F, hF_smooth, hrep⟩ := hsmooth
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hUo _ hqU
    let δ : ℝ := r / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hbox_sub : Metric.closedBall (0 : ℝ) δ ×ˢ Metric.closedBall q.ofLp.2 (2 * δ) ⊆
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) '' U := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      refine ⟨WithLp.toLp 2 (x, t), hr_ball ?_, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, show (WithLp.toLp 2 (x, t) : Spacetime1D) -
        WithLp.toLp 2 ((0 : ℝ), q.ofLp.2) = WithLp.toLp 2 (x, t - q.ofLp.2) from
        WithLp.ofLp_injective (p := 2) (Prod.ext (by simp) rfl)]
      have hn := norm_toLp_prod_le x (t - q.ofLp.2)
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [Metric.mem_closedBall, dist_eq_norm] at ht
      dsimp only [δ] at hx ht; linarith
    obtain ⟨η_fun, hη_smooth, hη_range, hη_eq1, hη_supp, hη_sub⟩ :=
      (isCompact_closedBall q.ofLp.2 (δ / 2)).exists_contDiff_cutoff
        (Metric.isOpen_ball (x := q.ofLp.2) (ε := δ))
        (Metric.closedBall_subset_ball (by linarith))
    let η : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨η_fun, hη_smooth, hη_supp, fun _ _ ↦ trivial⟩
    have hη_int_pos : 0 < ∫ t : ℝ, η t := by
      refine (integral_pos_iff_support_of_nonneg (fun t ↦ (hη_range (Set.mem_range_self t)).1)
        (η.continuous.integrable_of_hasCompactSupport η.hasCompactSupport)).mpr ?_
      have hsub_supp : Metric.ball q.ofLp.2 (δ / 2) ⊆ Function.support (η : ℝ → ℝ) := fun t ht ↦ by
        have h1 : η t = 1 := Set.mem_singleton_iff.mp
          (Set.mem_preimage.mp (interior_subset (hη_eq1 (Metric.ball_subset_closedBall ht))))
        simp [h1]
      exact lt_of_lt_of_le (by
        simp only [WithLp.ofLp_snd, Real.volume_ball, Nat.ofNat_nonneg, ENNReal.ofReal_mul,
          ENNReal.ofReal_ofNat, CanonicallyOrderedAdd.mul_pos, Nat.ofNat_pos, ENNReal.ofReal_pos,
          div_pos_iff_of_pos_right, true_and]
        exact hδ) (measure_mono hsub_supp)
    let c_norm : ℝ := (∫ t : ℝ, η t)⁻¹
    let η₁ : 𝓓((⊤ : Opens ℝ), ℝ) := c_norm • η
    have hη₁_int : (∫ t : ℝ, η₁ t) = 1 := by
      change (∫ t : ℝ, c_norm * η t) = 1
      rw [integral_const_mul]; exact inv_mul_cancel₀ hη_int_pos.ne'
    have hη₁_supp : tsupport η₁ ⊆ Metric.closedBall q.ofLp.2 δ :=
      (tsupport_smul_subset_right (fun _ : ℝ ↦ c_norm) (η : ℝ → ℝ)).trans
        (hη_sub.trans Metric.ball_subset_closedBall)
    have h0_smooth :
        (0 : ℝ) ∉ Distribution.singularSupport
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) := by
      rw [Distribution.notMem_singularSupport_iff (Opens.mem_top _)]
      refine ⟨Metric.ball (0 : ℝ) δ, Metric.isOpen_ball,
        Metric.mem_ball_self hδ, fun x : ℝ ↦ ∫ t : ℝ, η₁ t • F (WithLp.toLp 2 (x, t)), ?_,
        fun ψ hψ_supp ↦ ?_⟩
      · let K : Set ℝ := tsupport (η₁ : ℝ → ℝ)
        have hK_comp : IsCompact K := η₁.hasCompactSupport
        have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
        let μK : Measure K := Measure.comap (Subtype.val : K → ℝ) volume
        have hK_emb : MeasurableEmbedding (Subtype.val : K → ℝ) :=
          MeasurableEmbedding.subtype_coe hK_comp.measurableSet
        have : IsFiniteMeasure μK :=
          ⟨by dsimp [μK]; rw [hK_emb.comap_apply]; simpa using hK_comp.measure_lt_top⟩
        have hcd_nbhd : ContDiffOn ℝ ∞
            (fun p : ℝ × ℝ ↦ η₁ p.2 • F (WithLp.toLp 2 (p.1, p.2)))
            (Metric.ball (0 : ℝ) δ ×ˢ Metric.ball q.ofLp.2 (2 * δ)) := by
          refine (η₁.contDiff.comp contDiff_snd).contDiffOn.smul (hF_smooth.comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.contDiffOn ?_)
          rintro ⟨x', t'⟩ ⟨hx', ht'⟩
          obtain ⟨p', hp'U, hp'_eq⟩ := hbox_sub
            ⟨Metric.ball_subset_closedBall hx', Metric.ball_subset_closedBall ht'⟩
          have hp'_toLp : p' = WithLp.toLp 2 (x', t') :=
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).injective hp'_eq
          change WithLp.toLp 2 (x', t') ∈ U; rwa [← hp'_toLp]
        have hparam := TauCeti.contDiffOn_integral_smul_of_contDiffOn
          (integrable_const (μ := μK) (1 : ℝ))
          continuous_subtype_val (Metric.isOpen_ball.prod Metric.isOpen_ball) hcd_nbhd
          (U := Metric.ball (0 : ℝ) δ) fun x hx y ↦ ⟨hx,
            Metric.closedBall_subset_ball (by linarith) (hη₁_supp y.2)⟩
        refine hparam.congr fun x _ ↦ ?_
        have hset_eq : (∫ y : K, (1 : ℝ) • (η₁ y.1 • F (WithLp.toLp 2 (x, y.1))) ∂μK) =
            ∫ t : ℝ in K, η₁ t • F (WithLp.toLp 2 (x, t)) := by
          simp only [one_smul]
          exact MeasureTheory.integral_subtype_comap hK_comp.measurableSet
            (fun t : ℝ ↦ η₁ t • F (WithLp.toLp 2 (x, t)))
        rw [hset_eq]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
          simp [image_eq_zero_of_notMem_tsupport ht]).symm
      · let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
        let χ_prod : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) := TestFunction.prodSMulCLM η₁ (subset_univ _) ψ
        let φ : 𝓓((⊤ : Opens Spacetime1D), ℝ) :=
          e.symm.transportTestFunction (mapsTo_univ _ _) χ_prod
        have hφ_U : tsupport φ ⊆ U := by
          intro p hp
          have hcoe : (φ : Spacetime1D → ℝ) = χ_prod ∘ e := by ext z; simp [φ]
          rw [hcoe] at hp
          have hep : e p ∈ tsupport χ_prod := tsupport_comp_subset_preimage χ_prod e.continuous hp
          obtain ⟨hx_supp, ht_supp⟩ := TestFunction.tsupport_prodSMulCLM_subset
            (ψ := η₁) (hV := subset_univ _) ψ hep
          obtain ⟨p', hp'U, hp'_eq⟩ := hbox_sub ⟨Metric.ball_subset_closedBall (hψ_supp hx_supp),
            Metric.closedBall_subset_closedBall (by dsimp only [δ]; linarith) (hη₁_supp ht_supp)⟩
          have : p' = p := e.injective hp'_eq; rwa [← this]
        have hpair_eq :
            (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) ψ =
            (stationaryLift1D (xPlusI0Tempered lam)) φ := by
          unfold stationaryLift1D
          rw [Distribution.transportCLM_apply]
          have htr : e.transportTestFunction (mapsTo_univ _ _) φ = χ_prod := by
            ext z; simp [φ, χ_prod]
          rw [htr, Distribution.tensorProduct_prodSMulCLM, constOneDistr1D,
            Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℂ))]
          have h1 : (∫ t : ℝ, η₁ t • (1 : ℂ)) = 1 := by
            have : (fun t : ℝ ↦ η₁ t • (1 : ℂ)) = fun t : ℝ ↦ ((η₁ t : ℝ) : ℂ) := by
              ext t; simp [Complex.real_smul]
            rw [this, integral_complex_ofReal, hη₁_int, Complex.ofReal_one]
          rw [h1, mul_one]
        rw [hpair_eq, hrep φ hφ_U]
        have hmp : MeasurePreserving (e.symm : ℝ × ℝ → Spacetime1D) volume volume :=
          WithLp.volume_preserving_toLp ℝ ℝ
        rw [← hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding
          (fun p : Spacetime1D ↦ φ p • F p)]
        have heq_fun : (fun z : ℝ × ℝ ↦ ψ z.1 • (η₁ z.2 • F (e.symm z))) =
            fun z : ℝ × ℝ ↦ φ (e.symm z) • F (e.symm z) := by
          ext z; have hφz : φ (e.symm z) = η₁ z.2 * ψ z.1 := by simp [φ, χ_prod]
          rw [hφz, Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
        have hprod_int : Integrable (fun z : ℝ × ℝ ↦ φ (e.symm z) • F (e.symm z))
            (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          change Integrable ((fun p : Spacetime1D ↦ φ p • F p) ∘ e.symm) volume
          refine (hmp.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr ?_
          exact TestFunction.integrable_smul (Ω := ⟨U, hUo⟩) ⟨φ, φ.contDiff, φ.hasCompactSupport,
            hφ_U⟩ (hF_smooth.continuousOn.locallyIntegrableOn hUo.measurableSet)
        rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod_int]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have hslice := congrArg (fun g : ℝ × ℝ → ℂ ↦ ∫ t : ℝ, g (x, t)) heq_fun
        dsimp only at hslice ⊢; rw [← hslice, integral_smul]; rfl
    have h0_mem : (0 : ℝ) ∈ Distribution.singularSupport
        (TemperedDistribution.toDistribution (⊤ : Opens ℝ) (xPlusI0Tempered lam)) := by
      rw [singularSupport_xPlusI0Tempered hlam]; exact Set.mem_singleton 0
    exact h0_smooth h0_mem

/-- Scalar multiplication distributes over `HasFourierProduct`. -/
private lemma hasFourierProduct_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u v w : 𝓢'(E, ℂ)} (h : HasFourierProduct u v w) (a b : ℂ) :
    HasFourierProduct (a • u) (b • v) ((a * b) • w) := by
  obtain ⟨fu, fv, fw, hfu, hfv, hfw, h𝓕u, h𝓕v, hconv, h𝓕w⟩ := h
  have hsmul_poly : ∀ (c : ℂ) {g : E → ℂ}, IsPolyLocInt g → IsPolyLocInt (fun ξ ↦ c * g ξ) := by
    intro c g hg; refine ⟨hg.1.const_mul c, ?_⟩; obtain ⟨N, hN⟩ := hg.2
    exact ⟨N, (hN.const_mul ‖c‖).congr (.of_forall fun ξ ↦ by dsimp only; rw [norm_mul, mul_assoc])⟩
  have hsmul_repr : ∀ (c : ℂ) {g : E → ℂ} (hg : IsPolyLocInt g),
      c • temperedOfPolyLocInt g hg = temperedOfPolyLocInt (fun ξ ↦ c * g ξ) (hsmul_poly c hg) := by
    intro c g hg; ext φ
    rw [smul_apply, temperedOfPolyLocInt_apply, temperedOfPolyLocInt_apply, smul_eq_mul,
      ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; ring)
  refine ⟨fun ξ ↦ a * fu ξ, fun ξ ↦ b * fv ξ, fun ξ ↦ (a * b) * fw ξ,
    hsmul_poly a hfu, hsmul_poly b hfv, hsmul_poly (a * b) hfw, ?_, ?_, ?_, ?_⟩
  · rw [FourierTransform.fourier_smul, h𝓕u, hsmul_repr]
  · rw [FourierTransform.fourier_smul, h𝓕v, hsmul_repr]
  · filter_upwards [hconv] with ξ ⟨hint, heq⟩
    refine ⟨(hint.const_mul (a * b)).congr (.of_forall fun η ↦ by dsimp only; ring), ?_⟩
    rw [heq, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun η ↦ by dsimp only; ring)
  · rw [FourierTransform.fourier_smul, h𝓕w, hsmul_repr]

/-- Homogeneity of `coneFourierPow p` on `(x + i0)^λ` (`p ≥ 1`, `λ < 0`):
`(a • (x + i0)^λ)^p = a^p • (x + i0)^{pλ}`. -/
theorem coneFourierPow_smul_xPlusI0Tempered {p : ℕ} (hp : 1 ≤ p) {lam : ℝ} (hlam : lam < 0)
    (a : ℂ) :
    coneFourierPow p (a • xPlusI0Tempered lam) = (a ^ p) • xPlusI0FourierPow lam p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  induction m with
  | zero => simp only [coneFourierPow_one, xPlusI0FourierPow_one, pow_one]
  | succ m ih =>
    obtain ⟨heq_prev, _⟩ := (rem_xplusi0 hlam).2 (m + 1) (by omega)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hmul_lt : ((m + 1 : ℕ) : ℝ) * lam < 0 := mul_neg_of_pos_of_neg hm1_pos hlam
    have hprod := hasFourierProduct_smul
      (hasFourierProduct_xPlusI0Tempered hmul_lt hlam) (a ^ (m + 1)) a
    rw [coneFourierPow_succ_succ, ih (by omega), heq_prev,
      fourierProduct_eq_of_hasFourierProduct hprod]
    have hpow_step : xPlusI0FourierPow lam (m + 2) =
        xPlusI0Tempered (((m + 1 : ℕ) : ℝ) * lam + lam) := by
      rw [xPlusI0FourierPow_succ_succ, heq_prev, fourierProduct_xPlusI0Tempered hmul_lt hlam]
    rw [hpow_step, ← pow_succ a (m + 1)]

/-- Amplitude rescaling identity (`Section 4`, line 331): for `λ < 0` and integer `p ≥ 2`,
`A = (λ(λ - 1))^{1/(p - 1)}` satisfies `0 < A` and `A * (λ(λ - 1)) = A^p`. -/
lemma scaling_const_eq {lam : ℝ} (hlam : lam < 0) {p : ℕ} (hp : 2 ≤ p) :
    let A : ℝ := (lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1))
    0 < A ∧ A * (lam * (lam - 1)) = A ^ p := by
  intro A
  have hc : 0 < lam * (lam - 1) := mul_pos_of_neg_of_neg hlam (by linarith)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hr : 0 < (p : ℝ) - 1 := by linarith
  refine ⟨Real.rpow_pos_of_pos hc _, ?_⟩
  have hexp : (1 : ℝ) / ((p : ℝ) - 1) + 1 = ((1 : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) := by
    field_simp [hr.ne']; ring
  calc A * (lam * (lam - 1))
      = (lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1)) * (lam * (lam - 1)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
    _ = (lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1) + 1) := (Real.rpow_add hc _ _).symm
    _ = ((lam * (lam - 1)) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (p : ℝ) := by
          rw [hexp, Real.rpow_mul hc.le]
    _ = A ^ p := Real.rpow_natCast A p

/-- Nonzero scalar multiplication preserves the singular support of a distribution. -/
lemma singularSupport_smul_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ℂ} (hc : c ≠ 0) (T : 𝓓'((⊤ : Opens E), ℂ)) :
    (c • T).singularSupport = T.singularSupport :=
  Distribution.singularSupport_smul hc T

/-- Hyperbolic Lorentz boost `L(θ) : (x, t) ↦ (x cosh θ + t sinh θ, x sinh θ + t cosh θ)`
(`Section 4`, line 358), preserving `x^2 - t^2` with `det L(θ) = +1`. -/
def lorentzBoost1D (θ : ℝ) : Spacetime1D ≃L[ℝ] Spacetime1D :=
  let e : Spacetime1D ≃ₗ[ℝ] Spacetime1D :=
    { toFun := fun p ↦ WithLp.toLp 2
        (p.ofLp.1 * Real.cosh θ + p.ofLp.2 * Real.sinh θ,
         p.ofLp.1 * Real.sinh θ + p.ofLp.2 * Real.cosh θ)
      invFun := fun p ↦ WithLp.toLp 2
        (p.ofLp.1 * Real.cosh (-θ) + p.ofLp.2 * Real.sinh (-θ),
         p.ofLp.1 * Real.sinh (-θ) + p.ofLp.2 * Real.cosh (-θ))
      left_inv := fun p ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
        (by simp only [Real.cosh_neg, Real.sinh_neg]
            linear_combination p.ofLp.1 * Real.cosh_sq_sub_sinh_sq θ)
        (by simp only [Real.cosh_neg, Real.sinh_neg]
            linear_combination p.ofLp.2 * Real.cosh_sq_sub_sinh_sq θ))
      right_inv := fun p ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
        (by simp only [Real.cosh_neg, Real.sinh_neg]
            linear_combination p.ofLp.1 * Real.cosh_sq_sub_sinh_sq θ)
        (by simp only [Real.cosh_neg, Real.sinh_neg]
            linear_combination p.ofLp.2 * Real.cosh_sq_sub_sinh_sq θ))
      map_add' := fun _ _ ↦ WithLp.ofLp_injective (p :=
        2) (Prod.ext (by simp; ring) (by simp; ring))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective (p :=
        2) (Prod.ext (by simp; ring) (by simp; ring)) }
  e.toContinuousLinearEquiv

@[simp]
theorem lorentzBoost1D_apply (θ : ℝ) (p : Spacetime1D) :
    lorentzBoost1D θ p = WithLp.toLp 2
      (p.ofLp.1 * Real.cosh θ + p.ofLp.2 * Real.sinh θ,
       p.ofLp.1 * Real.sinh θ + p.ofLp.2 * Real.cosh θ) :=
  rfl

/-- Space-time exchanging hyperbolic transformation
`L'(θ) : (x, t) ↦ (x sinh θ + t cosh θ, x cosh θ + t sinh θ)` (`Section 4`, line 362),
preserving `t^2 - x^2` with `det L'(θ) = -1`. -/
def lorentzExchangeBoost1D (θ : ℝ) : Spacetime1D ≃L[ℝ] Spacetime1D :=
  let e : Spacetime1D ≃ₗ[ℝ] Spacetime1D :=
    { toFun := fun p ↦ WithLp.toLp 2
        (p.ofLp.1 * Real.sinh θ + p.ofLp.2 * Real.cosh θ,
         p.ofLp.1 * Real.cosh θ + p.ofLp.2 * Real.sinh θ)
      invFun := fun p ↦ WithLp.toLp 2
        (p.ofLp.1 * Real.sinh (-θ) + p.ofLp.2 * Real.cosh (-θ),
         p.ofLp.1 * Real.cosh (-θ) + p.ofLp.2 * Real.sinh (-θ))
      left_inv := fun p ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
        (by simp only [Real.cosh_neg, Real.sinh_neg]
            linear_combination p.ofLp.1 * Real.cosh_sq_sub_sinh_sq θ)
        (by simp only [Real.cosh_neg, Real.sinh_neg]
            linear_combination p.ofLp.2 * Real.cosh_sq_sub_sinh_sq θ))
      right_inv := fun p ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
        (by simp only [Real.cosh_neg, Real.sinh_neg]
            linear_combination p.ofLp.1 * Real.cosh_sq_sub_sinh_sq θ)
        (by simp only [Real.cosh_neg, Real.sinh_neg]
            linear_combination p.ofLp.2 * Real.cosh_sq_sub_sinh_sq θ))
      map_add' := fun _ _ ↦ WithLp.ofLp_injective (p :=
        2) (Prod.ext (by simp; ring) (by simp; ring))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective (p :=
        2) (Prod.ext (by simp; ring) (by simp; ring)) }
  e.toContinuousLinearEquiv

@[simp]
theorem lorentzExchangeBoost1D_apply (θ : ℝ) (p : Spacetime1D) :
    lorentzExchangeBoost1D θ p = WithLp.toLp 2
      (p.ofLp.1 * Real.sinh θ + p.ofLp.2 * Real.cosh θ,
       p.ofLp.1 * Real.cosh θ + p.ofLp.2 * Real.sinh θ) :=
  rfl

/-- Bilinear expansion of iterated directional derivatives on distributions:
`∂_{a • v₁ + b • v₂} (∂_{a • v₁ + b • v₂} U) =
a^2 • ∂_{v₁}(∂_{v₁} U) + (a * b) • (∂_{v₁}(∂_{v₂} U) + ∂_{v₂}(∂_{v₁} U)) +
b^2 • ∂_{v₂}(∂_{v₂} U)`. -/
private theorem iterated_lineDerivOp_two_linear_comb {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (U : 𝓓'((⊤ : Opens E), ℂ)) (v₁ v₂ : E) (a b : ℝ) :
    ∂_{a • v₁ + b • v₂} (∂_{a • v₁ + b • v₂} U) =
      (a ^ 2) • ∂_{v₁} (∂_{v₁} U) +
        (a * b) • (∂_{v₁} (∂_{v₂} U) + ∂_{v₂} (∂_{v₁} U)) +
        (b ^ 2) • ∂_{v₂} (∂_{v₂} U) := by
  ext φ
  simp only [add_apply, smul_apply, Complex.real_smul, Distribution.lineDerivOp_apply_apply,
    lineDerivOp_left_add, lineDerivOp_left_smul, map_neg]
  push_cast; ring

/-- **Pullback of the 1D wave operator under `L(θ)`** (`Section 4`, line 370):
Since `det L(θ) = cosh^2 θ - sinh^2 θ = +1`, `L(θ)` preserves `□ = ∂_t^2 - ∂_x^2` with a `+` sign:
`□ (L(θ)^* U) = L(θ)^* (□ U)`. -/
theorem waveOp1D_pullback_lorentzBoost1D (θ : ℝ) (U : 𝓓'((⊤ : Opens Spacetime1D), ℂ)) :
    waveOp1D (globalPullback (lorentzBoost1D θ) U) =
      globalPullback (lorentzBoost1D θ) (waveOp1D U) := by
  have hLt : (lorentzBoost1D θ) timeUnit1D =
      Real.sinh θ • spaceUnit1D + Real.cosh θ • timeUnit1D :=
    WithLp.ofLp_injective (p := 2) (Prod.ext
      (by simp [spaceUnit1D, timeUnit1D]) (by simp [spaceUnit1D, timeUnit1D]))
  have hLx : (lorentzBoost1D θ) spaceUnit1D =
      Real.cosh θ • spaceUnit1D + Real.sinh θ • timeUnit1D :=
    WithLp.ofLp_injective (p := 2) (Prod.ext
      (by simp [spaceUnit1D, timeUnit1D]) (by simp [spaceUnit1D, timeUnit1D]))
  rw [waveOp1D_apply, waveOp1D_apply]
  dsimp only [globalPullback]
  simp only [lineDerivOp_compCLMOfContinuousLinearEquiv, map_sub]
  rw [← map_sub, ← map_sub]; congr 1
  rw [hLt, hLx, iterated_lineDerivOp_two_linear_comb U spaceUnit1D timeUnit1D _ _,
    iterated_lineDerivOp_two_linear_comb U spaceUnit1D timeUnit1D _ _]
  have hch : ((Real.cosh θ ^ 2 - Real.sinh θ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq θ
  push_cast at hch; ext φ
  simp only [FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply, smul_apply,
    Complex.real_smul]; push_cast
  linear_combination
    (-((∂_{spaceUnit1D} (∂_{spaceUnit1D} U)) φ) + (∂_{timeUnit1D} (∂_{timeUnit1D} U)) φ) * hch

/-- **Pullback of the 1D wave operator under `L'(θ)`** (`Section 4`, line 370):
Since `det L'(θ) = sinh^2 θ - cosh^2 θ = -1`, `L'(θ)` reverses the sign of `□ = ∂_t^2 - ∂_x^2`:
`□ ((L'(θ))^* U) = -(L'(θ))^* (□ U)`. -/
theorem waveOp1D_pullback_lorentzExchangeBoost1D (θ : ℝ) (U : 𝓓'((⊤ : Opens Spacetime1D), ℂ)) :
    waveOp1D (globalPullback (lorentzExchangeBoost1D θ) U) =
      -globalPullback (lorentzExchangeBoost1D θ) (waveOp1D U) := by
  have hLt : (lorentzExchangeBoost1D θ) timeUnit1D =
      Real.cosh θ • spaceUnit1D + Real.sinh θ • timeUnit1D :=
    WithLp.ofLp_injective (p := 2) (Prod.ext
      (by simp [spaceUnit1D, timeUnit1D]) (by simp [spaceUnit1D, timeUnit1D]))
  have hLx : (lorentzExchangeBoost1D θ) spaceUnit1D =
      Real.sinh θ • spaceUnit1D + Real.cosh θ • timeUnit1D :=
    WithLp.ofLp_injective (p := 2) (Prod.ext
      (by simp [spaceUnit1D, timeUnit1D]) (by simp [spaceUnit1D, timeUnit1D]))
  rw [waveOp1D_apply, waveOp1D_apply]
  dsimp only [globalPullback]
  simp only [lineDerivOp_compCLMOfContinuousLinearEquiv, map_sub]
  rw [← map_sub, ← map_sub, ← map_neg]; congr 1
  rw [hLt, hLx, iterated_lineDerivOp_two_linear_comb U spaceUnit1D timeUnit1D _ _,
    iterated_lineDerivOp_two_linear_comb U spaceUnit1D timeUnit1D _ _]
  have hch : ((Real.cosh θ ^ 2 - Real.sinh θ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq θ
  push_cast at hch; ext φ
  simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_neg, Pi.sub_apply, Pi.add_apply,
    Pi.neg_apply, smul_apply, Complex.real_smul]; push_cast
  linear_combination
    (((∂_{spaceUnit1D} (∂_{spaceUnit1D} U)) φ) - (∂_{timeUnit1D} (∂_{timeUnit1D} U)) φ) * hch

/-- Singular support transforms contravariantly under pullback by a continuous linear
automorphism: `(e^* U).singularSupport = e ⁻¹' U.singularSupport`. -/
theorem singularSupport_globalPullback {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃L[ℝ] E) (U : 𝓓'((⊤ : Opens E), ℂ)) :
    (globalPullback e U).singularSupport = e ⁻¹' U.singularSupport := by
  have hsub : ∀ (g : E ≃L[ℝ] E) (V : 𝓓'((⊤ : Opens E), ℂ)),
      (globalPullback g V).singularSupport ⊆ g ⁻¹' V.singularSupport := by
    intro g V x hx
    simp only [Distribution.mem_singularSupport_iff, Opens.mem_top, true_and, Set.mem_preimage]
      at hx ⊢
    intro hsmooth; apply hx
    obtain ⟨W, hWo, hgxW, f, hf_smooth, hrep⟩ := hsmooth
    refine ⟨g ⁻¹' W, hWo.preimage g.continuous, hgxW, f ∘ g,
      hf_smooth.comp g.contDiff.contDiffOn (Set.mapsTo_preimage g W), fun φ hφW ↦ ?_⟩
    dsimp only [globalPullback]
    rw [Distribution.compCLMOfContinuousLinearEquiv_apply]
    let ψ : 𝓓((⊤ : Opens E), ℝ) := g.transportTestFunction (mapsTo_univ _ _) φ
    have hψW : tsupport ψ ⊆ W := by
      have hcoe : (ψ : E → ℝ) = φ ∘ g.symm := by ext y; simp [ψ]
      rw [hcoe]; intro y hy
      simpa using hφW (tsupport_comp_subset_preimage φ g.symm.continuous hy)
    rw [hrep ψ hψW]
    have hmap : (volume : Measure E).map g =
        ENNReal.ofReal |(LinearMap.det (g : E →ₗ[ℝ] E))⁻¹| • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume (LinearEquiv.isUnit_det' _).ne_zero
    have hcov : ∫ (y : E), ψ y • f y ∂Measure.map (⇑g) volume = ∫ (x : E), φ x • (f ∘ g) x := by
      simpa [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
        ψ, ContinuousLinearEquiv.transportTestFunction_apply,
        ContinuousLinearEquiv.symm_apply_apply] using
        integral_map_equiv (μ := (volume : Measure E))
          g.toHomeomorph.toMeasurableEquiv fun y ↦ ψ y • f y
    rw [← hcov, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
      Complex.real_smul, Complex.ofReal_inv]
  refine (hsub e U).antisymm fun x hx ↦ ?_
  have h1 := hsub e.symm (globalPullback e U)
  unfold globalPullback at h1 ⊢
  rw [Distribution.compCLMOfContinuousLinearEquiv_symm_apply_apply] at h1
  simpa using h1 hx

/-- Composing an `L²(volume)` function with a continuous linear automorphism preserves `L²`. -/
private lemma memLp_comp_linearEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] (B : E ≃L[ℝ] E) {h : E → F} (hh : MemLp h 2 volume) :
    MemLp (fun ξ : E ↦ h (B ξ)) 2 volume := by
  have hmap : (volume : Measure E).map B =
      ENNReal.ofReal |(LinearMap.det (B : E →ₗ[ℝ] E))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (LinearEquiv.isUnit_det' _).ne_zero
  have hh_map : MemLp h 2 ((volume : Measure E).map B) := by
    rw [hmap]; exact hh.smul_measure ENNReal.ofReal_ne_top
  exact (B.toHomeomorph.toMeasurableEquiv.measurableEmbedding.memLp_map_measure_iff).mp hh_map

/-- Precomposition of a tempered distribution with `SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
g.symm`. -/
private def temperedPullbackPrecomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E ≃L[ℝ] E) (W : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm) W

private lemma temperedPullbackPrecomp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E ≃L[ℝ] E) (W : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    temperedPullbackPrecomp g W φ =
      W (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm φ) :=
  rfl

/-- Precomposition by a continuous linear automorphism preserves `H^s(E)`. -/
private lemma memSobolev_temperedPullbackPrecomp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g : E ≃L[ℝ] E) {s : ℝ} {W : 𝓢'(E, ℂ)} (hW : W.MemSobolev s 2) :
    (temperedPullbackPrecomp g W).MemSobolev s 2 := by
  rw [memSobolev_two_iff_exists_fourier_rep] at hW ⊢
  obtain ⟨f, hf_loc, hf_rep, hf_mem⟩ := hW
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.adjointEquiv g
  let JA : ℝ := |LinearMap.det (A : E →ₗ[ℝ] E)|
  have hJA_ne : JA ≠ 0 := abs_ne_zero.mpr (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  refine ⟨fun ξ : E ↦ f (A.symm ξ), ?_, ?_, ?_⟩
  · intro K hK
    have hKA : IsCompact (A.symm '' K) := hK.image A.symm.continuous
    have hind : MemLp ((A.symm '' K).indicator f) 2 volume :=
      (memLp_indicator_iff_restrict hKA.measurableSet.nullMeasurableSet).mpr
        (hf_loc (A.symm '' K) hKA)
    refine ((memLp_comp_linearEquiv A.symm hind).restrict K).ae_eq ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with ξ hξ
    simp [Set.indicator_of_mem (Set.mem_image_of_mem A.symm hξ)]
  · intro φ
    rw [TemperedDistribution.fourier_apply, temperedPullbackPrecomp_apply]
    have hfour : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ g.symm (𝓕 φ) =
        (JA : ℂ) • 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A φ) := by
      ext y
      simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        smul_apply, SchwartzMap.fourier_coe]
      have hc := A.fourier_comp (φ : E → ℂ) y
      have hadj : ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y = g.symm y := by
        have hs : (A.symm : E →L[ℝ] E) = ContinuousLinearMap.adjoint (g.symm : E →L[ℝ] E) := by
          ext v; exact ContinuousLinearEquiv.adjointEquiv_symm_apply g v
        rw [hs, ContinuousLinearMap.adjoint_adjoint]; rfl
      change (𝓕 (φ : E → ℂ)) (g.symm y) = (JA : ℂ) • 𝓕 ((φ : E → ℂ) ∘ A) y
      rw [hc, hadj, Complex.real_smul, smul_eq_mul]
      have hJA_c : (JA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJA_ne
      rw [Complex.ofReal_inv, mul_inv_cancel_left₀ hJA_c]
    rw [hfour, map_smul, ← TemperedDistribution.fourier_apply, hf_rep]
    have hmap : (volume : Measure E).map A =
        ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume (LinearEquiv.isUnit_det' _).ne_zero
    have hcov := integral_map_equiv (μ := (volume : Measure E))
      A.toHomeomorph.toMeasurableEquiv (fun ξ : E ↦ φ ξ • f (A.symm ξ))
    have hcov' : ∫ η : E, φ (A η) • f η = (JA : ℂ)⁻¹ • ∫ ξ : E, φ ξ • f (A.symm ξ) := by
      have hcov1 : ∫ ξ : E, φ ξ • f (A.symm ξ) ∂Measure.map (⇑A) volume =
          ∫ η : E, φ (A η) • f η := by
        simpa [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
          ContinuousLinearEquiv.symm_apply_apply] using hcov
      rw [← hcov1, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
        Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
    have harg : (fun η : E ↦ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A φ) η • f η) =
        fun η : E ↦ φ (A η) • f η := by
      ext η; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    rw [harg, hcov', smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hJA_ne)]
  · let M : ℝ := max ‖(A : E →L[ℝ] E)‖ ‖(A.symm : E →L[ℝ] E)‖ + 1
    have hM1 : 1 ≤ M := by
      dsimp [M]; linarith [norm_nonneg (A : E →L[ℝ] E),
        le_max_left ‖(A : E →L[ℝ] E)‖ ‖(A.symm : E →L[ℝ] E)‖]
    have hM2_ge1 : 1 ≤ M ^ 2 := by nlinarith
    have hweight : ∀ ξ : E,
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (M ^ 2) ^ (|s| / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2) := by
      intro ξ
      have h1 : ‖ξ‖ ≤ M * ‖A.symm ξ‖ :=
        calc ‖ξ‖ = ‖A (A.symm ξ)‖ := by rw [A.apply_symm_apply]
          _ ≤ ‖(A : E →L[ℝ] E)‖ * ‖A.symm ξ‖ := (A : E →L[ℝ] E).le_opNorm _
          _ ≤ M * ‖A.symm ξ‖ := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (by dsimp [M]; linarith)) (norm_nonneg _)
      have h2 : ‖A.symm ξ‖ ≤ M * ‖ξ‖ :=
        ((A.symm : E →L[ℝ] E).le_opNorm _).trans <| mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (by dsimp [M]; linarith)) (norm_nonneg _)
      have hb1 : 1 + ‖ξ‖ ^ 2 ≤ M ^ 2 * (1 + ‖A.symm ξ‖ ^ 2) := by
        nlinarith [norm_nonneg ξ, norm_nonneg (A.symm ξ), sq_nonneg ‖ξ‖, sq_nonneg ‖A.symm ξ‖]
      have hb2 : 1 + ‖A.symm ξ‖ ^ 2 ≤ M ^ 2 * (1 + ‖ξ‖ ^ 2) := by
        nlinarith [norm_nonneg ξ, norm_nonneg (A.symm ξ), sq_nonneg ‖ξ‖, sq_nonneg ‖A.symm ξ‖]
      by_cases hs : 0 ≤ s
      · calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
            ≤ (M ^ 2 * (1 + ‖A.symm ξ‖ ^ 2)) ^ (s / 2) :=
              Real.rpow_le_rpow (by positivity) hb1 (by linarith)
          _ = (M ^ 2) ^ (s / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (M ^ 2) ^ (|s| / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le hM2_ge1 (by rw [abs_of_nonneg hs]))
                  (by positivity)
      · push Not at hs
        have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hb2 (by linarith : s / 2 ≤ 0)
        rw [Real.mul_rpow (by positivity) (by positivity)] at hle
        have hinv : (M ^ 2) ^ (-(s / 2)) * (M ^ 2) ^ (s / 2) = 1 := by
          rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
        have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (M ^ 2) ^ (-(s / 2)))
        rw [← mul_assoc, hinv, one_mul] at hmul
        rwa [show -(s / 2) = |s| / 2 by rw [abs_of_neg hs]; ring] at hmul
    have hcomp := memLp_comp_linearEquiv A.symm hf_mem
    have hquot_cont : Continuous (fun ξ : E ↦
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (-s / 2)) :=
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
          Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
        ((continuous_const.add ((continuous_norm.comp A.symm.continuous).pow 2)).rpow_const
          fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')
    refine hcomp.of_le_mul (c := (M ^ 2) ^ (|s| / 2))
      ((hquot_cont.aestronglyMeasurable.smul hcomp.aestronglyMeasurable).congr
        (.of_forall fun ξ ↦ by
          change ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖A.symm ξ‖ ^ 2) ^ (-s / 2)) •
              ((1 + ‖A.symm ξ‖ ^ 2) ^ (s / 2) • f (A.symm ξ)) =
            (1 + ‖ξ‖ ^ 2) ^ (s / 2) • f (A.symm ξ)
          rw [smul_smul, mul_assoc, ← Real.rpow_add (by positivity),
            neg_div, neg_add_cancel, Real.rpow_zero, mul_one]))
      (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hweight ξ) (norm_nonneg _)

/-- Local Sobolev regularity `H^s_loc(E)` is preserved under pullback by any continuous linear
automorphism `e : E ≃L[ℝ] E`. -/
theorem memDistributionSobolevLoc_globalPullback {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E ≃L[ℝ] E) {s : ℝ} {U : 𝓓'((⊤ : Opens E), ℂ)} (hU : MemDistributionSobolevLoc s U) :
    MemDistributionSobolevLoc s (globalPullback e U) := by
  intro ψ
  let ψ' : 𝓓((⊤ : Opens E), ℝ) := e.transportTestFunction (mapsTo_univ _ _) ψ
  let c : ℂ := ((|LinearMap.det (e : E →ₗ[ℝ] E)|⁻¹ : ℝ) : ℂ)
  have heq : realCutoffTempered ψ (globalPullback e U) =
      c • temperedPullbackPrecomp e (realCutoffTempered ψ' U) := by
    ext φ
    rw [realCutoffTempered_apply, globalPullback,
      Distribution.complexPairing_compCLMOfContinuousLinearEquiv, smul_apply,
      temperedPullbackPrecomp_apply, realCutoffTempered_apply]
    have htest : e.transportTestFunction (mapsTo_univ _ _) (smulCutoffTest ψ φ) =
        smulCutoffTest ψ' (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm φ) := by
      ext y
      simp [ψ', ContinuousLinearEquiv.transportTestFunction_apply, smulCutoffTest_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    rw [htest]; rfl
  rw [heq]; exact (memSobolev_temperedPullbackPrecomp e (hU ψ')).smul c

/-- Precomposition of a tempered distribution with `SchwartzMap.compSubConstCLM ℂ c`. -/
private def temperedCompSubConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (W : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  PointwiseConvergenceCLM.precomp ℂ (SchwartzMap.compSubConstCLM ℂ c) W

private lemma temperedCompSubConst_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (W : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    temperedCompSubConst c W φ = W (φ.compSubConstCLM ℂ c) := rfl

/-- Spatial translation via `compSubConstCLM` preserves `H^s(E)`. -/
private lemma memSobolev_temperedCompSubConst {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : E) {s : ℝ} {W : 𝓢'(E, ℂ)} (hW : W.MemSobolev s 2) :
    (temperedCompSubConst c W).MemSobolev s 2 := by
  rw [memSobolev_two_iff_exists_fourier_rep] at hW ⊢
  obtain ⟨f, hf_loc, hf_rep, hf_mem⟩ := hW
  let L : E →L[ℝ] ℂ := (2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ c))
  let phase : E → ℂ := fun ξ ↦ Complex.exp (L ξ)
  have hphase_eq : ∀ ξ : E,
      Complex.exp (((2 * Real.pi * @inner ℝ E _ ξ c : ℝ) : ℂ) * Complex.I) = phase ξ :=
    fun ξ ↦ by
      dsimp only [phase, L]; congr 1
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm c ξ, smul_eq_mul]
      push_cast; ring
  have hphase_norm : ∀ ξ : E, ‖phase ξ‖ = 1 := fun ξ ↦ by
    rw [← hphase_eq ξ, Complex.norm_exp_ofReal_mul_I]
  have hphase_cont : Continuous phase := Complex.continuous_exp.comp L.continuous
  have hphase_tg : phase.HasTemperateGrowth := by
    refine ⟨Complex.contDiff_exp.comp L.contDiff, fun n ↦ ?_⟩
    have hderiv : ∃ T : E [×n]→L[ℝ] ℂ,
        iteratedFDeriv ℝ n phase = fun ξ : E ↦ phase ξ • T := by
      induction n with
      | zero =>
        refine ⟨ContinuousMultilinearMap.uncurry0 ℝ E (1 : ℂ), ?_⟩
        ext ξ; simp [iteratedFDeriv_zero_apply]
      | succ n ih =>
        obtain ⟨T, hT⟩ := ih
        refine ⟨(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ).symm
          (L.smulRight T), ?_⟩
        ext ξ m
        rw [iteratedFDeriv_succ_apply_left, hT]
        have hexp : HasFDerivAt phase (phase ξ • L) ξ := by
          refine ((L.hasFDerivAt).cexp).congr_fderiv ?_
          ext v; simp [phase, smul_eq_mul]
        have hfd : fderiv ℝ (fun y : E ↦ phase y • T) ξ = (phase ξ • L).smulRight T :=
          (hexp.smul_const T).fderiv
        rw [hfd]
        simp [ContinuousLinearMap.smulRight_apply, continuousMultilinearCurryLeftEquiv_symm_apply,
          mul_assoc]
    obtain ⟨T, hT⟩ := hderiv
    refine ⟨0, ‖T‖, fun ξ ↦ ?_⟩
    rw [hT, norm_smul, hphase_norm, one_mul, pow_zero, mul_one]
  refine ⟨fun ξ ↦ phase ξ * f ξ, ?_, ?_, ?_⟩
  · intro K hK
    refine (hf_loc K hK).of_le_mul (c := 1)
      (hphase_cont.aestronglyMeasurable.mul (hf_loc K hK).aestronglyMeasurable)
      ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun ξ _ ↦ ?_))
    rw [norm_mul, hphase_norm, one_mul]
  · intro φ
    rw [TemperedDistribution.fourier_apply, temperedCompSubConst_apply]
    have hfour : (𝓕 φ).compSubConstCLM ℂ c = 𝓕 (SchwartzMap.smulLeftCLM ℂ phase φ) := by
      ext ξ
      simp only [SchwartzMap.compSubConstCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq',
        SchwartzMap.smulLeftCLM_apply_apply hphase_tg, smul_eq_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hexp : ((-2 * Real.pi * @inner ℝ E _ x (ξ - c) : ℝ) : ℂ) * Complex.I =
          ((-2 * Real.pi * @inner ℝ E _ x ξ : ℝ) : ℂ) * Complex.I +
            ((2 * Real.pi * @inner ℝ E _ x c : ℝ) : ℂ) * Complex.I := by
        rw [inner_sub_right]; push_cast; ring
      rw [hexp, Complex.exp_add, hphase_eq x, mul_assoc]
    rw [hfour, ← TemperedDistribution.fourier_apply, hf_rep]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    simp only [SchwartzMap.smulLeftCLM_apply_apply hphase_tg, smul_eq_mul]; ring
  · refine hf_mem.of_le_mul (c := 1)
      ((hphase_cont.aestronglyMeasurable.mul hf_mem.aestronglyMeasurable).congr
        (.of_forall fun ξ ↦ by dsimp only; simp [Complex.real_smul]; ring))
      (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [norm_smul, norm_smul, norm_mul, hphase_norm, one_mul, one_mul]

/-- Affine pullback `x ↦ T(a * x + b)` of a 1D distribution `T : 𝓓'((⊤ : Opens ℝ), ℂ)`
for `a ≠ 0` and `b : ℝ`, realized by scaling via `unitsEquivAut` and translating by `b / a`. -/
def affinePullback1D {a : ℝ} (ha : a ≠ 0) (b : ℝ) (T : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    𝓓'((⊤ : Opens ℝ), ℂ) :=
  let c : ℝ := b / a
  let P (K : Compacts ℝ) :
      𝓓^{⊤}_{K}(ℝ, ℝ) →L[ℝ] 𝓓^{⊤}_{K.map (· + c) (continuous_add_const c)}(ℝ, ℝ) :=
    let L : 𝓓^{⊤}_{K}(ℝ, ℝ) →ₗ[ℝ] 𝓓^{⊤}_{K.map (· + c) (continuous_add_const c)}(ℝ, ℝ) :=
      { toFun φ := ⟨fun y ↦ φ (y - c), φ.contDiff.comp (contDiff_id.sub contDiff_const),
          fun y hy ↦ Function.notMem_support.1 fun h ↦ hy <| by
            rw [Compacts.coe_map]; exact ⟨y - c, φ.support_subset h, sub_add_cancel y c⟩⟩
        map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
        map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
    { toLinearMap := L
      cont := by
        refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
          (ContDiffMapSupportedIn.withSeminorms ..) _ (.of_real fun i ↦ ?_)
        refine ⟨{i}, 1, fun φ ↦ ((L φ).seminorm_le_iff ℝ (by positivity) i).2 fun hi y _ ↦ ?_⟩
        rw [Finset.sup_singleton, one_mul]
        change ‖iteratedFDeriv ℝ i (fun z : ℝ ↦ (φ : ℝ → ℝ) (z - c)) y‖ ≤ _
        rw [iteratedFDeriv_comp_sub i c y]
        exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ hi }
  let trCLM : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) :=
    TestFunction.limitCLM ℝ
      (fun φ ↦ TauCeti.translateTestFunction (h := c) (mapsTo_univ _ _) φ)
      (fun K _ ↦ TestFunction.ofSupportedInCLM ℝ (subset_univ _) ∘L P K)
      (fun _ _ f ↦ by ext y; rw [TauCeti.translateTestFunction_apply]; rfl)
  trCLM.precompCompactConvergenceCLM ℂ
    (globalPullback (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)) T)

private lemma affinePullback1D_apply {a : ℝ} (ha : a ≠ 0) (b : ℝ) (T : 𝓓'((⊤ : Opens ℝ), ℂ))
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    affinePullback1D ha b T φ =
      globalPullback (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)) T
        (TauCeti.translateTestFunction (h := b / a) (mapsTo_univ _ _) φ) :=
  rfl

/-- Local Sobolev regularity `H^s_loc(ℝ)` is preserved under 1D affine pullbacks
`x ↦ u₀(a * x + b)` (`a ≠ 0`). -/
theorem memDistributionSobolevLoc_affinePullback1D {s a b : ℝ} (ha : a ≠ 0) (u₀ : 𝓢'(ℝ, ℂ))
    (hu₀ : MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)) :
    MemDistributionSobolevLoc s
      (affinePullback1D ha b (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)) := by
  let dil : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)
  let S : 𝓓'((⊤ : Opens ℝ), ℂ) :=
    globalPullback dil (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
  have hS : MemDistributionSobolevLoc s S := memDistributionSobolevLoc_globalPullback dil hu₀
  intro ψ
  let c : ℝ := b / a
  let ψ' : 𝓓((⊤ : Opens ℝ), ℝ) := TauCeti.translateTestFunction (h := c) (mapsTo_univ _ _) ψ
  have heq : realCutoffTempered ψ
      (affinePullback1D ha b (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)) =
      temperedCompSubConst c (realCutoffTempered ψ' S) := by
    ext φ
    rw [realCutoffTempered_apply, Distribution.complexPairing_apply,
      temperedCompSubConst_apply, realCutoffTempered_apply,
      Distribution.complexPairing_apply]
    have htest : ∀ L : ℂ →L[ℝ] ℝ,
        TauCeti.translateTestFunction (h := c) (mapsTo_univ _ _)
          (TestFunction.postcompCLM (𝕜 := ℝ) L (smulCutoffTest ψ φ)) =
        TestFunction.postcompCLM (𝕜 := ℝ) L
          (smulCutoffTest ψ' (φ.compSubConstCLM ℂ c)) := by
      intro L; ext y
      simp [ψ', TauCeti.translateTestFunction_apply,
        SchwartzMap.compSubConstCLM_apply, TestFunction.postcompCLM_apply]
    rw [affinePullback1D_apply, affinePullback1D_apply, htest Complex.reCLM, htest Complex.imCLM]
  rw [heq]; exact memSobolev_temperedCompSubConst c (hS ψ')

private lemma rpow_neg_half_mul_half_real (y r : ℝ) :
    (1 + y ^ 2) ^ (-r / 2) * (1 + y ^ 2) ^ (r / 2) = 1 := by
  rw [← Real.rpow_add (by positivity)]; simp [neg_div]

private lemma rpow_neg_half_mul_half_complex (y r : ℝ) :
    (((1 + y ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (((1 + y ^ 2) ^ (r / 2) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, rpow_neg_half_mul_half_real, Complex.ofReal_one]

/-- Tensor product of two `L²(ℝ)` functions lies in `L²(Spacetime1D)`. -/
private lemma memLp_prod_spacetime1D {h₁ h₂ : ℝ → ℂ}
    (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume) :
    MemLp (fun ξ : Spacetime1D ↦ h₁ ξ.ofLp.1 * h₂ ξ.ofLp.2) 2 volume := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hprod_meas : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ h₁ z.1 * h₂ z.2)
      (volume.prod volume) :=
    (hh₁.aestronglyMeasurable.comp_fst).mul (hh₂.aestronglyMeasurable.comp_snd)
  have hprod_mem : MemLp (fun z : ℝ × ℝ ↦ h₁ z.1 * h₂ z.2) 2 (volume.prod volume) := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
      (by norm_num) hprod_meas]
    have h1_lt : ∫⁻ x : ℝ, ‖h₁ x‖ₑ ^ (2 : ℝ) < ⊤ :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hh₁.aestronglyMeasurable).mp hh₁.eLpNorm_lt_top
    have h2_lt : ∫⁻ y : ℝ, ‖h₂ y‖ₑ ^ (2 : ℝ) < ⊤ :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hh₂.aestronglyMeasurable).mp hh₂.eLpNorm_lt_top
    have hton : ∫⁻ z : ℝ × ℝ, ‖h₁ z.1 * h₂ z.2‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) =
        (∫⁻ x : ℝ, ‖h₁ x‖ₑ ^ (2 : ℝ)) * ∫⁻ y : ℝ, ‖h₂ y‖ₑ ^ (2 : ℝ) := by
      rw [lintegral_prod _ (hprod_meas.eNorm.pow_const (2 : ℝ))]
      simp only [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
      simp_rw [lintegral_const_mul'' _ (hh₂.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
      rw [lintegral_mul_const'' _ (hh₁.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
    rw [ENNReal.toReal_ofNat, hton]; exact ENNReal.mul_lt_top h1_lt h2_lt
  have hmp_ofLp : MeasurePreserving (e : Spacetime1D → ℝ × ℝ) volume volume :=
    WithLp.volume_preserving_ofLp ℝ ℝ
  have hmem_map : MemLp (fun z : ℝ × ℝ ↦ h₁ z.1 * h₂ z.2) 2 (volume.map e) := by
    rw [hmp_ofLp.map_eq, Measure.volume_eq_prod]; exact hprod_mem
  exact (e.toHomeomorph.measurableEmbedding.memLp_map_measure_iff).mp hmem_map

/-- Stationary lift `u(x, t) ≡ u₀(x)` preserves `H^s_loc` regularity from `ℝ` to `Spacetime1D`. -/
theorem memDistributionSobolevLoc_stationaryLift1D {s : ℝ} (u₀ : 𝓢'(ℝ, ℂ))
    (hu₀ : MemDistributionSobolevLoc s (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)) :
    MemDistributionSobolevLoc s (stationaryLift1D u₀) := by
  intro ψ
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : Spacetime1D)
  let R : ℝ := max R₀ 1
  have hcoord_bound : ∀ p ∈ tsupport ψ,
      p.ofLp.1 ∈ Metric.closedBall (0 : ℝ) R ∧ p.ofLp.2 ∈ Metric.closedBall (0 : ℝ) R :=
    fun p hp ↦ mem_closedBall_coords_of_norm_le
      ((by simpa [dist_zero_right] using hR₀ hp : ‖p‖ ≤ R₀).trans (le_max_left R₀ 1))
      (le_trans zero_le_one (le_max_right R₀ 1))
  obtain ⟨χ₁_fun, hχ₁_cd, _, hχ₁_eq1, hχ₁_supp, _⟩ :=
    (isCompact_closedBall (0 : ℝ) R).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := (0 : ℝ)) (ε := R + 1)) (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨χ₂_fun, hχ₂_cd, _, hχ₂_eq1, hχ₂_supp, _⟩ :=
    (isCompact_closedBall (0 : ℝ) R).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := (0 : ℝ)) (ε := R + 1)) (Metric.closedBall_subset_ball (by linarith))
  let χ₁ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨χ₁_fun, hχ₁_cd, hχ₁_supp, fun _ _ ↦ trivial⟩
  let χ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨χ₂_fun, hχ₂_cd, hχ₂_supp, fun _ _ ↦ trivial⟩
  have hχ₁_one : ∀ x ∈ Metric.closedBall (0 : ℝ) R, χ₁ x = 1 := fun x hx ↦
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hχ₁_eq1 hx)))
  have hχ₂_one : ∀ t ∈ Metric.closedBall (0 : ℝ) R, χ₂ t = 1 := fun t ht ↦
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hχ₂_eq1 ht)))
  let v₁ : 𝓢'(ℝ, ℂ) :=
    realCutoffTempered χ₁ (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)
  have hv₁ : v₁.MemSobolev s 2 := hu₀ χ₁
  rw [memSobolev_two_iff_exists_fourier_rep] at hv₁
  obtain ⟨g₁, hg₁_loc, hg₁_rep, hg₁_mem⟩ := hv₁
  let v₂_s : 𝓢(ℝ, ℂ) := toSchwartzComplex χ₂
  let g₂_s : 𝓢(ℝ, ℂ) := 𝓕 v₂_s
  let g₂ : ℝ → ℂ := g₂_s
  have hg₂_loc : ∀ K : Set ℝ, IsCompact K → MemLp g₂ 2 (volume.restrict K) :=
    fun K _ ↦ (g₂_s.memLp 2 volume).restrict K
  have hg₂_mem : MemLp (fun ξ₂ : ℝ ↦ (1 + ‖ξ₂‖ ^ 2) ^ (|s| / 2) • g₂ ξ₂) 2 volume := by
    have hwt : (fun ξ₂ : ℝ ↦ (((1 + ‖ξ₂‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    refine ((SchwartzMap.smulLeftCLM ℂ
      (fun ξ₂ : ℝ ↦ (((1 + ‖ξ₂‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)) g₂_s).memLp 2 volume).ae_eq
      (.of_forall fun ξ₂ ↦ ?_)
    dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hwt]; simp [Complex.real_smul, g₂]
  have hH2 : MemLp (fun ξ : Spacetime1D ↦
      ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) • g₁ ξ.ofLp.1) *
        ((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) • g₂ ξ.ofLp.2)) 2 volume :=
    memLp_prod_spacetime1D hg₁_mem hg₂_mem
  let proj₁ : Spacetime1D →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (e : Spacetime1D →L[ℝ] ℝ × ℝ)
  let proj₂ : Spacetime1D →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (e : Spacetime1D →L[ℝ] ℝ × ℝ)
  let wInv : Spacetime1D → ℂ := fun ξ ↦
    (((1 + ‖proj₁ ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖proj₂ ξ‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ)
  have hwInv_tg : wInv.HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (((Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := ℝ) (-s / 2)).comp
          proj₁.hasTemperateGrowth).mul
        ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := ℝ) (-|s| / 2)).comp
          proj₂.hasTemperateGrowth))
  let G : Lp ℂ 2 (volume : Measure Spacetime1D) := hH2.toLp _
  let W_four : 𝓢'(Spacetime1D, ℂ) :=
    TemperedDistribution.smulLeftCLM ℂ wInv (G : 𝓢'(Spacetime1D, ℂ))
  let W : 𝓢'(Spacetime1D, ℂ) := 𝓕⁻ W_four
  have hW_four_rep : ∀ Φ : 𝓢(Spacetime1D, ℂ),
      (𝓕 W) Φ = ∫ ξ : Spacetime1D, Φ ξ • (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) := by
    intro Φ; change (𝓕 (𝓕⁻ W_four)) Φ = _
    rw [FourierTransform.fourier_fourierInv_eq]
    dsimp only [W_four]
    rw [TemperedDistribution.smulLeftCLM_apply_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hH2.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only; rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hwInv_tg]
    dsimp only [wInv, proj₁, proj₂, e]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_apply, Complex.real_smul, smul_eq_mul]
    have hc1 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.1‖ s
    have hc2 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.2‖ |s|
    calc ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
            Φ ξ) *
          ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * g₁ ξ.ofLp.1 *
            ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ) * g₂ ξ.ofLp.2))
        = Φ ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) *
            ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
              (((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
            ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
              (((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)) := by push_cast; ring
      _ = Φ ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) := by rw [hc1, hc2]; ring
  have hW : W.MemSobolev s 2 := by
    rw [memSobolev_two_iff_exists_fourier_rep]
    have hweight_prod : ∀ ξ : Spacetime1D,
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤
          (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) := fun ξ ↦ by
      have hsq : ‖ξ‖ ^ 2 = ‖ξ.ofLp.1‖ ^ 2 + ‖ξ.ofLp.2‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 ξ
      by_cases hs : 0 ≤ s
      · calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
            ≤ ((1 + ‖ξ.ofLp.1‖ ^ 2) * (1 + ‖ξ.ofLp.2‖ ^ 2)) ^ (s / 2) :=
              Real.rpow_le_rpow (by positivity)
                (by rw [hsq]; nlinarith [sq_nonneg ‖ξ.ofLp.1‖, sq_nonneg ‖ξ.ofLp.2‖]) (by linarith)
          _ = (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), abs_of_nonneg hs]
      · push Not at hs
        have h1 : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by rw [hsq]; linarith [sq_nonneg ‖ξ.ofLp.2‖]) (by linarith)
        have h2 : 1 ≤ (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) :=
          Real.one_le_rpow (by linarith [sq_nonneg ‖ξ.ofLp.2‖]) (by positivity)
        nlinarith [Real.rpow_pos_of_pos (show 0 < 1 + ‖ξ‖ ^ 2 by positivity) (s / 2)]
    refine ⟨fun ξ : Spacetime1D ↦ g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2, ?_, hW_four_rep, ?_⟩
    · intro K hK
      obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall (0 : Spacetime1D)
      let M : ℝ := max RK 1
      let B : Set ℝ := Metric.closedBall (0 : ℝ) M
      have hB_comp : IsCompact B := isCompact_closedBall 0 M
      have hsp_mem := memLp_prod_spacetime1D
        ((memLp_indicator_iff_restrict hB_comp.measurableSet.nullMeasurableSet).mpr
          (hg₁_loc B hB_comp))
        ((memLp_indicator_iff_restrict hB_comp.measurableSet.nullMeasurableSet).mpr
          (hg₂_loc B hB_comp))
      refine (hsp_mem.restrict K).ae_eq ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with ξ hξ
      have hb := mem_closedBall_coords_of_norm_le
        ((by simpa [dist_zero_right] using hRK hξ : ‖ξ‖ ≤ RK).trans (le_max_left RK 1))
        (le_trans zero_le_one (le_max_right RK 1))
      change B.indicator g₁ ξ.ofLp.1 * B.indicator g₂ ξ.ofLp.2 = g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2
      rw [Set.indicator_of_mem hb.1, Set.indicator_of_mem hb.2]
    · let wQuot : Spacetime1D → ℂ := fun ξ ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
          ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2)) : ℝ) : ℂ)
      have hwQuot_cont : Continuous wQuot := Complex.continuous_ofReal.comp
        (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
            Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
          (((continuous_const.add ((continuous_norm.comp e.continuous.fst).pow 2)).rpow_const
            fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
          ((continuous_const.add ((continuous_norm.comp e.continuous.snd).pow 2)).rpow_const
            fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')))
      have hprod_eq : (fun ξ : Spacetime1D ↦
          (1 + ‖ξ‖ ^ 2) ^ (s / 2) • (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2)) =
          fun ξ : Spacetime1D ↦ wQuot ξ *
            (((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) • g₁ ξ.ofLp.1) *
              ((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) • g₂ ξ.ofLp.2)) := by
        ext ξ; dsimp only [wQuot]; simp only [Complex.real_smul]
        have hc1 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.1‖ s
        have hc2 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.2‖ |s|
        calc (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2)
            = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) *
                ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
                  (((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
                ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
                  (((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)) := by
                rw [hc1, hc2, mul_one, mul_one]
          _ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
                  ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2)) : ℝ) : ℂ) *
                ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * g₁ ξ.ofLp.1 *
                  ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ) * g₂ ξ.ofLp.2)) := by
                push_cast; ring
      rw [hprod_eq]
      refine hH2.of_le_mul (c := 1)
        (hwQuot_cont.aestronglyMeasurable.mul hH2.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [wQuot]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right (hweight_prod ξ)
        (show 0 ≤ (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) by
          positivity)
      calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
            ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2))
          ≤ ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2)) *
              ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2)) := hmul
        _ = ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2)) *
              ((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2)) := by ring
        _ = 1 := by rw [rpow_neg_half_mul_half_real, rpow_neg_half_mul_half_real, mul_one]
  let ψ_s : 𝓢(Spacetime1D, ℂ) := toSchwartzComplex ψ
  have hcutoff_eq : realCutoffTempered ψ (stationaryLift1D u₀) =
      TemperedDistribution.smulLeftCLM ℂ (ψ_s : Spacetime1D → ℂ) W := by
    ext φ
    let Φ : 𝓢(Spacetime1D, ℂ) := SchwartzMap.smulLeftCLM ℂ (ψ_s : Spacetime1D → ℂ) φ
    have hψ_tg : (ψ_s : Spacetime1D → ℂ).HasTemperateGrowth := ψ_s.hasTemperateGrowth
    have hΦ_eq : ∀ p : Spacetime1D, Φ p = (ψ p : ℂ) * φ p := fun p ↦ by
      dsimp only [Φ]
      rw [SchwartzMap.smulLeftCLM_apply_apply hψ_tg, smul_eq_mul, toSchwartzComplex_apply]
    have hV : (⊤ : Opens (ℝ × ℝ)).carrier ⊆ (⊤ : Opens ℝ).carrier ×ˢ (⊤ : Opens ℝ).carrier := by
      simp
    let Ψ : 𝓓((⊤ : Opens (ℝ × ℝ)), ℂ) := e.transportTestFunction (mapsTo_univ _ _)
      (smulCutoffTest ψ φ)
    let Ψ_re : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM Ψ
    let Ψ_im : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM Ψ
    let η_test : 𝓓((⊤ : Opens ℝ), ℂ) :=
      constOneDistr1D.partialPairing hV Ψ_re + Complex.I • constOneDistr1D.partialPairing hV Ψ_im
    let η_s : 𝓢(ℝ, ℂ) := TestFunction.toSchwartzMapCLM ℝ η_test
    have hη_val : ∀ x : ℝ, η_s x = ∫ t : ℝ, Φ (e.symm (x, t)) := fun x ↦ by
      rw [TestFunction.toSchwartzMapCLM_apply]; dsimp only [η_test]
      rw [add_apply, smul_apply, Distribution.partialPairing_apply,
        Distribution.partialPairing_apply,
        constOneDistr1D_def, Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℂ)),
        Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℂ))]
      have h_int : ∀ (hsub : Set.MapsTo Prod.snd ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ))
          ((⊤ : Opens ℝ) : Set ℝ)) (χ_r : 𝓓((⊤ : Opens (ℝ × ℝ)), ℝ)), Integrable (fun t : ℝ ↦
          (TestFunction.sliceRight hsub χ_r x t) • (1 : ℂ)) volume := fun hsub χ_r ↦ by
        let s := TestFunction.sliceRight hsub χ_r x
        exact (s.continuous.integrable_of_hasCompactSupport s.hasCompactSupport).smul_const (1 : ℂ)
      rw [smul_eq_mul, ← integral_const_mul,
        ← integral_add (h_int _ Ψ_re) ((h_int _ Ψ_im).const_mul _)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [TestFunction.sliceRight_apply, Ψ_re, Ψ_im, TestFunction.postcompCLM_apply,
        Function.comp_apply, Ψ, ContinuousLinearEquiv.transportTestFunction_apply,
        smulCutoffTest_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.real_smul, mul_one, hΦ_eq]
      rw [mul_comm Complex.I, Complex.re_add_im]
    have hLHS : realCutoffTempered ψ (stationaryLift1D u₀) φ = v₁ η_s := by
      rw [realCutoffTempered_apply, stationaryLift1D,
        Distribution.complexPairing_transportCLM, Distribution.complexPairing_apply,
        Distribution.tensorProduct_apply, Distribution.tensorProduct_apply]
      change (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀).complexPairing
          (constOneDistr1D.partialPairing hV Ψ_re) + Complex.I *
          (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀).complexPairing
            (constOneDistr1D.partialPairing hV Ψ_im) =
        (realCutoffTempered χ₁ (TemperedDistribution.toDistribution (⊤ : Opens ℝ) u₀)) η_s
      rw [← smul_eq_mul, ← map_smul, ← map_add, realCutoffTempered_apply]
      congr 1; ext x; simp only [smulCutoffTest_apply]
      by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
      · rw [hχ₁_one x hx, Complex.ofReal_one, one_mul]
        exact (by dsimp only [η_s]; rw [TestFunction.toSchwartzMapCLM_apply] : η_s x =
          η_test x).symm
      · have h0 : η_s x = 0 := by
          rw [hη_val x]; refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
          have hm : e.symm (x, t) ∉ tsupport ψ := fun hmem ↦ hx (hcoord_bound _ hmem).1
          dsimp only
          rw [hΦ_eq, image_eq_zero_of_notMem_tsupport hm, Complex.ofReal_zero, zero_mul]; rfl
        change η_test x = (χ₁ x : ℂ) * η_s x
        have hη_eq : η_test x = η_s x :=
          (by dsimp only [η_s]; rw [TestFunction.toSchwartzMapCLM_apply] : η_s x = η_test x).symm
        rw [hη_eq, h0, mul_zero]
    rw [hLHS, TemperedDistribution.smulLeftCLM_apply_apply]
    change _ = W Φ
    have hW_eq : W Φ = (𝓕 W) (𝓕⁻ Φ) := by
      dsimp only [W]; rw [TemperedDistribution.fourierInv_apply,
        FourierTransform.fourier_fourierInv_eq]
    rw [hW_eq, hW_four_rep (𝓕⁻ Φ)]
    have hmp : MeasurePreserving (e.symm : ℝ × ℝ → Spacetime1D) volume volume :=
      WithLp.volume_preserving_toLp ℝ ℝ
    have hint_sp : Integrable (fun ξ : Spacetime1D ↦ (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2))
        volume := by
      have hFΦ_mem : MemLp (fun ξ : Spacetime1D ↦ wInv ξ * (𝓕⁻ Φ) ξ) 2 volume :=
        ((SchwartzMap.smulLeftCLM ℂ wInv (𝓕⁻ Φ)).memLp 2 volume).ae_eq (.of_forall fun ξ ↦ by
          dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hwInv_tg, smul_eq_mul])
      refine (hFΦ_mem.integrable_mul hH2).congr (.of_forall fun ξ ↦ ?_)
      dsimp only [wInv, proj₁, proj₂, e]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_apply, Complex.real_smul]
      have hc1 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.1‖ s
      have hc2 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.2‖ |s|
      calc ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
              (𝓕⁻ Φ) ξ) *
            ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * g₁ ξ.ofLp.1 *
              ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ) * g₂ ξ.ofLp.2))
          = (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) *
              ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
                (((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
              ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
                (((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)) := by push_cast; ring
        _ = (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) := by rw [hc1, hc2]; ring
    have hint_prod : Integrable (fun z : ℝ × ℝ ↦ (𝓕⁻ Φ) (e.symm z) * (g₁ z.1 * g₂ z.2))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr hint_sp
    have hcov : (∫ z : ℝ × ℝ, (𝓕⁻ Φ) (e.symm z) * (g₁ z.1 * g₂ z.2)) =
        ∫ ξ : Spacetime1D, (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) := by
      simpa [e] using hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding
        (fun ξ : Spacetime1D ↦ (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2))
    have hRHS_fub : (∫ ξ : Spacetime1D, (𝓕⁻ Φ) ξ • (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2)) =
        ∫ ξ₁ : ℝ, g₁ ξ₁ * ∫ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) * g₂ ξ₂ := by
      simp only [smul_eq_mul]
      rw [← hcov, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_prod]
      refine integral_congr_ae (.of_forall fun ξ₁ ↦ ?_)
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ξ₂ ↦ by dsimp only; ring)
    have hΦ_prod_int : Integrable (fun z : ℝ × ℝ ↦ Φ (e.symm z)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr Φ.integrable
    have hslice_eq : ∀ ξ₁ : ℝ,
        (∫ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) * g₂ ξ₂) = (𝓕⁻ η_s) ξ₁ := fun ξ₁ ↦ by
      let exp1 : ℝ → ℂ := fun x ↦ Complex.exp (((2 * Real.pi * (x * ξ₁) : ℝ) : ℂ) * Complex.I)
      let sliceFun : ℝ → ℂ := fun t ↦ ∫ x : ℝ, exp1 x * Φ (e.symm (x, t))
      have hint_exp1 : Integrable (fun z : ℝ × ℝ ↦ exp1 z.1 * Φ (e.symm z))
          (volume.prod volume) := by
        refine hΦ_prod_int.norm.mono' ?_ (.of_forall fun z ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
        exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.mul continuous_const))).mul
          continuous_const)).aestronglyMeasurable).mul
          ((Φ.continuous.comp e.symm.continuous).aestronglyMeasurable)
      have hsliceFun_int : Integrable sliceFun volume := hint_exp1.integral_prod_right
      have hfour_slice : ∀ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) =
          ∫ t : ℝ, Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) *
            sliceFun t := fun ξ₂ ↦ by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        have hcovΦ := hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding
          (fun p : Spacetime1D ↦
            Complex.exp (((2 * Real.pi * @inner ℝ Spacetime1D _ p (e.symm (ξ₁, ξ₂)) : ℝ) : ℂ) *
              Complex.I) • Φ p)
        have hint_p : Integrable (fun z : ℝ × ℝ ↦
            Complex.exp (((2 * Real.pi * (z.2 * ξ₂) : ℝ) : ℂ) * Complex.I) *
              (exp1 z.1 * Φ (e.symm z))) (volume.prod volume) := by
          refine hΦ_prod_int.norm.mono' ?_ (.of_forall fun z ↦ by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
              Complex.norm_exp_ofReal_mul_I, one_mul])
          exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_snd.mul continuous_const))).mul
            continuous_const)).aestronglyMeasurable).mul hint_exp1.aestronglyMeasurable
        have hcovΦ' : (∫ p : Spacetime1D,
            Complex.exp (((2 * Real.pi * @inner ℝ Spacetime1D _ p (e.symm (ξ₁, ξ₂)) : ℝ) : ℂ) *
              Complex.I) • Φ p) =
            ∫ z : ℝ × ℝ, Complex.exp (((2 * Real.pi * (z.2 * ξ₂) : ℝ) : ℂ) * Complex.I) *
              (exp1 z.1 * Φ (e.symm z)) ∂(volume.prod volume) := by
          rw [← hcovΦ, Measure.volume_eq_prod]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          have hinner : @inner ℝ Spacetime1D _ (e.symm z) (e.symm (ξ₁, ξ₂)) =
              z.1 * ξ₁ + z.2 * ξ₂ := by
            rw [WithLp.prod_inner_apply]; simp [e]; ring
          dsimp only; rw [hinner, smul_eq_mul]; dsimp only [exp1]
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hcovΦ', MeasureTheory.integral_prod_symm _ hint_p]
        exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [integral_const_mul])
      have hswap1 :
          (∫ ξ₂ : ℝ, (∫ t : ℝ,
              Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) * sliceFun t) *
              g₂ ξ₂) =
            ∫ t : ℝ, sliceFun t * (χ₂ t : ℂ) := by
        have hint_tξ : Integrable (fun p : ℝ × ℝ ↦
            Complex.exp (((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I) *
              sliceFun p.2 * g₂ p.1) (volume.prod volume) := by
          refine (((g₂_s.integrable (μ := volume)).norm.mul_prod hsliceFun_int.norm).mono' ?_
            (.of_forall fun p ↦ ?_))
          · exact (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_snd.mul continuous_fst))).mul
              continuous_const)).aestronglyMeasurable).mul
              hsliceFun_int.aestronglyMeasurable.comp_snd).mul
              g₂_s.continuous.aestronglyMeasurable.comp_fst
          · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
        have hLHS_id :
            (∫ ξ₂ : ℝ, (∫ t : ℝ,
                Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) * sliceFun t) *
                g₂ ξ₂) =
              ∫ ξ₂ : ℝ, ∫ t : ℝ,
                Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) *
                  sliceFun t * g₂ ξ₂ :=
          integral_congr_ae (.of_forall fun ξ₂ ↦ (integral_mul_const _ _).symm)
        rw [hLHS_id, MeasureTheory.integral_integral_swap hint_tξ]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        have hinv_t : (∫ ξ₂ : ℝ,
            Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) *
              sliceFun t * g₂ ξ₂) = sliceFun t * (𝓕⁻ g₂_s) t := by
          have hpull : (fun ξ₂ : ℝ ↦
              Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) *
                sliceFun t * g₂ ξ₂) =
              fun ξ₂ : ℝ ↦ sliceFun t *
                (Complex.exp (((2 * Real.pi * (ξ₂ * t) : ℝ) : ℂ) * Complex.I) * g₂ ξ₂) := by
            ext ξ₂; rw [mul_comm t ξ₂]; ring
          rw [hpull, integral_const_mul, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
          simp only [Real.inner_apply, smul_eq_mul]; rfl
        dsimp only; rw [hinv_t]
        have hft : (𝓕⁻ g₂_s) t = v₂_s t := by
          change (𝓕⁻ (𝓕 v₂_s)) t = v₂_s t; rw [FourierTransform.fourierInv_fourier_eq]
        rw [hft, toSchwartzComplex_apply]
      have hswap2 : (∫ t : ℝ, sliceFun t * (χ₂ t : ℂ)) = (𝓕⁻ η_s) ξ₁ := by
        obtain ⟨B, hB⟩ := (χ₂.contDiff.continuous.norm).bddAbove_range_of_hasCompactSupport
          (χ₂.hasCompactSupport.comp_left norm_zero)
        have hint_xt : Integrable (fun z : ℝ × ℝ ↦
            exp1 z.1 * Φ (e.symm z) * (χ₂ z.2 : ℂ)) (volume.prod volume) := by
          refine (hint_exp1.norm.mul_const B).mono' ?_ (.of_forall fun z ↦ ?_)
          · exact hint_exp1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable
              ((Complex.continuous_ofReal.comp χ₂.continuous).comp continuous_snd))
          · rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (hB (Set.mem_range_self z.2)) (norm_nonneg _)
        have hLHS_id : (∫ t : ℝ, sliceFun t * (χ₂ t : ℂ)) =
            ∫ t : ℝ, ∫ x : ℝ, exp1 x * Φ (e.symm (x, t)) * (χ₂ t : ℂ) :=
          integral_congr_ae (.of_forall fun t ↦ (integral_mul_const _ _).symm)
        rw [hLHS_id, ← MeasureTheory.integral_prod_symm _ hint_xt,
          MeasureTheory.integral_prod _ hint_xt, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        have hinner_x : (∫ t : ℝ, exp1 x * Φ (e.symm (x, t)) * (χ₂ t : ℂ)) =
            exp1 x * η_s x := by
          have hpull : (fun t : ℝ ↦ exp1 x * Φ (e.symm (x, t)) * (χ₂ t : ℂ)) =
              fun t : ℝ ↦ exp1 x * ((χ₂ t : ℂ) * Φ (e.symm (x, t))) := funext fun t ↦ by ring
          rw [hpull, integral_const_mul, hη_val x]; congr 1
          refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
          by_cases hm : e.symm (x, t) ∈ tsupport ψ
          · rw [hχ₂_one t (hcoord_bound _ hm).2, Complex.ofReal_one, one_mul]
          · rw [hΦ_eq, image_eq_zero_of_notMem_tsupport hm, Complex.ofReal_zero, zero_mul, mul_zero]
        dsimp only; rw [hinner_x, smul_eq_mul, Real.inner_apply]
      calc (∫ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) * g₂ ξ₂)
          = ∫ ξ₂ : ℝ, (∫ t : ℝ,
              Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) * sliceFun t) *
              g₂ ξ₂ :=
            integral_congr_ae (.of_forall fun ξ₂ ↦ by dsimp only; rw [hfour_slice ξ₂])
        _ = ∫ t : ℝ, sliceFun t * (χ₂ t : ℂ) := hswap1
        _ = (𝓕⁻ η_s) ξ₁ := hswap2
    rw [hRHS_fub]
    have hfin : (∫ ξ₁ : ℝ, g₁ ξ₁ * ∫ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) * g₂ ξ₂) =
        ∫ ξ₁ : ℝ, (𝓕⁻ η_s) ξ₁ • g₁ ξ₁ :=
      integral_congr_ae (.of_forall fun ξ₁ ↦ by
        dsimp only; rw [hslice_eq ξ₁, smul_eq_mul, mul_comm])
    rw [hfin, ← hg₁_rep, TemperedDistribution.fourier_apply, FourierTransform.fourier_fourierInv_eq]
  rw [hcutoff_eq]; exact hW.smulLeftCLM ψ_s

/-- Scalar multiplication commutes with `stationaryLift1D`. -/
lemma stationaryLift1D_smul (c : ℂ) (u₀ : 𝓢'(ℝ, ℂ)) :
    stationaryLift1D (c • u₀) = c • stationaryLift1D u₀ := by
  unfold stationaryLift1D
  rw [map_smul, Distribution.smul_tensorProduct]
  ext φ; simp [Distribution.transportCLM_apply]

end AnomalousWave1D

end Papers.arxiv_2302_13772
