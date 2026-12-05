module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subrata Dey, S Ghorai, Malay Banerjee,
   "Analytical detection of stationary and dynamic patterns in a prey-predator model with
   reproductive Allee effect in prey growth", arXiv:2302.02582v1,
   https://arxiv.org/abs/2302.02582, DOI: https://doi.org/10.1007/s00285-023-01957-x. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_02582/README.md.
-/

public import PaperLib.Analysis.ODE.TravelingWaveWedge.HuangWedge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2302_02582.TravelingWaveLyapunov

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Traveling-Wave Wedge Geometry, Speed Thresholds, and Heteroclinic Orbits (§5.1)

Formalization of Section 5.1 (`\label{TRWS}`, lines 786–945) of Subrata Dey, S Ghorai, and Malay
Banerjee (`arXiv:2302.02582v1`): `(24)` ↔ `(25)` equivalence, Proposition 2,
Huang's wedge `Σ` and `C₄` boundary repair, Proposition 3(i) heteroclinic existence with joint
rational witness and unconditional counterexample, Proposition 3(ii) subcritical nonexistence, and
§5.1.1 Jacobians `J(ℰ₁)` and `J(ℰ_*)` with eigenvalue characterization of `minWaveSpeed`.

## Main declarations

* Equivalence & bounds: `IsTravelingWaveProfile`, `isTravelingWaveProfile_iff`, `travWaveCoordMap`,
  `travWaveCoordMap_def`, `travWaveCoordMap_apply`, `hasDerivAt_travWaveField_of_profile`,
  `isTravelingWaveProfile_of_travWaveField`, `travWaveField_equilibrium₁`,
  `travWaveField_equilibriumCoexist`, `reactionF₂_bounds_of_pos`, `reactionF₂_bounds_lt_axialRoot₁`.
* Comparison manifold & wedge: `travWaveUpperGraph`, `travWaveUpperGraph_apply`,
  `travWaveUpperGraph_zero`, `exists_linearComparison_stableManifold`, `travWaveWedge`,
  `travWaveWedge_def`, `mem_travWaveWedge_iff`, `travWaveWedge_boundary_subsets`,
  `huangWedgeC₄_printed_typo_witness`.
* Proposition 3(i)–(ii): `exists_heteroclinic_travelingWave`, `exists_travWave_rational_witness`,
  `exists_heteroclinic_travelingWave_rational`, `not_exists_heteroclinic_travWave_counterexample`,
  `not_exists_subcritical_travWaveProfile`, `travWave_predator_eq_zero_of_subcritical`,
  `not_exists_subcritical_travWaveTrajectory`.
* Jacobians & eigenvalues (§5.1.1): `travWaveMatrixCLM`, `travWaveMatrixCLM_apply`,
  `hasFDerivAt_travWaveField`, `hasFDerivAt_travWaveField_equilibrium₁`,
  `travWaveJacobianE₁_entries_sign`, `det_sub_travWaveJacobianE₁`,
  `travWaveJacobianE₁_eigenvalues_real_iff`, `hasFDerivAt_travWaveField_equilibriumCoexist`.

## Source correspondence & errata

* `main.tex` (`arXiv:2302.02582v1`), §5.1 (lines 786–945): `C₄`
  (L853) prints `0 ≤ Y` overlapping `B₄` (`X' < 0`), repaired to `Y ≤ 0`; Proposition 3(i) (L859)
  omits wedge/dissipation hypotheses, disproved at `(9/2, 1, 15/32, 1/4, 2, 1, 4)`; `J(ℰ₁)` (L872)
  has `(3, 2)` entry `d j₃`, and `J(ℰ_*)` (L883) has `+ u_* v_* / D_*²` in `(1, 0)`.
-/

public section

open Filter Set Topology

noncomputable section

namespace Papers.arxiv_2302_02582

/-! ### 1. Second-Order Profile Equivalence, Steady States, and Predator Growth Bounds -/

private lemma hasDerivAt_travWave_coords {σ η α β γ c d : ℝ} {Φ : ℝ → ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (hΦ : HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) :
    HasDerivAt (fun s ↦ (Φ s).1) (c ^ 2 * ((Φ t).1 - (Φ t).2.1)) t ∧
      HasDerivAt (fun s ↦ (Φ s).2.1) (reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1) t ∧
      HasDerivAt (fun s ↦ (Φ s).2.2.1) ((c ^ 2 / d) * ((Φ t).2.2.1 - (Φ t).2.2.2)) t ∧
      HasDerivAt (fun s ↦ (Φ s).2.2.2) (reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1) t := by
  rw [travWaveField_apply] at hΦ
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hΦ
  have h3 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hΦ,
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h2,
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h3,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h3⟩

/-- Global `C²` traveling-wave profile solving `(24)` (`main.tex`, lines 792–798). -/
def IsTravelingWaveProfile (σ η α β γ c d : ℝ) (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ : ℝ, c * deriv U ξ = deriv (deriv U) ξ + reactionF₁ σ η α β (U ξ) (V ξ)) ∧
    (∀ ξ : ℝ, c * deriv V ξ = d * deriv (deriv V) ξ + reactionF₂ α β γ (U ξ) (V ξ))

/-- Characterization of `IsTravelingWaveProfile`. -/
@[simp] theorem isTravelingWaveProfile_iff (σ η α β γ c d : ℝ) (U V : ℝ → ℝ) :
    IsTravelingWaveProfile σ η α β γ c d U V ↔ ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀ ξ : ℝ, c * deriv U ξ = deriv (deriv U) ξ + reactionF₁ σ η α β (U ξ) (V ξ)) ∧
      (∀ ξ : ℝ, c * deriv V ξ = d * deriv (deriv V) ξ + reactionF₂ α β γ (U ξ) (V ξ)) := by rfl

/-- Coordinate map `(X, Y, W, Z)` from `(U, V)` to `travWaveField` (`main.tex`, lines 806–810). -/
def travWaveCoordMap (c d : ℝ) (U V : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (U (c * t), U (c * t) - deriv U (c * t) / c, V (c * t), V (c * t) - d * deriv V (c * t) / c)

/-- Function-level unfolding of `travWaveCoordMap`. -/
theorem travWaveCoordMap_def (c d : ℝ) (U V : ℝ → ℝ) :
    travWaveCoordMap c d U V = fun t ↦ (U (c * t), U (c * t) - deriv U (c * t) / c,
      V (c * t), V (c * t) - d * deriv V (c * t) / c) := by rfl

/-- Pointwise evaluation of `travWaveCoordMap`. -/
@[simp] theorem travWaveCoordMap_apply (c d : ℝ) (U V : ℝ → ℝ) (t : ℝ) :
    travWaveCoordMap c d U V t = (U (c * t), U (c * t) - deriv U (c * t) / c,
      V (c * t), V (c * t) - d * deriv V (c * t) / c) := by rfl

/-- **Forward correspondence `(24) → (25)`** (`main.tex`, lines 806–816). -/
theorem hasDerivAt_travWaveField_of_profile {σ η α β γ c d : ℝ} {U V : ℝ → ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (hUV : IsTravelingWaveProfile σ η α β γ c d U V) :
    (∀ t : ℝ, HasDerivAt (travWaveCoordMap c d U V)
      (travWaveField σ η α β γ c d (travWaveCoordMap c d U V t)) t) ∧
      (∀ ξ : ℝ, (travWaveCoordMap c d U V (ξ / c)).1 = U ξ ∧
        (travWaveCoordMap c d U V (ξ / c)).2.2.1 = V ξ) := by
  obtain ⟨hU_cd, hV_cd, hU_ode, hV_ode⟩ := (isTravelingWaveProfile_iff _ _ _ _ _ _ _ U V).mp hUV
  refine ⟨fun t ↦ ?_, fun ξ ↦ ?_⟩
  · rw [travWaveCoordMap_def, travWaveField_def]
    exact ODE.hasDerivAt_travWave4DField_of_secondOrder hc hd hU_cd hV_cd hU_ode hV_ode t
  · rw [travWaveCoordMap_apply, mul_div_cancel₀ ξ hc]; exact ⟨rfl, rfl⟩

/-- **Backward correspondence `(25) → (24)`** (`main.tex`, lines 806–816). -/
theorem isTravelingWaveProfile_of_travWaveField {σ η α β γ c d : ℝ}
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t)
    (hden : ∀ t : ℝ, α + (Φ t).1 + β * (Φ t).2.2.1 ≠ 0) :
    let U : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).1; let V : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).2.2.1
    IsTravelingWaveProfile σ η α β γ c d U V ∧ travWaveCoordMap c d U V = Φ := by
  intro U V
  have hΦ' : ∀ t, HasDerivAt Φ
      (ODE.travWave4DField (reactionF₁ σ η α β) (reactionF₂ α β γ) c d (Φ t)) t := by
    simpa only [travWaveField_def] using hΦ
  have hΦ_c : Continuous Φ := continuous_iff_continuousAt.mpr fun t ↦ (hΦ t).continuousAt
  have hX_c : Continuous (fun t ↦ (Φ t).1) := continuous_fst.comp hΦ_c
  have hW_c : Continuous (fun t ↦ (Φ t).2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hΦ_c))
  have hD_c : Continuous (fun t ↦ α + (Φ t).1 + β * (Φ t).2.2.1) :=
    (continuous_const.add hX_c).add (continuous_const.mul hW_c)
  have hF₁_c : Continuous (fun t ↦ reactionF₁ σ η α β (Φ t).1 (Φ t).2.2.1) := by
    simp only [reactionF₁_apply]; exact (((continuous_const.mul (hX_c.pow 2)).mul
      (continuous_const.sub hX_c)).sub (continuous_const.mul hX_c)).sub
      ((hX_c.mul hW_c).div hD_c hden)
  have hF₂_c : Continuous (fun t ↦ reactionF₂ α β γ (Φ t).1 (Φ t).2.2.1) := by
    simp only [reactionF₂_apply]
    exact (((continuous_const.mul hX_c).mul hW_c).div hD_c hden).sub hW_c
  obtain ⟨hU_cd, hV_cd, hU_ode, hV_ode⟩ :=
    ODE.secondOrder_of_hasDerivAt_travWave4DField hc hd hΦ' hF₁_c hF₂_c
  refine ⟨(isTravelingWaveProfile_iff _ _ _ _ _ _ _ U V).mpr ⟨hU_cd, hV_cd, hU_ode, hV_ode⟩, ?_⟩
  funext t
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / c) (1 / c) (c * t) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id' (c * t)).div_const c
  have hct : c * t / c = t := mul_div_cancel_left₀ t hc
  obtain ⟨hX_d, _, hW_d, _⟩ := hasDerivAt_travWave_coords (hΦ t)
  have hdU : HasDerivAt U (c * ((Φ t).1 - (Φ t).2.1)) (c * t) :=
    (((hct ▸ hX_d).comp (c * t) hdiv).congr_deriv (by field_simp [hc]) :
      HasDerivAt ((fun s ↦ (Φ s).1) ∘ fun x ↦ x / c) _ (c * t))
  have hdV : HasDerivAt V ((c / d) * ((Φ t).2.2.1 - (Φ t).2.2.2)) (c * t) :=
    (((hct ▸ hW_d).comp (c * t) hdiv).congr_deriv (by field_simp [hc, hd]) :
      HasDerivAt ((fun s ↦ (Φ s).2.2.1) ∘ fun x ↦ x / c) _ (c * t))
  rw [travWaveCoordMap_apply, hdU.deriv, hdV.deriv]; dsimp only [U, V]; rw [hct]
  exact Prod.ext rfl (Prod.ext (by field_simp [hc]; ring)
    (Prod.ext rfl (by field_simp [hc, hd]; ring)))

private lemma axialRoot₁_props {σ η : ℝ} (hη : 0 < η) (hAllee : 4 * η < σ) :
    0 < σ ∧ 1 / 2 < axialRoot₁ σ η ∧ 0 < axialRoot₁ σ η ∧
      σ * axialRoot₁ σ η * (1 - axialRoot₁ σ η) - η = 0 := by
  have hσ : 0 < σ := by linarith
  have hdisc : 0 < σ ^ 2 - 4 * σ * η := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (σ ^ 2 - 4 * σ * η) := Real.sqrt_pos.mpr hdisc
  have hhalf : 1 / 2 < axialRoot₁ σ η := by
    rw [axialRoot₁_def, div_lt_div_iff₀ two_pos (by positivity)]; linarith
  set S : ℝ := Real.sqrt (σ ^ 2 - 4 * σ * η)
  have hsq : S ^ 2 = σ ^ 2 - 4 * σ * η := Real.sq_sqrt hdisc.le
  refine ⟨hσ, hhalf, (by norm_num : (0 : ℝ) < 1 / 2).trans hhalf, ?_⟩; rw [axialRoot₁_def]
  calc σ * ((σ + S) / (2 * σ)) * (1 - (σ + S) / (2 * σ)) - η
      = (σ ^ 2 - 4 * σ * η - S ^ 2) / (4 * σ) := by field_simp [hσ.ne']; ring
    _ = 0 := by rw [hsq, sub_self, zero_div]

/-- `travWaveEquilibrium₁ σ η` is an equilibrium of `travWaveField` (`main.tex`, line 820). -/
theorem travWaveField_equilibrium₁ {σ η α β γ c d : ℝ} (hσ : 0 < σ) (hdisc : 4 * η ≤ σ) :
    travWaveField σ η α β γ c d (travWaveEquilibrium₁ σ η) = (0, 0, 0, 0) := by
  rw [travWaveEquilibrium₁_eq, travWaveField_apply, reactionF₁_apply, reactionF₂_apply]
  set S : ℝ := Real.sqrt (σ ^ 2 - 4 * σ * η)
  have hsq : S ^ 2 = σ ^ 2 - 4 * σ * η := Real.sq_sqrt (by nlinarith)
  have hu₁ : σ * (axialRoot₁ σ η) ^ 2 * (1 - axialRoot₁ σ η) - η * axialRoot₁ σ η = 0 := by
    rw [axialRoot₁_def]
    calc σ * ((σ + S) / (2 * σ)) ^ 2 * (1 - (σ + S) / (2 * σ)) - η * ((σ + S) / (2 * σ))
        = (σ + S) * (σ ^ 2 - 4 * σ * η - S ^ 2) / (8 * σ ^ 2) := by field_simp [hσ.ne']; ring
      _ = 0 := by rw [hsq, sub_self, mul_zero, zero_div]
  simp [hu₁]

/-- `travWaveEquilibriumCoexist uStar vStar` is an equilibrium of `travWaveField` (`main.tex`,
line 820). -/
theorem travWaveField_equilibriumCoexist {σ η α β γ c d uStar vStar : ℝ}
    (hE : IsTemporalEquilibrium σ η α β γ (uStar, vStar)) :
    travWaveField σ η α β γ c d (travWaveEquilibriumCoexist uStar vStar) = (0, 0, 0, 0) := by
  rw [isTemporalEquilibrium_iff, temporalField_apply, Prod.mk.injEq] at hE
  rw [travWaveEquilibriumCoexist_eq, travWaveField_apply, hE.2.2.1, hE.2.2.2]; simp

/-- Predator reaction bounds `-W < F₂(X, W) < (γ - 1) W` for `0 < X, W` (`main.tex`, line 821). -/
theorem reactionF₂_bounds_of_pos {α β γ X W : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hX : 0 < X) (hW : 0 < W) :
    -W < reactionF₂ α β γ X W ∧ reactionF₂ α β γ X W < (γ - 1) * W := by
  rw [reactionF₂_apply]
  have hbw : 0 ≤ β * W := mul_nonneg hβ hW.le
  have hden : 0 < α + X + β * W := by linarith
  have hlo : 0 < γ * X * W / (α + X + β * W) := div_pos (mul_pos (mul_pos hγ hX) hW) hden
  have hhi : γ * X * W / (α + X + β * W) < γ * W := by
    rw [div_lt_iff₀ hden]; linarith [mul_pos (mul_pos hγ hW) (show 0 < α + β * W by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- Sharpened predator bounds on `0 < X < axialRoot₁ σ η` and `0 < W` (`main.tex`, line 821). -/
theorem reactionF₂_bounds_lt_axialRoot₁ {σ η α β γ X W : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hγ : 0 < γ) (hX : 0 < X) (hXu : X < axialRoot₁ σ η)
    (hW : 0 < W) :
    -W < reactionF₂ α β γ X W ∧
      reactionF₂ α β γ X W < (γ * axialRoot₁ σ η / (α + axialRoot₁ σ η) - 1) * W ∧
      reactionF₂ α β γ X W < (γ - 1) * W := by
  obtain ⟨hlo, hhi⟩ := reactionF₂_bounds_of_pos hα hβ hγ hX hW
  refine ⟨hlo, ?_, hhi⟩; rw [reactionF₂_apply]
  have hu₁ : 0 < axialRoot₁ σ η := hX.trans hXu
  have hbw : 0 ≤ β * W := mul_nonneg hβ hW.le
  have hfrac : γ * X * W / (α + X + β * W) < γ * axialRoot₁ σ η * W / (α + axialRoot₁ σ η) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith [mul_pos (mul_pos (mul_pos hγ hW) hα) (sub_pos.mpr hXu),
      mul_nonneg (mul_nonneg (mul_nonneg hγ.le hW.le) hu₁.le) hbw]
  linarith [show γ * axialRoot₁ σ η / (α + axialRoot₁ σ η) * W =
    γ * axialRoot₁ σ η * W / (α + axialRoot₁ σ η) by ring]

/-! ### 2. Planar Linear Comparison System `(26)` and Stable Manifold Graph (Proposition 2) -/

/-- Upper wedge boundary graph `ζ(W) = ODE.huangWedgeSlope c d * W` (`main.tex`, line 842). -/
def travWaveUpperGraph (c d W : ℝ) : ℝ := ODE.huangWedgeSlope c d * W

/-- Pointwise evaluation of `travWaveUpperGraph`. -/
@[simp] theorem travWaveUpperGraph_apply (c d W : ℝ) :
    travWaveUpperGraph c d W = ODE.huangWedgeSlope c d * W := by rfl

/-- Boundary value `ζ(0) = 0` (`main.tex`, line 842). -/
theorem travWaveUpperGraph_zero (c d : ℝ) : travWaveUpperGraph c d 0 = 0 := by
  rw [travWaveUpperGraph_apply, mul_zero]

/-- **Proposition 2 and upper-wedge graph parameterization** (`main.tex`, lines 828–843). -/
theorem exists_linearComparison_stableManifold {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ W₁ Z₁ : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s ↦ (W₁ s, Z₁ s))
        (ODE.huangLinearWedgeField c d (W₁ t, Z₁ t)) t) ∧
      StrictAnti W₁ ∧ StrictAnti Z₁ ∧ (∀ t : ℝ, 0 < W₁ t ∧ W₁ t < Z₁ t) ∧
      Tendsto (fun t ↦ (W₁ t, Z₁ t)) atTop (𝓝 (0, 0)) ∧
      Tendsto W₁ atBot atTop ∧ Tendsto Z₁ atBot atTop ∧
      (∀ t : ℝ, Z₁ t = travWaveUpperGraph c d (W₁ t)) ∧
      (∀ W > 0, ∃! t : ℝ, W₁ t = W ∧ Z₁ t = travWaveUpperGraph c d W) := by
  obtain ⟨hode, ⟨hW_anti, hZ_anti⟩, hpos, htop, ⟨hW_bot, hZ_bot⟩, _⟩ :=
    ODE.huangLinearWedge_stableManifold hc hd zero_lt_one
  let lam := ODE.huangWedgeEigenval c d
  let W₁ : ℝ → ℝ := fun t ↦ 1 * Real.exp (lam * t)
  let Z₁ : ℝ → ℝ := fun t ↦ ODE.huangWedgeSlope c d * 1 * Real.exp (lam * t)
  have hlam : lam < 0 := ODE.huangWedgeEigenval_neg hc hd
  have hgraph : ∀ t : ℝ, Z₁ t = travWaveUpperGraph c d (W₁ t) := fun t ↦ by
    rw [travWaveUpperGraph_apply]; dsimp only [W₁, Z₁]; ring
  refine ⟨W₁, Z₁, hode, hW_anti, hZ_anti, hpos, htop, hW_bot, hZ_bot, hgraph,
    fun W hW ↦ ⟨Real.log W / lam, ?_, fun s hs ↦ ?_⟩⟩
  · have hWt : W₁ (Real.log W / lam) = W := by
      dsimp only [W₁]; rw [one_mul, mul_div_cancel₀ _ hlam.ne, Real.exp_log hW]
    exact ⟨hWt, by rw [hgraph, hWt]⟩
  · have hsW : Real.exp (lam * s) = W := by simpa [W₁] using hs.1
    exact (eq_div_iff hlam.ne).mpr
      (by linarith [show lam * s = Real.log W by rw [← hsW, Real.log_exp]])

/-! ### 3. Wedge Region `Σ`, Boundary Faces, and `C₄` Sign-Typo Witness -/

/-- Four-dimensional wedge `Σ = ODE.huangWedge (axialRoot₁ σ η) m` (`main.tex`, line 845). -/
def travWaveWedge (σ η c d : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  ODE.huangWedge (axialRoot₁ σ η) (ODE.huangWedgeSlope c d)

/-- Unfolding of `travWaveWedge`. -/
theorem travWaveWedge_def (σ η c d : ℝ) :
    travWaveWedge σ η c d = ODE.huangWedge (axialRoot₁ σ η) (ODE.huangWedgeSlope c d) := by rfl

/-- Membership characterization for `travWaveWedge`. -/
@[simp] theorem mem_travWaveWedge_iff {σ η c d : ℝ} {p : ℝ × ℝ × ℝ × ℝ} :
    p ∈ travWaveWedge σ η c d ↔ 0 ≤ p.1 ∧ p.1 ≤ axialRoot₁ σ η ∧ 0 ≤ p.2.2.1 ∧
      p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ travWaveUpperGraph c d p.2.2.1 := by
  rw [travWaveWedge_def, ODE.mem_huangWedge_iff, travWaveUpperGraph_apply]

/-- Boundary face inclusions `B₁..B₄, C₃..C₅ ⊆ travWaveWedge` (`main.tex`, lines 847–855). -/
theorem travWaveWedge_boundary_subsets {σ η α β γ c d : ℝ}
    (hη : 0 < η) (hAllee : 4 * η < σ) (hc : 0 < c) (hd : 0 < d) :
    let u₁ := axialRoot₁ σ η; let m := ODE.huangWedgeSlope c d; let W := travWaveWedge σ η c d
    ODE.huangWedgeB₁ u₁ m ⊆ W ∧ ODE.huangWedgeB₂ u₁ ⊆ W ∧ ODE.huangWedgeB₃ u₁ m ⊆ W ∧
      ODE.huangWedgeB₄ m ⊆ W ∧ ODE.huangWedgeC₃ u₁ m ⊆ W ∧ ODE.huangWedgeC₄ m ⊆ W ∧
      ODE.huangWedgeC₅ u₁ ⊆ W ∧ Disjoint (ODE.huangWedgeB₃ u₁ m) (ODE.huangWedgeC₃ u₁ m) ∧
      (∀ p ∈ ODE.huangWedgeB₃ u₁ m, 0 < (travWaveField σ η α β γ c d p).1) ∧
      (∀ p ∈ ODE.huangWedgeC₃ u₁ m, (travWaveField σ η α β γ c d p).1 ≤ 0) := by
  intro u₁ m W; obtain ⟨_, _, hu₁_pos, _⟩ := axialRoot₁_props hη hAllee
  have hm_half : 1 / 2 ≤ m := by linarith [ODE.one_lt_huangWedgeSlope hc hd]
  dsimp only [W]; rw [travWaveWedge_def]
  refine ⟨ODE.huangWedgeB₁_subset_huangWedge hm_half, ODE.huangWedgeB₂_subset_huangWedge hm_half,
    ODE.huangWedgeB₃_subset_huangWedge hu₁_pos.le, ODE.huangWedgeB₄_subset_huangWedge hu₁_pos.le,
    ODE.huangWedgeC₃_subset_huangWedge hu₁_pos.le, ODE.huangWedgeC₄_subset_huangWedge hu₁_pos.le,
    ODE.huangWedgeC₅_subset_huangWedge,
    Set.disjoint_left.mpr fun p hpB hpC ↦ by linarith [hpB.2.1, hpC.2.1],
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [travWaveField_apply, hp.1]; exact mul_pos (sq_pos_of_pos hc) (sub_pos.mpr hp.2.1)
  · rw [travWaveField_apply, hp.1]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (sub_nonpos.mpr hp.2.1)

/-- **Discrepancy witness and repair for boundary face `C₄`** (`main.tex`, line 853). -/
theorem huangWedgeC₄_printed_typo_witness {σ η α β γ c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    let m := ODE.huangWedgeSlope c d
    let printedC₄ : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.1 = 0 ∧ 0 ≤ p.2.1 ∧ 0 < p.2.2.1 / 2 ∧
      p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1}
    ODE.huangWedgeB₄ m ⊂ printedC₄ ∧ (ODE.huangWedgeB₄ m).Nonempty ∧
      (∀ p ∈ ODE.huangWedgeB₄ m, (travWaveField σ η α β γ c d p).1 < 0) ∧
      Disjoint (ODE.huangWedgeB₄ m) (ODE.huangWedgeC₄ m) ∧
      ODE.huangWedgeB₄ m ∪ ODE.huangWedgeC₄ m =
        {p | p.1 = 0 ∧ 0 < p.2.2.1 / 2 ∧ p.2.2.1 / 2 ≤ p.2.2.2 ∧ p.2.2.2 ≤ m * p.2.2.1} ∧
      (∀ p ∈ ODE.huangWedgeC₄ m, 0 ≤ (travWaveField σ η α β γ c d p).1) := by
  intro m printedC₄; have hm_gt : 1 < m := ODE.one_lt_huangWedgeSlope hc hd
  refine ⟨⟨fun p hp ↦ ⟨hp.1, hp.2.1.le, hp.2.2⟩, fun hsub ↦ ?_⟩,
    ⟨(0, 1, 1, 1), ODE.mem_huangWedgeB₄_iff.mpr ⟨rfl, zero_lt_one, by norm_num, by norm_num,
      by linarith⟩⟩,
    fun p hp ↦ ?_, Set.disjoint_left.mpr fun p hpB hpC ↦ by linarith [hpB.2.1, hpC.2.1],
    Set.ext fun p ↦ ?_, fun p hp ↦ ?_⟩
  · have hmem : (0, 0, 1, 1) ∈ printedC₄ := ⟨rfl, le_rfl, by norm_num, by norm_num, by linarith⟩
    linarith [(ODE.mem_huangWedgeB₄_iff.mp (hsub hmem)).2.1]
  · rw [travWaveField_apply, hp.1, zero_sub, mul_neg]
    exact neg_lt_zero.mpr (mul_pos (sq_pos_of_pos hc) hp.2.1)
  · simp only [Set.mem_union, ODE.mem_huangWedgeB₄_iff, ODE.mem_huangWedgeC₄_iff]
    exact ⟨by rintro (h | h) <;> exact ⟨h.1, h.2.2⟩, fun ⟨hx, hw⟩ ↦
      (lt_or_ge 0 p.2.1).imp (fun hy ↦ ⟨hx, hy, hw⟩) (fun hy ↦ ⟨hx, hy, hw⟩)⟩
  · rw [travWaveField_apply, hp.1, zero_sub]
    exact mul_nonneg (sq_nonneg c) (neg_nonneg.mpr hp.2.1)

/-! ### 4. Supercritical Heteroclinic Waves, Rational Witness, and Rational Counterexample -/

private lemma reactionF₁_left_pos {σ η α β a Wmax W : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) (hW : 0 ≤ W) (hWle : W ≤ Wmax)
    (ha_pos : Wmax / (α + a + β * Wmax) < axialPoly σ η a) :
    0 < reactionF₁ σ η α β a W := by
  rw [reactionF₁_apply]; rw [axialPoly_apply] at ha_pos
  have hfrac : W / (α + a + β * W) ≤ Wmax / (α + a + β * Wmax) := by
    rw [div_le_div_iff₀ (by linarith [mul_nonneg hβ.le hW])
      (by linarith [mul_nonneg hβ.le (hW.trans hWle)])]
    linarith [mul_nonneg (add_pos hα ha).le (sub_nonneg.mpr hWle)]
  calc 0 < a * (σ * a * (1 - a) - η - W / (α + a + β * W)) := mul_pos ha (by linarith)
    _ = (σ * a ^ 2 * (1 - a) - η * a) - a * W / (α + a + β * W) := by ring

private lemma reactionF₁_bot_pos {σ η α β a u₁ X : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hau : a < u₁) (hu₁_eq : σ * u₁ * (1 - u₁) - η = 0)
    (hPa_pos : 0 < σ * a * (1 - a) - η) (hXa : a ≤ X) (hXu : X < u₁) :
    0 < reactionF₁ σ η α β X 0 := by
  rw [reactionF₁_apply, mul_zero, zero_div, sub_zero]
  let t : ℝ := (X - a) / (u₁ - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hXa) (sub_pos.mpr hau).le
  have ht1 : t < 1 := (div_lt_one (sub_pos.mpr hau)).mpr (sub_lt_sub_right hXu a)
  have hX_eq : X = (1 - t) * a + t * u₁ := by
    dsimp only [t]; field_simp [(sub_pos.mpr hau).ne']; ring
  have hquad : σ * X * (1 - X) - η = (1 - t) * (σ * a * (1 - a) - η) +
      t * (σ * u₁ * (1 - u₁) - η) + σ * t * (1 - t) * (u₁ - a) ^ 2 := by rw [hX_eq]; ring
  have hfac : 0 < σ * X * (1 - X) - η := by
    rw [hquad, hu₁_eq, mul_zero, add_zero]
    linarith [mul_pos (sub_pos.mpr ht1) hPa_pos,
      mul_nonneg (mul_nonneg (mul_nonneg hσ.le ht0) (sub_pos.mpr ht1).le) (sq_nonneg (u₁ - a))]
  calc 0 < X * (σ * X * (1 - X) - η) := mul_pos (ha.trans_le hXa) hfac
    _ = σ * X ^ 2 * (1 - X) - η * X := by ring

private lemma reactionF₁_deriv_neg {σ η α β u₁ : ℝ}
    (hσ : 0 < σ) (hu₁_pos : 0 < u₁) (hu₁_half : 1 / 2 < u₁)
    (hu₁_eq : σ * u₁ * (1 - u₁) - η = 0) :
    deriv (fun u ↦ reactionF₁ σ η α β u 0) u₁ < 0 := by
  have hfun : (fun u ↦ reactionF₁ σ η α β u 0) = fun u ↦ σ * u ^ 2 * (1 - u) - η * u := by
    funext u; rw [reactionF₁_apply]; ring
  have h1 : HasDerivAt (fun u : ℝ ↦ σ * u ^ 2 * (1 - u))
      (σ * (2 * u₁) * (1 - u₁) + σ * u₁ ^ 2 * (-1)) u₁ := by
    simpa using ((hasDerivAt_pow 2 u₁).const_mul σ).fun_mul
      ((hasDerivAt_id' u₁).const_sub (1 : ℝ))
  have htot : HasDerivAt (fun u : ℝ ↦ σ * u ^ 2 * (1 - u) - η * u)
      (σ * u₁ * (1 - 2 * u₁) + (σ * u₁ * (1 - u₁) - η)) u₁ :=
    (h1.fun_sub (by simpa using (hasDerivAt_id u₁).const_mul η)).congr_deriv (by ring)
  rw [hfun, htot.deriv, hu₁_eq, add_zero]
  exact mul_neg_of_pos_of_neg (mul_pos hσ hu₁_pos) (by linarith)

/-- **Repaired Proposition 3(i): supercritical heteroclinic traveling wave** (`main.tex`,
line 859). -/
theorem exists_heteroclinic_travelingWave {σ η α β γ c d uStar vStar a W₀ : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hd : 0 < d) (hAllee : 4 * η < σ)
    (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar))
    (hM : 0 < travWaveGrowthRateM σ η α γ d) (hc_min : minWaveSpeed σ η α γ d ≤ c)
    (ha : 0 < a) (hau : a < axialRoot₁ σ η) (hW₀ : 0 < W₀)
    (ha_barrier : 2 * ODE.huangWedgeSlope c d * W₀ /
      (α + a + β * (2 * ODE.huangWedgeSlope c d * W₀)) < axialPoly σ η a)
    (hW₀_ceil : (γ - 1) * axialRoot₁ σ η - α ≤ β * W₀)
    (hstab : σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar) < 0) :
    ∃ Φ : ℝ → ℝ × ℝ × ℝ × ℝ,
      let U : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).1; let V : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).2.2.1
      (∀ t : ℝ, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) ∧
      (∀ t : ℝ, Φ t ∈ travWaveWedge σ η c d ∧ a ≤ (Φ t).1 ∧ 0 < (Φ t).2.2.1 ∧
        (Φ t).2.2.1 ≤ 2 * ODE.huangWedgeSlope c d * W₀) ∧
      Tendsto Φ atBot (𝓝 (travWaveEquilibrium₁ σ η)) ∧
      Tendsto Φ atTop (𝓝 (travWaveEquilibriumCoexist uStar vStar)) ∧
      IsTravelingWaveProfile σ η α β γ c d U V ∧
      Tendsto (fun ξ ↦ (U ξ, V ξ)) atBot (𝓝 (axialEquilibrium₁ σ η)) ∧
      Tendsto (fun ξ ↦ (U ξ, V ξ)) atTop (𝓝 (uStar, vStar)) ∧
      (∀ ξ : ℝ, a ≤ U ξ ∧ U ξ ≤ axialRoot₁ σ η ∧ 0 < V ξ ∧
        V ξ ≤ 2 * ODE.huangWedgeSlope c d * W₀) := by
  obtain ⟨hσ, hu₁_half, hu₁_pos, hu₁_eq⟩ := axialRoot₁_props hη hAllee
  let u₁ := axialRoot₁ σ η; let m := ODE.huangWedgeSlope c d
  have hden0 : 0 < α + u₁ := add_pos hα hu₁_pos
  have hmin_pos : 0 < minWaveSpeed σ η α γ d := by
    rw [minWaveSpeed_apply]; exact mul_pos (mul_pos two_pos hd) (Real.sqrt_pos.mpr hM)
  have hc : 0 < c := hmin_pos.trans_le hc_min
  have hm_pos : 0 < m := ODE.huangWedgeSlope_pos hc hd
  have hWmax_pos : 0 < 2 * m * W₀ := by positivity
  have hg_pos : 0 < γ * u₁ / (α + u₁) - 1 := by
    have h := mul_pos hd hM
    rwa [travWaveGrowthRateM_apply, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul] at h
  have hg_speed : 4 * d * (γ * u₁ / (α + u₁) - 1) ≤ c ^ 2 := by
    have hsq := sq_le_sq' (by linarith) hc_min
    rw [minWaveSpeed_apply, mul_pow, mul_pow, Real.sq_sqrt hM.le, travWaveGrowthRateM_apply] at hsq
    linarith [show 2 ^ 2 * d ^ 2 * (d⁻¹ * (γ * u₁ / (α + u₁) - 1)) =
      4 * d * (γ * u₁ / (α + u₁) - 1) by field_simp [hd.ne']; ring]
  let F₁ : ℝ × ℝ → ℝ := fun p ↦ reactionF₁ σ η α β p.1 p.2
  let g : ℝ × ℝ → ℝ := fun p ↦ γ * p.1 / (α + p.1 + β * p.2) - 1
  let Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < α + p.1 + β * p.2}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const
    ((continuous_const.add continuous_fst).add (continuous_const.mul continuous_snd))
  have hΩ_sub : Icc a u₁ ×ˢ Icc 0 (2 * m * W₀) ⊆ Ω := fun p hp ↦ by
    change 0 < α + p.1 + β * p.2
    linarith [add_pos hα (ha.trans_le hp.1.1), mul_nonneg hβ.le hp.2.1]
  have hden_ne : ∀ p ∈ Ω, α + p.1 + β * p.2 ≠ 0 := fun _ hp ↦ ne_of_gt hp
  have hden_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ α + p.1 + β * p.2) Ω :=
    (contDiffOn_const.add contDiffOn_fst).add (contDiffOn_const.mul contDiffOn_snd)
  have hF₁_cd : ContDiffOn ℝ 1 F₁ Ω := ContDiffOn.congr
    ((((contDiffOn_const.mul (contDiffOn_fst.pow 2)).mul (contDiffOn_const.sub contDiffOn_fst)).sub
      (contDiffOn_const.mul contDiffOn_fst)).sub ((contDiffOn_fst.mul contDiffOn_snd).div hden_cd
        hden_ne)) (fun p _ ↦ reactionF₁_apply σ η α β p.1 p.2)
  have hg_cd : ContDiffOn ℝ 1 g Ω :=
    ((contDiffOn_const.mul contDiffOn_fst).div hden_cd hden_ne).sub contDiffOn_const
  have hPa_pos : 0 < σ * a * (1 - a) - η := by
    rw [axialPoly_apply] at ha_barrier
    linarith [show 0 ≤ 2 * m * W₀ / (α + a + β * (2 * m * W₀)) by positivity]
  have hg_u₁0 : g (u₁, 0) = γ * u₁ / (α + u₁) - 1 := by dsimp only [g]; rw [mul_zero, add_zero]
  obtain ⟨Φ, hΦ_ode, hΦ_box, ⟨B, hB⟩, hΦ_bot⟩ :=
    ODE.huang_predatorPrey_wedge_orbit F₁ g hd hc ha hau hW₀ hΩ_open hΩ_sub hF₁_cd hg_cd
      (fun W hW ↦ reactionF₁_left_pos hα hβ ha hW.1 hW.2 ha_barrier)
      (fun X hX ↦ reactionF₁_bot_pos hσ ha hau hu₁_eq hPa_pos hX.1 hX.2)
      (by change reactionF₁ σ η α β u₁ 0 = 0; rw [reactionF₁_apply]; linear_combination u₁ * hu₁_eq)
      (reactionF₁_deriv_neg hσ hu₁_pos hu₁_half hu₁_eq)
      (fun W hW ↦ by
        change reactionF₁ σ η α β u₁ W < 0; rw [reactionF₁_apply]
        have hden : 0 < α + u₁ + β * W := by linarith [mul_nonneg hβ.le hW.1.le]
        have heq : σ * u₁ ^ 2 * (1 - u₁) - η * u₁ = 0 := by linear_combination u₁ * hu₁_eq
        linarith [div_pos (mul_pos hu₁_pos hW.1) hden])
      (by rwa [hg_u₁0]) (by rwa [hg_u₁0])
      (fun X hX W hW ↦ by
        have hden : 0 < α + X + β * W := by linarith [ha.trans_le hX.1, mul_nonneg hβ.le hW.1]
        refine ⟨by dsimp only [g]; linarith [div_pos (mul_pos hγ (ha.trans_le hX.1)) hden], ?_⟩
        rw [hg_u₁0]; dsimp only [g]; rw [sub_le_sub_iff_right, div_le_div_iff₀ hden hden0]
        linarith [mul_nonneg (mul_nonneg hγ.le hα.le) (sub_nonneg.mpr hX.2),
          mul_nonneg (mul_nonneg (mul_nonneg hγ.le hu₁_pos.le) hβ.le) hW.1])
      (fun X hX W hW ↦ by
        have hden : 0 < α + X + β * W := by linarith [ha.trans_le hX.1, mul_nonneg hβ.le hW.1.le]
        rw [hg_u₁0]; dsimp only [g]; rw [sub_lt_sub_iff_right, div_lt_div_iff₀ hden hden0]
        linarith [mul_pos (mul_pos hγ hα) (sub_pos.mpr hX.2),
          mul_pos (mul_pos (mul_pos hγ hu₁_pos) hβ) hW.1])
      (fun X hX W hW ↦ by
        have hden : 0 < α + X + β * W := by
          linarith [ha.trans_le hX.1, mul_nonneg hβ.le (hW₀.le.trans hW.1)]
        have h1 : α + u₁ < γ * u₁ := by
          have h := hg_pos; rw [sub_pos, lt_div_iff₀ hden0] at h; linarith
        dsimp only [g]; rw [sub_nonpos, div_le_one hden]
        linarith [mul_nonneg (sub_nonneg.mpr (by nlinarith [hα, hu₁_pos] : 1 ≤ γ))
          (sub_nonneg.mpr hX.2), mul_nonneg hβ.le (sub_nonneg.mpr hW.1)])
  have hΦ_ode' : ∀ t : ℝ, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t := fun t ↦ by
    refine (hΦ_ode t).congr_deriv ?_; rw [ODE.travWave4DField_apply, travWaveField_apply]
    exact Prod.ext rfl (Prod.ext rfl
      (Prod.ext rfl (by dsimp only [g]; rw [reactionF₂_apply]; ring)))
  have hΦ_wedge : ∀ t : ℝ, Φ t ∈ travWaveWedge σ η c d ∧ a ≤ (Φ t).1 ∧ 0 < (Φ t).2.2.1 ∧
      (Φ t).2.2.1 ≤ 2 * m * W₀ := fun t ↦ by
    obtain ⟨⟨hXa, hXu⟩, ⟨hWp, hWm⟩, hZlo, hZhi⟩ := hΦ_box t
    rw [travWaveWedge_def, ODE.mem_huangWedge_iff]
    exact ⟨⟨ha.le.trans hXa, hXu, hWp.le, hZlo, hZhi⟩, hXa, hWp, hWm⟩
  have hΦ_top : Tendsto Φ atTop (𝓝 (travWaveEquilibriumCoexist uStar vStar)) :=
    tendsto_travWaveEquilibriumCoexist_of_wedge hσ hη hα hβ hγ hc hd ha hau hWmax_pos
      ((abs_nonneg _).trans (hB 0)) hE hstab (fun t _ ↦ hΦ_ode' t)
      (fun t _ ↦ ⟨by simpa only [travWaveWedge_def] using (hΦ_wedge t).1,
        (hΦ_wedge t).2.1, (hΦ_wedge t).2.2.1, (hΦ_wedge t).2.2.2, hB t⟩)
  have hden_Φ : ∀ t : ℝ, α + (Φ t).1 + β * (Φ t).2.2.1 ≠ 0 := fun t ↦ by
    obtain ⟨⟨hXa, _⟩, ⟨hWp, _⟩, _⟩ := hΦ_box t; linarith [ha.trans_le hXa, mul_nonneg hβ.le hWp.le]
  obtain ⟨hUV_prof, _⟩ := isTravelingWaveProfile_of_travWaveField hc.ne' hd.ne' hΦ_ode' hden_Φ
  have hproj_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.1, p.2.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
  refine ⟨Φ, hΦ_ode', hΦ_wedge, by simpa only [travWaveEquilibrium₁_eq] using hΦ_bot,
    hΦ_top, hUV_prof, ?_, ?_, fun ξ ↦ ?_⟩
  · rw [axialEquilibrium₁_eq]
    exact (hproj_c.tendsto _).comp (hΦ_bot.comp (tendsto_id.atBot_div_const hc))
  · rw [travWaveEquilibriumCoexist_eq] at hΦ_top
    exact (hproj_c.tendsto _).comp (hΦ_top.comp (tendsto_id.atTop_div_const hc))
  · obtain ⟨⟨hXa, hXu⟩, ⟨hWp, hWm⟩, _, _⟩ := hΦ_box (ξ / c); exact ⟨hXa, hXu, hWp, hWm⟩

/-- **Joint rational non-vacuity witness for Proposition 3(i)** (under standard Lean axioms). -/
theorem exists_travWave_rational_witness :
    let σ : ℝ := 10; let η : ℝ := 9 / 10; let α : ℝ := 23407 / 100000; let β : ℝ := 2
    let γ : ℝ := 3 / 2; let c : ℝ := 3 / 2; let d : ℝ := 1; let uStar : ℝ := 89 / 100
    let vStar : ℝ := 21093 / 200000; let a : ℝ := 1 / 2
    let W₀ : ℝ := ((γ - 1) * (9 / 10) - α) / β + 1 / 10
    0 < η ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < d ∧ 4 * η < σ ∧ axialRoot₁ σ η = 9 / 10 ∧
      ODE.huangWedgeSlope c d = 4 / 3 ∧ IsInteriorEquilibrium σ η α β γ (uStar, vStar) ∧
      0 < travWaveGrowthRateM σ η α γ d ∧ minWaveSpeed σ η α γ d ≤ c ∧
      0 < a ∧ a < axialRoot₁ σ η ∧ 0 < W₀ ∧
      2 * ODE.huangWedgeSlope c d * W₀ /
          (α + a + β * (2 * ODE.huangWedgeSlope c d * W₀)) < axialPoly σ η a ∧
      (γ - 1) * axialRoot₁ σ η - α ≤ β * W₀ ∧
      σ * (1 - a - uStar) + vStar / ((α + a) * γ * uStar) < 0 ∧
      travWaveEquilibriumCoexist uStar vStar ∈ travWaveWedge σ η c d := by
  intro σ η α β γ c d uStar vStar a W₀
  have hu₁ : axialRoot₁ σ η = 9 / 10 := by
    rw [axialRoot₁_def, show σ ^ 2 - 4 * σ * η = (8 : ℝ) ^ 2 by dsimp only [σ, η]; norm_num,
      Real.sqrt_sq (by norm_num)]; dsimp only [σ]; norm_num
  have hm : ODE.huangWedgeSlope c d = 4 / 3 := by
    rw [ODE.huangWedgeSlope_def,
      show c ^ 4 + 4 * d * c ^ 2 = (15 / 4 : ℝ) ^ 2 by dsimp only [c, d]; norm_num,
      Real.sqrt_sq (by norm_num)]; dsimp only [c]; norm_num
  have hM_val : travWaveGrowthRateM σ η α γ d = 21593 / 113407 := by
    rw [travWaveGrowthRateM_apply, hu₁]; dsimp only [α, γ, d]; norm_num
  have hc_min : minWaveSpeed σ η α γ d ≤ c := by
    rw [minWaveSpeed_apply, hM_val]
    have hsq : Real.sqrt (21593 / 113407 : ℝ) ≤ 3 / 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    dsimp only [c, d]; linarith
  have hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar) := by
    rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply]
    dsimp only [σ, η, α, β, γ, uStar, vStar]; exact ⟨by norm_num, by norm_num, by ext <;> norm_num⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hu₁, hm, hE, by rw [hM_val]; norm_num, hc_min, by norm_num, by rw [hu₁]; norm_num,
    by dsimp only [W₀, γ, α, β]; norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hm, axialPoly_apply]; dsimp only [W₀, σ, η, α, β, γ, a]; norm_num
  · rw [hu₁]; dsimp only [W₀, γ, α, β]; norm_num
  · dsimp only [σ, α, γ, a, uStar, vStar]; norm_num
  · rw [travWaveEquilibriumCoexist_eq, mem_travWaveWedge_iff, travWaveUpperGraph_apply, hu₁, hm]
    dsimp only [uStar, vStar]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Concrete heteroclinic traveling-wave orbit instantiated on the rational parameters of
`exists_travWave_rational_witness`. -/
theorem exists_heteroclinic_travelingWave_rational :
    let σ : ℝ := 10; let η : ℝ := 9 / 10; let α : ℝ := 23407 / 100000; let β : ℝ := 2
    let γ : ℝ := 3 / 2; let c : ℝ := 3 / 2; let d : ℝ := 1
    let uStar : ℝ := 89 / 100; let vStar : ℝ := 21093 / 200000
    ∃ Φ : ℝ → ℝ × ℝ × ℝ × ℝ,
      let U : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).1; let V : ℝ → ℝ := fun ξ ↦ (Φ (ξ / c)).2.2.1
      (∀ t : ℝ, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) ∧
      (∀ t : ℝ, Φ t ∈ travWaveWedge σ η c d ∧ 1 / 2 ≤ (Φ t).1 ∧ 0 < (Φ t).2.2.1) ∧
      Tendsto Φ atBot (𝓝 (travWaveEquilibrium₁ σ η)) ∧
      Tendsto Φ atTop (𝓝 (travWaveEquilibriumCoexist uStar vStar)) ∧
      IsTravelingWaveProfile σ η α β γ c d U V ∧
      Tendsto (fun ξ ↦ (U ξ, V ξ)) atBot (𝓝 (axialEquilibrium₁ σ η)) ∧
      Tendsto (fun ξ ↦ (U ξ, V ξ)) atTop (𝓝 (uStar, vStar)) := by
  obtain ⟨hη, hα, hβ, hγ, hd, hAllee, _, _, hE, hM, hc_min, ha, hau, hW₀, ha_b, hW₀_c, hstab, _⟩ :=
    exists_travWave_rational_witness
  obtain ⟨Φ, hode, hw, hbot, htop, hprof, hpbot, hptop, _⟩ :=
    exists_heteroclinic_travelingWave hη hα hβ hγ hd hAllee hE hM hc_min ha hau hW₀ ha_b hW₀_c hstab
  exact ⟨Φ, hode, fun t ↦ ⟨(hw t).1, (hw t).2.1, (hw t).2.2.1⟩, hbot, htop, hprof, hpbot, hptop⟩

private def sourceQuadV (e₁ e₂ e₃ e₄ : ℝ) : ℝ :=
  e₁ ^ 2 - 2 * e₁ * e₂ - 50 * e₁ * e₄ + 861 * e₂ ^ 2 + 50 * e₂ * e₃ - 554 * e₂ * e₄ +
    e₃ ^ 2 - 2 * e₃ * e₄ + 3386 * e₄ ^ 2

private lemma sourceQuadV_lower (e₁ e₂ e₃ e₄ : ℝ) :
    (1 / 5 : ℝ) * (e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 + e₄ ^ 2) ≤ sourceQuadV e₁ e₂ e₃ e₄ := by
  rw [← sub_nonneg, show sourceQuadV e₁ e₂ e₃ e₄ -
      (1 / 5 : ℝ) * (e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 + e₄ ^ 2) =
      (4 / 5) * (e₁ - 5 * e₂ / 4 - 125 * e₄ / 4) ^ 2 +
        (17191 / 20) * (e₂ + 500 * e₃ / 17191 - 6165 * e₄ / 17191) ^ 2 +
        (6264 / 85955) * (e₃ + 342335 * e₄ / 3132) ^ 2 +
        (12710939 / 7830) * e₄ ^ 2 by dsimp only [sourceQuadV]; ring]
  positivity

private lemma sourceQuadV_deriv_nonneg {e₁ e₂ e₃ e₄ : ℝ}
    (hr : e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 + e₄ ^ 2 ≤ (1 / 100000 : ℝ) ^ 2) :
    0 ≤ (2 * e₁ - 2 * e₂ - 50 * e₄) * (16 * (e₁ - e₂)) +
      (-2 * e₁ + 1722 * e₂ + 50 * e₃ - 554 * e₄) *
        reactionF₁ (9 / 2) 1 (15 / 32) (1 / 4) (1 / 2 + e₁) (1 / 8 + e₃) +
      (50 * e₂ + 2 * e₃ - 2 * e₄) * (16 * (e₃ - e₄)) +
      (-50 * e₁ - 554 * e₂ - 2 * e₃ + 6772 * e₄) *
        reactionF₂ (15 / 32) (1 / 4) 2 (1 / 2 + e₁) (1 / 8 + e₃) := by
  let r := e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 + e₄ ^ 2
  have hb₁ : -(1 / 100000) ≤ e₁ ∧ e₁ ≤ 1 / 100000 := abs_le_of_sq_le_sq'
    (by linarith only [hr, sq_nonneg e₂, sq_nonneg e₃, sq_nonneg e₄]) (by norm_num)
  have hb₂ : -(1 / 100000) ≤ e₂ ∧ e₂ ≤ 1 / 100000 := abs_le_of_sq_le_sq'
    (by linarith only [hr, sq_nonneg e₁, sq_nonneg e₃, sq_nonneg e₄]) (by norm_num)
  have hb₃ : -(1 / 100000) ≤ e₃ ∧ e₃ ≤ 1 / 100000 := abs_le_of_sq_le_sq'
    (by linarith only [hr, sq_nonneg e₁, sq_nonneg e₂, sq_nonneg e₄]) (by norm_num)
  have hb₄ : -(1 / 100000) ≤ e₄ ∧ e₄ ≤ 1 / 100000 := abs_le_of_sq_le_sq'
    (by linarith only [hr, sq_nonneg e₁, sq_nonneg e₂, sq_nonneg e₃]) (by norm_num)
  let D : ℝ := 1 + e₁ + e₃ / 4
  have hD_eq : (15 / 32 : ℝ) + (1 / 2 + e₁) + (1 / 4) * (1 / 8 + e₃) = D := by dsimp only [D]; ring
  have hD_ge : 1 / 2 ≤ D := by dsimp only [D]; linarith only [hb₁.1, hb₃.1]
  have hD_pos : 0 < D := by linarith only [hD_ge]
  let L₂ : ℝ := (1 / 16) * e₁ - (31 / 64) * e₃; let L₄ : ℝ := (1 / 8) * e₁ - (1 / 32) * e₃
  let R₂ : ℝ := reactionF₁ (9 / 2) 1 (15 / 32) (1 / 4) (1 / 2 + e₁) (1 / 8 + e₃) - L₂
  let R₄ : ℝ := reactionF₂ (15 / 32) (1 / 4) 2 (1 / 2 + e₁) (1 / 8 + e₃) - L₄
  have hlin : 4 * r ≤ (2 * e₁ - 2 * e₂ - 50 * e₄) * (16 * (e₁ - e₂)) +
      (-2 * e₁ + 1722 * e₂ + 50 * e₃ - 554 * e₄) * L₂ +
      (50 * e₂ + 2 * e₃ - 2 * e₄) * (16 * (e₃ - e₄)) +
      (-50 * e₁ - 554 * e₂ - 2 * e₃ + 6772 * e₄) * L₄ := by
    rw [← sub_nonneg, show (2 * e₁ - 2 * e₂ - 50 * e₄) * (16 * (e₁ - e₂)) +
        (-2 * e₁ + 1722 * e₂ + 50 * e₃ - 554 * e₄) * L₂ +
        (50 * e₂ + 2 * e₃ - 2 * e₄) * (16 * (e₃ - e₄)) +
        (-50 * e₁ - 554 * e₂ - 2 * e₃ + 6772 * e₄) * L₄ - 4 * r =
        (173 / 8) * (e₁ - 205 * e₂ / 346 + e₃ / 8 + 95 * e₄ / 346) ^ 2 +
          (112983 / 5536) * (e₂ - 150337 * e₃ / 451932 + 19475 * e₄ / 112983) ^ 2 +
          (2255051 / 1807728) * (e₃ - 5807461 * e₄ / 2255051) ^ 2 +
          (631053361 / 36080816) * e₄ ^ 2 by dsimp only [L₂, L₄, r]; ring]
    positivity
  let P : ℝ := -(9 / 2) * e₁ ^ 2 - (9 / 8) * (e₁ * e₃) - (27 / 4) * e₁ - (9 / 16) * e₃ - 35 / 16
  have hR₂_id : R₂ * D = e₁ ^ 2 * P - (1 / 2) * (e₁ * e₃) + (31 / 256) * e₃ ^ 2 := by
    dsimp only [R₂, L₂, P]; rw [reactionF₁_apply, hD_eq]; field_simp [hD_pos.ne']; ring
  have hR₄_id : R₄ * D = -(1 / 8) * e₁ ^ 2 + e₁ * e₃ - (31 / 128) * e₃ ^ 2 := by
    dsimp only [R₄, L₄]; rw [reactionF₂_apply, hD_eq]; field_simp [hD_pos.ne']; ring
  have he₁₃ : -(e₁ ^ 2 + e₃ ^ 2) ≤ 2 * (e₁ * e₃) ∧ 2 * (e₁ * e₃) ≤ e₁ ^ 2 + e₃ ^ 2 :=
    ⟨by linarith only [sq_nonneg (e₁ + e₃)], by linarith only [sq_nonneg (e₁ - e₃)]⟩
  have hP_bd : -16 ≤ P ∧ P ≤ 16 := by
    have he₁_sq : e₁ ^ 2 ≤ 1 := by
      linarith only [hr, sq_nonneg e₂, sq_nonneg e₃, sq_nonneg e₄]
    have he₃_sq : e₃ ^ 2 ≤ 1 := by
      linarith only [hr, sq_nonneg e₁, sq_nonneg e₂, sq_nonneg e₄]
    dsimp only [P]
    exact ⟨by linarith only [sq_nonneg e₁, he₁_sq, he₃_sq, he₁₃.2, hb₁.2, hb₃.2],
      by linarith only [sq_nonneg e₁, he₁_sq, he₃_sq, he₁₃.1, hb₁.1, hb₃.1]⟩
  have hR₂_bd : |R₂| ≤ 34 * r := by
    have hnum : |R₂ * D| ≤ 17 * r := by
      rw [hR₂_id, abs_le]; dsimp only [r]
      exact ⟨by linarith only [mul_le_mul_of_nonneg_left hP_bd.1 (sq_nonneg e₁), he₁₃.2,
          sq_nonneg e₁, sq_nonneg e₂, sq_nonneg e₃, sq_nonneg e₄],
        by linarith only [mul_le_mul_of_nonneg_left hP_bd.2 (sq_nonneg e₁), he₁₃.1,
          sq_nonneg e₁, sq_nonneg e₂, sq_nonneg e₃, sq_nonneg e₄]⟩
    rw [abs_mul, abs_of_pos hD_pos] at hnum
    linarith only [mul_le_mul_of_nonneg_left hD_ge (abs_nonneg R₂), hnum]
  have hR₄_bd : |R₄| ≤ 2 * r := by
    have hnum : |R₄ * D| ≤ r := by
      rw [hR₄_id, abs_le]; dsimp only [r]
      exact ⟨by linarith only [he₁₃.1, sq_nonneg e₁, sq_nonneg e₂, sq_nonneg e₃, sq_nonneg e₄],
        by linarith only [he₁₃.2, sq_nonneg e₁, sq_nonneg e₂, sq_nonneg e₃, sq_nonneg e₄]⟩
    rw [abs_mul, abs_of_pos hD_pos] at hnum
    linarith only [mul_le_mul_of_nonneg_left hD_ge (abs_nonneg R₄), hnum]
  have hg₂_bd : |-2 * e₁ + 1722 * e₂ + 50 * e₃ - 554 * e₄| ≤ 2328 / 100000 :=
    abs_le.mpr ⟨by linarith only [hb₁.2, hb₂.1, hb₃.1, hb₄.2],
      by linarith only [hb₁.1, hb₂.2, hb₃.2, hb₄.1]⟩
  have hg₄_bd : |-50 * e₁ - 554 * e₂ - 2 * e₃ + 6772 * e₄| ≤ 7378 / 100000 :=
    abs_le.mpr ⟨by linarith only [hb₁.2, hb₂.2, hb₃.2, hb₄.1],
      by linarith only [hb₁.1, hb₂.1, hb₃.1, hb₄.2]⟩
  have hrem₂ : -((2328 / 100000) * (34 * r)) ≤ (-2 * e₁ + 1722 * e₂ + 50 * e₃ - 554 * e₄) * R₂ := by
    have h : |(-2 * e₁ + 1722 * e₂ + 50 * e₃ - 554 * e₄) * R₂| ≤ (2328 / 100000) * (34 * r) := by
      rw [abs_mul]; exact mul_le_mul hg₂_bd hR₂_bd (abs_nonneg _) (by norm_num)
    exact (abs_le.mp h).1
  have hrem₄ : -((7378 / 100000) * (2 * r)) ≤ (-50 * e₁ - 554 * e₂ - 2 * e₃ + 6772 * e₄) * R₄ := by
    have h : |(-50 * e₁ - 554 * e₂ - 2 * e₃ + 6772 * e₄) * R₄| ≤ (7378 / 100000) * (2 * r) := by
      rw [abs_mul]; exact mul_le_mul hg₄_bd hR₄_bd (abs_nonneg _) (by norm_num)
    exact (abs_le.mp h).1
  have hr_nn : 0 ≤ r := by dsimp only [r]; positivity
  have hpos_lhs : (0 : ℝ) ≤ 4 * r + -((2328 / 100000) * (34 * r)) +
      -((7378 / 100000) * (2 * r)) := by linarith only [hr_nn]
  refine hpos_lhs.trans ((add_le_add (add_le_add hlin hrem₂) hrem₄).trans_eq ?_)
  dsimp only [R₂, R₄]; ring

/-- **Counterexample to unconditional Proposition 3(i)** (`main.tex`, line 859;
`README.md#formalization-notes`): at
`σ = 9/2`, `η = 1`, `α = 15/32`, `β = 1/4`, `γ = 2`, `d = 1`, `c = 4`, all standing positivity
assumptions hold, `4 * η < σ` (`u₁ = 2/3`, `u₂ = 1/3`), `E_* = (1/2, 1/8)` is the unique positive
coexistence equilibrium, `0 < travWaveGrowthRateM σ η α γ d`, and `minWaveSpeed σ η α γ d ≤ c`,
yet NO trajectory `Φ` of `travWaveField` connects `travWaveEquilibrium₁ σ η` at `-∞` to
`travWaveEquilibriumCoexist (1/2) (1/8)` at `+∞`. -/
theorem not_exists_heteroclinic_travWave_counterexample :
    let σ : ℝ := 9 / 2; let η : ℝ := 1; let α : ℝ := 15 / 32; let β : ℝ := 1 / 4
    let γ : ℝ := 2; let c : ℝ := 4; let d : ℝ := 1
    0 < σ ∧ 0 < η ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < c ∧ 0 < d ∧ 4 * η < σ ∧
      axialRoot₁ σ η = 2 / 3 ∧ axialRoot₂ σ η = 1 / 3 ∧
      (∀ E : ℝ × ℝ, IsInteriorEquilibrium σ η α β γ E ↔ E = (1 / 2, 1 / 8)) ∧
      0 < travWaveGrowthRateM σ η α γ d ∧ minWaveSpeed σ η α γ d ≤ c ∧
      ¬ ∃ Φ : ℝ → ℝ × ℝ × ℝ × ℝ,
        (∀ t : ℝ, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) ∧
        Tendsto Φ atBot (𝓝 (travWaveEquilibrium₁ σ η)) ∧
        Tendsto Φ atTop (𝓝 (travWaveEquilibriumCoexist (1 / 2) (1 / 8))) := by
  intro σ η α β γ c d
  have hsqrt_ax : Real.sqrt (σ ^ 2 - 4 * σ * η) = 3 / 2 := by
    rw [show σ ^ 2 - 4 * σ * η = (3 / 2 : ℝ) ^ 2 by dsimp only [σ, η]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hu₁ : axialRoot₁ σ η = 2 / 3 := by rw [axialRoot₁_def, hsqrt_ax]; dsimp only [σ]; norm_num
  have hu₂ : axialRoot₂ σ η = 1 / 3 := by rw [axialRoot₂_def, hsqrt_ax]; dsimp only [σ]; norm_num
  have hM_val : travWaveGrowthRateM σ η α γ d = 19 / 109 := by
    rw [travWaveGrowthRateM_apply, hu₁]; dsimp only [α, γ, d]; norm_num
  have hc_min : minWaveSpeed σ η α γ d ≤ c := by
    rw [minWaveSpeed_apply, hM_val]
    have hsq : Real.sqrt (19 / 109 : ℝ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    dsimp only [c, d]; linarith
  have hE_uniq : ∀ E : ℝ × ℝ, IsInteriorEquilibrium σ η α β γ E ↔ E = (1 / 2, 1 / 8) := by
    rintro ⟨u, v⟩
    rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply,
      Prod.mk.injEq, Prod.mk.injEq]
    refine ⟨?_, by rintro ⟨rfl, rfl⟩; dsimp only [σ, η, α, β, γ]; norm_num⟩
    rintro ⟨hu, hv, hF₁, hF₂⟩; dsimp only [σ, η, α, β, γ] at hF₁ hF₂
    have hD_ne : (15 / 32 : ℝ) + u + 1 / 4 * v ≠ 0 := by linarith
    have hv_eq : v = 4 * u - 15 / 8 := by
      have h1 : v * (2 * u - (15 / 32 + u + 1 / 4 * v)) / (15 / 32 + u + 1 / 4 * v) = 0 := by
        convert hF₂ using 1; field_simp [hD_ne]
      rw [div_eq_zero_iff] at h1
      linarith [(mul_eq_zero.mp (h1.resolve_right hD_ne)).resolve_left hv.ne']
    have hcub : 9 * u ^ 3 - 9 * u ^ 2 + 6 * u - 15 / 8 = 0 := by
      have hD2 : (15 / 32 : ℝ) + u + 1 / 4 * v = 2 * u := by linarith
      rw [hD2, hv_eq] at hF₁; field_simp [(by positivity : 2 * u ≠ 0)] at hF₁; linarith
    have hfac : (u - 1 / 2) * (9 * (u - 1 / 4) ^ 2 + 51 / 16) = 0 := by linear_combination hcub
    have hq_ne : 9 * (u - 1 / 4) ^ 2 + 51 / 16 ≠ 0 := by positivity
    have hu_val : u = 1 / 2 := by linarith [(mul_eq_zero.mp hfac).resolve_right hq_ne]
    exact ⟨hu_val, by linarith⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hu₁, hu₂, hE_uniq, by rw [hM_val]; norm_num, hc_min, ?_⟩
  rintro ⟨Φ, hΦ, hΦ_bot, hΦ_top⟩
  rw [travWaveEquilibrium₁_eq, hu₁] at hΦ_bot; rw [travWaveEquilibriumCoexist_eq] at hΦ_top
  let e₁ : ℝ → ℝ := fun t ↦ (Φ t).1 - 1 / 2; let e₂ : ℝ → ℝ := fun t ↦ (Φ t).2.1 - 1 / 2
  let e₃ : ℝ → ℝ := fun t ↦ (Φ t).2.2.1 - 1 / 8; let e₄ : ℝ → ℝ := fun t ↦ (Φ t).2.2.2 - 1 / 8
  let rMap : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    (p.1 - 1 / 2) ^ 2 + (p.2.1 - 1 / 2) ^ 2 + (p.2.2.1 - 1 / 8) ^ 2 + (p.2.2.2 - 1 / 8) ^ 2
  let vMap : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
    sourceQuadV (p.1 - 1 / 2) (p.2.1 - 1 / 2) (p.2.2.1 - 1 / 8) (p.2.2.2 - 1 / 8)
  let r : ℝ → ℝ := rMap ∘ Φ; let v : ℝ → ℝ := vMap ∘ Φ; let δ : ℝ := 1 / 100000
  have hrMap_c : Continuous rMap := by dsimp only [rMap]; fun_prop
  have hvMap_c : Continuous vMap := by dsimp only [vMap, sourceQuadV]; fun_prop
  have hr_cont : Continuous r :=
    hrMap_c.comp (continuous_iff_continuousAt.mpr fun t ↦ (hΦ t).continuousAt)
  have hv_deriv : ∀ t : ℝ, ∃ v' : ℝ, HasDerivAt v v' t ∧ (r t ≤ δ ^ 2 → 0 ≤ v') := fun t ↦ by
    obtain ⟨hX, hY, hW, hZ⟩ := hasDerivAt_travWave_coords (hΦ t)
    have hd₁ : HasDerivAt e₁ (16 * (e₁ t - e₂ t)) t :=
      (hX.sub_const (1 / 2)).congr_deriv (by dsimp only [c, e₁, e₂]; ring)
    have hd₂ : HasDerivAt e₂
        (reactionF₁ (9 / 2) 1 (15 / 32) (1 / 4) (1 / 2 + e₁ t) (1 / 8 + e₃ t)) t :=
      (hY.sub_const (1 / 2)).congr_deriv (by dsimp only [σ, η, α, β, e₁, e₃]; congr 1 <;> ring)
    have hd₃ : HasDerivAt e₃ (16 * (e₃ t - e₄ t)) t :=
      (hW.sub_const (1 / 8)).congr_deriv (by dsimp only [c, d, e₃, e₄]; ring)
    have hd₄ : HasDerivAt e₄ (reactionF₂ (15 / 32) (1 / 4) 2 (1 / 2 + e₁ t) (1 / 8 + e₃ t)) t :=
      (hZ.sub_const (1 / 8)).congr_deriv (by dsimp only [α, β, γ, e₁, e₃]; congr 1 <;> ring)
    refine ⟨_, ?_, fun hrt ↦ sourceQuadV_deriv_nonneg hrt⟩
    change HasDerivAt (fun s ↦ sourceQuadV (e₁ s) (e₂ s) (e₃ s) (e₄ s)) _ t
    dsimp only [sourceQuadV]; exact (((((((((hd₁.pow 2).sub ((hd₁.const_mul 2).mul hd₂)).sub
      ((hd₁.const_mul 50).mul hd₄)).add ((hd₂.pow 2).const_mul 861)).add
      ((hd₂.const_mul 50).mul hd₃)).sub ((hd₂.const_mul 554).mul hd₄)).add
      (hd₃.pow 2)).sub ((hd₃.const_mul 2).mul hd₄)).add
      ((hd₄.pow 2).const_mul 3386)).congr_deriv (by ring)
  have hr_top : Tendsto r atTop (𝓝 0) :=
    (show rMap (1 / 2, 1 / 2, 1 / 8, 1 / 8) = 0 by dsimp only [rMap]; norm_num) ▸
      (hrMap_c.tendsto _).comp hΦ_top
  have hr_bot : Tendsto r atBot (𝓝 (25 / 288)) :=
    (show rMap (2 / 3, 2 / 3, 0, 0) = 25 / 288 by dsimp only [rMap]; norm_num) ▸
      (hrMap_c.tendsto _).comp hΦ_bot
  have hv_top : Tendsto v atTop (𝓝 0) :=
    (show vMap (1 / 2, 1 / 2, 1 / 8, 1 / 8) = 0 by dsimp only [vMap, sourceQuadV]; norm_num) ▸
      (hvMap_c.tendsto _).comp hΦ_top
  obtain ⟨T₁, hT₁⟩ := ((tendsto_order.1 hr_top).2 (δ ^ 2 / 2)
    (by dsimp only [δ]; positivity)).exists_forall_of_atTop
  obtain ⟨s₁, hs₁⟩ := ((tendsto_order.1 hr_bot).1 (δ ^ 2)
    (by dsimp only [δ]; norm_num)).exists_forall_of_atBot
  let s₀ : ℝ := min s₁ (T₁ - 1)
  have hrs₀ : δ ^ 2 / 2 ≤ r s₀ := by
    have h := hs₁ s₀ (min_le_left _ _); dsimp only [δ] at h ⊢; linarith
  let K : Set ℝ := {t ∈ Icc s₀ T₁ | δ ^ 2 / 2 ≤ r t}
  have hK_comp : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const hr_cont)
  let t₁ : ℝ := sSup K
  have ht₁_mem : t₁ ∈ K :=
    hK_comp.sSup_mem ⟨s₀, ⟨left_mem_Icc.mpr ((min_le_right _ _).trans (by linarith)), hrs₀⟩⟩
  have hr_gt_le : ∀ t > t₁, r t ≤ δ ^ 2 / 2 := fun t ht ↦ by
    by_cases htT : T₁ ≤ t; · exact (hT₁ t htT).le
    push Not at htT; by_contra hnot; push Not at hnot
    exact ht.not_ge (le_csSup hK_comp.bddAbove ⟨⟨ht₁_mem.1.1.trans ht.le, htT.le⟩, hnot.le⟩)
  have hr_ge_le : ∀ t ≥ t₁, r t ≤ δ ^ 2 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with heq | hlt
    · rw [← heq]; by_contra hgt; push Not at hgt
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        ((isOpen_lt continuous_const hr_cont).mem_nhds hgt)
      have h1 : δ ^ 2 < r (t₁ + ε / 2) := hball
        (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
      have h2 := hr_gt_le (t₁ + ε / 2) (by linarith); dsimp only [δ] at h1 h2; linarith
    · exact (hr_gt_le t hlt).trans (by dsimp only [δ]; norm_num)
  have hv_mono : MonotoneOn v (Ici t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t₁)
      (fun t _ ↦ (hv_deriv t).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t _ ↦ (hv_deriv t).choose_spec.1.differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht; obtain ⟨v', hv'd, hv'nn⟩ := hv_deriv t
    rw [hv'd.deriv]; exact hv'nn (hr_ge_le t ht.le)
  have hvt₁_le_zero : v t₁ ≤ 0 := ge_of_tendsto hv_top
    (eventually_atTop.mpr ⟨t₁, fun t ht ↦ hv_mono (le_rfl : t₁ ∈ Ici t₁) ht ht⟩)
  have hlo := sourceQuadV_lower (e₁ t₁) (e₂ t₁) (e₃ t₁) (e₄ t₁)
  have hrt₁ : δ ^ 2 / 2 ≤ r t₁ := ht₁_mem.2
  dsimp only [v, r, vMap, rMap, Function.comp_apply, e₁, e₂, e₃, e₄, δ] at hlo hrt₁ hvt₁_le_zero
  linarith

/-! ### 5. Subcritical Wave-Speed Nonexistence (Proposition 3(ii)) -/

/-- **Proposition 3(ii) in second-order profile form** (`main.tex`, line 860): for
`0 < c < minWaveSpeed σ η α γ d`, no nonnegative `C²` profile `(U, V)` solving
`IsTravelingWaveProfile` with `(U, V) → axialEquilibrium₁ σ η` at `-∞` satisfies `0 < V(ξ₀)`. -/
theorem not_exists_subcritical_travWaveProfile {σ η α β γ c d : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hc : 0 < c) (hd : 0 < d)
    (hM : 0 < travWaveGrowthRateM σ η α γ d) (hspeed : c < minWaveSpeed σ η α γ d) :
    ¬ ∃ U V : ℝ → ℝ, IsTravelingWaveProfile σ η α β γ c d U V ∧
      (∀ ξ : ℝ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
      Tendsto (fun ξ ↦ (U ξ, V ξ)) atBot (𝓝 (axialEquilibrium₁ σ η)) ∧ ∃ ξ₀ : ℝ, 0 < V ξ₀ := by
  rintro ⟨U, V, hUV_prof, hnn, hUV_bot, ξ₀, hVξ₀⟩
  obtain ⟨hU_cd, hV_cd, _, hV_ode⟩ := (isTravelingWaveProfile_iff _ _ _ _ _ _ _ U V).mp hUV_prof
  rw [axialEquilibrium₁_eq] at hUV_bot; let u₁ := axialRoot₁ σ η
  have hU_bot : Tendsto U atBot (𝓝 u₁) := (continuous_fst.tendsto (u₁, 0)).comp hUV_bot
  have hV_bot : Tendsto V atBot (𝓝 0) := (continuous_snd.tendsto (u₁, 0)).comp hUV_bot
  have hu₁_nn : 0 ≤ u₁ := ge_of_tendsto' hU_bot fun ξ ↦ (hnn ξ).1
  let g : ℝ → ℝ → ℝ := fun u v ↦ γ * u / (α + u + β * v) - 1
  have hΩ_open : IsOpen {p : ℝ × ℝ | 0 < α + p.1 + β * p.2} := isOpen_lt continuous_const
    ((continuous_const.add continuous_fst).add (continuous_const.mul continuous_snd))
  have hg_contOn : ContinuousOn (Function.uncurry g) {p : ℝ × ℝ | 0 < α + p.1 + β * p.2} := by
    have hden' : ∀ p ∈ {p : ℝ × ℝ | 0 < α + p.1 + β * p.2}, α + p.1 + β * p.2 ≠ 0 :=
      fun _ hp ↦ ne_of_gt hp
    change ContinuousOn (fun p : ℝ × ℝ ↦ γ * p.1 / (α + p.1 + β * p.2) - 1) _
    fun_prop (disch := assumption)
  have hg_at : ContinuousAt (Function.uncurry g) (u₁, 0) :=
    hg_contOn.continuousAt (hΩ_open.mem_nhds (show 0 < α + u₁ + β * 0 by linarith))
  have hg_comp : Continuous (fun ξ ↦ g (U ξ) (V ξ)) := hg_contOn.comp_continuous
    (((hU_cd.differentiable (by simp)).continuous).prodMk
      (hV_cd.differentiable (by simp)).continuous)
    fun ξ ↦ by change 0 < α + U ξ + β * V ξ; nlinarith [hα, hβ, (hnn ξ).1, (hnn ξ).2]
  have hg_lim : g u₁ 0 = d * travWaveGrowthRateM σ η α γ d := by
    dsimp only [g]
    rw [travWaveGrowthRateM_apply, mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  have hV_ode' : ∀ ξ : ℝ, c * deriv V ξ = d * deriv (deriv V) ξ + V ξ * g (U ξ) (V ξ) := fun ξ ↦ by
    have h := hV_ode ξ; rw [reactionF₂_apply] at h; convert h using 2; dsimp only [g]; ring
  rw [minWaveSpeed_apply] at hspeed
  linarith [ODE.eq_zero_of_subcritical_waveSpeed hd hc hM hspeed hV_cd hg_at hg_comp hg_lim
    hV_ode' hU_bot hV_bot (fun ξ ↦ (hnn ξ).2) ξ₀]

/-- **Proposition 3(ii) vanishing theorem** (`main.tex`, line 860): when
`0 < c < minWaveSpeed σ η α γ d`, any global trajectory `Φ` of `travWaveField` with `0 ≤ X, W`
and `Φ → travWaveEquilibrium₁ σ η` at `-∞` has `W(t) = 0` and `Z(t) = 0` for all `t`. -/
theorem travWave_predator_eq_zero_of_subcritical {σ η α β γ c d : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hc : 0 < c) (hd : 0 < d)
    (hM : 0 < travWaveGrowthRateM σ η α γ d) (hspeed : c < minWaveSpeed σ η α γ d)
    {Φ : ℝ → ℝ × ℝ × ℝ × ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t)
    (hnn : ∀ t : ℝ, 0 ≤ (Φ t).1 ∧ 0 ≤ (Φ t).2.2.1)
    (hbot : Tendsto Φ atBot (𝓝 (travWaveEquilibrium₁ σ η))) :
    ∀ t : ℝ, (Φ t).2.2.1 = 0 ∧ (Φ t).2.2.2 = 0 := by
  have hden : ∀ t : ℝ, α + (Φ t).1 + β * (Φ t).2.2.1 ≠ 0 := fun t ↦ by
    linarith [hα, (hnn t).1, mul_nonneg hβ (hnn t).2]
  obtain ⟨hUV_prof, _⟩ := isTravelingWaveProfile_of_travWaveField hc.ne' hd.ne' hΦ hden
  have hproj_c : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.1, p.2.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hUV_bot : Tendsto (fun ξ ↦ ((Φ (ξ / c)).1, (Φ (ξ / c)).2.2.1)) atBot
      (𝓝 (axialEquilibrium₁ σ η)) := by
    rw [travWaveEquilibrium₁_eq] at hbot; rw [axialEquilibrium₁_eq]
    exact (hproj_c.tendsto _).comp (hbot.comp (tendsto_id.atBot_div_const hc))
  have hW_zero : ∀ t : ℝ, (Φ t).2.2.1 = 0 := fun t ↦ by
    by_contra hne
    have hpos : 0 < (Φ (c * t / c)).2.2.1 := by
      rw [mul_div_cancel_left₀ t hc.ne']; exact lt_of_le_of_ne (hnn t).2 (Ne.symm hne)
    exact not_exists_subcritical_travWaveProfile hα hβ hc hd hM hspeed
      ⟨_, _, hUV_prof, fun ξ ↦ hnn (ξ / c), hUV_bot, c * t, hpos⟩
  intro t; refine ⟨hW_zero t, ?_⟩
  obtain ⟨_, _, hW_d, _⟩ := hasDerivAt_travWave_coords (hΦ t)
  have h0_d : HasDerivAt (fun s ↦ (Φ s).2.2.1) 0 t := by
    rw [show (fun s ↦ (Φ s).2.2.1) = fun _ ↦ (0 : ℝ) from funext hW_zero]
    exact hasDerivAt_const t 0
  have heq := hW_d.unique h0_d
  rw [hW_zero t, zero_sub, mul_neg, neg_eq_zero, mul_eq_zero] at heq
  exact heq.resolve_left (div_pos (sq_pos_of_pos hc) hd).ne'

/-- **Proposition 3(ii) in four-dimensional trajectory form** (`main.tex`, line 860). -/
theorem not_exists_subcritical_travWaveTrajectory {σ η α β γ c d : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hc : 0 < c) (hd : 0 < d)
    (hM : 0 < travWaveGrowthRateM σ η α γ d) (hspeed : c < minWaveSpeed σ η α γ d) :
    ¬ ∃ Φ : ℝ → ℝ × ℝ × ℝ × ℝ,
      (∀ t : ℝ, HasDerivAt Φ (travWaveField σ η α β γ c d (Φ t)) t) ∧
      (∀ t : ℝ, 0 ≤ (Φ t).1 ∧ 0 ≤ (Φ t).2.2.1) ∧
      Tendsto Φ atBot (𝓝 (travWaveEquilibrium₁ σ η)) ∧
      ∃ t₀ : ℝ, ((Φ t₀).2.2.1, (Φ t₀).2.2.2) ≠ (0, 0) := by
  rintro ⟨Φ, hΦ, hnn, hbot, t₀, hne⟩
  obtain ⟨hW, hZ⟩ := travWave_predator_eq_zero_of_subcritical hα hβ hc hd hM hspeed hΦ hnn hbot t₀
  exact hne (Prod.ext hW hZ)

/-! ### 6. Four-Dimensional Jacobians `J(ℰ₁)` and `J(ℰ_*)` and Spectral Speed Criterion -/

/-- Continuous linear endomorphism of `ℝ × ℝ × ℝ × ℝ` induced by a `4 × 4` real matrix `A`. -/
def travWaveMatrixCLM (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) :=
  let S := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  let S' := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp S
  let L₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let L₂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp S
  let L₃ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp S'
  let L₄ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp S'
  let row (i : Fin 4) := A i 0 • L₁ + A i 1 • L₂ + A i 2 • L₃ + A i 3 • L₄
  (row 0).prod ((row 1).prod ((row 2).prod (row 3)))

/-- Pointwise evaluation of `travWaveMatrixCLM`. -/
@[simp] theorem travWaveMatrixCLM_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (e : ℝ × ℝ × ℝ × ℝ) :
    travWaveMatrixCLM A e =
      (A 0 0 * e.1 + A 0 1 * e.2.1 + A 0 2 * e.2.2.1 + A 0 3 * e.2.2.2,
       A 1 0 * e.1 + A 1 1 * e.2.1 + A 1 2 * e.2.2.1 + A 1 3 * e.2.2.2,
       A 2 0 * e.1 + A 2 1 * e.2.1 + A 2 2 * e.2.2.1 + A 2 3 * e.2.2.2,
       A 3 0 * e.1 + A 3 1 * e.2.1 + A 3 2 * e.2.2.1 + A 3 3 * e.2.2.2) := by rfl

/-- **General Fréchet derivative of `travWaveField`** (`main.tex`, §5.1.1). -/
theorem hasFDerivAt_travWaveField {σ η α β γ c d : ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hden : α + p.1 + β * p.2.2.1 ≠ 0) :
    let J := equilibriumJacobian σ η α β γ p.1 p.2.2.1
    HasFDerivAt (travWaveField σ η α β γ c d)
      (travWaveMatrixCLM (travWaveJacobianCoexist (J 0 0) (J 0 1) (J 1 0) (J 1 1) c d)) p := by
  intro J
  let S := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  let S' := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp S
  let L₁ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let L₂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp S
  let L₃ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp S'
  let L₄ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp S'
  have hd₁ : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) L₁ p := L₁.hasFDerivAt
  have hd₂ : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) L₂ p := L₂.hasFDerivAt
  have hd₃ : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) L₃ p := L₃.hasFDerivAt
  have hd₄ : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) L₄ p := L₄.hasFDerivAt
  have hden_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ α + q.1 + β * q.2.2.1)
      (L₁ + β • L₃) p := by
    simpa only [zero_add] using ((hasFDerivAt_const α p).fun_add hd₁).fun_add (hd₃.const_mul β)
  have hinv_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ (α + q.1 + β * q.2.2.1)⁻¹)
      ((-(1 / (α + p.1 + β * p.2.2.1) ^ 2)) • (L₁ + β • L₃)) p := by
    refine ((hasDerivAt_inv hden).hasFDerivAt.comp p hden_fd).congr_fderiv
      (ContinuousLinearMap.ext fun e ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      add_apply, smul_apply, smul_eq_mul, one_div]; ring
  have hfX := (hd₁.fun_sub hd₂).const_mul (c ^ 2)
  have hfW := (hd₃.fun_sub hd₄).const_mul (c ^ 2 / d)
  have hfY : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ reactionF₁ σ η α β q.1 q.2.2.1)
      ((J 0 0) • L₁ + (J 0 1) • L₃) p := by
    rw [show (fun q : ℝ × ℝ × ℝ × ℝ ↦ reactionF₁ σ η α β q.1 q.2.2.1) = fun q ↦
      (σ * (q.1 * q.1) * (1 - q.1) - η * q.1) - (q.1 * q.2.2.1) * (α + q.1 + β * q.2.2.1)⁻¹ from
      funext fun q ↦ by rw [reactionF₁_apply, sq, div_eq_mul_inv]]
    have hpoly := (((hd₁.fun_mul hd₁).const_mul σ).fun_mul
      ((hasFDerivAt_const (1 : ℝ) p).fun_sub hd₁)).fun_sub (hd₁.const_mul η)
    refine (hpoly.fun_sub ((hd₁.fun_mul hd₃).fun_mul hinv_fd)).congr_fderiv
      (ContinuousLinearMap.ext fun e ↦ ?_)
    dsimp only [J, L₁, L₃, S, S']; rw [equilibriumJacobian_def]
    simp only [sub_apply, add_apply, smul_apply, zero_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, inv_eq_one_div,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    set D := α + p.1 + β * p.2.2.1 with hD_def; field_simp; rw [hD_def]; ring
  have hfZ : HasFDerivAt (fun q : ℝ × ℝ × ℝ × ℝ ↦ reactionF₂ α β γ q.1 q.2.2.1)
      ((J 1 0) • L₁ + (J 1 1) • L₃) p := by
    rw [show (fun q : ℝ × ℝ × ℝ × ℝ ↦ reactionF₂ α β γ q.1 q.2.2.1) = fun q ↦
      (γ * (q.1 * q.2.2.1)) * (α + q.1 + β * q.2.2.1)⁻¹ - q.2.2.1 from
      funext fun q ↦ by rw [reactionF₂_apply, mul_assoc γ, div_eq_mul_inv]]
    refine ((((hd₁.fun_mul hd₃).const_mul γ).fun_mul hinv_fd).fun_sub hd₃).congr_fderiv
      (ContinuousLinearMap.ext fun e ↦ ?_)
    dsimp only [J, L₁, L₃, S, S']; rw [equilibriumJacobian_def]
    simp only [sub_apply, add_apply, smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, inv_eq_one_div, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    set D := α + p.1 + β * p.2.2.1 with hD_def; field_simp; rw [hD_def]; ring
  rw [show travWaveField σ η α β γ c d = fun q ↦
      (c ^ 2 * (q.1 - q.2.1), reactionF₁ σ η α β q.1 q.2.2.1,
       (c ^ 2 / d) * (q.2.2.1 - q.2.2.2), reactionF₂ α β γ q.1 q.2.2.1) from
      funext fun q ↦ travWaveField_apply _ _ _ _ _ _ _ q]
  refine (hfX.prodMk (hfY.prodMk (hfW.prodMk hfZ))).congr_fderiv
    (ContinuousLinearMap.ext fun e ↦ ?_)
  rw [travWaveMatrixCLM_apply, travWaveJacobianCoexist_def]; dsimp only [L₁, L₂, L₃, L₄, S, S']
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Matrix.of_apply, Matrix.cons_val, Fin.isValue]
  exact Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext (by ring) (by ring)))

/-- **Fréchet derivative of `travWaveField` at `ℰ₁`** (`main.tex`, lines 867–875). -/
theorem hasFDerivAt_travWaveField_equilibrium₁ {σ η α β γ c d : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hAllee : 4 * η < σ) :
    let u₁ := axialRoot₁ σ η
    HasFDerivAt (travWaveField σ η α β γ c d)
      (travWaveMatrixCLM (travWaveJacobianE₁
        (σ * u₁ * (1 - 2 * u₁)) (-(u₁ / (α + u₁))) (γ * u₁ / (α + u₁) - 1) c d))
      (travWaveEquilibrium₁ σ η) := by
  intro u₁; obtain ⟨_, _, hu₁_pos, hu₁_eq⟩ := axialRoot₁_props hη hAllee
  have hden0 : α + axialRoot₁ σ η ≠ 0 := (add_pos hα hu₁_pos).ne'
  refine (hasFDerivAt_travWaveField (p := travWaveEquilibrium₁ σ η)
    (by rw [travWaveEquilibrium₁_eq]; simpa using hden0)).congr_fderiv ?_
  congr 1; dsimp only [u₁]; rw [travWaveEquilibrium₁_eq, travWaveJacobianCoexist_def,
    travWaveJacobianE₁_def, equilibriumJacobian_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp
  · linear_combination hu₁_eq
  · field_simp [hden0]

/-- Sign relations at `ℰ₁`: `j₁ < 0`, `j₂ < 0`, and `b₃ = d * M > 0` (`main.tex`, line 874). -/
theorem travWaveJacobianE₁_entries_sign {σ η α γ d : ℝ}
    (hη : 0 < η) (hα : 0 < α) (hd : 0 < d) (hAllee : 4 * η < σ)
    (hM : 0 < travWaveGrowthRateM σ η α γ d) :
    let u₁ := axialRoot₁ σ η
    σ * u₁ * (1 - 2 * u₁) < 0 ∧ -(u₁ / (α + u₁)) < 0 ∧
      γ * u₁ / (α + u₁) - 1 = d * travWaveGrowthRateM σ η α γ d ∧
      0 < γ * u₁ / (α + u₁) - 1 := by
  intro u₁; obtain ⟨hσ, hu₁_half, hu₁_pos, _⟩ := axialRoot₁_props hη hAllee
  have hb₃_eq : γ * u₁ / (α + u₁) - 1 = d * travWaveGrowthRateM σ η α γ d := by
    rw [travWaveGrowthRateM_apply, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  exact ⟨mul_neg_of_pos_of_neg (mul_pos hσ hu₁_pos) (by linarith),
    neg_neg_of_pos (div_pos hu₁_pos (add_pos hα hu₁_pos)), hb₃_eq, hb₃_eq ▸ mul_pos hd hM⟩

/-- Characteristic determinant factorization of `travWaveJacobianE₁ j₁ j₂ b₃ c d`. -/
theorem det_sub_travWaveJacobianE₁ (j₁ j₂ b₃ c d μ : ℝ) :
    Matrix.det (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) - travWaveJacobianE₁ j₁ j₂ b₃ c d) =
      (μ ^ 2 - c ^ 2 * μ + c ^ 2 * j₁) * (μ ^ 2 - (c ^ 2 / d) * μ + (c ^ 2 / d) * b₃) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, travWaveJacobianE₁_def, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.isValue, smul_eq_mul]; norm_num; ring

/-- **Eigenvalue reality and minimum wave speed** (`main.tex`, lines 877–879). -/
theorem travWaveJacobianE₁_eigenvalues_real_iff {σ η α γ c d j₁ : ℝ}
    (hj₁ : j₁ < 0) (hc : 0 < c) (hd : 0 < d) (hM : 0 < travWaveGrowthRateM σ η α γ d) :
    let M := travWaveGrowthRateM σ η α γ d
    let lam₁ := (c ^ 2 + c * Real.sqrt (c ^ 2 - 4 * j₁)) / 2
    let lam₂ := (c ^ 2 - c * Real.sqrt (c ^ 2 - 4 * j₁)) / 2
    let lam₃ := (c ^ 2 + c * Real.sqrt (c ^ 2 - 4 * d ^ 2 * M)) / (2 * d)
    let lam₄ := (c ^ 2 - c * Real.sqrt (c ^ 2 - 4 * d ^ 2 * M)) / (2 * d)
    (lam₂ < 0 ∧ 0 < lam₁ ∧
      lam₁ ^ 2 - c ^ 2 * lam₁ + c ^ 2 * j₁ = 0 ∧ lam₂ ^ 2 - c ^ 2 * lam₂ + c ^ 2 * j₁ = 0) ∧
      ((∃ μ : ℝ, μ ^ 2 - (c ^ 2 / d) * μ + (c ^ 2 / d) * (d * M) = 0) ↔
        minWaveSpeed σ η α γ d ≤ c) ∧
      (minWaveSpeed σ η α γ d ≤ c →
        lam₃ ^ 2 - (c ^ 2 / d) * lam₃ + (c ^ 2 / d) * (d * M) = 0 ∧
        lam₄ ^ 2 - (c ^ 2 / d) * lam₄ + (c ^ 2 / d) * (d * M) = 0) := by
  intro M lam₁ lam₂ lam₃ lam₄
  have hdisc₁ : 0 < c ^ 2 - 4 * j₁ := by nlinarith [sq_nonneg c]
  have hsqrt₁_pos : 0 < Real.sqrt (c ^ 2 - 4 * j₁) := Real.sqrt_pos.mpr hdisc₁
  have hsq₁ : Real.sqrt (c ^ 2 - 4 * j₁) ^ 2 = c ^ 2 - 4 * j₁ := Real.sq_sqrt hdisc₁.le
  have hgt_c : c < Real.sqrt (c ^ 2 - 4 * j₁) := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlam₂_neg : lam₂ < 0 := by
    dsimp only [lam₂]; linarith [show c ^ 2 < c * Real.sqrt (c ^ 2 - 4 * j₁) by nlinarith]
  have hd0 : d ≠ 0 := hd.ne'
  have hspeed_iff : 0 ≤ c ^ 2 - 4 * d ^ 2 * M ↔ minWaveSpeed σ η α γ d ≤ c := by
    rw [minWaveSpeed_apply]; refine ⟨fun hnn ↦ le_of_sq_le_sq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hM.le]; linarith) hc.le, fun hle ↦ ?_⟩
    have hsq := sq_le_sq' (by linarith [mul_pos (mul_pos two_pos hd) (Real.sqrt_pos.mpr hM)]) hle
    rw [mul_pow, mul_pow, Real.sq_sqrt hM.le] at hsq; linarith
  have hpred_roots : ∀ hnn : 0 ≤ c ^ 2 - 4 * d ^ 2 * M,
      lam₃ ^ 2 - (c ^ 2 / d) * lam₃ + (c ^ 2 / d) * (d * M) = 0 ∧
      lam₄ ^ 2 - (c ^ 2 / d) * lam₄ + (c ^ 2 / d) * (d * M) = 0 := fun hnn ↦ by
    set S₂ : ℝ := Real.sqrt (c ^ 2 - 4 * d ^ 2 * M)
    have hsq₂ : S₂ ^ 2 = c ^ 2 - 4 * d ^ 2 * M := Real.sq_sqrt hnn
    have hz : S₂ ^ 2 - (c ^ 2 - 4 * d ^ 2 * M) = 0 := sub_eq_zero.mpr hsq₂
    exact ⟨(show lam₃ ^ 2 - (c ^ 2 / d) * lam₃ + (c ^ 2 / d) * (d * M) =
        c ^ 2 * (S₂ ^ 2 - (c ^ 2 - 4 * d ^ 2 * M)) / (4 * d ^ 2) by
        dsimp only [lam₃, S₂]; field_simp [hd0]; ring).trans (by rw [hz, mul_zero, zero_div]),
      (show lam₄ ^ 2 - (c ^ 2 / d) * lam₄ + (c ^ 2 / d) * (d * M) =
        c ^ 2 * (S₂ ^ 2 - (c ^ 2 - 4 * d ^ 2 * M)) / (4 * d ^ 2) by
        dsimp only [lam₄, S₂]; field_simp [hd0]; ring).trans (by rw [hz, mul_zero, zero_div])⟩
  refine ⟨⟨hlam₂_neg, by dsimp only [lam₁]; positivity,
      by dsimp only [lam₁]; linear_combination (c ^ 2 / 4) * hsq₁,
      by dsimp only [lam₂]; linear_combination (c ^ 2 / 4) * hsq₁⟩,
    ?_, fun hle ↦ hpred_roots (hspeed_iff.mpr hle)⟩
  rw [← hspeed_iff]; refine ⟨?_, fun hnn ↦ ⟨lam₃, (hpred_roots hnn).1⟩⟩
  rintro ⟨μ, hμ⟩
  have hid : c ^ 2 * (c ^ 2 - 4 * d ^ 2 * M) = (2 * d * μ - c ^ 2) ^ 2 -
      4 * d ^ 2 * (μ ^ 2 - (c ^ 2 / d) * μ + (c ^ 2 / d) * (d * M)) := by field_simp [hd0]; ring
  have hnum : 0 ≤ c ^ 2 * (c ^ 2 - 4 * d ^ 2 * M) := by
    rw [hid, hμ, mul_zero, sub_zero]; exact sq_nonneg _
  exact nonneg_of_mul_nonneg_right hnum (sq_pos_of_pos hc)

/-- **Fréchet derivative of `travWaveField` at `ℰ_*`** (`main.tex`, lines 880–886). -/
theorem hasFDerivAt_travWaveField_equilibriumCoexist {σ η α β γ c d uStar vStar : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hE : IsInteriorEquilibrium σ η α β γ (uStar, vStar)) :
    let a10' := -uStar * (2 * uStar - 1) * σ + uStar * vStar / (β * vStar + α + uStar) ^ 2
    HasFDerivAt (travWaveField σ η α β γ c d)
      (travWaveMatrixCLM (travWaveJacobianCoexist a10' (coexistenceJacA01 α β uStar vStar)
        (coexistenceJacB10 α β γ uStar vStar) (coexistenceJacB01 α β uStar vStar) c d))
      (travWaveEquilibriumCoexist uStar vStar) ∧
      equilibriumJacobian σ η α β γ uStar vStar 0 0 = a10' ∧
      a10' = coexistenceJacA10 σ α β uStar vStar +
        (uStar - 1) * vStar / (β * vStar + α + uStar) ^ 2 := by
  intro a10'
  rw [isInteriorEquilibrium_iff, temporalField_apply, reactionF₁_apply, reactionF₂_apply,
    Prod.mk.injEq] at hE
  dsimp only at hE; obtain ⟨hu, hv, hF₁, hF₂⟩ := hE
  have hD_pos : 0 < α + uStar + β * vStar := by linarith [mul_nonneg hβ hv.le]
  have hD_ne : α + uStar + β * vStar ≠ 0 := hD_pos.ne'
  have heq₁ : σ * uStar * (1 - uStar) - η - vStar / (α + uStar + β * vStar) = 0 := by
    have hmul : uStar * (σ * uStar * (1 - uStar) - η - vStar / (α + uStar + β * vStar)) = 0 := by
      rw [show uStar * (σ * uStar * (1 - uStar) - η - vStar / (α + uStar + β * vStar)) =
        (σ * uStar ^ 2 * (1 - uStar) - η * uStar) - uStar * vStar / (α + uStar + β * vStar) by
        field_simp [hD_ne]]; exact hF₁
    exact (mul_eq_zero.mp hmul).resolve_left hu.ne'
  have heq₂ : γ * uStar = α + uStar + β * vStar := by
    have hmul : vStar * (γ * uStar - (α + uStar + β * vStar)) = 0 := by
      rw [show γ * uStar * vStar / (α + uStar + β * vStar) - vStar =
        vStar * (γ * uStar - (α + uStar + β * vStar)) / (α + uStar + β * vStar) by
        field_simp [hD_ne], div_eq_zero_iff] at hF₂; exact hF₂.resolve_right hD_ne
    linarith [(mul_eq_zero.mp hmul).resolve_left hv.ne']
  have hJ00 : equilibriumJacobian σ η α β γ uStar vStar 0 0 = a10' := by
    rw [equilibriumJacobian_def]; dsimp only [a10', Matrix.of_apply, Matrix.cons_val_zero]
    rw [show β * vStar + α + uStar = α + uStar + β * vStar by ring]; linear_combination heq₁
  have hJ01 : equilibriumJacobian σ η α β γ uStar vStar 0 1 =
      coexistenceJacA01 α β uStar vStar := by
    rw [equilibriumJacobian_def, coexistenceJacA01_apply]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show β * vStar + α + uStar = α + uStar + β * vStar by ring]
  have hJ10 : equilibriumJacobian σ η α β γ uStar vStar 1 0 =
      coexistenceJacB10 α β γ uStar vStar := by
    rw [equilibriumJacobian_def, coexistenceJacB10_apply]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hJ11 : equilibriumJacobian σ η α β γ uStar vStar 1 1 =
      coexistenceJacB01 α β uStar vStar := by
    rw [equilibriumJacobian_def, coexistenceJacB01_apply]
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [heq₂, show β * vStar + α + uStar = α + uStar + β * vStar by ring]; field_simp [hD_ne]; ring
  refine ⟨(hasFDerivAt_travWaveField (p := travWaveEquilibriumCoexist uStar vStar)
    (by rw [travWaveEquilibriumCoexist_eq]; exact hD_ne)).congr_fderiv ?_, hJ00, ?_⟩
  · rw [travWaveEquilibriumCoexist_eq]; dsimp only; rw [hJ00, hJ01, hJ10, hJ11]
  · rw [coexistenceJacA10_apply]; dsimp only [a10']; ring

end Papers.arxiv_2302_02582
