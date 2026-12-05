module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carina Geldhauser, Michael Herrmann, Dirk
   Janßen, "Traveling phase interfaces in viscous forward-backward diffusion equations",
   arXiv:2311.11573, https://arxiv.org/abs/2311.11573, DOI:
   https://doi.org/10.1007/s10884-024-10382-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11573.ProfileBridge
public import Papers.arxiv_2311_11573.VanishingViscosity
public import Papers.arxiv_2311_11573.BilinearLimit

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Global Traveling-Wave Classification, Distributional Sharp-Interface Limit, and $\kappa = 0$ ODE

Completes the global classification of monotone traveling waves (`Main result` part 1, lines
544–560 and 573–586), the distributional parabolic PDE across the moving sharp interface at
$\nu = 0$ (line 337) together with the three reflected sharp-interface limits (lines 558–560), the
complete three-parameter distributional classification of the $\kappa = 0$ inhomogeneous linear ODE
(lines 1393–1399), and concrete intended-domain witnesses and source-errata counterexamples for
Carina Geldhauser, Michael Herrmann, and Dirk Janßen, *Traveling phase interfaces in viscous
forward-backward diffusion equations* (`arXiv:2311.11573v1`,
`paper.tex`).

## Main declarations

* Global two-parameter and shift-invariant monotone wave classification (`Main result` part 1,
  lines 548–551, 573–586): `travelingWaveProfile_injective_xi_sigma`,
  `existsUnique_xi_sigma_of_isViscousDiffusionSol`,
  `existsUnique_shift_xi_sigma_of_isViscousDiffusionSol`,
  `isViscousDiffusionSol_monotone_penetrating_iff`.
* Distributional parabolic PDE across the sharp interface ($\nu = 0$, line 337) and reflected
  sharp-interface wave limits (lines 558–560):
  `vanishingViscosityLimitProfile_distributional_ode`,
  `isViscousDiffusionSol_zero_vanishingViscosityLimit`, `vanishingViscosity_limit_reflectBoth`,
  `vanishingViscosity_limit_negValue`, `vanishingViscosity_limit_reflectSpace`.
* Complete 3-parameter classification of the $\kappa = 0$ inhomogeneous ODE (lines 1393–1399):
  `IsWeakBilinearInhomogODESol`, `IsBilinearInhomogODESol`, `bilinearGeneralSol`,
  `bilinearGeneralSol_injective`, `IsWeakBilinearInhomogODESol.existsUnique_continuous_ae_eq`,
  `isBilinearInhomogODESol_iff`, `existsUnique_bilinearGeneralSol_of_isBilinearInhomogODESol`,
  `isBilinearInhomogODESol_eq_bilinearLimitProfile_iff`.
* Concrete non-vacuity and `README.md#formalization-notes` counterexamples:
  `concrete_viscous_and_sharp_witness`,
  `bilinearCounterexampleProfile`, `bilinearInhomogODE_counterexample`,
  `thmConv2_proof_display_counterexample`.

## Source correspondence

* Lines 337, 544–560, 573–586: global monotone classification, $\nu = 0$ distributional PDE across
  $x = \xi(t)$, and Klein-four sharp-interface wave limits.
* Lines 1331–1332, 1382–1387, 1393–1399: sharp repairs and concrete counterexamples
  documented in `README.md#formalization-notes`.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2311_11573

/-! ### 1. Global Two-Parameter and Shift-Invariant Monotone Wave Classification -/

/-- Joint injectivity of `travelingWaveProfile ν κ S` in $(\Xi, \sigma)$ over $\Xi > 0$ and
$\sigma \in [\sigma_-(\Xi), \sigma_+(\Xi)]$ (`Main result` part 1). -/
theorem travelingWaveProfile_injective_xi_sigma {ν κ S Ξ₁ σ₁ Ξ₂ σ₂ : ℝ} (hν : 0 < ν)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hΞ₁ : 0 < Ξ₁) (hΞ₂ : 0 < Ξ₂)
    (hσ₁ : σ₁ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ₁) (sigmaUpperBound ν κ S Ξ₁))
    (hσ₂ : σ₂ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ₂) (sigmaUpperBound ν κ S Ξ₂))
    (hEq : travelingWaveProfile ν κ S Ξ₁ σ₁ = travelingWaveProfile ν κ S Ξ₂ σ₂) :
    Ξ₁ = Ξ₂ ∧ σ₁ = σ₂ := by
  have hS₁ := satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ₁ hσ₁
  have hS₂ := satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ₂ hσ₂
  have hΞ_eq : Ξ₁ = Ξ₂ := (strictMono_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ₁ hσ₁).injective <| by
    rw [hS₁.eval_pos_eq hΞ₁.le, congrFun hEq Ξ₂, hS₂.eval_pos_eq hΞ₂.le]
  subst hΞ_eq
  exact ⟨rfl, travelingWaveProfile_injective_sigma hν hκ₀.ne' hS hΞ₁ hEq⟩

/-- Unique $(\Xi, \sigma)$ classification of centered $C^1$ monotone traveling-wave profiles
solving `\label{PDE}` + `\label{trilin}` (`Main result` part 1, lines 548–551, 586–608). -/
theorem existsUnique_xi_sigma_of_isViscousDiffusionSol {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U) (hdU : ∀ X, 0 ≤ deriv U X)
    (hCenter : ∃ Ξ > 0, U (-Ξ) = -κ ∧ U Ξ = κ)
    (hPDE : IsViscousDiffusionSol ν (trilinPhiPrime κ) (travelingWave S U)) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧
      p.2 ∈ Set.Icc (sigmaLowerBound ν κ S p.1) (sigmaUpperBound ν κ S p.1) ∧
      U = travelingWaveProfile ν κ S p.1 p.2 := by
  obtain ⟨Ξ, hΞ, hL, hR⟩ := hCenter
  have hmono : Monotone U := monotone_of_deriv_nonneg (hU.differentiable one_ne_zero) hdU
  have hShape : SatisfiesProfileConstraints κ Ξ U := ⟨hU, hdU,
    fun X hX ↦ (hmono hX).trans_eq hL,
    fun X ⟨h1, h2⟩ ↦ ⟨hL.symm.trans_le (hmono h1), (hmono h2).trans_eq hR⟩,
    fun X hX ↦ hR.symm.trans_le (hmono hX)⟩
  obtain ⟨σ, ⟨hσ, hU_eq⟩, _⟩ :=
    existsUnique_sigma_of_isViscousDiffusionSol hν hκ₀ hκ₁ hS hΞ hPDE hShape
  refine ⟨(Ξ, σ), ⟨hΞ, hσ, hU_eq⟩, fun ⟨Ξ', σ'⟩ ⟨hΞ', hσ', hU_eq'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := travelingWaveProfile_injective_xi_sigma hν hκ₀ hκ₁ hS hΞ' hΞ hσ' hσ
    (hU_eq'.symm.trans hU_eq)
  rfl

/-- **Global Uncentered Monotone Traveling-Wave Classification (`Main result` part 1, lines
548–551, 573–586)**: every $C^1$ monotone profile $U$ penetrating both phases
($\exists X, U(X) < -\kappa$ and $\exists X, \kappa < U(X)$) whose traveling wave solves
`\label{PDE}` + `\label{trilin}` is strictly increasing, possesses a single phase interface, and
equals $X \mapsto \mathrm{travelingWaveProfile}\,\nu\,\kappa\,S\,\Xi\,\sigma\,(X - X_0)$ for a
unique triple $(X_0, \Xi, \sigma)$. -/
theorem existsUnique_shift_xi_sigma_of_isViscousDiffusionSol {ν κ S : ℝ} (hν : 0 < ν)
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) {U : ℝ → ℝ} (hU : ContDiff ℝ 1 U)
    (hmono : Monotone U) (hPenL : ∃ X, U X < -κ) (hPenR : ∃ X, κ < U X)
    (hPDE : IsViscousDiffusionSol ν (trilinPhiPrime κ) (travelingWave S U)) :
    StrictMono U ∧ ∃! q : ℝ × ℝ × ℝ, 0 < q.2.1 ∧
      q.2.2 ∈ Set.Icc (sigmaLowerBound ν κ S q.2.1) (sigmaUpperBound ν κ S q.2.1) ∧
      U = fun X ↦ travelingWaveProfile ν κ S q.2.1 q.2.2 (X - q.1) := by
  obtain ⟨xL, hxL⟩ := hPenL; obtain ⟨xR, hxR⟩ := hPenR
  let A : Set ℝ := {X | U X ≤ -κ}; let B : Set ℝ := {X | κ ≤ U X}
  have hA_bdd : BddAbove A := ⟨xR, fun X (hX : U X ≤ -κ) ↦ by
    by_contra hgt; linarith [hmono (not_le.mp hgt).le]⟩
  have hB_bdd : BddBelow B := ⟨xL, fun X (hX : κ ≤ U X) ↦ by
    by_contra hlt; linarith [hmono (not_le.mp hlt).le]⟩
  have ha_mem : sSup A ∈ A :=
    (isClosed_le hU.continuous continuous_const).csSup_mem ⟨xL, hxL.le⟩ hA_bdd
  have hb_mem : sInf B ∈ B :=
    (isClosed_le continuous_const hU.continuous).csInf_mem ⟨xR, hxR.le⟩ hB_bdd
  set a := sSup A; set b := sInf B
  have hUa : U a = -κ := le_antisymm ha_mem <| by
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hU.continuous.tendsto a).eventually (Iio_mem_nhds hlt))
    have hmem : a + δ / 2 ∈ A := le_of_lt <| hball (by
      rw [Real.dist_eq, show a + δ / 2 - a = δ / 2 by ring, abs_of_pos (half_pos hδ)]; linarith)
    linarith [le_csSup hA_bdd hmem]
  have hUb : U b = κ := le_antisymm (by
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hU.continuous.tendsto b).eventually (Ioi_mem_nhds hgt))
    have hmem : b - δ / 2 ∈ B := le_of_lt <| hball (by
      rw [Real.dist_eq, show b - δ / 2 - b = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ)]; linarith)
    linarith [csInf_le hB_bdd hmem]) hb_mem
  have hab : a < b := by by_contra hle; linarith [hmono (not_lt.mp hle)]
  set X₀ := (a + b) / 2; set Ξ := (b - a) / 2
  have hΞ : 0 < Ξ := by dsimp only [Ξ]; linarith
  let W : ℝ → ℝ := fun Y ↦ U (Y + X₀)
  have hW_cd : ContDiff ℝ 1 W := hU.comp (contDiff_id.add (contDiff_const (c := X₀)))
  have hdW : ∀ Y, 0 ≤ deriv W Y := fun Y ↦
    (hmono.comp (fun _ _ h ↦ add_le_add_left h X₀)).deriv_nonneg
  have hW_PDE : IsViscousDiffusionSol ν (trilinPhiPrime κ) (travelingWave S W) := by
    simpa [W, travelingWave_def, add_zero, show ∀ t x : ℝ, x + X₀ + S * t = x + S * t + X₀ by
      intro _ _; ring] using hPDE.shift 0 X₀
  obtain ⟨⟨Ξ₁, σ⟩, ⟨hΞ₁, hσ, hW_eq⟩, _⟩ := existsUnique_xi_sigma_of_isViscousDiffusionSol
    hν hκ₀ hκ₁ hS hW_cd hdW ⟨Ξ, hΞ, by
      dsimp only [W]; rw [show -Ξ + X₀ = a by dsimp [Ξ, X₀]; ring,
        show Ξ + X₀ = b by dsimp [Ξ, X₀]; ring]; exact ⟨hUa, hUb⟩⟩ hW_PDE
  have hU_eq : U = fun X ↦ travelingWaveProfile ν κ S Ξ₁ σ (X - X₀) := funext fun X ↦ by
    simpa [W, sub_add_cancel] using congrFun hW_eq (X - X₀)
  have hsm : StrictMono U := fun x y hxy ↦ by
    rw [hU_eq]
    exact strictMono_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ₁ hσ (by linarith)
  refine ⟨hsm, ⟨(X₀, Ξ₁, σ), ⟨hΞ₁, hσ, hU_eq⟩, fun ⟨X₀', Ξ', σ'⟩ ⟨hΞ', hσ', hU_eq'⟩ ↦ ?_⟩⟩
  have hS₁ := satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ₁ hσ
  have hS' := satisfiesProfileConstraints_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ' hσ'
  have hneg : X₀' - Ξ' = X₀ - Ξ₁ := hsm.injective <| by
    have h1 := congrFun hU_eq' (X₀' - Ξ'); have h2 := congrFun hU_eq (X₀ - Ξ₁)
    dsimp only at h1 h2
    rw [h1, h2, show X₀' - Ξ' - X₀' = -Ξ' by ring, show X₀ - Ξ₁ - X₀ = -Ξ₁ by ring,
      hS'.eval_neg_eq hΞ'.le, hS₁.eval_neg_eq hΞ₁.le]
  have hpos : X₀' + Ξ' = X₀ + Ξ₁ := hsm.injective <| by
    have h1 := congrFun hU_eq' (X₀' + Ξ'); have h2 := congrFun hU_eq (X₀ + Ξ₁)
    dsimp only at h1 h2
    rw [h1, h2, show X₀' + Ξ' - X₀' = Ξ' by ring, show X₀ + Ξ₁ - X₀ = Ξ₁ by ring,
      hS'.eval_pos_eq hΞ'.le, hS₁.eval_pos_eq hΞ₁.le]
  have hX₀_eq : X₀' = X₀ := by linarith
  have hΞ_eq : Ξ' = Ξ₁ := by linarith
  subst hX₀_eq hΞ_eq
  have hprof : travelingWaveProfile ν κ S Ξ' σ' = travelingWaveProfile ν κ S Ξ' σ :=
    funext fun Y ↦ by simpa [add_sub_cancel_right] using congrFun (hU_eq'.symm.trans hU_eq) (Y + X₀)
  rw [travelingWaveProfile_injective_sigma hν hκ₀.ne' hS hΞ' hprof]

/-- Bidirectional `iff` form of the global uncentered monotone traveling-wave classification
(`Main result` part 1, lines 548–551, 573–586). -/
theorem isViscousDiffusionSol_monotone_penetrating_iff {ν κ S : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (U : ℝ → ℝ) :
    (ContDiff ℝ 1 U ∧ Monotone U ∧ (∃ X, U X < -κ) ∧ (∃ X, κ < U X) ∧
      IsViscousDiffusionSol ν (trilinPhiPrime κ) (travelingWave S U)) ↔
      ∃ X₀ Ξ σ : ℝ, 0 < Ξ ∧
        σ ∈ Set.Icc (sigmaLowerBound ν κ S Ξ) (sigmaUpperBound ν κ S Ξ) ∧
        U = fun X ↦ travelingWaveProfile ν κ S Ξ σ (X - X₀) := by
  refine ⟨fun ⟨hU, hm, hL, hR, hPDE⟩ ↦ ?_, fun ⟨X₀, Ξ, σ, hΞ, hσ, hEq⟩ ↦ ?_⟩
  · obtain ⟨_, ⟨⟨X₀, Ξ, σ⟩, ⟨hΞ, hσ, hEq⟩, _⟩⟩ :=
      existsUnique_shift_xi_sigma_of_isViscousDiffusionSol hν hκ₀ hκ₁ hS hU hm hL hR hPDE
    exact ⟨X₀, Ξ, σ, hΞ, hσ, hEq⟩
  · subst hEq
    have hcd : ContDiff ℝ 1 (fun X ↦ travelingWaveProfile ν κ S Ξ σ (X - X₀)) :=
      (contDiff_one_travelingWaveProfile hν hκ₀.ne' hS hΞ σ).comp
        (contDiff_id.sub (contDiff_const (c := X₀)))
    have hsm : StrictMono fun X ↦ travelingWaveProfile ν κ S Ξ σ (X - X₀) := fun a b hab ↦
      strictMono_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ (by linarith)
    have hsep := strictPhaseSeparation_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ
    have hL : travelingWaveProfile ν κ S Ξ σ ((X₀ - Ξ - 1) - X₀) < -κ := by
      simpa [travelingWave_apply, show X₀ - Ξ - 1 - X₀ = -Ξ - 1 by ring] using
        hsep.1 0 (-Ξ - 1) (by linarith)
    have hR : κ < travelingWaveProfile ν κ S Ξ σ ((X₀ + Ξ + 1) - X₀) := by
      simpa [travelingWave_apply, show X₀ + Ξ + 1 - X₀ = Ξ + 1 by ring] using
        hsep.2.2 0 (Ξ + 1) (by linarith)
    have hPDE : IsViscousDiffusionSol ν (trilinPhiPrime κ)
        (travelingWave S fun X ↦ travelingWaveProfile ν κ S Ξ σ (X - X₀)) := by
      have hs := (isViscousDiffusionSol_travelingWaveProfile hν hκ₀ hκ₁ hS hΞ hσ).shift 0 (-X₀)
      simpa only [travelingWave_def, add_zero, sub_eq_add_neg, add_right_comm] using hs
    exact ⟨hcd, hsm.monotone, ⟨X₀ - Ξ - 1, hL⟩, ⟨X₀ + Ξ + 1, hR⟩, hPDE⟩

/-! ### 2. Distributional Parabolic PDE Across the Sharp Interface and Reflected Limits -/

private lemma loc_abs_cls {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x ↦ |f x|) volume := fun x ↦
  let ⟨s, hs, hi⟩ := hf x
  ⟨s, hs, hi.norm.congr (Eventually.of_forall fun a ↦ Real.norm_eq_abs (f a))⟩

private lemma exists_radius_tsupport_cls {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Set.Ioo (-R) R := by
  obtain ⟨r, hr⟩ := hf.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 1 + 1, by positivity, fun x hx ↦ ?_⟩
  have hx' := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hx
  exact ⟨by linarith [(abs_le.mp hx').1, le_max_left r 1],
    by linarith [(abs_le.mp hx').2, le_max_left r 1]⟩

private lemma sharp_branch_ibp {S α β γ : ℝ} (hS : S ≠ 0) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (a b : ℝ) :
    ∫ X in a..b, ((α + β * S⁻¹ * Real.exp (S * X)) * (-S * deriv ψ X) -
        (α + γ + β * S⁻¹ * Real.exp (S * X)) * deriv (deriv ψ) X) =
      ((-S * (α + β * S⁻¹ * Real.exp (S * b)) * ψ b -
          (α + γ + β * S⁻¹ * Real.exp (S * b)) * deriv ψ b + β * Real.exp (S * b) * ψ b) -
        (-S * (α + β * S⁻¹ * Real.exp (S * a)) * ψ a -
          (α + γ + β * S⁻¹ * Real.exp (S * a)) * deriv ψ a + β * Real.exp (S * a) * ψ a)) := by
  have hψ1 := (contDiff_infty_iff_deriv.mp hψ).2
  let Uf : ℝ → ℝ := fun X ↦ α + β * S⁻¹ * Real.exp (S * X)
  let Pf : ℝ → ℝ := fun X ↦ α + γ + β * S⁻¹ * Real.exp (S * X)
  let B : ℝ → ℝ := fun X ↦ -S * Uf X * ψ X - Pf X * deriv ψ X + β * Real.exp (S * X) * ψ X
  have hd_exp : ∀ X, HasDerivAt (fun Y ↦ Real.exp (S * Y)) (S * Real.exp (S * X)) X := fun X ↦
    (((hasDerivAt_id' X).const_mul S).exp).congr_deriv (by ring)
  have hdU : ∀ X, HasDerivAt Uf (β * Real.exp (S * X)) X := fun X ↦
    ((hasDerivAt_const X α).add ((hd_exp X).const_mul (β * S⁻¹))).congr_deriv (by field_simp; ring)
  have hdP : ∀ X, HasDerivAt Pf (β * Real.exp (S * X)) X := fun X ↦
    ((hasDerivAt_const X (α + γ)).add ((hd_exp X).const_mul (β * S⁻¹))).congr_deriv
      (by field_simp; ring)
  have hhd : ∀ X ∈ Set.uIcc a b, HasDerivAt B
      (Uf X * (-S * deriv ψ X) - Pf X * deriv (deriv ψ) X) X := fun X _ ↦ by
    have hd0 := (hψ.differentiable (by simp) X).hasDerivAt
    have hd1 := (hψ1.differentiable (by simp) X).hasDerivAt
    exact (((((hdU X).const_mul (-S)).fun_mul hd0).fun_sub ((hdP X).fun_mul hd1)).fun_add
      (((hd_exp X).const_mul β).fun_mul hd0)).congr_deriv (by ring)
  have hcexp : Continuous fun X : ℝ ↦ Real.exp (S * X) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcU : Continuous Uf := continuous_const.add (continuous_const.mul hcexp)
  have hcP : Continuous Pf := continuous_const.add (continuous_const.mul hcexp)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
    (((hcU.mul (continuous_const.mul (hψ.continuous_deriv (by simp)))).sub
      (hcP.mul (hψ1.continuous_deriv (by simp)))).intervalIntegrable a b)

/-- **1D Distributional Sharp-Interface ODE (`paper.tex` line 337)**: thanks to the Stefan
condition, `vanishingViscosityLimitProfile κ S η` satisfies $S U_0' = P_0''$ in
$\mathcal{D}'(\mathbb{R})$ across the jump at $X = 0$. -/
theorem vanishingViscosityLimitProfile_distributional_ode {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ X, vanishingViscosityLimitProfile κ S η X * (-S * deriv ψ X) ∂volume =
        ∫ X, vanishingViscosityLimitPressure κ S η X * iteratedDeriv 2 ψ X ∂volume := by
  intro ψ hψ hψ_cs
  have hψ1 := (contDiff_infty_iff_deriv.mp hψ).2
  rw [show iteratedDeriv 2 ψ = deriv (deriv ψ) by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  set U := vanishingViscosityLimitProfile κ S η
  set P := vanishingViscosityLimitPressure κ S η
  have hsm := strictMono_vanishingViscosityLimitProfile (κ := κ) hS hη
  have hU_loc : LocallyIntegrable U volume := hsm.monotone.locallyIntegrable
  have hP_loc : LocallyIntegrable P volume := by
    have hPm : Measurable P := by
      have hPe : P = fun X ↦ U X - sgnKappa κ (U X) :=
        funext fun X ↦ (vanishingViscosityLimitPressure_def κ S η X).trans (trilinPhiPrime_def κ _)
      exact hPe ▸ hsm.monotone.measurable.sub
        ((monotone_sgnKappa hκ₀.le).measurable.comp hsm.monotone.measurable)
    refine ((loc_abs_cls hU_loc).add (locallyIntegrable_const (1 : ℝ))).mono
      hPm.aestronglyMeasurable
      (ae_of_all _ fun X ↦ by
        simpa [P, vanishingViscosityLimitPressure_def, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ |U X| + 1)] using abs_trilinPhiPrime_le hκ₀.le (U X))
  have hint1 : Integrable (fun X ↦ U X * (-S * deriv ψ X)) volume := by
    simpa only [smul_eq_mul, Pi.mul_apply] using hU_loc.integrable_smul_right_of_hasCompactSupport
      (continuous_const.mul (hψ.continuous_deriv (by simp)))
      (hψ_cs.deriv.mul_left (f := fun _ ↦ -S))
  have hint2 : Integrable (fun X ↦ P X * deriv (deriv ψ) X) volume := by
    simpa only [smul_eq_mul] using hP_loc.integrable_smul_right_of_hasCompactSupport
      (hψ1.continuous_deriv (by simp)) hψ_cs.deriv.deriv
  let F : ℝ → ℝ := fun X ↦ U X * (-S * deriv ψ X) - P X * deriv (deriv ψ) X
  suffices hF0 : ∫ X, F X ∂volume = 0 by
    have hsub := integral_sub hint1 hint2; dsimp only [F] at hsub hF0; linarith
  obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport_cls hψ_cs
  have hz : ∀ {g : ℝ → ℝ} {x : ℝ}, tsupport g ⊆ Set.Ioo (-R) R → x ∉ Set.Ioo (-R) R → g x = 0 :=
    fun hs hx ↦ image_eq_zero_of_notMem_tsupport fun m ↦ hx (hs m)
  have hs1 := (tsupport_deriv_subset (f := ψ)).trans hsupp
  have hs2 := (tsupport_deriv_subset (f := deriv ψ)).trans hs1
  have hF_ii : ∀ a b, IntervalIntegrable F volume a b := fun a b ↦ intervalIntegrable_iff.mpr
    (((hint1.sub hint2).locallyIntegrable.integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) fun X hX ↦ by
        have hX' : X ∉ Set.Ioo (-R) R := fun m ↦ hX (Ioo_subset_Ioc_self m)
        simp [F, hz hs1 hX', hz hs2 hX'],
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals (hF_ii (-R) 0) (hF_ii 0 R)]
  have hIL := (intervalIntegral.integral_congr_ae (f := F) (by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with X hX0 hXmem
    rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at hXmem
    have hlt := lt_of_le_of_ne hXmem.2 hX0
    simp only [F, U, P, vanishingViscosityLimitPressure_eq_sub_sign hκ₀ hκ₁ hS hη hlt.ne,
      vanishingViscosityLimitProfile_of_neg hlt, Real.sign_of_neg hlt]; ring)).trans
    (sharp_branch_ibp (α := -κ - η * S⁻¹) (β := η) (γ := 1) hS.ne' hψ (-R) 0)
  have hIR := (intervalIntegral.integral_congr_ae (f := F) (by
    filter_upwards with X hXmem; rw [Set.uIoc_of_le hR.le] at hXmem
    simp only [F, U, P, vanishingViscosityLimitPressure_eq_sub_sign hκ₀ hκ₁ hS hη hXmem.1.ne',
      vanishingViscosityLimitProfile_of_pos hXmem.1, Real.sign_of_pos hXmem.1]; ring)).trans
    (sharp_branch_ibp (α := 2 - κ - (η + 2 * S) * S⁻¹) (β := η + 2 * S) (γ := -1) hS.ne' hψ 0 R)
  rw [hIL, hIR]
  simp only [mul_zero, Real.exp_zero, mul_one,
    hz hsupp (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R), hz hsupp (by simp : R ∉ Set.Ioo (-R) R),
    hz hs1 (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R), hz hs1 (by simp : R ∉ Set.Ioo (-R) R)]
  have := hS.ne'; field_simp; ring

private def movShearCls (S : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (q.1, q.2 - S * q.1)
  invFun p := (p.1, p.2 + S * p.1)
  left_inv q := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (continuous_const.mul continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul continuous_fst))

private lemma int_snd_mul_cls {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) {K : ℝ × ℝ → ℝ}
    (hKc : Continuous K) (hKcs : HasCompactSupport K) :
    Integrable (fun q : ℝ × ℝ ↦ f q.2 * K q) volume := by
  have hloc : LocallyIntegrable (fun q : ℝ × ℝ ↦ f q.2) volume := fun q ↦ by
    obtain ⟨s, hs, hsi⟩ := hf q.2
    refine ⟨Icc (q.1 - 1) (q.1 + 1) ×ˢ s,
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) hs, ?_⟩
    change Integrable (fun p : ℝ × ℝ ↦ f p.2) ((volume.prod volume).restrict _)
    rw [← Measure.prod_restrict]
    exact ((integrable_const (1 : ℝ)).mul_prod hsi).congr (ae_of_all _ fun _ ↦ by simp)
  simpa only [smul_eq_mul] using hloc.integrable_smul_right_of_hasCompactSupport hKc hKcs

private lemma contDiff_spaceDeriv_cls {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (testSpaceDeriv G) := by
  rw [show testSpaceDeriv G = fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1) from funext fun p ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun s y ↦ G (s, y))
      (hG.differentiable (by simp) p)).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (hG.fderiv_right (m := ∞) (by simp))

private lemma contDiff_timeDeriv_cls {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (testTimeDeriv G) :=
  (contDiff_spaceDeriv_cls (hG.comp (contDiff_snd.prodMk contDiff_fst))).comp
    (contDiff_snd.prodMk contDiff_fst)

private lemma tsupport_spaceDeriv_sub_cls (G : ℝ × ℝ → ℝ) :
    tsupport (testSpaceDeriv G) ⊆ tsupport G :=
  closure_minimal (fun p hp ↦ by
    by_contra hnot; have hev : (fun y ↦ G (p.1, y)) =ᶠ[𝓝 p.2] 0 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((isClosed_tsupport G).isOpen_compl.mem_nhds hnot)] with y hy
        using image_eq_zero_of_notMem_tsupport hy
    exact hp (by change deriv _ _ = 0; rw [hev.deriv_eq]; simp)) (isClosed_tsupport G)

private lemma hasCompactSupport_timeDeriv_cls {G : ℝ × ℝ → ℝ} (hcs : HasCompactSupport G) :
    HasCompactSupport (testTimeDeriv G) := by
  have hswap : HasCompactSupport (G ∘ Prod.swap) := hcs.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  exact (HasCompactSupport.of_support_subset_isCompact hswap.isCompact
    ((subset_tsupport _).trans (tsupport_spaceDeriv_sub_cls _))).comp_homeomorph
      (Homeomorph.prodComm ℝ ℝ)

/-- **2D Distributional Parabolic PDE Across the Sharp Interface (`paper.tex` line 337)**: at
$\nu = 0$, $u(t, x) = U_0(x + S t)$ satisfies $\partial_t u = \partial_x^2 p$ distributionally on
$\mathbb{R} \times \mathbb{R}$ (`IsViscousDiffusionSol 0 (trilinPhiPrime κ)`). -/
theorem isViscousDiffusionSol_zero_vanishingViscosityLimit {κ S η : ℝ} (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    IsViscousDiffusionSol 0 (trilinPhiPrime κ)
      (travelingWave S (vanishingViscosityLimitProfile κ S η)) := by
  set U := vanishingViscosityLimitProfile κ S η
  set P := vanishingViscosityLimitPressure κ S η
  have hsm := strictMono_vanishingViscosityLimitProfile (κ := κ) hS hη
  have hU_loc : LocallyIntegrable U volume := hsm.monotone.locallyIntegrable
  have hP_loc : LocallyIntegrable P volume := by
    have hPm : Measurable P := by
      have hPe : P = fun X ↦ U X - sgnKappa κ (U X) :=
        funext fun X ↦ (vanishingViscosityLimitPressure_def κ S η X).trans (trilinPhiPrime_def κ _)
      exact hPe ▸ hsm.monotone.measurable.sub
        ((monotone_sgnKappa hκ₀.le).measurable.comp hsm.monotone.measurable)
    refine ((loc_abs_cls hU_loc).add (locallyIntegrable_const (1 : ℝ))).mono
      hPm.aestronglyMeasurable
      (ae_of_all _ fun X ↦ by
        simpa [P, vanishingViscosityLimitPressure_def, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ |U X| + 1)] using abs_trilinPhiPrime_le hκ₀.le (U X))
  have hmp : MeasurePreserving (movShearCls S) volume volume :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.sub (measurable_const.mul measurable_fst)) (ae_of_all _ fun t ↦ by
        simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-(S * t))).map_eq)
  have hloc_pb : ∀ {f : ℝ → ℝ}, LocallyIntegrable f volume →
      LocallyIntegrable (fun p : ℝ × ℝ ↦ f (p.2 + S * p.1)) volume := fun {f} hf p ↦ by
    let e := (movShearCls S).symm
    have hmp_inv := hmp.symm (movShearCls S).toMeasurableEquiv
    have hf2 : LocallyIntegrable (fun q : ℝ × ℝ ↦ f q.2) volume := fun q ↦ by
      obtain ⟨s, hs, hsi⟩ := hf q.2
      refine ⟨Icc (q.1 - 1) (q.1 + 1) ×ˢ s,
        prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) hs, ?_⟩
      change Integrable (fun r : ℝ × ℝ ↦ f r.2) ((volume.prod volume).restrict _)
      rw [← Measure.prod_restrict]
      exact ((integrable_const (1 : ℝ)).mul_prod hsi).congr (ae_of_all _ fun _ ↦ by simp)
    obtain ⟨s, hs, hsi⟩ := hf2 (e p)
    exact ⟨e ⁻¹' s, e.continuous.continuousAt.preimage_mem_nhds hs,
      (hmp_inv.integrableOn_comp_preimage e.toMeasurableEquiv.measurableEmbedding).mpr hsi⟩
  refine ⟨hloc_pb hU_loc, (hloc_pb hP_loc).congr
    (ae_of_all _ fun p ↦ vanishingViscosityLimitPressure_def κ S η (p.2 + S * p.1)),
    fun φ hφ hcs ↦ ?_⟩
  let Φ : ℝ × ℝ → ℝ := φ ∘ movShearCls S
  have hΦ : ContDiff ℝ ∞ Φ := hφ.comp
    (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
  have hcs_Φ : HasCompactSupport Φ := hcs.comp_homeomorph (movShearCls S)
  have hφ_eq : ∀ s x, φ (s, x) = Φ (s, x + S * s) := fun s x ↦ by simp [Φ, movShearCls]
  have hdt_pt : ∀ t x, testTimeDeriv φ (t, x) =
      testTimeDeriv Φ (t, x + S * t) + S * testSpaceDeriv Φ (t, x + S * t) := fun t x ↦ by
    have hdiff := hΦ.differentiable (by simp) (t, x + S * t)
    have hγ : HasDerivAt (fun s ↦ x + S * s) S t := by
      simpa using ((hasDerivAt_id' t).const_mul S).const_add x
    have hd_t : testTimeDeriv Φ (t, x + S * t) = timeFDeriv Φ t (x + S * t) :=
      (hasDerivAt_parameterCurve hdiff).deriv
    have hd_x : testSpaceDeriv Φ (t, x + S * t) = fderiv ℝ Φ (t, x + S * t) (0, 1) :=
      (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun s y ↦ Φ (s, y)) hdiff).deriv
    change deriv (fun s ↦ φ (s, x)) t = _
    rw [show (fun s ↦ φ (s, x)) = fun s ↦ Φ (s, x + S * s) from funext fun s ↦ hφ_eq s x,
      (TauCeti.hasDerivAt_comp_prodMk (F := Φ) hdiff hγ).deriv, hd_t, hd_x, spatialFDeriv_apply,
      show ((0 : ℝ), S) = S • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
  have hdxx_eq : testSpaceSecondDeriv Φ = testSpaceDeriv (testSpaceDeriv Φ) :=
    funext fun _ ↦ by simp [iteratedDeriv_succ, testSpaceDeriv_def]
  have hcd_dxx : ContDiff ℝ ∞ (testSpaceSecondDeriv Φ) :=
    hdxx_eq ▸ contDiff_spaceDeriv_cls (contDiff_spaceDeriv_cls hΦ)
  have hcs_dxx : HasCompactSupport (testSpaceSecondDeriv Φ) :=
    HasCompactSupport.of_support_subset_isCompact hcs_Φ.isCompact
      ((subset_tsupport _).trans (hdxx_eq ▸
        (tsupport_spaceDeriv_sub_cls _).trans (tsupport_spaceDeriv_sub_cls Φ)))
  have hcs_dx : HasCompactSupport (testSpaceDeriv Φ) :=
    HasCompactSupport.of_support_subset_isCompact hcs_Φ.isCompact
      ((subset_tsupport _).trans (tsupport_spaceDeriv_sub_cls Φ))
  have hint_t : Integrable (fun q : ℝ × ℝ ↦ U q.2 * testTimeDeriv Φ q) volume :=
    int_snd_mul_cls hU_loc (contDiff_timeDeriv_cls hΦ).continuous
      (hasCompactSupport_timeDeriv_cls hcs_Φ)
  have hint_x : Integrable (fun q : ℝ × ℝ ↦ U q.2 * (-S * testSpaceDeriv Φ q)) volume :=
    (int_snd_mul_cls hU_loc (continuous_const.mul (contDiff_spaceDeriv_cls hΦ).continuous)
      (hcs_dx.mul_left (f := fun _ ↦ -S))).congr (ae_of_all _ fun _ ↦ rfl)
  have hint_R : Integrable (fun q : ℝ × ℝ ↦ P q.2 * testSpaceSecondDeriv Φ q) volume :=
    int_snd_mul_cls hP_loc hcd_dxx.continuous hcs_dxx
  have ht_zero : ∫ q : ℝ × ℝ, U q.2 * testTimeDeriv Φ q ∂volume = 0 := by
    change ∫ q : ℝ × ℝ, U q.2 * testTimeDeriv Φ q ∂(volume.prod volume) = 0
    rw [integral_prod_symm _ hint_t]
    refine (integral_congr_ae (ae_of_all _ fun X ↦ ?_)).trans (integral_zero ℝ ℝ)
    dsimp only; rw [integral_const_mul]
    set g : ℝ → ℝ := fun t ↦ Φ (t, X)
    have hg : ContDiff ℝ 1 g := (hΦ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport_cls
      (HasCompactSupport.of_support_subset_isCompact (hcs_Φ.isCompact.image continuous_fst)
        fun t (ht : g t ≠ 0) ↦ ⟨(t, X), subset_tsupport Φ ht, rfl⟩)
    have hz : ∀ {h : ℝ → ℝ} {t : ℝ}, tsupport h ⊆ Set.Ioo (-R) R → t ∉ Set.Ioo (-R) R → h t = 0 :=
      fun hs ht ↦ image_eq_zero_of_notMem_tsupport fun m ↦ ht (hs m)
    change U X * ∫ t, deriv g t ∂volume = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) fun t ht ↦
          hz ((tsupport_deriv_subset (f := g)).trans hsupp) (fun m ↦ ht (Ioo_subset_Ioc_self m)),
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt)
        ((hg.continuous_deriv le_rfl).intervalIntegrable (-R) R),
      hz hsupp (by simp : R ∉ Set.Ioo (-R) R), hz hsupp (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
      sub_self, mul_zero]
  have hic : ∀ g : ℝ × ℝ → ℝ, (∫ q, g (movShearCls S q) ∂volume) = ∫ p, g p ∂volume :=
    fun g ↦ hmp.integral_comp' (f := (movShearCls S).toMeasurableEquiv) g
  simp only [sq, zero_mul, add_zero]
  rw [← hic (fun p ↦ travelingWave S U p.1 p.2 * (-testTimeDeriv φ p)),
    ← hic (fun p ↦ trilinPhiPrime κ (travelingWave S U p.1 p.2) * testSpaceSecondDeriv φ p),
    show (∫ q : ℝ × ℝ, travelingWave S U (movShearCls S q).1 (movShearCls S q).2 *
        (-testTimeDeriv φ (movShearCls S q)) ∂volume) =
      -(∫ q : ℝ × ℝ, U q.2 * testTimeDeriv Φ q ∂volume) +
        ∫ q : ℝ × ℝ, U q.2 * (-S * testSpaceDeriv Φ q) ∂volume by
      rw [← integral_neg, ← integral_add hint_t.fun_neg hint_x]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      have h1 : travelingWave S U (movShearCls S q).1 (movShearCls S q).2 = U q.2 := by
        simp [movShearCls]
      have h2 : testTimeDeriv φ (movShearCls S q) =
          testTimeDeriv Φ q + S * testSpaceDeriv Φ q := by
        simpa [movShearCls, sub_add_cancel] using hdt_pt q.1 (q.2 - S * q.1)
      rw [h1, h2]; ring,
    ht_zero, neg_zero, zero_add]
  change ∫ q : ℝ × ℝ, U q.2 * (-S * testSpaceDeriv Φ q) ∂(volume.prod volume) =
    ∫ q : ℝ × ℝ, _ ∂(volume.prod volume)
  rw [show (∫ q : ℝ × ℝ, trilinPhiPrime κ
        (travelingWave S U (movShearCls S q).1 (movShearCls S q).2) *
        testSpaceSecondDeriv φ (movShearCls S q) ∂(volume.prod volume)) =
      ∫ q : ℝ × ℝ, P q.2 * testSpaceSecondDeriv Φ q ∂(volume.prod volume) from
    integral_congr_ae (ae_of_all _ fun q ↦ by
      dsimp only
      have h1 : travelingWave S U (movShearCls S q).1 (movShearCls S q).2 = U q.2 := by
        simp [movShearCls]
      have hdxx_q : testSpaceSecondDeriv φ (movShearCls S q) =
          testSpaceSecondDeriv Φ q := by
        change iteratedDeriv 2 (fun x ↦ φ (q.1, x)) (q.2 - S * q.1) = _
        simp_rw [hφ_eq q.1]
        rw [congrFun (iteratedDeriv_comp_add_const 2 (fun Y ↦ Φ (q.1, Y)) (S * q.1))
          (q.2 - S * q.1), sub_add_cancel, testSpaceSecondDeriv_apply]
      rw [h1, hdxx_q, ← vanishingViscosityLimitPressure_def]),
    integral_prod _ hint_x, integral_prod _ hint_R]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hcs_t : HasCompactSupport fun X ↦ Φ (t, X) :=
    HasCompactSupport.of_support_subset_isCompact (hcs_Φ.isCompact.image continuous_snd)
      fun X (hX : Φ (t, X) ≠ 0) ↦ ⟨(t, X), subset_tsupport Φ hX, rfl⟩
  exact vanishingViscosityLimitProfile_distributional_ode hκ₀ hκ₁ hS hη (fun X ↦ Φ (t, X))
    (hΦ.comp (contDiff_const.prodMk contDiff_id)) hcs_t

/-- Right-moving increasing sharp-interface wave limit (`Main result` symmetry, lines 558–560):
pointwise convergence off $x = S t$, `IsHystereticSharpInterfaceSol`, and distributional $\nu = 0$
parabolic PDE. -/
theorem vanishingViscosity_limit_reflectBoth {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S)
    (hη : 0 < η) :
    (∀ t x, x ≠ S * t →
      Tendsto (fun ν ↦ -relevantWaveProfile ν κ S η (-x + S * t)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-vanishingViscosityLimitProfile κ S η (-x + S * t)))) ∧
    IsHystereticSharpInterfaceSol κ (fun t ↦ S * t)
      (fun t x ↦ -vanishingViscosityLimitProfile κ S η (-x + S * t)) ∧
    IsViscousDiffusionSol 0 (trilinPhiPrime κ)
      (fun t x ↦ -vanishingViscosityLimitProfile κ S η (-x + S * t)) :=
  ⟨fun t x hx ↦ (tendsto_relevantWaveProfile_of_ne_zero_nu hκ₀ hκ₁ hS hη
      (by intro h0; exact hx (by linarith))).neg,
    isHystereticSharpInterfaceSol_reflectBoth_vanishingViscosityLimit hκ₀ hκ₁ hS hη,
    (isViscousDiffusionSol_zero_vanishingViscosityLimit hκ₀ hκ₁ hS hη).reflectBoth⟩

/-- Left-moving decreasing sharp-interface wave limit (`Main result` symmetry, lines 558–560):
pointwise convergence off $x = -S t$, distributional $\nu = 0$ parabolic PDE, classical bulk
diffusion, and strict decreasing phase separation across $\xi(t) = -S t$. -/
theorem vanishingViscosity_limit_negValue {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S)
    (hη : 0 < η) :
    (∀ t x, x ≠ -S * t →
      Tendsto (fun ν ↦ -relevantWaveProfile ν κ S η (x + S * t)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-vanishingViscosityLimitProfile κ S η (x + S * t)))) ∧
    (∀ t, StrictAnti (fun x ↦ -vanishingViscosityLimitProfile κ S η (x + S * t))) ∧
    (∀ t x, x < -S * t → κ < -vanishingViscosityLimitProfile κ S η (x + S * t)) ∧
    (∀ t x, -S * t < x → -vanishingViscosityLimitProfile κ S η (x + S * t) < -κ) ∧
    IsBulkDiffusionSol κ (fun t ↦ -S * t)
      (fun t x ↦ -vanishingViscosityLimitProfile κ S η (x + S * t)) ∧
    IsViscousDiffusionSol 0 (trilinPhiPrime κ)
      (fun t x ↦ -vanishingViscosityLimitProfile κ S η (x + S * t)) := by
  have hHys := isHystereticSharpInterfaceSol_vanishingViscosityLimit hκ₀ hκ₁ hS hη
  refine ⟨fun t x hx ↦ (tendsto_relevantWaveProfile_of_ne_zero_nu hκ₀ hκ₁ hS hη
      (by intro h0; exact hx (by linarith))).neg,
    fun t a b hab ↦ neg_lt_neg
      (strictMono_vanishingViscosityLimitProfile hS hη (by linarith)),
    fun t x hx ↦ by
      have h1 : x + S * t < 0 := by linarith
      linarith [vanishingViscosityLimitProfile_lt_neg_kappa (κ := κ) hS hη h1],
    fun t x hx ↦ by
      have h1 : 0 < x + S * t := by linarith
      linarith [kappa_lt_vanishingViscosityLimitProfile hκ₁ hS hη h1],
    fun t x hx ↦ ?_, (isViscousDiffusionSol_zero_vanishingViscosityLimit hκ₀ hκ₁ hS hη).negValue⟩
  obtain ⟨hdt, hcd, heq⟩ := hHys.2.1 t x hx
  have hp_neg : (fun y ↦ trilinPhiPrime κ (-vanishingViscosityLimitProfile κ S η (y + S * t))) =
      fun y ↦ -trilinPhiPrime κ (vanishingViscosityLimitProfile κ S η (y + S * t)) :=
    funext fun y ↦ trilinPhiPrime_neg κ _
  refine ⟨hdt.neg, hp_neg ▸ hcd.neg, ?_⟩
  have hdl : deriv (fun s ↦ -vanishingViscosityLimitProfile κ S η (x + S * s)) t =
      -deriv (fun s ↦ vanishingViscosityLimitProfile κ S η (x + S * s)) t :=
    hdt.hasDerivAt.neg.deriv
  have hdr : iteratedDeriv 2 (fun y ↦ -trilinPhiPrime κ
        (vanishingViscosityLimitProfile κ S η (y + S * t))) x =
      -iteratedDeriv 2 (fun y ↦ trilinPhiPrime κ
        (vanishingViscosityLimitProfile κ S η (y + S * t))) x := by
    change iteratedDeriv 2 (-fun y ↦ trilinPhiPrime κ
      (vanishingViscosityLimitProfile κ S η (y + S * t))) x = _
    rw [iteratedDeriv_neg]
  rw [hdl, hp_neg, hdr]; simp only [travelingWave_apply] at heq; rw [heq]

/-- Right-moving decreasing sharp-interface wave limit (`Main result` symmetry, lines 558–560):
pointwise convergence off $x = S t$, distributional $\nu = 0$ parabolic PDE, classical bulk
diffusion, and strict decreasing phase separation across $\xi(t) = S t$. -/
theorem vanishingViscosity_limit_reflectSpace {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S)
    (hη : 0 < η) :
    (∀ t x, x ≠ S * t →
      Tendsto (fun ν ↦ relevantWaveProfile ν κ S η (-x + S * t)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (vanishingViscosityLimitProfile κ S η (-x + S * t)))) ∧
    (∀ t, StrictAnti (fun x ↦ vanishingViscosityLimitProfile κ S η (-x + S * t))) ∧
    (∀ t x, x < S * t → κ < vanishingViscosityLimitProfile κ S η (-x + S * t)) ∧
    (∀ t x, S * t < x → vanishingViscosityLimitProfile κ S η (-x + S * t) < -κ) ∧
    IsBulkDiffusionSol κ (fun t ↦ S * t)
      (fun t x ↦ vanishingViscosityLimitProfile κ S η (-x + S * t)) ∧
    IsViscousDiffusionSol 0 (trilinPhiPrime κ)
      (fun t x ↦ vanishingViscosityLimitProfile κ S η (-x + S * t)) := by
  have hRB := isHystereticSharpInterfaceSol_reflectBoth_vanishingViscosityLimit hκ₀ hκ₁ hS hη
  refine ⟨fun t x hx ↦ tendsto_relevantWaveProfile_of_ne_zero_nu hκ₀ hκ₁ hS hη
      (by intro h0; exact hx (by linarith)),
    fun t a b hab ↦ strictMono_vanishingViscosityLimitProfile hS hη (by linarith),
    fun t x hx ↦ kappa_lt_vanishingViscosityLimitProfile hκ₁ hS hη (by linarith),
    fun t x hx ↦ vanishingViscosityLimitProfile_lt_neg_kappa hS hη (by linarith),
    fun t x hx ↦ ?_,
    (isViscousDiffusionSol_zero_vanishingViscosityLimit hκ₀ hκ₁ hS hη).reflectSpace⟩
  obtain ⟨hdt, hcd, heq⟩ := hRB.2.1 t x hx
  have hu_eq : (fun s ↦ vanishingViscosityLimitProfile κ S η (-x + S * s)) =
      fun s ↦ -(-vanishingViscosityLimitProfile κ S η (-x + S * s)) :=
    funext fun _ ↦ (neg_neg _).symm
  have hp_eq : (fun y ↦ trilinPhiPrime κ (vanishingViscosityLimitProfile κ S η (-y + S * t))) =
      fun y ↦ -trilinPhiPrime κ (-vanishingViscosityLimitProfile κ S η (-y + S * t)) :=
    funext fun y ↦ by rw [trilinPhiPrime_neg, neg_neg]
  refine ⟨hu_eq ▸ hdt.neg, hp_eq ▸ hcd.neg, ?_⟩
  have hdl : deriv (fun s ↦ vanishingViscosityLimitProfile κ S η (-x + S * s)) t =
      -deriv (fun s ↦ -vanishingViscosityLimitProfile κ S η (-x + S * s)) t := by
    rw [hu_eq]; exact hdt.hasDerivAt.neg.deriv
  have hdr : iteratedDeriv 2 (fun y ↦ -trilinPhiPrime κ
        (-vanishingViscosityLimitProfile κ S η (-y + S * t))) x =
      -iteratedDeriv 2 (fun y ↦ trilinPhiPrime κ
        (-vanishingViscosityLimitProfile κ S η (-y + S * t))) x := by
    change iteratedDeriv 2 (-fun y ↦ trilinPhiPrime κ
      (-vanishingViscosityLimitProfile κ S η (-y + S * t))) x = _
    rw [iteratedDeriv_neg]
  rw [hdl, hp_eq, hdr]; simp only [travelingWave_apply] at heq; rw [heq]

/-! ### 3. Complete 3-Parameter Classification of the $\kappa = 0$ Inhomogeneous ODE -/

/-- Locally integrable distributional weak solution predicate for the $\kappa = 0$ inhomogeneous
linear ODE $S U' - \nu^2 S U''' = (U - \mathrm{sgn}(X))''$ on $\mathbb{R}$ (lines 1395–1397). -/
def IsWeakBilinearInhomogODESol (ν S : ℝ) (U : ℝ → ℝ) : Prop :=
  LocallyIntegrable U volume ∧ ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
      ∫ X, (U X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume

theorem isWeakBilinearInhomogODESol_def (ν S : ℝ) (U : ℝ → ℝ) :
    IsWeakBilinearInhomogODESol ν S U = (LocallyIntegrable U volume ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
          ∫ X, (U X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume) := by rfl

@[simp, grind =] theorem isWeakBilinearInhomogODESol_iff {ν S : ℝ} {U : ℝ → ℝ} :
    IsWeakBilinearInhomogODESol ν S U ↔ LocallyIntegrable U volume ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
          ∫ X, (U X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume := Iff.rfl

/-- Continuous distributional solution predicate for the $\kappa = 0$ inhomogeneous linear ODE
$S U' - \nu^2 S U''' = (U - \mathrm{sgn}(X))''$ on $\mathbb{R}$ (lines 1395–1397). -/
def IsBilinearInhomogODESol (ν S : ℝ) (U : ℝ → ℝ) : Prop :=
  Continuous U ∧ ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
      ∫ X, (U X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume

theorem isBilinearInhomogODESol_def (ν S : ℝ) (U : ℝ → ℝ) :
    IsBilinearInhomogODESol ν S U = (Continuous U ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
          ∫ X, (U X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume) := by rfl

@[simp, grind =] theorem isBilinearInhomogODESol_iff_def {ν S : ℝ} {U : ℝ → ℝ} :
    IsBilinearInhomogODESol ν S U ↔ Continuous U ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
          ∫ X, (U X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume := Iff.rfl

/-- General 3-parameter solution family
$U(X) = U_*(X) + c_0 + c_- e^{\lambda_- X} + c_+ e^{\lambda_+ X}$ of
$S U' - \nu^2 S U''' = (U - \mathrm{sgn}(X))''$, where
$U_* = \mathrm{bilinearLimitProfile}\,\nu\,S\,0$. -/
noncomputable def bilinearGeneralSol (ν S c₀ cM cP X : ℝ) : ℝ :=
  bilinearLimitProfile ν S 0 X + c₀ + cM * Real.exp (lambdaMinus ν S * X) +
    cP * Real.exp (lambdaPlus ν S * X)

theorem bilinearGeneralSol_def (ν S c₀ cM cP : ℝ) : bilinearGeneralSol ν S c₀ cM cP = fun X ↦
    bilinearLimitProfile ν S 0 X + c₀ + cM * Real.exp (lambdaMinus ν S * X) +
      cP * Real.exp (lambdaPlus ν S * X) := by rfl

@[simp, grind =] theorem bilinearGeneralSol_apply (ν S c₀ cM cP X : ℝ) :
    bilinearGeneralSol ν S c₀ cM cP X = bilinearLimitProfile ν S 0 X + c₀ +
      cM * Real.exp (lambdaMinus ν S * X) + cP * Real.exp (lambdaPlus ν S * X) := by rfl

/-- Embedding of `bilinearLimitProfile ν S η` into `bilinearGeneralSol`:
$c_0 = -\eta / \lambda_+$, $c_- = 0$, $c_+ = \eta / \lambda_+$. -/
theorem bilinearLimitProfile_eq_bilinearGeneralSol (ν S η : ℝ) :
    bilinearLimitProfile ν S η =
      bilinearGeneralSol ν S (-η / lambdaPlus ν S) 0 (η / lambdaPlus ν S) := by
  ext X; simp only [bilinearLimitProfile_apply, bilinearGeneralSol_apply]; ring

/-- Injectivity of the 3-parameter map `(c₀, cM, cP) ↦ bilinearGeneralSol ν S c₀ cM cP`. -/
theorem bilinearGeneralSol_injective {ν S c₀ cM cP c₀' cM' cP' : ℝ} (hν : 0 < ν) (hS : 0 < S)
    (hEq : bilinearGeneralSol ν S c₀ cM cP = bilinearGeneralSol ν S c₀' cM' cP') :
    c₀ = c₀' ∧ cM = cM' ∧ cP = cP' := by
  have hlin : ∀ X : ℝ, (c₀ - c₀') + (cM - cM') * Real.exp (lambdaMinus ν S * X) +
      (cP - cP') * Real.exp (lambdaPlus ν S * X) = 0 := fun X ↦ by
    have hX := congrFun hEq X; simp only [bilinearGeneralSol_apply] at hX; linarith
  have hcM : cM = cM' := by
    have ht1 : Tendsto (fun X : ℝ ↦ (c₀ - c₀') * Real.exp (-lambdaMinus ν S * X)) atBot (nhds 0) :=
      by simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot (neg_pos.mpr (lambdaMinus_lt_zero hν hS)) tendsto_id)).const_mul _
    have ht2 : Tendsto (fun X : ℝ ↦
        (cP - cP') * Real.exp ((lambdaPlus ν S - lambdaMinus ν S) * X)) atBot (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot
        (sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)) tendsto_id)).const_mul _
    have ht := (ht1.add (tendsto_const_nhds (x := cM - cM'))).add ht2
    have hzero : (fun X : ℝ ↦ (c₀ - c₀') * Real.exp (-lambdaMinus ν S * X) + (cM - cM') +
        (cP - cP') * Real.exp ((lambdaPlus ν S - lambdaMinus ν S) * X)) = fun _ ↦ 0 :=
      funext fun X ↦ by
        have hm := congrArg (· * Real.exp (-lambdaMinus ν S * X)) (hlin X)
        rw [zero_mul, add_mul, add_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add,
          show lambdaMinus ν S * X + -lambdaMinus ν S * X = 0 by ring, Real.exp_zero, mul_one,
          show lambdaPlus ν S * X + -lambdaMinus ν S * X =
            (lambdaPlus ν S - lambdaMinus ν S) * X by ring] at hm
        exact hm
    rw [hzero] at ht; simp only [zero_add, add_zero] at ht
    exact sub_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds)
  subst hcM
  have hc₀ : c₀ = c₀' := by
    have ht : Tendsto (fun X : ℝ ↦ (c₀ - c₀') +
        (cP - cP') * Real.exp (lambdaPlus ν S * X)) atBot (nhds (c₀ - c₀')) := by
      simpa using (tendsto_const_nhds (x := c₀ - c₀')).add ((Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot (lambdaPlus_pos hν hS) tendsto_id)).const_mul (cP - cP'))
    have hz : (fun X : ℝ ↦ (c₀ - c₀') + (cP - cP') * Real.exp (lambdaPlus ν S * X)) = fun _ ↦ 0 :=
      funext fun X ↦ by simpa using hlin X
    rw [hz] at ht; exact sub_eq_zero.mp (tendsto_nhds_unique ht tendsto_const_nhds)
  subst hc₀
  have h0 := hlin 0; simp only [sub_self, zero_add, mul_zero, Real.exp_zero, mul_one] at h0
  exact ⟨rfl, rfl, sub_eq_zero.mp h0⟩

private lemma exp_homog_ibp {ν S r : ℝ} (hr : ν ^ 2 * S * r ^ 2 + r - S = 0) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    ∫ X, Real.exp (r * X) * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X -
        iteratedDeriv 2 ψ X) ∂volume = 0 := by
  have hψ1 := (contDiff_infty_iff_deriv.mp hψ).2; have hψ2 := (contDiff_infty_iff_deriv.mp hψ1).2
  obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport_cls hcs
  have hz : ∀ {g : ℝ → ℝ} {x : ℝ}, tsupport g ⊆ Set.Ioo (-R) R → x ∉ Set.Ioo (-R) R → g x = 0 :=
    fun hs hx ↦ image_eq_zero_of_notMem_tsupport fun m ↦ hx (hs m)
  have hs1 := (tsupport_deriv_subset (f := ψ)).trans hsupp
  have hs2 := (tsupport_deriv_subset (f := deriv ψ)).trans hs1
  have hs3 := (tsupport_deriv_subset (f := deriv (deriv ψ))).trans hs2
  have hit2 : iteratedDeriv 2 ψ = deriv (deriv ψ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [show iteratedDeriv 3 ψ = deriv (deriv (deriv ψ)) by rw [iteratedDeriv_succ, hit2], hit2]
  let B : ℝ → ℝ := fun X ↦ Real.exp (r * X) *
    (ν ^ 2 * S * deriv (deriv ψ) X - (ν ^ 2 * S * r + 1) * deriv ψ X +
      (ν ^ 2 * S * r ^ 2 + r - S) * ψ X)
  have hhd : ∀ X ∈ Set.uIcc (-R) R, HasDerivAt B
      (Real.exp (r * X) * (-S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X -
        deriv (deriv ψ) X)) X := fun X _ ↦ by
    have he := (((hasDerivAt_id' X).const_mul r).exp).congr_deriv
      (show _ = r * Real.exp (r * X) by ring)
    have hd0 := (hψ.differentiable (by simp) X).hasDerivAt
    have hd1 := (hψ1.differentiable (by simp) X).hasDerivAt
    have hd2 := (hψ2.differentiable (by simp) X).hasDerivAt
    exact (he.fun_mul (((hd2.const_mul (ν ^ 2 * S)).fun_sub
      (hd1.const_mul (ν ^ 2 * S * r + 1))).fun_add
      (hd0.const_mul (ν ^ 2 * S * r ^ 2 + r - S)))).congr_deriv (by
      linear_combination (r * Real.exp (r * X) * ψ X) * hr)
  have hcont : Continuous fun X ↦ Real.exp (r * X) * (-S * deriv ψ X +
      ν ^ 2 * S * deriv (deriv (deriv ψ)) X - deriv (deriv ψ) X) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((continuous_const.mul (hψ.continuous_deriv (by simp))).add
        (continuous_const.mul (hψ2.continuous_deriv (by simp)))).sub
        (hψ1.continuous_deriv (by simp)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) fun X hX ↦ by
        have hX' : X ∉ Set.Ioo (-R) R := fun m ↦ hX (Ioo_subset_Ioc_self m)
        simp [hz hs1 hX', hz hs2 hX', hz hs3 hX'],
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hhd (hcont.intervalIntegrable (-R) R)]
  simp [B, hz hsupp (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
    hz hsupp (by simp : R ∉ Set.Ioo (-R) R), hz hs1 (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
    hz hs1 (by simp : R ∉ Set.Ioo (-R) R), hz hs2 (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
    hz hs2 (by simp : R ∉ Set.Ioo (-R) R)]

private lemma integral_deriv_cs_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hcs : HasCompactSupport g) : ∫ X, deriv g X ∂volume = 0 := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport_cls hcs
  have hz : ∀ {f : ℝ → ℝ} {x : ℝ}, tsupport f ⊆ Set.Ioo (-R) R → x ∉ Set.Ioo (-R) R → f x = 0 :=
    fun hs hx ↦ image_eq_zero_of_notMem_tsupport fun m ↦ hx (hs m)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) fun X hX ↦
        hz ((tsupport_deriv_subset (f := g)).trans hsupp) (fun m ↦ hX (Ioo_subset_Ioc_self m)),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun X _ ↦ (hg.differentiable one_ne_zero X).hasDerivAt)
      ((hg.continuous_deriv le_rfl).intervalIntegrable (-R) R),
    hz hsupp (by simp : R ∉ Set.Ioo (-R) R), hz hsupp (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
    sub_self]

/-- Every `bilinearGeneralSol ν S c₀ cM cP` solves `IsBilinearInhomogODESol ν S` ($\nu, S > 0$). -/
theorem isBilinearInhomogODESol_bilinearGeneralSol {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S)
    (c₀ cM cP : ℝ) : IsBilinearInhomogODESol ν S (bilinearGeneralSol ν S c₀ cM cP) := by
  have hc : Continuous (bilinearGeneralSol ν S c₀ cM cP) :=
    (((continuous_bilinearLimitProfile ν S 0).add continuous_const).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  refine ⟨hc, fun ψ hψ hcs ↦ ?_⟩
  have hψ1 := (contDiff_infty_iff_deriv.mp hψ).2; have hψ2 := (contDiff_infty_iff_deriv.mp hψ1).2
  have hit2 : iteratedDeriv 2 ψ = deriv (deriv ψ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hit3 : iteratedDeriv 3 ψ = deriv (deriv (deriv ψ)) := by rw [iteratedDeriv_succ, hit2]
  let K₁ : ℝ → ℝ := fun X ↦ -S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X
  let K₂ : ℝ → ℝ := iteratedDeriv 2 ψ
  let K : ℝ → ℝ := fun X ↦ K₁ X - K₂ X
  have hK₁_c : Continuous K₁ := (continuous_const.mul (hψ.continuous_deriv (by simp))).add
    (continuous_const.mul (hit3 ▸ hψ2.continuous_deriv (by simp)))
  have hK₂_c : Continuous K₂ := by dsimp [K₂]; rw [hit2]; exact hψ1.continuous_deriv (by simp)
  have hK₁_cs : HasCompactSupport K₁ := (hcs.deriv.mul_left (f := fun _ ↦ -S)).add
    ((hit3 ▸ hcs.deriv.deriv.deriv).mul_left (f := fun _ ↦ ν ^ 2 * S))
  have hK₂_cs : HasCompactSupport K₂ := by dsimp [K₂]; rw [hit2]; exact hcs.deriv.deriv
  have hK_c : Continuous K := hK₁_c.sub hK₂_c
  have hK_cs : HasCompactSupport K := hK₁_cs.sub hK₂_cs
  let H : ℝ → ℝ := fun X ↦ c₀ + cM * Real.exp (lambdaMinus ν S * X) +
    cP * Real.exp (lambdaPlus ν S * X)
  have hH_c : Continuous H := (continuous_const.add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hi_m : ∀ {f g : ℝ → ℝ}, LocallyIntegrable f volume → Continuous g → HasCompactSupport g →
      Integrable (fun X ↦ f X * g X) volume := fun hf hg hgs ↦ by
    simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hg hgs
  have hU0_loc : LocallyIntegrable (bilinearLimitProfile ν S 0) volume :=
    (continuous_bilinearLimitProfile ν S 0).locallyIntegrable
  have hsgn_loc : LocallyIntegrable Real.sign volume :=
    (locallyIntegrable_const (1 : ℝ)).mono
      ((show sgnKappa 0 = Real.sign from funext sgnKappa_zero_left) ▸
        (monotone_sgnKappa le_rfl).measurable.aestronglyMeasurable)
      (ae_of_all _ fun X ↦ by simpa [Real.norm_eq_abs] using abs_sgnKappa_le_one le_rfl X)
  have h0_ode : ∫ X, bilinearLimitProfile ν S 0 X * K₁ X ∂volume =
      ∫ X, (bilinearLimitProfile ν S 0 X - Real.sign X) * K₂ X ∂volume :=
    bilinearLimitProfile_distributional_ode (η := 0) hν hS ψ hψ hcs
  have hH_zero : ∫ X, H X * K X ∂volume = 0 := by
    have hc0_int : ∫ X, K X ∂volume = 0 := by
      have hi1 : Integrable (fun X ↦ -S * deriv ψ X) volume :=
        (hψ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcs.deriv |>.const_mul (-S)
      have hi3 : Integrable (fun X ↦ ν ^ 2 * S * deriv (deriv (deriv ψ)) X) volume :=
        (hψ2.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcs.deriv.deriv.deriv
          |>.const_mul (ν ^ 2 * S)
      have hi2 : Integrable (deriv (deriv ψ)) volume :=
        (hψ1.continuous_deriv (by simp)).integrable_of_hasCompactSupport hcs.deriv.deriv
      change ∫ X, (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X -
        iteratedDeriv 2 ψ X) ∂volume = 0
      have h13 : ∫ X, (-S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X) ∂volume =
          (∫ X, -S * deriv ψ X ∂volume) +
            ∫ X, ν ^ 2 * S * deriv (deriv (deriv ψ)) X ∂volume :=
        (integral_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans (integral_add hi1 hi3)
      have hsub : ∫ X, (-S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X -
          deriv (deriv ψ) X) ∂volume =
          (∫ X, (-S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X) ∂volume) -
            ∫ X, deriv (deriv ψ) X ∂volume :=
        (integral_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans (integral_sub (hi1.add hi3) hi2)
      rw [hit3, hit2, hsub, h13, integral_const_mul, integral_const_mul,
        integral_deriv_cs_eq_zero (hψ.of_le (by simp)) hcs,
        integral_deriv_cs_eq_zero (hψ2.of_le (by simp)) hcs.deriv.deriv,
        integral_deriv_cs_eq_zero (hψ1.of_le (by simp)) hcs.deriv]; ring
    have heM : ∫ X, Real.exp (lambdaMinus ν S * X) * K X ∂volume = 0 :=
      exp_homog_ibp (lambdaMinus_char_eq hν hS) hψ hcs
    have heP : ∫ X, Real.exp (lambdaPlus ν S * X) * K X ∂volume = 0 :=
      exp_homog_ibp (lambdaPlus_char_eq hν hS) hψ hcs
    have hi0 : Integrable (fun X ↦ c₀ * K X) volume :=
      (hK_c.integrable_of_hasCompactSupport hK_cs).const_mul c₀
    have hiM : Integrable (fun X ↦ cM * (Real.exp (lambdaMinus ν S * X) * K X)) volume :=
      (hi_m (Real.continuous_exp.comp (continuous_const.mul continuous_id)).locallyIntegrable
        hK_c hK_cs).const_mul cM
    have hiP : Integrable (fun X ↦ cP * (Real.exp (lambdaPlus ν S * X) * K X)) volume :=
      (hi_m (Real.continuous_exp.comp (continuous_const.mul continuous_id)).locallyIntegrable
        hK_c hK_cs).const_mul cP
    have hsplit : ∫ X, H X * K X ∂volume = ((∫ X, c₀ * K X ∂volume) +
        ∫ X, cM * (Real.exp (lambdaMinus ν S * X) * K X) ∂volume) +
        ∫ X, cP * (Real.exp (lambdaPlus ν S * X) * K X) ∂volume := by
      have h12 : ∫ X, (c₀ * K X + cM * (Real.exp (lambdaMinus ν S * X) * K X)) ∂volume =
          (∫ X, c₀ * K X ∂volume) +
            ∫ X, cM * (Real.exp (lambdaMinus ν S * X) * K X) ∂volume :=
        (integral_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans (integral_add hi0 hiM)
      have h123 : ∫ X, H X * K X ∂volume =
          (∫ X, (c₀ * K X + cM * (Real.exp (lambdaMinus ν S * X) * K X)) ∂volume) +
            ∫ X, cP * (Real.exp (lambdaPlus ν S * X) * K X) ∂volume :=
        (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [H]; ring)).trans
          (integral_add (hi0.add hiM) hiP)
      rw [h123, h12]
    rw [hsplit, integral_const_mul, integral_const_mul, integral_const_mul, hc0_int, heM, heP]
    ring
  have hL : ∫ X, bilinearGeneralSol ν S c₀ cM cP X * K₁ X ∂volume =
      (∫ X, bilinearLimitProfile ν S 0 X * K₁ X ∂volume) + ∫ X, H X * K₁ X ∂volume := by
    rw [← integral_add (hi_m hU0_loc hK₁_c hK₁_cs) (hi_m hH_c.locallyIntegrable hK₁_c hK₁_cs)]
    exact integral_congr_ae (ae_of_all _ fun X ↦ by
      simp only [bilinearGeneralSol_apply]; dsimp [H]; ring)
  have hR : ∫ X, (bilinearGeneralSol ν S c₀ cM cP X - Real.sign X) * K₂ X ∂volume =
      (∫ X, (bilinearLimitProfile ν S 0 X - Real.sign X) * K₂ X ∂volume) +
        ∫ X, H X * K₂ X ∂volume := by
    rw [← integral_add (hi_m (f := fun X ↦ bilinearLimitProfile ν S 0 X - Real.sign X)
        (hU0_loc.sub hsgn_loc) hK₂_c hK₂_cs)
      (hi_m hH_c.locallyIntegrable hK₂_c hK₂_cs)]
    exact integral_congr_ae (ae_of_all _ fun X ↦ by
      simp only [bilinearGeneralSol_apply]; dsimp [H]; ring)
  have hHK : (∫ X, H X * K₁ X ∂volume) - ∫ X, H X * K₂ X ∂volume = ∫ X, H X * K X ∂volume := by
    rw [← integral_sub (hi_m hH_c.locallyIntegrable hK₁_c hK₁_cs)
      (hi_m hH_c.locallyIntegrable hK₂_c hK₂_cs)]
    exact integral_congr_ae (ae_of_all _ fun X ↦ by dsimp [K]; ring)
  change ∫ X, bilinearGeneralSol ν S c₀ cM cP X * K₁ X ∂volume =
    ∫ X, (bilinearGeneralSol ν S c₀ cM cP X - Real.sign X) * K₂ X ∂volume
  linarith

private lemma weakBilinear_sub_shift {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) {U : ℝ → ℝ}
    (hU : IsWeakBilinearInhomogODESol ν S U) :
    ∃ c₀ : ℝ, IsWeakTravelingWaveDerivSol ν 1 S (-1)
      (fun X ↦ U X - bilinearLimitProfile ν S 0 X - c₀) := by
  let W : ℝ → ℝ := fun X ↦ U X - bilinearLimitProfile ν S 0 X
  have hU0_loc : LocallyIntegrable (bilinearLimitProfile ν S 0) volume :=
    (continuous_bilinearLimitProfile ν S 0).locallyIntegrable
  have hsgn_loc : LocallyIntegrable Real.sign volume :=
    (locallyIntegrable_const (1 : ℝ)).mono
      ((show sgnKappa 0 = Real.sign from funext sgnKappa_zero_left) ▸
        (monotone_sgnKappa le_rfl).measurable.aestronglyMeasurable)
      (ae_of_all _ fun X ↦ by simpa [Real.norm_eq_abs] using abs_sgnKappa_le_one le_rfl X)
  have hW_loc : LocallyIntegrable W volume := hU.1.sub hU0_loc
  have hi_m : ∀ {f g : ℝ → ℝ}, LocallyIntegrable f volume → Continuous g → HasCompactSupport g →
      Integrable (fun X ↦ f X * g X) volume := fun hf hg hgs ↦ by
    simpa only [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hg hgs
  let L : (ℝ → ℝ) → ℝ → ℝ := fun φ X ↦ S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X + deriv φ X
  have hL_cont : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → Continuous (L φ) := fun {φ} hφ ↦ by
    have hφ1 := (contDiff_infty_iff_deriv.mp hφ).2
    have hit : iteratedDeriv 2 φ = deriv (deriv φ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((continuous_const.mul hφ.continuous).sub
      (continuous_const.mul (hit ▸ hφ1.continuous_deriv (by simp)))).add
      (hφ.continuous_deriv (by simp))
  have hL_cs : ∀ {φ : ℝ → ℝ}, HasCompactSupport φ → HasCompactSupport (L φ) := fun {φ} hφ_cs ↦ by
    have hit : iteratedDeriv 2 φ = deriv (deriv φ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hφ_cs.mul_left (f := fun _ ↦ S)).sub
      ((hit ▸ hφ_cs.deriv.deriv).mul_left (f := fun _ ↦ ν ^ 2 * S))).add hφ_cs.deriv
  have hW_orth : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ X, W X * L (deriv ψ) X ∂volume = 0 := fun ψ hψ hcs ↦ by
    have hψ1 := (contDiff_infty_iff_deriv.mp hψ).2; have hψ2 := (contDiff_infty_iff_deriv.mp hψ1).2
    have hit2 : iteratedDeriv 2 ψ = deriv (deriv ψ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hit3 : iteratedDeriv 3 ψ = deriv (deriv (deriv ψ)) := by rw [iteratedDeriv_succ, hit2]
    let K₁ : ℝ → ℝ := fun X ↦ -S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X
    let K₂ : ℝ → ℝ := iteratedDeriv 2 ψ
    have hK₁_c : Continuous K₁ := (continuous_const.mul (hψ.continuous_deriv (by simp))).add
      (continuous_const.mul (hit3 ▸ hψ2.continuous_deriv (by simp)))
    have hK₂_c : Continuous K₂ := by dsimp [K₂]; rw [hit2]; exact hψ1.continuous_deriv (by simp)
    have hK₁_cs : HasCompactSupport K₁ := (hcs.deriv.mul_left (f := fun _ ↦ -S)).add
      ((hit3 ▸ hcs.deriv.deriv.deriv).mul_left (f := fun _ ↦ ν ^ 2 * S))
    have hK₂_cs : HasCompactSupport K₂ := by dsimp [K₂]; rw [hit2]; exact hcs.deriv.deriv
    have h0 : ∫ X, bilinearLimitProfile ν S 0 X * K₁ X ∂volume =
        ∫ X, (bilinearLimitProfile ν S 0 X - Real.sign X) * K₂ X ∂volume :=
      bilinearLimitProfile_distributional_ode (η := 0) hν hS ψ hψ hcs
    have h1 : ∫ X, U X * K₁ X ∂volume = ∫ X, (U X - Real.sign X) * K₂ X ∂volume := hU.2 ψ hψ hcs
    have hsub1 : ∫ X, W X * K₁ X ∂volume =
        (∫ X, U X * K₁ X ∂volume) - ∫ X, bilinearLimitProfile ν S 0 X * K₁ X ∂volume := by
      rw [← integral_sub (hi_m hU.1 hK₁_c hK₁_cs) (hi_m hU0_loc hK₁_c hK₁_cs)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [W]; ring)
    have hsub2 : ∫ X, W X * K₂ X ∂volume = (∫ X, (U X - Real.sign X) * K₂ X ∂volume) -
        ∫ X, (bilinearLimitProfile ν S 0 X - Real.sign X) * K₂ X ∂volume := by
      rw [← integral_sub (hi_m (f := fun X ↦ U X - Real.sign X) (hU.1.sub hsgn_loc) hK₂_c hK₂_cs)
        (hi_m (f := fun X ↦ bilinearLimitProfile ν S 0 X - Real.sign X)
          (hU0_loc.sub hsgn_loc) hK₂_c hK₂_cs)]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [W]; ring)
    have hLd : ∀ X, L (deriv ψ) X = -K₁ X + K₂ X := fun X ↦ by
      dsimp only [L, K₁, K₂]
      rw [hit2, hit3, iteratedDeriv_succ, iteratedDeriv_one]
      ring
    have htot : ∫ X, W X * L (deriv ψ) X ∂volume =
        -(∫ X, W X * K₁ X ∂volume) + ∫ X, W X * K₂ X ∂volume := by
      rw [← integral_neg, ← integral_add (hi_m hW_loc hK₁_c hK₁_cs).fun_neg
        (hi_m hW_loc hK₂_c hK₂_cs)]
      exact integral_congr_ae (ae_of_all _ fun X ↦ by dsimp only; rw [hLd X]; ring)
    linarith
  let β : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := β.normed (volume : Measure ℝ)
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρ_cs : HasCompactSupport ρ := β.hasCompactSupport_normed
  let c₀ : ℝ := (1 / S) * ∫ X, W X * L ρ X ∂volume
  refine ⟨c₀, hW_loc.sub (locallyIntegrable_const c₀), fun φ hφ hφ_cs ↦ ?_⟩
  obtain ⟨R₁, hR₁, hs₁⟩ := exists_radius_tsupport_cls hφ_cs
  obtain ⟨R₂, _, hs₂⟩ := exists_radius_tsupport_cls hρ_cs
  set R := max R₁ R₂
  have hR : 0 < R := hR₁.trans_le (le_max_left R₁ R₂)
  have hφ_sub : tsupport φ ⊆ Set.Ioo (-R) R := hs₁.trans
    (Ioo_subset_Ioo (neg_le_neg (le_max_left R₁ R₂)) (le_max_left R₁ R₂))
  have hρ_sub : tsupport ρ ⊆ Set.Ioo (-R) R := hs₂.trans
    (Ioo_subset_Ioo (neg_le_neg (le_max_right R₁ R₂)) (le_max_right R₁ R₂))
  let Iφ : ℝ := ∫ y, φ y ∂volume
  have hη_int0 : ∫ t, (φ t - Iφ * ρ t) ∂volume = 0 := by
    rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφ_cs)
      ((hρ.continuous.integrable_of_hasCompactSupport hρ_cs).const_mul Iφ),
      integral_const_mul, β.integral_normed, mul_one, sub_self]
  obtain ⟨ψ, hψ_cd, hψ_supp, hψ_d⟩ :=
    (hφ.sub (contDiff_const.mul hρ)).exists_contDiff_deriv_eq_of_integral_eq_zero
      ((tsupport_sub _ _).trans (union_subset hφ_sub (tsupport_mul_subset_right.trans hρ_sub)))
      hη_int0
  have hψ_cs : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
      ((subset_tsupport _).trans (hψ_supp.trans Ioo_subset_Icc_self))
  have hW_ψ := hW_orth ψ hψ_cd hψ_cs
  have hL_lin : ∀ X, L (deriv ψ) X = L φ X - Iφ * L ρ X := fun X ↦ by
    rw [hψ_d]; dsimp only [L]
    have hcd1 : ContDiffAt ℝ 2 φ X := hφ.contDiffAt.of_le (by simp)
    have hcd2 : ContDiffAt ℝ 2 (fun y ↦ Iφ * ρ y) X :=
      (contDiff_const.mul hρ).contDiffAt.of_le (by simp)
    have hd1 := (hφ.differentiable (by simp) X).hasDerivAt
    have hd2 := ((hρ.differentiable (by simp) X).hasDerivAt.const_mul Iφ)
    change S * (φ X - Iφ * ρ X) - ν ^ 2 * S * iteratedDeriv 2 (φ - fun y ↦ Iφ * ρ y) X +
      deriv (fun y ↦ φ y - Iφ * ρ y) X = _
    rw [iteratedDeriv_sub hcd1 hcd2, iteratedDeriv_const_mul_field,
      (hd1.fun_sub hd2).deriv]; ring
  have hW_eq : ∫ X, W X * L φ X ∂volume = c₀ * S * Iφ := by
    have hsp : ∫ X, W X * L (deriv ψ) X ∂volume =
        (∫ X, W X * L φ X ∂volume) - Iφ * ∫ X, W X * L ρ X ∂volume := by
      rw [← integral_const_mul, ← integral_sub (hi_m hW_loc (hL_cont hφ) (hL_cs hφ_cs))
        ((hi_m hW_loc (hL_cont hρ) (hL_cs hρ_cs)).const_mul Iφ)]
      exact integral_congr_ae (ae_of_all _ fun X ↦ by dsimp only; rw [hL_lin X]; ring)
    rw [hsp] at hW_ψ
    have := hS.ne'; dsimp only [c₀]; field_simp; linarith
  have hc0_L : ∫ X, c₀ * L φ X ∂volume = c₀ * S * Iφ := by
    have hφ1 := (contDiff_infty_iff_deriv.mp hφ).2
    have hit : iteratedDeriv 2 φ = deriv (deriv φ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hi0 : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφ_cs
    have hi2 : Integrable (fun X ↦ ν ^ 2 * S * iteratedDeriv 2 φ X) volume :=
      (hit ▸ (hφ1.continuous_deriv (by simp)).integrable_of_hasCompactSupport hφ_cs.deriv.deriv)
        |>.const_mul (ν ^ 2 * S)
    have hi1 : Integrable (deriv φ) volume :=
      (hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hφ_cs.deriv
    have h12 : ∫ X, (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
        (∫ X, S * φ X ∂volume) - ∫ X, ν ^ 2 * S * iteratedDeriv 2 φ X ∂volume :=
      (integral_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans (integral_sub (hi0.const_mul S) hi2)
    have hL_int : ∫ X, L φ X ∂volume =
        (∫ X, (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume) +
          ∫ X, deriv φ X ∂volume :=
      (integral_congr_ae (ae_of_all _ fun _ ↦ rfl)).trans
        (integral_add ((hi0.const_mul S).sub hi2) hi1)
    rw [integral_const_mul, hL_int, h12, integral_const_mul, integral_const_mul, hit,
      integral_deriv_cs_eq_zero (hφ1.of_le (by simp)) hφ_cs.deriv,
      integral_deriv_cs_eq_zero (hφ.of_le (by simp)) hφ_cs]; ring
  let V : ℝ → ℝ := fun X ↦ W X - c₀
  have hV_loc : LocallyIntegrable V volume := hW_loc.sub (locallyIntegrable_const c₀)
  have hVL_zero : ∫ X, V X * L φ X ∂volume = 0 := by
    rw [show (fun X ↦ V X * L φ X) = fun X ↦ W X * L φ X - c₀ * L φ X from
      funext fun _ ↦ by dsimp [V]; ring,
      integral_sub (hi_m hW_loc (hL_cont hφ) (hL_cs hφ_cs))
        (((hL_cont hφ).integrable_of_hasCompactSupport (hL_cs hφ_cs)).const_mul c₀),
      hW_eq, hc0_L, sub_self]
  have hK_main_c : Continuous (fun X ↦ S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) := by
    have hφ1 := (contDiff_infty_iff_deriv.mp hφ).2
    have hit : iteratedDeriv 2 φ = deriv (deriv φ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (continuous_const.mul hφ.continuous).sub
      (continuous_const.mul (hit ▸ hφ1.continuous_deriv (by simp)))
  have hK_main_cs : HasCompactSupport (fun X ↦ S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) := by
    have hit : iteratedDeriv 2 φ = deriv (deriv φ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hφ_cs.mul_left (f := fun _ ↦ S)).sub
      ((hit ▸ hφ_cs.deriv.deriv).mul_left (f := fun _ ↦ ν ^ 2 * S))
  have hsplit : ∫ X, V X * L φ X ∂volume =
      (∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume) +
        ∫ X, V X * deriv φ X ∂volume := by
    rw [← integral_add (hi_m hV_loc hK_main_c hK_main_cs)
      (hi_m hV_loc (hφ.continuous_deriv (by simp)) hφ_cs.deriv)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [L]; ring)
  have hsgn0 : ∀ X, sgnKappaDerivCoeff 1 (-1) X = 0 := fun X ↦ by
    rw [sgnKappaDerivCoeff_def]; split_ifs with h; · linarith [h.1, h.2]
    · rfl
  have hrhs : ∫ X, (1 - sgnKappaDerivCoeff 1 (-1) X) * V X * deriv φ X ∂volume =
      ∫ X, V X * deriv φ X ∂volume :=
    integral_congr_ae (ae_of_all _ fun X ↦ by simp [hsgn0 X])
  change ∫ X, V X * (S * φ X - ν ^ 2 * S * iteratedDeriv 2 φ X) ∂volume =
    - ∫ X, (1 - sgnKappaDerivCoeff 1 (-1) X) * V X * deriv φ X ∂volume
  linarith

/-- **Continuity Regularity of Weak Solutions at $\kappa = 0$**: every locally integrable
distributional solution of $S U' - \nu^2 S U''' = (U - \mathrm{sgn}(X))''$ admits a unique
continuous representative solving `IsBilinearInhomogODESol ν S`. -/
theorem IsWeakBilinearInhomogODESol.existsUnique_continuous_ae_eq {ν S : ℝ} {U : ℝ → ℝ}
    (hU : IsWeakBilinearInhomogODESol ν S U) (hν : 0 < ν) (hS : 0 < S) :
    ∃! U_cont : ℝ → ℝ, U =ᵐ[volume] U_cont ∧ IsBilinearInhomogODESol ν S U_cont := by
  obtain ⟨c₀, hWeak⟩ := weakBilinear_sub_shift hν hS hU
  obtain ⟨V_cont, ⟨haeV, hV_sol⟩, _⟩ := hWeak.existsUnique_continuous_ae_eq hν hS
  let U_cont : ℝ → ℝ := fun X ↦ bilinearLimitProfile ν S 0 X + c₀ + V_cont X
  have hU_c : Continuous U_cont :=
    ((continuous_bilinearLimitProfile ν S 0).add continuous_const).add hV_sol.1
  have hae : U =ᵐ[volume] U_cont := haeV.mono fun X hX ↦ by dsimp [U_cont]; linarith
  have hSol : IsBilinearInhomogODESol ν S U_cont := ⟨hU_c, fun ψ hψ hcs ↦ by
    have hl : ∫ X, U_cont X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
        ∫ X, U X * (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume :=
      integral_congr_ae (hae.symm.mono fun _ hX ↦ congrArg (· * _) hX)
    have hr : ∫ X, (U_cont X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume =
        ∫ X, (U X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume :=
      integral_congr_ae (hae.symm.mono fun X hX ↦ by dsimp only; rw [hX])
    rw [hl, hr, hU.2 ψ hψ hcs]⟩
  exact ⟨U_cont, ⟨hae, hSol⟩, fun U' ⟨hae', hSol'⟩ ↦
    Measure.eq_of_ae_eq (hae'.symm.trans hae) hSol'.1 hU_c⟩

private lemma homog_ode_classification {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) {V : ℝ → ℝ}
    (hV : IsTravelingWaveDerivSol ν 1 S (-1) V) :
    ∃ cM cP : ℝ, ∀ X : ℝ,
      V X = cM * Real.exp (lambdaMinus ν S * X) + cP * Real.exp (lambdaPlus ν S * X) := by
  have hcd_L := hV.contDiffOn_Iio hν hS
  have hcd_R := hV.contDiffOn_Ioi hν hS
  have hcd : ContDiff ℝ 2 V := contDiff_iff_contDiffAt.mpr fun X ↦ by
    rcases lt_or_ge X 0 with hlt | hge
    · exact hcd_L.contDiffAt (isOpen_Iio.mem_nhds (by linarith : X < -(-1 : ℝ)))
    · exact hcd_R.contDiffAt (isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < X))
  have hode : ∀ X : ℝ, ν ^ 2 * S * deriv (deriv V) X + deriv V X - S * V X = 0 := fun X ↦ by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
    rcases lt_or_ge X 0 with hlt | hge
    · exact hV.ode_Iio hν hS (by linarith : X < -(-1 : ℝ))
    · exact hV.ode_Ioi hν hS (by linarith : (-1 : ℝ) < X)
  have hV1 : ContDiff ℝ 1 (deriv V) := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hcd |>.2.2
  have hdV : ∀ X, HasDerivAt V (deriv V X) X := fun X ↦
    (hcd.differentiable (by simp) X).hasDerivAt
  have hddV : ∀ X, HasDerivAt (deriv V) (deriv (deriv V) X) X := fun X ↦
    (hV1.differentiable one_ne_zero X).hasDerivAt
  have hsum := lambdaPlus_add_lambdaMinus hν hS
  have hmul := lambdaPlus_mul_lambdaMinus hν hS
  have hden : ν ^ 2 * S ≠ 0 := by positivity
  have hν2 : ν ^ 2 ≠ 0 := by positivity
  have hv2 : ∀ X, deriv (deriv V) X =
      (lambdaPlus ν S + lambdaMinus ν S) * deriv V X -
        lambdaPlus ν S * lambdaMinus ν S * V X := fun X ↦ by
    rw [hsum, hmul]; have hX := hode X; field_simp at hX ⊢; linarith
  have hconst_factor : ∀ (r s : ℝ), r + s = lambdaPlus ν S + lambdaMinus ν S →
      r * s = lambdaPlus ν S * lambdaMinus ν S →
      ∀ X : ℝ, Real.exp (-r * X) * (deriv V X - s * V X) = deriv V 0 - s * V 0 :=
    fun r s hrs hprod X ↦ by
      let g : ℝ → ℝ := fun Y ↦ Real.exp (-r * Y) * (deriv V Y - s * V Y)
      have hg_d : ∀ Y : ℝ, HasDerivAt g 0 Y := fun Y ↦ by
        have he := (((hasDerivAt_id' Y).const_mul (-r)).exp).congr_deriv
          (show _ = -r * Real.exp (-r * Y) by ring)
        exact (he.fun_mul ((hddV Y).fun_sub ((hdV Y).const_mul s))).congr_deriv (by
          rw [hv2 Y, ← hrs, ← hprod]; ring)
      have hc := is_const_of_deriv_eq_zero (fun Y ↦ (hg_d Y).differentiableAt)
        (fun Y ↦ (hg_d Y).deriv) X 0
      simpa [g] using hc
  have hP := hconst_factor (lambdaPlus ν S) (lambdaMinus ν S) rfl rfl
  have hM := hconst_factor (lambdaMinus ν S) (lambdaPlus ν S) (add_comm _ _) (mul_comm _ _)
  have hdiff_ne : lambdaPlus ν S - lambdaMinus ν S ≠ 0 :=
    sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne'
  refine ⟨-(deriv V 0 - lambdaPlus ν S * V 0) / (lambdaPlus ν S - lambdaMinus ν S),
    (deriv V 0 - lambdaMinus ν S * V 0) / (lambdaPlus ν S - lambdaMinus ν S), fun X ↦ ?_⟩
  have hP' : deriv V X - lambdaMinus ν S * V X =
      (deriv V 0 - lambdaMinus ν S * V 0) * Real.exp (lambdaPlus ν S * X) := by
    have hm := congrArg (· * Real.exp (lambdaPlus ν S * X)) (hP X)
    rwa [mul_right_comm, ← Real.exp_add, show -lambdaPlus ν S * X + lambdaPlus ν S * X = 0 by ring,
      Real.exp_zero, one_mul] at hm
  have hM' : deriv V X - lambdaPlus ν S * V X =
      (deriv V 0 - lambdaPlus ν S * V 0) * Real.exp (lambdaMinus ν S * X) := by
    have hm := congrArg (· * Real.exp (lambdaMinus ν S * X)) (hM X)
    rwa [mul_right_comm, ← Real.exp_add,
      show -lambdaMinus ν S * X + lambdaMinus ν S * X = 0 by ring, Real.exp_zero, one_mul] at hm
  have hsub : (lambdaPlus ν S - lambdaMinus ν S) * V X =
      (deriv V 0 - lambdaMinus ν S * V 0) * Real.exp (lambdaPlus ν S * X) -
        (deriv V 0 - lambdaPlus ν S * V 0) * Real.exp (lambdaMinus ν S * X) := by linarith
  field_simp; linarith

/-- **Complete 3-Parameter Classification of the $\kappa = 0$ Inhomogeneous ODE** (sharp repair for
`paper.tex` lines 1393–1399): for $\nu > 0$ and $S > 0$, a function $U$ solves
`IsBilinearInhomogODESol ν S U` iff $U = \mathrm{bilinearGeneralSol}\,\nu\,S\,c_0\,c_-\,c_+$ for
some $(c_0, c_-, c_+) \in \mathbb{R}^3$. -/
theorem isBilinearInhomogODESol_iff {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (U : ℝ → ℝ) :
    IsBilinearInhomogODESol ν S U ↔
      ∃ c₀ cM cP : ℝ, U = bilinearGeneralSol ν S c₀ cM cP := by
  refine ⟨fun hU ↦ ?_, fun ⟨c₀, cM, cP, hEq⟩ ↦
    hEq ▸ isBilinearInhomogODESol_bilinearGeneralSol hν hS c₀ cM cP⟩
  obtain ⟨c₀, hWeak⟩ := weakBilinear_sub_shift hν hS ⟨hU.1.locallyIntegrable, hU.2⟩
  have hV_sol : IsTravelingWaveDerivSol ν 1 S (-1)
      (fun X ↦ U X - bilinearLimitProfile ν S 0 X - c₀) :=
    ⟨(hU.1.sub (continuous_bilinearLimitProfile ν S 0)).sub continuous_const, hWeak.2⟩
  obtain ⟨cM, cP, hV_eq⟩ := homog_ode_classification hν hS hV_sol
  exact ⟨c₀, cM, cP, funext fun X ↦ by
    have hX := hV_eq X; simp only [bilinearGeneralSol_apply]; linarith⟩

/-- Unique parameterization of `IsBilinearInhomogODESol ν S` by
$(c_0, c_-, c_+) \in \mathbb{R}^3$. -/
theorem existsUnique_bilinearGeneralSol_of_isBilinearInhomogODESol {ν S : ℝ} (hν : 0 < ν)
    (hS : 0 < S) {U : ℝ → ℝ} (hU : IsBilinearInhomogODESol ν S U) :
    ∃! q : ℝ × ℝ × ℝ, U = bilinearGeneralSol ν S q.1 q.2.1 q.2.2 := by
  obtain ⟨c₀, cM, cP, hEq⟩ := (isBilinearInhomogODESol_iff hν hS U).mp hU
  refine ⟨(c₀, cM, cP), hEq, fun ⟨c₀', cM', cP'⟩ hEq' ↦ ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := bilinearGeneralSol_injective hν hS (hEq'.symm.trans hEq)
  rfl

/-- **Sharp Characterization of `bilinearLimitProfile ν S η` Inside `IsBilinearInhomogODESol`**
(sharp repair for `paper.tex` lines 1393–1399): for $\nu > 0$, $S > 0$, and $\eta > 0$,
`U = bilinearLimitProfile ν S η` iff $U$ solves `IsBilinearInhomogODESol ν S U`, vanishes at $0$,
is bounded on $(-\infty, 0]$, and has left-hand interface derivative $\eta$ at $0$. -/
theorem isBilinearInhomogODESol_eq_bilinearLimitProfile_iff {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S)
    (hη : 0 < η) (U : ℝ → ℝ) :
    U = bilinearLimitProfile ν S η ↔
      IsBilinearInhomogODESol ν S U ∧ U 0 = 0 ∧
        BddBelow (U '' Set.Iic 0) ∧ BddAbove (U '' Set.Iic 0) ∧
        HasDerivWithinAt U η (Set.Iic 0) 0 := by
  have hlp_pos := lambdaPlus_pos hν hS
  have hlp_ne := hlp_pos.ne'
  refine ⟨fun hEq ↦ ?_, fun ⟨hSol, hU0, hBddL, hBddU, hdL⟩ ↦ ?_⟩
  · subst hEq
    refine ⟨bilinearLimitProfile_eq_bilinearGeneralSol ν S η ▸
        isBilinearInhomogODESol_bilinearGeneralSol hν hS _ _ _,
      bilinearLimitProfile_zero ν S η,
      ⟨-η / lambdaPlus ν S, ?_⟩, ⟨0, ?_⟩, ?_⟩
    · rintro _ ⟨X, hX : X ≤ 0, rfl⟩
      rw [bilinearLimitProfile_of_le_zero hX]
      have he : 0 < Real.exp (lambdaPlus ν S * X) := Real.exp_pos _
      have hq : 0 < η / lambdaPlus ν S := div_pos hη hlp_pos
      linarith [mul_pos hq he,
        show η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) =
          -η / lambdaPlus ν S + η / lambdaPlus ν S * Real.exp (lambdaPlus ν S * X) by ring]
    · rintro _ ⟨X, hX : X ≤ 0, rfl⟩
      exact (strictMono_bilinearLimitProfile hν hS hη).monotone hX |>.trans_eq
        (bilinearLimitProfile_zero ν S η)
    · have hhd : HasDerivAt (fun X ↦ η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1))
          η 0 :=
        ((((hasDerivAt_id' (0 : ℝ)).const_mul (lambdaPlus ν S)).exp.sub_const 1).const_mul
          (η / lambdaPlus ν S)).congr_deriv (by simp; field_simp)
      exact hhd.hasDerivWithinAt.congr (fun X hX ↦ bilinearLimitProfile_of_le_zero hX) (by simp)
  · obtain ⟨c₀, cM, cP, hEq⟩ := (isBilinearInhomogODESol_iff hν hS U).mp hSol
    have hcM : cM = 0 := by
      obtain ⟨bL, hbL⟩ := hBddL; obtain ⟨bU, hbU⟩ := hBddU
      have hexp0 : Tendsto (fun X : ℝ ↦ Real.exp (-lambdaMinus ν S * X)) atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atBot (neg_pos.mpr (lambdaMinus_lt_zero hν hS)) tendsto_id)
      have hmid : Tendsto (fun X : ℝ ↦ U X * Real.exp (-lambdaMinus ν S * X)) atBot (nhds cM) := by
        have ht : Tendsto (fun X : ℝ ↦ c₀ * Real.exp (-lambdaMinus ν S * X) + cM +
            cP * Real.exp ((lambdaPlus ν S - lambdaMinus ν S) * X)) atBot (nhds cM) := by
          simpa using ((hexp0.const_mul c₀).add (tendsto_const_nhds (x := cM))).add
            ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot
              (sub_pos.mpr (lambdaMinus_lt_lambdaPlus hν hS)) tendsto_id)).const_mul cP)
        refine ht.congr' ?_
        filter_upwards [eventually_le_atBot (0 : ℝ)] with X hX
        rw [hEq, bilinearGeneralSol_apply, bilinearLimitProfile_of_le_zero hX, zero_div, zero_mul,
          zero_add, add_mul, add_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add,
          show lambdaMinus ν S * X + -lambdaMinus ν S * X = 0 by ring, Real.exp_zero, mul_one,
          show lambdaPlus ν S * X + -lambdaMinus ν S * X =
            (lambdaPlus ν S - lambdaMinus ν S) * X by ring]
      have hsqz : Tendsto (fun X : ℝ ↦ U X * Real.exp (-lambdaMinus ν S * X)) atBot (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by rw [← mul_zero bL]; exact hexp0.const_mul bL)
          (by rw [← mul_zero bU]; exact hexp0.const_mul bU)
          (by
            filter_upwards [eventually_le_atBot (0 : ℝ)] with X hX
            exact mul_le_mul_of_nonneg_right (hbL ⟨X, hX, rfl⟩)
              (Real.exp_pos (-lambdaMinus ν S * X)).le)
          (by
            filter_upwards [eventually_le_atBot (0 : ℝ)] with X hX
            exact mul_le_mul_of_nonneg_right (hbU ⟨X, hX, rfl⟩)
              (Real.exp_pos (-lambdaMinus ν S * X)).le)
      exact tendsto_nhds_unique hmid hsqz
    subst hcM
    have hc0_eq : c₀ = -cP := by
      have h0 := congrFun hEq 0
      rw [hU0, bilinearGeneralSol_apply, bilinearLimitProfile_zero] at h0
      simp only [zero_add, mul_zero, Real.exp_zero, mul_one] at h0
      linarith
    subst hc0_eq
    have hd_cP : HasDerivWithinAt U (cP * lambdaPlus ν S) (Set.Iic 0) 0 := by
      have hhd : HasDerivAt (fun X ↦ -cP + cP * Real.exp (lambdaPlus ν S * X))
          (cP * lambdaPlus ν S) 0 :=
        ((hasDerivAt_const (0 : ℝ) (-cP)).add
          (((hasDerivAt_id' (0 : ℝ)).const_mul (lambdaPlus ν S)).exp.const_mul cP)).congr_deriv
          (by simp)
      refine hhd.hasDerivWithinAt.congr (fun X (hX : X ≤ 0) ↦ ?_) (by simp [hU0])
      rw [hEq, bilinearGeneralSol_apply, bilinearLimitProfile_of_le_zero hX]; ring
    have hη_eq : η = cP * lambdaPlus ν S :=
      (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ hdL hd_cP
    have hcP_eq : cP = η / lambdaPlus ν S := by rw [hη_eq, mul_div_cancel_right₀ _ hlp_ne]
    rw [hEq, hcP_eq, bilinearLimitProfile_eq_bilinearGeneralSol, neg_div]

/-! ### 4. Concrete Intended-Domain Witnesses and `README.md#formalization-notes` Counterexamples -/

/-- **Concrete Intended-Domain Joint Non-Vacuity Witness**: at $(\nu, \kappa, S, \eta) =
(2/5, 1/2, 1, 1)$ and $(\Xi, \sigma) = (1, 0)$, all main-theorem hypotheses and solution classes
are jointly inhabited by genuine non-degenerate wave profiles. -/
theorem concrete_viscous_and_sharp_witness :
    (0 : ℝ) ∈ Set.Ioc (sigmaLowerBound (2 / 5) (1 / 2) 1 1)
        (sigmaUpperBound (2 / 5) (1 / 2) 1 1) ∧
      IsViscousDiffusionSol (2 / 5) (trilinPhiPrime (1 / 2))
        (travelingWave 1 (travelingWaveProfile (2 / 5) (1 / 2) 1 1 0)) ∧
      Tendsto (travelingWaveProfile (2 / 5) (1 / 2) 1 1 0) atBot atBot ∧
      IsViscousDiffusionSol (2 / 5) (trilinPhiPrime (1 / 2))
        (travelingWave 1 (relevantWaveProfile (2 / 5) (1 / 2) 1 1)) ∧
      Tendsto (relevantWaveProfile (2 / 5) (1 / 2) 1 1) atBot
        (nhds (-(1 / 2 : ℝ) - 1 / lambdaPlus (2 / 5) 1)) ∧
      IsHystereticSharpInterfaceSol (1 / 2) (fun t ↦ -t)
        (travelingWave 1 (vanishingViscosityLimitProfile (1 / 2) 1 1)) ∧
      IsViscousDiffusionSol 0 (trilinPhiPrime (1 / 2))
        (travelingWave 1 (vanishingViscosityLimitProfile (1 / 2) 1 1)) ∧
      IsViscousDiffusionSol (2 / 5) (trilinPhiPrime 0)
        (travelingWave 1 (bilinearLimitProfile (2 / 5) 1 1)) := by
  have hν : (0 : ℝ) < 2 / 5 := by norm_num
  have hκ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hκ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hσ0 : (0 : ℝ) ∈ Set.Ioc (sigmaLowerBound (2 / 5) (1 / 2) 1 1)
      (sigmaUpperBound (2 / 5) (1 / 2) 1 1) :=
    ⟨sigmaLowerBound_lt_zero hν hκ₀ hκ₁ h1 1, (zero_lt_sigmaUpperBound hν hκ₀ hκ₁ h1 1).le⟩
  refine ⟨hσ0,
    isViscousDiffusionSol_travelingWaveProfile hν hκ₀ hκ₁ h1 h1 ⟨hσ0.1.le, hσ0.2⟩,
    tendsto_travelingWaveProfile_atBot_atBot hν hκ₀ hκ₁ h1 h1 hσ0,
    isViscousDiffusionSol_relevantWaveProfile hν hκ₀ hκ₁ h1 h1,
    tendsto_relevantWaveProfile_atBot hν hκ₀ hκ₁ h1 h1,
    ?_, ?_, isViscousDiffusionSol_bilinearLimitProfile hν h1 h1⟩
  · simpa using isHystereticSharpInterfaceSol_vanishingViscosityLimit hκ₀ hκ₁ h1 h1
  · exact isViscousDiffusionSol_zero_vanishingViscosityLimit hκ₀ hκ₁ h1 h1

/-- Explicit continuous, strictly increasing $\kappa = 0$ profile with $U(0) = 0$ solving the
linear and nonlinear $\kappa = 0$ traveling-wave ODEs at $(\nu, S) = (1, 1)$ while growing as
$X \to -\infty$ (`README.md#formalization-notes` Item 1, `paper.tex` lines 1393–1399). -/
noncomputable def bilinearCounterexampleProfile (X : ℝ) : ℝ :=
  bilinearLimitProfile 1 1 1 X + (1 - Real.exp (lambdaMinus 1 1 * X)) / (-lambdaMinus 1 1)

theorem bilinearCounterexampleProfile_def (X : ℝ) :
    bilinearCounterexampleProfile X =
      bilinearLimitProfile 1 1 1 X +
        (1 - Real.exp (lambdaMinus 1 1 * X)) / (-lambdaMinus 1 1) := by rfl

/-- **Source-Errata Counterexample 1 (`README.md#formalization-notes` Item 1, `paper.tex` lines
1393–1399)**: at
$(\nu, S) = (1, 1)$, `bilinearCounterexampleProfile` is continuous, strictly increasing, vanishes
at $0$, satisfies $\mathrm{sgn}(U(X)) = \mathrm{sgn}(X)$ everywhere, and solves both
`IsBilinearInhomogODESol 1 1` and the nonlinear $\kappa = 0$ distributional ODE
$S U' - \nu^2 S U''' = (\Phi'_0(U))''$, yet is not in `Set.range (bilinearLimitProfile 1 1)`. -/
theorem bilinearInhomogODE_counterexample :
    Continuous bilinearCounterexampleProfile ∧
      StrictMono bilinearCounterexampleProfile ∧
      bilinearCounterexampleProfile 0 = 0 ∧
      (∀ X, Real.sign (bilinearCounterexampleProfile X) = Real.sign X) ∧
      IsBilinearInhomogODESol 1 1 bilinearCounterexampleProfile ∧
      (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∫ X, bilinearCounterexampleProfile X * (-deriv ψ X + iteratedDeriv 3 ψ X) ∂volume =
          ∫ X, trilinPhiPrime 0 (bilinearCounterexampleProfile X) *
            iteratedDeriv 2 ψ X ∂volume) ∧
      bilinearCounterexampleProfile ∉ Set.range (bilinearLimitProfile 1 1) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hlm : lambdaMinus 1 1 < 0 := lambdaMinus_lt_zero h1 h1
  have hlp : 0 < lambdaPlus 1 1 := lambdaPlus_pos h1 h1
  have hrep : bilinearCounterexampleProfile =
      bilinearGeneralSol 1 1 (-1 / lambdaPlus 1 1 + 1 / (-lambdaMinus 1 1))
        (1 / lambdaMinus 1 1) (1 / lambdaPlus 1 1) := by
    ext X
    rw [bilinearCounterexampleProfile_def, bilinearLimitProfile_eq_bilinearGeneralSol,
      bilinearGeneralSol_apply, bilinearGeneralSol_apply]
    have := hlm.ne; have := hlp.ne'; field_simp; ring
  have hSol : IsBilinearInhomogODESol 1 1 bilinearCounterexampleProfile :=
    hrep ▸ isBilinearInhomogODESol_bilinearGeneralSol h1 h1 _ _ _
  have h0 : bilinearCounterexampleProfile 0 = 0 := by simp [bilinearCounterexampleProfile_def]
  have hsm_add : StrictMono (fun X ↦ (1 - Real.exp (lambdaMinus 1 1 * X)) / (-lambdaMinus 1 1)) :=
    strictMono_of_deriv_pos fun X ↦ by
      have hhd : HasDerivAt (fun Y ↦ (1 - Real.exp (lambdaMinus 1 1 * Y)) / (-lambdaMinus 1 1))
          (Real.exp (lambdaMinus 1 1 * X)) X :=
        (((hasDerivAt_const X (1 : ℝ)).sub
          (((hasDerivAt_id' X).const_mul (lambdaMinus 1 1)).exp)).div_const
          (-lambdaMinus 1 1)).congr_deriv (by have := hlm.ne; field_simp; ring)
      rw [hhd.deriv]; exact Real.exp_pos _
  have hsm : StrictMono bilinearCounterexampleProfile :=
    (strictMono_bilinearLimitProfile h1 h1 h1).add hsm_add
  have hsgn : ∀ X, Real.sign (bilinearCounterexampleProfile X) = Real.sign X := fun X ↦ by
    rcases lt_trichotomy X 0 with hlt | rfl | hgt
    · rw [Real.sign_of_neg ((hsm hlt).trans_eq h0), Real.sign_of_neg hlt]
    · simp [h0]
    · rw [Real.sign_of_pos (h0.symm.trans_lt (hsm hgt)), Real.sign_of_pos hgt]
  refine ⟨hSol.1, hsm, h0, hsgn, hSol, fun ψ hψ hcs ↦ ?_, ?_⟩
  · have hlin := hSol.2 ψ hψ hcs
    simp only [one_mul, sq, neg_one_mul] at hlin
    exact hlin.trans (integral_congr_ae (ae_of_all _ fun X ↦ by
      dsimp only; rw [trilinPhiPrime_zero_left, hsgn X]))
  · rintro ⟨η, hη_eq⟩
    rw [hrep, bilinearLimitProfile_eq_bilinearGeneralSol] at hη_eq
    have hcM := (bilinearGeneralSol_injective h1 h1 hη_eq.symm).2.1
    exact absurd hcM (div_ne_zero one_ne_zero hlm.ne)

/-- **Source-Errata Counterexample 2 (`README.md#formalization-notes` Item 2, `paper.tex` lines
1331–1332 `\label{X9}`
and lines 1382–1387)**: at $(\nu, \kappa, S, \eta) = (1, 1/2, 1, 1)$,
(1) replacing $D_+$ by $D_-$ in the second fraction of `\label{X9}` makes the right-hand side
strictly less than $2$, whereas the repaired $D_+$ expression equals $2$; and
(2) at $X = -2 < -\Xi$, the printed display $-\kappa + \int_{-2}^{-\Xi} V(Y)\,\mathrm{d}Y$ is
strictly greater than $-\kappa$, whereas `relevantWaveProfile 1 (1/2) 1 1 (-2)` equals the repaired
formula $-\kappa + \int_{-\Xi}^{-2} V(Y)\,\mathrm{d}Y < -\kappa$. -/
theorem thmConv2_proof_display_counterexample :
    let ν : ℝ := 1; let κ : ℝ := 1 / 2; let S : ℝ := 1; let η : ℝ := 1
    let Ξ := relevantXi ν κ S η
    coeffDMinus ν κ S η / (κ * muMinus ν κ S) * (Real.exp (2 * muMinus ν κ S * Ξ) - 1) +
        coeffDPlus ν κ S η / (κ * muPlus ν κ S) * (Real.exp (2 * muPlus ν κ S * Ξ) - 1) = 2 ∧
      coeffDMinus ν κ S η / (κ * muMinus ν κ S) * (Real.exp (2 * muMinus ν κ S * Ξ) - 1) +
        coeffDMinus ν κ S η / (κ * muPlus ν κ S) * (Real.exp (2 * muPlus ν κ S * Ξ) - 1) < 2 ∧
      relevantWaveProfile ν κ S η (-2) =
        -κ + ∫ Y in (-Ξ)..(-2), relevantWaveDeriv ν κ S η Y ∧
      relevantWaveProfile ν κ S η (-2) < -κ ∧
      -κ < -κ + ∫ Y in (-2 : ℝ)..(-Ξ), relevantWaveDeriv ν κ S η Y := by
  dsimp only
  set ν : ℝ := 1; set κ : ℝ := 1 / 2; set S : ℝ := 1; set η : ℝ := 1
  have hν : 0 < ν := by norm_num [ν]
  have hκ₀ : 0 < κ := by norm_num [κ]
  have hκ₁ : κ < 1 := by norm_num [κ]
  have hS : 0 < S := by norm_num [S]
  have hη : 0 < η := by norm_num [η]
  set Ξ := relevantXi ν κ S η
  have hΞ : 0 < Ξ := relevantXi_pos hν hκ₀ hκ₁ hS hη
  have hΞ_ub : Ξ ≤ 1 / 2 := (relevantXi_le_div hν hκ₀ hκ₁ hS hη).trans_eq (by norm_num [κ, η])
  have hEqn := interfaceIntegralFun_relevantXi hν hκ₀ hκ₁ hS hη
  rw [interfaceIntegralFun_eq_exp hν hκ₀.ne' hS] at hEqn
  have hmm_ne := muMinus_ne_zero hν hκ₀.ne' hS
  have hmp_pos := muPlus_pos hν hκ₀.ne' hS
  have hmp_ne := hmp_pos.ne'
  have hκ_ne := hκ₀.ne'
  have hrep : coeffDMinus ν κ S η / (κ * muMinus ν κ S) *
        (Real.exp (2 * muMinus ν κ S * Ξ) - 1) +
      coeffDPlus ν κ S η / (κ * muPlus ν κ S) *
        (Real.exp (2 * muPlus ν κ S * Ξ) - 1) = 2 := by
    apply mul_right_cancel₀ hκ_ne
    have hrew : (coeffDMinus ν κ S η / (κ * muMinus ν κ S) *
          (Real.exp (2 * muMinus ν κ S * Ξ) - 1) +
        coeffDPlus ν κ S η / (κ * muPlus ν κ S) *
          (Real.exp (2 * muPlus ν κ S * Ξ) - 1)) * κ =
      coeffDMinus ν κ S η * ((Real.exp (2 * muMinus ν κ S * Ξ) - 1) / muMinus ν κ S) +
        coeffDPlus ν κ S η * ((Real.exp (2 * muPlus ν κ S * Ξ) - 1) / muPlus ν κ S) := by
      field_simp
    rw [hrew, hEqn, mul_comm]
  have hDm_lt_Dp : coeffDMinus ν κ S η < coeffDPlus ν κ S η :=
    (coeffDMinus_lt_zero hν hκ₀ hκ₁ hS hη).trans (coeffDPlus_pos hν hκ₀ hκ₁ hS hη)
  have hexp_pos : 0 < Real.exp (2 * muPlus ν κ S * Ξ) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hterm_lt : coeffDMinus ν κ S η / (κ * muPlus ν κ S) *
        (Real.exp (2 * muPlus ν κ S * Ξ) - 1) <
      coeffDPlus ν κ S η / (κ * muPlus ν κ S) * (Real.exp (2 * muPlus ν κ S * Ξ) - 1) :=
    mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right (mul_pos hκ₀ hmp_pos)).mpr hDm_lt_Dp)
      hexp_pos
  have hU_eq : relevantWaveProfile ν κ S η (-2) =
      -κ + ∫ Y in (-Ξ)..(-2), relevantWaveDeriv ν κ S η Y := by
    rw [relevantWaveProfile_def, travelingWaveProfile_def, waveProfileOfDeriv_apply,
      ← relevantWaveDeriv_def]
  have hVc : Continuous (relevantWaveDeriv ν κ S η) :=
    (isTravelingWaveDerivSol_relevantWaveDeriv hν hκ₀ hκ₁ hS hη).1
  have hVp : ∀ Y, 0 < relevantWaveDeriv ν κ S η Y :=
    relevantWaveDeriv_def ν κ S η ▸
      travelingWaveDeriv_pos hν hκ₀ hκ₁ hS hΞ (relevantSigma_mem_Icc hν hκ₀ hκ₁ hS)
  have hlt_Ξ : (-2 : ℝ) < -Ξ := by linarith
  have hU_lt : relevantWaveProfile ν κ S η (-2) < -κ := by
    rw [relevantWaveProfile_def, travelingWaveProfile_def, ← relevantWaveDeriv_def]
    exact waveProfileOfDeriv_lt_neg_kappa hVc hVp hlt_Ξ
  have hflip : ∫ Y in (-2 : ℝ)..(-Ξ), relevantWaveDeriv ν κ S η Y =
      - ∫ Y in (-Ξ)..(-2), relevantWaveDeriv ν κ S η Y := intervalIntegral.integral_symm (-Ξ) (-2)
  exact ⟨hrep, by linarith, hU_eq, hU_lt, by linarith⟩

end Papers.arxiv_2311_11573
