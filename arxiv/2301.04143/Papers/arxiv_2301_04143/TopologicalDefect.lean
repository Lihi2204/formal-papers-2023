module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. Arvanitakis, "Topological defects
   as lagrangian correspondences", arXiv:2301.04143 (v1), https://arxiv.org/abs/2301.04143v1, DOI:
   https://doi.org/10.1103/PhysRevD.107.066016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04143.WuYangPrescription
public import PaperLib.Geometry.Symplectic.LagrangianNeighborhood
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Symplectic.Manifold.TwistedProd
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Topological Hamiltonian Defects and the Folding Trick

Formalizes Section 4 (`arXivV3.tex:164-216`) and the time-dependent remark in Section 5
(`arXivV3.tex:274`) of `arXiv:2301.04143v1` (`arXivV3.tex`),
under standard Lean axioms.

## Formalization Notes

* `arXivV3.tex:212` (`eq. (18)`) prints `\delta S = \Gamma_{12}^\star (h_1 - h_2)|_{\tau=0}`
  whereas evaluating `- ∫_0^∞ d/dτ Γ_{12}^*(h_2 - h_1)` at `τ = 0` yields `h₂ - h₁`.
* `arXivV3.tex:274` prints `h_2 = h_1 + \partial S^D_{12}/\partial t_{12}` whereas
  `dS/dt₁₂ = ∂S^D₁₂/∂t₁₂ + h₂ - h₁ = 0` holds iff `h₂ = h₁ - ∂S^D₁₂/∂t₁₂`.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2301_04143

open SmoothTwoForm.IsSymplectic (exists_adapted_symplecticPotential_neg)
open TauCeti TauCeti.Manifold

private lemma singleton_vec_eq_const {α : Type*} (v : α) : (fun _ : Fin 1 ↦ v) = ![v] :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl

private lemma curveVelocity_openLift_eq {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {U : Opens M} {σ : ℝ → M} {σU : ℝ → U} {t₀ : ℝ}
    (hev : (Subtype.val : U → M) ∘ σU =ᶠ[𝓝 t₀] σ) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I σU t₀) :
    (curveVelocity I σU t₀ : E) = curveVelocity I σ t₀ := by
  have h1 := Filter.EventuallyEq.curveVelocity_eq (I := I) hev.symm
  have h2 := curveVelocityWithin_map (s := Set.univ)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    uniqueDiffWithinAt_univ hmd.mdifferentiableWithinAt
  simp only [curveVelocityWithin_univ, mfderiv_subtype_val] at h2
  exact (h1.trans (h2.trans (tangentSpaceOpenEquiv_apply _ _))).symm

private lemma smoothForm_one_apply_congr {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (Θ : SmoothForm I M ℝ 1) {p q : M} (hpq : p = q) (v : TangentSpace I p)
    (w : TangentSpace I q) (hvw : (v : E) = (w : E)) : Θ.1 p ![v] = Θ.1 q (fun _ ↦ w) := by
  cases hpq; have h' : v = w := hvw; rw [h', singleton_vec_eq_const]

/-! ### 1. Segmented Action, Folding Trick, and Wu–Yang Gluing -/

/-- **Folded curve (`eq:foldedcurve`)**: `Γ₁₂ t₁₂ τ = (γ₁ (t₁₂ - τ), γ₂ (t₁₂ + τ))`. -/
@[expose] def foldedCurve {M₁ M₂ : Type*} (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (t₁₂ τ : ℝ) : M₁ × M₂ :=
  (γ₁ (t₁₂ - τ), γ₂ (t₁₂ + τ))

/-- Unapplied defining equation for `foldedCurve`. -/
theorem foldedCurve_def {M₁ M₂ : Type*} (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (t₁₂ : ℝ) :
    foldedCurve γ₁ γ₂ t₁₂ = fun τ ↦ (γ₁ (t₁₂ - τ), γ₂ (t₁₂ + τ)) := (rfl)

/-- Evaluation of `foldedCurve` at `τ`. -/
@[simp] theorem foldedCurve_apply {M₁ M₂ : Type*} (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (t₁₂ τ : ℝ) :
    foldedCurve γ₁ γ₂ t₁₂ τ = (γ₁ (t₁₂ - τ), γ₂ (t₁₂ + τ)) := (rfl)

/-- **Folded Hamiltonian (`arXiv:2301.04143` Sec. 4)**: `H₁₂ (p₁, p₂) = h₁ p₁ + h₂ p₂`. -/
def foldedHamiltonian {M₁ M₂ : Type*} (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) (p : M₁ × M₂) : ℝ :=
  h₁ p.1 + h₂ p.2

/-- Unapplied defining equation for `foldedHamiltonian`. -/
theorem foldedHamiltonian_def {M₁ M₂ : Type*} (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) :
    foldedHamiltonian h₁ h₂ = fun p ↦ h₁ p.1 + h₂ p.2 := (rfl)

/-- Evaluation of `foldedHamiltonian` at `p : M₁ × M₂`. -/
@[simp] theorem foldedHamiltonian_apply {M₁ M₂ : Type*} (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (p : M₁ × M₂) : foldedHamiltonian h₁ h₂ p = h₁ p.1 + h₂ p.2 := (rfl)

section OneManifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Improper worldline action on `(-∞, b]`. -/
def improperActionIic (θ : SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M) (b : ℝ) : ℝ :=
  ∫ t in Iic b, worldlineIntegrand θ h γ t

/-- Defining equation for `improperActionIic`. -/
theorem improperActionIic_def (θ : SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M) (b : ℝ) :
    improperActionIic θ h γ b = ∫ t in Iic b, worldlineIntegrand θ h γ t := (rfl)

/-- Improper worldline action on `[a, +∞)`. -/
def improperActionIci (θ : SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M) (a : ℝ) : ℝ :=
  ∫ t in Ici a, worldlineIntegrand θ h γ t

/-- Defining equation for `improperActionIci`. -/
theorem improperActionIci_def (θ : SmoothForm I M ℝ 1) (h : M → ℝ) (γ : ℝ → M) (a : ℝ) :
    improperActionIci θ h γ a = ∫ t in Ici a, worldlineIntegrand θ h γ t := (rfl)

/-- **Eliminating `S^D₁₂` at `τ = 0` (`arXivV3.tex:191`)**: if `Θ_α - Θ_L = d g_Lα` on
`U_L ⊓ U_α`, adding `g_Lα (Γ 0)` transfers `g_Lα` into `g_αβ + g_Lα` for `Θ_L`. -/
theorem openWuYangTwoPatchAction_elim_defect_at_zero {U_L U_α U_β : Opens M}
    (Θ_L : SmoothForm I U_L ℝ 1) (Θ_α : SmoothForm I U_α ℝ 1) (Θ_β : SmoothForm I U_β ℝ 1)
    {g_Lα g_αβ H : M → ℝ} {Γ : ℝ → M} {τ' T : ℝ} (hΓ : ContMDiff 𝓘(ℝ, ℝ) I 1 Γ)
    (hH : Continuous H) (hg : ContMDiff I 𝓘(ℝ) 1 (fun x : ↥(U_L ⊓ U_α) ↦ g_Lα x.1))
    (hsub : Γ '' uIcc 0 τ' ⊆ (U_L ⊓ U_α : Opens M)) (h_gauge : ∀ x : ↥(U_L ⊓ U_α),
      (SmoothForm.mpullback (Opens.inclusion inf_le_right) (contMDiff_inclusion inf_le_right)
        Θ_α).1 x - (SmoothForm.mpullback (Opens.inclusion inf_le_left)
        (contMDiff_inclusion inf_le_left) Θ_L).1 x =
        mextDeriv (RoughForm.ofFunction I fun y : ↥(U_L ⊓ U_α) ↦ g_Lα y.1) x) :
    g_Lα (Γ 0) + openWuYangTwoPatchAction Θ_α Θ_β g_αβ H Γ 0 τ' T =
      openWuYangTwoPatchAction Θ_L Θ_β (fun p ↦ g_αβ p + g_Lα p) H Γ 0 τ' T := by
  have := openWorldlineAction_sub_eq_of_gauge Θ_L Θ_α hΓ hH hg hsub h_gauge
  rw [openWuYangTwoPatchAction_def, openWuYangTwoPatchAction_def]; linarith
end OneManifold

section TwoManifolds
variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

private lemma curveVelocity_prodMk_comp {g₁ g₂ : ℝ → ℝ} {a₁ a₂ : ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {t : ℝ} (hg₁ : HasDerivAt g₁ a₁ t) (hg₂ : HasDerivAt g₂ a₂ t)
    (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (g₁ t))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (g₂ t)) :
    curveVelocity (I₁.prod I₂) (fun r ↦ (γ₁ (g₁ r), γ₂ (g₂ r))) t =
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (γ₁ (g₁ t), γ₂ (g₂ t))).symm
        (a₁ • curveVelocity I₁ γ₁ (g₁ t), a₂ • curveVelocity I₂ γ₂ (g₂ t)) := by
  have hp := (hγ₁.comp t hg₁.differentiableAt.mdifferentiableAt).prodMk
    (hγ₂.comp t hg₂.differentiableAt.mdifferentiableAt)
  apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) _).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_apply]
  refine Prod.ext ?_ ?_
  · have h1 := curveVelocityWithin_map (f := Prod.fst) mdifferentiableAt_fst
      uniqueDiffWithinAt_univ hp.mdifferentiableWithinAt
    simp only [curveVelocityWithin_univ, mfderiv_fst] at h1
    change curveVelocity I₁ (γ₁ ∘ g₁) t = _ at h1; rw [curveVelocity_comp hg₁ hγ₁] at h1
    exact h1.symm
  · have h2 := curveVelocityWithin_map (f := Prod.snd) mdifferentiableAt_snd
      uniqueDiffWithinAt_univ hp.mdifferentiableWithinAt
    simp only [curveVelocityWithin_univ, mfderiv_snd] at h2
    change curveVelocity I₂ (γ₂ ∘ g₂) t = _ at h2; rw [curveVelocity_comp hg₂ hγ₂] at h2
    exact h2.symm

/-- Velocity of `τ ↦ foldedCurve γ₁ γ₂ t₁₂ τ` under `tangentSpaceProdEquiv`. -/
theorem curveVelocity_foldedCurve_snd {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₁₂ τ : ℝ}
    (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₁₂ - τ))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₁₂ + τ)) :
    curveVelocity (I₁.prod I₂) (foldedCurve γ₁ γ₂ t₁₂) τ =
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (foldedCurve γ₁ γ₂ t₁₂ τ)).symm
        (-curveVelocity I₁ γ₁ (t₁₂ - τ), curveVelocity I₂ γ₂ (t₁₂ + τ)) := by
  have h := curveVelocity_prodMk_comp (g₁ := fun r ↦ t₁₂ - r) (g₂ := fun r ↦ t₁₂ + r)
    (((hasDerivAt_const τ t₁₂).fun_sub (hasDerivAt_id' τ)).congr_deriv (zero_sub 1))
    (((hasDerivAt_const τ t₁₂).fun_add (hasDerivAt_id' τ)).congr_deriv (zero_add 1)) hγ₁ hγ₂
  rw [neg_one_smul, one_smul] at h; exact h

/-- Velocity of `s ↦ foldedCurve γ₁ γ₂ s τ` at `s = t₁₂` under `tangentSpaceProdEquiv`. -/
theorem curveVelocity_foldedCurve_fst {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₁₂ τ : ℝ}
    (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₁₂ - τ))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₁₂ + τ)) :
    curveVelocity (I₁.prod I₂) (fun s ↦ foldedCurve γ₁ γ₂ s τ) t₁₂ =
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (foldedCurve γ₁ γ₂ t₁₂ τ)).symm
        (curveVelocity I₁ γ₁ (t₁₂ - τ), curveVelocity I₂ γ₂ (t₁₂ + τ)) := by
  have h := curveVelocity_prodMk_comp (g₁ := fun s ↦ s - τ) (g₂ := fun s ↦ s + τ)
    ((hasDerivAt_id' t₁₂).sub_const τ) ((hasDerivAt_id' t₁₂).add_const τ) hγ₁ hγ₂
  rw [one_smul, one_smul] at h; exact h

section Smooth
variable [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂]

/-- **Twisted symplectic potential (`eq:oncefoldedaction`)**: `Θ₁₂ = pr₂^* θ₂ - pr₁^* θ₁`. -/
def twistedPotential (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) :
    SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1 :=
  SmoothForm.mpullback Prod.snd contMDiff_snd θ₂ - SmoothForm.mpullback Prod.fst contMDiff_fst θ₁

/-- Defining equation for `twistedPotential`. -/
theorem twistedPotential_def (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) :
    twistedPotential θ₁ θ₂ = SmoothForm.mpullback Prod.snd contMDiff_snd θ₂ -
      SmoothForm.mpullback Prod.fst contMDiff_fst θ₁ := (rfl)

/-- Evaluation of `twistedPotential θ₁ θ₂` at `p : M₁ × M₂`. -/
@[simp] theorem twistedPotential_apply (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (p : M₁ × M₂) (v : Fin 1 → TangentSpace (I₁.prod I₂) p) :
    (twistedPotential θ₁ θ₂).1 p v = θ₂.1 p.2 (fun i ↦ (tangentSpaceProdEquiv p (v i)).2) -
      θ₁.1 p.1 (fun i ↦ (tangentSpaceProdEquiv p (v i)).1) := by
  simp only [tangentSpaceProdEquiv_apply, twistedPotential_def, sub_eq_add_neg,
    SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm, Pi.add_apply, Pi.neg_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    SmoothForm.mpullback_apply, mfderiv_fst, mfderiv_snd]; rfl

/-- Exterior derivative of `twistedPotential θ₁ θ₂` equals `pr₂^* ω₂ - pr₁^* ω₁`. -/
theorem mextDerivₗ_twistedPotential {θ₁ : SmoothForm I₁ M₁ ℝ 1} {θ₂ : SmoothForm I₂ M₂ ℝ 1}
    {ω₁ : SmoothTwoForm I₁ M₁} {ω₂ : SmoothTwoForm I₂ M₂} (h₁ : mextDerivₗ I₁ 1 θ₁ = ω₁)
    (h₂ : mextDerivₗ I₂ 1 θ₂ = ω₂) : mextDerivₗ (I₁.prod I₂) 1 (twistedPotential θ₁ θ₂) =
      SmoothForm.mpullback Prod.snd contMDiff_snd ω₂ -
        SmoothForm.mpullback Prod.fst contMDiff_fst ω₁ := by
  rw [twistedPotential_def, map_sub, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mextDerivₗ_mpullback, h₁, h₂]

/-- `d (twistedPotential θ₁ θ₂) = -(ω₁.twistedProd ω₂)` when `d θ₁ = ω₁` and `d θ₂ = ω₂`. -/
theorem mextDerivₗ_twistedPotential_eq_neg_twistedProd {θ₁ : SmoothForm I₁ M₁ ℝ 1}
    {θ₂ : SmoothForm I₂ M₂ ℝ 1} {ω₁ : SmoothTwoForm I₁ M₁} {ω₂ : SmoothTwoForm I₂ M₂}
    (h₁ : mextDerivₗ I₁ 1 θ₁ = ω₁) (h₂ : mextDerivₗ I₂ 1 θ₂ = ω₂) :
    mextDerivₗ (I₁.prod I₂) 1 (twistedPotential θ₁ θ₂) = -(ω₁.twistedProd ω₂) := by
  rw [mextDerivₗ_twistedPotential h₁ h₂, SmoothTwoForm.twistedProd_def, neg_sub]

/-- **Segmented defect action (`arXivV3.tex:165-168`)**. -/
def improperDefectAction (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) (h₁ : M₁ → ℝ)
    (h₂ : M₂ → ℝ) (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (S_D : M₁ × M₂ → ℝ) (t₁₂ : ℝ) : ℝ :=
  S_D (γ₁ t₁₂, γ₂ t₁₂) + improperActionIic θ₁ h₁ γ₁ t₁₂ + improperActionIci θ₂ h₂ γ₂ t₁₂

/-- Defining equation for `improperDefectAction`. -/
theorem improperDefectAction_def (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (S_D : M₁ × M₂ → ℝ) (t₁₂ : ℝ) :
    improperDefectAction θ₁ θ₂ h₁ h₂ γ₁ γ₂ S_D t₁₂ =
      S_D (γ₁ t₁₂, γ₂ t₁₂) + improperActionIic θ₁ h₁ γ₁ t₁₂ + improperActionIci θ₂ h₂ γ₂ t₁₂ :=
  (rfl)

/-- **Folded action (`eq:oncefoldedaction`)**: `S_D p₁₂ + ∫_0^{+∞} (Γ₁₂^* Θ₁₂ - H₁₂ dτ)`. -/
def foldedAction (Θ₁₂ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1) (H₁₂ : M₁ × M₂ → ℝ)
    (Γ₁₂ : ℝ → M₁ × M₂) (S_D : M₁ × M₂ → ℝ) (p₁₂ : M₁ × M₂) : ℝ :=
  S_D p₁₂ + ∫ τ in Ici 0, worldlineIntegrand Θ₁₂ H₁₂ Γ₁₂ τ

/-- Defining equation for `foldedAction`. -/
theorem foldedAction_def (Θ₁₂ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1) (H₁₂ : M₁ × M₂ → ℝ)
    (Γ₁₂ : ℝ → M₁ × M₂) (S_D : M₁ × M₂ → ℝ) (p₁₂ : M₁ × M₂) :
    foldedAction Θ₁₂ H₁₂ Γ₁₂ S_D p₁₂ =
      S_D p₁₂ + ∫ τ in Ici 0, worldlineIntegrand Θ₁₂ H₁₂ Γ₁₂ τ := (rfl)

/-- Pointwise integrand identity for the folding trick. -/
theorem worldlineIntegrand_twistedPotential_foldedCurve (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {t₁₂ τ : ℝ} (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₁₂ - τ))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₁₂ + τ)) :
    worldlineIntegrand (twistedPotential θ₁ θ₂) (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ t₁₂) τ =
      worldlineIntegrand θ₁ h₁ γ₁ (t₁₂ - τ) + worldlineIntegrand θ₂ h₂ γ₂ (t₁₂ + τ) := by
  rw [worldlineIntegrand_apply, twistedPotential_apply, curveVelocity_foldedCurve_snd hγ₁ hγ₂]
  simp_rw [← singleton_vec_eq_const, ContinuousLinearEquiv.apply_symm_apply]
  rw [foldedHamiltonian_apply, foldedCurve_apply]
  have hsm : (fun _ : Fin 1 ↦ -curveVelocity I₁ γ₁ (t₁₂ - τ)) =
      fun i : Fin 1 ↦ (-1 : ℝ) • ![curveVelocity I₁ γ₁ (t₁₂ - τ)] i :=
    funext fun i ↦ by simp [Fin.fin_one_eq_zero i]
  rw [hsm, ContinuousAlternatingMap.map_smul_univ]; simp only [smul_eq_mul, Fin.prod_univ_one]
  rw [worldlineIntegrand_apply, worldlineIntegrand_apply, singleton_vec_eq_const]; ring

/-- **Folding trick (`eq:oncefoldedaction`)**: `improperDefectAction` equals `foldedAction`. -/
theorem improperDefectAction_eq_foldedAction (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    (S_D : M₁ × M₂ → ℝ) (t₁₂ : ℝ) (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂) (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic t₁₂))
    (hi₂ : IntegrableOn (worldlineIntegrand θ₂ h₂ γ₂) (Ici t₁₂)) :
    improperDefectAction θ₁ θ₂ h₁ h₂ γ₁ γ₂ S_D t₁₂ =
      foldedAction (twistedPotential θ₁ θ₂) (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ t₁₂) S_D (γ₁ t₁₂, γ₂ t₁₂) := by
  have hpre₁ : (fun τ : ℝ ↦ t₁₂ - τ) ⁻¹' Iic t₁₂ = Ici 0 := by ext τ; simp
  have hpre₂ : (fun τ : ℝ ↦ t₁₂ + τ) ⁻¹' Ici t₁₂ = Ici 0 := by ext τ; simp
  have hint₁ := hpre₁ ▸ ((volume.measurePreserving_sub_left t₁₂).integrableOn_comp_preimage
    (Homeomorph.subLeft t₁₂).measurableEmbedding).mpr hi₁
  have hint₂ := hpre₂ ▸ ((measurePreserving_add_left volume t₁₂).integrableOn_comp_preimage
    (Homeomorph.addLeft t₁₂).measurableEmbedding).mpr hi₂
  have hcongr : ∫ τ in Ici 0, worldlineIntegrand (twistedPotential θ₁ θ₂)
      (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ t₁₂) τ = ∫ τ in Ici 0,
      (worldlineIntegrand θ₁ h₁ γ₁ (t₁₂ - τ) + worldlineIntegrand θ₂ h₂ γ₂ (t₁₂ + τ)) :=
    setIntegral_congr_fun measurableSet_Ici fun τ _ ↦
      worldlineIntegrand_twistedPotential_foldedCurve θ₁ θ₂ h₁ h₂
        ((hγ₁ _).mdifferentiableAt one_ne_zero) ((hγ₂ _).mdifferentiableAt one_ne_zero)
  rw [improperDefectAction_def, foldedAction_def, improperActionIic_def, improperActionIci_def,
    ← (volume.measurePreserving_sub_left t₁₂).setIntegral_preimage_emb
      (Homeomorph.subLeft t₁₂).measurableEmbedding _ (Iic t₁₂),
    ← (measurePreserving_add_left volume t₁₂).setIntegral_preimage_emb
      (Homeomorph.addLeft t₁₂).measurableEmbedding _ (Ici t₁₂), hpre₁, hpre₂, hcongr,
    integral_add (f := fun τ ↦ worldlineIntegrand θ₁ h₁ γ₁ (t₁₂ - τ))
      (g := fun τ ↦ worldlineIntegrand θ₂ h₂ γ₂ (t₁₂ + τ)) hint₁ hint₂]; ring

/-- **Wu–Yang switching-time invariance along `foldedCurve` (`arXivV3.tex:189-192`)**. -/
theorem openWuYangTwoPatchAction_foldedCurve_switching_time_indep {U_L U_β : Opens (M₁ × M₂)}
    (Θ_L : SmoothForm (I₁.prod I₂) U_L ℝ 1) (Θ_β : SmoothForm (I₁.prod I₂) U_β ℝ 1)
    {g : M₁ × M₂ → ℝ} {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {t₀ τ₁ τ₂ T v : ℝ} {u : Set ℝ} (hu : u ∈ 𝓝 t₀) (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hg : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun x : ↥(U_L ⊓ U_β) ↦ g x.1))
    (hL₁ : ∀ s ∈ u, foldedCurve γ₁ γ₂ s '' uIcc 0 τ₁ ⊆ U_L)
    (hL₂ : ∀ s ∈ u, foldedCurve γ₁ γ₂ s '' uIcc τ₁ τ₂ ⊆ U_L)
    (hβ₁ : ∀ s ∈ u, foldedCurve γ₁ γ₂ s '' uIcc τ₂ T ⊆ U_β)
    (hβ₂ : ∀ s ∈ u, foldedCurve γ₁ γ₂ s '' uIcc τ₁ τ₂ ⊆ U_β)
    (h_gauge : ∀ x : ↥(U_L ⊓ U_β), (SmoothForm.mpullback (Opens.inclusion inf_le_right)
      (contMDiff_inclusion inf_le_right) Θ_β).1 x - (SmoothForm.mpullback
      (Opens.inclusion inf_le_left) (contMDiff_inclusion inf_le_left) Θ_L).1 x =
      mextDeriv (RoughForm.ofFunction (I₁.prod I₂) fun y : ↥(U_L ⊓ U_β) ↦ g y.1) x) :
    HasDerivAt (fun s ↦ openWuYangTwoPatchAction Θ_L Θ_β g (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) 0 τ₁ T) v t₀ ↔
      HasDerivAt (fun s ↦ openWuYangTwoPatchAction Θ_L Θ_β g (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) 0 τ₂ T) v t₀ := by
  have heq : (fun s ↦ openWuYangTwoPatchAction Θ_L Θ_β g (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ s) 0 τ₁ T) =ᶠ[𝓝 t₀] fun s ↦ openWuYangTwoPatchAction Θ_L Θ_β g
      (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s) 0 τ₂ T := by
    filter_upwards [hu] with s hs
    exact openWuYangTwoPatchAction_switching_time_indep Θ_L Θ_β
      ((hγ₁.comp (contMDiff_const.sub contMDiff_id)).prodMk
        (hγ₂.comp (contMDiff_const.add contMDiff_id)))
      ((hh₁.comp continuous_fst).add (hh₂.comp continuous_snd)) hg
      (hL₁ s hs) (hL₂ s hs) (hβ₁ s hs) (hβ₂ s hs) h_gauge
  exact ⟨fun h ↦ h.congr_of_eventuallyEq heq.symm, fun h ↦ h.congr_of_eventuallyEq heq⟩
end Smooth

/-! ### 2. Reflection Involution `C` -/

/-- **Folding reflection `C` (`arXivV3.tex:206-210`)**: reverses `M₁`, preserves `M₂`. -/
def foldingReflection (p : M₁ × M₂) :
    TangentSpace (I₁.prod I₂) p →L[ℝ] TangentSpace (I₁.prod I₂) p :=
  (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm.toContinuousLinearMap.comp
    (((-ContinuousLinearMap.fst ℝ (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)).prod
      (ContinuousLinearMap.snd ℝ (TangentSpace I₁ p.1) (TangentSpace I₂ p.2))).comp
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).toContinuousLinearMap)

/-- Defining equation for `foldingReflection`. -/
theorem foldingReflection_def (p : M₁ × M₂) : foldingReflection (I₁ := I₁) (I₂ := I₂) p =
    (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm.toContinuousLinearMap.comp
      (((-ContinuousLinearMap.fst ℝ (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)).prod
        (ContinuousLinearMap.snd ℝ (TangentSpace I₁ p.1) (TangentSpace I₂ p.2))).comp
        (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).toContinuousLinearMap) := (rfl)

/-- Componentwise action of `foldingReflection` under `tangentSpaceProdEquiv`. -/
theorem foldingReflection_apply (p : M₁ × M₂) (v : TangentSpace (I₁.prod I₂) p) :
    tangentSpaceProdEquiv (I := I₁) (J := I₂) p (foldingReflection (I₁ := I₁) (I₂ := I₂) p v) =
      (-(tangentSpaceProdEquiv (I := I₁) (J := I₂) p v).1,
        (tangentSpaceProdEquiv (I := I₁) (J := I₂) p v).2) := by
  rw [foldingReflection_def]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.prod_apply, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

/-- Action of `foldingReflection` on a pair via `(tangentSpaceProdEquiv p).symm`. -/
theorem foldingReflection_apply_symm (p : M₁ × M₂) (v₁ : TangentSpace I₁ p.1)
    (v₂ : TangentSpace I₂ p.2) : foldingReflection (I₁ := I₁) (I₂ := I₂) p
      ((tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (v₁, v₂)) =
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).symm (-v₁, v₂) := by
  apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).injective
  rw [foldingReflection_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- **`C² = 1`**: `foldingReflection` is an involution on each tangent space. -/
theorem foldingReflection_comp_self (p : M₁ × M₂) :
    (foldingReflection (I₁ := I₁) (I₂ := I₂) p).comp (foldingReflection (I₁ := I₁) (I₂ := I₂) p) =
      ContinuousLinearMap.id ℝ (TangentSpace (I₁.prod I₂) p) := by
  ext1 v; apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).injective
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    foldingReflection_apply, neg_neg]

/-- Applying `foldingReflection` twice returns the original tangent vector. -/
@[simp] theorem foldingReflection_apply_apply (p : M₁ × M₂) (v : TangentSpace (I₁.prod I₂) p) :
    foldingReflection (I₁ := I₁) (I₂ := I₂) p (foldingReflection (I₁ := I₁) (I₂ := I₂) p v) = v :=
  DFunLike.congr_fun (foldingReflection_comp_self (I₁ := I₁) (I₂ := I₂) p) v

/-- **`δ Γ₁₂ = C \dot Γ₁₂` (`arXivV3.tex:206-210`)**. -/
theorem curveVelocity_fst_foldedCurve_eq_foldingReflection {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {t₁₂ τ : ℝ} (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₁₂ - τ))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₁₂ + τ)) :
    curveVelocity (I₁.prod I₂) (fun s ↦ foldedCurve γ₁ γ₂ s τ) t₁₂ =
      foldingReflection (I₁ := I₁) (I₂ := I₂) (foldedCurve γ₁ γ₂ t₁₂ τ)
        (curveVelocity (I₁.prod I₂) (foldedCurve γ₁ γ₂ t₁₂) τ) := by
  let v₁ : TangentSpace I₁ (foldedCurve γ₁ γ₂ t₁₂ τ).1 := curveVelocity I₁ γ₁ (t₁₂ - τ)
  let v₂ : TangentSpace I₂ (foldedCurve γ₁ γ₂ t₁₂ τ).2 := curveVelocity I₂ γ₂ (t₁₂ + τ)
  have h1 : curveVelocity (I₁.prod I₂) (fun s ↦ foldedCurve γ₁ γ₂ s τ) t₁₂ =
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (foldedCurve γ₁ γ₂ t₁₂ τ)).symm (v₁, v₂) :=
    curveVelocity_foldedCurve_fst hγ₁ hγ₂
  have h2 : curveVelocity (I₁.prod I₂) (foldedCurve γ₁ γ₂ t₁₂) τ =
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (foldedCurve γ₁ γ₂ t₁₂ τ)).symm (-v₁, v₂) :=
    curveVelocity_foldedCurve_snd hγ₁ hγ₂
  rw [h1, h2, foldingReflection_apply_symm, neg_neg]

section
variable [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] (ω₁ : SmoothTwoForm I₁ M₁)
  (ω₂ : SmoothTwoForm I₂ M₂)

/-- **`Ω₁₂(C V, C U) = Ω₁₂(V, U)`** for `ω₁.twistedProd ω₂`. -/
theorem eval₂_twistedProd_foldingReflection (p : M₁ × M₂) (V U : TangentSpace (I₁.prod I₂) p) :
    (ω₁.twistedProd ω₂).eval₂ p (foldingReflection (I₁ := I₁) (I₂ := I₂) p V)
        (foldingReflection (I₁ := I₁) (I₂ := I₂) p U) = (ω₁.twistedProd ω₂).eval₂ p V U := by
  rw [SmoothTwoForm.eval₂_twistedProd, SmoothTwoForm.eval₂_twistedProd, foldingReflection_apply,
    foldingReflection_apply, SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right,
    neg_neg]

/-- **`Ω₁₂(C V, C U) = Ω₁₂(V, U)`** for `-(ω₁.twistedProd ω₂)`. -/
theorem eval₂_neg_twistedProd_foldingReflection (p : M₁ × M₂)
    (V U : TangentSpace (I₁.prod I₂) p) : (-(ω₁.twistedProd ω₂)).eval₂ p
      (foldingReflection (I₁ := I₁) (I₂ := I₂) p V)
      (foldingReflection (I₁ := I₁) (I₂ := I₂) p U) = (-(ω₁.twistedProd ω₂)).eval₂ p V U := by
  rw [SmoothBundleForm.eval₂_neg, SmoothBundleForm.eval₂_neg, eval₂_twistedProd_foldingReflection]

/-- **`Ω₁₂(C V, V) = 0`** for `ω₁.twistedProd ω₂`. -/
theorem eval₂_twistedProd_foldingReflection_self (p : M₁ × M₂) (V : TangentSpace (I₁.prod I₂) p) :
    (ω₁.twistedProd ω₂).eval₂ p (foldingReflection (I₁ := I₁) (I₂ := I₂) p V) V = 0 := by
  have h1 := eval₂_twistedProd_foldingReflection ω₁ ω₂ p
    (foldingReflection (I₁ := I₁) (I₂ := I₂) p V) V
  rw [foldingReflection_apply_apply, SmoothBundleForm.eval₂_swap] at h1; linarith

/-- **`Ω₁₂(C V, V) = 0`** for `-(ω₁.twistedProd ω₂)`. -/
theorem eval₂_neg_twistedProd_foldingReflection_self (p : M₁ × M₂)
    (V : TangentSpace (I₁.prod I₂) p) :
    (-(ω₁.twistedProd ω₂)).eval₂ p (foldingReflection (I₁ := I₁) (I₂ := I₂) p V) V = 0 := by
  rw [SmoothBundleForm.eval₂_neg, eval₂_twistedProd_foldingReflection_self, neg_zero]

/-- Vanishing of `-(ω₁.twistedProd ω₂)` on `(δ Γ₁₂, \dot Γ₁₂)` (`arXivV3.tex:210`). -/
theorem eval₂_neg_twistedProd_foldedCurve_eq_zero {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₁₂ τ : ℝ}
    (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₁₂ - τ))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₁₂ + τ)) :
    (-(ω₁.twistedProd ω₂)).eval₂ (foldedCurve γ₁ γ₂ t₁₂ τ)
        (curveVelocity (I₁.prod I₂) (fun s ↦ foldedCurve γ₁ γ₂ s τ) t₁₂)
        (curveVelocity (I₁.prod I₂) (foldedCurve γ₁ γ₂ t₁₂) τ) = 0 := by
  rw [curveVelocity_fst_foldedCurve_eq_foldingReflection hγ₁ hγ₂]
  exact eval₂_neg_twistedProd_foldingReflection_self ω₁ ω₂ _ _
end

/-! ### 3. Hamiltonian and `1`-Form Variation Identities -/

private lemma hasDerivAt_comp_linear {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {γ : ℝ → M} {g : ℝ → ℝ} {a t : ℝ} (hg : HasDerivAt g a t)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (g t)) (hf : MDifferentiableAt I 𝓘(ℝ) f (γ (g t))) :
    HasDerivAt (fun x ↦ f (γ (g x)))
      (a • mvfderiv I f (γ (g t)) (curveVelocity I γ (g t))) t := by
  have hv := hasMFDerivAt_curveVelocity (hγ.comp t hg.differentiableAt.mdifferentiableAt)
  rw [curveVelocity_comp hg hγ] at hv
  exact (hasDerivAt_comp_curve (γ := γ ∘ g) hf hv).congr_deriv (by simp)

private lemma hasDerivAt_foldedHamiltonian_aux {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁}
    {γ₂ : ℝ → M₂} {t₁₂ τ : ℝ} (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₁₂ - τ))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₁₂ + τ))
    (hh₁ : MDifferentiableAt I₁ 𝓘(ℝ) h₁ (γ₁ (t₁₂ - τ)))
    (hh₂ : MDifferentiableAt I₂ 𝓘(ℝ) h₂ (γ₂ (t₁₂ + τ))) :
    HasDerivAt (fun s ↦ foldedHamiltonian h₁ h₂ (foldedCurve γ₁ γ₂ s τ))
        (mvfderiv I₂ h₂ (γ₂ (t₁₂ + τ)) (curveVelocity I₂ γ₂ (t₁₂ + τ)) +
          mvfderiv I₁ h₁ (γ₁ (t₁₂ - τ)) (curveVelocity I₁ γ₁ (t₁₂ - τ))) t₁₂ ∧
      HasDerivAt (fun r ↦ h₂ (γ₂ (t₁₂ + r)) - h₁ (γ₁ (t₁₂ - r)))
        (mvfderiv I₂ h₂ (γ₂ (t₁₂ + τ)) (curveVelocity I₂ γ₂ (t₁₂ + τ)) +
          mvfderiv I₁ h₁ (γ₁ (t₁₂ - τ)) (curveVelocity I₁ γ₁ (t₁₂ - τ))) τ := by
  have hs₁ := hasDerivAt_comp_linear ((hasDerivAt_id' t₁₂).sub_const τ) hγ₁ hh₁
  have hr₁ := hasDerivAt_comp_linear
    (((hasDerivAt_const τ t₁₂).fun_sub (hasDerivAt_id' τ)).congr_deriv (zero_sub 1)) hγ₁ hh₁
  have hs₂ := hasDerivAt_comp_linear ((hasDerivAt_id' t₁₂).add_const τ) hγ₂ hh₂
  have hr₂ := hasDerivAt_comp_linear
    (((hasDerivAt_const τ t₁₂).fun_add (hasDerivAt_id' τ)).congr_deriv (zero_add 1)) hγ₂ hh₂
  simp only [foldedHamiltonian_apply, foldedCurve_apply]
  refine ⟨(hs₁.fun_add hs₂).congr_deriv ?_, (hr₂.fun_sub hr₁).congr_deriv ?_⟩ <;>
    simp only [one_smul, neg_one_smul, sub_neg_eq_add, add_comm]

/-- **Hamiltonian variation (`arXivV3.tex:199`)**: `δ Γ₁₂^* H₁₂ = d/dτ Γ₁₂^* (h₂ - h₁)`. -/
theorem deriv_foldedHamiltonian {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {t₁₂ τ : ℝ} (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₁₂ - τ))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₁₂ + τ))
    (hh₁ : MDifferentiableAt I₁ 𝓘(ℝ) h₁ (γ₁ (t₁₂ - τ)))
    (hh₂ : MDifferentiableAt I₂ 𝓘(ℝ) h₂ (γ₂ (t₁₂ + τ))) :
    HasDerivAt (fun s ↦ foldedHamiltonian h₁ h₂ (foldedCurve γ₁ γ₂ s τ))
      (deriv (fun r ↦ h₂ (γ₂ (t₁₂ + r)) - h₁ (γ₁ (t₁₂ - r))) τ) t₁₂ := by
  obtain ⟨_, hr⟩ := hasDerivAt_foldedHamiltonian_aux hγ₁ hγ₂ hh₁ hh₂; rwa [hr.deriv]
end TwoManifolds

section VariationOneForm
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pointwise pairing `Θ(Γ(s, τ))(∂_τ Γ(s, τ))` on `U`, extended by `0` outside `U`. -/
def openOneFormTauPairing {U : Opens M} (Θ : SmoothForm I U ℝ 1) (Γ : ℝ × ℝ → M) (s τ : ℝ) :
    ℝ := by
  classical
  exact if h : Γ (s, τ) ∈ U then Θ.1 ⟨Γ (s, τ), h⟩
    ![(tangentSpaceOpenEquiv (I := I) ⟨Γ (s, τ), h⟩).symm (curveVelocity I (fun r ↦ Γ (s, r)) τ)]
  else 0

/-- Evaluation of `openOneFormTauPairing` when `Γ (s, τ) ∈ U`. -/
@[simp] theorem openOneFormTauPairing_apply_of_mem {U : Opens M} (Θ : SmoothForm I U ℝ 1)
    (Γ : ℝ × ℝ → M) {s τ : ℝ} (h : Γ (s, τ) ∈ U) : openOneFormTauPairing Θ Γ s τ =
      Θ.1 ⟨Γ (s, τ), h⟩ ![(tangentSpaceOpenEquiv (I := I) ⟨Γ (s, τ), h⟩).symm
        (curveVelocity I (fun r ↦ Γ (s, r)) τ)] := by
  classical
  rw [openOneFormTauPairing, dite_eq_left h]

/-- Pointwise transverse pairing `Θ(Γ(s, τ))(∂_s Γ(s, τ))` on `U`, extended by `0` outside `U`. -/
def openOneFormSPairing {U : Opens M} (Θ : SmoothForm I U ℝ 1) (Γ : ℝ × ℝ → M) (s τ : ℝ) : ℝ := by
  classical
  exact if h : Γ (s, τ) ∈ U then Θ.1 ⟨Γ (s, τ), h⟩
    ![(tangentSpaceOpenEquiv (I := I) ⟨Γ (s, τ), h⟩).symm (curveVelocity I (fun q ↦ Γ (q, τ)) s)]
  else 0

/-- Evaluation of `openOneFormSPairing` when `Γ (s, τ) ∈ U`. -/
@[simp] theorem openOneFormSPairing_apply_of_mem {U : Opens M} (Θ : SmoothForm I U ℝ 1)
    (Γ : ℝ × ℝ → M) {s τ : ℝ} (h : Γ (s, τ) ∈ U) : openOneFormSPairing Θ Γ s τ =
      Θ.1 ⟨Γ (s, τ), h⟩ ![(tangentSpaceOpenEquiv (I := I) ⟨Γ (s, τ), h⟩).symm
        (curveVelocity I (fun q ↦ Γ (q, τ)) s)] := by
  classical
  rw [openOneFormSPairing, dite_eq_left h]

private lemma openWorldlineIntegrand_eq_openOneFormTauPairing_sub_of_mem {U : Opens M}
    (Θ : SmoothForm I U ℝ 1) (H_fn : M → ℝ) (Γ : ℝ × ℝ → M) {s τ : ℝ} (h : Γ (s, τ) ∈ U) :
    openWorldlineIntegrand Θ H_fn (fun r ↦ Γ (s, r)) τ =
      openOneFormTauPairing Θ Γ s τ - H_fn (Γ (s, τ)) := by
  rw [openWorldlineIntegrand_apply_of_mem Θ H_fn _ h, openOneFormTauPairing_apply_of_mem Θ Γ h]

private lemma openSlice_mpullback_eq {U : Opens M} (Θ : SmoothForm I U ℝ 1) {Γ : ℝ × ℝ → M}
    {ΓU : ℝ × ℝ → U} {c : ℝ → ℝ × ℝ} {t₀ : ℝ} {v : ℝ × ℝ} (hzU : Γ (c t₀) ∈ U)
    (hΓU_at : ΓU (c t₀) = ⟨Γ (c t₀), hzU⟩) (hc : HasDerivAt c v t₀)
    (hΓU_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I ΓU (c t₀))
    (h_ev : ∀ᶠ w in 𝓝 (c t₀), Γ w ∈ U ∧ (ΓU w : M) = Γ w) :
    Θ.1 ⟨Γ (c t₀), hzU⟩
        ![(tangentSpaceOpenEquiv (I := I) ⟨Γ (c t₀), hzU⟩).symm (curveVelocity I (Γ ∘ c) t₀)] =
      mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU Θ.1 (c t₀) (fun _ ↦ v) := by
  have hvel : (curveVelocity I (ΓU ∘ c) t₀ : E) = curveVelocity I (Γ ∘ c) t₀ :=
    curveVelocity_openLift_eq ((hc.continuousAt.eventually h_ev).mono fun _ hw ↦ hw.2)
      (hΓU_md.comp t₀ hc.differentiableAt.mdifferentiableAt)
  have hmp : mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU Θ.1 (c t₀)
      (fun _ ↦ (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (c t₀))) = Θ.1 (ΓU (c t₀))
      (fun _ ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) I ΓU (c t₀) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (c t₀))) :=
    mpullback_apply ΓU Θ.1 (c t₀) _
  change _ = mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU Θ.1 (c t₀)
    (fun _ ↦ (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) (c t₀)))
  rw [hmp]; refine smoothForm_one_apply_congr (I := I) Θ hΓU_at.symm _ _ ?_
  rw [tangentSpaceOpenEquiv_symm_apply, ← hvel, hΓU_md.curveVelocity_comp_mfderiv hc]

private lemma localLift_twoParam_eq_pullback {U : Opens M} (Θ : SmoothForm I U ℝ 1)
    {Γ : ℝ × ℝ → M} {s₀ τ₀ : ℝ} (hΓ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 Γ (s₀, τ₀))
    (hU : Γ (s₀, τ₀) ∈ U) : ∃ ΓU : ℝ × ℝ → U, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 ΓU (s₀, τ₀) ∧
      ((Subtype.val : U → M) ∘ ΓU =ᶠ[𝓝 (s₀, τ₀)] Γ) ∧ ContDiffAt ℝ (E := ℝ × ℝ)
      (F := (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) 1 (mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU Θ.1) (s₀, τ₀) ∧
      (fun z : ℝ × ℝ ↦ openOneFormTauPairing Θ Γ z.1 z.2) =ᶠ[𝓝 (s₀, τ₀)]
        (fun z : ℝ × ℝ ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU Θ.1 z (fun _ ↦ (0, 1))) ∧
      (fun z : ℝ × ℝ ↦ openOneFormSPairing Θ Γ z.1 z.2) =ᶠ[𝓝 (s₀, τ₀)]
        (fun z : ℝ × ℝ ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU Θ.1 z (fun _ ↦ (1, 0))) := by
  classical
  let ΓU : ℝ × ℝ → U := fun z ↦ if hz : Γ z ∈ U then ⟨Γ z, hz⟩ else ⟨Γ (s₀, τ₀), hU⟩
  have hev_val : (Subtype.val : U → M) ∘ ΓU =ᶠ[𝓝 (s₀, τ₀)] Γ := by
    filter_upwards [hΓ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hU)] with z hz
    dsimp only [Function.comp_apply, ΓU]; rw [dite_eq_left (show Γ z ∈ U from hz)]
  have hΓU := (TauCeti.ContMDiffAt.subtypeVal_comp_iff U ΓU (s₀, τ₀)).mp
    (hΓ.congr_of_eventuallyEq hev_val)
  have hα_at : ContDiffAt ℝ (E := ℝ × ℝ) (F := (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) 1
      (mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU Θ.1) (s₀, τ₀) :=
    (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (s := univ)
      (((Θ.contMDiff (ΓU (s₀, τ₀))).of_le (by simp)).mpullback_form hΓU le_rfl).contMDiffWithinAt
      ).contDiffAt univ_mem
  obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := _root_.mem_nhds_iff.mp (inter_mem
    (hΓ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hU))
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hΓU))
  have h_ev : ∀ z ∈ V, ∀ᶠ w in 𝓝 z, Γ w ∈ U ∧ (ΓU w : M) = Γ w := fun z hz ↦ by
    filter_upwards [hV_open.mem_nhds hz] with w hw
    exact ⟨(hV_sub hw).1, by dsimp only [ΓU]; rw [dite_eq_left (show Γ w ∈ U from (hV_sub hw).1)]⟩
  refine ⟨ΓU, hΓU, hev_val, hα_at, ?_, ?_⟩ <;>
    filter_upwards [hV_open.mem_nhds hV_mem] with z hz <;> have hzU : Γ z ∈ U := (hV_sub hz).1
  · rw [openOneFormTauPairing_apply_of_mem Θ Γ hzU]
    exact openSlice_mpullback_eq Θ (c := fun r ↦ (z.1, r)) (t₀ := z.2) hzU
      (by dsimp only [ΓU]; rw [dite_eq_left hzU]) ((hasDerivAt_const z.2 z.1).prodMk
      (hasDerivAt_id' z.2)) ((hV_sub hz).2.mdifferentiableAt (by norm_num)) (h_ev z hz)
  · rw [openOneFormSPairing_apply_of_mem Θ Γ hzU]
    exact openSlice_mpullback_eq Θ (c := fun q ↦ (q, z.2)) (t₀ := z.1) hzU
      (by dsimp only [ΓU]; rw [dite_eq_left hzU]) ((hasDerivAt_id' z.1).prodMk
      (hasDerivAt_const z.1 z.2)) ((hV_sub hz).2.mdifferentiableAt (by norm_num)) (h_ev z hz)

/-- **General two-parameter pullback `1`-form variation identity (`eq:deltaTheta12`)**:
`∂_s (Θ(Γ(s, τ))(∂_τ Γ(s, τ))) = ∂_τ (Θ(Γ(s, τ))(∂_s Γ(s, τ))) + Ω(Γ(s, τ))(∂_s Γ, ∂_τ Γ)`. -/
theorem hasDerivAt_pullback_oneForm_twoParam {U : Opens M} (Θ : SmoothForm I U ℝ 1)
    {Ω : SmoothTwoForm I M}
    (hdΘ : mextDerivₗ I 1 Θ = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω)
    {Γ : ℝ × ℝ → M} {s₀ τ₀ : ℝ} (hΓ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 Γ (s₀, τ₀))
    (hU : Γ (s₀, τ₀) ∈ U) :
    HasDerivAt (fun s ↦ openOneFormTauPairing Θ Γ s τ₀) (deriv (fun r ↦ openOneFormSPairing Θ Γ
        s₀ r) τ₀ + Ω.eval₂ (Γ (s₀, τ₀)) (curveVelocity I (fun q ↦ Γ (q, τ₀)) s₀)
        (curveVelocity I (fun r ↦ Γ (s₀, r)) τ₀)) s₀ ∧
      DifferentiableAt ℝ (fun r ↦ openOneFormSPairing Θ Γ s₀ r) τ₀ := by
  obtain ⟨ΓU, hΓU, hev_val, hα_at, hτ_ev, hs_ev⟩ := localLift_twoParam_eq_pullback Θ hΓ hU
  let α : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ := mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU Θ.1
  have hα_diff : DifferentiableAt ℝ α (s₀, τ₀) := hα_at.differentiableAt one_ne_zero
  have h_s_open : HasDerivAt (fun s ↦ openOneFormTauPairing Θ Γ s τ₀)
      (fderiv ℝ (fun z ↦ α z (fun _ ↦ (0, 1))) (s₀, τ₀) (1, 0)) s₀ :=
    (((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ (0, 1))).differentiableAt.comp
      (s₀, τ₀) hα_diff).hasFDerivAt.comp_hasDerivAt s₀
      ((hasDerivAt_id' s₀).prodMk (hasDerivAt_const s₀ τ₀))).congr_of_eventuallyEq
      (show (fun s ↦ openOneFormTauPairing Θ Γ s τ₀) =ᶠ[𝓝 s₀]
        (fun z ↦ α z (fun _ ↦ (0, 1))) ∘ fun s ↦ (s, τ₀) from
        (continuousAt_id.prodMk continuousAt_const).eventually hτ_ev)
  have h_r_open : HasDerivAt (fun r ↦ openOneFormSPairing Θ Γ s₀ r)
      (fderiv ℝ (fun z ↦ α z (fun _ ↦ (1, 0))) (s₀, τ₀) (0, 1)) τ₀ :=
    (((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ (fun _ ↦ (1, 0))).differentiableAt.comp
      (s₀, τ₀) hα_diff).hasFDerivAt.comp_hasDerivAt τ₀
      ((hasDerivAt_const τ₀ s₀).prodMk (hasDerivAt_id' τ₀))).congr_of_eventuallyEq
      (show (fun r ↦ openOneFormSPairing Θ Γ s₀ r) =ᶠ[𝓝 τ₀]
        (fun z ↦ α z (fun _ ↦ (1, 0))) ∘ fun r ↦ (s₀, r) from
        (continuousAt_const.prodMk continuousAt_id).eventually hs_ev)
  have hcurl :=
    extDeriv_apply_pair_of_differentiableAt hα_diff ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have hmext : extDeriv α (s₀, τ₀) ![(1, 0), (0, 1)] = Ω.eval₂ (Γ (s₀, τ₀))
      (curveVelocity I (fun q ↦ Γ (q, τ₀)) s₀) (curveVelocity I (fun r ↦ Γ (s₀, r)) τ₀) := by
    let e₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (s₀, τ₀) := (1, 0)
    let e₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (s₀, τ₀) := (0, 1)
    have h1 : extDeriv α (s₀, τ₀) ![(1, 0), (0, 1)] = mextDeriv α (s₀, τ₀) ![e₁, e₂] :=
      DFunLike.congr_fun (mextDeriv_eq_extDeriv α (s₀, τ₀)).symm ![(1, 0), (0, 1)]
    have h2 : mextDeriv α (s₀, τ₀) ![e₁, e₂] =
        mpullback 𝓘(ℝ, ℝ × ℝ) I ΓU (mextDeriv Θ.1) (s₀, τ₀) ![e₁, e₂] := DFunLike.congr_fun
      (mpullback_mextDeriv_at hΓU ((Θ.contMDiff (ΓU (s₀, τ₀))).of_le (by simp))).symm ![e₁, e₂]
    have h3 : (mextDeriv Θ.1 (ΓU (s₀, τ₀))) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ΓU (s₀, τ₀) e₁,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ΓU (s₀, τ₀) e₂] = (SmoothForm.mpullback (Subtype.val : U → M)
        contMDiff_subtype_val Ω).1 (ΓU (s₀, τ₀)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ΓU (s₀, τ₀) e₁,
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ΓU (s₀, τ₀) e₂] := by rw [← mextDerivₗ_apply I 1 Θ, hdΘ]
    rw [h1.trans h2, mpullback_apply_pair ΓU (mextDeriv Θ.1) (s₀, τ₀) e₁ e₂, h3,
      SmoothForm.coe_mpullback, mpullback_apply_pair (Subtype.val : U → M) Ω.1 (ΓU (s₀, τ₀)) _ _]
    have hmd_val := (contMDiff_subtype_val (I := I) (n := ∞) (U := U)
      (ΓU (s₀, τ₀))).mdifferentiableAt (by simp)
    have hv1 : mfderiv I I (Subtype.val : U → M) (ΓU (s₀, τ₀)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I ΓU
        (s₀, τ₀) e₁) = curveVelocity I (fun q ↦ Γ (q, τ₀)) s₀ := by
      rw [← ContinuousLinearMap.comp_apply,
        ← mfderiv_comp _ hmd_val (hΓU.mdifferentiableAt (by norm_num)), hev_val.mfderiv_eq]
      exact (curveVelocity_eq_mfderiv_fst (f := fun a b ↦ Γ (a, b))
        (hΓ.mdifferentiableAt (by norm_num))).symm
    have hv2 : mfderiv I I (Subtype.val : U → M) (ΓU (s₀, τ₀)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I ΓU
        (s₀, τ₀) e₂) = curveVelocity I (fun r ↦ Γ (s₀, r)) τ₀ := by
      rw [← ContinuousLinearMap.comp_apply,
        ← mfderiv_comp _ hmd_val (hΓU.mdifferentiableAt (by norm_num)), hev_val.mfderiv_eq]
      exact (curveVelocity_eq_mfderiv_snd (f := fun a b ↦ Γ (a, b))
        (hΓ.mdifferentiableAt (by norm_num))).symm
    have hcast : ∀ (x y : M) (_ : x = y) (a₁ b₁ : TangentSpace I x) (a₂ b₂ : TangentSpace I y),
        (a₁ : E) = (a₂ : E) → (b₁ : E) = (b₂ : E) → Ω.1 x ![a₁, b₁] = Ω.eval₂ y a₂ b₂ := by
      rintro x _ rfl a₁ b₁ a₂ b₂ ha hb
      rw [SmoothBundleForm.eval₂_apply]; congr 1; ext i; fin_cases i <;> assumption
    exact hcast _ _ hev_val.eq_of_nhds _ _ _ _ (congrArg (fun v : TangentSpace I _ ↦ (v : E)) hv1)
      (congrArg (fun v : TangentSpace I _ ↦ (v : E)) hv2)
  refine ⟨?_, h_r_open.differentiableAt⟩
  have hsum : fderiv ℝ (fun z ↦ α z (fun _ ↦ (0, 1))) (s₀, τ₀) (1, 0) =
      fderiv ℝ (fun z ↦ α z (fun _ ↦ (1, 0))) (s₀, τ₀) (0, 1) + Ω.eval₂ (Γ (s₀, τ₀))
        (curveVelocity I (fun q ↦ Γ (q, τ₀)) s₀) (curveVelocity I (fun r ↦ Γ (s₀, r)) τ₀) := by
    linarith [hcurl, hmext]
  rw [h_r_open.deriv, ← hsum]; exact h_s_open

private def globalToTopForm (Θ : SmoothForm I M ℝ 1) : SmoothForm I (⊤ : Opens M) ℝ 1 :=
  SmoothForm.mpullback (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val Θ

private lemma globalToTopForm_apply (Θ : SmoothForm I M ℝ 1) (x : M)
    (v : TangentSpace I (⟨x, trivial⟩ : (⊤ : Opens M))) :
    (globalToTopForm Θ).1 ⟨x, trivial⟩ ![v] = Θ.1 x ![tangentSpaceOpenEquiv ⟨x, trivial⟩ v] := by
  simp only [globalToTopForm, SmoothForm.coe_mpullback, mpullback_apply, mfderiv_subtype_val]
  congr 1; ext i; fin_cases i; rfl
end VariationOneForm

section FoldedDefectAndTheorems
variable {E₁ H₁ M₁ E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- **Folded `1`-form variation (`eq:deltaTheta12`, `arXivV3.tex:204`)**. -/
theorem hasDerivAt_foldedOneForm_eq_deriv (ω₁ : SmoothTwoForm I₁ M₁) (ω₂ : SmoothTwoForm I₂ M₂)
    {U : Opens (M₁ × M₂)} (Θ : SmoothForm (I₁.prod I₂) U ℝ 1) (hdΘ : mextDerivₗ (I₁.prod I₂) 1 Θ =
      SmoothForm.mpullback (Subtype.val : U → M₁ × M₂) contMDiff_subtype_val
        (-(ω₁.twistedProd ω₂))) {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₀ τ : ℝ}
    (hγ₁ : ContMDiffAt 𝓘(ℝ, ℝ) I₁ 2 γ₁ (t₀ - τ)) (hγ₂ : ContMDiffAt 𝓘(ℝ, ℝ) I₂ 2 γ₂ (t₀ + τ))
    (hU : foldedCurve γ₁ γ₂ t₀ τ ∈ U) :
    HasDerivAt (fun s ↦ openOneFormTauPairing Θ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) s τ)
        (deriv (fun r ↦ openOneFormSPairing Θ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ r)
          τ) t₀ ∧ DifferentiableAt ℝ
        (fun r ↦ openOneFormSPairing Θ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ r) τ := by
  have hΓ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I₁.prod I₂) 2
      (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) (t₀, τ) :=
    (hγ₁.comp (t₀, τ) (contDiff_fst.sub contDiff_snd).contDiffAt.contMDiffAt).prodMk
      (hγ₂.comp (t₀, τ) (contDiff_fst.add contDiff_snd).contDiffAt.contMDiffAt)
  obtain ⟨h1, h2⟩ := hasDerivAt_pullback_oneForm_twoParam Θ hdΘ hΓ hU
  have hΩ := eval₂_neg_twistedProd_foldedCurve_eq_zero ω₁ ω₂
    (hγ₁.mdifferentiableAt (by norm_num)) (hγ₂.mdifferentiableAt (by norm_num))
  change HasDerivAt (fun s ↦ openOneFormTauPairing Θ
    (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) s τ) _ t₀ at h1
  rw [show (fun r ↦ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) (t₀, r)) =
    foldedCurve γ₁ γ₂ t₀ from rfl, hΩ, add_zero] at h1
  exact ⟨h1, h2⟩

/-- Pointwise `t₁₂`-derivative of the folded worldline integrand equals `∂_τ G`. -/
theorem hasDerivAt_openWorldlineIntegrand_foldedCurve (ω₁ : SmoothTwoForm I₁ M₁)
    (ω₂ : SmoothTwoForm I₂ M₂) {U : Opens (M₁ × M₂)} (Θ : SmoothForm (I₁.prod I₂) U ℝ 1)
    (hdΘ : mextDerivₗ (I₁.prod I₂) 1 Θ = SmoothForm.mpullback (Subtype.val : U → M₁ × M₂)
      contMDiff_subtype_val (-(ω₁.twistedProd ω₂))) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ}
    {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₀ τ : ℝ} (hγ₁ : ContMDiffAt 𝓘(ℝ, ℝ) I₁ 2 γ₁ (t₀ - τ))
    (hγ₂ : ContMDiffAt 𝓘(ℝ, ℝ) I₂ 2 γ₂ (t₀ + τ)) (hh₁ : ContMDiffAt I₁ 𝓘(ℝ) 1 h₁ (γ₁ (t₀ - τ)))
    (hh₂ : ContMDiffAt I₂ 𝓘(ℝ) 1 h₂ (γ₂ (t₀ + τ))) (hU : foldedCurve γ₁ γ₂ t₀ τ ∈ U) :
    let G : ℝ → ℝ := fun r ↦ openOneFormSPairing Θ
      (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ r - (h₂ (γ₂ (t₀ + r)) - h₁ (γ₁ (t₀ - r)))
    HasDerivAt (fun s ↦ openWorldlineIntegrand Θ (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) τ) (deriv G τ) t₀ ∧ HasDerivAt G (deriv G τ) τ := by
  intro G
  obtain ⟨hΘs, hΘr⟩ := hasDerivAt_foldedOneForm_eq_deriv ω₁ ω₂ Θ hdΘ hγ₁ hγ₂ hU
  obtain ⟨hHs, hHr⟩ := hasDerivAt_foldedHamiltonian_aux (hγ₁.mdifferentiableAt (by norm_num))
    (hγ₂.mdifferentiableAt (by norm_num)) (hh₁.mdifferentiableAt one_ne_zero)
    (hh₂.mdifferentiableAt one_ne_zero)
  have hG := hΘr.hasDerivAt.fun_sub hHr
  have hcont : ContinuousAt (fun s ↦ foldedCurve γ₁ γ₂ s τ) t₀ :=
    (hγ₁.continuousAt.comp (x := t₀) (continuousAt_id.sub continuousAt_const)).prodMk
      (hγ₂.continuousAt.comp (x := t₀) (continuousAt_id.add continuousAt_const))
  have hev_int : (fun s ↦ openWorldlineIntegrand Θ (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) τ) =ᶠ[𝓝 t₀]
      fun s ↦ openOneFormTauPairing Θ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) s τ -
        foldedHamiltonian h₁ h₂ (foldedCurve γ₁ γ₂ s τ) := by
    filter_upwards [hcont.preimage_mem_nhds (U.isOpen.mem_nhds hU)] with s hs
    exact openWorldlineIntegrand_eq_openOneFormTauPairing_sub_of_mem Θ
      (foldedHamiltonian h₁ h₂) (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) hs
  have hS := (hΘs.fun_sub hHs).congr_of_eventuallyEq hev_int
  rw [← hG.deriv] at hS hG; exact ⟨hS, hG⟩

/-! ### 4. Sharp Topological Defect Theorems and Sign Repairs -/

private lemma openOneFormSPairing_foldedCurve_zero_eq_zero {U : Opens (M₁ × M₂)}
    (Θ : SmoothForm (I₁.prod I₂) U ℝ 1) (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) {t₀ : ℝ}
    (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U) (hvan : Θ.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0) :
    openOneFormSPairing Θ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ 0 = 0 := by
  have hmem : foldedCurve γ₁ γ₂ t₀ 0 ∈ U := by simpa using hx₀
  rw [openOneFormSPairing_apply_of_mem Θ _ hmem,
    show (⟨foldedCurve γ₁ γ₂ t₀ 0, hmem⟩ : U) = ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ from Subtype.ext (by simp),
    hvan]; rfl

private lemma contDiffAt_openWorldlineIntegrand_foldedCurve {U : Opens (M₁ × M₂)}
    (Θ : SmoothForm (I₁.prod I₂) U ℝ 1) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁}
    {γ₂ : ℝ → M₂} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂)
    (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂) {s τ : ℝ}
    (hU : foldedCurve γ₁ γ₂ s τ ∈ U) : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ openWorldlineIntegrand Θ
      (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ z.1) z.2) (s, τ) := by
  let Γ : ℝ × ℝ → M₁ × M₂ := fun z ↦ foldedCurve γ₁ γ₂ z.1 z.2
  have hΓ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I₁.prod I₂) 2 Γ (s, τ) :=
    ((hγ₁ _).comp (s, τ) (contDiff_fst.sub contDiff_snd).contDiffAt.contMDiffAt).prodMk
      ((hγ₂ _).comp (s, τ) (contDiff_fst.add contDiff_snd).contDiffAt.contMDiffAt)
  obtain ⟨_, _, _, hα_at, hτ_ev, _⟩ := localLift_twoParam_eq_pullback Θ hΓ hU
  have hΘ_cd := ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
    (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).contDiff.contDiffAt.comp (s, τ) hα_at).congr_of_eventuallyEq
    hτ_ev
  have hH_cd : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ foldedHamiltonian h₁ h₂ (Γ z)) (s, τ) :=
    contMDiffAt_iff_contDiffAt.mp (((hh₁ _).comp (s, τ) (((hγ₁ _).of_le (by norm_num)).comp
      (s, τ) (contDiff_fst.sub contDiff_snd).contDiffAt.contMDiffAt)).add ((hh₂ _).comp (s, τ)
      (((hγ₂ _).of_le (by norm_num)).comp (s, τ)
        (contDiff_fst.add contDiff_snd).contDiffAt.contMDiffAt)))
  refine (hΘ_cd.sub hH_cd).congr_of_eventuallyEq ?_
  filter_upwards [hΓ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hU)] with _ hz
  exact openWorldlineIntegrand_eq_openOneFormTauPairing_sub_of_mem Θ
    (foldedHamiltonian h₁ h₂) Γ hz

private lemma continuousOn_fderiv_folded {U : Opens (M₁ × M₂)} (Θ : SmoothForm (I₁.prod I₂) U ℝ 1)
    {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₀ : ℝ} {s : Set ℝ}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂)
    (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂)
    (hcov : ∀ τ ∈ s, foldedCurve γ₁ γ₂ t₀ τ ∈ U) : ContinuousOn (fun τ ↦ fderiv ℝ (fun x ↦
      openWorldlineIntegrand Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ x) τ) t₀) s := by
  let F : ℝ → ℝ → ℝ := fun x τ ↦
    openWorldlineIntegrand Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ x) τ
  let postInl : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ)
    ℝ).flip ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))
  have hcd : ∀ r ∈ s, ContDiffAt ℝ 1 F.uncurry (t₀, r) := fun r hr ↦
    contDiffAt_openWorldlineIntegrand_foldedCurve Θ hγ₁ hγ₂ hh₁ hh₂ (hcov r hr)
  have hf_eq : ∀ r ∈ s, fderiv ℝ (fun x ↦ F x r) t₀ = postInl (fderiv ℝ F.uncurry (t₀, r)) :=
    fun r hr ↦ (by
      simpa only [Function.comp_def, id_eq, Function.uncurry_apply_pair] using
        ((hcd r hr).differentiableAt one_ne_zero).hasFDerivAt.comp t₀
          ((hasFDerivAt_id (𝕜 := ℝ) t₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) r t₀)) :
        HasFDerivAt (fun x ↦ F x r) ((fderiv ℝ F.uncurry (t₀, r)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) t₀).fderiv
  have hc : ContinuousOn (fun τ ↦ postInl (fderiv ℝ F.uncurry (t₀, τ))) s := fun τ hτ ↦
    (postInl.continuous.continuousAt.comp (((hcd τ hτ).continuousAt_fderiv (by norm_num)).comp
      (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
  exact hc.congr hf_eq

private lemma hasDerivAt_openWorldlineAction_foldedCurve_bounds (ω₁ : SmoothTwoForm I₁ M₁)
    (ω₂ : SmoothTwoForm I₂ M₂) {U : Opens (M₁ × M₂)} (Θ : SmoothForm (I₁.prod I₂) U ℝ 1)
    (hdΘ : mextDerivₗ (I₁.prod I₂) 1 Θ = SmoothForm.mpullback (Subtype.val : U → M₁ × M₂)
      contMDiff_subtype_val (-(ω₁.twistedProd ω₂))) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ}
    {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₀ a b : ℝ} (hab : a ≤ b) (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂) (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁)
    (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂) (hcov : ∀ τ ∈ Icc a b, foldedCurve γ₁ γ₂ t₀ τ ∈ U) :
    let G : ℝ → ℝ := fun r ↦ openOneFormSPairing Θ
      (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ r - (h₂ (γ₂ (t₀ + r)) - h₁ (γ₁ (t₀ - r)))
    HasDerivAt (fun s ↦ openWorldlineAction Θ (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) a b) (G b - G a) t₀ := by
  intro G
  have hΓ_cont : Continuous (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) :=
    (hγ₁.continuous.comp (continuous_fst.sub continuous_snd)).prodMk
      (hγ₂.continuous.comp (continuous_fst.add continuous_snd))
  obtain ⟨u, _, hu_open, _, htu, hIv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (U.isOpen.preimage hΓ_cont) (by rintro ⟨s, τ⟩ ⟨rfl, hτ⟩; exact hcov τ hτ)
  let F : ℝ → ℝ → ℝ := fun s τ ↦
    openWorldlineIntegrand Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s) τ
  have hF_cd : ContDiffOn ℝ 1 F.uncurry (u ×ˢ [[a, b]]) := fun z hz ↦
    (contDiffAt_openWorldlineIntegrand_foldedCurve Θ hγ₁ hγ₂ hh₁ hh₂
      (huv ⟨hz.1, hIv (uIcc_of_le hab ▸ hz.2)⟩)).contDiffWithinAt
  have hclm_cont : ContinuousOn (fun τ ↦ fderiv ℝ (fun x ↦ F x τ) t₀) [[a, b]] :=
    continuousOn_fderiv_folded Θ hγ₁ hγ₂ hh₁ hh₂ fun τ hτ ↦ hcov τ (uIcc_of_le hab ▸ hτ)
  have h_deriv : HasDerivAt (fun s ↦ ∫ τ in a..b, F s τ)
      (∫ τ in a..b, deriv (fun s ↦ F s τ) t₀) t₀ := by
    refine (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (hu_open.mem_nhds (htu rfl)) hF_cd).hasDerivAt.congr_deriv ?_
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ τ in a..b, fderiv ℝ (fun x ↦ F x τ) t₀) = _
    rw [← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
      hclm_cont.intervalIntegrable]
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [ContinuousLinearMap.apply_apply]; rfl
  have h_pt : ∀ τ ∈ uIcc a b, HasDerivAt (fun s ↦ F s τ) (deriv G τ) t₀ ∧
      HasDerivAt G (deriv G τ) τ := fun τ hτ ↦
    hasDerivAt_openWorldlineIntegrand_foldedCurve ω₁ ω₂ Θ hdΘ (hγ₁ _) (hγ₂ _) (hh₁ _) (hh₂ _)
      (hcov τ (uIcc_of_le hab ▸ hτ))
  have hint_deriv : IntervalIntegrable (fun τ ↦ deriv G τ) volume a b :=
    (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn hclm_cont).congr
      fun r hr ↦ by rw [← (h_pt r hr).1.deriv]; rfl).intervalIntegrable
  simp_rw [openWorldlineAction_def]
  rw [intervalIntegral.integral_congr fun τ hτ ↦ (h_pt τ hτ).1.deriv,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ (h_pt τ hτ).2) hint_deriv]
    at h_deriv
  exact h_deriv

/-- **Finite-cutoff `[0, T]` folded defect variation (`arXivV3.tex:212, 274`)**:
`d/dt₁₂ (S_D_time + ∫_0^T ...) = deriv S_D_time t₀ + h₂(γ₂ t₀) - h₁(γ₁ t₀)`
(repairing `eq. (17)`). -/
theorem hasDerivAt_openDefectAction_Icc (ω₁ : SmoothTwoForm I₁ M₁) (ω₂ : SmoothTwoForm I₂ M₂)
    {U : Opens (M₁ × M₂)} (Θ : SmoothForm (I₁.prod I₂) U ℝ 1) (hdΘ : mextDerivₗ (I₁.prod I₂) 1 Θ =
      SmoothForm.mpullback (Subtype.val : U → M₁ × M₂) contMDiff_subtype_val
        (-(ω₁.twistedProd ω₂))) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {S_D_time : ℝ → ℝ} {S_D_deriv t₀ T : ℝ} (hT : 0 ≤ T) (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂) (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁)
    (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂) (hcov : ∀ τ ∈ Icc 0 T, foldedCurve γ₁ γ₂ t₀ τ ∈ U)
    (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U) (hvan : Θ.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0)
    (hbdy : openOneFormSPairing Θ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ T -
      (h₂ (γ₂ (t₀ + T)) - h₁ (γ₁ (t₀ - T))) = 0) (hSD : HasDerivAt S_D_time S_D_deriv t₀) :
    HasDerivAt (fun s ↦ S_D_time s + openWorldlineAction Θ (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) 0 T) (S_D_deriv + h₂ (γ₂ t₀) - h₁ (γ₁ t₀)) t₀ := by
  have hact := hasDerivAt_openWorldlineAction_foldedCurve_bounds ω₁ ω₂ Θ hdΘ hT hγ₁ hγ₂ hh₁ hh₂
    hcov
  have h0 := openOneFormSPairing_foldedCurve_zero_eq_zero Θ γ₁ γ₂ hx₀ hvan
  dsimp only at hact; rw [hbdy, h0, add_zero, sub_zero, zero_sub, zero_sub, neg_sub] at hact
  exact (hSD.fun_add hact).congr_deriv (by ring)

private lemma hasDerivAt_gauge_comp_sPairing {U_L U_β : Opens (M₁ × M₂)}
    (Θ_L : SmoothForm (I₁.prod I₂) U_L ℝ 1) (Θ_β : SmoothForm (I₁.prod I₂) U_β ℝ 1)
    {g : M₁ × M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₀ τ' : ℝ}
    (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₀ - τ'))
    (hγ₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₀ + τ'))
    (hg : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun x : ↥(U_L ⊓ U_β) ↦ g x.1))
    (hovL : foldedCurve γ₁ γ₂ t₀ τ' ∈ U_L) (hovβ : foldedCurve γ₁ γ₂ t₀ τ' ∈ U_β)
    (h_gauge : ∀ x : ↥(U_L ⊓ U_β), (SmoothForm.mpullback (Opens.inclusion inf_le_right)
      (contMDiff_inclusion inf_le_right) Θ_β).1 x - (SmoothForm.mpullback
      (Opens.inclusion inf_le_left) (contMDiff_inclusion inf_le_left) Θ_L).1 x =
      mextDeriv (RoughForm.ofFunction (I₁.prod I₂) fun y : ↥(U_L ⊓ U_β) ↦ g y.1) x) :
    HasDerivAt (fun s ↦ g (foldedCurve γ₁ γ₂ s τ')) (openOneFormSPairing Θ_β
      (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ' - openOneFormSPairing Θ_L
      (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ') t₀ := by
  let σ : ℝ → M₁ × M₂ := fun s ↦ foldedCurve γ₁ γ₂ s τ'
  have hov : σ t₀ ∈ (U_L ⊓ U_β : Opens (M₁ × M₂)) := ⟨hovL, hovβ⟩
  have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (I₁.prod I₂) σ t₀ :=
    (hγ₁.comp t₀ ((differentiableAt_id.sub (differentiableAt_const τ')).mdifferentiableAt)).prodMk
      (hγ₂.comp t₀ ((differentiableAt_id.add (differentiableAt_const τ')).mdifferentiableAt))
  classical
  let σU : ℝ → ↥(U_L ⊓ U_β) := fun s ↦ if hs : σ s ∈ (U_L ⊓ U_β : Opens _) then ⟨σ s, hs⟩
    else ⟨σ t₀, hov⟩
  have hev_σ : (Subtype.val : ↥(U_L ⊓ U_β) → M₁ × M₂) ∘ σU =ᶠ[𝓝 t₀] σ := by
    filter_upwards [hσ_md.continuousAt.preimage_mem_nhds ((U_L ⊓ U_β).isOpen.mem_nhds hov)]
      with s hs
    dsimp only [Function.comp_apply, σU]
    rw [dite_eq_left (show σ s ∈ (U_L ⊓ U_β : Opens _) from hs)]
  have hσU_md : MDifferentiableAt 𝓘(ℝ, ℝ) (I₁.prod I₂) σU t₀ :=
    (mdifferentiableAt_subtype_val_comp_iff (I := I₁.prod I₂) (U := U_L ⊓ U_β) (f := σU)
      (x := t₀)).mp (hσ_md.congr_of_eventuallyEq hev_σ)
  have hg_deriv : HasDerivAt (fun s ↦ g (σ s)) (mextDeriv (RoughForm.ofFunction (I₁.prod I₂)
      fun y : ↥(U_L ⊓ U_β) ↦ g y.1) (σU t₀) ![curveVelocity (I₁.prod I₂) σU t₀]) t₀ := by
    rw [mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    exact (hasDerivAt_comp_curve ((hg (σU t₀)).mdifferentiableAt one_ne_zero)
      (hasMFDerivAt_curveVelocity hσU_md)).congr_of_eventuallyEq
      (hev_σ.symm.mono fun s hs ↦ congrArg g hs)
  have hvel_eq := curveVelocity_openLift_eq hev_σ hσU_md
  have hσU_at : σU t₀ = ⟨σ t₀, hov⟩ := by dsimp only [σU]; rw [dite_eq_left hov]
  have hev_fn : ∀ {W : Opens (M₁ × M₂)} (hW : (U_L ⊓ U_β : Opens _) ≤ W)
      (Θ : SmoothForm (I₁.prod I₂) W ℝ 1) (hmem : σ t₀ ∈ W), (SmoothForm.mpullback
      (Opens.inclusion hW) (contMDiff_inclusion hW) Θ).1 (σU t₀) ![curveVelocity (I₁.prod I₂) σU
      t₀] = openOneFormSPairing Θ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ' :=
    fun hW Θ hmem ↦ by
      rw [SmoothForm.coe_mpullback, mpullback_inclusion_apply,
        openOneFormSPairing_apply_of_mem Θ _ hmem]
      have hp : Opens.inclusion hW (σU t₀) = ⟨σ t₀, hmem⟩ :=
        Subtype.ext (congrArg (Subtype.val : ↥(U_L ⊓ U_β) → M₁ × M₂) hσU_at)
      have hres := smoothForm_one_apply_congr (I := I₁.prod I₂) Θ hp
        (curveVelocity (I₁.prod I₂) σU t₀) ((tangentSpaceOpenEquiv (I := I₁.prod I₂)
        ⟨σ t₀, hmem⟩).symm (curveVelocity (I₁.prod I₂) σ t₀))
        (hvel_eq.trans (tangentSpaceOpenEquiv_symm_apply _ _).symm)
      rw [singleton_vec_eq_const] at hres; exact hres
  rw [← h_gauge (σU t₀), ContinuousAlternatingMap.sub_apply, hev_fn inf_le_right Θ_β hovβ,
    hev_fn inf_le_left Θ_L hovL] at hg_deriv; exact hg_deriv

/-- **Two-patch Wu–Yang finite-cutoff `[0, T]` defect variation theorem**. -/
theorem hasDerivAt_openWuYangTwoPatchAction_foldedCurve (ω₁ : SmoothTwoForm I₁ M₁)
    (ω₂ : SmoothTwoForm I₂ M₂) {U_L U_β : Opens (M₁ × M₂)}
    (Θ_L : SmoothForm (I₁.prod I₂) U_L ℝ 1) (Θ_β : SmoothForm (I₁.prod I₂) U_β ℝ 1)
    {g : M₁ × M₂ → ℝ} {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {S_D_time : ℝ → ℝ} {S_D_deriv t₀ τ' T : ℝ} (hτ' : 0 ≤ τ') (hT : τ' ≤ T)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂)
    (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂)
    (hg : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun x : ↥(U_L ⊓ U_β) ↦ g x.1))
    (hdΘL : mextDerivₗ (I₁.prod I₂) 1 Θ_L = SmoothForm.mpullback (Subtype.val : U_L → M₁ × M₂)
      contMDiff_subtype_val (-(ω₁.twistedProd ω₂)))
    (hdΘβ : mextDerivₗ (I₁.prod I₂) 1 Θ_β = SmoothForm.mpullback (Subtype.val : U_β → M₁ × M₂)
      contMDiff_subtype_val (-(ω₁.twistedProd ω₂)))
    (hcovL : ∀ τ ∈ Icc 0 τ', foldedCurve γ₁ γ₂ t₀ τ ∈ U_L)
    (hcovβ : ∀ τ ∈ Icc τ' T, foldedCurve γ₁ γ₂ t₀ τ ∈ U_β)
    (h_gauge : ∀ x : ↥(U_L ⊓ U_β), (SmoothForm.mpullback (Opens.inclusion inf_le_right)
      (contMDiff_inclusion inf_le_right) Θ_β).1 x - (SmoothForm.mpullback
      (Opens.inclusion inf_le_left) (contMDiff_inclusion inf_le_left) Θ_L).1 x =
      mextDeriv (RoughForm.ofFunction (I₁.prod I₂) fun y : ↥(U_L ⊓ U_β) ↦ g y.1) x)
    (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U_L) (hvan : Θ_L.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0)
    (hbdy : openOneFormSPairing Θ_β (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ T -
      (h₂ (γ₂ (t₀ + T)) - h₁ (γ₁ (t₀ - T))) = 0) (hSD : HasDerivAt S_D_time S_D_deriv t₀) :
    HasDerivAt (fun s ↦ S_D_time s + openWuYangTwoPatchAction Θ_L Θ_β g (foldedHamiltonian h₁ h₂)
        (foldedCurve γ₁ γ₂ s) 0 τ' T) (S_D_deriv + h₂ (γ₂ t₀) - h₁ (γ₁ t₀)) t₀ := by
  have h1 := hasDerivAt_openWorldlineAction_foldedCurve_bounds ω₁ ω₂ Θ_L hdΘL hτ' hγ₁ hγ₂ hh₁ hh₂
    hcovL
  have h2 := hasDerivAt_openWorldlineAction_foldedCurve_bounds ω₁ ω₂ Θ_β hdΘβ hT hγ₁ hγ₂ hh₁ hh₂
    hcovβ
  have hg_deriv := hasDerivAt_gauge_comp_sPairing Θ_L Θ_β
    ((hγ₁ _).mdifferentiableAt (by norm_num)) ((hγ₂ _).mdifferentiableAt (by norm_num)) hg
    (hcovL τ' ⟨hτ', le_rfl⟩) (hcovβ τ' ⟨le_rfl, hT⟩) h_gauge
  have h0 := openOneFormSPairing_foldedCurve_zero_eq_zero Θ_L γ₁ γ₂ hx₀ hvan
  simp only [openWuYangTwoPatchAction_def]
  refine (hSD.fun_add ((h1.fun_add h2).fun_add hg_deriv)).congr_deriv ?_
  dsimp only; rw [hbdy, h0]; simp only [add_zero, zero_sub, sub_zero]; ring

/-- **Improper `[0, ∞)` open-patch folded defect variation (`arXivV3.tex:212, 274`)**:
`d/dt₁₂ (S_D_time + ∫_{τ ≥ 0} openWorldlineIntegrand Θ H₁₂ Γ₁₂ τ) = deriv S_D_time + h₂ - h₁`. -/
theorem hasDerivAt_openDefectAction_Ici (ω₁ : SmoothTwoForm I₁ M₁) (ω₂ : SmoothTwoForm I₂ M₂)
    {U : Opens (M₁ × M₂)} (Θ : SmoothForm (I₁.prod I₂) U ℝ 1) (hdΘ : mextDerivₗ (I₁.prod I₂) 1 Θ =
      SmoothForm.mpullback (Subtype.val : U → M₁ × M₂) contMDiff_subtype_val
        (-(ω₁.twistedProd ω₂))) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {S_D_time : ℝ → ℝ} {S_D_deriv t₀ : ℝ} {u : Set ℝ} {bound : ℝ → ℝ} (hu : u ∈ 𝓝 t₀)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂)
    (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂)
    (hcov : ∀ s ∈ u, ∀ τ ∈ Ici (0 : ℝ), foldedCurve γ₁ γ₂ s τ ∈ U)
    (hF_int : IntegrableOn (fun τ ↦ openWorldlineIntegrand Θ (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ t₀) τ) (Ici 0))
    (h_bound : ∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦ openWorldlineIntegrand Θ
      (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ bound τ)
    (h_bound_int : IntegrableOn bound (Ici 0)) (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U)
    (hvan : Θ.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0)
    (h_tail : Tendsto (fun τ ↦ openOneFormSPairing Θ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2)
        t₀ τ - (h₂ (γ₂ (t₀ + τ)) - h₁ (γ₁ (t₀ - τ)))) atTop (𝓝 0))
    (hSD : HasDerivAt S_D_time S_D_deriv t₀) :
    HasDerivAt (fun s ↦ S_D_time s + ∫ τ in Ici 0, openWorldlineIntegrand Θ
        (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s) τ)
      (S_D_deriv + h₂ (γ₂ t₀) - h₁ (γ₁ t₀)) t₀ := by
  let F : ℝ → ℝ → ℝ := fun s τ ↦
    openWorldlineIntegrand Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s) τ
  let G : ℝ → ℝ := fun r ↦ openOneFormSPairing Θ
    (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ r - (h₂ (γ₂ (t₀ + r)) - h₁ (γ₁ (t₀ - r)))
  have hF_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (F s) (volume.restrict (Ici 0)) := by
    filter_upwards [hu] with s hs
    exact ContinuousOn.aestronglyMeasurable (fun τ hτ ↦
      ((contDiffAt_openWorldlineIntegrand_foldedCurve Θ hγ₁ hγ₂ hh₁ hh₂
        (hcov s hs τ hτ)).continuousAt.comp_continuousWithinAt
        (continuous_const.prodMk continuous_id).continuousWithinAt)) measurableSet_Ici
  have hF_diff : ∀ τ ∈ Ici (0 : ℝ), ∀ s ∈ u,
      HasDerivAt (fun q ↦ F q τ) (deriv (fun q ↦ F q τ) s) s := fun τ hτ s hs ↦
    let hd := (hasDerivAt_openWorldlineIntegrand_foldedCurve ω₁ ω₂ Θ hdΘ (hγ₁ _) (hγ₂ _)
      (hh₁ _) (hh₂ _) (hcov s hs τ hτ)).1
    hd.congr_deriv hd.deriv.symm
  have hG_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt G (deriv (fun s ↦ F s τ) t₀) τ := fun τ hτ ↦ by
    obtain ⟨hdF, hdG⟩ := hasDerivAt_openWorldlineIntegrand_foldedCurve ω₁ ω₂ Θ hdΘ (hγ₁ _)
      (hγ₂ _) (hh₁ _) (hh₂ _) (hcov t₀ (mem_of_mem_nhds hu) τ hτ)
    rwa [hdF.deriv]
  have hF'_meas : AEStronglyMeasurable (fun τ ↦ deriv (fun s ↦ F s τ) t₀)
      (volume.restrict (Ici 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp_continuousOn
      (continuousOn_fderiv_folded Θ hγ₁ hγ₂ hh₁ hh₂
        fun τ hτ ↦ hcov t₀ (mem_of_mem_nhds hu) τ hτ)).aestronglyMeasurable measurableSet_Ici
  obtain ⟨h_int_deriv, h_param⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hu hF_meas
    hF_int hF'_meas h_bound h_bound_int ((ae_restrict_mem measurableSet_Ici).mono fun τ hτ ↦
      hF_diff τ hτ)
  have h_eq1 : ∫ τ in Ici (0 : ℝ), deriv (fun q ↦ F q τ) t₀ = ∫ τ in Ioi (0 : ℝ), deriv G τ := by
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ (hG_deriv τ hτ.le).deriv.symm
  have h_int_G : IntegrableOn (deriv G) (Ioi 0) :=
    (show IntegrableOn (deriv G) (Ici 0) volume from
      h_int_deriv.congr ((ae_restrict_mem measurableSet_Ici).mono fun τ hτ ↦
        (hG_deriv τ hτ).deriv.symm)).mono_set Ioi_subset_Ici_self
  have h_ftc : ∫ τ in Ioi (0 : ℝ), deriv G τ = 0 - G 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun τ hτ ↦ (hG_deriv τ hτ).congr_deriv (hG_deriv τ hτ).deriv.symm) h_int_G h_tail
  rw [h_eq1, h_ftc, zero_sub] at h_param
  have hG0 : -G 0 = h₂ (γ₂ t₀) - h₁ (γ₁ t₀) := by
    dsimp only [G]; rw [openOneFormSPairing_foldedCurve_zero_eq_zero Θ γ₁ γ₂ hx₀ hvan]; simp
  rw [hG0] at h_param; exact (hSD.fun_add h_param).congr_deriv (by ring)

section FoldedActionIci
variable (ω₁ : SmoothTwoForm I₁ M₁) (ω₂ : SmoothTwoForm I₂ M₂)
  (Θ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1)
  (hdΘ : mextDerivₗ (I₁.prod I₂) 1 Θ = -(ω₁.twistedProd ω₂))
  {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₀ : ℝ} {u : Set ℝ} {bound : ℝ → ℝ}
  (hu : u ∈ 𝓝 t₀) (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂)
  (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂)
  (hF_int : IntegrableOn (fun τ ↦ worldlineIntegrand Θ (foldedHamiltonian h₁ h₂)
    (foldedCurve γ₁ γ₂ t₀) τ) (Ici 0))
  (h_bound : ∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦ worldlineIntegrand Θ
    (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ bound τ)
  (h_bound_int : IntegrableOn bound (Ici 0)) (hvan : Θ.1 (γ₁ t₀, γ₂ t₀) = 0)
  (h_tail : Tendsto (fun τ ↦ Θ.1 (foldedCurve γ₁ γ₂ t₀ τ) ![curveVelocity (I₁.prod I₂)
    (fun q ↦ foldedCurve γ₁ γ₂ q τ) t₀] - (h₂ (γ₂ (t₀ + τ)) - h₁ (γ₁ (t₀ - τ)))) atTop (𝓝 0))

include hdΘ hu hγ₁ hγ₂ hh₁ hh₂ hF_int h_bound h_bound_int hvan h_tail

/-- **Sharp improper `[0, ∞)` folded defect variation (`arXivV3.tex:212, 274`)**:
`d/dt₁₂ (foldedAction Θ (h₁ + h₂) Γ₁₂ (fun _ ↦ S_D_time t₁₂) p₁₂) = deriv S_D_time t₀ + h₂ - h₁`.
-/
theorem hasDerivAt_foldedAction_Ici {S_D_time : ℝ → ℝ} {S_D_deriv : ℝ}
    (hSD : HasDerivAt S_D_time S_D_deriv t₀) :
    HasDerivAt (fun s ↦ foldedAction Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s)
        (fun _ ↦ S_D_time s) (γ₁ s, γ₂ s)) (S_D_deriv + h₂ (γ₂ t₀) - h₁ (γ₁ t₀)) t₀ := by
  have hdΘ_top : mextDerivₗ (I₁.prod I₂) 1 (globalToTopForm Θ) = SmoothForm.mpullback
      (Subtype.val : (⊤ : Opens (M₁ × M₂)) → M₁ × M₂) contMDiff_subtype_val
      (-(ω₁.twistedProd ω₂)) := by rw [globalToTopForm, SmoothForm.mextDerivₗ_mpullback, hdΘ]
  have hvan_top : (globalToTopForm Θ).1 ⟨(γ₁ t₀, γ₂ t₀), trivial⟩ = 0 := by
    ext v; simp [globalToTopForm, hvan]; rfl
  have hweq : ∀ s, (fun τ ↦ openWorldlineIntegrand (globalToTopForm Θ) (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ s) τ) =
      fun τ ↦ worldlineIntegrand Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s) τ := fun s ↦
    funext fun τ ↦ by
      rw [worldlineIntegrand_apply, openWorldlineIntegrand_apply_of_mem _ _ _ trivial,
        globalToTopForm_apply, tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_symm_apply]
  have hsp : ∀ τ, openOneFormSPairing (globalToTopForm Θ)
      (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ = Θ.1 (foldedCurve γ₁ γ₂ t₀ τ)
        ![curveVelocity (I₁.prod I₂) (fun q ↦ foldedCurve γ₁ γ₂ q τ) t₀] := fun τ ↦ by
    rw [openOneFormSPairing_apply_of_mem _ _ trivial, globalToTopForm_apply,
      tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_symm_apply]
  simpa only [foldedAction_def, hweq] using hasDerivAt_openDefectAction_Ici ω₁ ω₂
    (globalToTopForm Θ) hdΘ_top hu hγ₁ hγ₂ hh₁ hh₂ (fun _ _ _ _ ↦ trivial)
    (by simpa only [hweq t₀] using hF_int) (by simpa only [hweq] using h_bound) h_bound_int
    trivial hvan_top (by simpa only [hsp] using h_tail) hSD

/-- **Time-independent specialization (`arXivV3.tex:212` erratum repair)**:
`dS/dt₁₂ = h₂ (γ₂ t₀) - h₁ (γ₁ t₀)`. -/
theorem hasDerivAt_foldedAction_Ici_timeIndep :
    HasDerivAt (fun s ↦ foldedAction Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s)
        (fun _ ↦ 0) (γ₁ s, γ₂ s)) (h₂ (γ₂ t₀) - h₁ (γ₁ t₀)) t₀ := by
  simpa using hasDerivAt_foldedAction_Ici ω₁ ω₂ Θ hdΘ hu hγ₁ hγ₂ hh₁ hh₂ hF_int h_bound
    h_bound_int hvan h_tail (hasDerivAt_const t₀ 0)

/-- **Topological defect condition (`eq:topdefectconditionworldline`, time-independent)**:
`dS/dt₁₂ = 0` at `t₀` iff `h₂ (γ₂ t₀) = h₁ (γ₁ t₀)`. -/
theorem hasDerivAt_foldedAction_Ici_timeIndep_iff_eq_zero :
    HasDerivAt (fun s ↦ foldedAction Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s)
        (fun _ ↦ 0) (γ₁ s, γ₂ s)) 0 t₀ ↔ h₂ (γ₂ t₀) = h₁ (γ₁ t₀) := by
  have hd := hasDerivAt_foldedAction_Ici_timeIndep ω₁ ω₂ Θ hdΘ hu hγ₁ hγ₂ hh₁ hh₂ hF_int
    h_bound h_bound_int hvan h_tail
  exact ⟨fun h0 ↦ sub_eq_zero.mp (hd.unique h0), fun heq ↦ by rwa [heq, sub_self] at hd⟩

/-- **Time-dependent topological defect condition (`arXivV3.tex:274` sharp repair)**:
`dS/dt₁₂ = 0` iff `h₂(γ₂ t₀) = h₁(γ₁ t₀) - deriv S^D₁₂ t₀`. -/
theorem hasDerivAt_foldedAction_Ici_zero_iff_timeDep {S_D_time : ℝ → ℝ}
    (hSD : DifferentiableAt ℝ S_D_time t₀) :
    HasDerivAt (fun s ↦ foldedAction Θ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ s)
        (fun _ ↦ S_D_time s) (γ₁ s, γ₂ s)) 0 t₀ ↔
      h₂ (γ₂ t₀) = h₁ (γ₁ t₀) - deriv S_D_time t₀ := by
  have hd := hasDerivAt_foldedAction_Ici ω₁ ω₂ Θ hdΘ hu hγ₁ hγ₂ hh₁ hh₂ hF_int h_bound
    h_bound_int hvan h_tail hSD.hasDerivAt
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have hz : deriv S_D_time t₀ + h₂ (γ₂ t₀) - h₁ (γ₁ t₀) = 0 := hd.unique h0; linarith
  · have hz : deriv S_D_time t₀ + h₂ (γ₂ t₀) - h₁ (γ₁ t₀) = 0 := by linarith
    rwa [hz] at hd
end FoldedActionIci

/-- **Lagrangian correspondence + matching-Hamiltonian topological defect theorem
(`arXivV3.tex:191-216`)**: produces an adapted local potential `(U_L, Θ_L)` via Weinstein's
theorem such that `dS/dt₁₂ = 0` holds for both finite cutoffs `[0, T]` and `[0, ∞)`. -/
theorem exists_adapted_potential_hasDerivAt_defectAction_zero
    [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [FiniteDimensional ℝ E₂] [I₂.Boundaryless]
    {FL HL L : Type*} [NormedAddCommGroup FL] [NormedSpace ℝ FL] [FiniteDimensional ℝ FL]
    [TopologicalSpace HL] {J : ModelWithCorners ℝ FL HL} [J.Boundaryless] [TopologicalSpace L]
    [ChartedSpace HL L] [IsManifold J ∞ L] {ω₁ : SmoothTwoForm I₁ M₁}
    {ω₂ : SmoothTwoForm I₂ M₂} (hω₁ : ω₁.IsSymplectic) (hω₂ : ω₂.IsSymplectic)
    {ι₁₂ : L → M₁ × M₂} (hι : ContMDiff J (I₁.prod I₂) ∞ ι₁₂)
    (hL : (hω₁.twistedProd hω₂).isNondegenerate.IsLagrangianMap J ι₁₂)
    {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {t₀ : ℝ} {x₀ : L}
    (hx₀_eq : ι₁₂ x₀ = (γ₁ t₀, γ₂ t₀))
    (hinj : Function.Injective (mfderiv J (I₁.prod I₂) ι₁₂ x₀)) (hh_eq : h₁ (γ₁ t₀) = h₂ (γ₂ t₀))
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂)
    (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂) :
    ∃ (U_L : Opens (M₁ × M₂)) (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U_L)
      (Θ_L : SmoothForm (I₁.prod I₂) U_L ℝ 1),
      mextDerivₗ (I₁.prod I₂) 1 Θ_L = SmoothForm.mpullback (Subtype.val : U_L → M₁ × M₂)
        contMDiff_subtype_val (-(ω₁.twistedProd ω₂)) ∧ Θ_L.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0 ∧
      (∀ᶠ x in 𝓝 x₀, ∃ hx : ι₁₂ x ∈ U_L, Θ_L.1 ⟨ι₁₂ x, hx⟩ = 0) ∧
      (∀ {T : ℝ}, 0 ≤ T → (∀ τ ∈ Icc 0 T, foldedCurve γ₁ γ₂ t₀ τ ∈ U_L) →
        (openOneFormSPairing Θ_L (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ T -
          (h₂ (γ₂ (t₀ + T)) - h₁ (γ₁ (t₀ - T))) = 0) →
        HasDerivAt (fun s ↦ openWorldlineAction Θ_L (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ s) 0 T) 0 t₀) ∧
      (∀ {u : Set ℝ} {bound : ℝ → ℝ}, u ∈ 𝓝 t₀ →
        (∀ s ∈ u, ∀ τ ∈ Ici (0 : ℝ), foldedCurve γ₁ γ₂ s τ ∈ U_L) →
        IntegrableOn (fun τ ↦ openWorldlineIntegrand Θ_L (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ t₀) τ) (Ici 0) →
        (∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦ openWorldlineIntegrand Θ_L
          (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ q) τ) s‖ ≤ bound τ) →
        IntegrableOn bound (Ici 0) → Tendsto (fun τ ↦ openOneFormSPairing Θ_L
          (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ -
          (h₂ (γ₂ (t₀ + τ)) - h₁ (γ₁ (t₀ - τ)))) atTop (𝓝 0) →
        HasDerivAt (fun s ↦ ∫ τ in Ici 0, openWorldlineIntegrand Θ_L (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ s) τ) 0 t₀) := by
  obtain ⟨U_L, hx₀', Θ_L, hdΘ_neg, hvan', hev⟩ :=
    exists_adapted_symplecticPotential_neg (hω₁.twistedProd hω₂) hι hL hinj
  have hdΘ : mextDerivₗ (I₁.prod I₂) 1 Θ_L = SmoothForm.mpullback (Subtype.val : U_L → M₁ × M₂)
      contMDiff_subtype_val (-(ω₁.twistedProd ω₂)) := by
    rw [map_neg]; exact neg_eq_iff_eq_neg.mp hdΘ_neg
  have hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U_L := hx₀_eq ▸ hx₀'
  have hvan : Θ_L.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0 := by
    rwa [show (⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ : U_L) = ⟨ι₁₂ x₀, hx₀'⟩ from Subtype.ext hx₀_eq.symm]
  refine ⟨U_L, hx₀, Θ_L, hdΘ, hvan, hev, ?_, ?_⟩
  · intro T hT hcov hbdy
    have hres := hasDerivAt_openDefectAction_Icc ω₁ ω₂ Θ_L hdΘ hT hγ₁ hγ₂ hh₁ hh₂ hcov hx₀ hvan
      hbdy (hasDerivAt_const t₀ 0)
    rw [show 0 + h₂ (γ₂ t₀) - h₁ (γ₁ t₀) = 0 from by linarith] at hres; simpa using hres
  · intro u bound hu hcov hF_int h_bound h_bound_int h_tail
    have hres := hasDerivAt_openDefectAction_Ici ω₁ ω₂ Θ_L hdΘ hu hγ₁ hγ₂ hh₁ hh₂ hcov hF_int
      h_bound h_bound_int hx₀ hvan h_tail (hasDerivAt_const t₀ 0)
    rw [show 0 + h₂ (γ₂ t₀) - h₁ (γ₁ t₀) = 0 from by linarith] at hres; simpa using hres
end FoldedDefectAndTheorems

end Papers.arxiv_2301_04143
