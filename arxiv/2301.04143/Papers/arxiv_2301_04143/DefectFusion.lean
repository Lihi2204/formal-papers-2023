module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex S. Arvanitakis, "Topological defects
   as lagrangian correspondences", arXiv:2301.04143 (v3), https://arxiv.org/abs/2301.04143v3, DOI:
   https://doi.org/10.1103/PhysRevD.107.066016. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04143.TopologicalDefect
public import Papers.arxiv_2301_04143.LagrangianCorrespondences
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Defect Fusion and Composition of Topological Defects

Formalizes the defect-fusion argument of Section 4 (`arXivV3.tex:222-258`) of
`arXiv:2301.04143v3` (`arXivV3.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_04143.twoDefectAction` and
  `Papers.arxiv_2301_04143.fusionTrickAction`: segmented two-defect worldline action on
  `(M₁, M₂, M₃)` and the five-term extension-trick rewriting (`eq:fusiontrick`), proved equal via
  `twoDefectAction_eq_fusionTrickAction` and independent of extensions of `γ₂` outside `[t₁₂, t₂₃]`
  via `twoDefectAction_eqOn_gamma₂`.
* `Papers.arxiv_2301_04143.twiceFoldedCurve`,
  `Papers.arxiv_2301_04143.twiceFoldedPotential`,
  `Papers.arxiv_2301_04143.twiceFoldedHamiltonian`: the twice-folded curve on
  `(M₁ × M₂) × (M₂ × M₃)`, its product potential and Hamiltonian, pointwise splitting
  (`worldlineIntegrand_twiceFolded_eq`), and integral identity `twoDefectAction_eq_twiceFolded_sub`
  (`arXivV3.tex:241`).
* `Papers.arxiv_2301_04143.twiceFoldedCurve_zero_eq`,
  `Papers.arxiv_2301_04143.twiceFolded_sub_eq_fusedFoldedAction`, and
  `Papers.arxiv_2301_04143.tendsto_twoDefectAction_coincidence`: `eq:twicefolded`, exact
  `γ₂`/`M₂` cancellation at `t₁₂ = t₂₃ = t₀`, coincidence limit `(t₁₂, t₂₃) → (t₀, t₀)`,
  `HasDerivAt` formulas in `t₁₂` and `t₂₃` (directly, with adapted/gauge potentials, and on open
  patches), and strict constancy when both defect derivatives vanish.
* `Papers.arxiv_2301_04143.fused_point_mem_geometricCompositionSet` and
  `Papers.arxiv_2301_04143.exists_adapted_potential_fused_topologicalDefect`: transverse
  composition of `L₁₂` and `L₂₃` to a Lagrangian correspondence `L₁₃` (`eq:lagcorrcomp`) with
  matching Hamiltonians `h₁ (γ₁ t₀) = h₃ (γ₃ t₀)` and a local Weinstein adapted potential
  yielding topological invariance for `[0, T]` and `[0, ∞)`.

## Formalization Notes

None.
-/

public noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2301_04143

open TauCeti TauCeti.Manifold

private lemma singleton_vec_eq_const {α : Type*} (v : α) : (fun _ : Fin 1 ↦ v) = ![v] :=
  funext fun i ↦ by rw [Fin.fin_one_eq_zero i]; rfl

private lemma smoothForm_one_apply_congr {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (Θ : SmoothForm I M ℝ 1) {p q : M} (hpq : p = q) (v : TangentSpace I p)
    (w : TangentSpace I q) (hvw : (v : E) = (w : E)) : Θ.1 p ![v] = Θ.1 q (fun _ ↦ w) := by
  cases hpq; have h' : v = w := hvw; rw [h', singleton_vec_eq_const]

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

private lemma worldlineIntegrand_eq_of_eventuallyEq {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (θ : SmoothForm I M ℝ 1) (h : M → ℝ)
    {γ γ' : ℝ → M} {t : ℝ} (hev : γ =ᶠ[𝓝 t] γ') :
    worldlineIntegrand θ h γ t = worldlineIntegrand θ h γ' t := by
  have hp : γ t = γ' t := hev.eq_of_nhds
  have hv : (curveVelocity I γ t : E) = (curveVelocity I γ' t : E) :=
    congrArg (fun u : TangentSpace I _ ↦ (u : E)) (Filter.EventuallyEq.curveVelocity_eq hev)
  have hf := smoothForm_one_apply_congr θ hp (curveVelocity I γ t) (curveVelocity I γ' t) hv
  rw [singleton_vec_eq_const] at hf
  rw [worldlineIntegrand_apply, worldlineIntegrand_apply, hf, hp]

private lemma worldlineAction_congr_eqOn {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : SmoothForm I M ℝ 1) (h : M → ℝ) {γ γ' : ℝ → M} {a b : ℝ}
    (h_eq : EqOn γ γ' (uIcc a b)) :
    worldlineAction θ h γ a b = worldlineAction θ h γ' a b := by
  rw [worldlineAction_def, worldlineAction_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (max a b)] with t ht hmem
  have hlt : t ∈ Ioo (min a b) (max a b) :=
    ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  have hev : γ =ᶠ[𝓝 t] γ' :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hlt) fun s hs ↦
      h_eq ⟨hs.1.le, hs.2.le⟩
  exact worldlineIntegrand_eq_of_eventuallyEq θ h hev

private lemma curveVelocity_prodMk {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {Γ₁ : ℝ → M₁} {Γ₂ : ℝ → M₂} {τ : ℝ} (h₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ Γ₁ τ)
    (h₂ : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ Γ₂ τ) :
    curveVelocity (I₁.prod I₂) (fun r ↦ (Γ₁ r, Γ₂ r)) τ =
      (tangentSpaceProdEquiv (I := I₁) (J := I₂) (Γ₁ τ, Γ₂ τ)).symm
        (curveVelocity I₁ Γ₁ τ, curveVelocity I₂ Γ₂ τ) := by
  have hp := h₁.prodMk h₂
  apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) _).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_apply]
  refine Prod.ext ?_ ?_
  · have hfst := curveVelocityWithin_map (f := Prod.fst) mdifferentiableAt_fst
      uniqueDiffWithinAt_univ hp.mdifferentiableWithinAt
    simp only [curveVelocityWithin_univ, mfderiv_fst] at hfst
    exact hfst.symm
  · have hsnd := curveVelocityWithin_map (f := Prod.snd) mdifferentiableAt_snd
      uniqueDiffWithinAt_univ hp.mdifferentiableWithinAt
    simp only [curveVelocityWithin_univ, mfderiv_snd] at hsnd
    exact hsnd.symm

private lemma continuous_worldlineIntegrand {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (θ : SmoothForm I M ℝ 1) {h : M → ℝ} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h) :
    Continuous (worldlineIntegrand θ h γ) := by
  have hθ : Continuous fun t ↦ θ.1 (γ t) ![curveVelocity I γ t] := by
    have h0 := (θ.isSmoothForm.of_le (by simp)).continuous_apply_curveVelocity hγ
    refine h0.congr fun t ↦ ?_
    rw [singleton_vec_eq_const]
  rw [worldlineIntegrand_def]
  exact hθ.sub (hh.comp hγ.continuous)

private lemma integrableOn_folded_twistedPotential {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ ∞ M₂] (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} (t : ℝ)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂)
    (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic t))
    (hi₂ : IntegrableOn (worldlineIntegrand θ₂ h₂ γ₂) (Ici t)) :
    IntegrableOn (worldlineIntegrand (twistedPotential θ₁ θ₂) (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ t)) (Ici 0) := by
  have hpre₁ : (fun τ : ℝ ↦ t - τ) ⁻¹' Iic t = Ici 0 := by ext τ; simp
  have hpre₂ : (fun τ : ℝ ↦ t + τ) ⁻¹' Ici t = Ici 0 := by ext τ; simp
  have hint₁ := hpre₁ ▸ ((volume.measurePreserving_sub_left t).integrableOn_comp_preimage
    (Homeomorph.subLeft t).measurableEmbedding).mpr hi₁
  have hint₂ := hpre₂ ▸ ((measurePreserving_add_left volume t).integrableOn_comp_preimage
    (Homeomorph.addLeft t).measurableEmbedding).mpr hi₂
  refine (hint₁.add hint₂).congr_fun (fun τ _ ↦ ?_) measurableSet_Ici
  exact (worldlineIntegrand_twistedPotential_foldedCurve θ₁ θ₂ h₁ h₂
    ((hγ₁ _).mdifferentiableAt one_ne_zero) ((hγ₂ _).mdifferentiableAt one_ne_zero)).symm

private lemma integral_Iic_add_Ici_eq_univ {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    (∫ x in Iic t, f x) + ∫ x in Ici t, f x = ∫ x, f x := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  exact intervalIntegral.integral_Iic_add_Ioi hf.integrableOn hf.integrableOn

/-! ### 1. Two-Defect Action and Extension Independence (`eq:fusiontrick`) -/

section FusionTrick

variable {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [IsManifold I₃ ∞ M₃]

/-- **Two-defect worldline action (`arXivV3.tex:231`)**:
`∫_{-∞}^{t₁₂} α₁ + ∫_{t₁₂}^{t₂₃} α₂ + ∫_{t₂₃}^{+∞} α₃`. -/
def twoDefectAction (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) (h₃ : M₃ → ℝ)
    (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (γ₃ : ℝ → M₃) (t₁₂ t₂₃ : ℝ) : ℝ :=
  improperActionIic θ₁ h₁ γ₁ t₁₂ + worldlineAction θ₂ h₂ γ₂ t₁₂ t₂₃ +
    improperActionIci θ₃ h₃ γ₃ t₂₃

/-- Defining equation for `twoDefectAction`. -/
theorem twoDefectAction_def (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) (h₃ : M₃ → ℝ)
    (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (γ₃ : ℝ → M₃) (t₁₂ t₂₃ : ℝ) :
    twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      improperActionIic θ₁ h₁ γ₁ t₁₂ + worldlineAction θ₂ h₂ γ₂ t₁₂ t₂₃ +
        improperActionIci θ₃ h₃ γ₃ t₂₃ := (rfl)

/-- **Five-term fusion-trick action (`eq:fusiontrick`, `arXivV3.tex:238`)**:
splits the intermediate segment using an arbitrary global extension `γ₂_ext` of `γ₂`. -/
def fusionTrickAction (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) (h₃ : M₃ → ℝ)
    (γ₁ : ℝ → M₁) (γ₂_ext : ℝ → M₂) (γ₃ : ℝ → M₃) (t₁₂ t₂₃ : ℝ) : ℝ :=
  improperDefectAction θ₁ θ₂ h₁ h₂ γ₁ γ₂_ext (fun _ ↦ 0) t₁₂ +
    improperDefectAction θ₂ θ₃ h₂ h₃ γ₂_ext γ₃ (fun _ ↦ 0) t₂₃ -
    ∫ t, worldlineIntegrand θ₂ h₂ γ₂_ext t

/-- Defining equation for `fusionTrickAction`. -/
theorem fusionTrickAction_def (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) (h₃ : M₃ → ℝ)
    (γ₁ : ℝ → M₁) (γ₂_ext : ℝ → M₂) (γ₃ : ℝ → M₃) (t₁₂ t₂₃ : ℝ) :
    fusionTrickAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂_ext γ₃ t₁₂ t₂₃ =
      improperDefectAction θ₁ θ₂ h₁ h₂ γ₁ γ₂_ext (fun _ ↦ 0) t₁₂ +
        improperDefectAction θ₂ θ₃ h₂ h₃ γ₂_ext γ₃ (fun _ ↦ 0) t₂₃ -
        ∫ t, worldlineIntegrand θ₂ h₂ γ₂_ext t := (rfl)

/-- **Extension independence (`arXivV3.tex:239`)**: `twoDefectAction` depends on `γ₂` only
through its values on the closed interval `[[t₁₂, t₂₃]]`. -/
theorem twoDefectAction_eqOn_gamma₂ (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ) (h₃ : M₃ → ℝ)
    (γ₁ : ℝ → M₁) {γ₂ γ₂' : ℝ → M₂} (γ₃ : ℝ → M₃) {t₁₂ t₂₃ : ℝ}
    (h_eq : EqOn γ₂ γ₂' (uIcc t₁₂ t₂₃)) :
    twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂' γ₃ t₁₂ t₂₃ := by
  rw [twoDefectAction_def, twoDefectAction_def, worldlineAction_congr_eqOn θ₂ h₂ h_eq]

/-- **Fusion-trick rewriting (`eq:fusiontrick`, `arXivV3.tex:238-239`)**: for any global
extension `γ₂_ext` agreeing with `γ₂` on `[[t₁₂, t₂₃]]` with globally integrable worldline
integrand, `twoDefectAction` equals `fusionTrickAction`. -/
theorem twoDefectAction_eq_fusionTrickAction (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (h₃ : M₃ → ℝ) (γ₁ : ℝ → M₁) {γ₂ γ₂_ext : ℝ → M₂} (γ₃ : ℝ → M₃) {t₁₂ t₂₃ : ℝ}
    (h_eq : EqOn γ₂ γ₂_ext (uIcc t₁₂ t₂₃))
    (hi₂ : Integrable (worldlineIntegrand θ₂ h₂ γ₂_ext)) :
    twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      fusionTrickAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂_ext γ₃ t₁₂ t₂₃ := by
  rw [twoDefectAction_eqOn_gamma₂ θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₃ h_eq]
  simp_rw [twoDefectAction_def, fusionTrickAction_def, improperDefectAction_def,
    worldlineAction_def, improperActionIci_def, improperActionIic_def]
  have hsplit := integral_Iic_add_Ici_eq_univ hi₂ t₂₃
  have hsub := intervalIntegral.integral_Ici_sub_Ici' (μ := volume)
    (f := worldlineIntegrand θ₂ h₂ γ₂_ext) hi₂.integrableOn hi₂.integrableOn (a := t₁₂) (b := t₂₃)
  linarith [hsplit, hsub]

/-- Ordered specialization (`t₁₂ ≤ t₂₃`) of `twoDefectAction_eq_fusionTrickAction`. -/
theorem twoDefectAction_eq_fusionTrickAction_of_le (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (h₃ : M₃ → ℝ) (γ₁ : ℝ → M₁) {γ₂ γ₂_ext : ℝ → M₂} (γ₃ : ℝ → M₃) {t₁₂ t₂₃ : ℝ}
    (hle : t₁₂ ≤ t₂₃) (h_eq : EqOn γ₂ γ₂_ext (Icc t₁₂ t₂₃))
    (hi₂ : Integrable (worldlineIntegrand θ₂ h₂ γ₂_ext)) :
    twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      fusionTrickAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂_ext γ₃ t₁₂ t₂₃ :=
  twoDefectAction_eq_fusionTrickAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₃
    ((uIcc_of_le hle).symm ▸ h_eq) hi₂

end FusionTrick

/-! ### 2. Twice-Folded Curve, Potential, and Folded Fusion Trick (`arXivV3.tex:241-250`) -/

section TwiceFolded

/-- **Twice-folded curve (`arXivV3.tex:246-248`)**:
`τ ↦ ((γ₁ (t₁₂ - τ), γ₂ (t₁₂ + τ)), (γ₂ (t₂₃ - τ), γ₃ (t₂₃ + τ)))`. -/
def twiceFoldedCurve {M₁ M₂ M₃ : Type*} (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (γ₃ : ℝ → M₃)
    (t₁₂ t₂₃ τ : ℝ) : (M₁ × M₂) × (M₂ × M₃) :=
  (foldedCurve γ₁ γ₂ t₁₂ τ, foldedCurve γ₂ γ₃ t₂₃ τ)

/-- Unapplied defining equation for `twiceFoldedCurve`. -/
theorem twiceFoldedCurve_def {M₁ M₂ M₃ : Type*} (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (γ₃ : ℝ → M₃)
    (t₁₂ t₂₃ : ℝ) :
    twiceFoldedCurve γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      fun τ ↦ (foldedCurve γ₁ γ₂ t₁₂ τ, foldedCurve γ₂ γ₃ t₂₃ τ) := (rfl)

/-- Evaluation of `twiceFoldedCurve` at `τ`. -/
@[simp] theorem twiceFoldedCurve_apply {M₁ M₂ M₃ : Type*} (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂)
    (γ₃ : ℝ → M₃) (t₁₂ t₂₃ τ : ℝ) :
    twiceFoldedCurve γ₁ γ₂ γ₃ t₁₂ t₂₃ τ =
      (foldedCurve γ₁ γ₂ t₁₂ τ, foldedCurve γ₂ γ₃ t₂₃ τ) := (rfl)

/-- **`eq:twicefolded` (`arXivV3.tex:254-255`)**: at `t₁₂ = t₂₃ = 0`,
`twiceFoldedCurve γ₁ γ₂ γ₃ 0 0 τ = ((γ₁ (-τ), γ₂ τ), (γ₂ (-τ), γ₃ τ))`. -/
theorem twiceFoldedCurve_zero_eq {M₁ M₂ M₃ : Type*} (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (γ₃ : ℝ → M₃)
    (τ : ℝ) : twiceFoldedCurve γ₁ γ₂ γ₃ 0 0 τ = ((γ₁ (-τ), γ₂ τ), (γ₂ (-τ), γ₃ τ)) := by
  rw [twiceFoldedCurve_apply, foldedCurve_apply, foldedCurve_apply, zero_sub, zero_add]

/-- At `τ = 0` and coinciding defect times `t₁₂ = t₂₃ = t₀`, `twiceFoldedCurve` evaluates to
`((γ₁ t₀, γ₂ t₀), (γ₂ t₀, γ₃ t₀))`. -/
theorem twiceFoldedCurve_at_zero_tau {M₁ M₂ M₃ : Type*} (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (γ₃ : ℝ → M₃)
    (t₀ : ℝ) : twiceFoldedCurve γ₁ γ₂ γ₃ t₀ t₀ 0 = ((γ₁ t₀, γ₂ t₀), (γ₂ t₀, γ₃ t₀)) := by
  rw [twiceFoldedCurve_apply, foldedCurve_apply, foldedCurve_apply, sub_zero, add_zero]

/-- **Twice-folded Hamiltonian (`arXivV3.tex:241`)**: `H₁₂ p.1 + H₂₃ p.2`. -/
def twiceFoldedHamiltonian {M₁ M₂ M₃ : Type*} (H₁₂ : M₁ × M₂ → ℝ) (H₂₃ : M₂ × M₃ → ℝ)
    (p : (M₁ × M₂) × (M₂ × M₃)) : ℝ :=
  H₁₂ p.1 + H₂₃ p.2

/-- Unapplied defining equation for `twiceFoldedHamiltonian`. -/
theorem twiceFoldedHamiltonian_def {M₁ M₂ M₃ : Type*} (H₁₂ : M₁ × M₂ → ℝ)
    (H₂₃ : M₂ × M₃ → ℝ) :
    twiceFoldedHamiltonian H₁₂ H₂₃ = fun p ↦ H₁₂ p.1 + H₂₃ p.2 := (rfl)

/-- Evaluation of `twiceFoldedHamiltonian` at `p`. -/
@[simp] theorem twiceFoldedHamiltonian_apply {M₁ M₂ M₃ : Type*} (H₁₂ : M₁ × M₂ → ℝ)
    (H₂₃ : M₂ × M₃ → ℝ) (p : (M₁ × M₂) × (M₂ × M₃)) :
    twiceFoldedHamiltonian H₁₂ H₂₃ p = H₁₂ p.1 + H₂₃ p.2 := (rfl)

variable {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [IsManifold I₃ ∞ M₃]

/-- **Twice-folded symplectic potential (`arXivV3.tex:241`)**:
`pr₁^* Θ₁₂ + pr₂^* Θ₂₃` on `(M₁ × M₂) × (M₂ × M₃)`. -/
def twiceFoldedPotential (Θ₁₂ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1)
    (Θ₂₃ : SmoothForm (I₂.prod I₃) (M₂ × M₃) ℝ 1) :
    SmoothForm ((I₁.prod I₂).prod (I₂.prod I₃)) ((M₁ × M₂) × (M₂ × M₃)) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst Θ₁₂ +
    SmoothForm.mpullback Prod.snd contMDiff_snd Θ₂₃

/-- Unapplied defining equation for `twiceFoldedPotential`. -/
theorem twiceFoldedPotential_def (Θ₁₂ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1)
    (Θ₂₃ : SmoothForm (I₂.prod I₃) (M₂ × M₃) ℝ 1) :
    twiceFoldedPotential Θ₁₂ Θ₂₃ =
      SmoothForm.mpullback Prod.fst contMDiff_fst Θ₁₂ +
        SmoothForm.mpullback Prod.snd contMDiff_snd Θ₂₃ := (rfl)

/-- Evaluation of `twiceFoldedPotential` on a tangent vector. -/
@[simp] theorem twiceFoldedPotential_apply (Θ₁₂ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1)
    (Θ₂₃ : SmoothForm (I₂.prod I₃) (M₂ × M₃) ℝ 1) (p : (M₁ × M₂) × (M₂ × M₃))
    (v : Fin 1 → TangentSpace ((I₁.prod I₂).prod (I₂.prod I₃)) p) :
    (twiceFoldedPotential Θ₁₂ Θ₂₃).1 p v =
      Θ₁₂.1 p.1 (fun i ↦ (tangentSpaceProdEquiv p (v i)).1) +
        Θ₂₃.1 p.2 (fun i ↦ (tangentSpaceProdEquiv p (v i)).2) := by
  simp only [tangentSpaceProdEquiv_apply, twiceFoldedPotential_def, SmoothForm.add_toRoughForm,
    Pi.add_apply, ContinuousAlternatingMap.add_apply, SmoothForm.mpullback_apply, mfderiv_fst,
    mfderiv_snd]; rfl

/-- **Pointwise splitting of the twice-folded worldline integrand (`arXivV3.tex:241`)**. -/
theorem worldlineIntegrand_twiceFolded_eq (Θ₁₂ : SmoothForm (I₁.prod I₂) (M₁ × M₂) ℝ 1)
    (Θ₂₃ : SmoothForm (I₂.prod I₃) (M₂ × M₃) ℝ 1) (H₁₂ : M₁ × M₂ → ℝ) (H₂₃ : M₂ × M₃ → ℝ)
    {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃} {t₁₂ t₂₃ τ : ℝ}
    (hγ₁ : MDifferentiableAt 𝓘(ℝ, ℝ) I₁ γ₁ (t₁₂ - τ))
    (hγ₂a : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₁₂ + τ))
    (hγ₂b : MDifferentiableAt 𝓘(ℝ, ℝ) I₂ γ₂ (t₂₃ - τ))
    (hγ₃ : MDifferentiableAt 𝓘(ℝ, ℝ) I₃ γ₃ (t₂₃ + τ)) :
    worldlineIntegrand (twiceFoldedPotential Θ₁₂ Θ₂₃) (twiceFoldedHamiltonian H₁₂ H₂₃)
        (twiceFoldedCurve γ₁ γ₂ γ₃ t₁₂ t₂₃) τ =
      worldlineIntegrand Θ₁₂ H₁₂ (foldedCurve γ₁ γ₂ t₁₂) τ +
        worldlineIntegrand Θ₂₃ H₂₃ (foldedCurve γ₂ γ₃ t₂₃) τ := by
  have h₁₂ : MDifferentiableAt 𝓘(ℝ, ℝ) (I₁.prod I₂) (foldedCurve γ₁ γ₂ t₁₂) τ :=
    (hγ₁.comp τ (differentiableAt_const t₁₂ |>.sub differentiableAt_id).mdifferentiableAt).prodMk
      (hγ₂a.comp τ (differentiableAt_const t₁₂ |>.add differentiableAt_id).mdifferentiableAt)
  have h₂₃ : MDifferentiableAt 𝓘(ℝ, ℝ) (I₂.prod I₃) (foldedCurve γ₂ γ₃ t₂₃) τ :=
    (hγ₂b.comp τ (differentiableAt_const t₂₃ |>.sub differentiableAt_id).mdifferentiableAt).prodMk
      (hγ₃.comp τ (differentiableAt_const t₂₃ |>.add differentiableAt_id).mdifferentiableAt)
  rw [worldlineIntegrand_apply, twiceFoldedPotential_apply, twiceFoldedCurve_def,
    curveVelocity_prodMk h₁₂ h₂₃]
  simp_rw [← singleton_vec_eq_const, ContinuousLinearEquiv.apply_symm_apply]
  rw [twiceFoldedHamiltonian_apply, worldlineIntegrand_apply, worldlineIntegrand_apply]
  simp_rw [singleton_vec_eq_const]
  ring

/-- **Folded fusion trick (`arXivV3.tex:241`)**: expresses `twoDefectAction` as the twice-folded
worldline integral over `[0, +∞)` minus `∫_{-∞}^{+∞} α₂(γ₂_ext)`. -/
theorem twoDefectAction_eq_twiceFolded_sub (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (h₃ : M₃ → ℝ) {γ₁ : ℝ → M₁} {γ₂ γ₂_ext : ℝ → M₂} {γ₃ : ℝ → M₃} {t₁₂ t₂₃ : ℝ}
    (h_eq : EqOn γ₂ γ₂_ext (uIcc t₁₂ t₂₃)) (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁)
    (hγ₂_ext : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂_ext) (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ₃)
    (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic t₁₂))
    (hi₂ : Integrable (worldlineIntegrand θ₂ h₂ γ₂_ext))
    (hi₃ : IntegrableOn (worldlineIntegrand θ₃ h₃ γ₃) (Ici t₂₃)) :
    twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      (∫ τ in Ici 0, worldlineIntegrand
          (twiceFoldedPotential (twistedPotential θ₁ θ₂) (twistedPotential θ₂ θ₃))
          (twiceFoldedHamiltonian (foldedHamiltonian h₁ h₂) (foldedHamiltonian h₂ h₃))
          (twiceFoldedCurve γ₁ γ₂_ext γ₃ t₁₂ t₂₃) τ) -
        ∫ t, worldlineIntegrand θ₂ h₂ γ₂_ext t := by
  rw [twoDefectAction_eq_fusionTrickAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₃ h_eq hi₂, fusionTrickAction_def]
  rw [improperDefectAction_eq_foldedAction θ₁ θ₂ (fun _ ↦ 0) t₁₂ hγ₁ hγ₂_ext hi₁ hi₂.integrableOn,
    improperDefectAction_eq_foldedAction θ₂ θ₃ (fun _ ↦ 0) t₂₃ hγ₂_ext hγ₃ hi₂.integrableOn hi₃,
    foldedAction_def, foldedAction_def, zero_add, zero_add]
  have hint₁₂ := integrableOn_folded_twistedPotential θ₁ θ₂ t₁₂ hγ₁ hγ₂_ext hi₁ hi₂.integrableOn
  have hint₂₃ := integrableOn_folded_twistedPotential θ₂ θ₃ t₂₃ hγ₂_ext hγ₃ hi₂.integrableOn hi₃
  have hsum : (∫ τ in Ici 0, worldlineIntegrand (twistedPotential θ₁ θ₂)
        (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂_ext t₁₂) τ) +
      (∫ τ in Ici 0, worldlineIntegrand (twistedPotential θ₂ θ₃)
        (foldedHamiltonian h₂ h₃) (foldedCurve γ₂_ext γ₃ t₂₃) τ) =
      ∫ τ in Ici 0, worldlineIntegrand
        (twiceFoldedPotential (twistedPotential θ₁ θ₂) (twistedPotential θ₂ θ₃))
        (twiceFoldedHamiltonian (foldedHamiltonian h₁ h₂) (foldedHamiltonian h₂ h₃))
        (twiceFoldedCurve γ₁ γ₂_ext γ₃ t₁₂ t₂₃) τ := by
    rw [← integral_add hint₁₂ hint₂₃]
    refine setIntegral_congr_fun measurableSet_Ici fun τ _ ↦ ?_
    exact (worldlineIntegrand_twiceFolded_eq (twistedPotential θ₁ θ₂) (twistedPotential θ₂ θ₃)
      (foldedHamiltonian h₁ h₂) (foldedHamiltonian h₂ h₃)
      ((hγ₁ _).mdifferentiableAt one_ne_zero) ((hγ₂_ext _).mdifferentiableAt one_ne_zero)
      ((hγ₂_ext _).mdifferentiableAt one_ne_zero) ((hγ₃ _).mdifferentiableAt one_ne_zero)).symm
  rw [hsum]

end TwiceFolded

private lemma hasDerivAt_gauge_pair {E₁ H₁ M₁ E₂ H₂ M₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {U : Opens (M₁ × M₂)} (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (Θ : SmoothForm (I₁.prod I₂) U ℝ 1) {g : M₁ × M₂ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂}
    {t₀ : ℝ} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂)
    (hg : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun x : U ↦ g x.1))
    (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U) (hvan : Θ.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0)
    (h_gauge : ∀ x : U, (SmoothForm.mpullback (Subtype.val : U → M₁ × M₂) contMDiff_subtype_val
      (twistedPotential θ₁ θ₂)).1 x - Θ.1 x =
      mextDeriv (RoughForm.ofFunction (I₁.prod I₂) fun y : U ↦ g y.1) x) :
    HasDerivAt (fun s ↦ g (γ₁ s, γ₂ s))
      (θ₂.1 (γ₂ t₀) ![curveVelocity I₂ γ₂ t₀] - θ₁.1 (γ₁ t₀) ![curveVelocity I₁ γ₁ t₀]) t₀ := by
  classical
  let σ : ℝ → M₁ × M₂ := fun s ↦ (γ₁ s, γ₂ s)
  have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (I₁.prod I₂) σ t₀ :=
    ((hγ₁ t₀).mdifferentiableAt one_ne_zero).prodMk ((hγ₂ t₀).mdifferentiableAt one_ne_zero)
  let σU : ℝ → U := fun s ↦ if hs : σ s ∈ U then ⟨σ s, hs⟩ else ⟨σ t₀, hx₀⟩
  have hev_σ : (Subtype.val : U → M₁ × M₂) ∘ σU =ᶠ[𝓝 t₀] σ := by
    filter_upwards [hσ_md.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hx₀)] with s hs
    dsimp only [Function.comp_apply, σU]; rw [dite_eq_left (show σ s ∈ U from hs)]
  have hσU_md : MDifferentiableAt 𝓘(ℝ, ℝ) (I₁.prod I₂) σU t₀ :=
    (mdifferentiableAt_subtype_val_comp_iff (I := I₁.prod I₂) (U := U) (f := σU) (x := t₀)).mp
      (hσ_md.congr_of_eventuallyEq hev_σ)
  have hg_deriv : HasDerivAt (fun s ↦ g (σ s)) (mextDeriv (RoughForm.ofFunction (I₁.prod I₂)
      fun y : U ↦ g y.1) (σU t₀) ![curveVelocity (I₁.prod I₂) σU t₀]) t₀ := by
    rw [mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    exact (hasDerivAt_comp_curve ((hg (σU t₀)).mdifferentiableAt one_ne_zero)
      (hasMFDerivAt_curveVelocity hσU_md)).congr_of_eventuallyEq
      (hev_σ.symm.mono fun s hs ↦ congrArg g hs)
  have hvel_eq := curveVelocity_openLift_eq hev_σ hσU_md
  have hσU_at : σU t₀ = ⟨σ t₀, hx₀⟩ := by dsimp only [σU]; rw [dite_eq_left hx₀]
  have hΘ0 : Θ.1 (σU t₀) ![curveVelocity (I₁.prod I₂) σU t₀] = 0 := by
    rw [hσU_at, hvan]; rfl
  have htw : (SmoothForm.mpullback (Subtype.val : U → M₁ × M₂) contMDiff_subtype_val
      (twistedPotential θ₁ θ₂)).1 (σU t₀) ![curveVelocity (I₁.prod I₂) σU t₀] =
      θ₂.1 (γ₂ t₀) ![curveVelocity I₂ γ₂ t₀] - θ₁.1 (γ₁ t₀) ![curveVelocity I₁ γ₁ t₀] := by
    rw [SmoothForm.coe_mpullback, mpullback_apply]
    have hsub : (twistedPotential θ₁ θ₂).1 (Subtype.val (σU t₀))
        ![mfderiv (I₁.prod I₂) (I₁.prod I₂) (Subtype.val : U → M₁ × M₂) (σU t₀)
          (curveVelocity (I₁.prod I₂) σU t₀)] =
        (twistedPotential θ₁ θ₂).1 (σ t₀) (fun _ ↦
          (tangentSpaceProdEquiv (I := I₁) (J := I₂) (σ t₀)).symm
            (curveVelocity I₁ γ₁ t₀, curveVelocity I₂ γ₂ t₀)) := by
      have h1 : (mfderiv (I₁.prod I₂) (I₁.prod I₂) (Subtype.val : U → M₁ × M₂) (σU t₀)
          (curveVelocity (I₁.prod I₂) σU t₀) : E₁ × E₂) =
          (curveVelocity (I₁.prod I₂) σU t₀ : E₁ × E₂) := by
        rw [mfderiv_subtype_val]; exact tangentSpaceOpenEquiv_apply _ _
      have h2 := curveVelocity_prodMk ((hγ₁ t₀).mdifferentiableAt one_ne_zero)
        ((hγ₂ t₀).mdifferentiableAt one_ne_zero)
      have h2e : (curveVelocity (I₁.prod I₂) σ t₀ : E₁ × E₂) =
          ((tangentSpaceProdEquiv (I := I₁) (J := I₂) (σ t₀)).symm
            (curveVelocity I₁ γ₁ t₀, curveVelocity I₂ γ₂ t₀) : E₁ × E₂) :=
        congrArg (fun v : TangentSpace (I₁.prod I₂) (σ t₀) ↦ (v : E₁ × E₂)) h2
      exact smoothForm_one_apply_congr (twistedPotential θ₁ θ₂)
        (congrArg (Subtype.val : U → M₁ × M₂) hσU_at) _ _ (h1.trans (hvel_eq.trans h2e))
    have hcongr : (fun j : Fin 1 ↦ mfderiv (I₁.prod I₂) (I₁.prod I₂)
        (Subtype.val : U → M₁ × M₂) (σU t₀) (![curveVelocity (I₁.prod I₂) σU t₀] j)) =
        ![mfderiv (I₁.prod I₂) (I₁.prod I₂) (Subtype.val : U → M₁ × M₂) (σU t₀)
          (curveVelocity (I₁.prod I₂) σU t₀)] :=
      funext fun j ↦ by rw [Fin.fin_one_eq_zero j]; rfl
    rw [hcongr, hsub, twistedPotential_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply, singleton_vec_eq_const]; rfl
  rw [← h_gauge (σU t₀), ContinuousAlternatingMap.sub_apply, htw, hΘ0, sub_zero] at hg_deriv
  exact hg_deriv

/-! ### 3. Coincidence Limit `t₁₂, t₂₃ → t₀`, `M₂` Cancellation, and Topological Invariance -/

section CoincidenceAndInvariance

variable {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
  {I₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  [IsManifold I₃ ∞ M₃]

/-- **Exact `M₂` / `γ₂` cancellation at `t₁₂ = t₂₃ = t₀` (`arXivV3.tex:257`)**:
the twice-folded integral minus `∫ t, α₂ t` equals the single folded action between `M₁` and `M₃`.
-/
theorem twiceFolded_sub_eq_fusedFoldedAction (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (h₃ : M₃ → ℝ) {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃} (t₀ : ℝ)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂)
    (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ₃)
    (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic t₀))
    (hi₂ : Integrable (worldlineIntegrand θ₂ h₂ γ₂))
    (hi₃ : IntegrableOn (worldlineIntegrand θ₃ h₃ γ₃) (Ici t₀)) :
    (∫ τ in Ici 0, worldlineIntegrand
          (twiceFoldedPotential (twistedPotential θ₁ θ₂) (twistedPotential θ₂ θ₃))
          (twiceFoldedHamiltonian (foldedHamiltonian h₁ h₂) (foldedHamiltonian h₂ h₃))
          (twiceFoldedCurve γ₁ γ₂ γ₃ t₀ t₀) τ) -
        ∫ t, worldlineIntegrand θ₂ h₂ γ₂ t =
      foldedAction (twistedPotential θ₁ θ₃) (foldedHamiltonian h₁ h₃)
        (foldedCurve γ₁ γ₃ t₀) (fun _ ↦ 0) (γ₁ t₀, γ₃ t₀) := by
  have htf := twoDefectAction_eq_twiceFolded_sub θ₁ θ₂ θ₃ h₁ h₂ h₃ (γ₂ := γ₂) (γ₂_ext := γ₂)
    (t₁₂ := t₀) (t₂₃ := t₀) (eqOn_refl γ₂ _) hγ₁ hγ₂ hγ₃ hi₁ hi₂ hi₃
  rw [← htf, twoDefectAction_def, worldlineAction_def, intervalIntegral.integral_same, add_zero]
  have hid := improperDefectAction_eq_foldedAction θ₁ θ₃ (fun _ ↦ 0) t₀ hγ₁ hγ₃ hi₁ hi₃
  rw [improperDefectAction_def, zero_add] at hid
  exact hid

/-- **Coincidence limit (`arXivV3.tex:234, 252-257`)**: as `(t₁₂, t₂₃) → (t₀, t₀)`,
`twoDefectAction` converges to the fused defect action `improperDefectAction θ₁ θ₃ ... t₀`. -/
theorem tendsto_twoDefectAction_coincidence (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (h₃ : M₃ → ℝ) (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (γ₃ : ℝ → M₃) (t₀ : ℝ)
    (hi₁ : Integrable (worldlineIntegrand θ₁ h₁ γ₁))
    (hi₂ : Integrable (worldlineIntegrand θ₂ h₂ γ₂))
    (hi₃ : Integrable (worldlineIntegrand θ₃ h₃ γ₃)) :
    Tendsto (fun p : ℝ × ℝ ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ p.1 p.2)
      (𝓝 (t₀, t₀)) (𝓝 (improperDefectAction θ₁ θ₃ h₁ h₃ γ₁ γ₃ (fun _ ↦ 0) t₀)) := by
  have hc₁ : ContinuousAt (fun b ↦ ∫ t in Iic b, worldlineIntegrand θ₁ h₁ γ₁ t) t₀ :=
    (hi₁.integrableOn (s := Iic (t₀ + 1))).continuousOn_Iic_primitive_Iic.continuousAt
      (Iic_mem_nhds (by linarith))
  have hc₂ : ContinuousAt (fun b ↦ ∫ t in Iic b, worldlineIntegrand θ₂ h₂ γ₂ t) t₀ :=
    (hi₂.integrableOn (s := Iic (t₀ + 1))).continuousOn_Iic_primitive_Iic.continuousAt
      (Iic_mem_nhds (by linarith))
  have hc₃ : ContinuousAt (fun a ↦ ∫ t in Ici a, worldlineIntegrand θ₃ h₃ γ₃ t) t₀ :=
    (hi₃.integrableOn (s := Ici (t₀ - 1))).continuousOn_Ici_primitive_Ici.continuousAt
      (Ici_mem_nhds (by linarith))
  have h1 : Tendsto (fun p : ℝ × ℝ ↦ improperActionIic θ₁ h₁ γ₁ p.1) (𝓝 (t₀, t₀))
      (𝓝 (improperActionIic θ₁ h₁ γ₁ t₀)) := by
    simp_rw [improperActionIic_def]
    exact hc₁.tendsto.comp continuous_fst.continuousAt.tendsto
  have h2_eq : (fun p : ℝ × ℝ ↦ worldlineAction θ₂ h₂ γ₂ p.1 p.2) =
      fun p : ℝ × ℝ ↦ (∫ t in Iic p.2, worldlineIntegrand θ₂ h₂ γ₂ t) -
        ∫ t in Iic p.1, worldlineIntegrand θ₂ h₂ γ₂ t := funext fun p ↦ by
    rw [worldlineAction_def]
    exact (intervalIntegral.integral_Iic_sub_Iic hi₂.integrableOn hi₂.integrableOn).symm
  have h2 : Tendsto (fun p : ℝ × ℝ ↦ worldlineAction θ₂ h₂ γ₂ p.1 p.2) (𝓝 (t₀, t₀)) (𝓝 0) := by
    rw [h2_eq, ← sub_self (∫ t in Iic t₀, worldlineIntegrand θ₂ h₂ γ₂ t)]
    exact (hc₂.tendsto.comp continuous_snd.continuousAt.tendsto).sub
      (hc₂.tendsto.comp continuous_fst.continuousAt.tendsto)
  have h3 : Tendsto (fun p : ℝ × ℝ ↦ improperActionIci θ₃ h₃ γ₃ p.2) (𝓝 (t₀, t₀))
      (𝓝 (improperActionIci θ₃ h₃ γ₃ t₀)) := by
    simp_rw [improperActionIci_def]
    exact hc₃.tendsto.comp continuous_snd.continuousAt.tendsto
  have hlim : improperActionIic θ₁ h₁ γ₁ t₀ + 0 + improperActionIci θ₃ h₃ γ₃ t₀ =
      improperDefectAction θ₁ θ₃ h₁ h₃ γ₁ γ₃ (fun _ ↦ 0) t₀ := by
    rw [improperDefectAction_def]; ring
  rw [← hlim]
  exact ((h1.add h2).add h3).congr fun p ↦ (twoDefectAction_def _ _ _ _ _ _ _ _ _ _ _).symm

/-- Coincidence limit of `twoDefectAction` targeting `foldedAction` when `γ₁, γ₃` are `C¹`. -/
theorem tendsto_twoDefectAction_coincidence_foldedAction (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (h₃ : M₃ → ℝ) {γ₁ : ℝ → M₁} (γ₂ : ℝ → M₂) {γ₃ : ℝ → M₃} (t₀ : ℝ)
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ₃)
    (hi₁ : Integrable (worldlineIntegrand θ₁ h₁ γ₁))
    (hi₂ : Integrable (worldlineIntegrand θ₂ h₂ γ₂))
    (hi₃ : Integrable (worldlineIntegrand θ₃ h₃ γ₃)) :
    Tendsto (fun p : ℝ × ℝ ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ p.1 p.2)
      (𝓝 (t₀, t₀)) (𝓝 (foldedAction (twistedPotential θ₁ θ₃) (foldedHamiltonian h₁ h₃)
        (foldedCurve γ₁ γ₃ t₀) (fun _ ↦ 0) (γ₁ t₀, γ₃ t₀))) := by
  rw [← improperDefectAction_eq_foldedAction θ₁ θ₃ (fun _ ↦ 0) t₀ hγ₁ hγ₃ hi₁.integrableOn
    hi₃.integrableOn]
  exact tendsto_twoDefectAction_coincidence θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₀ hi₁ hi₂ hi₃

/-- Derivative of `improperActionIic` with respect to its upper endpoint via FTC. -/
theorem hasDerivAt_improperActionIic {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : SmoothForm I M ℝ 1) {h : M → ℝ} {γ : ℝ → M} {t₀ a : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h)
    (hi : IntegrableOn (worldlineIntegrand θ h γ) (Iic a)) (hta : t₀ < a) :
    HasDerivAt (fun s ↦ improperActionIic θ h γ s) (worldlineIntegrand θ h γ t₀) t₀ := by
  have hc := continuous_worldlineIntegrand θ hγ hh
  have hd := intervalIntegral.integral_hasDerivAt_right (a := t₀) (b := t₀)
    (hc.intervalIntegrable t₀ t₀) (hc.stronglyMeasurableAtFilter volume (𝓝 t₀)) hc.continuousAt
  refine (hd.const_add (improperActionIic θ h γ t₀)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hta] with s hs
  rw [improperActionIic_def, improperActionIic_def]
  have hs_int : IntegrableOn (worldlineIntegrand θ h γ) (Iic s) :=
    hi.mono_set (Iic_subset_Iic.2 (le_of_lt hs))
  have ht_int : IntegrableOn (worldlineIntegrand θ h γ) (Iic t₀) :=
    hi.mono_set (Iic_subset_Iic.2 (le_of_lt hta))
  linarith [intervalIntegral.integral_Iic_sub_Iic ht_int hs_int]

/-- Derivative of `improperActionIci` with respect to its lower endpoint via FTC. -/
theorem hasDerivAt_improperActionIci {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (θ : SmoothForm I M ℝ 1) {h : M → ℝ} {γ : ℝ → M} {t₀ a : ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (hh : Continuous h)
    (hi : IntegrableOn (worldlineIntegrand θ h γ) (Ici a)) (hat : a < t₀) :
    HasDerivAt (fun s ↦ improperActionIci θ h γ s) (-worldlineIntegrand θ h γ t₀) t₀ := by
  have hc := continuous_worldlineIntegrand θ hγ hh
  have hd := intervalIntegral.integral_hasDerivAt_right (a := t₀) (b := t₀)
    (hc.intervalIntegrable t₀ t₀) (hc.stronglyMeasurableAtFilter volume (𝓝 t₀)) hc.continuousAt
  refine (hd.const_sub (improperActionIci θ h γ t₀)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hat] with s hs
  rw [improperActionIci_def, improperActionIci_def]
  have hs_int : IntegrableOn (worldlineIntegrand θ h γ) (Ici s) :=
    hi.mono_set (Ici_subset_Ici.2 (le_of_lt hs))
  have ht_int : IntegrableOn (worldlineIntegrand θ h γ) (Ici t₀) :=
    hi.mono_set (Ici_subset_Ici.2 (le_of_lt hat))
  linarith [intervalIntegral.integral_Ici_sub_Ici' ht_int hs_int]

/-- Exact derivative of `twoDefectAction` with respect to `t₁₂` via FTC. -/
theorem hasDerivAt_twoDefectAction_fst (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} (h₃ : M₃ → ℝ)
    {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} (γ₃ : ℝ → M₃) {t₀ t₂₃ a : ℝ}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂)
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic a)) (hta : t₀ < a) :
    HasDerivAt (fun s ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ s t₂₃)
      (worldlineIntegrand θ₁ h₁ γ₁ t₀ - worldlineIntegrand θ₂ h₂ γ₂ t₀) t₀ := by
  have hc₂ := continuous_worldlineIntegrand θ₂ hγ₂ hh₂
  have hd₁ := hasDerivAt_improperActionIic θ₁ hγ₁ hh₁ hi₁ hta
  have hd₂ := intervalIntegral.integral_hasDerivAt_left (a := t₀) (b := t₂₃)
    (hc₂.intervalIntegrable t₀ t₂₃) (hc₂.stronglyMeasurableAtFilter volume (𝓝 t₀)) hc₂.continuousAt
  have hd := (hd₁.add hd₂).add (hasDerivAt_const t₀ (improperActionIci θ₃ h₃ γ₃ t₂₃))
  refine hd.congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, twoDefectAction_def, worldlineAction_def]

/-- Exact derivative of `twoDefectAction` with respect to `t₂₃` via FTC. -/
theorem hasDerivAt_twoDefectAction_snd (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1)
    (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) {h₂ : M₂ → ℝ} {h₃ : M₃ → ℝ}
    (γ₁ : ℝ → M₁) {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃} {t₁₂ t₀ a : ℝ}
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂) (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ₃)
    (hh₂ : Continuous h₂) (hh₃ : Continuous h₃)
    (hi₃ : IntegrableOn (worldlineIntegrand θ₃ h₃ γ₃) (Ici a)) (hat : a < t₀) :
    HasDerivAt (fun s ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ s)
      (worldlineIntegrand θ₂ h₂ γ₂ t₀ - worldlineIntegrand θ₃ h₃ γ₃ t₀) t₀ := by
  have hc₂ := continuous_worldlineIntegrand θ₂ hγ₂ hh₂
  have hd₂ := intervalIntegral.integral_hasDerivAt_right (a := t₁₂) (b := t₀)
    (hc₂.intervalIntegrable t₁₂ t₀) (hc₂.stronglyMeasurableAtFilter volume (𝓝 t₀)) hc₂.continuousAt
  have hd₃ := hasDerivAt_improperActionIci θ₃ hγ₃ hh₃ hi₃ hat
  have hd := ((hasDerivAt_const t₀ (improperActionIic θ₁ h₁ γ₁ t₁₂)).add hd₂).add hd₃
  refine hd.congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, twoDefectAction_def, worldlineAction_def]

/-- When `twistedPotential θ₁ θ₂` vanishes at `(γ₁ t₀, γ₂ t₀)` (adapted potential at the first
defect), the `t₁₂`-derivative of `twoDefectAction` equals `h₂ (γ₂ t₀) - h₁ (γ₁ t₀)`. -/
theorem hasDerivAt_twoDefectAction_fst_of_twistedPotential_eq_zero
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1)
    {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} (h₃ : M₃ → ℝ) {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} (γ₃ : ℝ → M₃)
    {t₀ t₂₃ a : ℝ} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂)
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic a)) (hta : t₀ < a)
    (hvan : (twistedPotential θ₁ θ₂).1 (γ₁ t₀, γ₂ t₀) = 0) :
    HasDerivAt (fun s ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ s t₂₃)
      (h₂ (γ₂ t₀) - h₁ (γ₁ t₀)) t₀ := by
  have hd := hasDerivAt_twoDefectAction_fst θ₁ θ₂ θ₃ h₃ γ₃ (t₂₃ := t₂₃) hγ₁ hγ₂ hh₁ hh₂ hi₁ hta
  have hv := congrArg (fun η ↦ η (fun _ ↦ (tangentSpaceProdEquiv (γ₁ t₀, γ₂ t₀)).symm
    (curveVelocity I₁ γ₁ t₀, curveVelocity I₂ γ₂ t₀))) hvan
  rw [twistedPotential_apply] at hv
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply] at hv
  have h12 : worldlineIntegrand θ₁ h₁ γ₁ t₀ - worldlineIntegrand θ₂ h₂ γ₂ t₀ =
      h₂ (γ₂ t₀) - h₁ (γ₁ t₀) := by
    rw [worldlineIntegrand_apply, worldlineIntegrand_apply]
    simp_rw [singleton_vec_eq_const] at hv
    linarith
  rwa [h12] at hd

/-- When `twistedPotential θ₂ θ₃` vanishes at `(γ₂ t₀, γ₃ t₀)` (adapted potential at the second
defect), the `t₂₃`-derivative of `twoDefectAction` equals `h₃ (γ₃ t₀) - h₂ (γ₂ t₀)`. -/
theorem hasDerivAt_twoDefectAction_snd_of_twistedPotential_eq_zero
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1)
    (h₁ : M₁ → ℝ) {h₂ : M₂ → ℝ} {h₃ : M₃ → ℝ} (γ₁ : ℝ → M₁) {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃}
    {t₁₂ t₀ a : ℝ} (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂) (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ₃)
    (hh₂ : Continuous h₂) (hh₃ : Continuous h₃)
    (hi₃ : IntegrableOn (worldlineIntegrand θ₃ h₃ γ₃) (Ici a)) (hat : a < t₀)
    (hvan : (twistedPotential θ₂ θ₃).1 (γ₂ t₀, γ₃ t₀) = 0) :
    HasDerivAt (fun s ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ s)
      (h₃ (γ₃ t₀) - h₂ (γ₂ t₀)) t₀ := by
  have hd := hasDerivAt_twoDefectAction_snd θ₁ θ₂ θ₃ h₁ γ₁ (t₁₂ := t₁₂) hγ₂ hγ₃ hh₂ hh₃ hi₃ hat
  have hv := congrArg (fun η ↦ η (fun _ ↦ (tangentSpaceProdEquiv (γ₂ t₀, γ₃ t₀)).symm
    (curveVelocity I₂ γ₂ t₀, curveVelocity I₃ γ₃ t₀))) hvan
  rw [twistedPotential_apply] at hv
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply] at hv
  have h23 : worldlineIntegrand θ₂ h₂ γ₂ t₀ - worldlineIntegrand θ₃ h₃ γ₃ t₀ =
      h₃ (γ₃ t₀) - h₂ (γ₂ t₀) := by
    rw [worldlineIntegrand_apply, worldlineIntegrand_apply]
    simp_rw [singleton_vec_eq_const] at hv
    linarith
  rwa [h23] at hd

/-- When `twistedPotential θ₁ θ₂` agrees with an adapted potential `Θ₁₂` modulo `d g₁₂` near
`(γ₁ t₀, γ₂ t₀)`, adding the defect term `g₁₂ (γ₁ s, γ₂ s)` makes the `t₁₂`-derivative equal
`h₂ (γ₂ t₀) - h₁ (γ₁ t₀)`. -/
theorem hasDerivAt_twoDefectAction_fst_of_gauge {U₁₂ : Opens (M₁ × M₂)}
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1)
    (Θ₁₂ : SmoothForm (I₁.prod I₂) U₁₂ ℝ 1) {g₁₂ : M₁ × M₂ → ℝ}
    {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} (h₃ : M₃ → ℝ) {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} (γ₃ : ℝ → M₃)
    {t₀ t₂₃ a : ℝ} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂)
    (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic a)) (hta : t₀ < a)
    (hg : ContMDiff (I₁.prod I₂) 𝓘(ℝ) 1 (fun x : U₁₂ ↦ g₁₂ x.1))
    (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U₁₂) (hvan : Θ₁₂.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0)
    (h_gauge : ∀ x : U₁₂, (SmoothForm.mpullback (Subtype.val : U₁₂ → M₁ × M₂)
      contMDiff_subtype_val (twistedPotential θ₁ θ₂)).1 x - Θ₁₂.1 x =
      mextDeriv (RoughForm.ofFunction (I₁.prod I₂) fun y : U₁₂ ↦ g₁₂ y.1) x) :
    HasDerivAt (fun s ↦ g₁₂ (γ₁ s, γ₂ s) +
        twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ s t₂₃)
      (h₂ (γ₂ t₀) - h₁ (γ₁ t₀)) t₀ := by
  have hd1 := hasDerivAt_gauge_pair θ₁ θ₂ Θ₁₂ hγ₁ hγ₂ hg hx₀ hvan h_gauge
  have hd2 := hasDerivAt_twoDefectAction_fst θ₁ θ₂ θ₃ h₃ γ₃ (t₂₃ := t₂₃) hγ₁ hγ₂ hh₁ hh₂ hi₁ hta
  refine (hd1.add hd2).congr_deriv ?_
  rw [worldlineIntegrand_apply, worldlineIntegrand_apply]; ring

/-- When `twistedPotential θ₂ θ₃` agrees with an adapted potential `Θ₂₃` modulo `d g₂₃` near
`(γ₂ t₀, γ₃ t₀)`, adding `g₂₃ (γ₂ s, γ₃ s)` makes the `t₂₃`-derivative equal
`h₃ (γ₃ t₀) - h₂ (γ₂ t₀)`. -/
theorem hasDerivAt_twoDefectAction_snd_of_gauge {U₂₃ : Opens (M₂ × M₃)}
    (θ₁ : SmoothForm I₁ M₁ ℝ 1) (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1)
    (Θ₂₃ : SmoothForm (I₂.prod I₃) U₂₃ ℝ 1) {g₂₃ : M₂ × M₃ → ℝ}
    (h₁ : M₁ → ℝ) {h₂ : M₂ → ℝ} {h₃ : M₃ → ℝ} (γ₁ : ℝ → M₁) {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃}
    {t₁₂ t₀ a : ℝ} (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂) (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ₃)
    (hh₂ : Continuous h₂) (hh₃ : Continuous h₃)
    (hi₃ : IntegrableOn (worldlineIntegrand θ₃ h₃ γ₃) (Ici a)) (hat : a < t₀)
    (hg : ContMDiff (I₂.prod I₃) 𝓘(ℝ) 1 (fun x : U₂₃ ↦ g₂₃ x.1))
    (hx₀ : (γ₂ t₀, γ₃ t₀) ∈ U₂₃) (hvan : Θ₂₃.1 ⟨(γ₂ t₀, γ₃ t₀), hx₀⟩ = 0)
    (h_gauge : ∀ x : U₂₃, (SmoothForm.mpullback (Subtype.val : U₂₃ → M₂ × M₃)
      contMDiff_subtype_val (twistedPotential θ₂ θ₃)).1 x - Θ₂₃.1 x =
      mextDeriv (RoughForm.ofFunction (I₂.prod I₃) fun y : U₂₃ ↦ g₂₃ y.1) x) :
    HasDerivAt (fun s ↦ g₂₃ (γ₂ s, γ₃ s) +
        twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ s)
      (h₃ (γ₃ t₀) - h₂ (γ₂ t₀)) t₀ := by
  have hd1 := hasDerivAt_gauge_pair θ₂ θ₃ Θ₂₃ hγ₂ hγ₃ hg hx₀ hvan h_gauge
  have hd2 := hasDerivAt_twoDefectAction_snd θ₁ θ₂ θ₃ h₁ γ₁ (t₁₂ := t₁₂) hγ₂ hγ₃ hh₂ hh₃ hi₃ hat
  refine (hd1.add hd2).congr_deriv ?_
  rw [worldlineIntegrand_apply, worldlineIntegrand_apply]; ring

/-- Open-patch `t₁₂`-variation for the folded two-defect action equals `h₂ (γ₂ t₀) - h₁ (γ₁ t₀)`.
-/
theorem hasDerivAt_openTwoDefectFoldedAction_fst (ω₁ : SmoothTwoForm I₁ M₁)
    (ω₂ : SmoothTwoForm I₂ M₂) {U₁₂ : Opens (M₁ × M₂)} {U₂₃ : Opens (M₂ × M₃)}
    (Θ₁₂ : SmoothForm (I₁.prod I₂) U₁₂ ℝ 1) (Θ₂₃ : SmoothForm (I₂.prod I₃) U₂₃ ℝ 1)
    (hdΘ₁₂ : mextDerivₗ (I₁.prod I₂) 1 Θ₁₂ = SmoothForm.mpullback
      (Subtype.val : U₁₂ → M₁ × M₂) contMDiff_subtype_val (-(ω₁.twistedProd ω₂)))
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} (h₃ : M₃ → ℝ)
    {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} (γ₃ : ℝ → M₃) {t₀ t₂₃ : ℝ} {u : Set ℝ} {bound : ℝ → ℝ}
    (hu : u ∈ 𝓝 t₀) (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂)
    (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂)
    (hcov : ∀ s ∈ u, ∀ τ ∈ Ici (0 : ℝ), foldedCurve γ₁ γ₂ s τ ∈ U₁₂)
    (hF_int : IntegrableOn (fun τ ↦ openWorldlineIntegrand Θ₁₂ (foldedHamiltonian h₁ h₂)
      (foldedCurve γ₁ γ₂ t₀) τ) (Ici 0))
    (h_bound : ∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦
      openWorldlineIntegrand Θ₁₂ (foldedHamiltonian h₁ h₂) (foldedCurve γ₁ γ₂ q) τ) s‖ ≤
      bound τ)
    (h_bound_int : IntegrableOn bound (Ici 0)) (hx₀ : (γ₁ t₀, γ₂ t₀) ∈ U₁₂)
    (hvan : Θ₁₂.1 ⟨(γ₁ t₀, γ₂ t₀), hx₀⟩ = 0)
    (h_tail : Tendsto (fun τ ↦ openOneFormSPairing Θ₁₂
      (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₂ z.1 z.2) t₀ τ -
      (h₂ (γ₂ (t₀ + τ)) - h₁ (γ₁ (t₀ - τ)))) atTop (𝓝 0)) :
    HasDerivAt (fun s ↦
        (∫ τ in Ici 0, openWorldlineIntegrand Θ₁₂ (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ s) τ) +
        (∫ τ in Ici 0, openWorldlineIntegrand Θ₂₃ (foldedHamiltonian h₂ h₃)
          (foldedCurve γ₂ γ₃ t₂₃) τ) -
        ∫ t, worldlineIntegrand θ₂ h₂ γ₂ t)
      (h₂ (γ₂ t₀) - h₁ (γ₁ t₀)) t₀ := by
  have hd := hasDerivAt_openDefectAction_Ici ω₁ ω₂ Θ₁₂ hdΘ₁₂ hu hγ₁ hγ₂ hh₁ hh₂ hcov hF_int
    h_bound h_bound_int hx₀ hvan h_tail (hasDerivAt_const t₀ 0)
  simp only [zero_add] at hd
  exact ((hd.add (hasDerivAt_const t₀ _)).sub (hasDerivAt_const t₀ _)).congr_deriv (by ring)

/-- Open-patch `t₂₃`-variation for the folded two-defect action equals `h₃ (γ₃ t₀) - h₂ (γ₂ t₀)`.
-/
theorem hasDerivAt_openTwoDefectFoldedAction_snd (ω₂ : SmoothTwoForm I₂ M₂)
    (ω₃ : SmoothTwoForm I₃ M₃) {U₁₂ : Opens (M₁ × M₂)} {U₂₃ : Opens (M₂ × M₃)}
    (Θ₁₂ : SmoothForm (I₁.prod I₂) U₁₂ ℝ 1) (Θ₂₃ : SmoothForm (I₂.prod I₃) U₂₃ ℝ 1)
    (hdΘ₂₃ : mextDerivₗ (I₂.prod I₃) 1 Θ₂₃ = SmoothForm.mpullback
      (Subtype.val : U₂₃ → M₂ × M₃) contMDiff_subtype_val (-(ω₂.twistedProd ω₃)))
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (h₁ : M₁ → ℝ) {h₂ : M₂ → ℝ} {h₃ : M₃ → ℝ}
    (γ₁ : ℝ → M₁) {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃} {t₁₂ t₀ : ℝ} {u : Set ℝ} {bound : ℝ → ℝ}
    (hu : u ∈ 𝓝 t₀) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 2 γ₂) (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 2 γ₃)
    (hh₂ : ContMDiff I₂ 𝓘(ℝ) 1 h₂) (hh₃ : ContMDiff I₃ 𝓘(ℝ) 1 h₃)
    (hcov : ∀ s ∈ u, ∀ τ ∈ Ici (0 : ℝ), foldedCurve γ₂ γ₃ s τ ∈ U₂₃)
    (hF_int : IntegrableOn (fun τ ↦ openWorldlineIntegrand Θ₂₃ (foldedHamiltonian h₂ h₃)
      (foldedCurve γ₂ γ₃ t₀) τ) (Ici 0))
    (h_bound : ∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦
      openWorldlineIntegrand Θ₂₃ (foldedHamiltonian h₂ h₃) (foldedCurve γ₂ γ₃ q) τ) s‖ ≤
      bound τ)
    (h_bound_int : IntegrableOn bound (Ici 0)) (hx₀ : (γ₂ t₀, γ₃ t₀) ∈ U₂₃)
    (hvan : Θ₂₃.1 ⟨(γ₂ t₀, γ₃ t₀), hx₀⟩ = 0)
    (h_tail : Tendsto (fun τ ↦ openOneFormSPairing Θ₂₃
      (fun z : ℝ × ℝ ↦ foldedCurve γ₂ γ₃ z.1 z.2) t₀ τ -
      (h₃ (γ₃ (t₀ + τ)) - h₂ (γ₂ (t₀ - τ)))) atTop (𝓝 0)) :
    HasDerivAt (fun s ↦
        (∫ τ in Ici 0, openWorldlineIntegrand Θ₁₂ (foldedHamiltonian h₁ h₂)
          (foldedCurve γ₁ γ₂ t₁₂) τ) +
        (∫ τ in Ici 0, openWorldlineIntegrand Θ₂₃ (foldedHamiltonian h₂ h₃)
          (foldedCurve γ₂ γ₃ s) τ) -
        ∫ t, worldlineIntegrand θ₂ h₂ γ₂ t)
      (h₃ (γ₃ t₀) - h₂ (γ₂ t₀)) t₀ := by
  have hd := hasDerivAt_openDefectAction_Ici ω₂ ω₃ Θ₂₃ hdΘ₂₃ hu hγ₂ hγ₃ hh₂ hh₃ hcov hF_int
    h_bound h_bound_int hx₀ hvan h_tail (hasDerivAt_const t₀ 0)
  simp only [zero_add] at hd
  exact (((hasDerivAt_const t₀ _).add hd).sub (hasDerivAt_const t₀ _)).congr_deriv (by ring)

/-- **Topological invariance of `twoDefectAction`**: whenever both partial derivatives in `t₁₂`
and `t₂₃` vanish identically on `ℝ`, `twoDefectAction` is strictly constant in `(t₁₂, t₂₃)` and
equals `improperDefectAction θ₁ θ₃ ... t₀` for all `t₁₂, t₂₃, t₀`. -/
theorem twoDefectAction_eq_const_of_hasDerivAt_zero (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (h₃ : M₃ → ℝ) (γ₁ : ℝ → M₁) (γ₂ : ℝ → M₂) (γ₃ : ℝ → M₃)
    (hd₁ : ∀ t₁₂ t₂₃ : ℝ,
      HasDerivAt (fun s ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ s t₂₃) 0 t₁₂)
    (hd₂ : ∀ t₁₂ t₂₃ : ℝ,
      HasDerivAt (fun s ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ s) 0 t₂₃)
    (t₁₂ t₂₃ t₀ : ℝ) :
    twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      improperDefectAction θ₁ θ₃ h₁ h₃ γ₁ γ₃ (fun _ ↦ 0) t₀ := by
  have hc₁ : twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₀ t₂₃ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hd₁ s t₂₃).differentiableAt)
      (fun s ↦ (hd₁ s t₂₃).deriv) t₁₂ t₀
  have hc₂ : twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₀ t₂₃ =
      twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₀ t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hd₂ t₀ s).differentiableAt)
      (fun s ↦ (hd₂ t₀ s).deriv) t₂₃ t₀
  rw [hc₁, hc₂, twoDefectAction_def, improperDefectAction_def, worldlineAction_def,
    intervalIntegral.integral_same, add_zero, zero_add]

/-- Topological invariance of `twoDefectAction` targeting `foldedAction` when `γ₁, γ₃` are `C¹`. -/
theorem twoDefectAction_eq_foldedAction_of_hasDerivAt_zero (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) (h₁ : M₁ → ℝ) (h₂ : M₂ → ℝ)
    (h₃ : M₃ → ℝ) {γ₁ : ℝ → M₁} (γ₂ : ℝ → M₂) {γ₃ : ℝ → M₃}
    (hd₁ : ∀ t₁₂ t₂₃ : ℝ,
      HasDerivAt (fun s ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ s t₂₃) 0 t₁₂)
    (hd₂ : ∀ t₁₂ t₂₃ : ℝ,
      HasDerivAt (fun s ↦ twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ s) 0 t₂₃)
    (t₁₂ t₂₃ t₀ : ℝ) (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ₃)
    (hi₁ : IntegrableOn (worldlineIntegrand θ₁ h₁ γ₁) (Iic t₀))
    (hi₃ : IntegrableOn (worldlineIntegrand θ₃ h₃ γ₃) (Ici t₀)) :
    twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      foldedAction (twistedPotential θ₁ θ₃) (foldedHamiltonian h₁ h₃)
        (foldedCurve γ₁ γ₃ t₀) (fun _ ↦ 0) (γ₁ t₀, γ₃ t₀) := by
  rw [twoDefectAction_eq_const_of_hasDerivAt_zero θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ hd₁ hd₂ t₁₂ t₂₃ t₀]
  exact improperDefectAction_eq_foldedAction θ₁ θ₃ (fun _ ↦ 0) t₀ hγ₁ hγ₃ hi₁ hi₃

/-- Under globally adapted potentials (`twistedPotential θ₁ θ₂ = 0` and
`twistedPotential θ₂ θ₃ = 0` along the curves) and matching Hamiltonians, `twoDefectAction` is
strictly independent of `(t₁₂, t₂₃)` and equals the fused `foldedAction` at any `t₀`. -/
theorem twoDefectAction_eq_foldedAction_of_adapted_matching (θ₁ : SmoothForm I₁ M₁ ℝ 1)
    (θ₂ : SmoothForm I₂ M₂ ℝ 1) (θ₃ : SmoothForm I₃ M₃ ℝ 1) {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ}
    {h₃ : M₃ → ℝ} {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I₂ 1 γ₂)
    (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 1 γ₃) (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (hh₃ : Continuous h₃) (hi₁ : Integrable (worldlineIntegrand θ₁ h₁ γ₁))
    (hi₃ : Integrable (worldlineIntegrand θ₃ h₃ γ₃))
    (hvan₁₂ : ∀ t, (twistedPotential θ₁ θ₂).1 (γ₁ t, γ₂ t) = 0)
    (hvan₂₃ : ∀ t, (twistedPotential θ₂ θ₃).1 (γ₂ t, γ₃ t) = 0)
    (hm₁₂ : ∀ t, h₁ (γ₁ t) = h₂ (γ₂ t)) (hm₂₃ : ∀ t, h₂ (γ₂ t) = h₃ (γ₃ t))
    (t₁₂ t₂₃ t₀ : ℝ) :
    twoDefectAction θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₁ γ₂ γ₃ t₁₂ t₂₃ =
      foldedAction (twistedPotential θ₁ θ₃) (foldedHamiltonian h₁ h₃)
        (foldedCurve γ₁ γ₃ t₀) (fun _ ↦ 0) (γ₁ t₀, γ₃ t₀) := by
  refine twoDefectAction_eq_foldedAction_of_hasDerivAt_zero θ₁ θ₂ θ₃ h₁ h₂ h₃ γ₂
    (fun s u ↦ ?_) (fun u s ↦ ?_) t₁₂ t₂₃ t₀ hγ₁ hγ₃ hi₁.integrableOn hi₃.integrableOn
  · have hd := hasDerivAt_twoDefectAction_fst_of_twistedPotential_eq_zero θ₁ θ₂ θ₃ h₃ γ₃
      (t₂₃ := u) (a := s + 1) hγ₁ hγ₂ hh₁ hh₂ hi₁.integrableOn (by linarith) (hvan₁₂ s)
    rwa [hm₁₂ s, sub_self] at hd
  · have hd := hasDerivAt_twoDefectAction_snd_of_twistedPotential_eq_zero θ₁ θ₂ θ₃ h₁ γ₁
      (t₁₂ := u) (a := s - 1) hγ₂ hγ₃ hh₂ hh₃ hi₃.integrableOn (by linarith) (hvan₂₃ s)
    rwa [hm₂₃ s, sub_self] at hd

end CoincidenceAndInvariance

/-! ### 4. Geometric Composition and Fused Topological Defect (`arXivV3.tex:250, 256-258`) -/

section GeometricFusion

/-- **Coincidence point in geometric composition (`arXivV3.tex:256-257`)**:
if `(γ₁ t₀, γ₂ t₀) ∈ L₁₂` and `(γ₂ t₀, γ₃ t₀) ∈ L₂₃`, then
`(γ₁ t₀, γ₃ t₀) ∈ geometricCompositionSet L₁₂ L₂₃`. -/
theorem fused_point_mem_geometricCompositionSet {M₁ M₂ M₃ : Type*} (L₁₂ : Set (M₁ × M₂))
    (L₂₃ : Set (M₂ × M₃)) {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃} {t₀ : ℝ}
    (h₁₂ : (γ₁ t₀, γ₂ t₀) ∈ L₁₂) (h₂₃ : (γ₂ t₀, γ₃ t₀) ∈ L₂₃) :
    (γ₁ t₀, γ₃ t₀) ∈ geometricCompositionSet L₁₂ L₂₃ :=
  (mem_geometricCompositionSet_iff L₁₂ L₂₃ (γ₁ t₀, γ₃ t₀)).2 ⟨γ₂ t₀, h₁₂, h₂₃⟩

/-- **Fused topological defect theorem (`arXivV3.tex:250-258`, `eq:lagcorrcomp`)**:
composing two transverse Lagrangian correspondences `L₁₂` and `L₂₃` along matching defect
points `(γ₁ t₀, γ₂ t₀) = f a₀`, `(γ₂ t₀, γ₃ t₀) = g b₀` with matching Hamiltonians produces
a composed Lagrangian correspondence `L₁₃` containing `(γ₁ t₀, γ₃ t₀)` in
`geometricCompositionSet (Set.range f) (Set.range g)`, matching Hamiltonians
`h₁ (γ₁ t₀) = h₃ (γ₃ t₀)`, and a local Weinstein adapted potential `(U₁₃, Θ₁₃)` making the fused
defect topological on `[0, T]` and `[0, ∞)`. -/
theorem exists_adapted_potential_fused_topologicalDefect
    {E₁ H₁ M₁ E₂ H₂ M₂ E₃ H₃ M₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [IsManifold I₁ ∞ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [IsManifold I₂ ∞ M₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃] [TopologicalSpace H₃]
    {I₃ : ModelWithCorners ℝ E₃ H₃} [I₃.Boundaryless] [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    [IsManifold I₃ ∞ M₃]
    {ω₁ : SmoothTwoForm I₁ M₁} {ω₂ : SmoothTwoForm I₂ M₂} {ω₃ : SmoothTwoForm I₃ M₃}
    (hω₁ : ω₁.IsSymplectic) (hσ₂ : ω₂.IsNondegenerate) (hω₃ : ω₃.IsSymplectic)
    {EL₁ HL₁ L₁₂ EL₂ HL₂ L₂₃ : Type*}
    [NormedAddCommGroup EL₁] [NormedSpace ℝ EL₁] [FiniteDimensional ℝ EL₁]
    [TopologicalSpace HL₁] {K₁ : ModelWithCorners ℝ EL₁ HL₁} [K₁.Boundaryless]
    [TopologicalSpace L₁₂] [ChartedSpace HL₁ L₁₂] [IsManifold K₁ ∞ L₁₂]
    [NormedAddCommGroup EL₂] [NormedSpace ℝ EL₂] [FiniteDimensional ℝ EL₂]
    [TopologicalSpace HL₂] {K₂ : ModelWithCorners ℝ EL₂ HL₂} [K₂.Boundaryless]
    [TopologicalSpace L₂₃] [ChartedSpace HL₂ L₂₃] [IsManifold K₂ ∞ L₂₃]
    {f : L₁₂ → M₁ × M₂} {g : L₂₃ → M₂ × M₃}
    (hfL : IsLagrangianCorrespondence hω₁.isNondegenerate hσ₂ K₁ f)
    (hgL : IsLagrangianCorrespondence hσ₂ hω₃.isNondegenerate K₂ g)
    (htrans : ∀ p : L₁₂ × L₂₃, (f p.1).2 = (g p.2).1 →
      (mfderiv K₁ I₂ (fun x ↦ (f x).2) p.1).range ⊔
        (((tangentSpaceCast I₂ (g p.2).1 (f p.1).2).toContinuousLinearMap).comp
          (mfderiv K₂ I₂ (fun y ↦ (g y).1) p.2)).range = ⊤)
    (hemb : Topology.IsEmbedding
      (fun p : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } ↦ ((f p.1.1).1, (g p.1.2).2)))
    {h₁ : M₁ → ℝ} {h₂ : M₂ → ℝ} {h₃ : M₃ → ℝ}
    {γ₁ : ℝ → M₁} {γ₂ : ℝ → M₂} {γ₃ : ℝ → M₃} {t₀ : ℝ} {a₀ : L₁₂} {b₀ : L₂₃}
    (hf_eq : (γ₁ t₀, γ₂ t₀) = f a₀) (hg_eq : (γ₂ t₀, γ₃ t₀) = g b₀)
    (hh₁₂ : h₁ (γ₁ t₀) = h₂ (γ₂ t₀)) (hh₂₃ : h₂ (γ₂ t₀) = h₃ (γ₃ t₀))
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ₁) (hγ₃ : ContMDiff 𝓘(ℝ, ℝ) I₃ 2 γ₃)
    (hh₁ : ContMDiff I₁ 𝓘(ℝ) 1 h₁) (hh₃ : ContMDiff I₃ 𝓘(ℝ) 1 h₃) :
    let inst := TauCeti.transverseFiberProductChartedSpace (by simp)
      ((isLagrangianCorrespondence_iff_twistedProd hω₁.isNondegenerate hσ₂ K₁ f).1
        hfL).isImmersion.contMDiff.snd
      ((isLagrangianCorrespondence_iff_twistedProd hσ₂ hω₃.isNondegenerate K₂ g).1
        hgL).isImmersion.contMDiff.fst
      htrans
    let ι₁₃ : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } → M₁ × M₃ :=
      fun p ↦ ((f p.1.1).1, (g p.1.2).2)
    let x₀ : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } :=
      ⟨(a₀, b₀), (congrArg Prod.snd hf_eq).symm.trans (congrArg Prod.fst hg_eq)⟩
    IsLagrangianCorrespondence hω₁.isNondegenerate hω₃.isNondegenerate
        𝓘(ℝ, Fin (finrank ℝ EL₁ + finrank ℝ EL₂ - finrank ℝ E₂) → ℝ) ι₁₃ ∧
      ((γ₁ t₀, γ₃ t₀) ∈ Set.range ι₁₃ ∧
        (γ₁ t₀, γ₃ t₀) ∈ geometricCompositionSet (Set.range f) (Set.range g)) ∧
      h₁ (γ₁ t₀) = h₃ (γ₃ t₀) ∧
      ∃ (U₁₃ : Opens (M₁ × M₃)) (hx₀ : (γ₁ t₀, γ₃ t₀) ∈ U₁₃)
        (Θ₁₃ : SmoothForm (I₁.prod I₃) U₁₃ ℝ 1),
        mextDerivₗ (I₁.prod I₃) 1 Θ₁₃ = SmoothForm.mpullback (Subtype.val : U₁₃ → M₁ × M₃)
          contMDiff_subtype_val (-(ω₁.twistedProd ω₃)) ∧
        Θ₁₃.1 ⟨(γ₁ t₀, γ₃ t₀), hx₀⟩ = 0 ∧
        (∀ᶠ x in 𝓝 x₀, ∃ hx : ι₁₃ x ∈ U₁₃, Θ₁₃.1 ⟨ι₁₃ x, hx⟩ = 0) ∧
        (∀ {T : ℝ}, 0 ≤ T → (∀ τ ∈ Icc 0 T, foldedCurve γ₁ γ₃ t₀ τ ∈ U₁₃) →
          (openOneFormSPairing Θ₁₃ (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₃ z.1 z.2) t₀ T -
            (h₃ (γ₃ (t₀ + T)) - h₁ (γ₁ (t₀ - T))) = 0) →
          HasDerivAt (fun s ↦ openWorldlineAction Θ₁₃ (foldedHamiltonian h₁ h₃)
            (foldedCurve γ₁ γ₃ s) 0 T) 0 t₀) ∧
        (∀ {u : Set ℝ} {bound : ℝ → ℝ}, u ∈ 𝓝 t₀ →
          (∀ s ∈ u, ∀ τ ∈ Ici (0 : ℝ), foldedCurve γ₁ γ₃ s τ ∈ U₁₃) →
          IntegrableOn (fun τ ↦ openWorldlineIntegrand Θ₁₃ (foldedHamiltonian h₁ h₃)
            (foldedCurve γ₁ γ₃ t₀) τ) (Ici 0) →
          (∀ᵐ τ ∂volume.restrict (Ici 0), ∀ s ∈ u, ‖deriv (fun q ↦
            openWorldlineIntegrand Θ₁₃ (foldedHamiltonian h₁ h₃) (foldedCurve γ₁ γ₃ q) τ) s‖ ≤
            bound τ) →
          IntegrableOn bound (Ici 0) → Tendsto (fun τ ↦ openOneFormSPairing Θ₁₃
            (fun z : ℝ × ℝ ↦ foldedCurve γ₁ γ₃ z.1 z.2) t₀ τ -
            (h₃ (γ₃ (t₀ + τ)) - h₁ (γ₁ (t₀ - τ)))) atTop (𝓝 0) →
          HasDerivAt (fun s ↦ ∫ τ in Ici 0, openWorldlineIntegrand Θ₁₃ (foldedHamiltonian h₁ h₃)
            (foldedCurve γ₁ γ₃ s) τ) 0 t₀) := by
  let hf := ((isLagrangianCorrespondence_iff_twistedProd hω₁.isNondegenerate hσ₂ K₁ f).1
    hfL).isImmersion.contMDiff
  let hg := ((isLagrangianCorrespondence_iff_twistedProd hσ₂ hω₃.isNondegenerate K₂ g).1
    hgL).isImmersion.contMDiff
  let := TauCeti.transverseFiberProductChartedSpace (by simp) hf.snd hg.fst htrans
  have := TauCeti.isManifold_transverseFiberProduct (by simp) hf.snd hg.fst htrans
  let ι₁₃ : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } → M₁ × M₃ :=
    fun p ↦ ((f p.1.1).1, (g p.1.2).2)
  let x₀ : { p : L₁₂ × L₂₃ // (f p.1).2 = (g p.2).1 } :=
    ⟨(a₀, b₀), (congrArg Prod.snd hf_eq).symm.trans (congrArg Prod.fst hg_eq)⟩
  have hL₁₃ : IsLagrangianCorrespondence hω₁.isNondegenerate hω₃.isNondegenerate
      𝓘(ℝ, Fin (finrank ℝ EL₁ + finrank ℝ EL₂ - finrank ℝ E₂) → ℝ) ι₁₃ :=
    isLagrangianCorrespondence_relComp_transverseFiberProduct hω₁.isNondegenerate hσ₂
      hω₃.isNondegenerate hfL hgL htrans hemb
  have hL₁₃_emb := (isLagrangianCorrespondence_iff_twistedProd hω₁.isNondegenerate
    hω₃.isNondegenerate _ ι₁₃).1 hL₁₃
  have hx₀_eq : ι₁₃ x₀ = (γ₁ t₀, γ₃ t₀) :=
    Prod.ext (congrArg Prod.fst hf_eq).symm (congrArg Prod.snd hg_eq).symm
  have hmem_geom : (γ₁ t₀, γ₃ t₀) ∈ geometricCompositionSet (Set.range f) (Set.range g) :=
    fused_point_mem_geometricCompositionSet (Set.range f) (Set.range g)
      ⟨a₀, hf_eq.symm⟩ ⟨b₀, hg_eq.symm⟩
  have hh₁₃ : h₁ (γ₁ t₀) = h₃ (γ₃ t₀) := hh₁₂.trans hh₂₃
  refine ⟨hL₁₃, ⟨⟨x₀, hx₀_eq⟩, hmem_geom⟩, hh₁₃, ?_⟩
  exact exists_adapted_potential_hasDerivAt_defectAction_zero hω₁ hω₃
    hL₁₃_emb.isImmersion.contMDiff hL₁₃_emb.isLagrangianMap hx₀_eq
    (hL₁₃_emb.isImmersion.mfderiv_injective (by simp) x₀) hh₁₃ hγ₁ hγ₃ hh₁ hh₃

end GeometricFusion

end Papers.arxiv_2301_04143
