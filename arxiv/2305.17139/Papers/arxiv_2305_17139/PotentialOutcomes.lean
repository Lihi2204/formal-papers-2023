module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v1), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17139.CausalSpace

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Potential Outcomes Framework as a Causal Space

This module formalizes Section 3.2 (`\label{SSpo}`, lines 272–278) of Park, Buchholz, Schölkopf,
and Muandet, *A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v1`), embedding
a potential outcomes model `(Ω₀, P₀, Z, (Y_z)_{z ∈ Z}, X)` (`PotentialOutcomesModel`) as a
three-coordinate `ProbabilityTheory.CausalSpace` on `POFiber Z Y X` (`Z × Y × X`) under standard
Lean axioms:

- **Observed outcomes & consistency**: `PotentialOutcomesModel.observedOutcome`,
  `observedOutcome_def`, `observedOutcome_apply`, `observedOutcome_eq_realizedOutcome`,
  `measurable_potentialOutcome_apply`, `measurable_observedOutcome`.
- **Induced causal space on `Z × Y × X`**: `PotentialOutcomesModel.poObs`, `poObs_def`,
  `poObs_apply`, `measurable_poObs`, `poSolve`, `poSolve_def`, `toCausalSpace`,
  `toCausalSpace_obs_eq_map`, `toCausalSpace_kernel_eq_map`, `toCausalSpace_obs_rect`,
  `toCausalSpace_kernel_singleton_zero_map`, `toCausalSpace_kernel_singleton_zero`,
  `interveneObs_dirac_map_outcome`, and `interveneObs_dirac_map_outcome_covariate`.
- **ATE, CATE recovery, and non-vacuity witness**:
  `PotentialOutcomesModel.interveneObs_integral_sub_eq_integral_sub`,
  `interveneObs_integral_sub_eq_avgTreatmentEffect`,
  `interveneObs_setIntegral_sub_eq_setIntegral_condExp`,
  `setIntegral_condAvgTreatmentEffect_covariate_eq_interveneObs_sub`,
  `integral_condAvgTreatmentEffect_covariate_eq_interveneObs_sub`, and
  `exists_nondegenerate_potentialOutcomesModel`.

## Source correspondence

- `neurips2023_final.tex`, Section 3.2 (`\label{SSpo}`, lines 272–278): construction of the
  causal space `(Z × Y × X, Z ⊗ Y ⊗ X, P, K)` from a potential outcomes model
  `(Ω̃, H̃, P̃, Z, Y_z, X)` satisfying `P(A × B × C) = P̃(Z ∈ A, Y ∈ B, X ∈ C)` and
  `K_Z(z, B) = P̃(Y_z ∈ B)`, together with recovery of the average treatment effect
  `Ẽ[Y_{z₁} - Y_{z₂}]` and conditional average treatment effect `Ẽ[Y_{z₁} - Y_{z₂} | X]`.
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace PotentialOutcomesModel

/-! ### 1. Observed Outcomes and Measurability -/

section GeneralUniverses

variable {Ω₀ Z Y X : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Z] [MeasurableSpace Y]
  [MeasurableSpace X]

/-- The observed outcome $Y(\omega_0) = Y_{Z(\omega_0)}(\omega_0)$ consistent with the realized
treatment. -/
def observedOutcome (M : PotentialOutcomesModel Ω₀ Z Y X) (ω₀ : Ω₀) : Y :=
  M.potentialOutcome (M.treatment ω₀) ω₀

/-- Definitional equation for `PotentialOutcomesModel.observedOutcome`. -/
theorem observedOutcome_def (M : PotentialOutcomesModel Ω₀ Z Y X) :
    M.observedOutcome = fun ω₀ ↦ M.potentialOutcome (M.treatment ω₀) ω₀ := by rfl

/-- Pointwise evaluation of `PotentialOutcomesModel.observedOutcome`. -/
@[simp, grind =]
theorem observedOutcome_apply (M : PotentialOutcomesModel Ω₀ Z Y X) (ω₀ : Ω₀) :
    M.observedOutcome ω₀ = M.potentialOutcome (M.treatment ω₀) ω₀ := by rfl

/-- For binary treatments `Z = Bool`, `observedOutcome` coincides with
`ProbabilityTheory.realizedOutcome`. -/
theorem observedOutcome_eq_realizedOutcome (M : PotentialOutcomesModel Ω₀ Bool Y X) :
    M.observedOutcome = ProbabilityTheory.realizedOutcome M.treatment M.potentialOutcome := by rfl

/-- Measurability of the individual potential outcome `M.potentialOutcome z` for fixed `z : Z`. -/
theorem measurable_potentialOutcome_apply (M : PotentialOutcomesModel Ω₀ Z Y X) (z : Z) :
    Measurable (M.potentialOutcome z) :=
  M.measurable_potentialOutcome.comp (measurable_const.prodMk measurable_id)

/-- Measurability of `M.observedOutcome`. -/
theorem measurable_observedOutcome (M : PotentialOutcomesModel Ω₀ Z Y X) :
    Measurable M.observedOutcome :=
  M.measurable_potentialOutcome.comp (M.measurable_treatment.prodMk measurable_id)

end GeneralUniverses

/-! ### 2. Induced Causal Space on `Z × Y × X` -/

section InducedCausalSpace

universe u

variable {Ω₀ : Type*} {Z Y X : Type u} [MeasurableSpace Ω₀] [MeasurableSpace Z]
  [MeasurableSpace Y] [MeasurableSpace X]

/-- Observational triple `ω₀ ↦ (Z(ω₀), Y(ω₀), X(ω₀))` in `∀ i, POFiber Z Y X i`. -/
def poObs (M : PotentialOutcomesModel Ω₀ Z Y X) (ω₀ : Ω₀) : ∀ i : Fin 3, POFiber Z Y X i :=
  poTuple (M.treatment ω₀) (M.observedOutcome ω₀) (M.covariate ω₀)

/-- Definitional equation for `PotentialOutcomesModel.poObs`. -/
theorem poObs_def (M : PotentialOutcomesModel Ω₀ Z Y X) :
    M.poObs = fun ω₀ ↦ poTuple (M.treatment ω₀) (M.observedOutcome ω₀) (M.covariate ω₀) := by rfl

/-- Pointwise evaluation of `PotentialOutcomesModel.poObs`. -/
@[simp, grind =]
theorem poObs_apply (M : PotentialOutcomesModel Ω₀ Z Y X) (ω₀ : Ω₀) :
    M.poObs ω₀ = poTuple (M.treatment ω₀) (M.observedOutcome ω₀) (M.covariate ω₀) := by rfl

/-- Measurability of `M.poObs`. -/
theorem measurable_poObs (M : PotentialOutcomesModel Ω₀ Z Y X) : Measurable M.poObs := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact M.measurable_treatment
  · exact M.measurable_observedOutcome
  · exact M.measurable_covariate
  · omega

/-- Interventional propagation map on `(Z, Y, X)` for coordinate subset `S ⊆ {0, 1, 2}`:
intervening on treatment (`0 ∈ S`) without clamping outcome (`1 ∉ S`) replaces the observed outcome
by $Y_{\omega(0)}(\omega_0)$, while covariates (`2`) remain unaffected unless `2 ∈ S`. -/
noncomputable def poSolve (M : PotentialOutcomesModel Ω₀ Z Y X) (S : Set (Fin 3))
    (ω : ∀ i : Fin 3, POFiber Z Y X i) (ω₀ : Ω₀) : ∀ i : Fin 3, POFiber Z Y X i := by
  classical
  exact fun i ↦ match i with
    | ⟨0, _⟩ => if (0 : Fin 3) ∈ S then ω 0 else M.treatment ω₀
    | ⟨1, _⟩ => if (1 : Fin 3) ∈ S then ω 1
                else if (0 : Fin 3) ∈ S then M.potentialOutcome (ω 0) ω₀
                else M.observedOutcome ω₀
    | ⟨2, _⟩ => if (2 : Fin 3) ∈ S then ω 2 else M.covariate ω₀

/-- Definitional evaluation of `PotentialOutcomesModel.poSolve` on the three coordinates. -/
theorem poSolve_def (M : PotentialOutcomesModel Ω₀ Z Y X) (S : Set (Fin 3))
    (ω : ∀ i : Fin 3, POFiber Z Y X i) (ω₀ : Ω₀) :
    M.poSolve S ω ω₀ 0 = (by classical exact if (0 : Fin 3) ∈ S then ω 0 else M.treatment ω₀) ∧
    M.poSolve S ω ω₀ 1 = (by classical exact if (1 : Fin 3) ∈ S then ω 1
      else if (0 : Fin 3) ∈ S then M.potentialOutcome (ω 0) ω₀ else M.observedOutcome ω₀) ∧
    M.poSolve S ω ω₀ 2 = (by classical exact if (2 : Fin 3) ∈ S then ω 2 else M.covariate ω₀) :=
  ⟨rfl, rfl, rfl⟩

private lemma measurable_poSolve (M : PotentialOutcomesModel Ω₀ Z Y X) :
    ExogenousJointMeas M.poSolve := by
  intro S
  classical
  let _ : MeasurableSpace ((∀ i : Fin 3, POFiber Z Y X i) × Ω₀) :=
    (cylinderEvents (X := POFiber Z Y X) S).prod ‹MeasurableSpace Ω₀›
  refine measurable_pi_iff.mpr fun i ↦ ?_
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · dsimp [poSolve]
    split_ifs with h0
    · exact (measurable_cylinderEvent_apply h0).comp measurable_fst
    · exact M.measurable_treatment.comp measurable_snd
  · dsimp [poSolve]
    split_ifs with h1 h0
    · exact (measurable_cylinderEvent_apply h1).comp measurable_fst
    · change Measurable (Function.uncurry M.potentialOutcome ∘
        fun p : (∀ i : Fin 3, POFiber Z Y X i) × Ω₀ ↦ (p.1 0, p.2))
      exact M.measurable_potentialOutcome.comp
        (((measurable_cylinderEvent_apply h0).comp measurable_fst).prodMk measurable_snd)
    · exact M.measurable_observedOutcome.comp measurable_snd
  · dsimp [poSolve]
    split_ifs with h2
    · exact (measurable_cylinderEvent_apply h2).comp measurable_fst
    · exact M.measurable_covariate.comp measurable_snd
  · omega

/-- The three-coordinate causal space on $\mathcal{Z} \times \mathcal{Y} \times \mathcal{X}$
carrying a potential outcomes model `M`. -/
noncomputable def toCausalSpace (M : PotentialOutcomesModel Ω₀ Z Y X) :
    CausalSpace (POFiber Z Y X) :=
  buildExogenousCausalSpace M.P₀ M.poObs M.poSolve M.measurable_poSolve
    (fun _ ω₀ ↦ by
      ext ⟨_ | _ | _ | n, hn⟩
      · simp [poSolve, poObs]
      · simp [poSolve, poObs]
      · simp [poSolve, poObs]
      · omega)
    (fun S ω ω₀ i hi ↦ by
      rcases i with ⟨_ | _ | _ | n, hn⟩
      · have h0 : (0 : Fin 3) ∈ S := hi
        change poSolve M S ω ω₀ 0 = ω 0; simp [poSolve, h0]
      · have h1 : (1 : Fin 3) ∈ S := hi
        change poSolve M S ω ω₀ 1 = ω 1; simp [poSolve, h1]
      · have h2 : (2 : Fin 3) ∈ S := hi
        change poSolve M S ω ω₀ 2 = ω 2; simp [poSolve, h2]
      · omega)

/-- The observational measure of `M.toCausalSpace` is the pushforward `M.P₀.map M.poObs`. -/
@[simp]
theorem toCausalSpace_obs_eq_map (M : PotentialOutcomesModel Ω₀ Z Y X) :
    M.toCausalSpace.obs = M.P₀.map M.poObs :=
  buildExogenousCausalSpace_obs M.P₀ M.poObs M.poSolve M.measurable_poSolve _ _

/-- Each causal kernel `M.toCausalSpace.kernel S ω` pushes `M.P₀` forward along `M.poSolve S ω`. -/
theorem toCausalSpace_kernel_eq_map (M : PotentialOutcomesModel Ω₀ Z Y X) (S : Set (Fin 3))
    (ω : ∀ i : Fin 3, POFiber Z Y X i) :
    M.toCausalSpace.kernel S ω = M.P₀.map (M.poSolve S ω) :=
  buildExogenousCausalSpace_kernel_apply M.P₀ M.poObs M.poSolve M.measurable_poSolve _ _ S ω

/-- Observational rectangle identity
$\mathbb{P}(A \times B \times C) = \tilde{\mathbb{P}}(Z \in A, Y \in B, X \in C)$. -/
theorem toCausalSpace_obs_rect (M : PotentialOutcomesModel Ω₀ Z Y X) {A : Set Z} {B : Set Y}
    {C : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    M.toCausalSpace.obs {ω | ω 0 ∈ A ∧ ω 1 ∈ B ∧ ω 2 ∈ C} =
      M.P₀ {ω₀ | M.treatment ω₀ ∈ A ∧ M.observedOutcome ω₀ ∈ B ∧ M.covariate ω₀ ∈ C} := by
  have hrect : MeasurableSet {ω : ∀ i : Fin 3, POFiber Z Y X i | ω 0 ∈ A ∧ ω 1 ∈ B ∧ ω 2 ∈ C} :=
    (measurable_pi_apply (0 : Fin 3) hA).inter
      ((measurable_pi_apply (1 : Fin 3) hB).inter (measurable_pi_apply (2 : Fin 3) hC))
  rw [M.toCausalSpace_obs_eq_map, Measure.map_apply M.measurable_poObs hrect]
  rfl

/-- Outcome marginal of the treatment causal kernel $K_{\{0\}}(\omega)$ equals the law of the
potential outcome $Y_{\omega(0)}$ under $\tilde{\mathbb{P}}$. -/
theorem toCausalSpace_kernel_singleton_zero_map (M : PotentialOutcomesModel Ω₀ Z Y X)
    (ω : ∀ i : Fin 3, POFiber Z Y X i) :
    (M.toCausalSpace.kernel {0} ω).map (fun v ↦ v 1) = M.P₀.map (M.potentialOutcome (ω 0)) := by
  rw [M.toCausalSpace_kernel_eq_map,
    Measure.map_map (measurable_pi_apply (1 : Fin 3))
      (measurable_sol_right M.measurable_poSolve {0} ω)]
  congr 1
  ext ω₀
  change poSolve M {0} ω ω₀ 1 = M.potentialOutcome (ω 0) ω₀
  simp [poSolve]

/-- Treatment causal kernel equation
$K_{\{0\}}(\omega, \{v \mid v_1 \in B\}) = \tilde{\mathbb{P}}(Y_{\omega(0)} \in B)$ for measurable
$B \subseteq \mathcal{Y}$. -/
theorem toCausalSpace_kernel_singleton_zero (M : PotentialOutcomesModel Ω₀ Z Y X)
    (ω : ∀ i : Fin 3, POFiber Z Y X i) {B : Set Y} (hB : MeasurableSet B) :
    M.toCausalSpace.kernel {0} ω {v | v 1 ∈ B} = M.P₀ {ω₀ | M.potentialOutcome (ω 0) ω₀ ∈ B} := by
  have hm1 : Measurable (fun v : ∀ i : Fin 3, POFiber Z Y X i ↦ v 1) :=
    measurable_pi_apply (1 : Fin 3)
  change M.toCausalSpace.kernel {0} ω ((fun v ↦ v 1) ⁻¹' B) = _
  rw [← Measure.map_apply hm1 hB, M.toCausalSpace_kernel_singleton_zero_map,
    Measure.map_apply (M.measurable_potentialOutcome_apply (ω 0)) hB]
  rfl

/-- Under a Dirac point intervention on treatment $\{0\}$ at $\omega$, the interventional outcome
marginal equals the law of $Y_{\omega(0)}$ under $\tilde{\mathbb{P}}$. -/
theorem interveneObs_dirac_map_outcome (M : PotentialOutcomesModel Ω₀ Z Y X)
    (ω : ∀ i : Fin 3, POFiber Z Y X i) :
    (M.toCausalSpace.interveneObs {0}
      (@Measure.dirac _ (cylinderEvents {0}) ω)).map (fun v ↦ v 1) =
      M.P₀.map (M.potentialOutcome (ω 0)) := by
  rw [CausalSpace.interveneObs_dirac, M.toCausalSpace_kernel_singleton_zero_map]

/-- Under a Dirac point intervention on treatment $\{0\}$ at $\omega$, the joint interventional
law of `(v 1, v 2)` (outcome and pre-treatment covariate) equals the joint law of
`(Y_{\omega(0)}, X)` under $\tilde{\mathbb{P}}$. -/
theorem interveneObs_dirac_map_outcome_covariate (M : PotentialOutcomesModel Ω₀ Z Y X)
    (ω : ∀ i : Fin 3, POFiber Z Y X i) :
    (M.toCausalSpace.interveneObs {0}
      (@Measure.dirac _ (cylinderEvents {0}) ω)).map (fun v ↦ (v 1, v 2)) =
      M.P₀.map (fun ω₀ ↦ (M.potentialOutcome (ω 0) ω₀, M.covariate ω₀)) := by
  rw [CausalSpace.interveneObs_dirac, M.toCausalSpace_kernel_eq_map,
    Measure.map_map ((measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3)))
      (measurable_sol_right M.measurable_poSolve {0} ω)]
  congr 1
  ext ω₀ <;> simp [poSolve]

end InducedCausalSpace

/-! ### 3. Real-Valued Outcomes: ATE and CATE Recovery -/

section RealOutcomes

variable {Ω₀ : Type*} {Z X : Type} [MeasurableSpace Ω₀] [MeasurableSpace Z] [MeasurableSpace X]

/-- General average treatment effect contrast: for any two treatment configurations $\omega_1,
\omega_2$, the difference of interventional outcome expectations under $\mathrm{do}(\{0\},
\delta_{\omega_1})$ and $\mathrm{do}(\{0\}, \delta_{\omega_2})$ equals
$\int (Y_{\omega_1(0)} - Y_{\omega_2(0)})\,d\tilde{\mathbb{P}}$. -/
theorem interveneObs_integral_sub_eq_integral_sub (M : PotentialOutcomesModel Ω₀ Z ℝ X)
    (ω₁ ω₂ : ∀ i : Fin 3, POFiber Z ℝ X i)
    (h₁ : Integrable (M.potentialOutcome (ω₁ 0)) M.P₀)
    (h₂ : Integrable (M.potentialOutcome (ω₂ 0)) M.P₀) :
    (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
        (@Measure.dirac _ (cylinderEvents {0}) ω₁)) -
      (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
        (@Measure.dirac _ (cylinderEvents {0}) ω₂)) =
      ∫ ω₀, (M.potentialOutcome (ω₁ 0) ω₀ - M.potentialOutcome (ω₂ 0) ω₀) ∂M.P₀ := by
  have heval : ∀ ω : ∀ i : Fin 3, POFiber Z ℝ X i,
      (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
        (@Measure.dirac _ (cylinderEvents {0}) ω)) =
        ∫ ω₀, M.potentialOutcome (ω 0) ω₀ ∂M.P₀ := by
    intro ω
    have hm1 : Measurable (fun v : ∀ i : Fin 3, POFiber Z ℝ X i ↦ v 1) :=
      measurable_pi_apply (1 : Fin 3)
    rw [← integral_map hm1.aemeasurable measurable_id'.aestronglyMeasurable,
      M.interveneObs_dirac_map_outcome ω,
      integral_map (M.measurable_potentialOutcome_apply (ω 0)).aemeasurable
        measurable_id'.aestronglyMeasurable]
  rw [heval ω₁, heval ω₂, ← integral_sub h₁ h₂]

/-- Binary average treatment effect bridge: for `Z = Bool` and `Y = ℝ`, the contrast between
interventional outcome expectations at active (`ω_true 0 = true`) and control (`ω_false 0 = false`)
treatments equals `ProbabilityTheory.avgTreatmentEffect M.potentialOutcome M.P₀`. -/
theorem interveneObs_integral_sub_eq_avgTreatmentEffect (M : PotentialOutcomesModel Ω₀ Bool ℝ X)
    {ω_true ω_false : ∀ i : Fin 3, POFiber Bool ℝ X i}
    (ht : ω_true 0 = true) (hf : ω_false 0 = false)
    (h₁ : Integrable (M.potentialOutcome true) M.P₀)
    (h₀ : Integrable (M.potentialOutcome false) M.P₀) :
    (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
        (@Measure.dirac _ (cylinderEvents {0}) ω_true)) -
      (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
        (@Measure.dirac _ (cylinderEvents {0}) ω_false)) =
      ProbabilityTheory.avgTreatmentEffect M.potentialOutcome M.P₀ := by
  have h₁' : Integrable (M.potentialOutcome (ω_true 0)) M.P₀ := ht.symm ▸ h₁
  have h₀' : Integrable (M.potentialOutcome (ω_false 0)) M.P₀ := hf.symm ▸ h₀
  rw [M.interveneObs_integral_sub_eq_integral_sub ω_true ω_false h₁' h₀', ht, hf,
    ProbabilityTheory.avgTreatmentEffect_def]

/-- Conditional average treatment effect recovery for general treatments: for every measurable
covariate event `C : Set X`, the difference of interventional outcome expectations restricted to
`{v | v 2 ∈ C}` equals the integral over `M.covariate ⁻¹' C` of the conditional expectation
`M.P₀[fun ω₀ ↦ M.potentialOutcome (ω₁ 0) ω₀ - M.potentialOutcome (ω₂ 0) ω₀ | σ(X)]`. -/
theorem interveneObs_setIntegral_sub_eq_setIntegral_condExp (M : PotentialOutcomesModel Ω₀ Z ℝ X)
    (ω₁ ω₂ : ∀ i : Fin 3, POFiber Z ℝ X i)
    (h₁ : Integrable (M.potentialOutcome (ω₁ 0)) M.P₀)
    (h₂ : Integrable (M.potentialOutcome (ω₂ 0)) M.P₀)
    {C : Set X} (hC : MeasurableSet C) :
    (∫ v in {v | v 2 ∈ C}, v 1 ∂M.toCausalSpace.interveneObs {0}
        (@Measure.dirac _ (cylinderEvents {0}) ω₁)) -
      (∫ v in {v | v 2 ∈ C}, v 1 ∂M.toCausalSpace.interveneObs {0}
        (@Measure.dirac _ (cylinderEvents {0}) ω₂)) =
      ∫ ω₀ in M.covariate ⁻¹' C,
        (M.P₀[fun ω₀ ↦ M.potentialOutcome (ω₁ 0) ω₀ - M.potentialOutcome (ω₂ 0) ω₀ |
          MeasurableSpace.comap M.covariate inferInstance]) ω₀ ∂M.P₀ := by
  have heval : ∀ ω : ∀ i : Fin 3, POFiber Z ℝ X i,
      (∫ v in {v | v 2 ∈ C}, v 1 ∂M.toCausalSpace.interveneObs {0}
        (@Measure.dirac _ (cylinderEvents {0}) ω)) =
        ∫ ω₀ in M.covariate ⁻¹' C, M.potentialOutcome (ω 0) ω₀ ∂M.P₀ := by
    intro ω
    have hπ : Measurable (fun v : ∀ i : Fin 3, POFiber Z ℝ X i ↦ (v 1, v 2)) :=
      (measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3))
    have hφ : Measurable (fun ω₀ : Ω₀ ↦ (M.potentialOutcome (ω 0) ω₀, M.covariate ω₀)) :=
      (M.measurable_potentialOutcome_apply (ω 0)).prodMk M.measurable_covariate
    have hset : MeasurableSet ((univ : Set ℝ) ×ˢ C) := MeasurableSet.univ.prod hC
    have hpre1 : (fun v : ∀ i : Fin 3, POFiber Z ℝ X i ↦ (v 1, v 2)) ⁻¹'
        ((univ : Set ℝ) ×ˢ C) = {v | v 2 ∈ C} := by ext v; simp
    have hpre2 : (fun ω₀ : Ω₀ ↦ (M.potentialOutcome (ω 0) ω₀, M.covariate ω₀)) ⁻¹'
        ((univ : Set ℝ) ×ˢ C) = M.covariate ⁻¹' C := by ext ω₀; simp
    have h1 := setIntegral_map hset (f := Prod.fst)
      measurable_fst.aestronglyMeasurable hπ.aemeasurable
      (μ := M.toCausalSpace.interveneObs {0} (@Measure.dirac _ (cylinderEvents {0}) ω))
    have h2 := setIntegral_map hset (f := Prod.fst)
      measurable_fst.aestronglyMeasurable hφ.aemeasurable (μ := M.P₀)
    rw [hpre1] at h1
    rw [hpre2] at h2
    rw [M.interveneObs_dirac_map_outcome_covariate ω, h2] at h1
    exact h1.symm
  rw [heval ω₁, heval ω₂, ← integral_sub h₁.integrableOn h₂.integrableOn]
  exact (setIntegral_condExp M.measurable_covariate.comap_le (h₁.sub h₂) ⟨C, hC, rfl⟩).symm

/-- Binary conditional average treatment effect recovery on every measurable covariate event
`C : Set X`: integrating `ProbabilityTheory.condAvgTreatmentEffect` over `M.covariate ⁻¹' C`
recovers the difference of interventional outcome expectations restricted to `{v | v 2 ∈ C}`. -/
theorem setIntegral_condAvgTreatmentEffect_covariate_eq_interveneObs_sub
    (M : PotentialOutcomesModel Ω₀ Bool ℝ X)
    {ω_true ω_false : ∀ i : Fin 3, POFiber Bool ℝ X i}
    (ht : ω_true 0 = true) (hf : ω_false 0 = false)
    (h₁ : Integrable (M.potentialOutcome true) M.P₀)
    (h₀ : Integrable (M.potentialOutcome false) M.P₀)
    {C : Set X} (hC : MeasurableSet C) :
    (∫ ω₀ in M.covariate ⁻¹' C, ProbabilityTheory.condAvgTreatmentEffect M.potentialOutcome
        (MeasurableSpace.comap M.covariate inferInstance) M.P₀ ω₀ ∂M.P₀) =
      (∫ v in {v | v 2 ∈ C}, v 1 ∂M.toCausalSpace.interveneObs {0}
          (@Measure.dirac _ (cylinderEvents {0}) ω_true)) -
        (∫ v in {v | v 2 ∈ C}, v 1 ∂M.toCausalSpace.interveneObs {0}
          (@Measure.dirac _ (cylinderEvents {0}) ω_false)) := by
  have h₁' : Integrable (M.potentialOutcome (ω_true 0)) M.P₀ := ht.symm ▸ h₁
  have h₀' : Integrable (M.potentialOutcome (ω_false 0)) M.P₀ := hf.symm ▸ h₀
  rw [ProbabilityTheory.condAvgTreatmentEffect_def,
    M.interveneObs_setIntegral_sub_eq_setIntegral_condExp ω_true ω_false h₁' h₀' hC]
  simp only [ht, hf]

/-- Corollary at `C = Set.univ`: integrating `ProbabilityTheory.condAvgTreatmentEffect` given
$\sigma(X)$ recovers the causal-space interventional outcome expectation contrast. -/
theorem integral_condAvgTreatmentEffect_covariate_eq_interveneObs_sub
    (M : PotentialOutcomesModel Ω₀ Bool ℝ X)
    {ω_true ω_false : ∀ i : Fin 3, POFiber Bool ℝ X i}
    (ht : ω_true 0 = true) (hf : ω_false 0 = false)
    (h₁ : Integrable (M.potentialOutcome true) M.P₀)
    (h₀ : Integrable (M.potentialOutcome false) M.P₀) :
    (∫ ω₀, ProbabilityTheory.condAvgTreatmentEffect M.potentialOutcome
        (MeasurableSpace.comap M.covariate inferInstance) M.P₀ ω₀ ∂M.P₀) =
      (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
          (@Measure.dirac _ (cylinderEvents {0}) ω_true)) -
      (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
          (@Measure.dirac _ (cylinderEvents {0}) ω_false)) := by
  have h := M.setIntegral_condAvgTreatmentEffect_covariate_eq_interveneObs_sub
    ht hf h₁ h₀ MeasurableSet.univ
  simpa using h

end RealOutcomes

/-! ### 4. Non-Degenerate Witness (Section 3.2 Joint Hypotheses) -/

section NonVacuityWitness

private noncomputable def binaryPOWitnessMeasure : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) •
    (Measure.dirac (false, false) + Measure.dirac (false, true) +
      Measure.dirac (true, false) + Measure.dirac (true, true))

private instance instIsProbabilityMeasureBinaryPOWitness :
    IsProbabilityMeasure binaryPOWitnessMeasure := by
  refine ⟨?_⟩
  simp only [binaryPOWitnessMeasure, smul_apply, add_apply, Measure.dirac_apply,
    mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul]
  have h4 : (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 := by norm_num
  rw [h4, one_div, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

private noncomputable def binaryPOWitnessModel : PotentialOutcomesModel (Bool × Bool) Bool ℝ Bool
    where
  P₀ := binaryPOWitnessMeasure
  treatment p := p.1
  measurable_treatment := Measurable.of_discrete
  potentialOutcome z p :=
    if z then (if p.2 then (3 : ℝ) else 1) else (if p.2 then (1 : ℝ) else 0)
  measurable_potentialOutcome := Measurable.of_discrete
  covariate p := p.2
  measurable_covariate := Measurable.of_discrete

private theorem integral_binaryPOWitness (f : Bool × Bool → ℝ) :
    ∫ p, f p ∂binaryPOWitnessMeasure =
      (1 / 4 : ℝ) * (f (false, false) + f (false, true) + f (true, false) + f (true, true)) := by
  have hint : ∀ a : Bool × Bool, Integrable f (Measure.dirac a) := fun _ ↦ Integrable.of_finite
  simp only [binaryPOWitnessMeasure, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_eq_mul]
  rw [integral_add_measure ((hint _).add_measure (hint _) |>.add_measure (hint _)) (hint _),
    integral_add_measure ((hint _).add_measure (hint _)) (hint _),
    integral_add_measure (hint _) (hint _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]

/-- Unconditional non-degenerate witness for `PotentialOutcomesModel` and all headline theorems in
`Papers.arxiv_2305_17139.PotentialOutcomes`: on `Bool × Bool` with uniform probability measure
(not a Dirac mass), non-constant treatment and covariate, and heterogeneous potential outcomes,
both potential outcomes are integrable, the average treatment effect is `3 / 2 ≠ 0`, the CATE
integrals differ across covariate strata (`1 ≠ 1 / 2`), and the interventional expectation
contrasts recover both ATE and CATE. -/
theorem exists_nondegenerate_potentialOutcomesModel :
    ∃ (M : PotentialOutcomesModel (Bool × Bool) Bool ℝ Bool)
      (ω_true ω_false : ∀ i : Fin 3, POFiber Bool ℝ Bool i),
      (∀ a : Bool × Bool, M.P₀ ≠ Measure.dirac a) ∧
      (∃ ω₁ ω₂, M.treatment ω₁ ≠ M.treatment ω₂) ∧
      (∃ ω₁ ω₂, M.covariate ω₁ ≠ M.covariate ω₂) ∧
      ω_true 0 = true ∧ ω_false 0 = false ∧
      Integrable (M.potentialOutcome true) M.P₀ ∧
      Integrable (M.potentialOutcome false) M.P₀ ∧
      ProbabilityTheory.avgTreatmentEffect M.potentialOutcome M.P₀ = (3 / 2 : ℝ) ∧
      (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
          (@Measure.dirac _ (cylinderEvents {0}) ω_true)) -
        (∫ v, v 1 ∂M.toCausalSpace.interveneObs {0}
          (@Measure.dirac _ (cylinderEvents {0}) ω_false)) ≠ 0 ∧
      (∫ ω₀ in M.covariate ⁻¹' {true},
          ProbabilityTheory.condAvgTreatmentEffect M.potentialOutcome
            (MeasurableSpace.comap M.covariate inferInstance) M.P₀ ω₀ ∂M.P₀) ≠
        (∫ ω₀ in M.covariate ⁻¹' {false},
          ProbabilityTheory.condAvgTreatmentEffect M.potentialOutcome
            (MeasurableSpace.comap M.covariate inferInstance) M.P₀ ω₀ ∂M.P₀) := by
  refine ⟨binaryPOWitnessModel, poTuple true (0 : ℝ) false, poTuple false (0 : ℝ) false,
    ?_, ⟨(true, false), (false, false), by decide⟩, ⟨(false, true), (false, false), by decide⟩,
    rfl, rfl, Integrable.of_finite, Integrable.of_finite, ?_, ?_, ?_⟩
  · intro a hdir
    have hval : binaryPOWitnessMeasure {a} = Measure.dirac a {a} := congrArg (fun μ ↦ μ {a}) hdir
    rcases a with ⟨_ | _, _ | _⟩ <;>
      simp [binaryPOWitnessMeasure, ENNReal.inv_eq_one] at hval
  · rw [ProbabilityTheory.avgTreatmentEffect_def]
    change ∫ p, (binaryPOWitnessModel.potentialOutcome true p -
      binaryPOWitnessModel.potentialOutcome false p) ∂binaryPOWitnessMeasure = 3 / 2
    rw [integral_binaryPOWitness]
    norm_num [binaryPOWitnessModel]
  · rw [binaryPOWitnessModel.interveneObs_integral_sub_eq_avgTreatmentEffect
      (ω_true := poTuple true (0 : ℝ) false) (ω_false := poTuple false (0 : ℝ) false)
      rfl rfl Integrable.of_finite Integrable.of_finite,
      ProbabilityTheory.avgTreatmentEffect_def]
    change ∫ p, (binaryPOWitnessModel.potentialOutcome true p -
      binaryPOWitnessModel.potentialOutcome false p) ∂binaryPOWitnessMeasure ≠ 0
    rw [integral_binaryPOWitness]
    norm_num [binaryPOWitnessModel]
  · have hC : ∀ b : Bool,
        (∫ ω₀ in binaryPOWitnessModel.covariate ⁻¹' {b},
          ProbabilityTheory.condAvgTreatmentEffect binaryPOWitnessModel.potentialOutcome
            (MeasurableSpace.comap binaryPOWitnessModel.covariate inferInstance)
            binaryPOWitnessModel.P₀ ω₀ ∂binaryPOWitnessModel.P₀) =
        ∫ ω₀, (binaryPOWitnessModel.covariate ⁻¹' {b}).indicator
          (fun p ↦ binaryPOWitnessModel.potentialOutcome true p -
            binaryPOWitnessModel.potentialOutcome false p) ω₀ ∂binaryPOWitnessMeasure := by
      intro b
      rw [ProbabilityTheory.condAvgTreatmentEffect_def,
        setIntegral_condExp binaryPOWitnessModel.measurable_covariate.comap_le
          Integrable.of_finite ⟨{b}, measurableSet_singleton b, rfl⟩,
        ← integral_indicator
          (binaryPOWitnessModel.measurable_covariate (measurableSet_singleton b))]
      rfl
    rw [hC true, hC false, integral_binaryPOWitness, integral_binaryPOWitness]
    norm_num [binaryPOWitnessModel]

end NonVacuityWitness

end PotentialOutcomesModel

end Papers.arxiv_2305_17139
