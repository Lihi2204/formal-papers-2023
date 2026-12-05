module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Alon Duvall and Eduardo Sontag, "Global exponential stability
(and contraction of an unforced system) does not imply entrainment to periodic
inputs", arXiv:2310.03241, https://arxiv.org/abs/2310.03241. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.RiemannianContraction.GeodesicDecay
public import PaperLib.Analysis.ODE.RiemannianContraction.MetricSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Metric-Space Contraction and ODE Periodic Entrainment (`arXiv:2310.03241`, Section 5.2)

This module formalizes Section 5.2 (*Contraction on a metric space*) and the periodic-entrainment
consequence from Section 4.1 (`root.tex`, lines 351–354 and 566–643) of Alon Duvall and Eduardo
Sontag, *"Global exponential stability (and contraction of an unforced system) does not imply
entrainment to periodic inputs"* ([arXiv:2310.03241](https://arxiv.org/abs/2310.03241)):

1. **Abstract metric-space contraction theorem (`metricSpace_closure_contraction`,
   `exists_metricSpace_closure_contraction`, and
   `measurableBoundedLocIntegrable_closure_contraction`)**:
   equipped with the supremum-distance uniform structure (`UniformFun.supEdist`) and input
   concatenation (`ODE.concatInput`), if a cocycle flow `φ` is continuous in the input signal,
   time-shift invariant, and uniformly exponentially contracting with rate `lam < 0` on a set `U`
   of constant signals, then for every signal `f` in the uniform closure of finitely concatenated
   signals from `U` and every `t₁ < t₂`, `φ f t₁ t₂` is a `ContractingWith` contraction on `M`.
   We also specialize directly to the subspace `IsMeasurableBoundedLocIntegrable` of measurable,
   bounded, and locally integrable functions `ℝ → EuclideanSpace ℝ (Fin n)`.
2. **Time-order erratum counterexample (`not_contracting_of_reversed_time_order`)**:
   refutes the literal printed time inequality `t₁ > t₂` in `root.tex` line 604 via
   `ODE.expFlow_not_contraction_reversed_witness`.
3. **ODE contraction and periodic entrainment
   (`riemannianDist_sol_le_of_uniformlyContractiveOn_add`,
   `riemannianDist_poincareMap_contracting`, and
   `entrainsToPeriodicInputs_of_uniformlyContractiveOn_add`)**:
   if `x' = f x + c` is uniformly contractive on `B` with respect to a Riemannian metric `M` at
   rate `β > 0`, then:
   - for any continuous input `u` with `u t ∈ B`, geodesic distance between solutions decays as
     `exp (-(β / 2) * (t₁ - t₀))`;
   - when `f` is globally Lipschitz, the period-`T` Poincaré map is a strict geodesic contraction
     with a unique fixed point, and `x' = f x + u` entrains to all continuous `T`-periodic inputs
     taking values in `B` (`ODE.EntrainsToPeriodicInputs`).
4. **Non-vacuity witnesses (`expFlow_metricSpace_closure_contraction_witness` and
   `entrainsToPeriodicInputs_neg_id_add_witness`)**.

## Main declarations

- `IsMeasurableBoundedLocIntegrable`, `isMeasurableBoundedLocIntegrable_def`,
  `isMeasurableBoundedLocIntegrable_iff`.
- `metricSpace_closure_contraction`, `exists_metricSpace_closure_contraction`,
  `measurableBoundedLocIntegrable_closure_contraction`, `not_contracting_of_reversed_time_order`.
- `riemannianDist_sol_le_of_uniformlyContractiveOn_add`,
  `riemannianDist_poincareMap_contracting`, `existsUnique_poincareMap_fixedPoint`,
  `entrainsToPeriodicInputs_of_uniformlyContractiveOn_add`.
- `expFlow_metricSpace_closure_contraction_witness`,
  `entrainsToPeriodicInputs_neg_id_add_witness`.

## Source correspondence

- `root.tex` (`arXiv:2310.03241`), Section 5.2 (lines 566–643) and
  Section 4.1 (lines 351–354):
  - Definition 4 (supremum distance topology on `C(M)`, lines 571–574): `UniformFun.supEdist` and
    `UniformFun.tendsto_uniformFun_iff_tendsto_supEdist` from
    `PaperLib.Analysis.RiemannianContraction.MetricSpace`.
  - Definition 5 (concatenation `uv` at `t₀`, lines 576–582): `ODE.concatInput` and
    `ODE.finitelyConcatenated` from `PaperLib.Analysis.RiemannianContraction.MetricSpace`.
  - Theorem 4 (, lines 584–641): `metricSpace_closure_contraction`,
    `exists_metricSpace_closure_contraction`, and
    `measurableBoundedLocIntegrable_closure_contraction`.
  - ODE contraction and periodic entrainment application (lines 643 and 351–354):
    `riemannianDist_sol_le_of_uniformlyContractiveOn_add`,
    `riemannianDist_poincareMap_contracting`, and
    `entrainsToPeriodicInputs_of_uniformlyContractiveOn_add`.

## Formalization Notes

- In `root.tex` line 604 (`arXiv:2310.03241`), the conclusion of the metric-space contraction
  theorem prints the time-order hypothesis as `t₁ > t₂`, whereas the proof (lines 612–640) uses
  `t₁ < t₂` and contraction factor `exp (λ * (t₂ - t₁)) < 1` with `λ < 0` (and writes
  `exp (-λ * (t₁ - t₂))` on lines 636–639, which equals `exp (λ * (t₂ - t₁))`). Reversing the
  time order to `t₁ > t₂` fails even for `x' = -x` (`not_contracting_of_reversed_time_order`).
-/

@[expose] public section

namespace Papers.arxiv_2310_03241

open Filter Function Matrix MeasureTheory Metric ODE PaperLib PaperLib.Matrix PaperLib.ODE
  Set Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal UniformConvergence

/-! ### 1. Measurable, Bounded, Locally Integrable Input Space and Section 5.2 Theorem -/

section MetricSpaceContraction

/-- Predicate characterizing `L_M` in Section 5.2 (`arXiv:2310.03241`, line 590): functions
`f : ℝ → E` that are Borel measurable, have bounded range, and are locally Lebesgue integrable. -/
def IsMeasurableBoundedLocIntegrable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (f : ℝ → E) : Prop :=
  Measurable f ∧ Bornology.IsBounded (Set.range f) ∧ LocallyIntegrable f volume

/-- Definitional unfolding of `IsMeasurableBoundedLocIntegrable`. -/
theorem isMeasurableBoundedLocIntegrable_def {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (f : ℝ → E) :
    IsMeasurableBoundedLocIntegrable f =
      (Measurable f ∧ Bornology.IsBounded (Set.range f) ∧ LocallyIntegrable f volume) := rfl

@[simp, grind =]
theorem isMeasurableBoundedLocIntegrable_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {f : ℝ → E} :
    IsMeasurableBoundedLocIntegrable f ↔
      Measurable f ∧ Bornology.IsBounded (Set.range f) ∧ LocallyIntegrable f volume := Iff.rfl

/-- **Section 5.2 Theorem (quantitative contraction factor, `arXiv:2310.03241`, lines 584–641)**:
given a metric space `M`, a uniform input space `E_in`, and a cocycle flow
`φ : (ℝ → E_in) → ℝ → ℝ → (M → M)` that is continuous from `UniformFun ℝ E_in` to `UniformFun M M`,
time-shift invariant, and uniformly exponentially contracting at rate `lam < 0` on a set `U` of
constant inputs, for every `f` in the uniform closure of finitely concatenated inputs from `U` and
every `t₁ < t₂`, `φ f t₁ t₂` is a `ContractingWith` contraction with constant
`Real.exp (lam * (t₂ - t₁))`. -/
theorem metricSpace_closure_contraction
    {M E_in : Type*} [MetricSpace M] [UniformSpace E_in]
    {φ : (ℝ → E_in) → ℝ → ℝ → (M → M)} {U : Set (ℝ → E_in)} {lam : ℝ}
    (hlam : lam < 0)
    (hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s)
    (hid : ∀ f s, φ f s s = id)
    (hcocycle : ∀ f g t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ →
      φ g t₂ t₃ ∘ φ f t₁ t₂ = φ (concatInput f g t₂) t₁ t₃)
    (hshift : ∀ f T t₁ t₂, φ f t₁ t₂ = φ (fun s ↦ f (s + T)) (t₁ - T) (t₂ - T))
    (hcont : ∀ t₁ t₂, t₁ ≤ t₂ →
      Continuous (fun f : UniformFun ℝ E_in ↦ UniformFun.ofFun (φ (UniformFun.toFun f) t₁ t₂)))
    (hexp : ∀ f ∈ U, ∀ x y : M, ∀ t : ℝ, 0 ≤ t →
      dist (φ f 0 t x) (φ f 0 t y) ≤ Real.exp (lam * t) * dist x y)
    {f : ℝ → E_in}
    (hf : UniformFun.ofFun f ∈ closure (UniformFun.ofFun '' finitelyConcatenated U))
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ContractingWith ⟨Real.exp (lam * (t₂ - t₁)), (Real.exp_pos _).le⟩ (φ f t₁ t₂) :=
  contractingWith_of_mem_closure_finitelyConcatenated hlam hconst hid hcocycle hshift
    (fun f hf t ht x y ↦ hexp f hf x y t ht) ht hf (hcont t₁ t₂ ht.le).continuousAt

/-- **Section 5.2 Theorem (existential contraction form, `arXiv:2310.03241`, line 604)**: under
the hypotheses of `metricSpace_closure_contraction`, there exists `K : ℝ≥0` such that
`ContractingWith K (φ f t₁ t₂)` holds whenever `f` lies in the uniform closure of finitely
concatenated constant inputs and `t₁ < t₂`. -/
theorem exists_metricSpace_closure_contraction
    {M E_in : Type*} [MetricSpace M] [UniformSpace E_in]
    {φ : (ℝ → E_in) → ℝ → ℝ → (M → M)} {U : Set (ℝ → E_in)} {lam : ℝ}
    (hlam : lam < 0)
    (hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s)
    (hid : ∀ f s, φ f s s = id)
    (hcocycle : ∀ f g t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ →
      φ g t₂ t₃ ∘ φ f t₁ t₂ = φ (concatInput f g t₂) t₁ t₃)
    (hshift : ∀ f T t₁ t₂, φ f t₁ t₂ = φ (fun s ↦ f (s + T)) (t₁ - T) (t₂ - T))
    (hcont : ∀ t₁ t₂, t₁ ≤ t₂ →
      Continuous (fun f : UniformFun ℝ E_in ↦ UniformFun.ofFun (φ (UniformFun.toFun f) t₁ t₂)))
    (hexp : ∀ f ∈ U, ∀ x y : M, ∀ t : ℝ, 0 ≤ t →
      dist (φ f 0 t x) (φ f 0 t y) ≤ Real.exp (lam * t) * dist x y)
    {f : ℝ → E_in}
    (hf : UniformFun.ofFun f ∈ closure (UniformFun.ofFun '' finitelyConcatenated U))
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ∃ K : ℝ≥0, ContractingWith K (φ f t₁ t₂) :=
  ⟨⟨Real.exp (lam * (t₂ - t₁)), (Real.exp_pos _).le⟩,
    metricSpace_closure_contraction hlam hconst hid hcocycle hshift hcont hexp hf ht⟩

/-- **Section 5.2 Theorem on `L_M` (`ℝ → EuclideanSpace ℝ (Fin n)`)**: specialization of
`metricSpace_closure_contraction` to the measurable, bounded, locally integrable function space
`IsMeasurableBoundedLocIntegrable`. -/
theorem measurableBoundedLocIntegrable_closure_contraction
    {M : Type*} [MetricSpace M] {n : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin n))]
    {φ : (ℝ → EuclideanSpace ℝ (Fin n)) → ℝ → ℝ → (M → M)}
    {U : Set (ℝ → EuclideanSpace ℝ (Fin n))} {lam : ℝ}
    (hlam : lam < 0)
    (hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s)
    (hid : ∀ f s, φ f s s = id)
    (hcocycle : ∀ f g t₁ t₂ t₃, t₁ ≤ t₂ → t₂ ≤ t₃ →
      φ g t₂ t₃ ∘ φ f t₁ t₂ = φ (concatInput f g t₂) t₁ t₃)
    (hshift : ∀ f T t₁ t₂, φ f t₁ t₂ = φ (fun s ↦ f (s + T)) (t₁ - T) (t₂ - T))
    (hcont : ∀ t₁ t₂, t₁ ≤ t₂ →
      Continuous (fun f : UniformFun ℝ (EuclideanSpace ℝ (Fin n)) ↦
        UniformFun.ofFun (φ (UniformFun.toFun f) t₁ t₂)))
    (hexp : ∀ f ∈ U, ∀ x y : M, ∀ t : ℝ, 0 ≤ t →
      dist (φ f 0 t x) (φ f 0 t y) ≤ Real.exp (lam * t) * dist x y)
    {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (_hf_lm : IsMeasurableBoundedLocIntegrable f)
    (hf : UniformFun.ofFun f ∈ closure (UniformFun.ofFun '' finitelyConcatenated U))
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ContractingWith ⟨Real.exp (lam * (t₂ - t₁)), (Real.exp_pos _).le⟩ (φ f t₁ t₂) :=
  metricSpace_closure_contraction hlam hconst hid hcocycle hshift hcont hexp hf ht

/-- **Erratum counterexample for `root.tex` line 604 (`t₁ > t₂`)**: reversing the time order to
`t₁ > t₂` breaks contraction even for the damped scalar exponential flow `ODE.expFlow`. -/
theorem not_contracting_of_reversed_time_order (u : ℝ → ℝ) (K : ℝ≥0) :
    ¬ ContractingWith K (expFlow u 1 0) := by
  intro hK
  have hdist : dist (expFlow u 1 0 1) (expFlow u 1 0 0) ≤ (K : ℝ) * dist (1 : ℝ) 0 :=
    hK.2.dist_le_mul 1 0
  have hval : dist (expFlow u 1 0 1) (expFlow u 1 0 0) = Real.exp 1 := by
    simp [expFlow_def, abs_of_pos (Real.exp_pos _)]
  have hKlt : (K : ℝ) < 1 := hK.1
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  simp only [dist_zero_right, Real.norm_eq_abs, abs_one, mul_one] at hdist
  linarith

end MetricSpaceContraction

/-! ### 2. ODE Contraction and Entrainment to Periodic Inputs (Section 5.2 & Section 4.1) -/

section ODEPeriodicEntrainment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Geodesic contraction along forced solutions (`arXiv:2310.03241`, line 643)**: if `f` is `C¹`,
`x' = f x + c` is uniformly contractive on `B` with respect to `M` at rate `β > 0`, and
`u : ℝ → EuclideanSpace ℝ ι` is continuous with `u t ∈ B` for all `t ∈ [t₀, t₁]`, then any two
solutions `x, y` of `z' = f z + u t` on `[t₀, t₁]` satisfy
`riemannianDist M (x t₁) (y t₁) ≤ exp (-(β / 2) * (t₁ - t₀)) * riemannianDist M (x t₀) (y t₀)`. -/
theorem riemannianDist_sol_le_of_uniformlyContractiveOn_add
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {B : Set (EuclideanSpace ℝ ι)}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf_c1 : ContDiff ℝ 1 f)
    (hcon : IsUniformlyContractiveOn (fun c x ↦ f x + c) B M β)
    {u : ℝ → EuclideanSpace ℝ ι} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hu_cont : Continuous u)
    (hu_mem : ∀ t ∈ Set.Icc t₀ t₁, u t ∈ B)
    {x y : ℝ → EuclideanSpace ℝ ι}
    (hx : IsNonautODESolOn (fun t z ↦ f z + u t) x (Set.Icc t₀ t₁))
    (hy : IsNonautODESolOn (fun t z ↦ f z + u t) y (Set.Icc t₀ t₁)) :
    riemannianDist M (x t₁) (y t₁) ≤
      Real.exp (-(β / 2) * (t₁ - t₀)) * riemannianDist M (x t₀) (y t₀) := by
  let F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun t z ↦ f z + u t
  have hf_cont : Continuous f := hf_c1.continuous
  have hf_deriv_cont : Continuous (fun z ↦ fderiv ℝ f z) := hf_c1.continuous_fderiv one_ne_zero
  have hF_cont : Continuous (uncurry F) :=
    (hf_cont.comp continuous_snd).add (hu_cont.comp continuous_fst)
  have hF_deriv_cont :
      Continuous (fun p : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ (F p.1) p.2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ ι ↦ fderiv ℝ (F p.1) p.2) =
        fun p ↦ fderiv ℝ f p.2 := by
      funext p
      exact fderiv_add_const (u p.1)
    rw [heq]
    exact hf_deriv_cont.comp continuous_snd
  exact riemannianDist_sol_le hF_cont hF_deriv_cont (hcon.comp_input hu_mem) hx hy
    (Set.right_mem_Icc.mpr ht)

/-- **Poincaré map geodesic contraction**: under the hypotheses of
`riemannianDist_sol_le_of_uniformlyContractiveOn_add` with globally Lipschitz `f` and `0 < T`,
the time-`T` flow map `x₀ ↦ nonautFlowGlobal (fun t z ↦ f z + u t) 0 x₀ T` is a strict contraction
with respect to `Matrix.riemannianDist M` with contraction factor `Real.exp (-(β / 2) * T) < 1`. -/
theorem riemannianDist_poincareMap_contracting
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {K : ℝ}
    {B : Set (EuclideanSpace ℝ ι)}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf_c1 : ContDiff ℝ 1 f)
    (hf_lip : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖)
    (hcon : IsUniformlyContractiveOn (fun c x ↦ f x + c) B M β)
    {u : ℝ → EuclideanSpace ℝ ι} {T : ℝ} (hT : 0 < T)
    (hu_cont : Continuous u)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, u t ∈ B)
    (x₀ y₀ : EuclideanSpace ℝ ι) :
    riemannianDist M
        (nonautFlowGlobal (fun t z ↦ f z + u t) 0 x₀ T)
        (nonautFlowGlobal (fun t z ↦ f z + u t) 0 y₀ T) ≤
      Real.exp (-(β / 2) * T) * riemannianDist M x₀ y₀ := by
  let F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun t z ↦ f z + u t
  have hF_cont : ContinuousOn (uncurry F) (Set.Icc 0 T ×ˢ Set.univ) :=
    (hf_c1.continuous.comp continuous_snd).continuousOn.add
      (hu_cont.continuousOn.comp continuousOn_fst (fun p hp ↦ hp.1))
  have hF_lip : ∀ τ ∈ Set.Icc 0 T, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖ := by
    intro τ _ x y
    simpa only [F, add_sub_add_right_eq_sub] using hf_lip x y
  have hsol : ∀ z₀ : EuclideanSpace ℝ ι,
      IsNonautODESolOn F (nonautFlowGlobal F 0 z₀) (Set.Icc 0 T) := by
    intro z₀ t ht
    have heq : Set.EqOn (nonautFlowGlobal F 0 z₀) (nonautFlow F 0 T 0 z₀) (Set.Icc 0 T) :=
      fun s hs ↦ nonautFlowGlobal_eq_nonautFlow (Set.left_mem_Icc.mpr hT.le) hs hF_cont hF_lip z₀
    have hd := (hasDerivWithinAt_nonautFlow (Set.left_mem_Icc.mpr hT.le) hF_cont hF_lip z₀ ht).congr
      heq (heq ht)
    rwa [← heq ht] at hd
  have hdec := riemannianDist_sol_le_of_uniformlyContractiveOn_add
    hf_c1 hcon hT.le hu_cont hu_mem (hsol x₀) (hsol y₀)
  simpa only [nonautFlowGlobal_init, sub_zero] using hdec

/-- **Unique Poincaré fixed point**: under the hypotheses of
`riemannianDist_poincareMap_contracting`, the period-`T` Poincaré map admits a unique fixed point
`x_* : EuclideanSpace ℝ ι`. -/
theorem existsUnique_poincareMap_fixedPoint
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {K : ℝ}
    {B : Set (EuclideanSpace ℝ ι)}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf_c1 : ContDiff ℝ 1 f)
    (hf_lip : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖)
    (hcon : IsUniformlyContractiveOn (fun c x ↦ f x + c) B M β)
    {u : ℝ → EuclideanSpace ℝ ι} {T : ℝ} (hT : 0 < T)
    (hu_cont : Continuous u)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, u t ∈ B) :
    ∃! xStar : EuclideanSpace ℝ ι,
      nonautFlowGlobal (fun t z ↦ f z + u t) 0 xStar T = xStar := by
  have hcon' := isUniformlyContractiveOn_iff.mp hcon
  have hM_c1 : ContDiff ℝ 1 M := hcon'.1
  have hM_pd : IsUniformlyPosDef M := hcon'.2.1
  have hβ_pos : 0 < β := hcon'.2.2.1
  have hfactor_lt : Real.exp (-(β / 2) * T) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  exact existsUnique_fixedPoint_of_riemannianDist_contracting
    hM_c1.continuous hM_pd (Real.exp_pos _).le hfactor_lt
    (riemannianDist_poincareMap_contracting hf_c1 hf_lip hcon hT hu_cont hu_mem)

/-- **Entrainment to periodic inputs (`arXiv:2310.03241`, lines 351–354 and 643)**: if `f` is `C¹`
and globally Lipschitz and `x' = f x + c` is uniformly contractive on `B` with respect to `M` at
rate `β > 0`, then `x' = f x + u` entrains to every continuous periodic input `u` taking values in
`B` on `[0, ∞)`. -/
theorem entrainsToPeriodicInputs_of_uniformlyContractiveOn_add
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {K : ℝ}
    {B : Set (EuclideanSpace ℝ ι)}
    {M : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : ℝ}
    (hf_c1 : ContDiff ℝ 1 f)
    (hf_lip : ∀ x y, ‖f x - f y‖ ≤ K * ‖x - y‖)
    (hcon : IsUniformlyContractiveOn (fun c x ↦ f x + c) B M β) :
    EntrainsToPeriodicInputs (fun x c ↦ f x + c)
      {u : ℝ → EuclideanSpace ℝ ι | Continuous u ∧ ∀ t ≥ 0, u t ∈ B} := by
  rw [entrainsToPeriodicInputs_iff]
  intro T u hu_per ⟨hu_cont, hu_mem⟩
  rw [periodicFromZero_iff] at hu_per
  have hT : 0 < T := hu_per.1
  let F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun t z ↦ f z + u t
  have hF_cont : Continuous (uncurry F) :=
    (hf_c1.continuous.comp continuous_snd).add (hu_cont.comp continuous_fst)
  have hF_lip : ∀ τ : ℝ, ∀ x y, ‖F τ x - F τ y‖ ≤ K * ‖x - y‖ := by
    intro τ x y
    simpa only [F, add_sub_add_right_eq_sub] using hf_lip x y
  obtain ⟨xStar, hxStar_fix, hxStar_uniq⟩ := existsUnique_poincareMap_fixedPoint
    hf_c1 hf_lip hcon hT hu_cont (fun t ht ↦ hu_mem t ht.1)
  let γ : ℝ → EuclideanSpace ℝ ι := nonautFlowGlobal F 0 xStar
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (F t (γ t)) t := fun t ↦
    hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 xStar t
  have hγ_sol : IsNonautODESolOn F γ (Set.Ici 0) := fun t _ ↦
    (hγ_deriv t).hasDerivWithinAt
  have hγ_per : PeriodicFromZero T γ := by
    rw [periodicFromZero_iff]
    refine ⟨hT, fun t ht ↦ ?_⟩
    have h1 : Set.EqOn (fun s ↦ γ (s + T)) (nonautFlow F 0 t 0 xStar) (Set.Icc 0 t) := by
      refine eq_nonautFlow_of_hasDerivAt (Set.left_mem_Icc.mpr ht)
        hF_cont.continuousOn (fun τ _ x y ↦ hF_lip τ x y)
        (fun s _ ↦ ((hγ_deriv (s + T)).comp_add_const s T).continuousAt.continuousWithinAt)
        (by simpa only [γ, zero_add] using hxStar_fix) ?_
      intro s hs
      have hcomp : HasDerivAt (fun r ↦ γ (r + T)) (F (s + T) (γ (s + T))) s :=
        (hγ_deriv (s + T)).comp_add_const s T
      have hF_per : F (s + T) (γ (s + T)) = F s (γ (s + T)) := by
        simp only [F, hu_per.2 s hs.1.le]
      rwa [hF_per] at hcomp
    have h2 : nonautFlowGlobal F 0 xStar t = nonautFlow F 0 t 0 xStar t :=
      nonautFlowGlobal_eq_nonautFlow (Set.left_mem_Icc.mpr ht)
        (Set.right_mem_Icc.mpr ht) hF_cont.continuousOn (fun τ _ x y ↦ hF_lip τ x y) xStar
    exact (h1 (Set.right_mem_Icc.mpr ht)).trans h2.symm
  have hsol_eq_flow : ∀ (x : ℝ → EuclideanSpace ℝ ι),
      IsNonautODESolOn F x (Set.Ici 0) → ∀ t ≥ 0,
        x t = nonautFlowGlobal F 0 (x 0) t := by
    intro x hx t ht
    have h1 : Set.EqOn x (nonautFlow F 0 t 0 (x 0)) (Set.Icc 0 t) := by
      refine eq_nonautFlow_of_hasDerivWithinAt (Set.left_mem_Icc.mpr ht)
        hF_cont.continuousOn (fun τ _ x y ↦ hF_lip τ x y)
        (fun s hs ↦ (hx s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self) rfl ?_
      intro s hs
      exact (hx s hs.1).mono Set.Icc_subset_Ici_self
    have h2 : nonautFlowGlobal F 0 (x 0) t = nonautFlow F 0 t 0 (x 0) t :=
      nonautFlowGlobal_eq_nonautFlow (Set.left_mem_Icc.mpr ht)
        (Set.right_mem_Icc.mpr ht) hF_cont.continuousOn (fun τ _ x y ↦ hF_lip τ x y) (x 0)
    exact (h1 (Set.right_mem_Icc.mpr ht)).trans h2.symm
  have hcon' := isUniformlyContractiveOn_iff.mp hcon
  refine ⟨γ, hγ_per, hγ_sol, ?_, ?_⟩
  · intro γ' hγ'_per hγ'_sol t ht
    rw [periodicFromZero_iff] at hγ'_per
    have hfix' : nonautFlowGlobal F 0 (γ' 0) T = γ' 0 := by
      rw [← hsol_eq_flow γ' hγ'_sol T hT.le]
      simpa only [zero_add] using hγ'_per.2 0 le_rfl
    have hinit_eq : γ' 0 = xStar := hxStar_uniq (γ' 0) hfix'
    rw [hsol_eq_flow γ' hγ'_sol t ht, hinit_eq]
  · intro x hx
    obtain ⟨a, ha_pos, ha_low⟩ :=
      hcon'.2.1.exists_sqrt_mul_norm_sub_le_riemannianDist hcon'.1.continuous
    have hsqrta_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
    have hbound : ∀ t ≥ 0,
        ‖x t - γ t‖ ≤
          (riemannianDist M (x 0) (γ 0) / Real.sqrt a) * Real.exp (-(β / 2) * t) := by
      intro t ht
      have hdist := riemannianDist_sol_le_of_uniformlyContractiveOn_add
        hf_c1 hcon ht hu_cont (fun s hs ↦ hu_mem s hs.1)
        (fun s hs ↦ (hx s hs.1).mono Set.Icc_subset_Ici_self)
        (fun s hs ↦ (hγ_sol s hs.1).mono Set.Icc_subset_Ici_self)
      simp only [sub_zero] at hdist
      have hlow := ha_low (x t) (γ t)
      rw [div_mul_eq_mul_div, le_div_iff₀ hsqrta_pos]
      calc ‖x t - γ t‖ * Real.sqrt a
          = Real.sqrt a * ‖x t - γ t‖ := mul_comm _ _
        _ ≤ riemannianDist M (x t) (γ t) := hlow
        _ ≤ Real.exp (-(β / 2) * t) * riemannianDist M (x 0) (γ 0) := hdist
        _ = riemannianDist M (x 0) (γ 0) * Real.exp (-(β / 2) * t) := mul_comm _ _
    have hlim_zero : Tendsto
        (fun t ↦ (riemannianDist M (x 0) (γ 0) / Real.sqrt a) * Real.exp (-(β / 2) * t))
        atTop (nhds 0) := by
      have hβ_half : 0 < β / 2 := half_pos hcon'.2.2.1
      have hexp_tendsto : Tendsto (fun t : ℝ ↦ Real.exp (-(β / 2) * t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ_half))
      simpa only [mul_zero] using
        hexp_tendsto.const_mul (riemannianDist M (x 0) (γ 0) / Real.sqrt a)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, hbound⟩)

end ODEPeriodicEntrainment

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete Section 5.2 witness on `ℝ`: the scalar exponential flow `ODE.expFlow` restricted to
the step-approximated input `t ↦ if t ∈ Set.Ico 0 1 then t else 0` is a strict contraction for
every `t₁ < t₂`. -/
theorem expFlow_metricSpace_closure_contraction_witness {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ContractingWith ⟨Real.exp (-1 * (t₂ - t₁)), (Real.exp_pos _).le⟩
      (expFlow (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then t else 0) t₁ t₂) := by
  let B : Set ℝ := Set.Icc (-1) 1
  let U : Set (ℝ → ℝ) := Set.image (fun c _ ↦ c) B
  have hc₀ : (0 : ℝ) ∈ B := ⟨by norm_num, by norm_num⟩
  have hconst : ∀ f ∈ U, ∀ s t : ℝ, f (s + t) = f s := by
    rintro f ⟨c, _, rfl⟩ s t
    rfl
  have hid : ∀ f s, expFlow f s s = id := fun f s ↦ by
    ext x
    simp [expFlow_def]
  have hcocycle : ∀ f g s₁ s₂ s₃, s₁ ≤ s₂ → s₂ ≤ s₃ →
      expFlow g s₂ s₃ ∘ expFlow f s₁ s₂ = expFlow (concatInput f g s₂) s₁ s₃ :=
    fun f g s₁ s₂ s₃ _ _ ↦ by
    ext x
    simp only [Function.comp_apply, expFlow_def]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hshift : ∀ f T s₁ s₂,
      expFlow f s₁ s₂ = expFlow (fun t ↦ f (t + T)) (s₁ - T) (s₂ - T) := fun f T s₁ s₂ ↦ by
    ext x
    simp only [expFlow_def]
    congr 2
    ring
  have hcontract : ∀ f ∈ U, ∀ t ≥ 0, ∀ x y : ℝ,
      dist (expFlow f 0 t x) (expFlow f 0 t y) ≤ Real.exp (-1 * t) * dist x y := by
    intro f _ t _ x y
    simp only [expFlow_def, sub_zero, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (Real.exp_pos _), neg_one_mul]
    exact le_rfl
  have hf_mem :
      UniformFun.ofFun (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then t else 0) ∈
        closure (UniformFun.ofFun '' finitelyConcatenated U) :=
    mem_closure_finitelyConcatenated_of_continuousOn zero_le_one hc₀
      continuousOn_id fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hφ_cont : ContinuousAt
      (fun u : ℝ →ᵤ ℝ ↦ (UniformFun.ofFun (expFlow (UniformFun.toFun u) t₁ t₂) : ℝ →ᵤ ℝ))
      (UniformFun.ofFun (fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then t else 0)) := by
    have hconst_map :
        (fun u : ℝ →ᵤ ℝ ↦
          (UniformFun.ofFun (expFlow (UniformFun.toFun u) t₁ t₂) : ℝ →ᵤ ℝ)) =
          fun _ ↦ UniformFun.ofFun (fun x ↦ Real.exp (-(t₂ - t₁)) * x) :=
      rfl
    rw [hconst_map]
    exact continuousAt_const
  exact contractingWith_of_mem_closure_finitelyConcatenated
    (by norm_num : (-1 : ℝ) < 0) hconst hid hcocycle hshift hcontract ht hf_mem hφ_cont

/-- Concrete 2-dimensional periodic-entrainment witness: `x' = -x + u(t)` on
`EuclideanSpace ℝ (Fin 2)` entrains to every continuous periodic input taking values in
`Metric.closedBall 0 1`. -/
theorem entrainsToPeriodicInputs_neg_id_add_witness :
    EntrainsToPeriodicInputs (fun (x c : EuclideanSpace ℝ (Fin 2)) ↦ -x + c)
      {u : ℝ → EuclideanSpace ℝ (Fin 2) |
        Continuous u ∧ ∀ t ≥ 0, u t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1} := by
  have hunif : IsUniformlyContractiveOn
      (fun (c : EuclideanSpace ℝ (Fin 2)) x ↦ -x + c)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 := by
    rw [isUniformlyContractiveOn_iff]
    refine ⟨contDiff_const, isUniformlyPosDef_const PosDef.one, by norm_num,
      fun c _ ↦ ⟨contDiff_id.neg.add contDiff_const, fun x ↦ ?_⟩⟩
    have hdef : deformationMatrix (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y + c) x = -1 := by
      have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -y + c) =
          fun y ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin y + c := by
        ext y i
        simp [Matrix.toEuclideanLin]
      rw [hfun, deformationMatrix_affine]
    rw [riemannianContractOp_const_metric, hdef, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
      ← two_smul ℝ (-1 : Matrix (Fin 2) (Fin 2) ℝ), smul_neg]
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖(-x) - (-y)‖ ≤ 1 * ‖x - y‖ := by
    intro x y
    rw [one_mul, neg_sub_neg, norm_sub_rev]
  exact entrainsToPeriodicInputs_of_uniformlyContractiveOn_add contDiff_id.neg hlip hunif

end Witnesses

end Papers.arxiv_2310_03241
