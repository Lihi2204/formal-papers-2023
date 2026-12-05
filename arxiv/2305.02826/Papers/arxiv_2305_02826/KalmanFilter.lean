module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Virgo, "Unifilar Machines and the
   Adjoint Structure of Bayesian Filtering", arXiv:2305.02826 (v2),
   https://arxiv.org/abs/2305.02826, DOI: https://doi.org/10.4204/EPTCS.397.18. Original paper
   copyright (c) 2023 Nathaniel Virgo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.MarkovCategory.BorelStoch
public import Papers.arxiv_2305_02826.FilteringAdjunction
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Measurability

import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import TauCeti.Analysis.Matrix.PosDef

/-!
# The Correlated-Noise Kalman Filter and `BorelStoch` Transducer Results

Formalization of the Section 1.1 `BorelStoch` conditional-determinism theorem (line 684),
Example 2.8 (correlated-noise linear-Gaussian Kalman filter in `BorelStoch`, lines 1889–1975),
Example 2.8 statement-refinement counterexamples and positive/repaired statements, and the
Section 3 Borel–Cantor diagonalization and countable-input transducer conjecture (lines 2373–2381)
of Nathaniel Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian Filtering*
(`arXiv:2305.02826v2`), under standard Lean axioms.

## Main declarations

* `kalmanDynamicalMachine`, `kalman_prediction_law`, `kalman_prediction_disintegration`,
  `isConditional_kalman_prediction`: linear-Gaussian machine `(H, κ)` and Gaussian conditioning.
* `standardBorelSpace_posSemidefMatrix`, `standardBorelSpace_posDefMatrix`, `kalmanFilterPSD`,
  `kalmanFilterPD`, `kalman_jacobs_filtering_eq_psd`, `kalman_jacobs_filtering_eq_pd`,
  `kalmanFilterToBayesianFilterPSD`, `kalmanFilterToBayesianFilterPD`,
  `kalmanFilterPD_positive_witness`: Kalman filters, `ψ^□`, and non-degenerate PD witness.
* `not_kalman_jacobs_filtering_eq_paperUnshifted_pd`, `not_posDef_kalmanPosteriorCov_noiseless`,
  `isEmpty_isTerminal_unifilarMealy_borelStoch_real_bool`: counterexamples and Borel–Cantor
  non-terminality on `(ℝ, Bool)` in `BorelStoch`.
* `exists_deterministic_isGASEq₂_of_isConditional_of_isDeterministicGiven_borelStoch`:
  every conditional of a morphism deterministic given `X` in `BorelStoch` is `f^•`-g.a.s. equal
  to a deterministic morphism.
* `BorelStochCountableTransducerConjecture`, `borelStochCountableTransducerConjecture_def`,
  `borelStochCountableTransducerConjecture_iff`: countable-input terminal transducer conjecture
  in `BorelStoch`.

## Source correspondence

* `act2023.tex` (`arXiv:2305.02826v2`, Sections 1.1, 2, and 3):
  - Conditionals of morphisms deterministic given `X` in `BorelStoch` (Section 1.1, line 684):
    `exists_deterministic_isGASEq₂_of_isConditional_of_isDeterministicGiven_borelStoch`.
  - Example 2.8 (`\label{kalman-filter-example}`, Eq. `(21)` `\label{gaussian-conditional}`,
    lines 1901–1975) and Jacobs' filtering equation Eq. `(19)`: `kalmanDynamicalMachine`,
    `kalman_prediction_law`,
    `kalman_prediction_disintegration`, `isConditional_kalman_prediction`, `kalmanFilterPSD`,
    `kalmanFilterPD`, `kalman_jacobs_filtering_eq_psd`, `kalman_jacobs_filtering_eq_pd`,
    `kalmanFilterToBayesianFilterPSD`, `kalmanFilterToBayesianFilterPD`,
    `kalmanFilterPD_positive_witness`.
  - Non-existence of terminal unifilar Mealy transducers in `BorelStoch` (Section 3,
    lines 2373–2380): `isEmpty_isTerminal_unifilarMealy_borelStoch_real_bool`,
    `not_hasTerminal_unifilarMealy_borelStoch_real_bool`,
    `isEmpty_isTerminal_mealyMachine_borelStoch_real_bool`,
    `not_hasTerminal_mealyMachine_borelStoch_real_bool`.
  - Countable-input terminal transducer conjecture in `BorelStoch` (Section 3, line 2381):
    `BorelStochCountableTransducerConjecture`, `borelStochCountableTransducerConjecture_def`,
    `borelStochCountableTransducerConjecture_iff`.

## Formalization notes

* Example 2.8 (`act2023.tex`, lines 1932–1966, Eq. `(21)` `\label{gaussian-conditional}`,
  documented in `Papers/arxiv_2305_02826/README.md` under `## Formalization Notes`):
  1. For nonzero predicted mean `s̄ = A h̄ = (A_O h̄, A_H h̄)`, the Gaussian conditional mean is
     `A_H h̄ + Σ'_{HO} (Σ'_{OO})⁻ (o - A_O h̄)` (`kalmanPosteriorMean`) rather than the unshifted
     expression `Σ'_{HO} (Σ'_{OO})⁻ o` of Eq. `(21)`
     (`not_kalman_jacobs_filtering_eq_paperUnshifted_pd`).
  2. General positive-semidefinite noise `Σ ⪰ 0` preserves positive-semidefinite covariances
     (`posSemidef_kalmanPosteriorCov`, `kalmanFilterPSD`) rather than strict positive definiteness
     (`not_posDef_kalmanPosteriorCov_noiseless`), whereas strict positive definiteness `Σ ≻ 0`
     preserves strictly positive-definite covariances (`posDef_kalmanPosteriorCov`,
     `kalmanFilterPD`, witnessed non-vacuously by `kalmanFilterPD_positive_witness`).
-/

@[expose] public section
namespace Papers.arxiv_2305_02826
open CategoryTheory CategoryTheory.MarkovCategory MonoidalCategory CopyDiscardCategory ComonObj
open PaperLib.CategoryTheory.MarkovCategory
  BraidedCategory MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix RealInnerProductSpace ProbabilityTheory

/-! ### 1. Linear-Gaussian comb machine `(H, κ)` in `BorelStoch.{0}` -/
section DynamicalMachine
private lemma measurable_sumEquivProd {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Measurable (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (ι ⊕ κ) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  EuclideanSpace.sumEquivProd.continuous.measurable
/-- Euclidean hidden-state object `H = ℝ^n` in `BorelStoch.{0}`. -/
abbrev kalmanStateObj (n : ℕ) : BorelStoch.{0} := BorelStoch.of (EuclideanSpace ℝ (Fin n))
/-- Euclidean observation object `O = ℝ^m` in `BorelStoch.{0}`. -/
abbrev kalmanObsObj (m : ℕ) : BorelStoch.{0} := BorelStoch.of (EuclideanSpace ℝ (Fin m))

variable {n m : ℕ} (A_O : Matrix (Fin m) (Fin n) ℝ) (A_H : Matrix (Fin n) (Fin n) ℝ)
/-- Stacked `(m + n) × n` observation-and-transition matrix `A = [A_O; A_H]`. -/
def kalmanSystemMatrix : Matrix (Fin m ⊕ Fin n) (Fin n) ℝ := Matrix.fromRows A_O A_H
/-- First block component of `kalmanSystemMatrix A_O A_H` under `EuclideanSpace.sumEquivProd`. -/
theorem sumEquivProd_fst_kalmanSystemMatrix (h : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.sumEquivProd ((kalmanSystemMatrix A_O A_H).toEuclideanLin h)).1 =
      A_O.toEuclideanLin h := by
  ext i; change (((kalmanSystemMatrix A_O A_H).toEuclideanLin h).ofLp (Sum.inl i)) = _
  have h1 := Matrix.ofLp_toLpLin (p := 2) (q := 2) (kalmanSystemMatrix A_O A_H) h
  simpa only [Matrix.toLin'_apply] using (congr_arg (· (Sum.inl i)) h1).trans
    (congr_arg (· i) (Matrix.ofLp_toLpLin (p := 2) (q := 2) A_O h)).symm
/-- Second block component of `kalmanSystemMatrix A_O A_H` under `EuclideanSpace.sumEquivProd`. -/
theorem sumEquivProd_snd_kalmanSystemMatrix (h : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.sumEquivProd ((kalmanSystemMatrix A_O A_H).toEuclideanLin h)).2 =
      A_H.toEuclideanLin h := by
  ext i; change (((kalmanSystemMatrix A_O A_H).toEuclideanLin h).ofLp (Sum.inr i)) = _
  have h1 := Matrix.ofLp_toLpLin (p := 2) (q := 2) (kalmanSystemMatrix A_O A_H) h
  simpa only [Matrix.toLin'_apply] using (congr_arg (· (Sum.inr i)) h1).trans
    (congr_arg (· i) (Matrix.ofLp_toLpLin (p := 2) (q := 2) A_H h)).symm

/-- Linear-Gaussian transition-observation morphism `κ : 𝟙_ BorelStoch.{0} ⊗ H ⟶ O ⊗ H`. -/
noncomputable def kalmanDynamicalStep (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    𝟙_ BorelStoch.{0} ⊗ kalmanStateObj n ⟶ kalmanObsObj m ⊗ kalmanStateObj n where
  hom := ⟨fun p ↦ (multivariateGaussian ((kalmanSystemMatrix A_O A_H).toEuclideanLin p.2) S).map
      EuclideanSpace.sumEquivProd, by
    have hlin := (kalmanSystemMatrix A_O A_H).toEuclideanLin.continuous_of_finiteDimensional
    exact (Measure.measurable_map _ measurable_sumEquivProd).comp <|
      measurable_multivariateGaussian.comp
        ((hlin.measurable.comp measurable_snd).prodMk measurable_const)⟩
  isMarkov := ⟨fun _ ↦ ⟨by
    change ((multivariateGaussian _ S).map EuclideanSpace.sumEquivProd) Set.univ = 1
    rw [Measure.map_apply measurable_sumEquivProd .univ, Set.preimage_univ, measure_univ]⟩⟩
/-- Kernel evaluation formula for `kalmanDynamicalStep`. -/
theorem kalmanDynamicalStep_hom_apply (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (u : PUnit.{1}) (h : EuclideanSpace ℝ (Fin n)) :
    (kalmanDynamicalStep A_O A_H S).hom (u, h) = (multivariateGaussian
      ((kalmanSystemMatrix A_O A_H).toEuclideanLin h) S).map EuclideanSpace.sumEquivProd := rfl
/-- Linear-Gaussian readout morphism `κ^• : H ⟶ O` sending `h` to `N(A_O h, Σ_{OO})`. -/
noncomputable def kalmanDynamicalReadout (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    kalmanStateObj n ⟶ kalmanObsObj m where
  hom := ⟨fun h ↦ multivariateGaussian (A_O.toEuclideanLin h) (S.submatrix Sum.inl Sum.inl), by
    exact measurable_multivariateGaussian.comp
      (A_O.toEuclideanLin.continuous_of_finiteDimensional.measurable.prodMk measurable_const)⟩
  isMarkov := ⟨fun h ↦ (inferInstance : IsProbabilityMeasure
    (multivariateGaussian (A_O.toEuclideanLin h) (S.submatrix Sum.inl Sum.inl)))⟩
@[simp] theorem kalmanDynamicalReadout_hom_apply (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (h : EuclideanSpace ℝ (Fin n)) : (kalmanDynamicalReadout A_O S).hom h =
      multivariateGaussian (A_O.toEuclideanLin h) (S.submatrix Sum.inl Sum.inl) := rfl

private lemma discard_unit_tensor_comp_leftUnitor_apply {X O : BorelStoch.{0}} (r : X ⟶ O)
    (u : PUnit.{1}) (x : X.obj) :
    (((ε[𝟙_ BorelStoch.{0}] ⊗ₘ r) ≫ (λ_ O).hom).hom) (u, x) = r.hom x := by
  rw [discard_unit, id_tensorHom, leftUnitor_naturality, BorelStoch.comp_hom,
    BorelStoch.leftUnitor_hom_hom, Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
/-- Linear-Gaussian comb machine `(H, κ)` in `BorelStoch.{0}` with correlated noise `Σ`. -/
@[implicit_reducible] noncomputable def kalmanDynamicalMachine
    {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hS : S.PosSemidef) :
    CombMachine BorelStoch.{0} (𝟙_ BorelStoch.{0}) (kalmanObsObj m) :=
  ⟨kalmanStateObj n, kalmanDynamicalStep A_O A_H S, kalmanDynamicalReadout A_O S, by
    ext ⟨u, h⟩ : 2; rw [BorelStoch.marginalFst_hom, Kernel.fst_apply, kalmanDynamicalStep_hom_apply,
      discard_unit_tensor_comp_leftUnitor_apply, kalmanDynamicalReadout_hom_apply,
      Measure.map_map measurable_fst measurable_sumEquivProd]
    have hfst : Prod.fst ∘ (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (Fin m ⊕ Fin n) → _) =
        fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ x (Sum.inl i)) := rfl
    rw [hfst, TauCeti.Probability.map_comp_multivariateGaussian _ hS Sum.inl]
    exact congr_arg (multivariateGaussian · _) (sumEquivProd_fst_kalmanSystemMatrix _ _ h)⟩
end DynamicalMachine

/-! ### 2. Gaussian prediction and Moore–Penrose conditioning -/
section PredictionAndConditioning
private lemma multivariateGaussian_conv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef)
    (hS₂ : S₂.PosSemidef) : multivariateGaussian m₁ S₁ ∗ multivariateGaussian m₂ S₂ =
      multivariateGaussian (m₁ + m₂) (S₁ + S₂) := by
  apply Measure.ext_of_charFun; ext t
  rw [charFun_conv, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian (hS₁.add hS₂), ← Complex.exp_add]
  congr 1; rw [inner_add_right, Matrix.add_mulVec, dotProduct_add]; push_cast; ring
private lemma bind_affine_multivariateGaussian {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (L : Matrix κ ι ℝ) {S : Matrix κ κ ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m₀ S₀).bind (fun h ↦ multivariateGaussian (L.toEuclideanLin h) S) =
      multivariateGaussian (L.toEuclideanLin m₀) (L * S₀ * L.transpose + S) := by
  have hL : Measurable (fun h : EuclideanSpace ℝ ι ↦ L.toEuclideanLin h) :=
    L.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hm : Measurable (fun h ↦ multivariateGaussian (L.toEuclideanLin h) S) :=
    measurable_multivariateGaussian.comp (hL.prodMk measurable_const)
  have hshift : ∀ h : EuclideanSpace ℝ ι, multivariateGaussian (L.toEuclideanLin h) S =
      (multivariateGaussian 0 S).map (fun z ↦ L.toEuclideanLin h + z) := fun h ↦ by
    simpa only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, map_zero, zero_add, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one, add_comm] using
      (TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ κ) hS 1
        (L.toEuclideanLin h)).symm
  have hconv : (multivariateGaussian m₀ S₀).bind
      (fun h ↦ multivariateGaussian (L.toEuclideanLin h) S) =
      ((multivariateGaussian m₀ S₀).map (fun h ↦ L.toEuclideanLin h + 0)) ∗
        multivariateGaussian 0 S := by
    ext s hs; have hL0 : Measurable (fun h ↦ L.toEuclideanLin h + 0) := hL.add measurable_const
    rw [Measure.bind_apply hs hm.aemeasurable, Measure.conv, Measure.map_apply measurable_add hs,
      Measure.prod_apply (hs.preimage measurable_add),
      lintegral_map (measurable_measure_prodMk_left (hs.preimage measurable_add)) hL0]
    refine lintegral_congr fun h ↦ ?_
    rw [hshift h, Measure.map_apply (measurable_const_add _) hs]; simp only [add_zero]; rfl
  rw [hconv, TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ L 0,
    multivariateGaussian_conv _ _ (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS₀.mul_mul_conjTranspose_same L) hS, add_zero, add_zero]
private lemma id_unit_tensor_hom_apply {k : ℕ} {X : BorelStoch.{0}} (ψ : X ⟶ kalmanStateObj k)
    (x : X.obj) : ((𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ ψ).hom) (PUnit.unit, x) =
      (ψ.hom x).map (Prod.mk PUnit.unit) := by
  have : IsMarkovKernel (ψ.hom : Kernel X.obj (EuclideanSpace ℝ (Fin k))) := ψ.isMarkov
  ext s hs; rw [BorelStoch.tensorHom_hom, BorelStoch.id_hom, Kernel.parallelComp_apply' hs,
    Kernel.id_apply, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    Measure.map_apply measurable_prodMk_left hs]
/-- Gaussian state distribution `p : 𝟙_ BorelStoch.{0} ⟶ H` with mean `m₀` and covariance `S_p`. -/
noncomputable def gaussianState {k : ℕ} (m₀ : EuclideanSpace ℝ (Fin k))
    (S_p : Matrix (Fin k) (Fin k) ℝ) : 𝟙_ BorelStoch.{0} ⟶ kalmanStateObj k :=
  BorelStoch.ofKernel (Kernel.const PUnit.{1} (multivariateGaussian m₀ S_p))
/-- Kernel evaluation formula for `gaussianState`. -/
theorem gaussianState_hom_apply {k : ℕ} (m₀ : EuclideanSpace ℝ (Fin k))
    (S_p : Matrix (Fin k) (Fin k) ℝ) (u : PUnit.{1}) :
    (gaussianState m₀ S_p).hom u = multivariateGaussian m₀ S_p := rfl

variable {n m : ℕ} (A_O : Matrix (Fin m) (Fin n) ℝ) (A_H : Matrix (Fin n) (Fin n) ℝ)
/-- Predicted joint mean `s̄ = A h̄` in `ℝ^(m + n)`. -/
noncomputable def kalmanPredMean (m₀ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m ⊕ Fin n) := (kalmanSystemMatrix A_O A_H).toEuclideanLin m₀

section ExplicitNoiseCov
variable (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
/-- Predicted joint covariance `Σ' = A Σ_p Aᵀ + Σ`. -/
def kalmanPredCov (S_p : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  kalmanSystemMatrix A_O A_H * S_p * (kalmanSystemMatrix A_O A_H).transpose + S
/-- Affine-shifted Moore–Penrose conditional mean `A_H h̄ + Σ'_{HO} (Σ'_{OO})⁻ (o - A_O h̄)`. -/
noncomputable def kalmanPosteriorMean (m₀ : EuclideanSpace ℝ (Fin n))
    (S_p : Matrix (Fin n) (Fin n) ℝ) (o : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.gaussianCondMean (WithLp.toLp 2 (fun k ↦ kalmanPredMean A_O A_H m₀ (Sum.swap k)))
    ((kalmanPredCov A_O A_H S S_p).submatrix Sum.swap Sum.swap) o
/-- Explicit block formula for `kalmanPosteriorMean` in terms of `Σ'_{HO}` and `(Σ'_{OO})⁻`. -/
theorem kalmanPosteriorMean_eq (m₀ : EuclideanSpace ℝ (Fin n)) (S_p : Matrix (Fin n) (Fin n) ℝ)
    (o : EuclideanSpace ℝ (Fin m)) : kalmanPosteriorMean A_O A_H S m₀ S_p o =
      A_H.toEuclideanLin m₀ + ((kalmanPredCov A_O A_H S S_p).submatrix Sum.inr Sum.inl *
        ((kalmanPredCov A_O A_H S S_p).submatrix Sum.inl Sum.inl).covariancePseudoInverse
        ).toEuclideanLin (o - A_O.toEuclideanLin m₀) := by
  rw [kalmanPosteriorMean, EuclideanSpace.gaussianCondMean_def]
  exact congr_arg₂ (fun a b ↦ a + (_ : Matrix _ _ ℝ).toEuclideanLin (o - b))
    (sumEquivProd_snd_kalmanSystemMatrix A_O A_H m₀)
    (sumEquivProd_fst_kalmanSystemMatrix A_O A_H m₀)
/-- Generalized Schur-complement posterior covariance `Σ'_{HH} - Σ'_{HO} (Σ'_{OO})⁻ Σ'_{OH}`. -/
noncomputable def kalmanPosteriorCov (S_p : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((kalmanPredCov A_O A_H S S_p).submatrix Sum.swap Sum.swap).gaussianCondCov
/-- Explicit block formula for `kalmanPosteriorCov`. -/
theorem kalmanPosteriorCov_eq (S_p : Matrix (Fin n) (Fin n) ℝ) :
    kalmanPosteriorCov A_O A_H S S_p = (kalmanPredCov A_O A_H S S_p).submatrix Sum.inr Sum.inr -
      (kalmanPredCov A_O A_H S S_p).submatrix Sum.inr Sum.inl *
        ((kalmanPredCov A_O A_H S S_p).submatrix Sum.inl Sum.inl).covariancePseudoInverse *
        (kalmanPredCov A_O A_H S S_p).submatrix Sum.inl Sum.inr := by
  rw [kalmanPosteriorCov, Matrix.gaussianCondCov_def]; rfl
/-- Conditional Gaussian Markov kernel `O →ₘ H` for `(kalmanPosteriorMean, kalmanPosteriorCov)`. -/
noncomputable def kalmanCondKernel (m₀ : EuclideanSpace ℝ (Fin n))
    (S_p : Matrix (Fin n) (Fin n) ℝ) :
    Kernel (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) :=
  EuclideanSpace.gaussianCondKernel (WithLp.toLp 2 (fun k ↦ kalmanPredMean A_O A_H m₀ (Sum.swap k)))
    ((kalmanPredCov A_O A_H S S_p).submatrix Sum.swap Sum.swap)
/-- `kalmanCondKernel A_O A_H S m₀ S_p` is a Markov kernel. -/
instance instIsMarkovKalmanCondKernel (m₀ : EuclideanSpace ℝ (Fin n))
    (S_p : Matrix (Fin n) (Fin n) ℝ) : IsMarkovKernel (kalmanCondKernel A_O A_H S m₀ S_p) := by
  rw [kalmanCondKernel]; infer_instance
@[simp] theorem kalmanCondKernel_apply (m₀ : EuclideanSpace ℝ (Fin n))
    (S_p : Matrix (Fin n) (Fin n) ℝ) (o : EuclideanSpace ℝ (Fin m)) :
    kalmanCondKernel A_O A_H S m₀ S_p o = multivariateGaussian
      (kalmanPosteriorMean A_O A_H S m₀ S_p o) (kalmanPosteriorCov A_O A_H S S_p) := by
  rw [kalmanCondKernel, EuclideanSpace.gaussianCondKernel_apply]; rfl
end ExplicitNoiseCov

variable {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
/-- `Σ' = A Σ_p Aᵀ + Σ` is positive semidefinite whenever `Σ` and `Σ_p` are PSD. -/
theorem posSemidef_kalmanPredCov {S_p : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hS_p : S_p.PosSemidef) : (kalmanPredCov A_O A_H S S_p).PosSemidef :=
  Matrix.PosSemidef.add (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS_p.mul_mul_conjTranspose_same (kalmanSystemMatrix A_O A_H)) hS
/-- `Σ' = A Σ_p Aᵀ + Σ` is strictly positive definite whenever `Σ` is PD and `Σ_p` is PSD. -/
theorem posDef_kalmanPredCov {S_p : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hS_p : S_p.PosSemidef) : (kalmanPredCov A_O A_H S S_p).PosDef := by
  have hpsd : (kalmanSystemMatrix A_O A_H * S_p *
      (kalmanSystemMatrix A_O A_H).transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_p.mul_mul_conjTranspose_same (kalmanSystemMatrix A_O A_H)
  rw [kalmanPredCov]; rw [Matrix.posDef_iff_dotProduct_mulVec] at hS ⊢
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd; refine ⟨hpsd.1.add hS.1, fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]; exact add_pos_of_nonneg_of_pos (hpsd.2 x) (hS.2 hx)
/-- `kalmanPosteriorCov` is positive semidefinite for all PSD `Σ` and `Σ_p`. -/
theorem posSemidef_kalmanPosteriorCov {S_p : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (hS_p : S_p.PosSemidef) : (kalmanPosteriorCov A_O A_H S S_p).PosSemidef :=
  ((posSemidef_kalmanPredCov A_O A_H hS hS_p).submatrix Sum.swap).gaussianCondCov
/-- When `Σ` is strictly positive definite and `Σ_p` is PSD, `kalmanPosteriorCov` is PD. -/
theorem posDef_kalmanPosteriorCov {S_p : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hS_p : S_p.PosSemidef) : (kalmanPosteriorCov A_O A_H S S_p).PosDef :=
  ((posDef_kalmanPredCov A_O A_H hS hS_p).submatrix
    (fun _ _ h ↦ by simpa using congr_arg Sum.swap h)).gaussianCondCov

/-- Pushing `p = N(h̄, Σ_p)` through `kalmanDynamicalStep` yields `N(A h̄, A Σ_p Aᵀ + Σ)`. -/
theorem kalman_prediction_law (hS : S.PosSemidef) (m₀ : EuclideanSpace ℝ (Fin n))
    {S_p : Matrix (Fin n) (Fin n) ℝ} (hS_p : S_p.PosSemidef) :
    (((λ_ (𝟙_ BorelStoch.{0})).inv ≫ (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ gaussianState m₀ S_p) ≫
        kalmanDynamicalStep A_O A_H S).hom) PUnit.unit =
      (multivariateGaussian (kalmanPredMean A_O A_H m₀) (kalmanPredCov A_O A_H S S_p)).map
        EuclideanSpace.sumEquivProd := by
  have hprior : (((λ_ (𝟙_ BorelStoch.{0})).inv ≫
      (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ gaussianState m₀ S_p)).hom) PUnit.unit =
      (multivariateGaussian m₀ S_p).map (Prod.mk PUnit.unit) := by
    ext s hs; rw [BorelStoch.comp_hom, Kernel.comp_apply' _ _ _ hs, BorelStoch.leftUnitor_inv_hom,
      Kernel.deterministic_apply, lintegral_dirac' _ (Kernel.measurable_coe _ hs),
      id_unit_tensor_hom_apply, gaussianState_hom_apply]
  rw [← Category.assoc]; ext s hs; rw [BorelStoch.comp_hom, Kernel.comp_apply' _ _ _ hs, hprior]
  erw [lintegral_map (Kernel.measurable_coe _ hs) measurable_prodMk_left]
  have hlin := (kalmanSystemMatrix A_O A_H).toEuclideanLin.continuous_of_finiteDimensional
  have hm : Measurable fun h ↦
      multivariateGaussian ((kalmanSystemMatrix A_O A_H).toEuclideanLin h) S :=
    measurable_multivariateGaussian.comp (hlin.measurable.prodMk measurable_const)
  have hbind := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ↦
    μ s) (congr_arg (Measure.map EuclideanSpace.sumEquivProd)
      (bind_affine_multivariateGaussian m₀ hS_p (kalmanSystemMatrix A_O A_H) hS))
  rw [Measure.map_apply measurable_sumEquivProd hs,
    Measure.bind_apply (hs.preimage measurable_sumEquivProd) hm.aemeasurable] at hbind
  exact (lintegral_congr fun h ↦ Measure.map_apply measurable_sumEquivProd hs).trans hbind

/-- Joint-law disintegration of `p ; κ` into `N(A_O h̄, Σ'_{OO})` and `kalmanCondKernel`. -/
theorem kalman_prediction_disintegration (hS : S.PosSemidef) (m₀ : EuclideanSpace ℝ (Fin n))
    {S_p : Matrix (Fin n) (Fin n) ℝ} (hS_p : S_p.PosSemidef) :
    (((λ_ (𝟙_ BorelStoch.{0})).inv ≫ (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ gaussianState m₀ S_p) ≫
        kalmanDynamicalStep A_O A_H S).hom) PUnit.unit =
      multivariateGaussian (A_O.toEuclideanLin m₀)
          ((kalmanPredCov A_O A_H S S_p).submatrix Sum.inl Sum.inl) ⊗ₘ
        kalmanCondKernel A_O A_H S m₀ S_p := by
  rw [kalman_prediction_law A_O A_H hS m₀ hS_p]
  let sw : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    fun x ↦ WithLp.toLp 2 (fun k ↦ x (Sum.swap k))
  have hcomp : (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) =
      (fun y ↦ ((EuclideanSpace.sumEquivProd y).2, (EuclideanSpace.sumEquivProd y).1)) ∘ sw := rfl
  have hswp : Measurable (fun y : EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
      ((EuclideanSpace.sumEquivProd y).2, (EuclideanSpace.sumEquivProd y).1)) :=
    (measurable_snd.comp measurable_sumEquivProd).prodMk
      (measurable_fst.comp measurable_sumEquivProd)
  rw [hcomp, ← Measure.map_map hswp (by dsimp [sw]; fun_prop),
    TauCeti.Probability.map_comp_multivariateGaussian _
      (posSemidef_kalmanPredCov A_O A_H hS hS_p) Sum.swap,
    EuclideanSpace.map_snd_fst_multivariateGaussian _
      ((posSemidef_kalmanPredCov A_O A_H hS hS_p).submatrix Sum.swap)]
  have hm : (EuclideanSpace.sumEquivProd
      (WithLp.toLp 2 (fun k ↦ kalmanPredMean A_O A_H m₀ (Sum.swap k)))).2 =
      A_O.toEuclideanLin m₀ := sumEquivProd_fst_kalmanSystemMatrix A_O A_H m₀
  rw [hm]; rfl

/-- Categorical conditional property in `BorelStoch.{0}` for `kalmanCondKernel`. -/
theorem isConditional_kalman_prediction (hS : S.PosSemidef) (m₀ : EuclideanSpace ℝ (Fin n))
    {S_p : Matrix (Fin n) (Fin n) ℝ} (hS_p : S_p.PosSemidef) :
    IsConditional ((λ_ (𝟙_ BorelStoch.{0})).inv ≫ (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ gaussianState m₀ S_p) ≫
        kalmanDynamicalStep A_O A_H S) ((ρ_ (kalmanObsObj m)).hom ≫ BorelStoch.ofKernel
        (X := kalmanObsObj m) (Y := kalmanStateObj n) (kalmanCondKernel A_O A_H S m₀ S_p)) := by
  rw [BorelStoch.isConditional_iff_compProd]; ext ⟨⟩ s hs
  let f := (λ_ (𝟙_ BorelStoch.{0})).inv ≫ (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ gaussianState m₀ S_p) ≫
    kalmanDynamicalStep A_O A_H S
  let c := (ρ_ (kalmanObsObj m)).hom ≫ BorelStoch.ofKernel (X := kalmanObsObj m)
    (Y := kalmanStateObj n) (kalmanCondKernel A_O A_H S m₀ S_p)
  have : IsMarkovKernel (f.hom : Kernel _ (_ × _)) := f.isMarkov
  have : IsMarkovKernel (c.hom : Kernel (_ × _) _) := c.isMarkov
  have hdis := kalman_prediction_disintegration A_O A_H hS m₀ hS_p
  have hfst : Kernel.fst f.hom PUnit.unit = multivariateGaussian (A_O.toEuclideanLin m₀)
      ((kalmanPredCov A_O A_H S S_p).submatrix Sum.inl Sum.inl) := by
    rw [Kernel.fst_apply, hdis]; exact Measure.fst_compProd _ _
  rw [Kernel.compProd_apply hs, hfst, show f.hom PUnit.unit = _ from hdis,
    Measure.compProd_apply hs]
  refine lintegral_congr fun _ ↦ ?_
  simp [BorelStoch.comp_hom, BorelStoch.rightUnitor_hom_hom, Kernel.comp_deterministic_eq_comap]
end PredictionAndConditioning

/-! ### 3. Kalman filter unifilar machines and interpretation morphisms `ψ^□` -/
section KalmanFilterMachines
private lemma deterministic_id_tensor {I A B : BorelStoch.{0}} (k : A ⟶ B) [Deterministic k] :
    Deterministic (𝟙 I ⊗ₘ k) := ⟨by simp, by
  rw [copy_tensor I B, copy_tensor I A, ← Category.assoc,
    show (𝟙 I ⊗ₘ k) ≫ (Δ[I] ⊗ₘ Δ[B]) = (Δ[I] ⊗ₘ Δ[A]) ≫ ((𝟙 I ⊗ₘ 𝟙 I) ⊗ₘ (k ⊗ₘ k)) by
      rw [tensorHom_comp_tensorHom, Deterministic.copy_natural (𝟙 I),
        Deterministic.copy_natural k, ← tensorHom_comp_tensorHom],
    Category.assoc, tensorμ_natural, Category.assoc]⟩
@[reassoc] private lemma deterministic_comp_braiding_gasSource {I S₁ S₂ O : BorelStoch.{0}}
    (k : S₁ ⟶ S₂) [Deterministic k] (r : S₂ ⟶ O) : (𝟙 I ⊗ₘ k) ≫ (β_ I S₂).hom ≫ gasSource r I =
      (β_ I S₁).hom ≫ gasSource (k ≫ r) I ≫ (𝟙 O ⊗ₘ (𝟙 O ⊗ₘ (𝟙 I ⊗ₘ k))) := by
  let _ := deterministic_id_tensor (I := I) k
  rw [← condSource_discard_tensor_eq_braiding_gasSource, deterministic_comp_condSource,
    ← Category.assoc (𝟙 I ⊗ₘ k), tensorHom_comp_tensorHom, Category.id_comp,
    condSource_discard_tensor_eq_braiding_gasSource, Category.assoc]; simp only [id_tensorHom]

/-- The subspace of `n × n` real positive-semidefinite matrices is a standard Borel space. -/
theorem standardBorelSpace_posSemidefMatrix (n : ℕ) :
    StandardBorelSpace {S_p : Matrix (Fin n) (Fin n) ℝ // S_p.PosSemidef} := by
  have : StandardBorelSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (StandardBorelSpace (Fin n → Fin n → ℝ))
  have hclosed : IsClosed {S_p : Matrix (Fin n) (Fin n) ℝ | S_p.PosSemidef} := by
    simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
      (isClosed_iInter fun x ↦ isClosed_le continuous_const (by fun_prop))
  exact hclosed.measurableSet.standardBorel
/-- The subspace of `n × n` real positive-definite matrices is a standard Borel space. -/
theorem standardBorelSpace_posDefMatrix (n : ℕ) :
    StandardBorelSpace {S_p : Matrix (Fin n) (Fin n) ℝ // S_p.PosDef} :=
  have : StandardBorelSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (StandardBorelSpace (Fin n → Fin n → ℝ))
  TauCeti.measurableSet_setOfPred_posDef.standardBorel
local instance instStandardBorelSpacePosSemidefMatrix (n : ℕ) :
    StandardBorelSpace {S_p : Matrix (Fin n) (Fin n) ℝ // S_p.PosSemidef} :=
  standardBorelSpace_posSemidefMatrix n
local instance instStandardBorelSpacePosDefMatrix (n : ℕ) :
    StandardBorelSpace {S_p : Matrix (Fin n) (Fin n) ℝ // S_p.PosDef} :=
  standardBorelSpace_posDefMatrix n

/-- Parameter state object `S_psd = ℝ^n × {Σ_p // Σ_p.PosSemidef}` in `BorelStoch.{0}`. -/
abbrev kalmanFilterStatePSD (n : ℕ) : BorelStoch.{0} :=
  BorelStoch.of (EuclideanSpace ℝ (Fin n) × {S_p : Matrix (Fin n) (Fin n) ℝ // S_p.PosSemidef})
/-- Parameter state object `S_pd = ℝ^n × {Σ_p // Σ_p.PosDef}` in `BorelStoch.{0}`. -/
abbrev kalmanFilterStatePD (n : ℕ) : BorelStoch.{0} :=
  BorelStoch.of (EuclideanSpace ℝ (Fin n) × {S_p : Matrix (Fin n) (Fin n) ℝ // S_p.PosDef})
/-- Gaussian interpretation morphism `ψ : S_psd ⟶ H` mapping `(h̄, Σ_p)` to `N(h̄, Σ_p)`. -/
noncomputable def kalmanInterpretationPSD (n : ℕ) : kalmanFilterStatePSD n ⟶ kalmanStateObj n where
  hom := ⟨fun s ↦ multivariateGaussian s.1 s.2.1, by
    exact measurable_multivariateGaussian.comp
      (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))⟩
  isMarkov := ⟨fun s ↦ (inferInstance : IsProbabilityMeasure (multivariateGaussian s.1 s.2.1))⟩
@[simp] theorem kalmanInterpretationPSD_hom_apply {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) × {S_p : Matrix (Fin n) (Fin n) ℝ // S_p.PosSemidef}) :
    (kalmanInterpretationPSD n).hom s = multivariateGaussian s.1 s.2.1 := rfl
/-- Deterministic inclusion `S_pd ⟶ S_psd` forgetting strict positive definiteness to PSD. -/
noncomputable def kalmanStatePDToPSD (n : ℕ) : kalmanFilterStatePD n ⟶ kalmanFilterStatePSD n :=
  BorelStoch.ofMeasurable (fun s ↦ (s.1, ⟨s.2.1, s.2.2.posSemidef⟩))
    (by exact measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).subtype_mk))
/-- `kalmanStatePDToPSD n` is deterministic. -/
instance instDeterministicKalmanStatePDToPSD (n : ℕ) : Deterministic (kalmanStatePDToPSD n) := by
  rw [kalmanStatePDToPSD]; infer_instance
/-- Gaussian interpretation morphism `ψ : S_pd ⟶ H` mapping `(h̄, Σ_p)` to `N(h̄, Σ_p)`. -/
noncomputable def kalmanInterpretationPD (n : ℕ) : kalmanFilterStatePD n ⟶ kalmanStateObj n :=
  kalmanStatePDToPSD n ≫ kalmanInterpretationPSD n
@[simp] theorem kalmanInterpretationPD_hom_apply {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n) × {S_p : Matrix (Fin n) (Fin n) ℝ // S_p.PosDef}) :
    (kalmanInterpretationPD n).hom s = multivariateGaussian s.1 s.2.1 := by
  simp [kalmanInterpretationPD, kalmanStatePDToPSD, Kernel.comp_deterministic_eq_comap]; rfl

/-- Every deterministic update morphism `u` is `r`-generalised-almost-surely deterministic. -/
theorem isGASEq_deterministic_update {C : Type*} [Category C] [MonoidalCategory C]
    [MarkovCategory C] {X O I : C} (r : X ⟶ O) (u : O ⊗ (I ⊗ X) ⟶ X) [Deterministic u] :
    IsGASEq r (u ≫ Δ[X]) (Δ[O ⊗ (I ⊗ X)] ≫ (u ⊗ₘ u)) := by
  rw [isGASEq_iff, Deterministic.copy_natural u]; simp only [Comon.tensorObj_comul, copy_tensor]
private lemma id_unit_tensor_comp_apply {k : ℕ} {X Z : BorelStoch.{0}}
    (ψ : X ⟶ kalmanStateObj k) (κ : 𝟙_ BorelStoch.{0} ⊗ kalmanStateObj k ⟶ Z) (x : X.obj)
    {m₀ : EuclideanSpace ℝ (Fin k)} {S_p : Matrix (Fin k) (Fin k) ℝ}
    (hψ : ψ.hom x = multivariateGaussian m₀ S_p) :
    (((𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ ψ) ≫ κ).hom) (PUnit.unit, x) =
      (((λ_ (𝟙_ BorelStoch.{0})).inv ≫ (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ gaussianState m₀ S_p) ≫ κ).hom)
        PUnit.unit := by
  have h1 : ((𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ ψ).hom) (PUnit.unit, x) =
      (((λ_ (𝟙_ BorelStoch.{0})).inv ≫ (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ gaussianState m₀ S_p)).hom)
        PUnit.unit := Measure.ext fun t ht ↦ by
    rw [BorelStoch.comp_hom, Kernel.comp_apply' _ _ _ ht, BorelStoch.leftUnitor_inv_hom,
      Kernel.deterministic_apply, lintegral_dirac' _ (Kernel.measurable_coe _ ht),
      id_unit_tensor_hom_apply, id_unit_tensor_hom_apply, hψ, gaussianState_hom_apply]
  rw [← Category.assoc, BorelStoch.comp_hom, BorelStoch.comp_hom, Kernel.comp_apply,
    Kernel.comp_apply, h1]

variable {n m : ℕ} (A_O : Matrix (Fin m) (Fin n) ℝ) (A_H : Matrix (Fin n) (Fin n) ℝ)
private lemma measurable_kalmanPosteriorMean (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) ×
        EuclideanSpace ℝ (Fin m) ↦ kalmanPosteriorMean A_O A_H S q.1.1 q.1.2 q.2) := by
  have hlin := (kalmanSystemMatrix A_O A_H).toEuclideanLin.continuous_of_finiteDimensional
  have hsw : Continuous (fun v : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
      (WithLp.toLp 2 (fun k ↦ v (Sum.swap k)) : EuclideanSpace ℝ (Fin n ⊕ Fin m))) := by fun_prop
  have hm := hsw.measurable.comp (hlin.measurable.comp
    (measurable_fst.fst : Measurable fun q : (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin m) ↦ q.1.1))
  have hc : Measurable fun q : (EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) ×
      EuclideanSpace ℝ (Fin m) ↦ (kalmanPredCov A_O A_H S q.1.2).submatrix Sum.swap Sum.swap :=
    Continuous.measurable (by dsimp [kalmanPredCov]; fun_prop)
  exact EuclideanSpace.measurable_gaussianCondMean.comp ((hm.prodMk hc).prodMk measurable_snd)
private lemma measurable_kalmanPosteriorCov (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    Measurable (fun S_p : Matrix (Fin n) (Fin n) ℝ ↦ kalmanPosteriorCov A_O A_H S S_p) :=
  Matrix.measurable_gaussianCondCov.comp
    (Continuous.measurable (by dsimp [kalmanPredCov]; fun_prop))
private lemma measurable_kalmanUpdatePair {P : Matrix (Fin n) (Fin n) ℝ → Prop}
    (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (hP : ∀ x : Subtype P, P (kalmanPosteriorCov A_O A_H S x.1)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin m) × PUnit.{1} ×
        EuclideanSpace ℝ (Fin n) × Subtype P ↦ (kalmanPosteriorMean A_O A_H S p.2.2.1 p.2.2.2.1 p.1,
      (⟨kalmanPosteriorCov A_O A_H S p.2.2.2.1, hP p.2.2.2⟩ : Subtype P))) :=
  (((measurable_kalmanPosteriorMean A_O A_H S).comp
    ((measurable_snd.snd.fst.prodMk (measurable_subtype_coe.comp measurable_snd.snd.snd)).prodMk
      measurable_fst)).prodMk (((measurable_kalmanPosteriorCov A_O A_H S).comp
        (measurable_subtype_coe.comp measurable_snd.snd.snd)).subtype_mk))

variable {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
/-- Deterministic Kalman update morphism `u : O ⊗ (I ⊗ S_psd) ⟶ S_psd`. -/
noncomputable def kalmanUpdatePSD (hS : S.PosSemidef) :
    kalmanObsObj m ⊗ (𝟙_ BorelStoch.{0} ⊗ kalmanFilterStatePSD n) ⟶ kalmanFilterStatePSD n :=
  BorelStoch.ofMeasurable (fun p ↦ (kalmanPosteriorMean A_O A_H S p.2.2.1 p.2.2.2.1 p.1,
      ⟨kalmanPosteriorCov A_O A_H S p.2.2.2.1, posSemidef_kalmanPosteriorCov A_O A_H hS p.2.2.2.2⟩))
    (by exact measurable_kalmanUpdatePair A_O A_H S fun x ↦
      posSemidef_kalmanPosteriorCov A_O A_H hS x.2)
/-- `kalmanUpdatePSD A_O A_H hS` is deterministic. -/
instance instDeterministicKalmanUpdatePSD (hS : S.PosSemidef) :
    Deterministic (kalmanUpdatePSD A_O A_H hS) := by rw [kalmanUpdatePSD]; infer_instance
/-- Deterministic Kalman update morphism `u : O ⊗ (I ⊗ S_pd) ⟶ S_pd` on PD covariances. -/
noncomputable def kalmanUpdatePD (hS : S.PosDef) :
    kalmanObsObj m ⊗ (𝟙_ BorelStoch.{0} ⊗ kalmanFilterStatePD n) ⟶ kalmanFilterStatePD n :=
  BorelStoch.ofMeasurable (fun p ↦ (kalmanPosteriorMean A_O A_H S p.2.2.1 p.2.2.2.1 p.1,
      ⟨kalmanPosteriorCov A_O A_H S p.2.2.2.1,
        posDef_kalmanPosteriorCov A_O A_H hS p.2.2.2.2.posSemidef⟩))
    (by exact measurable_kalmanUpdatePair A_O A_H S fun x ↦
      posDef_kalmanPosteriorCov A_O A_H hS x.2.posSemidef)
/-- `kalmanUpdatePD A_O A_H hS` is deterministic. -/
instance instDeterministicKalmanUpdatePD (hS : S.PosDef) :
    Deterministic (kalmanUpdatePD A_O A_H hS) := by rw [kalmanUpdatePD]; infer_instance

/-- Unifilar comb machine `(S_psd, α)` for the Kalman filter on PSD covariances. -/
@[implicit_reducible] noncomputable def kalmanFilterPSD (hS : S.PosSemidef) :
    UnifilarComb BorelStoch.{0} (𝟙_ BorelStoch.{0}) (kalmanObsObj m) :=
  unifilarCombOfInterpretation (kalmanDynamicalMachine A_O A_H hS)
    (kalmanInterpretationPSD n) (kalmanUpdatePSD A_O A_H hS) (isGASEq_deterministic_update _ _)
/-- `kalmanUpdatePSD` is an update map of `(kalmanFilterPSD A_O A_H hS).toComb`. -/
theorem isUpdateMap_kalmanFilterPSD (hS : S.PosSemidef) :
    (kalmanFilterPSD A_O A_H hS).toComb.IsUpdateMap (kalmanUpdatePSD A_O A_H hS) :=
  isUpdateMap_unifilarCombOfInterpretation _ _ _ _
/-- Unifilar comb machine `(S_pd, α)` for the Kalman filter on strictly positive-definite
covariances. -/
@[implicit_reducible] noncomputable def kalmanFilterPD (hS : S.PosDef) :
    UnifilarComb BorelStoch.{0} (𝟙_ BorelStoch.{0}) (kalmanObsObj m) :=
  unifilarCombOfInterpretation (kalmanDynamicalMachine A_O A_H hS.posSemidef)
    (kalmanInterpretationPD n) (kalmanUpdatePD A_O A_H hS) (isGASEq_deterministic_update _ _)
/-- `kalmanUpdatePD` is an update map of `(kalmanFilterPD A_O A_H hS).toComb`. -/
theorem isUpdateMap_kalmanFilterPD (hS : S.PosDef) :
    (kalmanFilterPD A_O A_H hS).toComb.IsUpdateMap (kalmanUpdatePD A_O A_H hS) :=
  isUpdateMap_unifilarCombOfInterpretation _ _ _ _

/-- Jacobs' filtering equation for the linear-Gaussian Kalman filter on positive-semidefinite
covariances. -/
theorem kalman_jacobs_filtering_eq_psd (hS : S.PosSemidef) :
    (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ kalmanInterpretationPSD n) ≫
        (kalmanDynamicalMachine A_O A_H hS).step =
      (β_ (𝟙_ BorelStoch.{0}) (kalmanFilterStatePSD n)).hom ≫ gasSource
        (kalmanInterpretationPSD n ≫ (kalmanDynamicalMachine A_O A_H hS).readout)
          (𝟙_ BorelStoch.{0}) ≫
        (𝟙 (kalmanObsObj m) ⊗ₘ (kalmanUpdatePSD A_O A_H hS ≫ kalmanInterpretationPSD n)) := by
  rw [← Category.assoc, ← condSource_discard_tensor_eq_braiding_gasSource]
  refine BorelStoch.hom_ext <| Kernel.ext fun ⟨⟨⟩, ⟨m₀, ⟨S_p, hS_p⟩⟩⟩ ↦ Measure.ext fun t ht ↦ ?_
  have : IsMarkovKernel (kalmanCondKernel A_O A_H S m₀ S_p) :=
    instIsMarkovKalmanCondKernel A_O A_H S m₀ S_p
  let r_psd := kalmanInterpretationPSD n ≫ (kalmanDynamicalMachine A_O A_H hS).readout
  let p_read := (ε[𝟙_ BorelStoch.{0}] ⊗ₘ r_psd) ≫ (λ_ (kalmanObsObj m)).hom
  let c := kalmanUpdatePSD A_O A_H hS ≫ kalmanInterpretationPSD n
  have : IsMarkovKernel (p_read.hom : Kernel _ _) := p_read.isMarkov
  have : IsMarkovKernel (c.hom : Kernel (_ × _) _) := c.isMarkov
  rw [id_unit_tensor_comp_apply (kalmanInterpretationPSD n) _ (m₀, ⟨S_p, hS_p⟩) rfl,
    show (kalmanDynamicalMachine A_O A_H hS).step = kalmanDynamicalStep A_O A_H S from rfl,
    kalman_prediction_disintegration A_O A_H hS m₀ hS_p,
    BorelStoch.condSource_comp_id_tensor_hom, Kernel.compProd_apply ht,
    Measure.compProd_apply (ht : @MeasurableSet (_ × _) inferInstance t),
    show p_read.hom (PUnit.unit, (m₀, ⟨S_p, hS_p⟩)) = r_psd.hom (m₀, ⟨S_p, hS_p⟩) from
      discard_unit_tensor_comp_leftUnitor_apply _ _ _]
  have hm := congr_arg (fun g ↦ g.hom (PUnit.unit, (m₀, ⟨S_p, hS_p⟩))) <| congr_arg
    ((𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ kalmanInterpretationPSD n) ≫ ·)
    (kalmanDynamicalMachine A_O A_H hS).marginalFst_step
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
    discard_unit_tensor_comp_leftUnitor_apply, ← marginalFst_comp, BorelStoch.marginalFst_hom,
    Kernel.fst_apply, id_unit_tensor_comp_apply (kalmanInterpretationPSD n) _ _ rfl,
    show (kalmanDynamicalMachine A_O A_H hS).step = kalmanDynamicalStep A_O A_H S from rfl,
    kalman_prediction_disintegration A_O A_H hS m₀ hS_p] at hm
  have hread : r_psd.hom (m₀, ⟨S_p, hS_p⟩) = multivariateGaussian (A_O.toEuclideanLin m₀)
      ((kalmanPredCov A_O A_H S S_p).submatrix Sum.inl Sum.inl) :=
    hm.symm.trans (Measure.fst_compProd _ _)
  rw [hread]; refine lintegral_congr fun o ↦ ?_
  change kalmanCondKernel A_O A_H S m₀ S_p o (Prod.mk o ⁻¹' t) =
    (c.hom (o, (PUnit.unit, (m₀, ⟨S_p, hS_p⟩)))) (Prod.mk o ⁻¹' t)
  simp only [c, kalmanUpdatePSD, BorelStoch.comp_hom, BorelStoch.ofMeasurable_hom,
    Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, kalmanCondKernel_apply]
  erw [kalmanInterpretationPSD_hom_apply]
/-- Unifilar comb machine morphism `ψ^□ : kalmanFilterPSD ⟶ B(H, κ)` induced by `detLift ψ`. -/
noncomputable def kalmanFilterToBayesianFilterPSD (hS : S.PosSemidef) :
    kalmanFilterPSD A_O A_H hS ⟶ bayesianFilterComb.obj (kalmanDynamicalMachine A_O A_H hS) :=
  (forgetUnifilarCombAdj.homEquiv (kalmanFilterPSD A_O A_H hS) (kalmanDynamicalMachine A_O A_H hS))
    { hom := kalmanInterpretationPSD n, comm := by
        change ((β_ (𝟙_ BorelStoch.{0}) (kalmanFilterStatePSD n)).hom ≫ gasSource
          (kalmanInterpretationPSD n ≫ (kalmanDynamicalMachine A_O A_H hS).readout)
            (𝟙_ BorelStoch.{0}) ≫ (𝟙 (kalmanObsObj m) ⊗ₘ kalmanUpdatePSD A_O A_H hS)) ≫
          (𝟙 (kalmanObsObj m) ⊗ₘ kalmanInterpretationPSD n) = _
        rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
        exact (kalman_jacobs_filtering_eq_psd A_O A_H hS).symm }
@[simp] theorem kalmanFilterToBayesianFilterPSD_hom (hS : S.PosSemidef) :
    (kalmanFilterToBayesianFilterPSD A_O A_H hS).hom = detLift (kalmanInterpretationPSD n) := by
  simp [kalmanFilterToBayesianFilterPSD]; rfl

/-- Jacobs' filtering equation for the linear-Gaussian Kalman filter on strictly positive-definite
covariances. -/
theorem kalman_jacobs_filtering_eq_pd (hS : S.PosDef) :
    (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ kalmanInterpretationPD n) ≫
        (kalmanDynamicalMachine A_O A_H hS.posSemidef).step =
      (β_ (𝟙_ BorelStoch.{0}) (kalmanFilterStatePD n)).hom ≫ gasSource (kalmanInterpretationPD n ≫
        (kalmanDynamicalMachine A_O A_H hS.posSemidef).readout) (𝟙_ BorelStoch.{0}) ≫
        (𝟙 (kalmanObsObj m) ⊗ₘ (kalmanUpdatePD A_O A_H hS ≫ kalmanInterpretationPD n)) := by
  have hcomm : (𝟙 (kalmanObsObj m) ⊗ₘ (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ kalmanStatePDToPSD n)) ≫
      (kalmanUpdatePSD A_O A_H hS.posSemidef ≫ kalmanInterpretationPSD n) =
      kalmanUpdatePD A_O A_H hS ≫ kalmanInterpretationPD n := by
    ext1; simp only [kalmanUpdatePD, kalmanUpdatePSD, kalmanInterpretationPD, kalmanStatePDToPSD,
      BorelStoch.comp_hom, BorelStoch.tensorHom_hom, BorelStoch.id_hom,
      BorelStoch.ofMeasurable_hom, Kernel.id, Kernel.deterministic_parallelComp_deterministic,
      Kernel.comp_deterministic_eq_comap]; rfl
  have hpre := congr_arg ((𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ kalmanStatePDToPSD n) ≫ ·)
    (kalman_jacobs_filtering_eq_psd A_O A_H hS.posSemidef)
  rw [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp] at hpre
  change (𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ kalmanInterpretationPD n) ≫ _ = _ at hpre
  rw [hpre, deterministic_comp_braiding_gasSource_assoc (kalmanStatePDToPSD n),
    ← Category.assoc (kalmanStatePDToPSD n), tensorHom_comp_tensorHom, Category.id_comp, hcomm]; rfl
/-- Unifilar comb machine morphism `ψ^□ : kalmanFilterPD ⟶ B(H, κ)` on PD covariances. -/
noncomputable def kalmanFilterToBayesianFilterPD (hS : S.PosDef) : kalmanFilterPD A_O A_H hS ⟶
    bayesianFilterComb.obj (kalmanDynamicalMachine A_O A_H hS.posSemidef) :=
  (forgetUnifilarCombAdj.homEquiv (kalmanFilterPD A_O A_H hS)
    (kalmanDynamicalMachine A_O A_H hS.posSemidef))
    { hom := kalmanInterpretationPD n, comm := by
        change ((β_ (𝟙_ BorelStoch.{0}) (kalmanFilterStatePD n)).hom ≫ gasSource
          (kalmanInterpretationPD n ≫ (kalmanDynamicalMachine A_O A_H hS.posSemidef).readout)
            (𝟙_ BorelStoch.{0}) ≫ (𝟙 (kalmanObsObj m) ⊗ₘ kalmanUpdatePD A_O A_H hS)) ≫
          (𝟙 (kalmanObsObj m) ⊗ₘ kalmanInterpretationPD n) = _
        rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]
        exact (kalman_jacobs_filtering_eq_pd A_O A_H hS).symm }
@[simp] theorem kalmanFilterToBayesianFilterPD_hom (hS : S.PosDef) :
    (kalmanFilterToBayesianFilterPD A_O A_H hS).hom = detLift (kalmanInterpretationPD n) := by
  simp [kalmanFilterToBayesianFilterPD]; rfl

private lemma posDef_correlatedNoiseWitness :
    (Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosDef := by
  let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  change S.PosDef
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [S, Matrix.conjTranspose_apply, Subsingleton.elim i 0, Subsingleton.elim j 0]
  · have hxy : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i
      rcases i with i | i <;> simp [Subsingleton.elim i 0, h.1, h.2]
    have hdot : star x ⬝ᵥ S *ᵥ x =
        (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 + x (Sum.inl 0) ^ 2 + x (Sum.inr 0) ^ 2 := by
      simp only [S, star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      ring
    rw [hdot]
    rcases hxy with h1 | h2 <;> positivity

/-- Non-degenerate positive-definite Kalman filter witness on `n = m = 1` with nonzero dynamics
`A_O = A_H = 1`, correlated noise `Σ = [[2, 1], [1, 2]] ≻ 0`, nonzero prior `(![1], 1) ∈ S_pd`,
and observation `![3]`: verifies strict positive definiteness and exact posterior values
`kalmanPosteriorMean = ![7 / 3]`, `kalmanPosteriorCov = (5 / 3) • 1`, Jacobs' filtering
equation, and existence of the unifilar-comb morphism `kalmanFilterToBayesianFilterPD`. -/
theorem kalmanFilterPD_positive_witness :
    ∃ (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (hS : S.PosDef)
      (g : kalmanFilterPD (n := 1) (m := 1) 1 1 hS ⟶
        bayesianFilterComb.obj
          (kalmanDynamicalMachine (n := 1) (m := 1) 1 1 hS.posSemidef)),
      S.submatrix Sum.inl Sum.inr ≠ 0 ∧
      (kalmanPosteriorCov (n := 1) (m := 1) 1 1 S 1).PosDef ∧
      kalmanPosteriorCov (n := 1) (m := 1) 1 1 S 1 = (5 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      kalmanPosteriorMean (n := 1) (m := 1) 1 1 S (WithLp.toLp 2 ![1]) 1 (WithLp.toLp 2 ![3]) =
        WithLp.toLp 2 ![7 / 3] ∧
      ((𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ kalmanInterpretationPD 1) ≫
          (kalmanDynamicalMachine (n := 1) (m := 1) 1 1 hS.posSemidef).step =
        (β_ (𝟙_ BorelStoch.{0}) (kalmanFilterStatePD 1)).hom ≫
          gasSource (kalmanInterpretationPD 1 ≫
            (kalmanDynamicalMachine (n := 1) (m := 1) 1 1 hS.posSemidef).readout)
            (𝟙_ BorelStoch.{0}) ≫
          (𝟙 (kalmanObsObj 1) ⊗ₘ
            (kalmanUpdatePD (n := 1) (m := 1) 1 1 hS ≫ kalmanInterpretationPD 1))) ∧
      g.hom = detLift (kalmanInterpretationPD 1) := by
  let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hS : S.PosDef := posDef_correlatedNoiseWitness
  have hcorr : S.submatrix Sum.inl Sum.inr ≠ 0 := by
    intro h; have h0 := congr_fun (congr_fun h 0) 0; simp [S] at h0
  have h11 : (kalmanPredCov (n := 1) (m := 1) 1 1 S 1).submatrix Sum.inl Sum.inl =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, kalmanPredCov,
      kalmanSystemMatrix, S]; norm_num
  have h12 : (kalmanPredCov (n := 1) (m := 1) 1 1 S 1).submatrix Sum.inl Sum.inr =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, kalmanPredCov,
      kalmanSystemMatrix, S]; norm_num
  have h21 : (kalmanPredCov (n := 1) (m := 1) 1 1 S 1).submatrix Sum.inr Sum.inl =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, kalmanPredCov,
      kalmanSystemMatrix, S]; norm_num
  have h22 : (kalmanPredCov (n := 1) (m := 1) 1 1 S 1).submatrix Sum.inr Sum.inr =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0, kalmanPredCov,
      kalmanSystemMatrix, S]; norm_num
  have h3 : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hinv : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (3⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hmul : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        ((3⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num),
        one_smul, Matrix.one_mul]
    have hunit : IsUnit ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := h3.det_pos.ne'.isUnit
    calc
      ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
          ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *
            (((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
              ((3⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
        rw [hmul, Matrix.mul_one]
      _ = (((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ *
            ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) *
            ((3⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := (Matrix.mul_assoc _ _ _).symm
      _ = (3⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hcov : kalmanPosteriorCov (n := 1) (m := 1) 1 1 S 1 =
      (5 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [kalmanPosteriorCov_eq, h11, h12, h21, h22, Matrix.covariancePseudoInverse_of_posDef h3,
      hinv]
    ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]; norm_num
  have hmean : kalmanPosteriorMean (n := 1) (m := 1) 1 1 S (WithLp.toLp 2 ![1]) 1
      (WithLp.toLp 2 ![3]) = WithLp.toLp 2 ![7 / 3] := by
    rw [kalmanPosteriorMean_eq, h11, h21, Matrix.covariancePseudoInverse_of_posDef h3, hinv]
    ext i; rw [Subsingleton.elim i 0]; simp; norm_num
  exact ⟨S, hS, kalmanFilterToBayesianFilterPD (n := 1) (m := 1) 1 1 hS, hcorr,
    posDef_kalmanPosteriorCov (n := 1) (m := 1) 1 1 hS Matrix.PosDef.one.posSemidef,
    hcov, hmean, kalman_jacobs_filtering_eq_pd (n := 1) (m := 1) 1 1 hS,
    kalmanFilterToBayesianFilterPD_hom (n := 1) (m := 1) 1 1 hS⟩
end KalmanFilterMachines

/-! ### 4. Counterexamples for unshifted mean and degenerate noise covariance -/
section RefinementCounterexamples
/-- Unshifted linear conditional-mean expression `Σ'_{HO} (Σ'_{OO})⁻ o` without the prior-mean
offset. -/
noncomputable def kalmanPaperUnshiftedMean {n m : ℕ} (A_O : Matrix (Fin m) (Fin n) ℝ)
    (A_H : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (S_p : Matrix (Fin n) (Fin n) ℝ) (o : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  ((kalmanPredCov A_O A_H S S_p).submatrix Sum.inr Sum.inl * ((kalmanPredCov A_O A_H S S_p
    ).submatrix Sum.inl Sum.inl).covariancePseudoInverse).toEuclideanLin o
private lemma kalmanPaperUnshiftedMean_eq_zero_prior {n m : ℕ} (A_O : Matrix (Fin m) (Fin n) ℝ)
    (A_H : Matrix (Fin n) (Fin n) ℝ) (S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ)
    (S_p : Matrix (Fin n) (Fin n) ℝ) (o : EuclideanSpace ℝ (Fin m)) :
    kalmanPaperUnshiftedMean A_O A_H S S_p o = kalmanPosteriorMean A_O A_H S 0 S_p o := by
  rw [kalmanPosteriorMean_eq]; simp [kalmanPaperUnshiftedMean]
/-- Deterministic update morphism on `S_pd` pairing `kalmanPaperUnshiftedMean` with
`kalmanPosteriorCov`. -/
noncomputable def kalmanPaperUnshiftedUpdatePD {n m : ℕ} (A_O : Matrix (Fin m) (Fin n) ℝ)
    (A_H : Matrix (Fin n) (Fin n) ℝ) {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) :
    kalmanObsObj m ⊗ (𝟙_ BorelStoch.{0} ⊗ kalmanFilterStatePD n) ⟶ kalmanFilterStatePD n :=
  BorelStoch.ofMeasurable (fun p ↦ (kalmanPaperUnshiftedMean A_O A_H S p.2.2.2.1 p.1,
      ⟨kalmanPosteriorCov A_O A_H S p.2.2.2.1,
        posDef_kalmanPosteriorCov A_O A_H hS p.2.2.2.2.posSemidef⟩)) (by
    simp_rw [kalmanPaperUnshiftedMean_eq_zero_prior]
    exact (((measurable_kalmanPosteriorMean A_O A_H S).comp
      ((measurable_const.prodMk (measurable_subtype_coe.comp measurable_snd.snd.snd)).prodMk
        measurable_fst)).prodMk (((measurable_kalmanPosteriorCov A_O A_H S).comp
          (measurable_subtype_coe.comp measurable_snd.snd.snd)).subtype_mk)))
/-- `kalmanPaperUnshiftedUpdatePD A_O A_H hS` is deterministic. -/
instance instDeterministicKalmanPaperUnshiftedUpdatePD {n m : ℕ} (A_O : Matrix (Fin m) (Fin n) ℝ)
    (A_H : Matrix (Fin n) (Fin n) ℝ) {S : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hS : S.PosDef) : Deterministic (kalmanPaperUnshiftedUpdatePD A_O A_H hS) := by
  rw [kalmanPaperUnshiftedUpdatePD]; infer_instance

private lemma submatrix_inr_inl_kalmanPredCov_counterexample :
    (kalmanPredCov (n := 1) (m := 1) 0 1 1 1).submatrix Sum.inr Sum.inl = 0 := by
  ext i j; fin_cases i; fin_cases j; simp [kalmanPredCov, kalmanSystemMatrix]
/-- On `n = m = 1`, `A_O = 0`, `A_H = 1`, `Σ = 1`, and `Σ_p = 1`, `kalmanPaperUnshiftedMean`
vanishes identically for every observation `o`. -/
theorem kalmanPaperUnshiftedMean_counterexample_eq_zero (o : EuclideanSpace ℝ (Fin 1)) :
    kalmanPaperUnshiftedMean (n := 1) (m := 1) 0 1 1 1 o = 0 := by
  simp [kalmanPaperUnshiftedMean, submatrix_inr_inl_kalmanPredCov_counterexample]
/-- On `n = m = 1`, `A_O = 0`, `A_H = 1`, `Σ = 1`, `h̄ = ![1]`, and `Σ_p = 1`, `kalmanPosteriorMean`
equals `![1]` for every observation `o`. -/
theorem kalmanPosteriorMean_counterexample_eq_one (o : EuclideanSpace ℝ (Fin 1)) :
    kalmanPosteriorMean (n := 1) (m := 1) 0 1 1 (WithLp.toLp 2 ![1]) 1 o = WithLp.toLp 2 ![1] := by
  rw [kalmanPosteriorMean_eq, submatrix_inr_inl_kalmanPredCov_counterexample]; simp
/-- On `n = m = 1`, `A_O = 0`, `A_H = 1`, and `Σ = 1`, the unshifted update morphism
`kalmanPaperUnshiftedUpdatePD` on `S_pd` does not satisfy Jacobs' filtering equation. -/
theorem not_kalman_jacobs_filtering_eq_paperUnshifted_pd :
    ¬ ((𝟙 (𝟙_ BorelStoch.{0}) ⊗ₘ kalmanInterpretationPD 1) ≫
          (kalmanDynamicalMachine (n := 1) (m := 1) 0 1 Matrix.PosDef.one.posSemidef).step =
        (β_ (𝟙_ BorelStoch.{0}) (kalmanFilterStatePD 1)).hom ≫ gasSource (kalmanInterpretationPD 1 ≫
          (kalmanDynamicalMachine (n := 1) (m := 1) 0 1 Matrix.PosDef.one.posSemidef).readout)
            (𝟙_ BorelStoch.{0}) ≫ (𝟙 (kalmanObsObj 1) ⊗ₘ (kalmanPaperUnshiftedUpdatePD (n := 1)
          (m := 1) 0 1 Matrix.PosDef.one ≫ kalmanInterpretationPD 1))) := by
  let K := kalmanDynamicalMachine (n := 1) (m := 1) 0 1 Matrix.PosDef.one.posSemidef
  let s₀ : (kalmanFilterStatePD 1).obj := (WithLp.toLp 2 ![1], ⟨1, Matrix.PosDef.one⟩)
  have hmarg : ∀ (u : kalmanObsObj 1 ⊗ (𝟙_ BorelStoch.{0} ⊗ kalmanFilterStatePD 1) ⟶
      kalmanFilterStatePD 1) (μ : Measure (EuclideanSpace ℝ (Fin 1))),
      (∀ o, (u ≫ kalmanInterpretationPD 1).hom (o, (PUnit.unit, s₀)) = μ) →
      (marginalSnd ((β_ (𝟙_ BorelStoch.{0}) (kalmanFilterStatePD 1)).hom ≫
        gasSource (kalmanInterpretationPD 1 ≫ K.readout) (𝟙_ BorelStoch.{0}) ≫
        (𝟙 (kalmanObsObj 1) ⊗ₘ (u ≫ kalmanInterpretationPD 1)))).hom (PUnit.unit, s₀) = μ := by
    intro u μ hu; let c := u ≫ kalmanInterpretationPD 1
    let p_read := (ε[𝟙_ BorelStoch.{0}] ⊗ₘ (kalmanInterpretationPD 1 ≫ K.readout)) ≫
      (λ_ (kalmanObsObj 1)).hom
    have : IsMarkovKernel (p_read.hom : Kernel _ _) := p_read.isMarkov
    have : IsMarkovKernel (c.hom : Kernel (_ × _) _) := c.isMarkov
    rw [← Category.assoc, ← condSource_discard_tensor_eq_braiding_gasSource,
      BorelStoch.marginalSnd_hom, BorelStoch.condSource_comp_id_tensor_hom]; ext t ht
    rw [Kernel.snd_apply' _ _ ht, Kernel.compProd_apply (measurable_snd ht)]
    have hc : ∀ o, (Kernel.comap c.hom Prod.swap measurable_swap)
        ((PUnit.unit, s₀), o) (Prod.mk o ⁻¹' (Prod.snd ⁻¹' t)) = μ t := fun o ↦ by
      change (c.hom (o, (PUnit.unit, s₀))) t = μ t; rw [hu o]
    rw [lintegral_congr hc, lintegral_const, measure_univ, mul_one]
  intro hjac; have hsnd := congr_arg
    (fun m : 𝟙_ BorelStoch.{0} ⊗ kalmanFilterStatePD 1 ⟶ kalmanObsObj 1 ⊗ kalmanStateObj 1 ↦
      (marginalSnd m).hom (PUnit.unit, s₀))
    ((kalman_jacobs_filtering_eq_pd (n := 1) (m := 1) 0 1 Matrix.PosDef.one).symm.trans hjac)
  have h1 := hmarg (kalmanUpdatePD (n := 1) (m := 1) 0 1 Matrix.PosDef.one) (multivariateGaussian
      (WithLp.toLp 2 ![1]) (kalmanPosteriorCov (n := 1) (m := 1) 0 1 1 1)) fun o ↦ by
    simp only [kalmanUpdatePD, BorelStoch.comp_hom, BorelStoch.ofMeasurable_hom,
      Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, s₀,
      kalmanPosteriorMean_counterexample_eq_one]; erw [kalmanInterpretationPD_hom_apply]
  have h0 := hmarg (kalmanPaperUnshiftedUpdatePD (n := 1) (m := 1) 0 1 Matrix.PosDef.one)
      (multivariateGaussian 0 (kalmanPosteriorCov (n := 1) (m := 1) 0 1 1 1)) fun o ↦ by
    simp only [kalmanPaperUnshiftedUpdatePD, BorelStoch.comp_hom, BorelStoch.ofMeasurable_hom,
      Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, s₀,
      kalmanPaperUnshiftedMean_counterexample_eq_zero]; erw [kalmanInterpretationPD_hom_apply]
  erw [h1, h0] at hsnd
  have heval := congr_arg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ∫ x, x 0 ∂μ) hsnd
  simp only [TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply] at heval
  exact one_ne_zero (heval : (1 : ℝ) = 0)
/-- On `n = m = 1`, `A_O = 0`, `A_H = 1`, and `Σ = 1`, the unifilar comb machine built from
`kalmanPaperUnshiftedUpdatePD` admits no morphism into `B(H, κ)` with state map `detLift ψ`. -/
theorem not_exists_hom_bayesianFilterComb_paperUnshifted_pd :
    ¬ ∃ g : unifilarCombOfInterpretation
          (kalmanDynamicalMachine (n := 1) (m := 1) 0 1 Matrix.PosDef.one.posSemidef)
          (kalmanInterpretationPD 1)
          (kalmanPaperUnshiftedUpdatePD (n := 1) (m := 1) 0 1 Matrix.PosDef.one)
          (isGASEq_deterministic_update _ _) ⟶ bayesianFilterComb.obj
          (kalmanDynamicalMachine (n := 1) (m := 1) 0 1 Matrix.PosDef.one.posSemidef),
      g.hom = detLift (kalmanInterpretationPD 1) := by
  rw [exists_hom_bayesianFilterComb_unifilarCombOfInterpretation_iff]
  exact not_kalman_jacobs_filtering_eq_paperUnshifted_pd

/-- For `n = m = 1`, `A_O = A_H = 1`, noiseless `Σ = 0`, and `Σ_p = 1`, the generalized
Schur-complement posterior covariance `kalmanPosteriorCov` is `0`. -/
theorem kalmanPosteriorCov_noiseless_eq_zero :
    kalmanPosteriorCov (n := 1) (m := 1) 1 1 0 1 = 0 := by
  have hblk : ∀ f g : Fin 1 → Fin 1 ⊕ Fin 1,
      (kalmanPredCov (n := 1) (m := 1) 1 1 0 1).submatrix f g = 1 := fun f g ↦ by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rcases hfi : f 0 with u | u <;> rcases hgj : g 0 with v | v <;>
      simp [hfi, hgj, Subsingleton.elim u 0, Subsingleton.elim v 0, kalmanPredCov,
        kalmanSystemMatrix]
  rw [kalmanPosteriorCov_eq, hblk, hblk, hblk, hblk,
    Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one]; simp
/-- For `n = m = 1`, `A_O = A_H = 1`, noiseless `Σ = 0`, and strictly positive-definite `Σ_p = 1`,
`kalmanPosteriorCov` is not positive definite. -/
theorem not_posDef_kalmanPosteriorCov_noiseless :
    ¬ (kalmanPosteriorCov (n := 1) (m := 1) 1 1 0 1).PosDef := by
  rw [kalmanPosteriorCov_noiseless_eq_zero]
  intro h0; have hdet := h0.det_pos; rw [Matrix.det_zero] at hdet; exact lt_irrefl 0 hdet
end RefinementCounterexamples

/-! ### 5. Non-existence of terminal unifilar Mealy transducer on `(ℝ, Bool)` in `BorelStoch.{0}` -/
section NoTerminalBorelStochMealy
/-- Deterministic step `ℝ ⊗ 1 ⟶ Bool ⊗ 1` outputting `if x ∈ B then true else false`. -/
noncomputable def indicatorBoolStep (B : Set ℝ) [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    BorelStoch.of ℝ ⊗ 𝟙_ BorelStoch.{0} ⟶ BorelStoch.of Bool ⊗ 𝟙_ BorelStoch.{0} :=
  BorelStoch.ofMeasurable (fun xp : ℝ × PUnit.{1} ↦ (if xp.1 ∈ B then true else false, PUnit.unit))
    (by exact (((Measurable.ite hB measurable_const measurable_const).comp measurable_fst).prodMk
      measurable_const))
/-- 1-state memoryless deterministic unifilar Mealy machine on `(ℝ, Bool)` for Borel `B ⊆ ℝ`. -/
@[implicit_reducible] noncomputable def memorylessIndicatorUnifilarMealy (B : Set ℝ)
    [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    UnifilarMealy BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool) :=
  ⟨⟨𝟙_ BorelStoch.{0}, indicatorBoolStep B hB⟩, isDeterministicGiven_tensorUnit_right _⟩
private lemma marginalFst_indicatorBoolStep_apply (B : Set ℝ) [DecidablePred (· ∈ B)]
    (hB : MeasurableSet B) (x : ℝ) : (marginalFst (indicatorBoolStep B hB)).hom
      (x, PUnit.unit) {true} = if x ∈ B then 1 else 0 := by
  rw [BorelStoch.marginalFst_hom, Kernel.fst_apply, indicatorBoolStep, BorelStoch.ofMeasurable_hom,
    Kernel.deterministic_apply, Measure.map_apply measurable_fst (.singleton true),
    Measure.dirac_apply' _ (measurable_fst (.singleton true))]
  by_cases hx : x ∈ B <;> simp [hx]

/-- By Borel–Cantor diagonalization via a measurable embedding into `ℝ`, no object `T` in
`UnifilarMealy BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool)` is terminal. -/
theorem isEmpty_isTerminal_unifilarMealy_borelStoch_real_bool
    (T : UnifilarMealy BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool)) :
    IsEmpty (Limits.IsTerminal T) := by
  classical
  refine ⟨fun hT ↦ ?_⟩; let φ : T.state.obj → ℝ := MeasureTheory.embeddingReal T.state.obj
  have hφ : MeasurableEmbedding φ := MeasureTheory.measurableEmbedding_embeddingReal T.state.obj
  let k : Kernel (ℝ × T.state.obj) Bool := (marginalFst T.step).hom
  let D : Set T.state.obj := {t | k (φ t, t) {true} = 0}
  have hD : MeasurableSet D := ((Kernel.measurable_coe k (.singleton true)).comp
    (hφ.measurable.prodMk measurable_id)) (.singleton 0)
  let B : Set ℝ := φ '' D; have hB : MeasurableSet B := hφ.measurableSet_image.mpr hD
  let M_B := memorylessIndicatorUnifilarMealy B hB; let f : M_B ⟶ T := hT.from M_B
  obtain ⟨g, _, hfg⟩ := (deterministic_iff_exists_measurable_eq f.hom).mp f.det
  let t₀ : T.state.obj := g PUnit.unit
  have hmarg := congr_arg (fun m : BorelStoch.of ℝ ⊗ M_B.state ⟶ BorelStoch.of Bool ⊗ T.state ↦
    (marginalFst m).hom (φ t₀, PUnit.unit) {true}) f.comm
  rw [marginalFst_comp_tensorHom, Category.comp_id, marginalFst_comp] at hmarg
  have hRHS : ((𝟙 (BorelStoch.of ℝ) ⊗ₘ f.hom) ≫ marginalFst T.step).hom
      (φ t₀, PUnit.unit) {true} = k (φ t₀, t₀) {true} := by
    rw [BorelStoch.comp_hom, BorelStoch.tensorHom_hom, BorelStoch.id_hom, hfg, Kernel.id,
      Kernel.deterministic_parallelComp_deterministic, Kernel.comp_deterministic_eq_comap]; rfl
  rw [show M_B.step = indicatorBoolStep B hB from rfl,
    marginalFst_indicatorBoolStep_apply B hB (φ t₀), hRHS] at hmarg
  by_cases ht₀ : t₀ ∈ D
  · have hmem : φ t₀ ∈ B := ⟨t₀, ht₀, rfl⟩; have hzero : k (φ t₀, t₀) {true} = 0 := ht₀
    simp only [hmem, ↓reduceIte, hzero] at hmarg; exact one_ne_zero hmarg
  · have hnmem : φ t₀ ∉ B := by rwa [hφ.injective.mem_set_image]
    simp only [hnmem, ↓reduceIte] at hmarg; exact ht₀ hmarg.symm
/-- `UnifilarMealy BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool)` has no terminal object. -/
theorem not_hasTerminal_unifilarMealy_borelStoch_real_bool :
    ¬ Limits.HasTerminal (UnifilarMealy BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool)) :=
  fun _ ↦ (isEmpty_isTerminal_unifilarMealy_borelStoch_real_bool _).false Limits.terminalIsTerminal
/-- Since `bayesianFilterMealy` is a right adjoint (`forgetUnifilarMealyAdj`), no stochastic Mealy
machine in `MealyMachine BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool)` is terminal. -/
theorem isEmpty_isTerminal_mealyMachine_borelStoch_real_bool
    (K : MealyMachine BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool)) :
    IsEmpty (Limits.IsTerminal K) :=
  ⟨fun hK ↦ (isEmpty_isTerminal_unifilarMealy_borelStoch_real_bool (bayesianFilterMealy.obj K)
    ).false <| Limits.IsTerminal.ofUniqueHom
      (fun M ↦ forgetUnifilarMealyAdj.homEquiv M K (hK.from (forgetUnifilarMealy.obj M)))
      (fun M _ ↦ (forgetUnifilarMealyAdj.homEquiv M K).symm.injective
        (by simpa using hK.hom_ext _ _))⟩
/-- `MealyMachine BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool)` has no terminal object. -/
theorem not_hasTerminal_mealyMachine_borelStoch_real_bool :
    ¬ Limits.HasTerminal (MealyMachine BorelStoch.{0} (BorelStoch.of ℝ) (BorelStoch.of Bool)) :=
  fun _ ↦ (isEmpty_isTerminal_mealyMachine_borelStoch_real_bool _).false Limits.terminalIsTerminal
end NoTerminalBorelStochMealy

/-! ### 6. Conditionals of morphisms deterministic given `X` in `BorelStoch` -/
section BorelStochConditional
/-- In `BorelStoch.{u}`, if `f : A ⟶ X ⊗ Y` is deterministic given `X` and `c : X ⊗ A ⟶ Y` is a
conditional of `f`, then `c` is `marginalFst f`-generalised-almost-surely equal to a deterministic
morphism `d : X ⊗ A ⟶ Y`. -/
theorem exists_deterministic_isGASEq₂_of_isConditional_of_isDeterministicGiven_borelStoch.{u}
    {A X Y : BorelStoch.{u}} {f : A ⟶ X ⊗ Y} {c : X ⊗ A ⟶ Y}
    (hf : IsDeterministicGiven f) (hc : IsConditional f c) :
    ∃ d : X ⊗ A ⟶ Y, Deterministic d ∧ IsGASEq₂ (marginalFst f) c d := by
  classical
  by_cases hY : Nonempty Y.obj
  · let _ : Nonempty Y.obj := hY
    let e : Y.obj → ℝ := MeasureTheory.embeddingReal Y.obj
    have he : MeasurableEmbedding e := MeasureTheory.measurableEmbedding_embeddingReal Y.obj
    let φ : Y.obj → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (e y))
    have hφ : Measurable φ := (Real.continuous_exp.measurable.comp he.measurable).ennreal_ofReal
    let g : (X ⊗ A).obj → Y.obj :=
      fun xa ↦ he.invFun (Real.log (∫⁻ y, φ y ∂(c.hom xa)).toReal)
    have hg : Measurable g :=
      he.measurable_invFun.comp <| Real.measurable_log.comp <| ENNReal.measurable_toReal.comp <|
        (Measure.measurable_lintegral hφ).comp c.hom.measurable
    let d : X ⊗ A ⟶ Y := BorelStoch.ofMeasurable g hg
    refine ⟨d, inferInstance, (BorelStoch.isGASEq₂_iff_ae_eq (marginalFst f) c d).mpr fun a ↦ ?_⟩
    have hc_det : IsConditionalDeterministic f c :=
      (isDeterministicGiven_iff_of_isConditional hc).mp hf
    have hcom : @ComonObj.comul _ _ _ (X ⊗ A) (Comon.instComonObjTensorObj X A) =
        @ComonObj.comul _ _ _ (X ⊗ A) (BorelStoch.instComonObj (X ⊗ A)) := by
      rw [Comon.tensorObj_comul, CopyDiscardCategory.copy_tensor]
    have hgas : IsGASEq₂ (marginalFst f) (c ≫ Δ[Y]) (Δ[X ⊗ A] ≫ (c ⊗ₘ c)) := by
      simpa only [hcom] using (isConditionalDeterministic_iff_isGASEq₂ f c).mp hc_det
    have hae := (BorelStoch.isGASEq₂_iff_ae_eq (marginalFst f) (c ≫ Δ[Y])
      (Δ[X ⊗ A] ≫ (c ⊗ₘ c))).mp hgas a
    filter_upwards [hae] with x hxc
    have hzo : IsZeroOneMeasure (c.hom (x, a)) := ⟨fun s hs ↦ by
      have : IsMarkovKernel c.hom := c.isMarkov
      have hss := congrArg (fun μ : Measure (Y.obj × Y.obj) ↦ μ (s ×ˢ s)) hxc
      change (Kernel.copy Y.obj ∘ₖ c.hom) (x, a) (s ×ˢ s) =
        ((c.hom ∥ₖ c.hom) ∘ₖ Kernel.copy (X.obj × A.obj)) (x, a) (s ×ˢ s) at hss
      rw [Kernel.copy_comp_apply_prod c.hom (x, a) hs hs, Set.inter_self,
        Kernel.parallelComp_comp_copy, Kernel.prod_apply_prod] at hss
      by_cases hc0 : c.hom (x, a) s = 0
      · exact Or.inl hc0
      · exact Or.inr ((ENNReal.mul_eq_left hc0 (measure_ne_top (c.hom (x, a)) s)).mp hss.symm)⟩
    obtain ⟨y, hy⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := c.hom (x, a))
    have hgy : g (x, a) = y := by
      simp only [g, hy, lintegral_dirac' y hφ, φ, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Real.log_exp, he.leftInverse_invFun y]
    rw [hy, BorelStoch.ofMeasurable_hom, Kernel.deterministic_apply, hgy]
  · have hY_empty : IsEmpty Y.obj := not_nonempty_iff.mp hY
    have hA_empty : IsEmpty A.obj :=
      ⟨fun a ↦ isEmptyElim (nonempty_of_isProbabilityMeasure (f.hom a)).some.2⟩
    have hXA_empty : IsEmpty (X ⊗ A).obj := isEmpty_prod.mpr (Or.inr hA_empty)
    have hmeas : Measurable (fun xa : (X ⊗ A).obj ↦ (isEmptyElim xa : Y.obj)) := by
      intro s _
      rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' s)]
      exact MeasurableSet.empty
    let d : X ⊗ A ⟶ Y := BorelStoch.ofMeasurable (fun xa ↦ isEmptyElim xa) hmeas
    refine ⟨d, inferInstance, (BorelStoch.isGASEq₂_iff_ae_eq (marginalFst f) c d).mpr fun a ↦ ?_⟩
    exact isEmptyElim a
end BorelStochConditional

/-! ### 7. Countable-input terminal transducer conjecture in `BorelStoch.{0}` -/
section BorelStochCountableConjecture
/-- For every countable (or finite) standard Borel input space `I` and every standard Borel output
space `O`, both `UnifilarComb BorelStoch.{0} I O` and `UnifilarMealy BorelStoch.{0} I O` admit
terminal objects. -/
def BorelStochCountableTransducerConjecture : Prop :=
  ∀ (I O : BorelStoch.{0}), Countable I.obj →
    Limits.HasTerminal (UnifilarComb BorelStoch.{0} I O) ∧
      Limits.HasTerminal (UnifilarMealy BorelStoch.{0} I O)

/-- Definitional formula for `BorelStochCountableTransducerConjecture`. -/
theorem borelStochCountableTransducerConjecture_def :
    BorelStochCountableTransducerConjecture =
      (∀ (I O : BorelStoch.{0}), Countable I.obj →
        Limits.HasTerminal (UnifilarComb BorelStoch.{0} I O) ∧
          Limits.HasTerminal (UnifilarMealy BorelStoch.{0} I O)) := rfl

/-- Characterization of `BorelStochCountableTransducerConjecture` via explicit terminal objects
in `UnifilarComb BorelStoch.{0} I O` and `UnifilarMealy BorelStoch.{0} I O`. -/
theorem borelStochCountableTransducerConjecture_iff :
    BorelStochCountableTransducerConjecture ↔
      ∀ (I O : BorelStoch.{0}), Countable I.obj →
        (∃ T : UnifilarComb BorelStoch.{0} I O, Nonempty (Limits.IsTerminal T)) ∧
          (∃ T : UnifilarMealy BorelStoch.{0} I O, Nonempty (Limits.IsTerminal T)) := by
  refine ⟨fun h I O hI ↦ ?_, fun h I O hI ↦ ?_⟩
  · obtain ⟨_, _⟩ := h I O hI
    exact ⟨⟨Limits.terminal _, ⟨Limits.terminalIsTerminal⟩⟩,
      ⟨Limits.terminal _, ⟨Limits.terminalIsTerminal⟩⟩⟩
  · obtain ⟨⟨_, ⟨hC⟩⟩, ⟨_, ⟨hM⟩⟩⟩ := h I O hI
    exact ⟨hC.hasTerminal, hM.hasTerminal⟩
end BorelStochCountableConjecture
end Papers.arxiv_2305_02826
