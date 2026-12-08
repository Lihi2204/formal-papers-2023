module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Dario Stein, "Overdrawing Urns
   using Categories of Signed Probabilities", arXiv:2312.12453,
   https://arxiv.org/abs/2312.12453, DOI: https://doi.org/10.4204/EPTCS.397.11. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12453.DiscreteDraws
public import Papers.arxiv_2312_12453.SignedAndDualBasis
public import TauCeti.Probability.Distributions.Dirichlet.Density
public import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Dirichlet Distributions, Conjugate Priors, and Multinomial Dagger Identities

Formalizes Section `ContDstSec` and Appendix `ProofAppendix` of Bart Jacobs and Dario Stein,
*Overdrawing Urns using Categories of Signed Probabilities* (`arXiv:2312.12453`): `DirichletDef`
(`dirichletDensity`, `dirichletDst`), `DirichletNormalisationEqn` (`dirichletNormalisation`),
`ContinuousBindEqn` (`continuousBind_dirichletDensity_apply`), `DirichletFig`
(`Figures/Mulnom-dagger-proof.tikz`, `dirichletFig_left_*` and `dirichletFig_right_*`), and
`DirichletThm` items 1–4 (`dirichletThmPol`, `dirichletDst_withDensity_multinomialVec`,
`dirichletThmDag_joint`, `dirichletThmFlrn`) under standard Lean axioms.

## Source correspondence (`act_main.tex`)

* Section 4, Definition 3: `dirichletDensity`, `dirichletDst`, `dirichletDst_eq_withDensity`.
* Eq. (6): `dirichletNormalisation`, `simplexIntegral_dirichletDensity`.
* Eq. (7): `continuousBind_dirichletDensity_apply`,
  `continuousBind_dirichletDensity_stdSimplex_apply`, `integral_dirichletDst_eq_simplexIntegral`.
* Figure 1 (`Mulnom-dagger-proof.tikz`): `dirac_map_copy`, `dirichletFig_left_setIntegral`,
  `dirichletFig_left_joint_measure`, `dirichletFig_right_step1`..`4`, `dirichletFig_right_chain`.
* Theorem 1 (and Appendix B proof): `dirichletThmPol`, `dirichletDst_withDensity_multinomialVec`,
  `dirichletDst_bayesPosterior_multinomialVec`, `dirichletThmDag_joint`,
  `dirichletThmDag_fst_marginal`, `dirichletThmDag_fst_marginal_bind`,
  `dirichletThmDag_snd_marginal`, `dirichletThmFlrn`.
* Source discrepancies: None.
-/

public section

noncomputable section

open Convexity Finset MeasureTheory MvPolynomial ProbabilityTheory
open Convexity.StdSimplex
  (toSignedDist_apply toSignedDist_injective toSignedDist_join
    toSignedDist_map toSignedDist_single)
open scoped BigOperators ENNReal Nat NNReal

namespace Papers.arxiv_2312_12453

/-! ### Full-support multiset and simplex helpers -/

/-- The full-support multiset of singletons `1_n = ∑_{i < n} 1|i⟩` in `FullMlt (Fin n)`. -/
def onesFullMlt {n : ℕ} : FullMlt (Fin n) := ⟨onesMlt (Fin n), isFullSupport_onesMlt (Fin n)⟩

@[simp] theorem onesFullMlt_val {n : ℕ} : (onesFullMlt (n := n)).1 = onesMlt (Fin n) := (rfl)

/-- Addition of an arbitrary multiset `m` to a full-support urn `υ` preserves full support. -/
def fullMltAdd {X : Type*} (υ : FullMlt X) (m : X →₀ ℕ) : FullMlt X :=
  ⟨υ.1 + m, (isFullSupport_iff _).mpr fun x ↦
    Nat.lt_of_lt_of_le ((isFullSupport_iff _).mp υ.2 x) (Nat.le_add_right _ _)⟩

@[simp] theorem fullMltAdd_val {X : Type*} (υ : FullMlt X) (m : X →₀ ℕ) :
    (fullMltAdd υ m).1 = υ.1 + m := (rfl)

theorem fullMlt_ne_zero {n : ℕ} [NeZero n] (υ : FullMlt (Fin n)) : υ.1 ≠ 0 := by
  intro h; have h0 : 0 < υ.1 0 := (isFullSupport_iff _).mp υ.2 0; simp [h] at h0

theorem one_le_mltSize_fullMlt {n : ℕ} [NeZero n] (υ : FullMlt (Fin n)) : 1 ≤ mltSize υ.1 :=
  (Fintype.card_pos (α := Fin n)).trans_le (card_le_mltSize_of_isFullSupport υ.2)

/-- Convert a closed-simplex point in `EuclideanSpace ℝ (Fin n)` to `StdSimplex ℝ (Fin n)`. -/
def simplexPointToStdSimplex {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
    (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) : StdSimplex ℝ (Fin n) where
  weights := Finsupp.equivFunOnFinite.symm fun i ↦ p i
  nonneg := fun i ↦ hp.1 i
  total := by simpa [Finsupp.sum_fintype] using hp.2

@[simp] theorem simplexPointToStdSimplex_weights_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n))
    (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) (i : Fin n) :
    (simplexPointToStdSimplex p hp).weights i = p i := by simp [simplexPointToStdSimplex]

private lemma gamma_nat_eq_sub_one_factorial {k : ℕ} (hk : 1 ≤ k) :
    Real.Gamma (k : ℝ) = ((k - 1)! : ℝ) := by
  rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 from by exact_mod_cast (Nat.sub_add_cancel hk).symm,
    Real.Gamma_nat_eq_factorial]

/-! ### Dirichlet density, normalisation, and probability measure (`DirichletDef`) -/

/-- Dirichlet probability density `dir(υ)(r)` on `Δ^n` for a full-support urn `υ`
(`DirichletDef`). -/
def dirichletDensity (n : ℕ) (υ : FullMlt (Fin n)) (r : Fin n → ℝ) : ℝ :=
  ((mltSize υ.1 - 1)! : ℝ) / (mltFact (υ.1 - onesMlt (Fin n)) : ℝ) *
    ∏ i : Fin n, r i ^ (υ.1 i - 1)

theorem dirichletDensity_def (n : ℕ) (υ : FullMlt (Fin n)) :
    dirichletDensity n υ = fun r ↦ ((mltSize υ.1 - 1)! : ℝ) /
      (mltFact (υ.1 - onesMlt (Fin n)) : ℝ) * ∏ i : Fin n, r i ^ (υ.1 i - 1) := (rfl)

@[simp] theorem dirichletDensity_apply (n : ℕ) (υ : FullMlt (Fin n)) (r : Fin n → ℝ) :
    dirichletDensity n υ r = ((mltSize υ.1 - 1)! : ℝ) /
      (mltFact (υ.1 - onesMlt (Fin n)) : ℝ) * ∏ i : Fin n, r i ^ (υ.1 i - 1) := (rfl)

theorem continuous_dirichletDensity (n : ℕ) (υ : FullMlt (Fin n)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) ↦ dirichletDensity n υ p) := by
  simp_rw [dirichletDensity_apply]; fun_prop

theorem dirichletDensity_nonneg (n : ℕ) (υ : FullMlt (Fin n)) {r : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i) : 0 ≤ dirichletDensity n υ r :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i) _)

theorem dirichletDensity_pos (n : ℕ) (υ : FullMlt (Fin n)) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) : 0 < dirichletDensity n υ r :=
  mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (mltFact_pos _)))
    (Finset.prod_pos fun i _ ↦ pow_pos (hr i) _)

theorem dirichletDensity_ones (n : ℕ) (r : Fin n → ℝ) :
    dirichletDensity n onesFullMlt r = ((n - 1)! : ℝ) := by
  simp [dirichletDensity_apply, mltSize_onesMlt]

/-- Dirichlet normalisation identity (`DirichletNormalisationEqn`):
`∫_{Δ^n} ∏ i, r_i^(υ(i) - 1) dr = (υ - 1)! / (‖υ‖ - 1)!`. -/
theorem dirichletNormalisation (n : ℕ) [NeZero n] (υ : FullMlt (Fin n)) :
    simplexIntegral (Fin n) (fun r ↦ ∏ i : Fin n, r i ^ (υ.1 i - 1)) =
      (mltFact (υ.1 - onesMlt (Fin n)) : ℝ) / ((mltSize υ.1 - 1)! : ℝ) := by
  rw [simplexIntegral_pow, Fintype.card_fin]
  have hadd : ∑ i : Fin n, (υ.1 i - 1) + n = mltSize υ.1 := by
    rw [mltSize_eq_sum_fintype, ← Finset.sum_congr rfl fun i _ ↦
      Nat.sub_add_cancel ((isFullSupport_iff _).mp υ.2 i)]
    simp [Finset.sum_add_distrib]
  rw [hadd, show (∏ i : Fin n, (((υ.1 i - 1)! : ℕ) : ℝ)) =
      (mltFact (υ.1 - onesMlt (Fin n)) : ℝ) from by
    rw [mltFact_eq_prod_fintype, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Finsupp.tsub_apply, onesMlt_apply]]

theorem simplexIntegral_dirichletDensity (n : ℕ) [NeZero n] (υ : FullMlt (Fin n)) :
    simplexIntegral (Fin n) (dirichletDensity n υ) = 1 := by
  rw [simplexIntegral_def]; simp_rw [dirichletDensity_apply]
  rw [integral_const_mul, ← simplexIntegral_def (f := fun r ↦ ∏ i : Fin n, r i ^ (υ.1 i - 1)),
    dirichletNormalisation]
  field_simp [(by positivity : ((mltSize υ.1 - 1)! : ℝ) ≠ 0),
    Nat.cast_ne_zero.mpr (mltFact_ne_zero (υ.1 - onesMlt (Fin n)))]

theorem isSignedDensity_dirichletDensity (n : ℕ) [NeZero n] (υ : FullMlt (Fin n)) :
    IsSignedDensity n (dirichletDensity n υ) :=
  (isSignedDensity_iff n _).mpr
    ⟨integrable_of_continuous_simplexRefMeasure (continuous_dirichletDensity n υ),
      simplexIntegral_dirichletDensity n υ⟩

/-- Dirichlet probability measure `Dir(υ)` on `Δ^n ⊆ EuclideanSpace ℝ (Fin n)` (`DirichletDef`),
defined canonically as `TauCeti.Probability.dirichletMeasure (fun i ↦ (υ.1 i : ℝ))`. -/
def dirichletDst (n : ℕ) (υ : FullMlt (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.Probability.dirichletMeasure fun i ↦ (υ.1 i : ℝ)

theorem dirichletDst_def (n : ℕ) (υ : FullMlt (Fin n)) :
    dirichletDst n υ = TauCeti.Probability.dirichletMeasure fun i ↦ (υ.1 i : ℝ) := (rfl)

instance instIsProbabilityMeasureDirichletDst (n : ℕ) [NeZero n] (υ : FullMlt (Fin n)) :
    IsProbabilityMeasure (dirichletDst n υ) :=
  TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun i ↦
    Nat.cast_pos.mpr ((isFullSupport_iff _).mp υ.2 i)

private lemma ae_openSimplex_dirichletDst (n : ℕ) (υ : FullMlt (Fin n)) :
    ∀ᵐ p ∂dirichletDst n υ, (∀ i, 0 < p i) ∧ ∑ i, p i = 1 :=
  TauCeti.Probability.ae_pos_dirichletMeasure.and
    TauCeti.Probability.ae_sum_eq_one_dirichletMeasure

theorem dirichletDst_eq_withDensity (n : ℕ) [NeZero n] (υ : FullMlt (Fin n)) :
    dirichletDst n υ = (simplexRefMeasure (Fin n)).withDensity fun p ↦
      ENNReal.ofReal (dirichletDensity n υ p) := by
  have hυ : ∀ i : Fin n, 1 ≤ υ.1 i := fun i ↦ (isFullSupport_iff _).mp υ.2 i
  rw [dirichletDst_def, dirichletMeasure_eq_withDensity_simplexRefMeasure
    fun i ↦ Nat.cast_pos.mpr (hυ i)]
  congr 1; ext p; congr 1
  rw [show Real.Gamma (∑ i : Fin n, (υ.1 i : ℝ)) = ((mltSize υ.1 - 1)! : ℝ) by
      rw [← Nat.cast_sum, ← mltSize_eq_sum_fintype]
      exact gamma_nat_eq_sub_one_factorial (one_le_mltSize_fullMlt υ),
    show (∏ i : Fin n, Real.Gamma (υ.1 i : ℝ)) = (mltFact (υ.1 - onesMlt (Fin n)) : ℝ) by
      rw [mltFact_eq_prod_fintype, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [gamma_nat_eq_sub_one_factorial (hυ i)]; simp [Finsupp.tsub_apply, onesMlt_apply],
    Finset.prod_congr rfl fun i _ ↦ by
      rw [show (υ.1 i : ℝ) - 1 = ((υ.1 i - 1 : ℕ) : ℝ) from by
        exact_mod_cast (Nat.cast_sub (hυ i)).symm, Real.rpow_natCast], dirichletDensity_apply]

theorem dirichletDst_apply (n : ℕ) [NeZero n] (υ : FullMlt (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) : dirichletDst n υ M =
      ∫⁻ p in M, ENNReal.ofReal (dirichletDensity n υ p) ∂simplexRefMeasure (Fin n) := by
  rw [dirichletDst_eq_withDensity, withDensity_apply']

theorem dirichletDst_real_apply (n : ℕ) [NeZero n] (υ : FullMlt (Fin n))
    (M : Set (EuclideanSpace ℝ (Fin n))) :
    (dirichletDst n υ).real M = ∫ p in M, dirichletDensity n υ p ∂simplexRefMeasure (Fin n) := by
  rw [dirichletDst_eq_withDensity, withDensity_real_apply',
    ← integral_toReal ((continuous_dirichletDensity n υ).measurable.ennreal_ofReal).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_openSimplex_simplexRefMeasure (Fin n))] with p ⟨hp0, _⟩
  exact ENNReal.toReal_ofReal (dirichletDensity_nonneg n υ fun i ↦ (hp0 i).le)

theorem dirichletDst_ones_eq_dirichletMeasure (n : ℕ) :
    dirichletDst n onesFullMlt =
      TauCeti.Probability.dirichletMeasure fun _ : Fin n ↦ (1 : ℝ) := by
  simp [dirichletDst_def]

theorem dirichletDst_ones (n : ℕ) [NeZero n] :
    dirichletDst n onesFullMlt = ENNReal.ofReal ((n - 1)! : ℝ) • simplexRefMeasure (Fin n) := by
  rw [dirichletDst_ones_eq_dirichletMeasure,
    dirichletMeasure_ones_eq_smul_simplexRefMeasure (Fin n), Fintype.card_fin]

/-! ### Continuous Kleisli bind bridge (`ContinuousBindEqn`) -/

theorem measurableSet_closedSimplex (n : ℕ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin n) | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
  rw [Set.ofPred_and, show {p : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ p i} =
    ⋂ i : Fin n, {p : EuclideanSpace ℝ (Fin n) | 0 ≤ p i} from Set.ofPred_forall _]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
    (EuclideanSpace.proj i).continuous.measurable).inter
    ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin n) ↦ ∑ i, p i).measurable
      (measurableSet_singleton 1))

theorem setIntegral_dirichletDst_eq (n : ℕ) [NeZero n] (υ : FullMlt (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ p in A, g p ∂dirichletDst n υ =
      ∫ p in A, g p * dirichletDensity n υ p ∂simplexRefMeasure (Fin n) := by
  rw [dirichletDst_eq_withDensity, setIntegral_withDensity_eq_setIntegral_toReal_smul' A
    ((continuous_dirichletDensity n υ).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_openSimplex_simplexRefMeasure (Fin n))] with p ⟨hp0, _⟩
  rw [smul_eq_mul, ENNReal.toReal_ofReal (dirichletDensity_nonneg n υ fun i ↦ (hp0 i).le),
    mul_comm]

theorem integral_dirichletDst_eq (n : ℕ) [NeZero n] (υ : FullMlt (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ p : EuclideanSpace ℝ (Fin n), g p ∂dirichletDst n υ =
      ∫ p : EuclideanSpace ℝ (Fin n),
        g p * dirichletDensity n υ p ∂simplexRefMeasure (Fin n) := by
  rw [← setIntegral_univ, setIntegral_dirichletDst_eq, setIntegral_univ]

theorem integral_dirichletDst_eq_simplexIntegral (n : ℕ) [NeZero n] (υ : FullMlt (Fin n))
    (g : (Fin n → ℝ) → ℝ) :
    ∫ p : EuclideanSpace ℝ (Fin n), g p ∂dirichletDst n υ =
      simplexIntegral (Fin n) (fun r ↦ g r * dirichletDensity n υ r) := by
  rw [integral_dirichletDst_eq, simplexIntegral_def]

attribute [-instance] Nat.decidableForallFin in
/-- Bridge between `continuousBind` on `dirichletDensity` (`ContinuousBindEqn`) and integration
against the probability measure `dirichletDst`. -/
theorem continuousBind_dirichletDensity_apply {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
    (υ : FullMlt (Fin n)) (c : StdSimplex ℝ (Fin n) → SignedDist ℝ κ)
    (hc : ∀ y, Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩) y else 0) *
        dirichletDensity n υ p) (simplexRefMeasure (Fin n))) (y : κ) :
    continuousBind (dirichletDensity n υ) c hc (simplexIntegral_dirichletDensity n υ) y =
      ∫ p : EuclideanSpace ℝ (Fin n), (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩) y else 0) ∂dirichletDst n υ := by
  rw [continuousBind_apply, integral_dirichletDst_eq]

attribute [-instance] Nat.decidableForallFin in
theorem continuousBind_dirichletDensity_stdSimplex_apply {n : ℕ} [NeZero n] {κ : Type*}
    [Fintype κ] (υ : FullMlt (Fin n)) (c : StdSimplex ℝ (Fin n) → StdSimplex ℝ κ)
    (hc : ∀ y, Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        (c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).toSignedDist y else 0) *
        dirichletDensity n υ p) (simplexRefMeasure (Fin n))) (y : κ) :
    continuousBind (dirichletDensity n υ) (fun ω ↦ (c ω).toSignedDist) hc
        (simplexIntegral_dirichletDensity n υ) y =
      ∫ p : EuclideanSpace ℝ (Fin n), (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        (c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).weights y else 0)
        ∂dirichletDst n υ := by
  rw [continuousBind_dirichletDensity_apply]; simp only [toSignedDist_apply]

attribute [-instance] Nat.decidableForallFin in
private lemma integrable_stdSimplexChannel_mul_dirichletDensity {n : ℕ} [NeZero n] {κ : Type*}
    (υ : FullMlt (Fin n)) (c : StdSimplex ℝ (Fin n) → StdSimplex ℝ κ) (y : κ)
    (hcont : Continuous fun ω : StdSimplex ℝ (Fin n) ↦ (c ω).weights y) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        (c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).toSignedDist y
      else 0) * dirichletDensity n υ p) (simplexRefMeasure (Fin n)) := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin n)) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  let p₀ : S := stdSimplexHomeomorphSimplex (Fin n) (StdSimplex.single (0 : Fin n))
  let projS : EuclideanSpace ℝ (Fin n) → S :=
    fun p ↦ ⟨if p ∈ S then p else p₀.1, by split_ifs with hp <;> [exact hp; exact p₀.2]⟩
  have hmeas_p : Measurable projS :=
    (Measurable.ite (measurableSet_closedSimplex n) measurable_id measurable_const).subtype_mk
  have hmeas_f : Measurable fun p : EuclideanSpace ℝ (Fin n) ↦
      if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        (c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).toSignedDist y else 0 := by
    rw [show (fun p : EuclideanSpace ℝ (Fin n) ↦ if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        (c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).toSignedDist y else 0) =
        fun p ↦ if p ∈ S then
          (c ((stdSimplexHomeomorphSimplex (Fin n)).symm (projS p))).weights y else 0 from
      funext fun p ↦ by
        by_cases hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
        · have hpS : p ∈ S := hp
          rw [dite_eq_left hp, ite_eq_left hpS, toSignedDist_apply]
          exact congrArg
            (fun q : S ↦ (c ((stdSimplexHomeomorphSimplex (Fin n)).symm q)).weights y)
            (Subtype.ext (ite_eq_left hpS).symm)
        · rw [dite_eq_right hp, ite_eq_right (show p ∉ S from hp)]]
    exact Measurable.ite (measurableSet_closedSimplex n)
      (((hcont.comp (stdSimplexHomeomorphSimplex (Fin n)).symm.continuous).measurable).comp
        hmeas_p) measurable_const
  refine (integrable_of_continuous_simplexRefMeasure (continuous_dirichletDensity n υ)).bdd_mul
    (c := 1) hmeas_f.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
  · rw [dite_eq_left hp, toSignedDist_apply, Real.norm_of_nonneg ((c _).nonneg y)]
    by_cases hy : y ∈ (c ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).weights.support
    · exact (Finset.single_le_sum (fun z _ ↦ (c _).nonneg z) hy).trans_eq (c _).total
    · rw [Finsupp.notMem_support_iff.mp hy]; norm_num
  · rw [dite_eq_right hp, norm_zero]; norm_num

/-! ### `DirichletThm` item `DirichletThmPol`: Multinomial over Dirichlet is Pólya -/

private lemma measurable_ofReal_eval_multinomialVec {n K : ℕ} (m : MltK (Fin n) K) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (MvPolynomial.eval p (multinomialVec m).1.1) :=
  ((MvPolynomial.continuous_eval (p := (multinomialVec m).1.1)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous)).measurable.ennreal_ofReal

attribute [-instance] Nat.decidableForallFin in
theorem integrable_multinomialDst_mul_dirichletDensity (n : ℕ) [NeZero n] (K : ℕ)
    (υ : FullMlt (Fin n)) (m : MltK (Fin n) K) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        (multinomialDst K ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩)).toSignedDist m
      else 0) * dirichletDensity n υ p) (simplexRefMeasure (Fin n)) := by
  refine integrable_stdSimplexChannel_mul_dirichletDensity υ (multinomialDst K) m ?_
  let g : (Fin n → ℝ) → ℝ := fun r ↦ (mltCoeff m.1 : ℝ) * ∏ i : Fin n, r i ^ m.1 i
  rw [show (fun ω : StdSimplex ℝ (Fin n) ↦ (multinomialDst K ω).weights m) =
      g ∘ fun ω ↦ (ω.weights : Fin n → ℝ) from
    funext fun ω ↦ multinomialDst_weights_apply_fintype K ω m]
  exact (by fun_prop : Continuous g).comp
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous

/-- Pointwise density/likelihood multiplication identity (`DirichletThmPol` and
`DirichletThmConj`): `mn[K](r)(m) * dir(υ)(r) = pol[K](υ)(m) * dir(υ + m)(r)`. -/
theorem eval_multinomialVec_mul_dirichletDensity {n K : ℕ} [NeZero n] (υ : FullMlt (Fin n))
    (m : MltK (Fin n) K) (r : Fin n → ℝ) :
    MvPolynomial.eval r (multinomialVec m).1.1 * dirichletDensity n υ r =
      (polyaDst K υ.1 υ.2).weights m * dirichletDensity n (fullMltAdd υ m.1) r := by
  have hL : 1 ≤ mltSize υ.1 := one_le_mltSize_fullMlt υ
  rw [eval_multinomialVec, dirichletDensity_apply, polyaDst_weights_apply, dirichletDensity_apply,
    mltCoeff_cast_eq_div, m.2, mltMultichoose_cast_eq_div υ.2 m.1,
    show mltSize (fullMltAdd υ m.1).1 = mltSize υ.1 + K by simp [mltSize_add, m.2],
    show (((mltSize υ.1 + K - 1).choose K : ℕ) : ℝ) = (((mltSize υ.1 + K - 1)! : ℕ) : ℝ) /
      ((K ! : ℝ) * ((mltSize υ.1 - 1)! : ℝ)) from by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (by
        rw [← show mltSize υ.1 + K - 1 - K = mltSize υ.1 - 1 by omega, ← mul_assoc]
        exact Nat.choose_mul_factorial_mul_factorial (by omega) :
          (mltSize υ.1 + K - 1).choose K * (K ! * (mltSize υ.1 - 1)!) = (mltSize υ.1 + K - 1)!),
    mul_mul_mul_comm, show (∏ i : Fin n, r i ^ m.1 i) * ∏ i : Fin n, r i ^ (υ.1 i - 1) =
      ∏ i : Fin n, r i ^ ((fullMltAdd υ m.1).1 i - 1) from by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hvi : 1 ≤ υ.1 i := (isFullSupport_iff _).mp υ.2 i
        rw [← pow_add, show m.1 i + (υ.1 i - 1) = υ.1 i + m.1 i - 1 by omega, fullMltAdd_val,
          Finsupp.add_apply], ← mul_assoc, fullMltAdd_val]
  congr 1
  field_simp [(by positivity : (K ! : ℝ) ≠ 0), (by positivity : ((mltSize υ.1 - 1)! : ℝ) ≠ 0),
    (by positivity : (((mltSize υ.1 + K - 1)! : ℕ) : ℝ) ≠ 0),
    Nat.cast_ne_zero.mpr (mltFact_ne_zero m.1),
    Nat.cast_ne_zero.mpr (mltFact_ne_zero (υ.1 - onesMlt (Fin n))),
    Nat.cast_ne_zero.mpr (mltFact_ne_zero (υ.1 + m.1 - onesMlt (Fin n)))]

theorem integral_eval_multinomialVec_dirichletDst {n K : ℕ} [NeZero n] (υ : FullMlt (Fin n))
    (m : MltK (Fin n) K) :
    ∫ p : EuclideanSpace ℝ (Fin n), MvPolynomial.eval p (multinomialVec m).1.1
        ∂dirichletDst n υ = (polyaDst K υ.1 υ.2).weights m := by
  rw [integral_dirichletDst_eq_simplexIntegral
    (g := fun r : Fin n → ℝ ↦ MvPolynomial.eval r (multinomialVec m).1.1),
    show (fun r : Fin n → ℝ ↦ MvPolynomial.eval r (multinomialVec m).1.1 *
      dirichletDensity n υ r) = fun r ↦ (polyaDst K υ.1 υ.2).weights m *
        dirichletDensity n (fullMltAdd υ m.1) r from funext fun r ↦
      eval_multinomialVec_mul_dirichletDensity υ m r,
    simplexIntegral_def, integral_const_mul, ← simplexIntegral_def,
    simplexIntegral_dirichletDensity, mul_one]

/-- Theorem `DirichletThm` item `DirichletThmPol`: multinomial over Dirichlet is Pólya,
`mn[K] ≪ Dir(υ) = pol[K](υ)`. -/
theorem dirichletThmPol (n : ℕ) [NeZero n] (K : ℕ) (υ : FullMlt (Fin n)) :
    continuousBind (dirichletDensity n υ) (fun ω ↦ (multinomialDst K ω).toSignedDist)
        (integrable_multinomialDst_mul_dirichletDensity n K υ)
        (simplexIntegral_dirichletDensity n υ) = (polyaDst K υ.1 υ.2).toSignedDist := by
  ext m
  rw [continuousBind_apply_of_continuous _ _
    (g := fun ψ r ↦ MvPolynomial.eval r (multinomialVec ψ).1.1) (fun ψ ω ↦ by
      rw [toSignedDist_apply, multinomialDst_weights_eq_eval_multinomialPoly,
        ← multinomialVec_poly]
      exact congrArg (fun x ↦ MvPolynomial.eval x _) (funext fun i ↦
        (stdSimplexToEuclidean_apply ω i).symm)),
    ← integral_dirichletDst_eq_simplexIntegral, integral_eval_multinomialVec_dirichletDst,
    toSignedDist_apply]

theorem dirichletThmPol_eq_dirichletMultinomialMeasure_real (n : ℕ) [NeZero n] (K : ℕ)
    (υ : FullMlt (Fin n)) (m : MltK (Fin n) K) :
    continuousBind (dirichletDensity n υ) (fun ω ↦ (multinomialDst K ω).toSignedDist)
        (integrable_multinomialDst_mul_dirichletDensity n K υ)
        (simplexIntegral_dirichletDensity n υ) m =
      (TauCeti.Probability.dirichletMultinomialMeasure K (fun i ↦ (υ.1 i : ℝ))).real
        {fun i ↦ m.1 i} := by
  rw [dirichletThmPol, toSignedDist_apply, polyaDst_weights_eq_dirichletMultinomialMeasure_real]

theorem dirichletMultinomialMeasure_eq_bind_dirichletDst (n : ℕ) [NeZero n] (K : ℕ)
    (υ : FullMlt (Fin n)) :
    TauCeti.Probability.dirichletMultinomialMeasure K (fun i ↦ (υ.1 i : ℝ)) =
      (dirichletDst n υ).bind fun p ↦
        if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
          TauCeti.Probability.multinomialMeasure K
            (toNNRealSimplex (simplexPointToStdSimplex p hp))
        else 0 := by
  let pFun : EuclideanSpace ℝ (Fin n) → StdSimplex ℝ≥0 (Fin n) := fun p ↦
    if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then toNNRealSimplex (simplexPointToStdSimplex p hp)
    else toNNRealSimplex (StdSimplex.single (0 : Fin n))
  rw [dirichletDst_def, TauCeti.Probability.dirichletMultinomialMeasure_eq_bind K pFun (by
    filter_upwards [ae_openSimplex_dirichletDst n υ] with p ⟨hp0, hp1⟩ i
    simp [pFun, dite_eq_left (⟨fun j ↦ (hp0 j).le, hp1⟩ : (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1)])]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_openSimplex_dirichletDst n υ] with p ⟨hp0, hp1⟩
  simp only [pFun, dite_eq_left (⟨fun j ↦ (hp0 j).le, hp1⟩ : (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1)]

/-! ### `DirichletThm` item `DirichletThmConj` and `DirichletFig` left -/

/-- Discrete probability measure on `X` associated to `ω : StdSimplex ℝ X`. -/
def dstMeasure {X : Type*} [Fintype X] [MeasurableSpace X] (ω : StdSimplex ℝ X) : Measure X :=
  ∑ x : X, ENNReal.ofReal (ω.weights x) • Measure.dirac x

theorem dstMeasure_def {X : Type*} [Fintype X] [MeasurableSpace X] (ω : StdSimplex ℝ X) :
    dstMeasure ω = ∑ x : X, ENNReal.ofReal (ω.weights x) • Measure.dirac x := (rfl)

theorem dstMeasure_apply {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (ω : StdSimplex ℝ X) (s : Set X) :
    dstMeasure ω s = ∑ x : X, s.indicator (fun y ↦ ENNReal.ofReal (ω.weights y)) x := by
  classical
  rw [dstMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.of_discrete,
    tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hx : x ∈ s <;> simp [hx]

instance instIsProbabilityMeasureDstMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (ω : StdSimplex ℝ X) : IsProbabilityMeasure (dstMeasure ω) where
  measure_univ := by
    rw [dstMeasure_apply]; simp only [Set.indicator_univ]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ ω.nonneg x), ω.total_of_fintype,
      ENNReal.ofReal_one]

@[simp] theorem dstMeasure_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (ω : StdSimplex ℝ X) (x : X) :
    dstMeasure ω {x} = ENNReal.ofReal (ω.weights x) := by
  rw [dstMeasure_apply, Finset.sum_eq_single x (fun _ _ hne ↦ by simp [hne])
    (fun h ↦ absurd (Finset.mem_univ x) h), Set.indicator_of_mem (Set.mem_singleton x)]

theorem dstMeasure_polyaDst_map_val (n : ℕ) [NeZero n] (K : ℕ) (υ : FullMlt (Fin n))
    [MeasurableSpace (MltK (Fin n) K)] [DiscreteMeasurableSpace (MltK (Fin n) K)] :
    (dstMeasure (polyaDst K υ.1 υ.2)).map (fun m : MltK (Fin n) K ↦ fun i ↦ m.1 i) =
      TauCeti.Probability.dirichletMultinomialMeasure K (fun i ↦ (υ.1 i : ℝ)) := by
  have ha : ∀ i : Fin n, (0 : ℝ) < (υ.1 i : ℝ) :=
    fun i ↦ Nat.cast_pos.mpr ((isFullSupport_iff _).mp υ.2 i)
  have _ := TauCeti.Probability.isProbabilityMeasure_dirichletMultinomialMeasure (n := K) ha
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  by_cases hk : ∑ i : Fin n, k i = K
  · let m : MltK (Fin n) K :=
      (mltKEquivPiAntidiag (Fin n) K).symm ⟨k, by simpa [Finset.mem_piAntidiag] using hk⟩
    have hpre : (fun ψ : MltK (Fin n) K ↦ fun i ↦ ψ.1 i) ⁻¹' {k} = {m} := by
      ext ψ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, Finsupp.ext_iff]
      exact ⟨fun h i ↦ by simpa [m] using congrFun h i,
        fun h ↦ funext fun i ↦ by simpa [m] using h i⟩
    rw [hpre, dstMeasure_singleton, polyaDst_weights_eq_dirichletMultinomialMeasure_real,
      show (fun i : Fin n ↦ m.1 i) = k from funext fun i ↦ by simp [m],
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · rw [show (fun ψ : MltK (Fin n) K ↦ fun i ↦ ψ.1 i) ⁻¹' {k} = ∅ from
        Set.eq_empty_of_forall_notMem fun ψ hψ ↦
          hk (by rw [← Set.mem_singleton_iff.mp hψ, ← mltSize_eq_sum_fintype, ψ.2]),
      measure_empty]
    exact Eq.symm <| by_contra fun hne ↦
      hk ((TauCeti.Probability.dirichletMultinomialMeasure_singleton_ne_zero_iff ha K k).mp hne)

/-- Measure-valued multinomial draw kernel on `EuclideanSpace ℝ (Fin n)`. -/
def multinomialDstMeasure (n K : ℕ) [MeasurableSpace (MltK (Fin n) K)]
    (p : EuclideanSpace ℝ (Fin n)) : Measure (MltK (Fin n) K) :=
  if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
    dstMeasure (multinomialDst K (simplexPointToStdSimplex p hp))
  else 0

theorem multinomialDstMeasure_of_mem (n K : ℕ) [MeasurableSpace (MltK (Fin n) K)]
    [DiscreteMeasurableSpace (MltK (Fin n) K)] {p : EuclideanSpace ℝ (Fin n)}
    (hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) (s : Set (MltK (Fin n) K)) :
    multinomialDstMeasure n K p s = ∑ m : MltK (Fin n) K,
      s.indicator (fun ψ ↦ ENNReal.ofReal (MvPolynomial.eval p (multinomialVec ψ).1.1)) m := by
  rw [multinomialDstMeasure, dite_eq_left hp, dstMeasure_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm : m ∈ s
  · simp only [Set.indicator_of_mem hm, multinomialDst_weights_apply_fintype, eval_multinomialVec,
      simplexPointToStdSimplex_weights_apply]
  · simp [Set.indicator_of_notMem hm]

theorem measurable_multinomialDstMeasure (n K : ℕ) [MeasurableSpace (MltK (Fin n) K)]
    [DiscreteMeasurableSpace (MltK (Fin n) K)] : Measurable (multinomialDstMeasure n K) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  let S : Set (EuclideanSpace ℝ (Fin n)) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
  rw [show (fun p : EuclideanSpace ℝ (Fin n) ↦ multinomialDstMeasure n K p s) = fun p ↦
      if p ∈ S then ∑ m : MltK (Fin n) K, s.indicator
        (fun ψ ↦ ENNReal.ofReal (MvPolynomial.eval p (multinomialVec ψ).1.1)) m else 0 from
    funext fun p ↦ by
      split_ifs with hpS
      · exact multinomialDstMeasure_of_mem n K hpS s
      · simp [multinomialDstMeasure, show ¬ ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) from hpS]]
  refine Measurable.ite (measurableSet_closedSimplex n) (Finset.measurable_sum _ fun m _ ↦ ?_)
    measurable_const
  by_cases hm : m ∈ s
  · simp only [Set.indicator_of_mem hm]; exact measurable_ofReal_eval_multinomialVec m
  · simp [hm]

theorem measurable_graphRight_multinomialDstMeasure (n K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)] [DiscreteMeasurableSpace (MltK (Fin n) K)] :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (multinomialDstMeasure n K p).map fun m ↦ (p, m)) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  rw [show (fun p : EuclideanSpace ℝ (Fin n) ↦
      ((multinomialDstMeasure n K p).map fun m ↦ (p, m)) S) = fun p ↦
      ∑ m : MltK (Fin n) K, if (p, m) ∈ S then multinomialDstMeasure n K p {m} else 0 from
    funext fun p ↦ by
      rw [Measure.map_apply Measurable.of_discrete hS]
      by_cases hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1
      · rw [multinomialDstMeasure_of_mem n K hp]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hmS : (p, m) ∈ S
        · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hmS), ite_eq_left hmS,
            multinomialDstMeasure, dite_eq_left hp, dstMeasure_singleton,
            multinomialDst_weights_apply_fintype, eval_multinomialVec]
          simp_rw [simplexPointToStdSimplex_weights_apply]
        · simp [hmS]
      · simp [multinomialDstMeasure, hp]]
  exact Finset.measurable_sum _ fun m _ ↦ Measurable.ite
    ((measurable_id.prodMk measurable_const) hS)
    ((Measure.measurable_coe (MeasurableSet.singleton m)).comp
      (measurable_multinomialDstMeasure n K)) measurable_const

theorem polyaDst_weights_pos {X : Type*} [Fintype X] [Nonempty X] (K : ℕ) (v : X →₀ ℕ)
    (hv : IsFullSupport v) (m : MltK X K) : 0 < (polyaDst K v hv).weights m := by
  rw [polyaDst_weights_apply]
  have hL : 1 ≤ mltSize v :=
    (Fintype.card_pos (α := X)).trans_le (card_le_mltSize_of_isFullSupport hv)
  exact div_pos (Nat.cast_pos.mpr (mltMultichoose_pos hv m.1))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

/-- Theorem `DirichletThm` item `DirichletThmConj` (measure update): updating `Dir(υ)` by the
multinomial likelihood `mn[K](-)(m)` gives `pol[K](υ)(m) • Dir(υ + m)`. -/
theorem dirichletDst_withDensity_multinomialVec {n K : ℕ} [NeZero n] (υ : FullMlt (Fin n))
    (m : MltK (Fin n) K) :
    (dirichletDst n υ).withDensity
        (fun p ↦ ENNReal.ofReal (MvPolynomial.eval p (multinomialVec m).1.1)) =
      ENNReal.ofReal ((polyaDst K υ.1 υ.2).weights m) • dirichletDst n (fullMltAdd υ m.1) := by
  rw [dirichletDst_eq_withDensity, dirichletDst_eq_withDensity,
    ← withDensity_mul _ (continuous_dirichletDensity n υ).measurable.ennreal_ofReal
      (measurable_ofReal_eval_multinomialVec m), ← withDensity_smul _
      (continuous_dirichletDensity n (fullMltAdd υ m.1)).measurable.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_openSimplex_simplexRefMeasure (Fin n)] with p ⟨hp0, _⟩
  change ENNReal.ofReal (dirichletDensity n υ p) *
      ENNReal.ofReal (MvPolynomial.eval p (multinomialVec m).1.1) =
    ENNReal.ofReal ((polyaDst K υ.1 υ.2).weights m) *
      ENNReal.ofReal (dirichletDensity n (fullMltAdd υ m.1) p)
  rw [← ENNReal.ofReal_mul (dirichletDensity_nonneg n υ fun i ↦ (hp0 i).le),
    ← ENNReal.ofReal_mul ((polyaDst K υ.1 υ.2).nonneg m),
    mul_comm (dirichletDensity n υ p), eval_multinomialVec_mul_dirichletDensity]

/-- Normalized Bayes posterior form of `DirichletThmConj`: dividing by `pol[K](υ)(m) > 0`
yields `Dir(υ + m)`. -/
theorem dirichletDst_bayesPosterior_multinomialVec {n K : ℕ} [NeZero n] (υ : FullMlt (Fin n))
    (m : MltK (Fin n) K) :
    (ENNReal.ofReal ((polyaDst K υ.1 υ.2).weights m))⁻¹ •
        ((dirichletDst n υ).withDensity
          fun p ↦ ENNReal.ofReal (MvPolynomial.eval p (multinomialVec m).1.1)) =
      dirichletDst n (fullMltAdd υ m.1) := by
  rw [dirichletDst_withDensity_multinomialVec, smul_smul, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (polyaDst_weights_pos K υ.1 υ.2 m)).ne' ENNReal.ofReal_ne_top,
    one_smul]

theorem dirichletDst_bayesPosterior_div_multinomialVec {n K : ℕ} [NeZero n] (υ : FullMlt (Fin n))
    (m : MltK (Fin n) K) :
    (dirichletDst n υ).withDensity (fun p ↦ ENNReal.ofReal
        (MvPolynomial.eval p (multinomialVec m).1.1 / (polyaDst K υ.1 υ.2).weights m)) =
      dirichletDst n (fullMltAdd υ m.1) := by
  have hpos : (0 : ℝ) < (polyaDst K υ.1 υ.2).weights m := polyaDst_weights_pos K υ.1 υ.2 m
  rw [show (fun p : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal
      (MvPolynomial.eval p (multinomialVec m).1.1 / (polyaDst K υ.1 υ.2).weights m)) =
      (ENNReal.ofReal ((polyaDst K υ.1 υ.2).weights m))⁻¹ • fun p : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (MvPolynomial.eval p (multinomialVec m).1.1) from funext fun p ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    rw [mul_comm, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), ENNReal.ofReal_inv_of_pos hpos],
    withDensity_smul _ (measurable_ofReal_eval_multinomialVec m),
    dirichletDst_bayesPosterior_multinomialVec]

/-- Left diagram of `DirichletFig` (set-integral form):
`∫_A mn[K](r)(m) dDir(υ)(r) = pol[K](υ)(m) * Dir(υ + m)(A)`. -/
theorem dirichletFig_left_setIntegral {n K : ℕ} [NeZero n] (υ : FullMlt (Fin n))
    (m : MltK (Fin n) K) (A : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ p in A, MvPolynomial.eval p (multinomialVec m).1.1 ∂dirichletDst n υ =
      (polyaDst K υ.1 υ.2).weights m * (dirichletDst n (fullMltAdd υ m.1)).real A := by
  rw [setIntegral_dirichletDst_eq n υ A (fun p ↦ MvPolynomial.eval p (multinomialVec m).1.1),
    show (fun p : EuclideanSpace ℝ (Fin n) ↦
      MvPolynomial.eval p (multinomialVec m).1.1 * dirichletDensity n υ p) =
      fun p : EuclideanSpace ℝ (Fin n) ↦
        (polyaDst K υ.1 υ.2).weights m * dirichletDensity n (fullMltAdd υ m.1) p from
      funext fun p ↦ eval_multinomialVec_mul_dirichletDensity υ m p]
  simp_rw [integral_const_mul, ← dirichletDst_real_apply]

/-- Left diagram of `DirichletFig` (joint measure equality on `Δ^n × M[K](Fin n)`):
`bind ⟨id, mn[K]⟩ (Dir(υ)) = bind ⟨Dir(υ + -), id⟩ (pol[K](υ))`. -/
theorem dirichletFig_left_joint_measure (n : ℕ) [NeZero n] (K : ℕ) (υ : FullMlt (Fin n))
    [MeasurableSpace (MltK (Fin n) K)] [DiscreteMeasurableSpace (MltK (Fin n) K)] :
    (dirichletDst n υ).bind (fun p ↦ (multinomialDstMeasure n K p).map fun m ↦ (p, m)) =
      (dstMeasure (polyaDst K υ.1 υ.2)).bind
        (fun m ↦ (dirichletDst n (fullMltAdd υ m.1)).map fun p ↦ (p, m)) := by
  classical
  have hmL := measurable_graphRight_multinomialDstMeasure n K
  have hprobL : IsProbabilityMeasure
      ((dirichletDst n υ).bind (fun p ↦ (multinomialDstMeasure n K p).map fun m ↦ (p, m))) :=
    isProbabilityMeasure_bind hmL.aemeasurable <| by
      filter_upwards [ae_openSimplex_dirichletDst n υ] with p ⟨hp0, hp1⟩
      have : IsProbabilityMeasure (multinomialDstMeasure n K p) := by
        rw [multinomialDstMeasure, dite_eq_left ⟨fun i ↦ (hp0 i).le, hp1⟩]; infer_instance
      infer_instance
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  calc ((dirichletDst n υ).bind (fun p ↦ (multinomialDstMeasure n K p).map fun m ↦ (p, m)))
          (A ×ˢ B)
      = ∫⁻ p : EuclideanSpace ℝ (Fin n),
          ((multinomialDstMeasure n K p).map fun m ↦ (p, m)) (A ×ˢ B) ∂dirichletDst n υ :=
        Measure.bind_apply (hA.prod hB) hmL.aemeasurable
    _ = ∫⁻ p : EuclideanSpace ℝ (Fin n), ∑ m : MltK (Fin n) K, if m ∈ B then
          A.indicator (fun q ↦ ENNReal.ofReal (MvPolynomial.eval q (multinomialVec m).1.1)) p
          else 0 ∂dirichletDst n υ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_openSimplex_dirichletDst n υ] with p ⟨hp0, hp1⟩
        rw [Measure.map_apply Measurable.of_discrete (hA.prod hB),
          multinomialDstMeasure_of_mem n K ⟨fun i ↦ (hp0 i).le, hp1⟩]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hpA : p ∈ A <;> by_cases hmB : m ∈ B <;> simp [hpA, hmB]
    _ = ∑ m : MltK (Fin n) K, if m ∈ B then ENNReal.ofReal ((polyaDst K υ.1 υ.2).weights m) *
          (dirichletDst n (fullMltAdd υ m.1)) A else 0 := by
        rw [lintegral_finsetSum _ fun m _ ↦ by
          by_cases hmB : m ∈ B
          · simp only [hmB, ↓reduceIte]
            exact (measurable_ofReal_eval_multinomialVec m).indicator hA
          · simp [hmB]]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hmB : m ∈ B
        · simp only [hmB, ↓reduceIte, lintegral_indicator hA]
          rw [← withDensity_apply _ hA, dirichletDst_withDensity_multinomialVec,
            smul_apply, smul_eq_mul]
        · simp [hmB]
    _ = ((dstMeasure (polyaDst K υ.1 υ.2)).bind
          (fun m ↦ (dirichletDst n (fullMltAdd υ m.1)).map fun p ↦ (p, m))) (A ×ˢ B) := by
        rw [Measure.bind_apply (hA.prod hB) Measurable.of_discrete.aemeasurable, dstMeasure_def,
          ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, Measure.map_apply
          (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin n) ↦ (p, m)) (hA.prod hB)]
        by_cases hmB : m ∈ B
        · simp [hmB, show (fun p ↦ (p, m)) ⁻¹' (A ×ˢ B) = A from by ext p; simp [hmB]]
        · simp [hmB, show (fun p ↦ (p, m)) ⁻¹' (A ×ˢ B) = ∅ from by ext p; simp [hmB]]

/-! ### `DirichletFig` right (5-diagram chain) and `DirichletThm` item `DirichletThmDag` -/

/-- The uniform probability measure `uf_{D(n)} = (n - 1)! • simplexRefMeasure` on `Δ^n`. -/
def uniformSimplexMeasure (n : ℕ) [NeZero n] : Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal ((n - 1)! : ℝ) • simplexRefMeasure (Fin n)

theorem uniformSimplexMeasure_def (n : ℕ) [NeZero n] :
    uniformSimplexMeasure n = ENNReal.ofReal ((n - 1)! : ℝ) • simplexRefMeasure (Fin n) := (rfl)

theorem uniformSimplexMeasure_eq_dirichletDst_ones (n : ℕ) [NeZero n] :
    uniformSimplexMeasure n = dirichletDst n onesFullMlt := (dirichletDst_ones n).symm

instance instIsProbabilityMeasureUniformSimplexMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformSimplexMeasure n) := by
  rw [uniformSimplexMeasure_eq_dirichletDst_ones]; infer_instance

private lemma dirac_bind_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] (a : α) (f : α → Measure β) : (Measure.dirac a).bind f = f a :=
  Measure.ext fun _ hs ↦ by rw [Measure.bind_apply hs aemeasurable_dirac, lintegral_dirac]

/-- Point measures commute with copying (`Mulnom-dagger-proof.tikz`). -/
theorem dirac_map_copy {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (x₀ : α) :
    (Measure.dirac x₀).map (fun x ↦ (x, x)) = (Measure.dirac x₀).prod (Measure.dirac x₀) := by
  rw [Measure.map_dirac, Measure.dirac_prod_dirac]

/-- Step 1 of `DirichletFig` (`Mulnom-dagger-proof.tikz`): `uf_{D(n)} = Dir(1)`. -/
theorem dirichletFig_right_step1 (n : ℕ) [NeZero n] (K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)]
    [MeasurableSpace (FullMlt (Fin n))] [MeasurableSingletonClass (FullMlt (Fin n))] :
    (uniformSimplexMeasure n).bind (fun p ↦ (multinomialDstMeasure n K p).map fun m ↦ (p, m)) =
      ((Measure.dirac (onesFullMlt (n := n))).bind (dirichletDst n)).bind
        (fun p ↦ (multinomialDstMeasure n K p).map fun m ↦ (p, m)) := by
  rw [uniformSimplexMeasure_eq_dirichletDst_ones, dirac_bind_eq]

/-- Step 2 of `DirichletFig` (`Mulnom-dagger-proof.tikz`): conjugate prior at `1`. -/
theorem dirichletFig_right_step2 (n : ℕ) [NeZero n] (K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)] [DiscreteMeasurableSpace (MltK (Fin n) K)]
    [MeasurableSpace (FullMlt (Fin n))] [MeasurableSingletonClass (FullMlt (Fin n))] :
    ((Measure.dirac (onesFullMlt (n := n))).bind (dirichletDst n)).bind
        (fun p ↦ (multinomialDstMeasure n K p).map fun m ↦ (p, m)) =
      (Measure.dirac (onesFullMlt (n := n))).bind fun υ₀ ↦
        (dstMeasure (polyaDst K υ₀.1 υ₀.2)).bind
          fun m ↦ (dirichletDst n (fullMltAdd υ₀ m.1)).map fun p ↦ (p, m) := by
  rw [dirac_bind_eq, dirac_bind_eq]; exact dirichletFig_left_joint_measure n K onesFullMlt

/-- Step 3 of `DirichletFig` (`Mulnom-dagger-proof.tikz`): `1|1⟩` commutes with copying. -/
theorem dirichletFig_right_step3 (n : ℕ) [NeZero n] (K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)]
    [MeasurableSpace (FullMlt (Fin n))] [MeasurableSingletonClass (FullMlt (Fin n))] :
    ((Measure.dirac (onesFullMlt (n := n))).bind fun υ₀ ↦ (dstMeasure (polyaDst K υ₀.1 υ₀.2)).bind
        fun m ↦ (dirichletDst n (fullMltAdd υ₀ m.1)).map fun p ↦ (p, m)) =
      ((Measure.dirac (onesFullMlt (n := n))).prod (Measure.dirac (onesFullMlt (n := n)))).bind
        fun q ↦ (dstMeasure (polyaDst K q.2.1 q.2.2)).bind
          fun m ↦ (dirichletDst n (fullMltAdd q.1 m.1)).map fun p ↦ (p, m) := by
  rw [Measure.dirac_prod_dirac, dirac_bind_eq, dirac_bind_eq]

/-- Step 4 of `DirichletFig` (`Mulnom-dagger-proof.tikz`): `pol[K](1) = uf_{M[K](n)}`. -/
theorem dirichletFig_right_step4 (n : ℕ) [NeZero n] (K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)]
    [MeasurableSpace (FullMlt (Fin n))] [MeasurableSingletonClass (FullMlt (Fin n))] :
    (((Measure.dirac (onesFullMlt (n := n))).prod (Measure.dirac (onesFullMlt (n := n)))).bind
        fun q ↦ (dstMeasure (polyaDst K q.2.1 q.2.2)).bind
          fun m ↦ (dirichletDst n (fullMltAdd q.1 m.1)).map fun p ↦ (p, m)) =
      (dstMeasure (uniformDst (MltK (Fin n) K))).bind
        fun m ↦ (dirichletDst n (fullMltAdd onesFullMlt m.1)).map fun p ↦ (p, m) := by
  rw [Measure.dirac_prod_dirac, dirac_bind_eq,
    show polyaDst K onesFullMlt.1 onesFullMlt.2 = uniformDst (MltK (Fin n) K) from
      polyaDst_onesMlt K]

/-- Complete five-diagram equality of `DirichletFig` (`Mulnom-dagger-proof.tikz`). -/
theorem dirichletFig_right_chain (n : ℕ) [NeZero n] (K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)] [DiscreteMeasurableSpace (MltK (Fin n) K)]
    [MeasurableSpace (FullMlt (Fin n))] [MeasurableSingletonClass (FullMlt (Fin n))] :
    (uniformSimplexMeasure n).bind (fun p ↦ (multinomialDstMeasure n K p).map fun m ↦ (p, m)) =
      (dstMeasure (uniformDst (MltK (Fin n) K))).bind
        fun m ↦ (dirichletDst n (fullMltAdd onesFullMlt m.1)).map fun p ↦ (p, m) :=
  (dirichletFig_right_step1 n K).trans <| (dirichletFig_right_step2 n K).trans <|
    (dirichletFig_right_step3 n K).trans (dirichletFig_right_step4 n K)

/-- Theorem `DirichletThm` item `DirichletThmDag` (joint Bayesian-inversion equality). -/
theorem dirichletThmDag_joint (n : ℕ) [NeZero n] (K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)] [DiscreteMeasurableSpace (MltK (Fin n) K)] :
    (uniformSimplexMeasure n).bind (fun p ↦ (multinomialDstMeasure n K p).map fun m ↦ (p, m)) =
      (dstMeasure (uniformDst (MltK (Fin n) K))).bind
        fun m ↦ (dirichletDst n (fullMltAdd onesFullMlt m.1)).map fun p ↦ (p, m) := by
  rw [uniformSimplexMeasure_eq_dirichletDst_ones, dirichletFig_left_joint_measure,
    show polyaDst K onesFullMlt.1 onesFullMlt.2 = uniformDst (MltK (Fin n) K) from
      polyaDst_onesMlt K]

theorem dirichletThmDag_setIntegral {n K : ℕ} [NeZero n] (m : MltK (Fin n) K)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    ∫ p in A, MvPolynomial.eval p (multinomialVec m).1.1 ∂uniformSimplexMeasure n =
      (uniformDst (MltK (Fin n) K)).weights m *
        (dirichletDst n (fullMltAdd onesFullMlt m.1)).real A := by
  rw [uniformSimplexMeasure_eq_dirichletDst_ones, dirichletFig_left_setIntegral,
    show polyaDst K onesFullMlt.1 onesFullMlt.2 = uniformDst (MltK (Fin n) K) from
      polyaDst_onesMlt K]

theorem dirichletThmDag_withDensity {n K : ℕ} [NeZero n] (m : MltK (Fin n) K) :
    (uniformSimplexMeasure n).withDensity
        (fun p ↦ ENNReal.ofReal (MvPolynomial.eval p (multinomialVec m).1.1)) =
      ENNReal.ofReal ((uniformDst (MltK (Fin n) K)).weights m) •
        dirichletDst n (fullMltAdd onesFullMlt m.1) := by
  rw [uniformSimplexMeasure_eq_dirichletDst_ones, dirichletDst_withDensity_multinomialVec,
    show polyaDst K onesFullMlt.1 onesFullMlt.2 = uniformDst (MltK (Fin n) K) from
      polyaDst_onesMlt K]

theorem dirichletThmDag_fst_marginal (n : ℕ) [NeZero n] (K : ℕ) :
    uniformSimplexMeasure n = Finset.univ.sum fun m : MltK (Fin n) K ↦
      ENNReal.ofReal ((uniformDst (MltK (Fin n) K)).weights m) •
        dirichletDst n (fullMltAdd onesFullMlt m.1) := by
  classical
  refine Measure.ext fun A hA ↦ ?_
  rw [← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype]
  simp_rw [fun m : MltK (Fin n) K ↦
    show (ENNReal.ofReal ((uniformDst (MltK (Fin n) K)).weights m) •
        dirichletDst n (fullMltAdd onesFullMlt m.1)) A =
      ∫⁻ p in A, ENNReal.ofReal (MvPolynomial.eval p (multinomialVec m).1.1)
        ∂uniformSimplexMeasure n by rw [← dirichletThmDag_withDensity m, withDensity_apply _ hA]]
  rw [← lintegral_finsetSum _ fun m _ ↦ measurable_ofReal_eval_multinomialVec m]
  refine (Eq.trans (lintegral_congr_ae ?_) (setLIntegral_one _)).symm
  rw [uniformSimplexMeasure_eq_dirichletDst_ones]
  filter_upwards [ae_restrict_of_ae (ae_openSimplex_dirichletDst n onesFullMlt)] with p ⟨hp0, hp1⟩
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ by
      rw [eval_multinomialVec]
      exact mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hp0 i).le _)),
    sum_multinomialVec_eval_eq_one n K hp1, ENNReal.ofReal_one]

/-- Pushforward of `uf_{M[K](Fin n)}` along `Dir(1 + -)` equals `uf_{D(Fin n)}` in `Measure.bind`
form (`Theorem 1` item 3). -/
theorem dirichletThmDag_fst_marginal_bind (n : ℕ) [NeZero n] (K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)] [DiscreteMeasurableSpace (MltK (Fin n) K)] :
    (dstMeasure (uniformDst (MltK (Fin n) K))).bind
        (fun m ↦ dirichletDst n (fullMltAdd onesFullMlt m.1)) =
      uniformSimplexMeasure n := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.bind_apply hA Measurable.of_discrete.aemeasurable, dstMeasure_def,
    ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype, dirichletThmDag_fst_marginal n K,
    ← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply, smul_eq_mul]

theorem dirichletThmDag_snd_marginal (n : ℕ) [NeZero n] (K : ℕ)
    [MeasurableSpace (MltK (Fin n) K)] [DiscreteMeasurableSpace (MltK (Fin n) K)] :
    (uniformSimplexMeasure n).bind (multinomialDstMeasure n K) =
      dstMeasure (uniformDst (MltK (Fin n) K)) := by
  classical
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.bind_apply hB (measurable_multinomialDstMeasure n K).aemeasurable, dstMeasure_apply]
  have hae : (fun p : EuclideanSpace ℝ (Fin n) ↦ multinomialDstMeasure n K p B)
      =ᵐ[uniformSimplexMeasure n] fun p ↦ ∑ m : MltK (Fin n) K,
        B.indicator (fun ψ ↦ ENNReal.ofReal (MvPolynomial.eval p (multinomialVec ψ).1.1)) m := by
    rw [uniformSimplexMeasure_eq_dirichletDst_ones]
    filter_upwards [ae_openSimplex_dirichletDst n onesFullMlt] with p ⟨hp0, hp1⟩
    exact multinomialDstMeasure_of_mem n K ⟨fun i ↦ (hp0 i).le, hp1⟩ B
  rw [lintegral_congr_ae hae, lintegral_finsetSum _ fun m _ ↦ by
    by_cases hmB : m ∈ B
    · simp only [Set.indicator_of_mem hmB]; exact measurable_ofReal_eval_multinomialVec m
    · simp [hmB]]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hmB : m ∈ B
  · simp only [Set.indicator_of_mem hmB]
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      dirichletThmDag_withDensity m, smul_apply, smul_eq_mul, measure_univ, mul_one]
  · simp [Set.indicator_of_notMem hmB]

theorem continuousBind_uniformSimplexDensity_multinomialDst (n : ℕ) [NeZero n] (K : ℕ) :
    continuousBind (dirichletDensity n onesFullMlt) (fun ω ↦ (multinomialDst K ω).toSignedDist)
        (integrable_multinomialDst_mul_dirichletDensity n K onesFullMlt)
        (simplexIntegral_dirichletDensity n onesFullMlt) =
      (uniformDst (MltK (Fin n) K)).toSignedDist := by
  rw [dirichletThmPol,
    show polyaDst K onesFullMlt.1 onesFullMlt.2 = uniformDst (MltK (Fin n) K) from
      polyaDst_onesMlt K]

/-! ### `DirichletThm` item `DirichletThmFlrn`: sampling from Dirichlet is `flrn` -/

attribute [-instance] Nat.decidableForallFin in
theorem integrable_sampleChannel_mul_dirichletDensity (n : ℕ) [NeZero n] (υ : FullMlt (Fin n))
    (j : Fin n) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) ↦
      (if hp : (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 then
        ((stdSimplexHomeomorphSimplex (Fin n)).symm ⟨p, hp⟩).toSignedDist j
      else 0) * dirichletDensity n υ p) (simplexRefMeasure (Fin n)) :=
  integrable_stdSimplexChannel_mul_dirichletDensity υ id j
    ((continuous_apply j).comp (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous)

private lemma prod_coord_mul_dirichletDensity {n : ℕ} [NeZero n] (υ : FullMlt (Fin n))
    (j : Fin n) (r : Fin n → ℝ) :
    r j * dirichletDensity n υ r = ((υ.1 j : ℝ) / (mltSize υ.1 : ℝ)) *
      dirichletDensity n (fullMltAdd υ (Finsupp.single j 1)) r := by
  let m : MltK (Fin n) 1 := ⟨Finsupp.single j 1, mltSize_single j 1⟩
  have hev : MvPolynomial.eval r (multinomialVec m).1.1 = r j := by
    rw [eval_multinomialVec, mltCoeff_def, mltSize_single, mltFact_single, Nat.factorial_one,
      Nat.div_one, Nat.cast_one, one_mul, Finset.prod_eq_single j
        (fun i _ hi ↦ by simp [m, Finsupp.single_eq_of_ne hi]) (by simp)]
    simp [m]
  have hwt : (polyaDst 1 υ.1 υ.2).weights m = (υ.1 j : ℝ) / (mltSize υ.1 : ℝ) := by
    have hL : 1 ≤ mltSize υ.1 := one_le_mltSize_fullMlt υ
    rw [polyaDst_weights_apply, mltMultichoose_def, Finset.prod_eq_single j
      (fun i _ hi ↦ by simp [m, Finsupp.single_eq_of_ne hi]) (by simp)]
    simp [m, Nat.choose_one_right]
  rw [← hev, ← hwt, eval_multinomialVec_mul_dirichletDensity]

theorem integral_coord_dirichletDst (n : ℕ) [NeZero n] (υ : FullMlt (Fin n)) (j : Fin n) :
    ∫ p : EuclideanSpace ℝ (Fin n), p j ∂dirichletDst n υ =
      (flrn υ.1 (fullMlt_ne_zero υ)).weights j := by
  rw [integral_dirichletDst_eq_simplexIntegral (g := fun r : Fin n → ℝ ↦ r j),
    show (fun r : Fin n → ℝ ↦ r j * dirichletDensity n υ r) =
      fun r ↦ ((υ.1 j : ℝ) / (mltSize υ.1 : ℝ)) *
        dirichletDensity n (fullMltAdd υ (Finsupp.single j 1)) r from
      funext fun r ↦ prod_coord_mul_dirichletDensity υ j r,
    simplexIntegral_def, integral_const_mul, ← simplexIntegral_def,
    simplexIntegral_dirichletDensity, mul_one, flrn_weights_apply]

/-- Theorem `DirichletThm` item `DirichletThmFlrn`: sampling from `Dir(υ)` gives `flrn(υ)`. -/
theorem dirichletThmFlrn (n : ℕ) [NeZero n] (υ : FullMlt (Fin n)) :
    continuousBind (dirichletDensity n υ) (fun ω ↦ ω.toSignedDist)
        (integrable_sampleChannel_mul_dirichletDensity n υ)
        (simplexIntegral_dirichletDensity n υ) = (flrn υ.1 (fullMlt_ne_zero υ)).toSignedDist := by
  ext j
  rw [continuousBind_apply_of_continuous _ _ (g := fun i r ↦ r i)
    (fun i ω ↦ by simp [toSignedDist_apply, stdSimplexToEuclidean_apply]),
    ← integral_dirichletDst_eq_simplexIntegral, integral_coord_dirichletDst, toSignedDist_apply]

theorem dirichletThmFlrn_sampleChannel (n : ℕ) [NeZero n] (υ : FullMlt (Fin n)) :
    continuousBind (dirichletDensity n υ) (fun ω ↦ (sampleChannel ω).toSignedDist)
        (fun j ↦ by simpa [sampleChannel_apply] using
          integrable_sampleChannel_mul_dirichletDensity n υ j)
        (simplexIntegral_dirichletDensity n υ) = (flrn υ.1 (fullMlt_ne_zero υ)).toSignedDist := by
  simpa [sampleChannel_apply] using dirichletThmFlrn n υ

end Papers.arxiv_2312_12453
