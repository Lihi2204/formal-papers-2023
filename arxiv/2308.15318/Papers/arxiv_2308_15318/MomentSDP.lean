module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, Giovanni Fantuzzi,
   "Data-driven Discovery of Invariant Measures", arXiv:2308.15318,
   https://arxiv.org/abs/2308.15318, DOI: https://doi.org/10.1098/rspa.2023.0627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Moment Formulation and Semidefinite Programming Relaxations for Invariant Measures

This module formalizes Section 2.2 (and the extended relaxation of Section 3) of Bramburger and
Fantuzzi (`arXiv:2308.15318v2`), reducing the search for invariant Borel probability measures of a
discrete-time polynomial dynamical system on a compact basic semialgebraic domain to an
infinite-dimensional moment linear program (`MeasureLP`) and a hierarchy of finite-dimensional
semidefinite programming relaxations (`MeasureSDP` and `MeasureSDPExtended`):

1. **Polynomial dynamics and Archimedean basic semialgebraic domains**: `PolyMapData`,
   `PolyMapData.evalMap`, `PolyMapData.pullbackPoly` with degree bound `d * p.totalDegree`,
   `SemialgebraicArchimedeanData`, `SemialgebraicArchimedeanData.domain`, compactness
   `SemialgebraicArchimedeanData.isCompact_domain` via Putinar–Wörmann Archimedeanness, and the
   extended generator family `SemialgebraicArchimedeanData.sigmaExt` with `σ₀ = 1`.
2. **Moment characterization of invariant probability measures**: `measureMoment`,
   `rieszFunctional`, `MomentInvarianceSystem`, and `isInvariant_iff_momentInvarianceSystem`,
   proved via the Stone–Weierstrass density of multivariate polynomials on compact subsets of `ℝⁿ`.
3. **Infinite-dimensional moment LP and finite-order SDP relaxations**: `MeasureLPFeasible`,
   `IsMeasureLPOptimal`, `truncatedRieszFunctional`, `invarianceMatrix` (`A_k`),
   `extendedInvarianceMatrix` (`A_{kℓ}`), `localizingMomentMatrix` (`M(σ_j y)`),
   `MeasureSDPFeasible`, `MeasureSDPStrictlyFeasible`, `IsMeasureSDPOptimal`,
   `MeasureSDPExtendedFeasible`, `MeasureSDPExtendedStrictlyFeasible`,
   `IsMeasureSDPExtendedOptimal`, and `MeasureLPFeasible.truncation_feasible`.
4. **Approximate invariant measure recovery**: `measureRieszFunctional`, `recoveredDensityPoly`
   (`ρ_k`), `recoveredSignedMeasure` (`μ_k`), unit-mass normalization
   `integral_recoveredDensityPoly_eq_one` and `recoveredSignedMeasure_domain_eq_one`, and weak-star
   convergence `tendsto_integral_recoveredDensityPoly`.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Filter MeasureTheory MvPolynomial Optimization.SumOfSquares Set Topology
open scoped BoundedContinuousFunction Matrix

namespace Papers.arxiv_2308_15318

/-! ### Polynomial dynamics and Archimedean basic semialgebraic domains -/

section DomainAndDynamics

/-- A multivariate polynomial map `f : ℝⁿ → ℝⁿ` of componentwise total degree at most `d ≥ 1`. -/
structure PolyMapData (n d : ℕ) where
  /-- Coordinate polynomials `(f₁, …, fₙ)` defining the map. -/
  comps : Fin n → MvPolynomial (Fin n) ℝ
  /-- Componentwise total-degree bound `deg(fᵢ) ≤ d`. -/
  deg_le : ∀ i, (comps i).totalDegree ≤ d
  /-- Positivity `1 ≤ d` of the degree bound. -/
  d_pos : 1 ≤ d

attribute [nolint defsWithUnderscore] PolyMapData.comps

/-- Pointwise evaluation map `x ↦ (f₁(x), …, fₙ(x))` induced by `F : PolyMapData n d`. -/
@[nolint defsWithUnderscore]
def PolyMapData.evalMap {n d : ℕ} (F : PolyMapData n d) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ eval x (F.comps i)

/-- Explicit definitional formula for `PolyMapData.evalMap`. -/
theorem PolyMapData.evalMap_def {n d : ℕ} (F : PolyMapData n d) :
    F.evalMap = fun x i ↦ eval x (F.comps i) :=
  by rfl

/-- Coordinate evaluation of `PolyMapData.evalMap`. -/
@[simp, grind =] lemma PolyMapData.evalMap_apply {n d : ℕ} (F : PolyMapData n d)
    (x : Fin n → ℝ) (i : Fin n) : F.evalMap x i = eval x (F.comps i) := by
  unfold PolyMapData.evalMap
  rfl

/-- The evaluation map of a polynomial map data is continuous on `Fin n → ℝ`. -/
theorem PolyMapData.continuous_evalMap {n d : ℕ} (F : PolyMapData n d) :
    Continuous F.evalMap :=
  continuous_pi fun i ↦ MvPolynomial.continuous_eval (F.comps i)

/-- The evaluation map of a polynomial map data is Borel measurable on `Fin n → ℝ`. -/
theorem PolyMapData.measurable_evalMap {n d : ℕ} (F : PolyMapData n d) :
    Measurable F.evalMap :=
  F.continuous_evalMap.measurable

/-- Algebraic Koopman pullback `p ↦ p ∘ f` on `MvPolynomial (Fin n) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def PolyMapData.pullbackPoly {n d : ℕ} (F : PolyMapData n d)
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  bind₁ F.comps p

/-- Explicit definitional formula for `PolyMapData.pullbackPoly`. -/
theorem PolyMapData.pullbackPoly_def {n d : ℕ} (F : PolyMapData n d)
    (p : MvPolynomial (Fin n) ℝ) : F.pullbackPoly p = bind₁ F.comps p :=
  by rfl

/-- Evaluating `F.pullbackPoly p` at `x` equals evaluating `p` at `F.evalMap x`. -/
theorem PolyMapData.eval_pullbackPoly {n d : ℕ} (F : PolyMapData n d)
    (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    eval x (F.pullbackPoly p) = eval (F.evalMap x) p := by
  rw [PolyMapData.pullbackPoly_def F, ← aeval_eq_eval, aeval_bind₁, aeval_eq_eval]
  rfl

private lemma totalDegree_finset_sum_le {ι σ : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n :=
  totalDegree_finsetSum_le hf

/-- Pullback along a degree-`≤ d` polynomial map multiplies total degree by at most `d`. -/
theorem PolyMapData.totalDegree_pullbackPoly_le {n d : ℕ} (F : PolyMapData n d)
    (p : MvPolynomial (Fin n) ℝ) :
    (F.pullbackPoly p).totalDegree ≤ d * p.totalDegree := by
  rw [pullbackPoly_def]
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finset_sum_le p.support _ fun s hs ↦ ?_
  rw [bind₁_monomial]
  have hsdeg : s.degree ≤ p.totalDegree := le_totalDegree hs
  calc (C (p.coeff s) * ∏ i ∈ s.support, F.comps i ^ s i).totalDegree
      ≤ (C (p.coeff s) : MvPolynomial (Fin n) ℝ).totalDegree +
          (∏ i ∈ s.support, F.comps i ^ s i).totalDegree := totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ s.support, (F.comps i ^ s i).totalDegree := by
        rw [totalDegree_C]
        exact Nat.add_le_add_left (totalDegree_finsetProd _ _) 0
    _ ≤ ∑ i ∈ s.support, s i * (F.comps i).totalDegree := by
        rw [zero_add]
        exact Finset.sum_le_sum fun i _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * d :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (F.deg_le i)
    _ = (∑ i ∈ s.support, s i) * d := (Finset.sum_mul _ _ _).symm
    _ = s.degree * d := rfl
    _ = d * s.degree := Nat.mul_comm _ _
    _ ≤ d * p.totalDegree := Nat.mul_le_mul_left d hsdeg

/-- Basic closed semialgebraic domain `{x ∈ ℝⁿ | ∀ j, 0 ≤ σⱼ(x)}` with degree-`≤ d` generators
`σ₁, …, σ_J` and an explicit Archimedean certificate `R² - ∑ i, Xᵢ² ∈ QM(σ₁, …, σ_J)`. -/
structure SemialgebraicArchimedeanData (n d J : ℕ) where
  /-- Defining polynomials `σ₁, …, σ_J` of the basic semialgebraic set. -/
  sigma : Fin J → MvPolynomial (Fin n) ℝ
  /-- Degree bound `deg(σⱼ) ≤ d` for each defining polynomial. -/
  deg_le : ∀ j, (sigma j).totalDegree ≤ d
  /-- Natural radius `R` witnessing boundedness of `∑ i, Xᵢ²` in the quadratic module. -/
  R : ℕ
  /-- Archimedean quadratic-module certificate `R² - ∑ i, Xᵢ² ∈ QM(σ₁, …, σ_J)`. -/
  archimedean_mem :
    ((R : MvPolynomial (Fin n) ℝ) ^ 2 - ∑ i : Fin n, X i ^ 2) ∈
      AddSubmonoid.quadraticModuleClosure (Set.range sigma)

attribute [nolint defsWithUnderscore]
  SemialgebraicArchimedeanData.sigma SemialgebraicArchimedeanData.R

/-- Basic closed semialgebraic domain `{x ∈ ℝⁿ | ∀ j, 0 ≤ σⱼ(x)}` cut out by `S`. -/
@[nolint defsWithUnderscore]
def SemialgebraicArchimedeanData.domain {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) : Set (Fin n → ℝ) :=
  basicClosedSet (Set.range S.sigma)

/-- Explicit definitional formula for `SemialgebraicArchimedeanData.domain`. -/
theorem SemialgebraicArchimedeanData.domain_def {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) :
    S.domain = basicClosedSet (Set.range S.sigma) :=
  by rfl

/-- Membership characterization for `SemialgebraicArchimedeanData.domain`. -/
@[simp, grind =] lemma SemialgebraicArchimedeanData.mem_domain_iff {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (x : Fin n → ℝ) :
    x ∈ S.domain ↔ ∀ j : Fin J, 0 ≤ eval x (S.sigma j) := by
  simp [domain_def]

/-- The basic semialgebraic domain of an Archimedean datum `S` is compact in `Fin n → ℝ`. -/
theorem SemialgebraicArchimedeanData.isCompact_domain {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) : IsCompact S.domain := by
  have harch :
      (AddSubmonoid.quadraticModuleClosure (Set.range S.sigma)).IsArchimedeanQuadraticModule :=
    AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq.mpr
      ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _,
        ⟨S.R ^ 2, by simpa only [Nat.cast_pow] using S.archimedean_mem⟩⟩
  simpa only [domain_def, basicClosedSet_quadraticModuleClosure] using
    harch.isCompact_basicClosedSet

/-- The basic semialgebraic domain of `S` is closed in `Fin n → ℝ`. -/
theorem SemialgebraicArchimedeanData.isClosed_domain {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) : IsClosed S.domain :=
  S.isCompact_domain.isClosed

/-- The basic semialgebraic domain of `S` is Borel measurable in `Fin n → ℝ`. -/
theorem SemialgebraicArchimedeanData.measurableSet_domain {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) : MeasurableSet S.domain :=
  S.isClosed_domain.measurableSet

/-- Extended generator family `(σ₀, σ₁, …, σ_J)` with `σ₀ = 1` and `σ_{j+1} = S.sigma j`. -/
@[nolint defsWithUnderscore]
noncomputable def SemialgebraicArchimedeanData.sigmaExt {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) : Fin (J + 1) → MvPolynomial (Fin n) ℝ :=
  Fin.cases 1 S.sigma

/-- Explicit definitional formula for `SemialgebraicArchimedeanData.sigmaExt`. -/
theorem SemialgebraicArchimedeanData.sigmaExt_def {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) :
    S.sigmaExt = Fin.cases 1 S.sigma := by
  unfold SemialgebraicArchimedeanData.sigmaExt
  rfl

/-- The `0`-th extended generator `σ₀` equals `1`. -/
@[simp] theorem SemialgebraicArchimedeanData.sigmaExt_zero {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) : S.sigmaExt 0 = 1 := by
  unfold SemialgebraicArchimedeanData.sigmaExt
  rfl

/-- The `(j + 1)`-th extended generator equals `S.sigma j`. -/
@[simp] theorem SemialgebraicArchimedeanData.sigmaExt_succ {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (j : Fin J) :
    S.sigmaExt j.succ = S.sigma j := by
  unfold SemialgebraicArchimedeanData.sigmaExt
  rfl

/-- Every extended generator `σⱼ` has total degree at most `d`. -/
theorem SemialgebraicArchimedeanData.totalDegree_sigmaExt_le {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (j : Fin (J + 1)) :
    (S.sigmaExt j).totalDegree ≤ d := by
  cases j using Fin.cases with
  | zero => simp
  | succ i =>
    rw [S.sigmaExt_succ]
    exact S.deg_le i

end DomainAndDynamics

/-! ### Moment sequence and moment-based characterization of invariance -/

section MomentInvariance

/-- The `α`-th monomial moment `y_α = ∫ x, ∏ i, x i ^ α i ∂μ` of a measure `μ` on `ℝⁿ`. -/
@[nolint defsWithUnderscore]
noncomputable def measureMoment {n : ℕ} (μ : Measure (Fin n → ℝ)) (α : Fin n →₀ ℕ) : ℝ :=
  ∫ x, ∏ i, x i ^ α i ∂μ

/-- Explicit definitional formula for `measureMoment`. -/
theorem measureMoment_def {n : ℕ} (μ : Measure (Fin n → ℝ)) (α : Fin n →₀ ℕ) :
    measureMoment μ α = ∫ x, ∏ i, x i ^ α i ∂μ := by
  unfold measureMoment
  rfl

/-- The `α`-th moment equals the integral of the monomial `monomial α 1`. -/
theorem measureMoment_eq_integral_monomial {n : ℕ} (μ : Measure (Fin n → ℝ)) (α : Fin n →₀ ℕ) :
    measureMoment μ α = ∫ x, eval x (monomial α (1 : ℝ)) ∂μ := by
  rw [measureMoment_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]

/-- Riesz linear functional `MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` sending `monomial α 1 ↦ y α`. -/
@[nolint defsWithUnderscore]
noncomputable def rieszFunctional {n : ℕ} (y : (Fin n →₀ ℕ) → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ y).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ : MvPolynomial (Fin n) ℝ ≃ₗ[ℝ] _).toLinearMap

/-- Explicit definitional formula for `rieszFunctional`. -/
theorem rieszFunctional_def {n : ℕ} (y : (Fin n →₀ ℕ) → ℝ) :
    rieszFunctional y =
      (Finsupp.linearCombination ℝ y).comp
        (AddMonoidAlgebra.coeffLinearEquiv ℝ : MvPolynomial (Fin n) ℝ ≃ₗ[ℝ] _).toLinearMap := by
  unfold rieszFunctional
  rfl

/-- Evaluation of `rieszFunctional y` on a monomial `monomial α c`. -/
@[simp] theorem rieszFunctional_monomial {n : ℕ} (y : (Fin n →₀ ℕ) → ℝ)
    (α : Fin n →₀ ℕ) (c : ℝ) :
    rieszFunctional y (monomial α c) = c * y α := by
  rw [rieszFunctional_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← single_eq_monomial]
  change Finsupp.linearCombination ℝ y (Finsupp.single α c) = c * y α
  rw [Finsupp.linearCombination_single, smul_eq_mul]

private lemma integrable_eval_of_isCompact {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x ↦ eval x p) μ := by
  obtain ⟨M, hM⟩ := (hX.image (MvPolynomial.continuous_eval p)).isBounded.exists_pos_norm_le
  refine Integrable.of_bound (MvPolynomial.continuous_eval p).aestronglyMeasurable M ?_
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hμX
  exact fun hxX ↦ hx (hM.2 (eval x p) ⟨x, hxX, rfl⟩)

private lemma rieszFunctional_measureMoment_eq_integral {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] (hμX : μ Xᶜ = 0)
    (p : MvPolynomial (Fin n) ℝ) :
    rieszFunctional (measureMoment μ) p = ∫ x, eval x p ∂μ := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum]
  have hint : ∀ s ∈ p.support, Integrable (fun x ↦ eval x (monomial s (p.coeff s))) μ :=
    fun s _ ↦ integrable_eval_of_isCompact hX hμX _
  have hsum : ∫ x, eval x (∑ s ∈ p.support, monomial s (p.coeff s)) ∂μ =
      ∑ s ∈ p.support, ∫ x, eval x (monomial s (p.coeff s)) ∂μ := by
    simp_rw [map_sum]
    exact integral_finsetSum p.support hint
  rw [hsum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [rieszFunctional_monomial, measureMoment_eq_integral_monomial]
  have hcmul : (fun x ↦ eval x (monomial s (p.coeff s))) =
      fun x ↦ p.coeff s * eval x (monomial s (1 : ℝ)) := by
    ext x
    simp [eval_monomial]
  rw [hcmul, integral_const_mul]

/-- Infinite-dimensional linear moment invariance and probability normalization equations
`𝒜 y = 0` and `y₀ = 1`. -/
@[nolint defsWithUnderscore]
def MomentInvarianceSystem {n d : ℕ} (F : PolyMapData n d) (y : (Fin n →₀ ℕ) → ℝ) : Prop :=
  y 0 = 1 ∧ ∀ α : Fin n →₀ ℕ,
    rieszFunctional y (F.pullbackPoly (monomial α 1) - monomial α 1) = 0

/-- Explicit definitional formula for `MomentInvarianceSystem`. -/
theorem momentInvarianceSystem_def {n d : ℕ} (F : PolyMapData n d) (y : (Fin n →₀ ℕ) → ℝ) :
    MomentInvarianceSystem F y =
      (y 0 = 1 ∧ ∀ α : Fin n →₀ ℕ,
        rieszFunctional y (F.pullbackPoly (monomial α 1) - monomial α 1) = 0) :=
  by rfl

/-- Characterization of `MomentInvarianceSystem`. -/
@[simp, grind =] theorem momentInvarianceSystem_iff {n d : ℕ} {F : PolyMapData n d}
    {y : (Fin n →₀ ℕ) → ℝ} :
    MomentInvarianceSystem F y ↔
      y 0 = 1 ∧ ∀ α : Fin n →₀ ℕ,
        rieszFunctional y (F.pullbackPoly (monomial α 1) - monomial α 1) = 0 :=
  Iff.rfl

private lemma exists_mvPolynomial_eval_sub_abs_lt {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) (g : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : X, |eval x.1 p - g x| < ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(X, ℝ) :=
    { toFun := fun p ↦ ⟨fun x : X ↦ eval x.1 p,
        (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
      map_one' := by ext; simp
      map_mul' := fun p q ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun p q ↦ by ext; simp
      commutes' := fun r ↦ by ext; simp }
  have hsep : φ.range.SeparatesPoints := by
    intro x y hxy
    have hne : (x : Fin n → ℝ) ≠ y := Subtype.coe_ne_coe.mpr hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨φ (MvPolynomial.X i), ?_, ?_⟩
    · exact ⟨φ (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩
    · simpa [φ] using hi
  have hcl : φ.range.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints φ.range hsep
  have hg : g ∈ closure (φ.range : Set C(X, ℝ)) := by
    change g ∈ φ.range.topologicalClosure
    rw [hcl]
    trivial
  obtain ⟨f, ⟨p, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp hg ε hε
  refine ⟨p, fun x ↦ ?_⟩
  have hdist : dist (g x) (φ p x) ≤ dist g (φ p) := ContinuousMap.dist_apply_le_dist x
  rw [Real.dist_eq, abs_sub_comm] at hdist
  exact lt_of_le_of_lt hdist (by simpa [dist_comm] using hf)

/-- **Moment Characterization of Invariant Probability Measures**: for a polynomial map `F`
preserving a compact set `X ⊆ ℝⁿ` and a Borel probability measure `μ` supported on `X`, `μ` is
`F`-invariant if and only if its moment sequence satisfies `MomentInvarianceSystem F`. -/
theorem isInvariant_iff_momentInvarianceSystem {n d : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {F : PolyMapData n d} (hFX : MapsTo F.evalMap X X)
    {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] (hμX : μ Xᶜ = 0) :
    MeasurePreserving F.evalMap μ μ ↔ MomentInvarianceSystem F (measureMoment μ) := by
  refine ⟨fun hmp ↦ ⟨?_, fun α ↦ ?_⟩, fun hsys ↦ ⟨F.measurable_evalMap, ?_⟩⟩
  · simp [measureMoment_def]
  · rw [rieszFunctional_measureMoment_eq_integral hX hμX]
    have hsub : (fun x ↦ eval x (F.pullbackPoly (monomial α 1) - monomial α 1)) =
        fun x ↦ eval (F.evalMap x) (monomial α 1) - eval x (monomial α 1) := by
      ext x
      rw [map_sub, F.eval_pullbackPoly]
    rw [hsub, integral_sub]
    · have hcomp : ∫ x, eval (F.evalMap x) (monomial α 1) ∂μ =
          ∫ x, eval x (monomial α 1) ∂μ := by
        rw [← integral_map F.measurable_evalMap.aemeasurable
          (MvPolynomial.continuous_eval (monomial α 1)).aestronglyMeasurable, hmp.map_eq]
      rw [hcomp, sub_self]
    · have hint : Integrable (fun x ↦ eval x (monomial α 1)) (Measure.map F.evalMap μ) := by
        rw [hmp.map_eq]
        exact integrable_eval_of_isCompact hX hμX (monomial α 1)
      exact (integrable_map_measure
        (MvPolynomial.continuous_eval (monomial α 1)).aestronglyMeasurable
        F.measurable_evalMap.aemeasurable).mp hint
    · exact integrable_eval_of_isCompact hX hμX (monomial α 1)
  · set ν : Measure (Fin n → ℝ) := Measure.map F.evalMap μ
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff F.measurable_evalMap.aemeasurable).mpr inferInstance
    have hνX : ν Xᶜ = 0 := by
      rw [Measure.map_apply F.measurable_evalMap hX.isClosed.measurableSet.compl]
      exact measure_mono_null (fun x hx ↦ fun hmem ↦ hx (hFX hmem)) hμX
    have hpoly : ∀ p : MvPolynomial (Fin n) ℝ, ∫ x, eval x p ∂ν = ∫ x, eval x p ∂μ := by
      intro p
      rw [integral_map F.measurable_evalMap.aemeasurable
        (MvPolynomial.continuous_eval p).aestronglyMeasurable]
      have hdiff : rieszFunctional (measureMoment μ) (F.pullbackPoly p - p) = 0 := by
        have hlin : F.pullbackPoly p - p =
            ∑ s ∈ p.support, p.coeff s • (F.pullbackPoly (monomial s 1) - monomial s 1) := by
          conv_lhs =>
            rw [F.pullbackPoly_def]
            arg 1
            arg 2
            rw [p.as_sum]
          conv_lhs =>
            arg 2
            rw [p.as_sum]
          rw [map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hmon : monomial s (p.coeff s) = p.coeff s • monomial s (1 : ℝ) := by
            rw [smul_eq_C_mul, C_mul_monomial, mul_one]
          rw [hmon, map_smul, F.pullbackPoly_def, smul_sub]
        rw [hlin, map_sum]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [map_smul, smul_eq_mul, hsys.2 s, mul_zero]
      rw [rieszFunctional_measureMoment_eq_integral hX hμX,
        show (fun x ↦ eval x (F.pullbackPoly p - p)) =
          fun x ↦ eval (F.evalMap x) p - eval x p from
            funext fun x ↦ by rw [map_sub, F.eval_pullbackPoly],
        integral_sub] at hdiff
      · exact sub_eq_zero.mp hdiff
      · have hint : Integrable (fun x ↦ eval x p) (Measure.map F.evalMap μ) :=
          integrable_eval_of_isCompact hX hνX p
        exact (integrable_map_measure (MvPolynomial.continuous_eval p).aestronglyMeasurable
          F.measurable_evalMap.aemeasurable).mp hint
      · exact integrable_eval_of_isCompact hX hμX p
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    let g : C(X, ℝ) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨p, hp⟩ := exists_mvPolynomial_eval_sub_abs_lt hX g (half_pos hε)
    have hp_ae_ν : ∀ᵐ x ∂ν, ‖eval x p - f x‖ ≤ ε / 2 := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hνX
      exact fun hmem ↦ hx (by rw [Real.norm_eq_abs]; exact (hp ⟨x, hmem⟩).le)
    have hp_ae_μ : ∀ᵐ x ∂μ, ‖eval x p - f x‖ ≤ ε / 2 := by
      rw [ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hμX
      exact fun hmem ↦ hx (by rw [Real.norm_eq_abs]; exact (hp ⟨x, hmem⟩).le)
    have h1 : ‖∫ x, eval x p ∂ν - ∫ x, f x ∂ν‖ ≤ ε / 2 := by
      rw [← integral_sub (integrable_eval_of_isCompact hX hνX p) (f.integrable ν)]
      calc ‖∫ x, (eval x p - f x) ∂ν‖
          ≤ ∫ x, ‖eval x p - f x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _, (ε / 2) ∂ν :=
            integral_mono_ae ((integrable_eval_of_isCompact hX hνX p).sub (f.integrable ν)).norm
              (integrable_const _) hp_ae_ν
        _ = ε / 2 := by simp
    have h2 : ‖∫ x, eval x p ∂μ - ∫ x, f x ∂μ‖ ≤ ε / 2 := by
      rw [← integral_sub (integrable_eval_of_isCompact hX hμX p) (f.integrable μ)]
      calc ‖∫ x, (eval x p - f x) ∂μ‖
          ≤ ∫ x, ‖eval x p - f x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, (ε / 2) ∂μ :=
            integral_mono_ae ((integrable_eval_of_isCompact hX hμX p).sub (f.integrable μ)).norm
              (integrable_const _) hp_ae_μ
        _ = ε / 2 := by simp
    rw [Real.dist_eq]
    calc |∫ x, f x ∂ν - ∫ x, f x ∂μ|
        = ‖(∫ x, eval x p ∂μ - ∫ x, f x ∂μ) - (∫ x, eval x p ∂ν - ∫ x, f x ∂ν)‖ := by
          rw [Real.norm_eq_abs, hpoly p]; ring_nf
      _ ≤ ‖∫ x, eval x p ∂μ - ∫ x, f x ∂μ‖ + ‖∫ x, eval x p ∂ν - ∫ x, f x ∂ν‖ :=
          norm_sub_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h2 h1
      _ = ε := add_halves ε

end MomentInvariance

/-! ### Infinite-dimensional `MeasureLP` and finite-order `MeasureSDP` relaxations -/

section MeasureLPAndSDP

/-- Feasibility of a Borel measure `μ` on `ℝⁿ` for the infinite-dimensional invariant-measure
linear program `MeasureLP` on `X` under polynomial map `F`. -/
@[nolint defsWithUnderscore]
def MeasureLPFeasible {n d : ℕ} (X : Set (Fin n → ℝ)) (F : PolyMapData n d)
    (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ MeasurePreserving F.evalMap μ μ

/-- Explicit definitional formula for `MeasureLPFeasible`. -/
theorem measureLPFeasible_def {n d : ℕ} (X : Set (Fin n → ℝ)) (F : PolyMapData n d)
    (μ : Measure (Fin n → ℝ)) :
    MeasureLPFeasible X F μ =
      (IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ MeasurePreserving F.evalMap μ μ) :=
  by rfl

/-- Characterization of `MeasureLPFeasible`. -/
@[simp, grind =] theorem measureLPFeasible_iff {n d : ℕ} {X : Set (Fin n → ℝ)}
    {F : PolyMapData n d} {μ : Measure (Fin n → ℝ)} :
    MeasureLPFeasible X F μ ↔
      IsProbabilityMeasure μ ∧ μ Xᶜ = 0 ∧ MeasurePreserving F.evalMap μ μ :=
  Iff.rfl

/-- Optimality of `μ` for `MeasureLP` with moment objective `cost`. -/
@[nolint defsWithUnderscore]
def IsMeasureLPOptimal {n d : ℕ} (X : Set (Fin n → ℝ)) (F : PolyMapData n d)
    (cost : ((Fin n →₀ ℕ) → ℝ) → ℝ) (μ : Measure (Fin n → ℝ)) : Prop :=
  MeasureLPFeasible X F μ ∧
    ∀ ν, MeasureLPFeasible X F ν → cost (measureMoment μ) ≤ cost (measureMoment ν)

/-- Explicit definitional formula for `IsMeasureLPOptimal`. -/
theorem isMeasureLPOptimal_def {n d : ℕ} (X : Set (Fin n → ℝ)) (F : PolyMapData n d)
    (cost : ((Fin n →₀ ℕ) → ℝ) → ℝ) (μ : Measure (Fin n → ℝ)) :
    IsMeasureLPOptimal X F cost μ =
      (MeasureLPFeasible X F μ ∧
        ∀ ν, MeasureLPFeasible X F ν → cost (measureMoment μ) ≤ cost (measureMoment ν)) :=
  by rfl

/-- Characterization of `IsMeasureLPOptimal`. -/
@[simp, grind =] theorem isMeasureLPOptimal_iff {n d : ℕ} {X : Set (Fin n → ℝ)}
    {F : PolyMapData n d} {cost : ((Fin n →₀ ℕ) → ℝ) → ℝ} {μ : Measure (Fin n → ℝ)} :
    IsMeasureLPOptimal X F cost μ ↔
      MeasureLPFeasible X F μ ∧
        ∀ ν, MeasureLPFeasible X F ν → cost (measureMoment μ) ≤ cost (measureMoment ν) :=
  Iff.rfl

/-- Truncated Riesz linear functional `MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ` extending a finite moment
vector `y : BoundedDegreeIndex (Fin n) m → ℝ` by `0` on monomials of degree `> m`. -/
@[nolint defsWithUnderscore]
noncomputable def truncatedRieszFunctional {n m : ℕ}
    (y : BoundedDegreeIndex (Fin n) m → ℝ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  rieszFunctional fun α : Fin n →₀ ℕ ↦ if h : α.degree ≤ m then y ⟨α, h⟩ else 0

/-- Explicit definitional formula for `truncatedRieszFunctional`. -/
theorem truncatedRieszFunctional_def {n m : ℕ}
    (y : BoundedDegreeIndex (Fin n) m → ℝ) :
    truncatedRieszFunctional y =
      rieszFunctional fun α : Fin n →₀ ℕ ↦ if h : α.degree ≤ m then y ⟨α, h⟩ else 0 := by
  unfold truncatedRieszFunctional
  rfl

/-- Evaluation of `truncatedRieszFunctional y` on a monomial of degree at most `m`. -/
theorem truncatedRieszFunctional_monomial_of_le {n m : ℕ}
    (y : BoundedDegreeIndex (Fin n) m → ℝ) {α : Fin n →₀ ℕ} (hα : α.degree ≤ m) (c : ℝ) :
    truncatedRieszFunctional y (monomial α c) = c * y ⟨α, hα⟩ := by
  rw [truncatedRieszFunctional_def, rieszFunctional_monomial]
  split_ifs
  rfl

/-- Evaluation of `truncatedRieszFunctional y` on a monomial of degree greater than `m`. -/
theorem truncatedRieszFunctional_monomial_of_gt {n m : ℕ}
    (y : BoundedDegreeIndex (Fin n) m → ℝ) {α : Fin n →₀ ℕ} (hα : m < α.degree) (c : ℝ) :
    truncatedRieszFunctional y (monomial α c) = 0 := by
  rw [truncatedRieszFunctional_def, rieszFunctional_monomial]
  split_ifs with h
  · exact absurd h (not_le.mpr hα)
  · rw [mul_zero]

/-- Truncated moment invariance matrix `A_k` of size `binom(n+k, k) × binom(n+dk, dk)`, whose
`(α, β)`-entry is the coefficient of `X^β` in `f^*(X^α) - X^α`. -/
@[nolint defsWithUnderscore]
noncomputable def invarianceMatrix {n d : ℕ} (F : PolyMapData n d) (k : ℕ) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) (d * k)) ℝ :=
  Matrix.of fun α β ↦ (F.pullbackPoly (monomial α.1 1) - monomial α.1 1).coeff β.1

/-- Explicit definitional formula for `invarianceMatrix`. -/
theorem invarianceMatrix_def {n d : ℕ} (F : PolyMapData n d) (k : ℕ) :
    invarianceMatrix F k =
      Matrix.of fun α β ↦ (F.pullbackPoly (monomial α.1 1) - monomial α.1 1).coeff β.1 :=
  by rfl

/-- Entry `(α, β)` of `invarianceMatrix F k`. -/
@[simp, grind =] lemma invarianceMatrix_apply {n d : ℕ} (F : PolyMapData n d) (k : ℕ)
    (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) (d * k)) :
    invarianceMatrix F k α β =
      (F.pullbackPoly (monomial α.1 1) - monomial α.1 1).coeff β.1 := by
  unfold invarianceMatrix
  rfl

/-- Applying `invarianceMatrix F k` to a truncated moment vector `y` evaluates
`truncatedRieszFunctional y` on each polynomial `f^*(X^α) - X^α` (`|α| ≤ k`). -/
theorem invarianceMatrix_mulVec_apply {n d : ℕ} (F : PolyMapData n d) (k : ℕ)
    (y : BoundedDegreeIndex (Fin n) (d * k) → ℝ) (α : BoundedDegreeIndex (Fin n) k) :
    ((invarianceMatrix F k).mulVec y) α =
      truncatedRieszFunctional y (F.pullbackPoly (monomial α.1 1) - monomial α.1 1) := by
  set p := F.pullbackPoly (monomial α.1 1) - monomial α.1 1
  have hpdeg : p.totalDegree ≤ d * k := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (F.totalDegree_pullbackPoly_le _).trans
        (Nat.mul_le_mul_left d ((totalDegree_monomial_le _ _).trans α.2))
    · exact (totalDegree_monomial_le _ _).trans
        (α.2.trans (Nat.le_mul_of_pos_left k F.d_pos))
  rw [Matrix.mulVec]
  conv_rhs => rw [p.as_sum, map_sum]
  have hsub : p.support ⊆
      (Finset.univ : Finset (BoundedDegreeIndex (Fin n) (d * k))).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro s hs
    exact Finset.mem_map.mpr ⟨⟨s, (le_totalDegree hs).trans hpdeg⟩, Finset.mem_univ _, rfl⟩
  calc dotProduct (invarianceMatrix F k α) y
      = ∑ β : BoundedDegreeIndex (Fin n) (d * k), p.coeff β.1 * y β := by
        rw [dotProduct]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [invarianceMatrix_apply]
    _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex (Fin n) (d * k))).map
          ⟨Subtype.val, Subtype.val_injective⟩,
          truncatedRieszFunctional y (monomial s (p.coeff s)) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        exact (truncatedRieszFunctional_monomial_of_le y β.2 (p.coeff β.1)).symm
    _ = ∑ s ∈ p.support, truncatedRieszFunctional y (monomial s (p.coeff s)) := by
        refine (Finset.sum_subset hsub fun s _ hs ↦ ?_).symm
        rw [notMem_support_iff.mp hs, monomial_zero, map_zero]

/-- Zero-padded invariance matrix `A_{kℓ}` of size `binom(n+k, k) × binom(n+ℓ, ℓ)` agreeing with
`A_k` on columns `|β| ≤ d * k` and vanishing on columns `|β| > d * k`. -/
@[nolint defsWithUnderscore]
noncomputable def extendedInvarianceMatrix {n d : ℕ} (F : PolyMapData n d) (k l : ℕ) :
    Matrix (BoundedDegreeIndex (Fin n) k) (BoundedDegreeIndex (Fin n) l) ℝ :=
  Matrix.of fun α β ↦ if h : β.1.degree ≤ d * k then invarianceMatrix F k α ⟨β.1, h⟩ else 0

/-- Explicit definitional formula for `extendedInvarianceMatrix`. -/
theorem extendedInvarianceMatrix_def {n d : ℕ} (F : PolyMapData n d) (k l : ℕ) :
    extendedInvarianceMatrix F k l =
      Matrix.of fun α β ↦
        if h : β.1.degree ≤ d * k then invarianceMatrix F k α ⟨β.1, h⟩ else 0 :=
  by rfl

/-- Entry `(α, β)` of `extendedInvarianceMatrix F k l`. -/
@[simp, grind =] lemma extendedInvarianceMatrix_apply {n d : ℕ} (F : PolyMapData n d) (k l : ℕ)
    (α : BoundedDegreeIndex (Fin n) k) (β : BoundedDegreeIndex (Fin n) l) :
    extendedInvarianceMatrix F k l α β =
      if h : β.1.degree ≤ d * k then invarianceMatrix F k α ⟨β.1, h⟩ else 0 := by
  unfold extendedInvarianceMatrix
  rfl

/-- For `l ≥ d * k`, multiplying `A_{kℓ}` by `y` agrees with multiplying `A_k` by the degree-`dk`
restriction of `y`. -/
theorem extendedInvarianceMatrix_mulVec_eq {n d : ℕ} (F : PolyMapData n d) {k l : ℕ}
    (hkl : d * k ≤ l) (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    (extendedInvarianceMatrix F k l).mulVec y =
      (invarianceMatrix F k).mulVec fun β ↦ y ⟨β.1, β.2.trans hkl⟩ := by
  ext α
  simp only [Matrix.mulVec, dotProduct, extendedInvarianceMatrix_apply]
  let emb : BoundedDegreeIndex (Fin n) (d * k) ↪ BoundedDegreeIndex (Fin n) l :=
    ⟨fun β ↦ ⟨β.1, β.2.trans hkl⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hzero : ∀ β ∈ (Finset.univ : Finset (BoundedDegreeIndex (Fin n) l)),
      β ∉ Finset.univ.map emb →
        (if h : β.1.degree ≤ d * k then invarianceMatrix F k α ⟨β.1, h⟩ else 0) * y β = 0 := by
    intro β _ hnot
    split_ifs with hdeg
    · exact False.elim
        (hnot (Finset.mem_map.mpr ⟨⟨β.1, hdeg⟩, Finset.mem_univ _, Subtype.ext rfl⟩))
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  split_ifs with hdeg
  · rfl
  · exact False.elim (hdeg β.2)

/-- Localizing moment matrix `M(σⱼ y)` of half-degree `⌊(m - deg σⱼ) / 2⌋` associated to the
`j`-th extended generator `σⱼ = S.sigmaExt j` and truncated moment vector `y`. -/
@[nolint defsWithUnderscore]
noncomputable def localizingMomentMatrix {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (m : ℕ)
    (y : BoundedDegreeIndex (Fin n) m → ℝ) (j : Fin (J + 1)) :
    Matrix (BoundedDegreeIndex (Fin n) ((m - (S.sigmaExt j).totalDegree) / 2))
      (BoundedDegreeIndex (Fin n) ((m - (S.sigmaExt j).totalDegree) / 2)) ℝ :=
  momentMatrix ((m - (S.sigmaExt j).totalDegree) / 2)
    ((truncatedRieszFunctional y).comp (LinearMap.mulLeft ℝ (S.sigmaExt j)))

/-- Explicit definitional formula for `localizingMomentMatrix`. -/
theorem localizingMomentMatrix_def {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (m : ℕ)
    (y : BoundedDegreeIndex (Fin n) m → ℝ) (j : Fin (J + 1)) :
    localizingMomentMatrix S m y j =
      momentMatrix ((m - (S.sigmaExt j).totalDegree) / 2)
        ((truncatedRieszFunctional y).comp (LinearMap.mulLeft ℝ (S.sigmaExt j))) :=
  by rfl

/-- Entry `(α, β)` of `localizingMomentMatrix S m y j`. -/
@[simp, grind =] lemma localizingMomentMatrix_apply {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (m : ℕ)
    (y : BoundedDegreeIndex (Fin n) m → ℝ) (j : Fin (J + 1))
    (α β : BoundedDegreeIndex (Fin n) ((m - (S.sigmaExt j).totalDegree) / 2)) :
    localizingMomentMatrix S m y j α β =
      truncatedRieszFunctional y (S.sigmaExt j * monomial (α.1 + β.1) 1) := by
  unfold localizingMomentMatrix
  simp

/-- Feasibility for the order-`k` semidefinite relaxation `MeasureSDP`. -/
@[nolint defsWithUnderscore]
def MeasureSDPFeasible {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k : ℕ) (y : BoundedDegreeIndex (Fin n) (d * k) → ℝ) : Prop :=
  (invarianceMatrix F k).mulVec y = 0 ∧
    y ⟨0, Nat.zero_le _⟩ = 1 ∧
    ∀ j : Fin (J + 1), (localizingMomentMatrix S (d * k) y j).PosSemidef

/-- Explicit definitional formula for `MeasureSDPFeasible`. -/
theorem measureSDPFeasible_def {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k : ℕ) (y : BoundedDegreeIndex (Fin n) (d * k) → ℝ) :
    MeasureSDPFeasible S F k y =
      ((invarianceMatrix F k).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S (d * k) y j).PosSemidef) :=
  by rfl

/-- Characterization of `MeasureSDPFeasible`. -/
@[simp, grind =] theorem measureSDPFeasible_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d} {k : ℕ}
    {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ} :
    MeasureSDPFeasible S F k y ↔
      (invarianceMatrix F k).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S (d * k) y j).PosSemidef :=
  Iff.rfl

/-- Strict (Slater) feasibility for `MeasureSDP`, requiring strict positive definiteness of
every localizing moment matrix `M(σⱼ y)`. -/
@[nolint defsWithUnderscore]
def MeasureSDPStrictlyFeasible {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k : ℕ) (y : BoundedDegreeIndex (Fin n) (d * k) → ℝ) : Prop :=
  (invarianceMatrix F k).mulVec y = 0 ∧
    y ⟨0, Nat.zero_le _⟩ = 1 ∧
    ∀ j : Fin (J + 1), (localizingMomentMatrix S (d * k) y j).PosDef

/-- Explicit definitional formula for `MeasureSDPStrictlyFeasible`. -/
theorem measureSDPStrictlyFeasible_def {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k : ℕ) (y : BoundedDegreeIndex (Fin n) (d * k) → ℝ) :
    MeasureSDPStrictlyFeasible S F k y =
      ((invarianceMatrix F k).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S (d * k) y j).PosDef) :=
  by rfl

/-- Characterization of `MeasureSDPStrictlyFeasible`. -/
@[simp, grind =] theorem measureSDPStrictlyFeasible_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d} {k : ℕ}
    {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ} :
    MeasureSDPStrictlyFeasible S F k y ↔
      (invarianceMatrix F k).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S (d * k) y j).PosDef :=
  Iff.rfl

/-- Every strictly feasible point of `MeasureSDP` is feasible. -/
theorem MeasureSDPStrictlyFeasible.toFeasible {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d} {k : ℕ}
    {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ} (hy : MeasureSDPStrictlyFeasible S F k y) :
    MeasureSDPFeasible S F k y :=
  ⟨hy.1, hy.2.1, fun j ↦ (hy.2.2 j).posSemidef⟩

/-- Optimality of `y` for `MeasureSDP` with objective `cost`. -/
@[nolint defsWithUnderscore]
def IsMeasureSDPOptimal {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k : ℕ) (cost : (BoundedDegreeIndex (Fin n) (d * k) → ℝ) → ℝ)
    (y : BoundedDegreeIndex (Fin n) (d * k) → ℝ) : Prop :=
  MeasureSDPFeasible S F k y ∧
    ∀ z, MeasureSDPFeasible S F k z → cost y ≤ cost z

/-- Explicit definitional formula for `IsMeasureSDPOptimal`. -/
theorem isMeasureSDPOptimal_def {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k : ℕ) (cost : (BoundedDegreeIndex (Fin n) (d * k) → ℝ) → ℝ)
    (y : BoundedDegreeIndex (Fin n) (d * k) → ℝ) :
    IsMeasureSDPOptimal S F k cost y =
      (MeasureSDPFeasible S F k y ∧
        ∀ z, MeasureSDPFeasible S F k z → cost y ≤ cost z) :=
  by rfl

/-- Characterization of `IsMeasureSDPOptimal`. -/
@[simp, grind =] theorem isMeasureSDPOptimal_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d} {k : ℕ}
    {cost : (BoundedDegreeIndex (Fin n) (d * k) → ℝ) → ℝ}
    {y : BoundedDegreeIndex (Fin n) (d * k) → ℝ} :
    IsMeasureSDPOptimal S F k cost y ↔
      MeasureSDPFeasible S F k y ∧
        ∀ z, MeasureSDPFeasible S F k z → cost y ≤ cost z :=
  Iff.rfl

/-- Feasibility for the extended relaxation `MeasureSDPExtended` at degree pair `(k, ℓ)`. -/
@[nolint defsWithUnderscore]
def MeasureSDPExtendedFeasible {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k l : ℕ) (y : BoundedDegreeIndex (Fin n) l → ℝ) : Prop :=
  (extendedInvarianceMatrix F k l).mulVec y = 0 ∧
    y ⟨0, Nat.zero_le _⟩ = 1 ∧
    ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef

/-- Explicit definitional formula for `MeasureSDPExtendedFeasible`. -/
theorem measureSDPExtendedFeasible_def {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k l : ℕ) (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    MeasureSDPExtendedFeasible S F k l y =
      ((extendedInvarianceMatrix F k l).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef) :=
  by rfl

/-- Characterization of `MeasureSDPExtendedFeasible`. -/
@[simp, grind =] theorem measureSDPExtendedFeasible_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d} {k l : ℕ}
    {y : BoundedDegreeIndex (Fin n) l → ℝ} :
    MeasureSDPExtendedFeasible S F k l y ↔
      (extendedInvarianceMatrix F k l).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosSemidef :=
  Iff.rfl

/-- Strict (Slater) feasibility for `MeasureSDPExtended`. -/
@[nolint defsWithUnderscore]
def MeasureSDPExtendedStrictlyFeasible {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k l : ℕ) (y : BoundedDegreeIndex (Fin n) l → ℝ) : Prop :=
  (extendedInvarianceMatrix F k l).mulVec y = 0 ∧
    y ⟨0, Nat.zero_le _⟩ = 1 ∧
    ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosDef

/-- Explicit definitional formula for `MeasureSDPExtendedStrictlyFeasible`. -/
theorem measureSDPExtendedStrictlyFeasible_def {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) (F : PolyMapData n d) (k l : ℕ)
    (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    MeasureSDPExtendedStrictlyFeasible S F k l y =
      ((extendedInvarianceMatrix F k l).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosDef) :=
  by rfl

/-- Characterization of `MeasureSDPExtendedStrictlyFeasible`. -/
@[simp, grind =] theorem measureSDPExtendedStrictlyFeasible_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d} {k l : ℕ}
    {y : BoundedDegreeIndex (Fin n) l → ℝ} :
    MeasureSDPExtendedStrictlyFeasible S F k l y ↔
      (extendedInvarianceMatrix F k l).mulVec y = 0 ∧
        y ⟨0, Nat.zero_le _⟩ = 1 ∧
        ∀ j : Fin (J + 1), (localizingMomentMatrix S l y j).PosDef :=
  Iff.rfl

/-- Every strictly feasible point of `MeasureSDPExtended` is feasible. -/
theorem MeasureSDPExtendedStrictlyFeasible.toFeasible {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d} {k l : ℕ}
    {y : BoundedDegreeIndex (Fin n) l → ℝ} (hy : MeasureSDPExtendedStrictlyFeasible S F k l y) :
    MeasureSDPExtendedFeasible S F k l y :=
  ⟨hy.1, hy.2.1, fun j ↦ (hy.2.2 j).posSemidef⟩

/-- Optimality of `y` for `MeasureSDPExtended` with objective `cost`. -/
@[nolint defsWithUnderscore]
def IsMeasureSDPExtendedOptimal {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k l : ℕ) (cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ)
    (y : BoundedDegreeIndex (Fin n) l → ℝ) : Prop :=
  MeasureSDPExtendedFeasible S F k l y ∧
    ∀ z, MeasureSDPExtendedFeasible S F k l z → cost y ≤ cost z

/-- Explicit definitional formula for `IsMeasureSDPExtendedOptimal`. -/
theorem isMeasureSDPExtendedOptimal_def {n d J : ℕ} (S : SemialgebraicArchimedeanData n d J)
    (F : PolyMapData n d) (k l : ℕ) (cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ)
    (y : BoundedDegreeIndex (Fin n) l → ℝ) :
    IsMeasureSDPExtendedOptimal S F k l cost y =
      (MeasureSDPExtendedFeasible S F k l y ∧
        ∀ z, MeasureSDPExtendedFeasible S F k l z → cost y ≤ cost z) :=
  by rfl

/-- Characterization of `IsMeasureSDPExtendedOptimal`. -/
@[simp, grind =] theorem isMeasureSDPExtendedOptimal_iff {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d} {k l : ℕ}
    {cost : (BoundedDegreeIndex (Fin n) l → ℝ) → ℝ}
    {y : BoundedDegreeIndex (Fin n) l → ℝ} :
    IsMeasureSDPExtendedOptimal S F k l cost y ↔
      MeasureSDPExtendedFeasible S F k l y ∧
        ∀ z, MeasureSDPExtendedFeasible S F k l z → cost y ≤ cost z :=
  Iff.rfl

/-- Truncation of a full moment sequence `y : (Fin n →₀ ℕ) → ℝ` to multi-indices of total degree
at most `m`. -/
@[nolint defsWithUnderscore]
def truncateMoments {n : ℕ} (m : ℕ) (y : (Fin n →₀ ℕ) → ℝ) :
    BoundedDegreeIndex (Fin n) m → ℝ :=
  fun α ↦ y α.1

/-- Explicit definitional formula for `truncateMoments`. -/
theorem truncateMoments_def {n : ℕ} (m : ℕ) (y : (Fin n →₀ ℕ) → ℝ) :
    truncateMoments m y = fun α ↦ y α.1 := by
  unfold truncateMoments
  rfl

/-- Entry evaluation of `truncateMoments`. -/
@[simp, grind =] lemma truncateMoments_apply {n : ℕ} (m : ℕ) (y : (Fin n →₀ ℕ) → ℝ)
    (α : BoundedDegreeIndex (Fin n) m) :
    truncateMoments m y α = y α.1 := by
  unfold truncateMoments
  rfl

private lemma truncatedRieszFunctional_truncateMoments_eq_rieszFunctional {n m : ℕ}
    (y : (Fin n →₀ ℕ) → ℝ) {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ m) :
    truncatedRieszFunctional (truncateMoments m y) p = rieszFunctional y p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsdeg : s.degree ≤ m := (le_totalDegree hs).trans hp
  rw [truncatedRieszFunctional_monomial_of_le _ hsdeg, rieszFunctional_monomial,
    truncateMoments_apply]

private lemma posSemidef_localizingMomentMatrix_measureMoment {n d J : ℕ}
    (S : SemialgebraicArchimedeanData n d J) {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    (hμS : μ S.domainᶜ = 0) {m : ℕ} (hm : d ≤ m) (j : Fin (J + 1)) :
    (localizingMomentMatrix S m (truncateMoments m (measureMoment μ)) j).PosSemidef := by
  have hdeg : (S.sigmaExt j).totalDegree ≤ m := (S.totalDegree_sigmaExt_le j).trans hm
  rw [localizingMomentMatrix_def, posSemidef_momentMatrix_iff]
  intro p hp
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have hmul_deg : (S.sigmaExt j * p).totalDegree ≤ m := by
    have hpdeg : p.totalDegree ≤ 2 * ((m - (S.sigmaExt j).totalDegree) / 2) := hp.totalDegree_le
    calc (S.sigmaExt j * p).totalDegree
        ≤ (S.sigmaExt j).totalDegree + p.totalDegree := totalDegree_mul _ _
      _ ≤ (S.sigmaExt j).totalDegree + 2 * ((m - (S.sigmaExt j).totalDegree) / 2) :=
          Nat.add_le_add_left hpdeg _
      _ ≤ (S.sigmaExt j).totalDegree + (m - (S.sigmaExt j).totalDegree) :=
          Nat.add_le_add_left (Nat.mul_div_le _ 2) _
      _ = m := Nat.add_sub_of_le hdeg
  rw [truncatedRieszFunctional_truncateMoments_eq_rieszFunctional _ hmul_deg,
    rieszFunctional_measureMoment_eq_integral S.isCompact_domain hμS]
  refine integral_nonneg_of_ae ?_
  rw [EventuallyLE, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hμS
  exact fun hmem ↦ hx (by
    rw [Pi.zero_apply, map_mul]
    have hσ : 0 ≤ eval x (S.sigmaExt j) := by
      cases j using Fin.cases with
      | zero => simp
      | succ i =>
        rw [S.sigmaExt_succ]
        exact (S.mem_domain_iff x).mp hmem i
    exact mul_nonneg hσ (hp.eval_nonneg x))

/-- **Relaxation Soundness (`MeasureLP` → `MeasureSDP`)**: if `μ` is feasible for `MeasureLP` on
`S.domain` with `MapsTo F.evalMap S.domain S.domain`, then for every `k ≥ 1`, the degree-`dk`
moment truncation of `μ` is feasible for `MeasureSDP` at order `k`. -/
theorem MeasureLPFeasible.truncation_feasible_sdp {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d}
    (hFS : MapsTo F.evalMap S.domain S.domain) {μ : Measure (Fin n → ℝ)}
    (hμ : MeasureLPFeasible S.domain F μ) {k : ℕ} (hk : 1 ≤ k) :
    MeasureSDPFeasible S F k (truncateMoments (d * k) (measureMoment μ)) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hinv := (isInvariant_iff_momentInvarianceSystem S.isCompact_domain hFS hμ.2.1).mp hμ.2.2
  have hdk : d ≤ d * k := Nat.le_mul_of_pos_right d hk
  refine ⟨?_, ?_, posSemidef_localizingMomentMatrix_measureMoment S hμ.2.1 hdk⟩
  · ext α
    rw [Pi.zero_apply, invarianceMatrix_mulVec_apply]
    have hdeg : (F.pullbackPoly (monomial α.1 1) - monomial α.1 1).totalDegree ≤ d * k := by
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (F.totalDegree_pullbackPoly_le _).trans
          (Nat.mul_le_mul_left d ((totalDegree_monomial_le _ _).trans α.2))
      · exact (totalDegree_monomial_le _ _).trans
          (α.2.trans (Nat.le_mul_of_pos_left k F.d_pos))
    rw [truncatedRieszFunctional_truncateMoments_eq_rieszFunctional _ hdeg]
    exact hinv.2 α.1
  · rw [truncateMoments_apply]
    exact hinv.1

/-- **Relaxation Soundness (`MeasureLP` → `MeasureSDPExtended`)**: for every `k ≥ 1` and
`l ≥ d * k`, the degree-`l` moment truncation of any `MeasureLP`-feasible measure `μ` is feasible
for `MeasureSDPExtended` at degree pair `(k, l)`. -/
theorem MeasureLPFeasible.truncation_feasible_sdpExtended {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d}
    (hFS : MapsTo F.evalMap S.domain S.domain) {μ : Measure (Fin n → ℝ)}
    (hμ : MeasureLPFeasible S.domain F μ) {k l : ℕ} (hk : 1 ≤ k) (hkl : d * k ≤ l) :
    MeasureSDPExtendedFeasible S F k l (truncateMoments l (measureMoment μ)) := by
  have : IsProbabilityMeasure μ := hμ.1
  have hdl : d ≤ l := (Nat.le_mul_of_pos_right d hk).trans hkl
  refine ⟨?_, ?_, posSemidef_localizingMomentMatrix_measureMoment S hμ.2.1 hdl⟩
  · rw [extendedInvarianceMatrix_mulVec_eq F hkl]
    exact (hμ.truncation_feasible_sdp hFS hk).1
  · have hinv := (isInvariant_iff_momentInvarianceSystem S.isCompact_domain hFS hμ.2.1).mp hμ.2.2
    rw [truncateMoments_apply]
    exact hinv.1

/-- Combined relaxation soundness for both `MeasureSDP` and `MeasureSDPExtended`. -/
theorem MeasureLPFeasible.truncation_feasible {n d J : ℕ}
    {S : SemialgebraicArchimedeanData n d J} {F : PolyMapData n d}
    (hFS : MapsTo F.evalMap S.domain S.domain) {μ : Measure (Fin n → ℝ)}
    (hμ : MeasureLPFeasible S.domain F μ) {k : ℕ} (hk : 1 ≤ k) :
    MeasureSDPFeasible S F k (truncateMoments (d * k) (measureMoment μ)) ∧
      ∀ l, d * k ≤ l →
        MeasureSDPExtendedFeasible S F k l (truncateMoments l (measureMoment μ)) :=
  ⟨hμ.truncation_feasible_sdp hFS hk, fun _ hkl ↦ hμ.truncation_feasible_sdpExtended hFS hk hkl⟩

end MeasureLPAndSDP

/-! ### Recovery of an approximate invariant measure and weak-star convergence -/

section ApproximateRecovery

/-- Riesz linear functional `p ↦ ∫ x, eval x p ∂π` induced by a reference measure `π` on `ℝⁿ`. -/
@[nolint defsWithUnderscore]
noncomputable def measureRieszFunctional {n : ℕ} (π : Measure (Fin n → ℝ)) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  rieszFunctional (measureMoment π)

/-- Explicit definitional formula for `measureRieszFunctional`. -/
theorem measureRieszFunctional_def {n : ℕ} (π : Measure (Fin n → ℝ)) :
    measureRieszFunctional π = rieszFunctional (measureMoment π) := by
  unfold measureRieszFunctional
  rfl

/-- Degree-`k` polynomial density `ρ_k(x) = p_k(x)ᵀ M_π⁻¹ y^k` reconstructing an approximate
invariant density relative to a reference measure `π`. -/
@[nolint defsWithUnderscore]
noncomputable def recoveredDensityPoly {n k : ℕ} (π : Measure (Fin n → ℝ))
    (y : BoundedDegreeIndex (Fin n) k → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α : BoundedDegreeIndex (Fin n) k,
    C (((momentMatrix k (measureRieszFunctional π))⁻¹.mulVec y) α) * monomial α.1 1

/-- Explicit definitional formula for `recoveredDensityPoly`. -/
theorem recoveredDensityPoly_def {n k : ℕ} (π : Measure (Fin n → ℝ))
    (y : BoundedDegreeIndex (Fin n) k → ℝ) :
    recoveredDensityPoly π y =
      ∑ α : BoundedDegreeIndex (Fin n) k,
        C (((momentMatrix k (measureRieszFunctional π))⁻¹.mulVec y) α) * monomial α.1 1 := by
  unfold recoveredDensityPoly
  rfl

/-- Pointwise evaluation `ρ_k(x) = p_k(x)ᵀ M_π⁻¹ y^k`. -/
theorem eval_recoveredDensityPoly {n k : ℕ} (π : Measure (Fin n → ℝ))
    (y : BoundedDegreeIndex (Fin n) k → ℝ) (x : Fin n → ℝ) :
    eval x (recoveredDensityPoly π y) =
      dotProduct (monomialVec k x) ((momentMatrix k (measureRieszFunctional π))⁻¹.mulVec y) := by
  rw [recoveredDensityPoly_def, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, eval_C, eval_monomial_eq_monomialVec, mul_comm]

/-- Recovered `π`-absolutely-continuous signed measure `μ_k(A) = ∫ x in A, ρ_k(x) ∂π`. -/
@[nolint defsWithUnderscore]
noncomputable def recoveredSignedMeasure {n k : ℕ} (π : Measure (Fin n → ℝ))
    (y : BoundedDegreeIndex (Fin n) k → ℝ) : SignedMeasure (Fin n → ℝ) :=
  π.withDensityᵥ fun x ↦ eval x (recoveredDensityPoly π y)

/-- Explicit definitional formula for `recoveredSignedMeasure`. -/
theorem recoveredSignedMeasure_def {n k : ℕ} (π : Measure (Fin n → ℝ))
    (y : BoundedDegreeIndex (Fin n) k → ℝ) :
    recoveredSignedMeasure π y =
      π.withDensityᵥ fun x ↦ eval x (recoveredDensityPoly π y) := by
  unfold recoveredSignedMeasure
  rfl

/-- Set evaluation `μ_k(A) = ∫ x in A, ρ_k(x) ∂π` on any Borel measurable set `A`. -/
theorem recoveredSignedMeasure_apply {n k : ℕ} {X : Set (Fin n → ℝ)} (hX : IsCompact X)
    {π : Measure (Fin n → ℝ)} [IsFiniteMeasure π] (hπX : π Xᶜ = 0)
    (y : BoundedDegreeIndex (Fin n) k → ℝ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    recoveredSignedMeasure π y A = ∫ x in A, eval x (recoveredDensityPoly π y) ∂π := by
  rw [recoveredSignedMeasure_def]
  exact withDensityᵥ_apply (integrable_eval_of_isCompact hX hπX _) hA

/-- Exact degree-`≤ k` moment matching: when `M_π` is invertible, `∫ x, x^α ρ_k(x) ∂π = y_α` for
every multi-index `α` with `|α| ≤ k`. -/
theorem integral_monomial_mul_recoveredDensityPoly {n k : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {π : Measure (Fin n → ℝ)} [IsFiniteMeasure π] (hπX : π Xᶜ = 0)
    (hM : IsUnit (momentMatrix k (measureRieszFunctional π)))
    (y : BoundedDegreeIndex (Fin n) k → ℝ) (α : BoundedDegreeIndex (Fin n) k) :
    ∫ x, eval x (monomial α.1 1) * eval x (recoveredDensityPoly π y) ∂π = y α := by
  set M := momentMatrix k (measureRieszFunctional π)
  set c := M⁻¹.mulVec y
  have hMc : M.mulVec c = y := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM), Matrix.one_mulVec]
  have hsum : ∀ x, eval x (monomial α.1 1) * eval x (recoveredDensityPoly π y) =
      ∑ β : BoundedDegreeIndex (Fin n) k, c β * eval x (monomial (α.1 + β.1) 1) := by
    intro x
    rw [recoveredDensityPoly_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_mul, eval_C]
    calc eval x (monomial α.1 1) * (c β * eval x (monomial β.1 1))
        = c β * (eval x (monomial α.1 1) * eval x (monomial β.1 1)) := by ring
      _ = c β * eval x (monomial (α.1 + β.1) 1) := by
        rw [← map_mul, monomial_mul_monomial, mul_one]
  simp_rw [hsum]
  rw [integral_finsetSum Finset.univ fun β _ ↦
    (integrable_eval_of_isCompact hX hπX _).const_mul _]
  calc ∑ β : BoundedDegreeIndex (Fin n) k, ∫ x, c β * eval x (monomial (α.1 + β.1) 1) ∂π
      = ∑ β : BoundedDegreeIndex (Fin n) k, M α β * c β := by
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [integral_const_mul, mul_comm]
        congr 1
        dsimp only [M]
        rw [momentMatrix_apply, measureRieszFunctional_def,
          rieszFunctional_measureMoment_eq_integral hX hπX]
    _ = (M.mulVec c) α := rfl
    _ = y α := congrFun hMc α

/-- Exact polynomial pairing `∫ x, q(x) ρ_k(x) ∂π = ∑_{|α| ≤ k} q_α y_α` whenever `deg q ≤ k`. -/
theorem integral_poly_mul_recoveredDensityPoly {n k : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {π : Measure (Fin n → ℝ)} [IsFiniteMeasure π] (hπX : π Xᶜ = 0)
    (hM : IsUnit (momentMatrix k (measureRieszFunctional π)))
    (y : BoundedDegreeIndex (Fin n) k → ℝ) {q : MvPolynomial (Fin n) ℝ} (hq : q.totalDegree ≤ k) :
    ∫ x, eval x q * eval x (recoveredDensityPoly π y) ∂π =
      ∑ α : BoundedDegreeIndex (Fin n) k, q.coeff α.1 * y α := by
  have hqsum : ∀ x, eval x q * eval x (recoveredDensityPoly π y) =
      ∑ α : BoundedDegreeIndex (Fin n) k,
        q.coeff α.1 * (eval x (monomial α.1 1) * eval x (recoveredDensityPoly π y)) := by
    intro x
    have hsub : q.support ⊆
        (Finset.univ : Finset (BoundedDegreeIndex (Fin n) k)).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro s hs
      exact Finset.mem_map.mpr ⟨⟨s, (le_totalDegree hs).trans hq⟩, Finset.mem_univ _, rfl⟩
    conv_lhs => rw [q.as_sum, map_sum, Finset.sum_mul]
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change eval x (monomial α.1 (q.coeff α.1)) * eval x (recoveredDensityPoly π y) = _
      have hmon : monomial α.1 (q.coeff α.1) = C (q.coeff α.1) * monomial α.1 1 := by
        rw [C_mul_monomial, mul_one]
      rw [hmon, map_mul, eval_C, mul_assoc]
    · intro s _ hs
      rw [notMem_support_iff.mp hs, monomial_zero, map_zero, zero_mul]
  simp_rw [hqsum]
  rw [integral_finsetSum Finset.univ fun α _ ↦
    ((integrable_eval_of_isCompact hX hπX (monomial α.1 1 * recoveredDensityPoly π y)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)).const_mul _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_const_mul, integral_monomial_mul_recoveredDensityPoly hX hπX hM y α]

/-- Total integral normalization `∫ x, ρ_k(x) ∂π = 1` when `y_0 = 1`. -/
theorem integral_recoveredDensityPoly_eq_one {n k : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {π : Measure (Fin n → ℝ)} [IsFiniteMeasure π] (hπX : π Xᶜ = 0)
    (hM : IsUnit (momentMatrix k (measureRieszFunctional π)))
    {y : BoundedDegreeIndex (Fin n) k → ℝ} (hy0 : y ⟨0, Nat.zero_le k⟩ = 1) :
    ∫ x, eval x (recoveredDensityPoly π y) ∂π = 1 := by
  have h0 := integral_monomial_mul_recoveredDensityPoly hX hπX hM y ⟨0, Nat.zero_le k⟩
  simpa only [monomial_zero', map_one, one_mul, hy0] using h0

/-- Unit total mass `μ_k(X) = 1` of the recovered signed measure on `X` when `y_0 = 1`. -/
theorem recoveredSignedMeasure_domain_eq_one {n k : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {π : Measure (Fin n → ℝ)} [IsFiniteMeasure π] (hπX : π Xᶜ = 0)
    (hM : IsUnit (momentMatrix k (measureRieszFunctional π)))
    {y : BoundedDegreeIndex (Fin n) k → ℝ} (hy0 : y ⟨0, Nat.zero_le k⟩ = 1) :
    recoveredSignedMeasure π y X = 1 := by
  rw [recoveredSignedMeasure_apply hX hπX y hX.isClosed.measurableSet]
  have hint : Integrable (fun x ↦ eval x (recoveredDensityPoly π y)) π :=
    integrable_eval_of_isCompact hX hπX _
  have hcompl : ∫ x in Xᶜ, eval x (recoveredDensityPoly π y) ∂π = 0 :=
    setIntegral_measure_zero _ hπX
  have hsplit := setIntegral_compl hX.isClosed.measurableSet hint
  rw [hcompl] at hsplit
  linarith [integral_recoveredDensityPoly_eq_one hX hπX hM hy0]

/-- Convergence of polynomial integrals `∫ x, q(x) ρ_k(x) ∂π → ∫ x, q(x) ∂μ` whenever `y^k`
converges entrywise to the moments of `μ`. -/
theorem tendsto_integral_poly_mul_recoveredDensityPoly {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {π μ : Measure (Fin n → ℝ)} [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hπX : π Xᶜ = 0) (hμX : μ Xᶜ = 0)
    (hM : ∀ k, IsUnit (momentMatrix k (measureRieszFunctional π)))
    {y : ℕ → (Fin n →₀ ℕ) → ℝ}
    (hy : ∀ α : Fin n →₀ ℕ, Tendsto (fun k ↦ y k α) atTop (𝓝 (measureMoment μ α)))
    (q : MvPolynomial (Fin n) ℝ) :
    Tendsto
      (fun k ↦ ∫ x, eval x q * eval x (recoveredDensityPoly π (truncateMoments k (y k))) ∂π)
      atTop (𝓝 (∫ x, eval x q ∂μ)) := by
  have hlim : Tendsto (fun k ↦ ∑ s ∈ q.support, q.coeff s * y k s) atTop
      (𝓝 (∫ x, eval x q ∂μ)) := by
    have htarget : ∫ x, eval x q ∂μ = ∑ s ∈ q.support, q.coeff s * measureMoment μ s := by
      rw [← rieszFunctional_measureMoment_eq_integral hX hμX q]
      conv_lhs => rw [q.as_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [rieszFunctional_monomial]
    rw [htarget]
    exact tendsto_finsetSum q.support fun s _ ↦ (hy s).const_mul (q.coeff s)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop q.totalDegree] with k hk
  have hsub : q.support ⊆
      (Finset.univ : Finset (BoundedDegreeIndex (Fin n) k)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro s hs
    exact Finset.mem_map.mpr ⟨⟨s, (le_totalDegree hs).trans hk⟩, Finset.mem_univ _, rfl⟩
  rw [integral_poly_mul_recoveredDensityPoly hX hπX (hM k) (truncateMoments k (y k)) hk,
    Finset.sum_subset hsub, Finset.sum_map]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [truncateMoments_apply]
    rfl
  · intro s _ hs
    rw [notMem_support_iff.mp hs, zero_mul]

/-- **Weak-Star Convergence of Recovered Signed Measures**: if `y^k_α → ∫_X x^α dμ` for every
`α ∈ ℕ₀ⁿ` and the signed densities `ρ_k` are uniformly `L¹(π)`-bounded (`∫ |ρ_k| dπ ≤ C`, as
holds automatically when `ρ_k ≥ 0` or `‖ρ_k‖_{L²(π)}` is bounded), then for every continuous
function `g : C(X, ℝ)` on the compact domain `X`,
`∫ x : X, g x * ρ_k(x) d(π.comap Subtype.val) → ∫ x : X, g x d(μ.comap Subtype.val)` as
`k → ∞`. -/
theorem tendsto_integral_recoveredDensityPoly {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsCompact X) {π μ : Measure (Fin n → ℝ)} [IsFiniteMeasure π] [IsFiniteMeasure μ]
    (hπX : π Xᶜ = 0) (hμX : μ Xᶜ = 0)
    (hM : ∀ k, IsUnit (momentMatrix k (measureRieszFunctional π)))
    {y : ℕ → (Fin n →₀ ℕ) → ℝ}
    (hy : ∀ α : Fin n →₀ ℕ, Tendsto (fun k ↦ y k α) atTop (𝓝 (measureMoment μ α)))
    (hbound : ∃ C : ℝ, ∀ k,
      ∫ x, |eval x (recoveredDensityPoly π (truncateMoments k (y k)))| ∂π ≤ C)
    (g : C(X, ℝ)) :
    Tendsto
      (fun k ↦ ∫ x : X,
        g x * eval x.1 (recoveredDensityPoly π (truncateMoments k (y k))) ∂(π.comap Subtype.val))
      atTop (𝓝 (∫ x : X, g x ∂(μ.comap Subtype.val))) := by
  obtain ⟨C, hC⟩ := hbound
  have hemb : MeasurableEmbedding (Subtype.val : X → Fin n → ℝ) :=
    MeasurableEmbedding.subtype_coe hX.isClosed.measurableSet
  have hcomap_π : ∀ f : (Fin n → ℝ) → ℝ,
      ∫ x : X, f x.1 ∂(π.comap Subtype.val) = ∫ x, f x ∂π := by
    intro f
    rw [← hemb.integral_map, map_comap_subtype_coe hX.isClosed.measurableSet,
      Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]
    exact hπX
  have hcomap_μ : ∀ f : (Fin n → ℝ) → ℝ,
      ∫ x : X, f x.1 ∂(μ.comap Subtype.val) = ∫ x, f x ∂μ := by
    intro f
    rw [← hemb.integral_map, map_comap_subtype_coe hX.isClosed.measurableSet,
      Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]
    exact hμX
  have hfin_comap : ∀ (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν],
      IsFiniteMeasure (ν.comap (Subtype.val : X → Fin n → ℝ)) := by
    intro ν hν
    constructor
    have h1 : (ν.comap (Subtype.val : X → Fin n → ℝ)) (Set.univ : Set X) =
        (Measure.map (Subtype.val : X → Fin n → ℝ)
          (ν.comap (Subtype.val : X → Fin n → ℝ))) (Set.univ : Set (Fin n → ℝ)) := by
      rw [Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ]
    rw [h1, map_comap_subtype_coe hX.isClosed.measurableSet, Measure.restrict_apply_univ]
    exact measure_lt_top ν X
  have : IsFiniteMeasure (π.comap Subtype.val) := hfin_comap π
  have : IsFiniteMeasure (μ.comap Subtype.val) := hfin_comap μ
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_tot : ℝ := C + μ.real univ + 1
  have hC0 : 0 ≤ C := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hC 0)
  have hM_pos : 0 < M_tot := add_pos_of_nonneg_of_pos (add_nonneg hC0 measureReal_nonneg) one_pos
  have hM3_pos : 0 < 3 * M_tot := by positivity
  obtain ⟨q, hq⟩ := exists_mvPolynomial_eval_sub_abs_lt hX g (div_pos hε hM3_pos)
  have hq_lim := tendsto_integral_poly_mul_recoveredDensityPoly hX hπX hμX hM hy q
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq_lim (ε / 3) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  let ρk : (Fin n → ℝ) → ℝ := fun x ↦ eval x (recoveredDensityPoly π (truncateMoments k (y k)))
  have hcomap_lhs :
      ∫ x : X, g x * eval x.1 (recoveredDensityPoly π (truncateMoments k (y k)))
        ∂(π.comap Subtype.val) =
      ∫ x : X, g x * ρk x.1 ∂(π.comap Subtype.val) := rfl
  have hcomap_q_π : ∫ x : X, eval x.1 q * ρk x.1 ∂(π.comap Subtype.val) =
      ∫ x, eval x q * ρk x ∂π := hcomap_π fun x ↦ eval x q * ρk x
  have hcomap_q_μ : ∫ x : X, eval x.1 q ∂(μ.comap Subtype.val) =
      ∫ x, eval x q ∂μ := hcomap_μ fun x ↦ eval x q
  have hg_int_μ : Integrable g (μ.comap Subtype.val) :=
    Continuous.integrable_of_hasCompactSupport g.continuous
      (HasCompactSupport.of_compactSpace g)
  have hq_int_μ : Integrable (fun x : X ↦ eval x.1 q) (μ.comap Subtype.val) :=
    Continuous.integrable_of_hasCompactSupport
      ((MvPolynomial.continuous_eval q).comp continuous_subtype_val)
      (HasCompactSupport.of_compactSpace _)
  have hgρ_int_π : Integrable (fun x : X ↦ g x * ρk x.1) (π.comap Subtype.val) :=
    Continuous.integrable_of_hasCompactSupport
      (g.continuous.mul ((MvPolynomial.continuous_eval _).comp continuous_subtype_val))
      (HasCompactSupport.of_compactSpace _)
  have hqρ_int_π : Integrable (fun x : X ↦ eval x.1 q * ρk x.1) (π.comap Subtype.val) :=
    Continuous.integrable_of_hasCompactSupport
      (((MvPolynomial.continuous_eval q).comp continuous_subtype_val).mul
        ((MvPolynomial.continuous_eval _).comp continuous_subtype_val))
      (HasCompactSupport.of_compactSpace _)
  have hterm1 :
      |∫ x : X, g x * ρk x.1 ∂(π.comap Subtype.val) -
        ∫ x : X, eval x.1 q * ρk x.1 ∂(π.comap Subtype.val)| ≤
      (ε / (3 * M_tot)) * C := by
    rw [← integral_sub hgρ_int_π hqρ_int_π]
    calc |∫ x : X, (g x * ρk x.1 - eval x.1 q * ρk x.1) ∂(π.comap Subtype.val)|
        ≤ ∫ x : X, ‖g x * ρk x.1 - eval x.1 q * ρk x.1‖ ∂(π.comap Subtype.val) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := π.comap Subtype.val)
              fun x : X ↦ g x * ρk x.1 - eval x.1 q * ρk x.1
      _ ≤ ∫ x : X, (ε / (3 * M_tot)) * |ρk x.1| ∂(π.comap Subtype.val) := by
          refine integral_mono (hgρ_int_π.sub hqρ_int_π).norm
            (Continuous.integrable_of_hasCompactSupport
              (continuous_const.mul (continuous_abs.comp
                ((MvPolynomial.continuous_eval _).comp continuous_subtype_val)))
              (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_right (hq x).le (abs_nonneg _)
      _ = (ε / (3 * M_tot)) * ∫ x : X, |ρk x.1| ∂(π.comap Subtype.val) :=
          integral_const_mul _ _
      _ = (ε / (3 * M_tot)) * ∫ x, |ρk x| ∂π := by rw [hcomap_π fun x ↦ |ρk x|]
      _ ≤ (ε / (3 * M_tot)) * C :=
          mul_le_mul_of_nonneg_left (hC k) (by positivity)
  have hterm3 :
      |∫ x : X, eval x.1 q ∂(μ.comap Subtype.val) -
        ∫ x : X, g x ∂(μ.comap Subtype.val)| ≤
      (ε / (3 * M_tot)) * μ.real univ := by
    rw [← integral_sub hq_int_μ hg_int_μ]
    calc |∫ x : X, (eval x.1 q - g x) ∂(μ.comap Subtype.val)|
        ≤ ∫ x : X, ‖eval x.1 q - g x‖ ∂(μ.comap Subtype.val) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := μ.comap Subtype.val) fun x : X ↦ eval x.1 q - g x
      _ ≤ ∫ _ : X, (ε / (3 * M_tot)) ∂(μ.comap Subtype.val) :=
          integral_mono (hq_int_μ.sub hg_int_μ).norm (integrable_const _) fun x ↦ (hq x).le
      _ = (ε / (3 * M_tot)) * (μ.comap Subtype.val).real univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
      _ = (ε / (3 * M_tot)) * μ.real univ := by
          congr 1
          have h1 := hcomap_μ (fun _ ↦ (1 : ℝ))
          simpa using h1
  have hterm2 : |∫ x, eval x q * ρk x ∂π - ∫ x, eval x q ∂μ| < ε / 3 := by
    simpa [Real.dist_eq, ρk] using hN k hk
  have h13 : (ε / (3 * M_tot)) * C + (ε / (3 * M_tot)) * μ.real univ ≤ 2 * ε / 3 := by
    have hle : C + μ.real univ ≤ M_tot := by simp [M_tot]
    calc (ε / (3 * M_tot)) * C + (ε / (3 * M_tot)) * μ.real univ
        = (ε / (3 * M_tot)) * (C + μ.real univ) := by ring
      _ ≤ (ε / (3 * M_tot)) * M_tot := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ε / 3 := by field_simp [hM_pos.ne']
      _ ≤ 2 * ε / 3 := by linarith
  rw [Real.dist_eq, hcomap_lhs]
  calc |∫ x : X, g x * ρk x.1 ∂(π.comap Subtype.val) - ∫ x : X, g x ∂(μ.comap Subtype.val)|
      ≤ |∫ x : X, g x * ρk x.1 ∂(π.comap Subtype.val) -
          ∫ x : X, eval x.1 q * ρk x.1 ∂(π.comap Subtype.val)| +
        |∫ x, eval x q * ρk x ∂π - ∫ x, eval x q ∂μ| +
        |∫ x : X, eval x.1 q ∂(μ.comap Subtype.val) -
          ∫ x : X, g x ∂(μ.comap Subtype.val)| := by
        rw [← hcomap_q_π, ← hcomap_q_μ]
        have htri1 := abs_sub_le
          (∫ x : X, g x * ρk x.1 ∂(π.comap Subtype.val))
          (∫ x : X, eval x.1 q * ρk x.1 ∂(π.comap Subtype.val))
          (∫ x : X, g x ∂(μ.comap Subtype.val))
        have htri2 := abs_sub_le
          (∫ x : X, eval x.1 q * ρk x.1 ∂(π.comap Subtype.val))
          (∫ x : X, eval x.1 q ∂(μ.comap Subtype.val))
          (∫ x : X, g x ∂(μ.comap Subtype.val))
        linarith
    _ < (ε / (3 * M_tot)) * C + ε / 3 + (ε / (3 * M_tot)) * μ.real univ := by linarith
    _ ≤ 2 * ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end ApproximateRecovery

end Papers.arxiv_2308_15318
