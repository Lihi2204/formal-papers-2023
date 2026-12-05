module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
F. Di Tommaso, N. Siar, A. Sommariva, and M. Vianello, "Numerical cubature on scattered data by
adaptive interpolation", arXiv:2307.07203 (v1), https://arxiv.org/abs/2307.07203. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Approximation.SimplexBernstein.PolyApprox
public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import PaperLib.Analysis.Approximation.SimplexBernstein.MultivariateJackson
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Holder.JetBounds

/-!
# Resampled Positive-Interior Cubature and Convex-Body $C^{d,1}$ Taylor Foundations

Section 2 resampled cubature theory of Cavoretto et al. (arXiv:2307.07203v1), together with shared
$s$-variate convex-body geometry, $C^{d,1}(K)$ spaces and seminorms, and sharp within-domain Taylor
remainder bounds supporting moving polynomial interpolation (§2.1) and multinode Shepard (§2.4).

## Main declarations

* Resampled PI cubature (`Papers.arxiv_2307_07203`): `finrank_euclideanPolySubspace_choose_symm`,
  `weightedDomainIntegral`, `weightL1Norm`, `abs_weightedDomainIntegral_le`,
  `weightedDomainIntegral_abs_le`, `weightL1Norm_eq_weightedDomainIntegral_one`, `cubatureEval`,
  `IsPICubatureRule`, `IsPICubatureRule.mono`, `IsPICubatureRule.sum_weights_eq`,
  `IsPICubatureRule.sum_weights_le_weightL1Norm`, `IsPICubatureRule.sum_weights_eq_weightL1Norm`,
  `IsPICubatureRule.pos_card`, `IsPICubatureRule.cubatureEval_interp_exact_of_reproduces`,
  `bestUniformPolyError`, `bestUniformPolyError_eq_mvBestPolyError`,
  `exists_bestUniformPolyApprox`, `weightedDomainIntegral_sub_cubatureEval_split`,
  `weightedDomainIntegral_sub_cubatureEval_three_term`,
  `abs_weightedDomainIntegral_sub_cubatureEval_le_three_term`, `maxNodeInterpError`,
  `abs_weightedDomainIntegral_sub_cubatureEval_le`, `IsJacksonCompactSet`,
  `abs_weightedDomainIntegral_sub_cubatureEval_le_of_isJacksonCompactSet`,
  `exists_bestUniformPolyError_le_of_contDiffOn_open`, `tendsto_bestUniformPolyError_atTop_zero`,
  `eventually_abs_weightedDomainIntegral_sub_cubatureEval_le`, `planarBox`, `boxGaussNodes`,
  `boxGaussWeights`, `isPICubatureRule_boxGauss`, `existsUnique_minNormMomentWeights`.
* Convex bodies and $C^{d,1}(K)$ Taylor remainder (`Papers.arxiv_2307_07203`): `IsConvexBody`,
  `IsConvexBody.closure_interior_eq`, `IsConvexBody.uniqueDiffOn`,
  `IsConvexBody.inter_closedBall`, `isConvexBody_planarBox`, `isConvexBody_closedBall`,
  `multiIndexCoordList`, `multiPartialWithin`, `multiPartialWithin_of_isOpen`,
  `multiPartialWithin_of_mem_interior`, `multiPartialWithin_eq_coordinateDeriv_of_isOpen`,
  `multiPartialWithin_inter_closedBall`, `iteratedFDerivWithin_single_eq_multiPartialWithin`,
  `MemCd1`, `cd1Seminorm`, `abs_multiPartialWithin_sub_le_cd1Seminorm`,
  `MemCd1.mono_inter_closedBall`, `cd1Seminorm_inter_closedBall_le`, `MemCd1.of_contDiffOn_succ`,
  `memCd1_of_mem_euclideanPolySubspace`, `cd1Seminorm_eq_zero_of_mem_euclideanPolySubspace`,
  `taylorPolyWithin`, `taylorPolyWithin_mem_euclideanPolySubspace`, `taylorPolyWithin_self`,
  `abs_sub_taylorPolyWithin_le_cd1`.

## Source correspondence

`main.tex` (arXiv:2307.07203v1):
* Sections 1 & 3 rectangles and LS-CF: `planarBox`, `boxGaussNodes`, `boxGaussWeights`,
  `isPICubatureRule_boxGauss`, `existsUnique_minNormMomentWeights`.
* Section 2:
  `finrank_euclideanPolySubspace_choose_symm`, `weightedDomainIntegral`, `weightL1Norm`,
  `cubatureEval`, `IsPICubatureRule`, `bestUniformPolyError`, `exists_bestUniformPolyApprox`,
  `weightedDomainIntegral_sub_cubatureEval_split`, `maxNodeInterpError`,
  `abs_weightedDomainIntegral_sub_cubatureEval_le`, `IsJacksonCompactSet`,
  `exists_bestUniformPolyError_le_of_contDiffOn_open`,
  `eventually_abs_weightedDomainIntegral_sub_cubatureEval_le`.
* Subsections 2.1 and 2.4: `IsConvexBody`,
  `multiPartialWithin`, `MemCd1`, `cd1Seminorm`, `taylorPolyWithin`,
  `abs_sub_taylorPolyWithin_le_cd1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07203

open MeasureTheory Set Filter Function RadialBasis Quadrature
open Shepard (supNormOn supNormOn_def supNormOn_nonneg abs_le_supNormOn
  iteratedFDeriv_single_eq_coordinateDeriv)
open MvPolynomial (PrincipalLattice polyRestrictionSubmodule bestPolyError evalOnSet evalOnSet_apply
  mem_polyRestrictionSubmodule_iff bestPolyError_def bestPolyError_le_of_mem exists_bestPolyApprox
  exists_poly_approx_of_contDiffOn_holder mem_polyRestrictionSubmodule_iff_exists_polynomialsDegLE)
open scoped BigOperators Topology ContDiff NNReal Polynomial

local notation:max "Euc " s:arg => EuclideanSpace ℝ (Fin s)
local notation:max "Poly " s:arg n:arg => RadialBasis.euclideanPolySubspace s n
local notation:max "Mon " s:arg α:arg => RadialBasis.euclideanMonomial s α
local notation:max "eSingle " j:arg => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Polynomial Space Dimension & Weighted Integrals -/

/-- Dimension of $\mathbb{P}_n(\mathbb{R}^s)$ in symmetric binomial form $\binom{n + s}{s}$. -/
theorem finrank_euclideanPolySubspace_choose_symm (s n : ℕ) :
    Module.finrank ℝ (Poly s n) = (n + s).choose s := by
  rw [finrank_euclideanPolySubspace, Nat.add_comm s n, Nat.choose_symm_add]

section WeightedDefs
variable {s : ℕ} (Ω : Set (Euc s)) (w : Euc s → ℝ)
/-- Weighted integral $I_\Omega(f) = \int_\Omega f(P) w(P)\,dP$ over $\Omega$. -/
noncomputable def weightedDomainIntegral (f : Euc s → ℝ) : ℝ := ∫ P in Ω, f P * w P
theorem weightedDomainIntegral_def (f : Euc s → ℝ) :
    weightedDomainIntegral Ω w f = ∫ P in Ω, f P * w P := rfl
@[simp, grind =] theorem weightedDomainIntegral_zero : weightedDomainIntegral Ω w 0 = 0 := by
  simp [weightedDomainIntegral_def]
@[simp, grind =] theorem weightedDomainIntegral_smul (c : ℝ) (f : Euc s → ℝ) :
    weightedDomainIntegral Ω w (c • f) = c * weightedDomainIntegral Ω w f := by
  simp_rw [weightedDomainIntegral_def, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _
/-- The $L^1$ weight norm $\|w\|_{L^1(\Omega)} = \int_\Omega |w(P)|\,dP$. -/
noncomputable def weightL1Norm : ℝ := ∫ P in Ω, |w P|
theorem weightL1Norm_def : weightL1Norm Ω w = ∫ P in Ω, |w P| := rfl
/-- Nonnegativity of `Quadrature.weightL1Norm`. -/
theorem weightL1Norm_nonneg : 0 ≤ weightL1Norm Ω w := integral_nonneg fun _ ↦ abs_nonneg _
end WeightedDefs

section WeightedProps
variable {s : ℕ} {Ω : Set (Euc s)} {w f g : Euc s → ℝ}
/-- Additivity of `Quadrature.weightedDomainIntegral` on $w$-integrable functions. -/
theorem weightedDomainIntegral_add (hf : IntegrableOn (fun P ↦ f P * w P) Ω)
    (hg : IntegrableOn (fun P ↦ g P * w P) Ω) :
    weightedDomainIntegral Ω w (fun P ↦ f P + g P) =
      weightedDomainIntegral Ω w f + weightedDomainIntegral Ω w g := by
  simp_rw [weightedDomainIntegral_def, add_mul]; exact integral_add hf hg
/-- Subtractivity of `Quadrature.weightedDomainIntegral` on $w$-integrable functions. -/
theorem weightedDomainIntegral_sub (hf : IntegrableOn (fun P ↦ f P * w P) Ω)
    (hg : IntegrableOn (fun P ↦ g P * w P) Ω) :
    weightedDomainIntegral Ω w (fun P ↦ f P - g P) =
      weightedDomainIntegral Ω w f - weightedDomainIntegral Ω w g := by
  simp_rw [weightedDomainIntegral_def, sub_mul]; exact integral_sub hf hg
/-- For $w \ge 0$ on measurable $\Omega$, $\|w\|_{L^1(\Omega)} = I_\Omega(1)$. -/
theorem weightL1Norm_eq_weightedDomainIntegral_one (hΩ : MeasurableSet Ω)
    (hw : ∀ P ∈ Ω, 0 ≤ w P) : weightL1Norm Ω w = weightedDomainIntegral Ω w (fun _ ↦ 1) :=
  setIntegral_congr_fun hΩ fun P hP ↦ by rw [one_mul, abs_of_nonneg (hw P hP)]
/-- Modulus inequality $|I_\Omega(g)| \le I_\Omega(|g|)$ for $w \ge 0$ on measurable $\Omega$. -/
theorem abs_weightedDomainIntegral_le (hw : ∀ P ∈ Ω, 0 ≤ w P) (hΩ : MeasurableSet Ω)
    (g : Euc s → ℝ) : |weightedDomainIntegral Ω w g| ≤ weightedDomainIntegral Ω w (|g ·|) := by
  rw [weightedDomainIntegral_def, weightedDomainIntegral_def, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans_eq <| setIntegral_congr_fun hΩ fun P hP ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw P hP)]
/-- Supremum-norm domination $I_\Omega(|g|) \le \|w\|_{L^1(\Omega)} \|g\|_{\infty, \Omega}$. -/
theorem weightedDomainIntegral_abs_le (hΩ : MeasurableSet Ω) (hw : IntegrableOn w Ω)
    (hbdd : BddAbove ((|g ·|) '' Ω)) :
    weightedDomainIntegral Ω w (|g ·|) ≤ weightL1Norm Ω w * supNormOn Ω g := by
  by_cases hint : IntegrableOn (fun P ↦ |g P| * w P) Ω
  · rw [weightedDomainIntegral_def, weightL1Norm_def, mul_comm, ← integral_const_mul]
    exact setIntegral_mono_on hint (hw.norm.const_mul _) hΩ fun P hP ↦
      (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (abs_le_supNormOn hbdd hP) (abs_nonneg _))
  · rw [weightedDomainIntegral_def, integral_undef hint]
    exact mul_nonneg (weightL1Norm_nonneg Ω w) (supNormOn_nonneg Ω g)
private lemma integrableOn_mul_weight_of_continuousOn (hΩ : IsCompact Ω) (hw : IntegrableOn w Ω)
    (hf : ContinuousOn f Ω) : IntegrableOn (fun P ↦ f P * w P) Ω := by
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn hf
  refine (hw.norm.const_mul C).mono'
    ((hf.aestronglyMeasurable hΩ.isClosed.measurableSet).mul hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ.isClosed.measurableSet] with P hP
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC P hP) (norm_nonneg _)
end WeightedProps

/-! ### 2. Algebraic Cubature Evaluation and Positive-Interior (PI) Rules -/

section CubatureRule
variable {s ν : ℕ} (Ξ : Fin ν → Euc s) (weights : Fin ν → ℝ)
/-- Evaluation $Q(f) = \sum_k w_k f(\Xi_k)$; `cubatureEval Ξ weights Ψ` is $Q_n(\Psi)$. -/
def cubatureEval (f : Euc s → ℝ) : ℝ := ∑ k, weights k * f (Ξ k)
theorem cubatureEval_def (f : Euc s → ℝ) : cubatureEval Ξ weights f = ∑ k, weights k * f (Ξ k) :=
  rfl
@[simp, grind =] theorem cubatureEval_zero : cubatureEval Ξ weights 0 = 0 := by
  simp [cubatureEval_def]
@[simp, grind =] theorem cubatureEval_add (f g : Euc s → ℝ) :
    cubatureEval Ξ weights (f + g) = cubatureEval Ξ weights f + cubatureEval Ξ weights g := by
  simp [cubatureEval_def, mul_add, Finset.sum_add_distrib]
@[simp, grind =] theorem cubatureEval_sub (f g : Euc s → ℝ) :
    cubatureEval Ξ weights (f - g) = cubatureEval Ξ weights f - cubatureEval Ξ weights g := by
  simp [cubatureEval_def, mul_sub, Finset.sum_sub_distrib]
@[simp, grind =] theorem cubatureEval_smul (c : ℝ) (f : Euc s → ℝ) :
    cubatureEval Ξ weights (c • f) = c * cubatureEval Ξ weights f := by
  simp only [cubatureEval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end CubatureRule

/-- Nodal congruence of `Quadrature.cubatureEval`. -/
theorem cubatureEval_congr {s ν : ℕ} {Ξ : Fin ν → Euc s} {weights : Fin ν → ℝ} {f g : Euc s → ℝ}
    (hfg : ∀ k, f (Ξ k) = g (Ξ k)) : cubatureEval Ξ weights f = cubatureEval Ξ weights g :=
  Finset.sum_congr rfl fun k _ ↦ by rw [hfg k]

/-- Positive-Interior (PI) algebraic cubature rule of degree $n$ on $(\Omega, w)$. -/
def IsPICubatureRule (s n : ℕ) (Ω : Set (Euc s)) (w : Euc s → ℝ) {ν : ℕ} (Ξ : Fin ν → Euc s)
    (weights : Fin ν → ℝ) : Prop :=
  (∀ k, 0 < weights k) ∧ (∀ k, Ξ k ∈ interior Ω) ∧
    (∀ p ∈ Poly s n, cubatureEval Ξ weights p = weightedDomainIntegral Ω w p)
theorem isPICubatureRule_def (s n : ℕ) (Ω : Set (Euc s)) (w : Euc s → ℝ) {ν : ℕ}
    (Ξ : Fin ν → Euc s) (weights : Fin ν → ℝ) :
    IsPICubatureRule s n Ω w Ξ weights = ((∀ k, 0 < weights k) ∧ (∀ k, Ξ k ∈ interior Ω) ∧
      (∀ p ∈ Poly s n, cubatureEval Ξ weights p = weightedDomainIntegral Ω w p)) := rfl

section PIRuleProps
variable {s n ν : ℕ} {Ω : Set (Euc s)} {w : Euc s → ℝ} {Ξ : Fin ν → Euc s} {weights : Fin ν → ℝ}
@[simp, grind =] theorem isPICubatureRule_iff :
    IsPICubatureRule s n Ω w Ξ weights ↔ (∀ k, 0 < weights k) ∧ (∀ k, Ξ k ∈ interior Ω) ∧
      (∀ p ∈ Poly s n, cubatureEval Ξ weights p = weightedDomainIntegral Ω w p) := Iff.rfl
/-- Degree monotonicity of `Quadrature.IsPICubatureRule`. -/
theorem IsPICubatureRule.mono {m : ℕ} (h : IsPICubatureRule s n Ω w Ξ weights) (hmn : m ≤ n) :
    IsPICubatureRule s m Ω w Ξ weights :=
  ⟨h.1, h.2.1, fun p hp ↦ h.2.2 p (monotone_euclideanPolySubspace s hmn hp)⟩
/-- Exactness on constants: PI rule weights sum to $I_\Omega(1)$. -/
theorem IsPICubatureRule.sum_weights_eq (h : IsPICubatureRule s n Ω w Ξ weights) :
    ∑ k, weights k = weightedDomainIntegral Ω w (fun _ ↦ 1) := by
  simpa [cubatureEval_def] using h.2.2 (fun _ ↦ 1) (const_mem_euclideanPolySubspace s n 1)
/-- For any weight function $w$, PI rule weights sum to at most $\|w\|_{L^1(\Omega)}$. -/
theorem IsPICubatureRule.sum_weights_le_weightL1Norm (h : IsPICubatureRule s n Ω w Ξ weights) :
    ∑ k, weights k ≤ weightL1Norm Ω w := by
  rw [h.sum_weights_eq, weightedDomainIntegral_def, weightL1Norm_def]
  simp_rw [one_mul]
  exact (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm w)
/-- For $w \ge 0$ on measurable $\Omega$, PI rule weights sum to $\|w\|_{L^1(\Omega)}$. -/
theorem IsPICubatureRule.sum_weights_eq_weightL1Norm (h : IsPICubatureRule s n Ω w Ξ weights)
    (hΩ : MeasurableSet Ω) (hw : ∀ P ∈ Ω, 0 ≤ w P) : ∑ k, weights k = weightL1Norm Ω w := by
  rw [h.sum_weights_eq, weightL1Norm_eq_weightedDomainIntegral_one hΩ hw]
/-- Whenever $0 < I_\Omega(1)$, any PI cubature rule on $(\Omega, w)$ has $\nu > 0$ nodes. -/
theorem IsPICubatureRule.pos_card (h : IsPICubatureRule s n Ω w Ξ weights)
    (hw_pos : 0 < weightedDomainIntegral Ω w (fun _ ↦ 1)) : 0 < ν := by
  by_contra h0; obtain rfl : ν = 0 := Nat.eq_zero_of_not_pos h0
  have hsum := h.sum_weights_eq; simp at hsum; linarith
/-- **Polynomial reproduction transfer** for resampled PI cubature on degree $\min(n, d)$. -/
theorem IsPICubatureRule.cubatureEval_interp_exact_of_reproduces {d : ℕ}
    (hPI : IsPICubatureRule s n Ω w Ξ weights) {interp : (Euc s → ℝ) → Euc s → ℝ}
    (hrepro : ∀ p ∈ Poly s d, ∀ P ∈ interior Ω, interp p P = p P)
    {p : Euc s → ℝ} (hp : p ∈ Poly s (min n d)) :
    cubatureEval Ξ weights (interp p) = weightedDomainIntegral Ω w p := by
  rw [cubatureEval_congr fun k ↦ hrepro p
    (monotone_euclideanPolySubspace s (min_le_right n d) hp) (Ξ k) (hPI.2.1 k)]
  exact hPI.2.2 p (monotone_euclideanPolySubspace s (min_le_left n d) hp)
end PIRuleProps

/-! ### 3. Best Uniform Polynomial Approximation $E_n(f; \Omega)$ -/

section BestPolyDefs
variable (s n : ℕ) (Ω : Set (Euc s)) (f : Euc s → ℝ)
/-- Best uniform polynomial approximation error $E_n(f; \Omega)$ on $\Omega$. -/
noncomputable def bestUniformPolyError : ℝ :=
  sInf (Set.range fun p : Poly s n ↦ supNormOn Ω (fun P ↦ f P - p.1 P))
theorem bestUniformPolyError_def : bestUniformPolyError s n Ω f =
    sInf (Set.range fun p : Poly s n ↦ supNormOn Ω (fun P ↦ f P - p.1 P)) := rfl
/-- Nonnegativity of `Quadrature.bestUniformPolyError`. -/
theorem bestUniformPolyError_nonneg : 0 ≤ bestUniformPolyError s n Ω f :=
  Real.sInf_nonneg <| by rintro _ ⟨_, rfl⟩; exact supNormOn_nonneg _ _
end BestPolyDefs

/-- Upper bound on $E_n(f; \Omega)$ by any $p \in \mathbb{P}_n(\mathbb{R}^s)$. -/
theorem bestUniformPolyError_le_of_mem {s n : ℕ} (Ω : Set (Euc s)) (f : Euc s → ℝ) {p : Euc s → ℝ}
    (hp : p ∈ Poly s n) : bestUniformPolyError s n Ω f ≤ supNormOn Ω (fun P ↦ f P - p P) :=
  csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact supNormOn_nonneg _ _⟩ ⟨⟨p, hp⟩, rfl⟩
/-- Antitonicity of $E_n(f; \Omega)$ in the degree $n$. -/
theorem bestUniformPolyError_antitone (s : ℕ) (Ω : Set (Euc s)) (f : Euc s → ℝ) :
    Antitone (fun n ↦ bestUniformPolyError s n Ω f) := fun _ _ hmn ↦
  le_csInf (Set.range_nonempty _) <| by
    rintro _ ⟨p, rfl⟩
    exact bestUniformPolyError_le_of_mem Ω f (monotone_euclideanPolySubspace s hmn p.2)
/-- Vanishing of $E_n(f; \Omega)$ on `RadialBasis.euclideanPolySubspace s n`. -/
theorem bestUniformPolyError_eq_zero_of_mem {s n : ℕ} (Ω : Set (Euc s)) {f : Euc s → ℝ}
    (hf : f ∈ Poly s n) : bestUniformPolyError s n Ω f = 0 := by
  refine le_antisymm ((bestUniformPolyError_le_of_mem Ω f hf).trans ?_)
    (bestUniformPolyError_nonneg s n Ω f)
  rw [supNormOn_def]; rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le (hne.image _) <| by rintro _ ⟨_, -, rfl⟩; simp

private lemma euclideanPolySubspace_eq_polynomialsDegLE (s n : ℕ) :
    Poly s n = TauCeti.polynomialsDegLE (Fin s) n := by
  classical
  have : FiniteDimensional ℝ (TauCeti.polynomialsDegLE (Fin s) n) := inferInstance
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [euclideanPolySubspace_def, Submodule.span_le]; rintro _ ⟨α, rfl⟩
    let m₀ : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm α.1
    refine (TauCeti.mem_polynomialsDegLE_iff (Fin s)).mpr ⟨MvPolynomial.monomial m₀ 1,
      (MvPolynomial.totalDegree_monomial_le _ _).trans
        (by simpa [m₀, Finsupp.sum_fintype] using α.2), funext fun x ↦ ?_⟩
    simp only [TauCeti.polynomialEvalₗ_apply, MvPolynomial.eval_monomial, one_mul,
      euclideanMonomial_def, m₀]
    exact Finsupp.prod_fintype m₀ (fun j e ↦ (x j) ^ e) (fun j ↦ pow_zero (x j))
  · rw [finrank_euclideanPolySubspace_choose_symm, TauCeti.finrank_polynomialsDegLE,
      Fintype.card_fin]

private lemma supNormOn_eq_norm_of_nonempty {s : ℕ} {Ω : Set (Euc s)} [CompactSpace Ω]
    (hne : Ω.Nonempty) {g : Euc s → ℝ} (G : C(Ω, ℝ)) (hG : ∀ x : Ω, G x = g x.1) :
    supNormOn Ω g = ‖G‖ := by
  have hΩ : IsCompact Ω := isCompact_iff_compactSpace.mpr inferInstance
  have hg : ContinuousOn g Ω := continuousOn_iff_continuous_domRestrict.mpr (G.continuous.congr hG)
  have hbdd : BddAbove ((|g ·|) '' Ω) := (hΩ.image_of_continuousOn hg.abs).bddAbove
  refine le_antisymm ?_ ((ContinuousMap.norm_le G (supNormOn_nonneg Ω g)).mpr fun x ↦ by
    rw [Real.norm_eq_abs, hG x]; exact abs_le_supNormOn hbdd x.2)
  rw [supNormOn_def]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩; simpa [Real.norm_eq_abs, hG ⟨x, hx⟩] using G.norm_coe_le_norm ⟨x, hx⟩

private lemma supNormOn_eq_norm {s : ℕ} {Ω : Set (Euc s)} [CompactSpace Ω] {g : Euc s → ℝ}
    (G : C(Ω, ℝ)) (hG : ∀ x : Ω, G x = g x.1) : supNormOn Ω g = ‖G‖ := by
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · rw [supNormOn_def]; simp only [Set.image_empty, Real.sSup_empty]
    exact le_antisymm (norm_nonneg G) ((ContinuousMap.norm_le G le_rfl).mpr fun x ↦ x.2.elim).ge
  · exact supNormOn_eq_norm_of_nonempty hne G hG

/-- Bridge between `Quadrature.bestUniformPolyError` and `MvPolynomial.bestPolyError`. -/
theorem bestUniformPolyError_eq_mvBestPolyError (s n : ℕ) (Ω : Set (Euc s)) [CompactSpace Ω]
    {f : Euc s → ℝ} (hf : ContinuousOn f Ω) :
    bestUniformPolyError s n Ω f = bestPolyError Ω n ⟨Ω.domRestrict f, hf.domRestrict⟩ := by
  let F : C(Ω, ℝ) := ⟨Ω.domRestrict f, hf.domRestrict⟩
  rw [bestUniformPolyError_def, bestPolyError_def]
  have h0 : (polyRestrictionSubmodule Ω n : Set C(Ω, ℝ)).Nonempty :=
    ⟨0, (polyRestrictionSubmodule Ω n).zero_mem⟩
  refine le_antisymm ((Metric.le_infDist h0).mpr fun P hP ↦ ?_) (le_csInf (Set.range_nonempty _) ?_)
  · rw [dist_eq_norm]
    obtain ⟨p, hp, hpP⟩ := mem_polyRestrictionSubmodule_iff_exists_polynomialsDegLE.mp hP
    rw [← euclideanPolySubspace_eq_polynomialsDegLE] at hp
    have hEq := supNormOn_eq_norm (g := fun x ↦ f x - p x) (F - P) fun x ↦ by simp [F, ← hpP x]
    exact hEq ▸ csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact supNormOn_nonneg _ _⟩ ⟨⟨p, hp⟩, rfl⟩
  · rintro _ ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨q, hq, rfl⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin s)).mp
      (euclideanPolySubspace_eq_polynomialsDegLE s n ▸ hp)
    have hQ : evalOnSet Ω q ∈ polyRestrictionSubmodule Ω n :=
      mem_polyRestrictionSubmodule_iff.mpr ⟨q, hq, rfl⟩
    change _ ≤ supNormOn Ω (fun P ↦ f P - TauCeti.polynomialEvalₗ (Fin s) q P)
    rw [supNormOn_eq_norm (F - evalOnSet Ω q) fun x ↦ by simp [F]]
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hQ

/-- **Attainment of best uniform polynomial approximation** on compact domains. -/
theorem exists_bestUniformPolyApprox {s n : ℕ} {Ω : Set (Euc s)} (hΩ : IsCompact Ω)
    {f : Euc s → ℝ} (hf : ContinuousOn f Ω) :
    ∃ p ∈ Poly s n, supNormOn Ω (fun P ↦ f P - p P) = bestUniformPolyError s n Ω f := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  let F : C(Ω, ℝ) := ⟨Ω.domRestrict f, hf.domRestrict⟩
  obtain ⟨P, hP_mem, hP_norm⟩ := exists_bestPolyApprox Ω n F
  obtain ⟨p, hp, hpP⟩ := mem_polyRestrictionSubmodule_iff_exists_polynomialsDegLE.mp hP_mem
  refine ⟨p, euclideanPolySubspace_eq_polynomialsDegLE s n ▸ hp, ?_⟩
  rw [supNormOn_eq_norm (F - P) (fun x ↦ by simp [F, ← hpP x]), hP_norm,
    bestUniformPolyError_eq_mvBestPolyError s n Ω hf]

/-! ### 4. Four-Term Split and Main Resampled Cubature Estimate -/

/-- Exact four-term telescoping split for $I_\Omega(f) - Q_n(\Psi)$. -/
theorem weightedDomainIntegral_sub_cubatureEval_split {s ν : ℕ} (Ω : Set (Euc s)) (w : Euc s → ℝ)
    (Ξ : Fin ν → Euc s) (weights : Fin ν → ℝ) (f p Ψ : Euc s → ℝ) :
    weightedDomainIntegral Ω w f - cubatureEval Ξ weights Ψ =
      (weightedDomainIntegral Ω w f - weightedDomainIntegral Ω w p) +
        (weightedDomainIntegral Ω w p - cubatureEval Ξ weights p) +
        (cubatureEval Ξ weights p - cubatureEval Ξ weights f) +
        (cubatureEval Ξ weights f - cubatureEval Ξ weights Ψ) := by ring

section NodeErrorDefs
variable {s ν : ℕ} (hν : 0 < ν) (Ξ : Fin ν → Euc s) (f Ψ : Euc s → ℝ)
/-- Maximum pointwise node interpolation error $\max_{k} |f(\Xi_k) - \Psi(\Xi_k)|$. -/
noncomputable def maxNodeInterpError : ℝ :=
  (Finset.univ : Finset (Fin ν)).sup' ⟨⟨0, hν⟩, Finset.mem_univ _⟩ (fun k ↦ |f (Ξ k) - Ψ (Ξ k)|)
theorem maxNodeInterpError_def : maxNodeInterpError hν Ξ f Ψ =
    (Finset.univ : Finset (Fin ν)).sup' ⟨⟨0, hν⟩, Finset.mem_univ _⟩
      (fun k ↦ |f (Ξ k) - Ψ (Ξ k)|) := rfl
/-- Nonnegativity of `Quadrature.maxNodeInterpError`. -/
theorem maxNodeInterpError_nonneg : 0 ≤ maxNodeInterpError hν Ξ f Ψ :=
  (abs_nonneg (f (Ξ ⟨0, hν⟩) - Ψ (Ξ ⟨0, hν⟩))).trans
    (Finset.le_sup' (fun k : Fin ν ↦ |f (Ξ k) - Ψ (Ξ k)|) (Finset.mem_univ ⟨0, hν⟩))
/-- Pointwise bound $|f(\Xi_k) - \Psi(\Xi_k)| \le \mathrm{maxNodeInterpError}$. -/
theorem abs_sub_le_maxNodeInterpError (k : Fin ν) :
    |f (Ξ k) - Ψ (Ξ k)| ≤ maxNodeInterpError hν Ξ f Ψ :=
  Finset.le_sup' (fun j : Fin ν ↦ |f (Ξ j) - Ψ (Ξ j)|) (Finset.mem_univ k)
@[simp, grind =] theorem maxNodeInterpError_le_iff (C : ℝ) :
    maxNodeInterpError hν Ξ f Ψ ≤ C ↔ ∀ k, |f (Ξ k) - Ψ (Ξ k)| ≤ C :=
  (Finset.sup'_le_iff _ _).trans ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩
end NodeErrorDefs

section CubatureError
variable {s n ν : ℕ} {Ω : Set (Euc s)} {w : Euc s → ℝ} {Ξ : Fin ν → Euc s} {weights : Fin ν → ℝ}

/-- Three-term error identity for a degree-$n$ PI rule and $p \in \mathbb{P}_n(\mathbb{R}^s)$. -/
theorem weightedDomainIntegral_sub_cubatureEval_three_term
    (hPI : IsPICubatureRule s n Ω w Ξ weights) (f : Euc s → ℝ) {p : Euc s → ℝ} (hp : p ∈ Poly s n)
    (Ψ : Euc s → ℝ) : weightedDomainIntegral Ω w f - cubatureEval Ξ weights Ψ =
      (weightedDomainIntegral Ω w f - weightedDomainIntegral Ω w p) +
        (cubatureEval Ξ weights p - cubatureEval Ξ weights f) +
        (cubatureEval Ξ weights f - cubatureEval Ξ weights Ψ) := by
  rw [weightedDomainIntegral_sub_cubatureEval_split Ω w Ξ weights f p Ψ, hPI.2.2 p hp]; ring

/-- Three-term modulus bound for resampled PI cubature. -/
theorem abs_weightedDomainIntegral_sub_cubatureEval_le_three_term (hΩ : IsCompact Ω)
    (hw : IntegrableOn w Ω) (hw_nonneg : ∀ P ∈ Ω, 0 ≤ w P) {f : Euc s → ℝ} (hf : ContinuousOn f Ω)
    (hPI : IsPICubatureRule s n Ω w Ξ weights) {p : Euc s → ℝ} (hp : p ∈ Poly s n)
    (Ψ : Euc s → ℝ) : |weightedDomainIntegral Ω w f - cubatureEval Ξ weights Ψ| ≤
      weightedDomainIntegral Ω w (fun P ↦ |f P - p P|) +
        cubatureEval Ξ weights (fun P ↦ |p P - f P|) +
        cubatureEval Ξ weights (fun P ↦ |f P - Ψ P|) := by
  have hfw := integrableOn_mul_weight_of_continuousOn hΩ hw hf
  have hpw := integrableOn_mul_weight_of_continuousOn hΩ hw
    (continuous_of_mem_euclideanPolySubspace hp).continuousOn
  rw [weightedDomainIntegral_sub_cubatureEval_three_term hPI f hp Ψ,
    ← weightedDomainIntegral_sub hfw hpw, ← cubatureEval_sub, ← cubatureEval_sub]
  have hq : ∀ g : Euc s → ℝ, |cubatureEval Ξ weights g| ≤ cubatureEval Ξ weights (|g ·|) :=
    fun g ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun k _ ↦ by
      rw [abs_mul, abs_of_pos (hPI.1 k)]
  exact (abs_add_three _ _ _).trans (add_le_add_three
    (abs_weightedDomainIntegral_le hw_nonneg hΩ.isClosed.measurableSet _) (hq (p - f)) (hq (f - Ψ)))

/-- **Main Resampled Cubature Error Estimate**: for any compact $\Omega$,
integrable weight $w$, $f \in C(\Omega)$, and degree-$n$ PI rule, $|I_\Omega(f) - Q_n(\Psi)| \le
\|w\|_{L^1(\Omega)} (2 E_n(f; \Omega) + \max_k |f(\Xi_k) - \Psi(\Xi_k)|)$. -/
theorem abs_weightedDomainIntegral_sub_cubatureEval_le (hΩ : IsCompact Ω) (hw : IntegrableOn w Ω)
    {f : Euc s → ℝ} (hf : ContinuousOn f Ω) (hν : 0 < ν)
    (hPI : IsPICubatureRule s n Ω w Ξ weights) (Ψ : Euc s → ℝ) :
    |weightedDomainIntegral Ω w f - cubatureEval Ξ weights Ψ| ≤
      weightL1Norm Ω w * (2 * bestUniformPolyError s n Ω f + maxNodeInterpError hν Ξ f Ψ) := by
  obtain ⟨p, hp_mem, hp_err⟩ := exists_bestUniformPolyApprox hΩ hf
  have hp_cont : ContinuousOn p Ω := (continuous_of_mem_euclideanPolySubspace hp_mem).continuousOn
  have hfw := integrableOn_mul_weight_of_continuousOn hΩ hw hf
  have hpw := integrableOn_mul_weight_of_continuousOn hΩ hw hp_cont
  have hsub_int := integrableOn_mul_weight_of_continuousOn hΩ hw (hf.sub hp_cont)
  have hbdd : BddAbove ((fun P ↦ |f P - p P|) '' Ω) :=
    (hΩ.image_of_continuousOn (hf.sub hp_cont).abs).bddAbove
  have h1 : |weightedDomainIntegral Ω w (fun P ↦ f P - p P)| ≤
      weightL1Norm Ω w * bestUniformPolyError s n Ω f := by
    rw [← hp_err, weightedDomainIntegral_def, weightL1Norm_def, mul_comm, ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hsub_int.norm (hw.norm.const_mul _) hΩ.isClosed.measurableSet
        fun P hP ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_le_supNormOn hbdd hP) (abs_nonneg _)
  have hcub_le : ∀ (g : Euc s → ℝ) {C : ℝ}, 0 ≤ C → (∀ k, |g (Ξ k)| ≤ C) →
      |cubatureEval Ξ weights g| ≤ weightL1Norm Ω w * C := fun g {C} hC hg ↦ by
    rw [cubatureEval_def]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans
      (mul_le_mul_of_nonneg_right hPI.sum_weights_le_weightL1Norm hC)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [abs_mul, abs_of_pos (hPI.1 k)]
    exact mul_le_mul_of_nonneg_left (hg k) (hPI.1 k).le
  have h2 : |cubatureEval Ξ weights (p - f)| ≤
      weightL1Norm Ω w * bestUniformPolyError s n Ω f :=
    hcub_le (p - f) (bestUniformPolyError_nonneg s n Ω f) fun k ↦ by
      rw [Pi.sub_apply, abs_sub_comm, ← hp_err]
      exact abs_le_supNormOn hbdd (interior_subset (hPI.2.1 k))
  have h3 : |cubatureEval Ξ weights (f - Ψ)| ≤ weightL1Norm Ω w * maxNodeInterpError hν Ξ f Ψ :=
    hcub_le (f - Ψ) (maxNodeInterpError_nonneg hν Ξ f Ψ) fun k ↦
      abs_sub_le_maxNodeInterpError hν Ξ f Ψ k
  rw [weightedDomainIntegral_sub_cubatureEval_three_term hPI f hp_mem Ψ,
    ← weightedDomainIntegral_sub hfw hpw, ← cubatureEval_sub, ← cubatureEval_sub]
  linarith [abs_add_three (weightedDomainIntegral Ω w (fun P ↦ f P - p P))
    (cubatureEval Ξ weights (p - f)) (cubatureEval Ξ weights (f - Ψ))]
end CubatureError

/-! ### 5. Jackson Compact Sets, Multivariate Jackson Rate, and Asymptotic Stagnation -/

/-- Jackson compact set: compact $\Omega$ where $f \in C^{k_j}(\Omega)$ implies
$E_n(f; \Omega) \le c_j n^{-j}$. -/
def IsJacksonCompactSet {s : ℕ} (Ω : Set (Euc s)) : Prop :=
  IsCompact Ω ∧ ∀ j : ℕ, ∃ k : ℕ, 0 < k ∧
    ∀ f : Euc s → ℝ, ContDiffOn ℝ k f Ω →
      ∃ c ≥ 0, ∀ n : ℕ, 1 ≤ n → bestUniformPolyError s n Ω f ≤ c / (n : ℝ) ^ j
theorem isJacksonCompactSet_def {s : ℕ} (Ω : Set (Euc s)) :
    IsJacksonCompactSet Ω = (IsCompact Ω ∧ ∀ j : ℕ, ∃ k : ℕ, 0 < k ∧
      ∀ f : Euc s → ℝ, ContDiffOn ℝ k f Ω →
        ∃ c ≥ 0, ∀ n : ℕ, 1 ≤ n → bestUniformPolyError s n Ω f ≤ c / (n : ℝ) ^ j) := rfl
@[simp, grind =] theorem isJacksonCompactSet_iff {s : ℕ} {Ω : Set (Euc s)} :
    IsJacksonCompactSet Ω ↔ IsCompact Ω ∧ ∀ j : ℕ, ∃ k : ℕ, 0 < k ∧
      ∀ f : Euc s → ℝ, ContDiffOn ℝ k f Ω →
        ∃ c ≥ 0, ∀ n : ℕ, 1 ≤ n → bestUniformPolyError s n Ω f ≤ c / (n : ℝ) ^ j := Iff.rfl

/-- Resampled cubature error bound on a Jackson compact set $\Omega$ for any integrable weight
$w$. -/
theorem abs_weightedDomainIntegral_sub_cubatureEval_le_of_isJacksonCompactSet {s : ℕ}
    {Ω : Set (Euc s)} (hJ : IsJacksonCompactSet Ω) (j : ℕ) :
    ∃ k : ℕ, 0 < k ∧ ∀ f : Euc s → ℝ, ContDiffOn ℝ k f Ω →
      ∃ c ≥ 0, ∀ {n ν : ℕ}, 1 ≤ n → ∀ (hν : 0 < ν) {w : Euc s → ℝ}, IntegrableOn w Ω →
        ∀ {Ξ : Fin ν → Euc s} {weights : Fin ν → ℝ},
          IsPICubatureRule s n Ω w Ξ weights → ∀ Ψ : Euc s → ℝ,
            |weightedDomainIntegral Ω w f - cubatureEval Ξ weights Ψ| ≤
              weightL1Norm Ω w * (2 * (c / (n : ℝ) ^ j) + maxNodeInterpError hν Ξ f Ψ) := by
  obtain ⟨hΩ, hrate⟩ := hJ; obtain ⟨k, hk_pos, hk⟩ := hrate j
  refine ⟨k, hk_pos, fun f hf ↦ ?_⟩; obtain ⟨c, hc0, hc⟩ := hk f hf
  refine ⟨c, hc0, fun {n ν} hn hν {w} hw {Ξ weights} hPI Ψ ↦
    (abs_weightedDomainIntegral_sub_cubatureEval_le hΩ hw hf.continuousOn hν hPI Ψ).trans ?_⟩
  have hle := hc n hn; have hw0 := weightL1Norm_nonneg Ω w; gcongr

/-- **Open-neighborhood multivariate Jackson bound**: $E_n(f; \Omega) \le c / n^{j+1}$ for
$f \in C^{j+1}(U)$ on open $U \supseteq \Omega$. -/
theorem exists_bestUniformPolyError_le_of_contDiffOn_open {s j : ℕ} {Ω U : Set (Euc s)}
    (hΩ : IsCompact Ω) (hU : IsOpen U) (hΩU : Ω ⊆ U) {f : Euc s → ℝ}
    (hf : ContDiffOn ℝ (j + 1) f U) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → bestUniformPolyError s n Ω f ≤ c / (n : ℝ) ^ (j + 1) := by
  have hcont_d (m : ℕ) (hm : m ≤ j + 1) : ContinuousOn (iteratedFDeriv ℝ m f) U :=
    (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hU.uniqueDiffOn).congr
      fun _ hy ↦ (iteratedFDerivWithin_of_isOpen m hU hy).symm
  have hloc : ∀ x ∈ Ω, ∃ r > 0, ∃ L : ℝ≥0,
      HolderOnWith L 1 (iteratedFDeriv ℝ j f) (Metric.ball x r) := fun x hx ↦ by
    obtain ⟨r, hr_pos, hrU⟩ := Metric.isOpen_iff.mp hU x (hΩU hx)
    have hcb := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hrU
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
      ((hcont_d j (Nat.le_succ j)).mono hcb)
    obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
      ((hcont_d (j + 1) le_rfl).mono hcb)
    exact ⟨r / 2, half_pos hr_pos, M₂.toNNReal + 2 * M₁.toNNReal,
      (hf.mono (Metric.ball_subset_closedBall.trans hcb)).holderOnWith_iteratedFDeriv_of_lt
        Metric.isOpen_ball (convex_ball x (r / 2)) (Nat.lt_succ_self j) le_rfl
        (fun y hy ↦ (hM₁ y (Metric.ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal _))
        (fun y hy ↦ (hM₂ y (Metric.ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal _))⟩
  obtain ⟨δ, hδ_pos, L, -, hL, -⟩ := hΩ.exists_holderOnWith_thickening_and_norm_le hloc
  let V : Set (Euc s) := U ∩ Metric.thickening δ Ω
  have hLV : HolderOnWith L 1 (iteratedFDeriv ℝ j f) V := hL.mono Set.inter_subset_right
  obtain ⟨C, hC_pos, hC⟩ := exists_poly_approx_of_contDiffOn_holder (a := j) (α := 1)
    zero_lt_one le_rfl hΩ (hf.of_le (by exact_mod_cast Nat.le_succ j))
    ⟨V, hU.inter Metric.isOpen_thickening,
      fun x hx ↦ ⟨hΩU hx, Metric.self_subset_thickening hδ_pos Ω hx⟩, Set.inter_subset_left,
      L, L.coe_nonneg, fun x hx y hy ↦ by simpa [dist_eq_norm] using hLV.dist_le hx hy⟩
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩; obtain ⟨P, hP_deg, hP_err⟩ := hC n hn
  have hp_mem : TauCeti.polynomialEvalₗ (Fin s) P ∈ Poly s n := by
    rw [euclideanPolySubspace_eq_polynomialsDegLE]
    exact (TauCeti.polynomialEvalₗ_mem_polynomialsDegLE_iff (Fin s) n P).mpr hP_deg
  have hrpow : C * (n : ℝ) ^ (-((j : ℝ) + 1)) = C / (n : ℝ) ^ (j + 1) := by
    rw [show ((j : ℝ) + 1) = ((j + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, div_eq_mul_inv]
  refine (bestUniformPolyError_le_of_mem Ω f hp_mem).trans ?_; rw [supNormOn_def, ← hrpow]
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.image_empty, Real.sSup_empty]; positivity
  · exact csSup_le (hne.image _) <| by
      rintro _ ⟨x, hx, rfl⟩; simpa [TauCeti.polynomialEvalₗ_apply] using hP_err x hx

/-- Uniform convergence $E_n(f; \Omega) \to 0$ as $n \to \infty$ for $f \in C(\Omega)$. -/
theorem tendsto_bestUniformPolyError_atTop_zero {s : ℕ} {Ω : Set (Euc s)} (hΩ : IsCompact Ω)
    {f : Euc s → ℝ} (hf : ContinuousOn f Ω) :
    Tendsto (fun n ↦ bestUniformPolyError s n Ω f) atTop (𝓝 0) := by
  have : CompactSpace Ω := isCompact_iff_compactSpace.mp hΩ
  let F : C(Ω, ℝ) := ⟨Ω.domRestrict f, hf.domRestrict⟩
  have hsep : (evalOnSet Ω).range.SeparatesPoints := fun x y hxy ↦ by
    have hcoord : ∃ i : Fin s, x.1 i ≠ y.1 i := by
      by_contra hall; push Not at hall; exact hxy (Subtype.ext (PiLp.ext hall))
    obtain ⟨i, hi⟩ := hcoord
    exact ⟨evalOnSet Ω (MvPolynomial.X i),
      ⟨evalOnSet Ω (MvPolynomial.X i), AlgHom.mem_range_self (evalOnSet Ω) _, rfl⟩,
      by simpa [evalOnSet_apply] using hi⟩
  have hdense : F ∈ (evalOnSet Ω).range.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep]; trivial
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨_, ⟨q, rfl⟩, hFq⟩ := Metric.mem_closure_iff.mp hdense ε hε
  refine ⟨q.totalDegree, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (bestUniformPolyError_nonneg s n Ω f)]
  refine ((bestUniformPolyError_antitone s Ω f hn).trans ?_).trans_lt
    (by simpa [dist_eq_norm] using hFq)
  dsimp only; rw [bestUniformPolyError_eq_mvBestPolyError s q.totalDegree Ω hf]
  exact bestPolyError_le_of_mem F (mem_polyRestrictionSubmodule_iff.mpr ⟨q, le_rfl, rfl⟩)

/-- **Asymptotic cubature error stagnation as $n \to \infty$**: for any compact $\Omega$,
integrable weight $w$, and $f \in C(\Omega)$, the node interpolation error asymptotically dominates
the resampled PI cubature error. -/
theorem eventually_abs_weightedDomainIntegral_sub_cubatureEval_le {s : ℕ} {Ω : Set (Euc s)}
    (hΩ : IsCompact Ω) {w : Euc s → ℝ} (hw : IntegrableOn w Ω) {f : Euc s → ℝ}
    (hf : ContinuousOn f Ω) {ν : ℕ → ℕ} (hν : ∀ n, 0 < ν n) {Ξ : ∀ n, Fin (ν n) → Euc s}
    {weights : ∀ n, Fin (ν n) → ℝ} (hPI : ∀ n, IsPICubatureRule s n Ω w (Ξ n) (weights n))
    (Ψ : Euc s → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, |weightedDomainIntegral Ω w f - cubatureEval (Ξ n) (weights n) Ψ| ≤
      weightL1Norm Ω w * maxNodeInterpError (hν n) (Ξ n) f Ψ + ε := by
  have htend : Tendsto (fun n ↦ 2 * weightL1Norm Ω w * bestUniformPolyError s n Ω f) atTop
      (𝓝 0) := by
    simpa using (tendsto_bestUniformPolyError_atTop_zero hΩ hf).const_mul (2 * weightL1Norm Ω w)
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn
  linarith [abs_weightedDomainIntegral_sub_cubatureEval_le hΩ hw hf (hν n) (hPI n) Ψ]

/-! ### 6. Constructive 2D Gauss--Legendre PI Rules on Rectangles and LS-CF Baseline -/

section BoxGaussDefs
variable (M : ℕ) (a₀ b₀ a₁ b₁ : ℝ) (k : Fin ((M + 1) * (M + 1)))
/-- Planar axis-aligned rectangle $[a_0, b_0] \times [a_1, b_1] \subset \mathbb{R}^2$. -/
def planarBox : Set (Euc 2) := {P | P 0 ∈ Set.Icc a₀ b₀ ∧ P 1 ∈ Set.Icc a₁ b₁}
theorem planarBox_def : planarBox a₀ b₀ a₁ b₁ = {P | P 0 ∈ Set.Icc a₀ b₀ ∧ P 1 ∈ Set.Icc a₁ b₁} :=
  rfl
/-- Tensor-product $(M + 1)^2$-node Gauss--Legendre nodes on $[a_0, b_0] \times [a_1, b_1]$. -/
noncomputable def boxGaussNodes : Euc 2 :=
  WithLp.toLp 2 ![a₀ + (b₀ - a₀) * gaussLegendreUnitNodes M (finProdFinEquiv.symm k).1,
    a₁ + (b₁ - a₁) * gaussLegendreUnitNodes M (finProdFinEquiv.symm k).2]
theorem boxGaussNodes_def : boxGaussNodes M a₀ b₀ a₁ b₁ k =
    WithLp.toLp 2 ![a₀ + (b₀ - a₀) * gaussLegendreUnitNodes M (finProdFinEquiv.symm k).1,
      a₁ + (b₁ - a₁) * gaussLegendreUnitNodes M (finProdFinEquiv.symm k).2] := rfl
@[simp, grind =] theorem boxGaussNodes_apply_zero : boxGaussNodes M a₀ b₀ a₁ b₁ k 0 =
    a₀ + (b₀ - a₀) * gaussLegendreUnitNodes M (finProdFinEquiv.symm k).1 := rfl
@[simp, grind =] theorem boxGaussNodes_apply_one : boxGaussNodes M a₀ b₀ a₁ b₁ k 1 =
    a₁ + (b₁ - a₁) * gaussLegendreUnitNodes M (finProdFinEquiv.symm k).2 := rfl
/-- Tensor-product $(M + 1)^2$-node Gauss--Legendre weights on $[a_0, b_0] \times [a_1, b_1]$. -/
noncomputable def boxGaussWeights : ℝ :=
  ((b₀ - a₀) * (gaussLegendreUnitRule M).weights (finProdFinEquiv.symm k).1) *
    ((b₁ - a₁) * (gaussLegendreUnitRule M).weights (finProdFinEquiv.symm k).2)
theorem boxGaussWeights_def : boxGaussWeights M a₀ b₀ a₁ b₁ k =
    ((b₀ - a₀) * (gaussLegendreUnitRule M).weights (finProdFinEquiv.symm k).1) *
      ((b₁ - a₁) * (gaussLegendreUnitRule M).weights (finProdFinEquiv.symm k).2) := rfl
end BoxGaussDefs

@[simp, grind =] theorem mem_planarBox_iff {a₀ b₀ a₁ b₁ : ℝ} {P : Euc 2} :
    P ∈ planarBox a₀ b₀ a₁ b₁ ↔ P 0 ∈ Set.Icc a₀ b₀ ∧ P 1 ∈ Set.Icc a₁ b₁ := Iff.rfl

theorem isCompact_planarBox (a₀ b₀ a₁ b₁ : ℝ) : IsCompact (planarBox a₀ b₀ a₁ b₁) := by
  let φ : ℝ × ℝ → Euc 2 := fun z ↦ WithLp.toLp 2 ![z.1, z.2]
  have hφ : Continuous φ := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have heq : planarBox a₀ b₀ a₁ b₁ = φ '' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) := by
    ext P; refine ⟨fun ⟨h0, h1⟩ ↦ ⟨(P 0, P 1), ⟨h0, h1⟩, PiLp.ext fun i ↦ ?_⟩, ?_⟩
    · fin_cases i <;> rfl
    · rintro ⟨⟨_, _⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy⟩
  exact heq ▸ (isCompact_Icc.prod isCompact_Icc).image hφ

private lemma setIntegral_planarBox_monomial {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁)
    (e₀ e₁ : ℕ) : ∫ P in planarBox a₀ b₀ a₁ b₁, (P 0) ^ e₀ * (P 1) ^ e₁ =
      (∫ x in a₀..(a₀ + (b₀ - a₀)), x ^ e₀) * (∫ y in a₁..(a₁ + (b₁ - a₁)), y ^ e₁) := by
  let e : (ℝ × ℝ) ≃ᵐ Euc 2 :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))
  have hpre : e ⁻¹' planarBox a₀ b₀ a₁ b₁ = Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁ := by
    ext ⟨x, y⟩
    change x ∈ Set.Icc a₀ b₀ ∧ y ∈ Set.Icc a₁ b₁ ↔ x ∈ Set.Icc a₀ b₀ ∧ y ∈ Set.Icc a₁ b₁; rfl
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun P : Euc 2 ↦ (P 0) ^ e₀ * (P 1) ^ e₁) (planarBox a₀ b₀ a₁ b₁), hpre]
  simp_rw [show ∀ z : ℝ × ℝ, (e z 0) ^ e₀ * (e z 1) ^ e₁ = z.1 ^ e₀ * z.2 ^ e₁ from
    fun ⟨_, _⟩ ↦ rfl]
  have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : ℝ ↦ x ^ e₀) (fun y : ℝ ↦ y ^ e₁) (Set.Icc a₀ b₀) (Set.Icc a₁ b₁)
  change ∫ z in Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁, z.1 ^ e₀ * z.2 ^ e₁ ∂(volume.prod volume) = _
  rw [hprod, add_sub_cancel, add_sub_cancel, intervalIntegral.integral_of_le ha₀.le,
    intervalIntegral.integral_of_le ha₁.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma cubatureEval_eq_weightedDomainIntegral_of_monomial {s n ν : ℕ} {Ω : Set (Euc s)}
    (hΩ : IsCompact Ω) {w : Euc s → ℝ} (hw : IntegrableOn w Ω) {Ξ : Fin ν → Euc s}
    {weights : Fin ν → ℝ} (hmon : ∀ α : PrincipalLattice s n,
      cubatureEval Ξ weights (Mon s α.1) = weightedDomainIntegral Ω w (Mon s α.1))
    {p : Euc s → ℝ} (hp : p ∈ Poly s n) :
    cubatureEval Ξ weights p = weightedDomainIntegral Ω w p := by
  induction hp using Submodule.span_induction with
  | mem _ hu => obtain ⟨α, rfl⟩ := hu; exact hmon α
  | zero => rw [cubatureEval_zero, weightedDomainIntegral_zero]
  | add u v hu hv ihu ihv =>
    rw [cubatureEval_add, ihu, ihv]
    exact (weightedDomainIntegral_add
      (integrableOn_mul_weight_of_continuousOn hΩ hw
        (continuous_of_mem_euclideanPolySubspace hu).continuousOn)
      (integrableOn_mul_weight_of_continuousOn hΩ hw
        (continuous_of_mem_euclideanPolySubspace hv).continuousOn)).symm
  | smul c _ _ ihu => rw [cubatureEval_smul, ihu, weightedDomainIntegral_smul]

/-- **Constructive 2D Gauss--Legendre PI Cubature Rule** of degree $2 M + 1$ on rectangles. -/
theorem isPICubatureRule_boxGauss (M : ℕ) {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) :
    IsPICubatureRule 2 (2 * M + 1) (planarBox a₀ b₀ a₁ b₁) (fun _ ↦ 1)
      (boxGaussNodes M a₀ b₀ a₁ b₁) (boxGaussWeights M a₀ b₀ a₁ b₁) := by
  have hd0 : 0 < b₀ - a₀ := sub_pos.mpr ha₀; have hd1 : 0 < b₁ - a₁ := sub_pos.mpr ha₁
  have hΩ_cpt := isCompact_planarBox a₀ b₀ a₁ b₁
  refine ⟨fun k ↦ mul_pos (mul_pos hd0 (isPositive_gaussLegendreUnitRule M _))
      (mul_pos hd1 (isPositive_gaussLegendreUnitRule M _)), fun k ↦ ?_,
    fun p hp ↦ cubatureEval_eq_weightedDomainIntegral_of_monomial hΩ_cpt
      (integrableOn_const hΩ_cpt.measure_ne_top) (fun α ↦ ?_) hp⟩
  · refine mem_interior.mpr ⟨{Q | Q 0 ∈ Set.Ioo a₀ b₀ ∧ Q 1 ∈ Set.Ioo a₁ b₁},
      fun Q hQ ↦ ⟨Set.Ioo_subset_Icc_self hQ.1, Set.Ioo_subset_Icc_self hQ.2⟩,
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)), ?_⟩
    have ht0 := gaussLegendreUnitNodes_mem_Ioo M (finProdFinEquiv.symm k).1
    have ht1 := gaussLegendreUnitNodes_mem_Ioo M (finProdFinEquiv.symm k).2
    change boxGaussNodes M a₀ b₀ a₁ b₁ k 0 ∈ Set.Ioo a₀ b₀ ∧
      boxGaussNodes M a₀ b₀ a₁ b₁ k 1 ∈ Set.Ioo a₁ b₁
    rw [boxGaussNodes_apply_zero, boxGaussNodes_apply_one]
    exact ⟨⟨by nlinarith [ht0.1], by nlinarith [ht0.2]⟩,
      ⟨by nlinarith [ht1.1], by nlinarith [ht1.2]⟩⟩
  · have hα_sum : α.1 0 + α.1 1 ≤ 2 * M + 1 := by simpa [Fin.sum_univ_two] using α.2
    rw [cubatureEval_def, weightedDomainIntegral_def]
    simp_rw [show ∀ P : Euc 2, Mon 2 α.1 P = (P 0) ^ (α.1 0) * (P 1) ^ (α.1 1) from
      fun P ↦ by simp [euclideanMonomial_def, Fin.prod_univ_two], mul_one]
    rw [setIntegral_planarBox_monomial ha₀ ha₁ (α.1 0) (α.1 1)]
    have hex0 := (isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly a₀ (b₀ - a₀)
      (p := Polynomial.X ^ (α.1 0)) (by simpa using le_trans (Nat.le_add_right _ _) hα_sum)
    have hex1 := (isExactOfDegree_gaussLegendreUnitRule M).evalInterval_poly a₁ (b₁ - a₁)
      (p := Polynomial.X ^ (α.1 1)) (by simpa using le_trans (Nat.le_add_left _ _) hα_sum)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, UnitRule.evalInterval_apply,
      gaussLegendreUnitRule_nodes, smul_eq_mul, Finset.mul_sum] at hex0 hex1
    rw [← hex0, ← hex1, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [boxGaussWeights_def, boxGaussNodes_apply_zero, boxGaussNodes_apply_one,
      Equiv.symm_apply_apply]; ring

/-- **Existence and Uniqueness of Minimum-$\ell^2$-Norm Moment-Matching Cubature Weights**. -/
theorem existsUnique_minNormMomentWeights {s n N : ℕ} {Ω : Set (Euc s)} (hΩ : IsCompact Ω)
    {w : Euc s → ℝ} (hw : IntegrableOn w Ω) {X : Fin N → Euc s} (huni : IsPolyUnisolventOn s n X) :
    ∃! weights : Fin N → ℝ,
      (∀ p ∈ Poly s n, cubatureEval X weights p = weightedDomainIntegral Ω w p) ∧
      ∀ v : Fin N → ℝ, (∀ p ∈ Poly s n, cubatureEval X v p = weightedDomainIntegral Ω w p) →
        ‖WithLp.toLp 2 weights‖ ≤ ‖WithLp.toLp 2 v‖ := by
  let T (c : PrincipalLattice s n → ℝ) (i : Fin N) : ℝ := ∑ α, c α * Mon s α.1 (X i)
  let G : (PrincipalLattice s n → ℝ) →ₗ[ℝ] (PrincipalLattice s n → ℝ) :=
    { toFun := fun c α ↦ ∑ i, T c i * Mon s α.1 (X i)
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [T, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [T, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
          Finset.sum_mul, mul_assoc] }
  have hspan : ∀ c : PrincipalLattice s n → ℝ, (∑ α, c α • Mon s α.1) ∈ Poly s n :=
    fun c ↦ (Poly s n).sum_mem fun α _ ↦
      (Poly s n).smul_mem _ (euclideanMonomial_mem_euclideanPolySubspace α.2)
  have hG_inj : Function.Injective G := (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
    have hsq : ∑ i : Fin N, (T c i) ^ 2 = 0 := by
      have h1 : ∑ i : Fin N, (T c i) ^ 2 = ∑ α, c α * (G c α) := by
        simp only [G, T, LinearMap.coe_mk, AddHom.coe_mk, sq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      exact h1.trans (Finset.sum_eq_zero fun α _ ↦ by
        rw [show G c α = 0 from congrFun hc α, mul_zero])
    have hTc0 : ∀ i, T c i = 0 := fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i))
    exact funext (Fintype.linearIndependent_iff.mp (linearIndependent_euclideanMonomial s n) c
      (huni _ (hspan c) fun i ↦ by simpa [T, Finset.sum_apply] using hTc0 i))
  obtain ⟨c₀, hc₀⟩ := (LinearMap.injective_iff_surjective.mp hG_inj)
    (fun α ↦ weightedDomainIntegral Ω w (Mon s α.1))
  let u₀ : Fin N → ℝ := T c₀; let p₀ := ∑ α : PrincipalLattice s n, c₀ α • Mon s α.1
  have hu₀_ex : ∀ p ∈ Poly s n, cubatureEval X u₀ p = weightedDomainIntegral Ω w p := fun _ hp ↦
    cubatureEval_eq_weightedDomainIntegral_of_monomial hΩ hw (congrFun hc₀) hp
  have hpyth : ∀ v : Fin N → ℝ,
      (∀ p ∈ Poly s n, cubatureEval X v p = weightedDomainIntegral Ω w p) →
      ∑ i, (v i) ^ 2 = ∑ i, (u₀ i) ^ 2 + ∑ i, (v i - u₀ i) ^ 2 := fun v hv ↦ by
    have horth : ∑ i, (v i - u₀ i) * u₀ i = 0 := by
      have hex := sub_eq_zero.mpr ((hv p₀ (hspan c₀)).trans (hu₀_ex p₀ (hspan c₀)).symm)
      rw [cubatureEval_def, cubatureEval_def, ← Finset.sum_sub_distrib] at hex
      exact (Finset.sum_congr rfl fun i _ ↦ by
        simp [u₀, p₀, T, Finset.sum_apply, sub_mul]).trans hex
    calc ∑ i, (v i) ^ 2
        = ∑ i, ((u₀ i) ^ 2 + 2 * ((v i - u₀ i) * u₀ i) + (v i - u₀ i) ^ 2) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i, (u₀ i) ^ 2 + 2 * ∑ i, (v i - u₀ i) * u₀ i + ∑ i, (v i - u₀ i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ i, (u₀ i) ^ 2 + ∑ i, (v i - u₀ i) ^ 2 := by rw [horth]; ring
  have hnsq : ∀ x : Fin N → ℝ, ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, (x i) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
  refine ⟨u₀, ⟨hu₀_ex, fun v hv ↦ ?_⟩, fun v ⟨hv_ex, hv_min⟩ ↦ ?_⟩
  · have hle : ‖WithLp.toLp 2 u₀‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
      rw [hnsq, hnsq, hpyth v hv]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg (WithLp.toLp 2 u₀), norm_nonneg (WithLp.toLp 2 v)]
  · have hle := pow_le_pow_left₀ (norm_nonneg _) (hv_min u₀ hu₀_ex) 2
    rw [hnsq, hnsq, hpyth v hv_ex] at hle
    have hd0 := le_antisymm (by linarith : ∑ i, (v i - u₀ i) ^ 2 ≤ 0)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hd0 i (Finset.mem_univ i)))

/-! ### 7. Full-Dimensional Convex Bodies in `EuclideanSpace ℝ (Fin s)` -/

/-- Full-dimensional convex body: compact, convex, with nonempty interior. -/
def IsConvexBody {s : ℕ} (Ω : Set (Euc s)) : Prop :=
  IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty
theorem isConvexBody_def {s : ℕ} (Ω : Set (Euc s)) :
    IsConvexBody Ω = (IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty) := rfl

section ConvexBodyProps
variable {s : ℕ} {Ω : Set (Euc s)}
@[simp, grind =] theorem isConvexBody_iff :
    IsConvexBody Ω ↔ IsCompact Ω ∧ Convex ℝ Ω ∧ (interior Ω).Nonempty := Iff.rfl
/-- Every convex body is nonempty. -/
theorem IsConvexBody.nonempty (hΩ : IsConvexBody Ω) : Ω.Nonempty := hΩ.2.2.mono interior_subset
/-- Every convex body equals the closure of its interior. -/
theorem IsConvexBody.closure_interior_eq (hΩ : IsConvexBody Ω) : Ω = closure (interior Ω) := by
  refine le_antisymm (fun x hx ↦ ?_) (closure_minimal interior_subset hΩ.1.isClosed)
  obtain ⟨y, hy⟩ := hΩ.2.2; let u : ℕ → Euc s := fun k ↦ x + ((k : ℝ) + 1)⁻¹ • (y - x)
  have hu_mem : ∀ k, u k ∈ interior Ω := fun k ↦
    hΩ.2.1.add_smul_sub_mem_interior hx hy ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    simpa [u] using tendsto_const_nhds.add (hinv.smul (tendsto_const_nhds (x := y - x)))
  exact mem_closure_iff_seq_limit.mpr ⟨u, hu_mem, hu_lim⟩
/-- Every convex body satisfies `UniqueDiffOn ℝ Ω`. -/
theorem IsConvexBody.uniqueDiffOn (hΩ : IsConvexBody Ω) : UniqueDiffOn ℝ Ω :=
  uniqueDiffOn_convex hΩ.2.1 hΩ.2.2
/-- Intersecting a convex body $\Omega$ with a closed ball centered in $\Omega$ is a convex body. -/
theorem IsConvexBody.inter_closedBall (hΩ : IsConvexBody Ω) {Pbar : Euc s} (hPbar : Pbar ∈ Ω)
    {h : ℝ} (hh : 0 < h) : IsConvexBody (Metric.closedBall Pbar h ∩ Ω) := by
  refine ⟨(isCompact_closedBall Pbar h).inter_right hΩ.1.isClosed,
    (convex_closedBall Pbar h).inter hΩ.2.1, ?_⟩
  obtain ⟨y, hy⟩ := hΩ.2.2; let t : ℝ := min 1 ((h / 2) / (‖y - Pbar‖ + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (half_pos hh) (by positivity))
  let z : Euc s := Pbar + t • (y - Pbar)
  have hz_int := hΩ.2.1.add_smul_sub_mem_interior hPbar hy ⟨ht_pos, min_le_left _ _⟩
  have hz_ball : z ∈ Metric.ball Pbar h := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have h1 := mul_le_mul_of_nonneg_right (min_le_right 1 ((h / 2) / (‖y - Pbar‖ + 1)))
      (norm_nonneg (y - Pbar))
    have h2 : ((h / 2) / (‖y - Pbar‖ + 1)) * ‖y - Pbar‖ ≤ h / 2 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg (y - Pbar)])
    linarith
  exact ⟨z, mem_interior.mpr ⟨Metric.ball Pbar h ∩ interior Ω,
    Set.inter_subset_inter Metric.ball_subset_closedBall interior_subset,
    Metric.isOpen_ball.inter isOpen_interior, hz_ball, hz_int⟩⟩
end ConvexBodyProps

/-- Every non-degenerate planar rectangle $[a_0, b_0] \times [a_1, b_1]$ is a convex body. -/
theorem isConvexBody_planarBox {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) :
    IsConvexBody (planarBox a₀ b₀ a₁ b₁) :=
  ⟨isCompact_planarBox a₀ b₀ a₁ b₁, fun _ hP _ hQ _ _ ha hb hab ↦
    ⟨by simpa using convex_Icc a₀ b₀ hP.1 hQ.1 ha hb hab,
     by simpa using convex_Icc a₁ b₁ hP.2 hQ.2 ha hb hab⟩,
    ⟨_, (isPICubatureRule_boxGauss 0 ha₀ ha₁).2.1 0⟩⟩
/-- Every closed Euclidean ball of positive radius $R > 0$ is a convex body. -/
theorem isConvexBody_closedBall {s : ℕ} (P₀ : Euc s) {R : ℝ} (hR : 0 < R) :
    IsConvexBody (Metric.closedBall P₀ R) :=
  ⟨isCompact_closedBall P₀ R, convex_closedBall P₀ R, ⟨P₀, mem_interior.mpr
    ⟨Metric.ball P₀ R, Metric.ball_subset_closedBall, Metric.isOpen_ball, Metric.mem_ball_self hR⟩⟩⟩

/-! ### 8. Multi-Index Coordinate Partial Derivatives Within Domains -/

section MultiPartialDefs
variable {s : ℕ} (α : Fin s → ℕ) (K : Set (Euc s)) (f : Euc s → ℝ) (P : Euc s)
/-- Canonical coordinate-direction list with $\alpha_j$ copies of $j$ for $j = 0, \dots, s-1$. -/
def multiIndexCoordList : List (Fin s) :=
  (List.finRange s).flatMap (fun j ↦ List.replicate (α j) j)
theorem multiIndexCoordList_def :
    multiIndexCoordList α = (List.finRange s).flatMap (fun j ↦ List.replicate (α j) j) := rfl
@[simp, grind =] theorem length_multiIndexCoordList : (multiIndexCoordList α).length = ∑ j, α j :=
  by rw [multiIndexCoordList_def, List.length_flatMap]; simp [Fin.sum_univ_def]
/-- Within-domain multi-index coordinate partial derivative $D^\alpha_K f(P)$. -/
noncomputable def multiPartialWithin : ℝ :=
  iteratedFDerivWithin ℝ (multiIndexCoordList α).length f K P
    (fun i ↦ eSingle ((multiIndexCoordList α).get i))
theorem multiPartialWithin_def : multiPartialWithin α K f P =
    iteratedFDerivWithin ℝ (multiIndexCoordList α).length f K P
      (fun i ↦ eSingle ((multiIndexCoordList α).get i)) := rfl
@[simp, grind =] theorem multiPartialWithin_zero_index : multiPartialWithin 0 K f P = f P := by
  have hnil : multiIndexCoordList (0 : Fin s → ℕ) = [] := List.eq_nil_of_length_eq_zero (by simp)
  rw [multiPartialWithin_def]; revert hnil; generalize multiIndexCoordList (0 : Fin s → ℕ) = l
  rintro rfl; simp
end MultiPartialDefs

private lemma count_flatMap_replicate {s : ℕ} (l : List (Fin s)) (hl : l.Nodup) (α : Fin s → ℕ)
    (j : Fin s) :
    (l.flatMap fun i ↦ List.replicate (α i) i).count j = if j ∈ l then α j else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hln⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hln]
    rcases eq_or_ne a j with rfl | hne <;> simp [*, Ne.symm]

private lemma count_ofFn_eq_card_filter {s k : ℕ} (w : Fin k → Fin s) (j : Fin s) :
    (List.ofFn w).count j = (Finset.univ.filter (fun i : Fin k ↦ w i = j)).card := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [List.ofFn_succ, List.count_cons, ih (fun i ↦ w i.succ), Finset.card_filter,
      beq_iff_eq]; omega

private lemma iteratedFDerivWithin_eq_of_mem_interior {s k : ℕ} {K : Set (Euc s)} {f : Euc s → ℝ}
    {P : Euc s} (hP : P ∈ interior K) :
    iteratedFDerivWithin ℝ k f K P = iteratedFDeriv ℝ k f P := by
  rw [← iteratedFDerivWithin_inter_open isOpen_interior hP, Set.inter_eq_right.mpr interior_subset,
    iteratedFDerivWithin_of_isOpen k isOpen_interior hP]

section MultiPartialProps
variable {s : ℕ}
/-- Agreement of `multiPartialWithin` with `iteratedFDeriv ℝ` on open sets. -/
theorem multiPartialWithin_of_isOpen (α : Fin s → ℕ) {U : Set (Euc s)} (hU : IsOpen U)
    (f : Euc s → ℝ) {P : Euc s} (hP : P ∈ U) :
    multiPartialWithin α U f P = iteratedFDeriv ℝ (multiIndexCoordList α).length f P
      (fun i ↦ eSingle ((multiIndexCoordList α).get i)) := by
  rw [multiPartialWithin_def, iteratedFDerivWithin_of_isOpen _ hU hP]
/-- Agreement of `multiPartialWithin` with `iteratedFDeriv ℝ` on `interior K`. -/
theorem multiPartialWithin_of_mem_interior (α : Fin s → ℕ) {K : Set (Euc s)} (f : Euc s → ℝ)
    {P : Euc s} (hP : P ∈ interior K) :
    multiPartialWithin α K f P = iteratedFDeriv ℝ (multiIndexCoordList α).length f P
      (fun i ↦ eSingle ((multiIndexCoordList α).get i)) := by
  rw [multiPartialWithin_def, iteratedFDerivWithin_eq_of_mem_interior hP]
/-- Agreement of `multiPartialWithin` with `TauCeti.coordinateDeriv` on open sets. -/
theorem multiPartialWithin_eq_coordinateDeriv_of_isOpen (α : Fin s → ℕ) {U : Set (Euc s)}
    (hU : IsOpen U) {f : Euc s → ℝ} (hf : ContDiffOn ℝ (∑ j, α j) f U) {P : Euc s} (hP : P ∈ U) :
    multiPartialWithin α U f P = TauCeti.coordinateDeriv (multiIndexCoordList α) f P := by
  rw [multiPartialWithin_of_isOpen α hU f hP, iteratedFDeriv_single_eq_coordinateDeriv _ hU
    (by simpa [length_multiIndexCoordList] using hf) hP, List.ofFn_get]
/-- **Restriction invariance** of `multiPartialWithin` on closed-ball intersections. -/
theorem multiPartialWithin_inter_closedBall {d : ℕ} {Ω : Set (Euc s)} (hΩ : IsConvexBody Ω)
    {Pbar : Euc s} (hPbar : Pbar ∈ Ω) {h : ℝ} (hh : 0 < h) {f : Euc s → ℝ} (hf : ContDiffOn ℝ d f Ω)
    {α : Fin s → ℕ} (hα : ∑ j, α j ≤ d) {P : Euc s} (hP : P ∈ Metric.closedBall Pbar h ∩ Ω) :
    multiPartialWithin α (Metric.closedBall Pbar h ∩ Ω) f P = multiPartialWithin α Ω f P := by
  rw [multiPartialWithin_def, multiPartialWithin_def,
    iteratedFDerivWithin_subset Set.inter_subset_right
      (hΩ.inter_closedBall hPbar hh).uniqueDiffOn hΩ.uniqueDiffOn
      (hf.of_le (by rw [length_multiIndexCoordList]; exact_mod_cast hα)) hP]

/-- **Permutation invariance of coordinate partial derivatives on a convex body**. -/
theorem iteratedFDerivWithin_single_eq_multiPartialWithin {k : ℕ} {K : Set (Euc s)}
    (hK : IsConvexBody K) {f : Euc s → ℝ} (hf : ContDiffOn ℝ k f K) {P : Euc s} (hP : P ∈ K)
    (w : Fin k → Fin s) :
    iteratedFDerivWithin ℝ k f K P (fun i ↦ eSingle (w i)) =
      multiPartialWithin (fun j ↦ (Finset.univ.filter (fun i ↦ w i = j)).card) K f P := by
  let α : Fin s → ℕ := fun j ↦ (Finset.univ.filter (fun i ↦ w i = j)).card
  have hperm_idx : (List.ofFn w).Perm (multiIndexCoordList α) :=
    List.perm_iff_count.mpr fun j ↦ (count_ofFn_eq_card_filter w j).trans
      (by simp [multiIndexCoordList_def, count_flatMap_replicate _ (List.nodup_finRange s),
        List.mem_finRange, α])
  have hlen : (multiIndexCoordList α).length = k := by simpa using hperm_idx.length_eq.symm
  let e : Fin s → Euc s := fun j ↦ eSingle j
  have hperm_dir : (List.ofFn (fun i ↦ e (w i))).Perm
      (List.ofFn (fun i ↦ e ((multiIndexCoordList α).get i))) := by
    have h1 : List.ofFn (fun i ↦ e (w i)) = (List.ofFn w).map e := by rw [List.map_ofFn]; rfl
    have h2 : List.ofFn (fun i ↦ e ((multiIndexCoordList α).get i)) =
        (multiIndexCoordList α).map e := by
      conv_rhs => rw [← List.ofFn_get (multiIndexCoordList α), List.map_ofFn]
      rfl
    exact h1 ▸ h2 ▸ hperm_idx.map e
  have hint_eq : ∀ P' ∈ interior K,
      iteratedFDerivWithin ℝ k f K P' (fun i ↦ e (w i)) = multiPartialWithin α K f P' := by
    intro P' hP'
    obtain ⟨χ, hχ_inf, -, hP'χ, -, hχ_int⟩ := (isCompact_singleton (x := P')).exists_contDiff_cutoff
      isOpen_interior (Set.singleton_subset_iff.mpr hP')
    let g : Euc s → ℝ := fun x ↦ χ x • f x
    have hg : ContDiff ℝ k g := (hf.mono interior_subset).contDiff_smul_of_tsupport_subset
      isOpen_interior (hχ_inf.of_le (by simp)).contDiffOn hχ_int
    have hgf : g =ᶠ[𝓝 P'] f := by
      filter_upwards [isOpen_interior.mem_nhds (hP'χ rfl)] with x hx
      simp [g, show χ x = 1 from interior_subset hx]
    rw [iteratedFDerivWithin_eq_of_mem_interior hP', multiPartialWithin_of_mem_interior α f hP',
      ← (hgf.iteratedFDeriv ℝ k).self_of_nhds,
      ← (hgf.iteratedFDeriv ℝ (multiIndexCoordList α).length).self_of_nhds,
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hg,
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hg.of_le (by simp [hlen]))]
    exact congrFun (hperm_dir.iteratedFDerivAlong_eq hg (by simp)) P'
  have hcont_L := (hf.continuousOn_iteratedFDerivWithin le_rfl hK.uniqueDiffOn).eval_const
    (fun i ↦ e (w i))
  have hcont_R : ContinuousOn (multiPartialWithin α K f) K :=
    ((hf.of_le (by simp [hlen])).continuousOn_iteratedFDerivWithin le_rfl
      hK.uniqueDiffOn).eval_const _
  obtain ⟨u, hu_int, hu_lim⟩ := mem_closure_iff_seq_limit.mp (hK.closure_interior_eq ▸ hP)
  have hu_K : Tendsto u atTop (𝓝[K] P) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun m ↦ interior_subset (hu_int m)⟩
  exact tendsto_nhds_unique ((hcont_L P hP).tendsto.comp hu_K)
    (((hcont_R P hP).tendsto.comp hu_K).congr fun m ↦ (hint_eq (u m) (hu_int m)).symm)
end MultiPartialProps

/-! ### 9. Space $C^{d,1}(K)$ and Seminorm $\|f\|_{C^{d,1}(K)}$ -/

section Cd1Defs
variable (s d : ℕ) (K : Set (Euc s)) (f : Euc s → ℝ)
/-- Membership in $C^{d,1}(K)$: $f \in C^d(K)$ with Lipschitz order-$d$ partial derivatives. -/
def MemCd1 : Prop := ContDiffOn ℝ d f K ∧ ∃ L ≥ 0, ∀ α : Fin s → ℕ, ∑ j, α j = d →
  ∀ P ∈ K, ∀ Q ∈ K, |multiPartialWithin α K f P - multiPartialWithin α K f Q| ≤ L * ‖P - Q‖
theorem memCd1_def : MemCd1 s d K f = (ContDiffOn ℝ d f K ∧ ∃ L ≥ 0, ∀ α : Fin s → ℕ, ∑ j, α j = d →
  ∀ P ∈ K, ∀ Q ∈ K, |multiPartialWithin α K f P - multiPartialWithin α K f Q| ≤ L * ‖P - Q‖) := rfl
/-- The $C^{d,1}(K)$ seminorm of $f$ over $K$. -/
noncomputable def cd1Seminorm : ℝ :=
  sSup {q : ℝ | ∃ (α : Fin s → ℕ) (P Q : Euc s), ∑ j, α j = d ∧ P ∈ K ∧ Q ∈ K ∧ P ≠ Q ∧
    q = |multiPartialWithin α K f P - multiPartialWithin α K f Q| / ‖P - Q‖}
theorem cd1Seminorm_def : cd1Seminorm s d K f =
  sSup {q : ℝ | ∃ (α : Fin s → ℕ) (P Q : Euc s), ∑ j, α j = d ∧ P ∈ K ∧ Q ∈ K ∧ P ≠ Q ∧
    q = |multiPartialWithin α K f P - multiPartialWithin α K f Q| / ‖P - Q‖} := rfl
/-- Nonnegativity of `Shepard.cd1Seminorm`. -/
theorem cd1Seminorm_nonneg : 0 ≤ cd1Seminorm s d K f :=
  Real.sSup_nonneg <| by
    rintro _ ⟨_, _, _, -, -, -, -, rfl⟩; exact div_nonneg (abs_nonneg _) (norm_nonneg _)
end Cd1Defs

section Cd1Props
variable {s d : ℕ} {K Ω : Set (Euc s)} {f p : Euc s → ℝ}
@[simp, grind =] theorem memCd1_iff : MemCd1 s d K f ↔ ContDiffOn ℝ d f K ∧
    ∃ L ≥ 0, ∀ α : Fin s → ℕ, ∑ j, α j = d → ∀ P ∈ K, ∀ Q ∈ K,
      |multiPartialWithin α K f P - multiPartialWithin α K f Q| ≤ L * ‖P - Q‖ := Iff.rfl

private lemma bddAbove_cd1Quotients (hf : MemCd1 s d K f) :
    BddAbove {q : ℝ | ∃ (α : Fin s → ℕ) (P Q : Euc s), ∑ j, α j = d ∧ P ∈ K ∧ Q ∈ K ∧ P ≠ Q ∧
      q = |multiPartialWithin α K f P - multiPartialWithin α K f Q| / ‖P - Q‖} := by
  obtain ⟨L, _, hL⟩ := hf.2; refine ⟨L, ?_⟩; rintro _ ⟨α, P, Q, hα, hP, hQ, hPQ, rfl⟩
  exact (div_le_iff₀ (norm_sub_pos_iff.mpr hPQ)).mpr (hL α hα P hP Q hQ)

/-- Sharp Lipschitz inequality for order-$d$ partial derivatives via `cd1Seminorm`. -/
theorem abs_multiPartialWithin_sub_le_cd1Seminorm (hf : MemCd1 s d K f) {α : Fin s → ℕ}
    (hα : ∑ j, α j = d) {P Q : Euc s} (hP : P ∈ K) (hQ : Q ∈ K) :
    |multiPartialWithin α K f P - multiPartialWithin α K f Q| ≤ cd1Seminorm s d K f * ‖P - Q‖ := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simp
  · rw [← div_le_iff₀ (norm_sub_pos_iff.mpr hPQ), cd1Seminorm_def]
    exact le_csSup (bddAbove_cd1Quotients hf) ⟨α, P, Q, hα, hP, hQ, hPQ, rfl⟩

/-- Restriction of `MemCd1` from a convex body $\Omega$ to closed-ball intersections. -/
theorem MemCd1.mono_inter_closedBall (hΩ : IsConvexBody Ω) {Pbar : Euc s} (hPbar : Pbar ∈ Ω)
    {h : ℝ} (hh : 0 < h) (hf : MemCd1 s d Ω f) : MemCd1 s d (Metric.closedBall Pbar h ∩ Ω) f := by
  obtain ⟨hf_cd, L, hL0, hL⟩ := hf
  refine ⟨hf_cd.mono Set.inter_subset_right, L, hL0, fun α hα P hP Q hQ ↦ ?_⟩
  rw [multiPartialWithin_inter_closedBall hΩ hPbar hh hf_cd hα.le hP,
    multiPartialWithin_inter_closedBall hΩ hPbar hh hf_cd hα.le hQ]
  exact hL α hα P hP.2 Q hQ.2

/-- Monotonicity of `cd1Seminorm` under restriction to closed-ball intersections. -/
theorem cd1Seminorm_inter_closedBall_le (hΩ : IsConvexBody Ω) {Pbar : Euc s} (hPbar : Pbar ∈ Ω)
    {h : ℝ} (hh : 0 < h) (hf : MemCd1 s d Ω f) :
    cd1Seminorm s d (Metric.closedBall Pbar h ∩ Ω) f ≤ cd1Seminorm s d Ω f := by
  let S := {q : ℝ | ∃ (α : Fin s → ℕ) (P Q : Euc s),
    ∑ j, α j = d ∧ P ∈ Metric.closedBall Pbar h ∩ Ω ∧ Q ∈ Metric.closedBall Pbar h ∩ Ω ∧ P ≠ Q ∧
      q = |multiPartialWithin α (Metric.closedBall Pbar h ∩ Ω) f P -
        multiPartialWithin α (Metric.closedBall Pbar h ∩ Ω) f Q| / ‖P - Q‖}
  change sSup S ≤ cd1Seminorm s d Ω f; rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]; exact cd1Seminorm_nonneg s d Ω f
  · refine csSup_le hS ?_; rintro _ ⟨α, P, Q, hα, hP, hQ, hPQ, rfl⟩
    rw [multiPartialWithin_inter_closedBall hΩ hPbar hh hf.1 hα.le hP,
      multiPartialWithin_inter_closedBall hΩ hPbar hh hf.1 hα.le hQ, cd1Seminorm_def]
    exact le_csSup (bddAbove_cd1Quotients hf) ⟨α, P, Q, hα, hP.2, hQ.2, hPQ, rfl⟩

/-- Every $C^{d+1}$ function on a convex body $K$ belongs to $C^{d,1}(K)$. -/
theorem MemCd1.of_contDiffOn_succ (hK : IsConvexBody K) (hf : ContDiffOn ℝ (d + 1) f K) :
    MemCd1 s d K f := by
  have hdiff := hf.differentiableOn_iteratedFDerivWithin
    (by exact_mod_cast Nat.lt_succ_self d) hK.uniqueDiffOn
  obtain ⟨L₀, hL₀⟩ := hK.1.exists_bound_of_continuousOn
    (hf.continuousOn_iteratedFDerivWithin le_rfl hK.uniqueDiffOn)
  let L : ℝ := max L₀ 0
  have hfd_le : ∀ x ∈ K, ‖fderivWithin ℝ (iteratedFDerivWithin ℝ d f K) K x‖ ≤ L := fun x hx ↦ by
    rw [norm_fderivWithin_iteratedFDerivWithin]; exact (hL₀ x hx).trans (le_max_left L₀ 0)
  refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ d), L, le_max_right L₀ 0, fun α hα P hP Q hQ ↦ ?_⟩
  have hlen : (multiIndexCoordList α).length = d := by rw [length_multiIndexCoordList, hα]
  have hmvt : ‖iteratedFDerivWithin ℝ (multiIndexCoordList α).length f K P -
      iteratedFDerivWithin ℝ (multiIndexCoordList α).length f K Q‖ ≤ L * ‖P - Q‖ := by
    rw [hlen]
    simpa [norm_sub_rev] using hK.2.1.norm_image_sub_le_of_norm_fderivWithin_le hdiff hfd_le hQ hP
  rw [multiPartialWithin_def, multiPartialWithin_def]
  let v : Fin (multiIndexCoordList α).length → Euc s :=
    fun i ↦ eSingle ((multiIndexCoordList α).get i)
  change ‖(iteratedFDerivWithin ℝ (multiIndexCoordList α).length f K P -
    iteratedFDerivWithin ℝ (multiIndexCoordList α).length f K Q) v‖ ≤ L * ‖P - Q‖
  refine ((iteratedFDerivWithin ℝ _ f K P - iteratedFDerivWithin ℝ _ f K Q).le_opNorm v).trans ?_
  rwa [Finset.prod_eq_one (fun i _ ↦ by simp [v]), mul_one]

private lemma prod_coord_eq_euclideanMonomial {k : ℕ} (w : Fin k → Fin s) :
    (fun z : Euc s ↦ ∏ i : Fin k, z (w i)) =
      Mon s (fun j ↦ (Finset.univ.filter (fun i ↦ w i = j)).card) := by
  ext z; rw [euclideanMonomial_def, ← Finset.prod_fiberwise_of_maps_to
    (fun i _ ↦ Finset.mem_univ (w i)) (fun i ↦ z (w i))]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Finset.prod_congr rfl fun i hi ↦ show z (w i) = z j by
      rw [(Finset.mem_filter.mp hi).2], Finset.prod_const]

private lemma iteratedFDeriv_eq_zero_of_mem_euclideanPolySubspace (hp : p ∈ Poly s d)
    (x : Euc s) : iteratedFDeriv ℝ (d + 1) p x = 0 := by
  have hmul : ∀ {f g : Euc s → ℝ} {a b : ℕ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ n > a, iteratedFDeriv ℝ n f x = 0) → (∀ n > b, iteratedFDeriv ℝ n g x = 0) →
      ∀ n > a + b, iteratedFDeriv ℝ n (fun y ↦ f y * g y) x = 0 := by
    intro f g a b hf hg ha hb n hn
    refine norm_le_zero_iff.mp ((norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans ?_)
    refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
    rcases lt_or_ge a i with hlt | hle
    · rw [ha i hlt, norm_zero, mul_zero, zero_mul]
    · rw [hb (n - i) (by omega), norm_zero, mul_zero]
  have hprod : ∀ {k : ℕ} (w : Fin k → Fin s) (n : ℕ), k < n →
      iteratedFDeriv ℝ n (fun y : Euc s ↦ ∏ i : Fin k, y (w i)) x = 0 := by
    intro k; induction k with
    | zero =>
      rintro _ (_ | m) hlt
      · omega
      · simpa using congrFun (iteratedFDeriv_succ_const m (1 : ℝ) (E := Euc s)) x
    | succ k' ih =>
      intro w n hlt; let L : Euc s →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (w 0)
      have hL0 : ∀ m > 1, iteratedFDeriv ℝ m L x = 0 := by
        rintro (_ | _ | m) hm
        · omega
        · omega
        · rw [iteratedFDeriv_succ_eq_comp_right, show fderiv ℝ L = fun _ ↦ L from
            funext fun _ ↦ L.fderiv, iteratedFDeriv_succ_const]; simp
      rw [show (fun y : Euc s ↦ ∏ i : Fin (k' + 1), y (w i)) =
          fun y ↦ L y * ∏ i : Fin k', y (w i.succ) from funext fun _ ↦ Fin.prod_univ_succ _]
      exact hmul L.contDiff
        (contDiff_prod fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (w i.succ)).contDiff)
        hL0 (ih fun i ↦ w i.succ) n (by omega)
  induction hp using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨α, rfl⟩ := hu
    have heq : Mon s α.1 = fun y : Euc s ↦ ∏ i : Fin (multiIndexCoordList α.1).length,
        y ((multiIndexCoordList α.1).get i) := by
      rw [prod_coord_eq_euclideanMonomial]; congr 1; ext j
      rw [← count_ofFn_eq_card_filter, List.ofFn_get, multiIndexCoordList_def,
        count_flatMap_replicate _ (List.nodup_finRange s)]; simp [List.mem_finRange]
    dsimp only; rw [heq]
    exact hprod _ (d + 1) (by rw [length_multiIndexCoordList]; exact Nat.lt_succ_of_le α.2)
  | zero => exact congrFun (iteratedFDeriv_succ_const d (0 : ℝ) (E := Euc s)) x
  | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
    rw [iteratedFDeriv_add_apply
      (contDiff_of_mem_euclideanPolySubspace hu₁ ((d + 1 : ℕ) : WithTop ℕ∞)).contDiffAt
      (contDiff_of_mem_euclideanPolySubspace hu₂ ((d + 1 : ℕ) : WithTop ℕ∞)).contDiffAt,
      ih₁, ih₂, add_zero]
  | smul c u hu ihu =>
    rw [iteratedFDeriv_const_smul_apply
      (contDiff_of_mem_euclideanPolySubspace hu ((d + 1 : ℕ) : WithTop ℕ∞)).contDiffAt,
      ihu, smul_zero]

private lemma multiPartialWithin_poly_sub_eq_zero (hK : UniqueDiffOn ℝ K) (hp : p ∈ Poly s d)
    {α : Fin s → ℕ} (hα : ∑ j, α j = d) {P Q : Euc s} (hP : P ∈ K) (hQ : Q ∈ K) :
    multiPartialWithin α K p P - multiPartialWithin α K p Q = 0 := by
  have hdiff := (contDiff_of_mem_euclideanPolySubspace hp (d + 1)
    ).contDiffOn.differentiableOn_iteratedFDerivWithin
      (by exact_mod_cast Nat.lt_succ_self d) uniqueDiffOn_univ
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderivWithin_le hdiff
    (fun x _ ↦ by rw [norm_fderivWithin_iteratedFDerivWithin, iteratedFDerivWithin_univ,
      iteratedFDeriv_eq_zero_of_mem_euclideanPolySubspace hp x, norm_zero])
    (Set.mem_univ Q) (Set.mem_univ P)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, iteratedFDerivWithin_univ] at hmvt
  have hlen : (multiIndexCoordList α).length = d := by rw [length_multiIndexCoordList, hα]
  rw [multiPartialWithin_def, multiPartialWithin_def,
    iteratedFDerivWithin_eq_iteratedFDeriv hK
      (contDiff_of_mem_euclideanPolySubspace hp _).contDiffAt hP,
    iteratedFDerivWithin_eq_iteratedFDeriv hK
      (contDiff_of_mem_euclideanPolySubspace hp _).contDiffAt hQ,
    show iteratedFDeriv ℝ (multiIndexCoordList α).length p P =
      iteratedFDeriv ℝ (multiIndexCoordList α).length p Q by rw [hlen, hmvt], sub_self]

/-- Every $p \in \mathbb{P}_d(\mathbb{R}^s)$ belongs to $C^{d,1}(K)$ when `UniqueDiffOn ℝ K`. -/
theorem memCd1_of_mem_euclideanPolySubspace (hK : UniqueDiffOn ℝ K) (hp : p ∈ Poly s d) :
    MemCd1 s d K p :=
  ⟨(contDiff_of_mem_euclideanPolySubspace hp d).contDiffOn, 0, le_rfl,
    fun _ hα _ hP _ hQ ↦ by rw [multiPartialWithin_poly_sub_eq_zero hK hp hα hP hQ]; simp⟩
/-- Vanishing of `cd1Seminorm` on `euclideanPolySubspace s d` when `UniqueDiffOn ℝ K`. -/
theorem cd1Seminorm_eq_zero_of_mem_euclideanPolySubspace (hK : UniqueDiffOn ℝ K)
    (hp : p ∈ Poly s d) : cd1Seminorm s d K p = 0 := by
  refine le_antisymm ?_ (cd1Seminorm_nonneg s d K p)
  let S := {q : ℝ | ∃ (α : Fin s → ℕ) (P Q : Euc s), ∑ j, α j = d ∧ P ∈ K ∧ Q ∈ K ∧ P ≠ Q ∧
    q = |multiPartialWithin α K p P - multiPartialWithin α K p Q| / ‖P - Q‖}
  change sSup S ≤ 0; rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]
  · refine csSup_le hS ?_; rintro _ ⟨α, P, Q, hα, hP, hQ, -, rfl⟩
    rw [multiPartialWithin_poly_sub_eq_zero hK hp hα hP hQ, abs_zero, zero_div]
end Cd1Props

/-! ### 10. Within-Domain Taylor Polynomial and Sharp Convex-Body $C^{d,1}$ Remainder -/

private lemma multilinear_diag_expand {s k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ Euc s) ℝ) (z : Euc s) :
    M (fun _ ↦ z) = ∑ w : Fin k → Fin s, (∏ i, z (w i)) * M (fun i ↦ eSingle (w i)) := by
  let b := EuclideanSpace.basisFun (Fin s) ℝ
  have hz : (fun _ : Fin k ↦ z) = fun _ ↦ ∑ j : Fin s, z j • eSingle j := by
    ext i j; simpa [b] using congrFun (congrArg WithLp.ofLp ((b.sum_repr z).symm)) j
  conv_lhs => rw [hz, M.map_sum]; simp only [M.map_smul_univ, smul_eq_mul]

section TaylorDefs
variable {s : ℕ} (d : ℕ) (K : Set (Euc s)) (a : Euc s) (f : Euc s → ℝ) (y : Euc s)
/-- Within-domain degree-$d$ Taylor polynomial $T_{K,a}^d f(y)$. -/
noncomputable def taylorPolyWithin : ℝ :=
  ∑ k ∈ Finset.range (d + 1), (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k f K a (fun _ ↦ y - a)
theorem taylorPolyWithin_def : taylorPolyWithin d K a f y = ∑ k ∈ Finset.range (d + 1),
    (k.factorial : ℝ)⁻¹ * iteratedFDerivWithin ℝ k f K a (fun _ ↦ y - a) := rfl
@[simp, grind =] theorem taylorPolyWithin_self : taylorPolyWithin d K a f a = f a := by
  rw [taylorPolyWithin_def, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
    rw [sub_self, (iteratedFDerivWithin ℝ (k + 1) f K a).map_coord_zero (0 : Fin (k + 1)) rfl,
      mul_zero], zero_add]; simp
/-- Every `taylorPolyWithin d K a f` belongs to `RadialBasis.euclideanPolySubspace s d`. -/
theorem taylorPolyWithin_mem_euclideanPolySubspace : taylorPolyWithin d K a f ∈ Poly s d := by
  rw [show taylorPolyWithin d K a f = ∑ k ∈ Finset.range (d + 1),
      (k.factorial : ℝ)⁻¹ • (fun y ↦ iteratedFDerivWithin ℝ k f K a (fun _ ↦ y - a)) by
    ext y; simp [taylorPolyWithin_def]]
  refine (Poly s d).sum_mem fun k hk ↦ (Poly s d).smul_mem _ ?_
  let M := iteratedFDerivWithin ℝ k f K a
  have hdiag : (fun z ↦ M (fun _ ↦ z)) ∈ Poly s d := by
    refine monotone_euclideanPolySubspace s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ?_
    rw [show (fun z ↦ M (fun _ ↦ z)) = ∑ w : Fin k → Fin s,
      (M fun i ↦ eSingle (w i)) • (fun z ↦ ∏ i, z (w i)) by
        ext z; rw [multilinear_diag_expand]; simp [Finset.sum_apply, mul_comm]]
    refine (Poly s k).sum_mem fun w _ ↦ (Poly s k).smul_mem _ ?_
    rw [prod_coord_eq_euclideanMonomial]; refine euclideanMonomial_mem_euclideanPolySubspace ?_
    simpa using (Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ)
      fun i _ ↦ Finset.mem_univ (w i)).symm.le
  simpa [sub_eq_add_neg] using comp_linearMap_add_mem_euclideanPolySubspace hdiag LinearMap.id (-a)
end TaylorDefs

private lemma abs_iteratedFDerivWithin_sub_le_cd1 {s d : ℕ} {K : Set (Euc s)} (hK : IsConvexBody K)
    {f : Euc s → ℝ} (hf : MemCd1 s d K f) {z a : Euc s} (hz : z ∈ K) (ha : a ∈ K) (v : Euc s) :
    |(iteratedFDerivWithin ℝ d f K z - iteratedFDerivWithin ℝ d f K a) (fun _ ↦ v)| ≤
      (Real.sqrt s) ^ d * cd1Seminorm s d K f * ‖v‖ ^ d * ‖z - a‖ := by
  have hl1 : ∑ j : Fin s, |v j| ≤ Real.sqrt s * ‖v‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin s ↦ (1 : ℝ)) (fun j ↦ |v j|)
    have hsq : (∑ j : Fin s, |v j|) ^ 2 ≤ (s : ℝ) * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simpa [Real.norm_eq_abs, sq_abs] using hcs
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg s), Real.sqrt_sq (norm_nonneg v)] at hrt
  let M := iteratedFDerivWithin ℝ d f K z - iteratedFDerivWithin ℝ d f K a
  rw [multilinear_diag_expand M v]
  have hterm : ∀ w : Fin d → Fin s,
      |(∏ i, v (w i)) * M (fun i ↦ eSingle (w i))| ≤
        (∏ i, |v (w i)|) * (cd1Seminorm s d K f * ‖z - a‖) := fun w ↦ by
    let α : Fin s → ℕ := fun j ↦ (Finset.univ.filter (fun i ↦ w i = j)).card
    have hα_sum : ∑ j, α j = d := by
      simpa [α] using (Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ)
        (t := Finset.univ) fun i _ ↦ Finset.mem_univ (w i)).symm
    rw [abs_mul, Finset.abs_prod, show M (fun i ↦ eSingle (w i)) =
      multiPartialWithin α K f z - multiPartialWithin α K f a by
      simp only [M, sub_apply, iteratedFDerivWithin_single_eq_multiPartialWithin hK hf.1 hz w,
        iteratedFDerivWithin_single_eq_multiPartialWithin hK hf.1 ha w, α]]
    exact mul_le_mul_of_nonneg_left (abs_multiPartialWithin_sub_le_cd1Seminorm hf hα_sum hz ha)
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ hterm w)).trans ?_
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin d) (j : Fin s) ↦ |v j|),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hl1 d)
    (mul_nonneg (cd1Seminorm_nonneg s d K f) (norm_nonneg _))).trans_eq ?_
  rw [mul_pow]; ring

private lemma integral_one_sub_pow_unit (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((m + 1 : ℕ) : ℝ)⁻¹ * (1 - t) ^ (m + 1)) ((1 - t) ^ m) t := by
    intro t _; have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    convert (h1.pow (m + 1)).const_mul (-((m + 1 : ℕ) : ℝ)⁻¹) using 1
    have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m).intervalIntegrable 0 1)]; simp

private lemma integral_one_sub_pow_mul_self_unit (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ m * t = (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))⁻¹ := by
  rw [show (fun t : ℝ ↦ (1 - t) ^ m * t) = fun t ↦ (1 - t) ^ m - (1 - t) ^ (m + 1) by ext t; ring,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ m).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ (m + 1)).intervalIntegrable 0 1),
    integral_one_sub_pow_unit m, integral_one_sub_pow_unit (m + 1)]
  have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; push_cast; ring

/-- **Sharp Convex-Body $C^{d,1}$ Taylor Remainder Theorem**:
$|f(y) - T_{K,a}^d f(y)| \le \frac{(\sqrt{s})^d}{(d + 1)!} \|f\|_{C^{d,1}(K)} \|y - a\|_2^{d+1}$. -/
theorem abs_sub_taylorPolyWithin_le_cd1 {s d : ℕ} {K : Set (Euc s)} (hK : IsConvexBody K)
    {f : Euc s → ℝ} (hf : MemCd1 s d K f) {a y : Euc s} (ha : a ∈ K) (hy : y ∈ K) :
    |f y - taylorPolyWithin d K a f y| ≤
      ((Real.sqrt s) ^ d / ((d + 1).factorial : ℝ)) * cd1Seminorm s d K f * ‖y - a‖ ^ (d + 1) := by
  cases d with
  | zero =>
    simpa [taylorPolyWithin_def] using
      abs_multiPartialWithin_sub_le_cd1Seminorm hf (α := 0) (by simp) hy ha
  | succ m =>
    have hint_bound : ∀ {a' y' : Euc s}, a' ∈ interior K → y' ∈ interior K →
        |f y' - taylorPolyWithin (m + 1) K a' f y'| ≤
          ((Real.sqrt s) ^ (m + 1) / ((m + 2).factorial : ℝ)) *
            cd1Seminorm s (m + 1) K f * ‖y' - a'‖ ^ (m + 2) := by
      intro a' y' ha' hy'; let v : Euc s := y' - a'
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a' + t • v ∈ interior K := fun t ht ↦ by
        rw [show a' + t • v = (1 - t) • a' + t • y' by
          simp only [v, smul_sub, sub_smul, one_smul]; abel]
        exact hK.2.1.interior ha' hy' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have htay := map_add_eq_sum_add_integral_iteratedFDeriv fun t ht ↦
        (hf.1.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds (hseg t ht))
      rw [show a' + v = y' from add_sub_cancel a' y'] at htay
      have htay_poly : taylorPolyWithin (m + 1) K a' f y' =
          (∑ k ∈ Finset.range (m + 1), (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k f a' (fun _ ↦ v)) +
          (m.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
            (1 - t) ^ m * iteratedFDerivWithin ℝ (m + 1) f K a' (fun _ ↦ v) := by
        rw [taylorPolyWithin_def, Finset.sum_range_succ, intervalIntegral.integral_mul_const,
          integral_one_sub_pow_unit m]; congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedFDerivWithin_eq_of_mem_interior ha']
        · dsimp only [v]
          have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_succ m
          have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h2 : (m.factorial : ℝ) ≠ 0 := by positivity
          rw [hfac]; field_simp
      let g₁ : ℝ → ℝ := fun t ↦
        (1 - t) ^ m * iteratedFDerivWithin ℝ (m + 1) f K (a' + t • v) (fun _ ↦ v)
      let g₂ : ℝ → ℝ := fun t ↦ (1 - t) ^ m * iteratedFDerivWithin ℝ (m + 1) f K a' (fun _ ↦ v)
      have hcont_g₁ : ContinuousOn g₁ (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact (by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ m) (Set.Icc 0 1)).mul
          (((hf.1.continuousOn_iteratedFDerivWithin le_rfl hK.uniqueDiffOn).comp
            (by fun_prop) (fun t ht ↦ interior_subset (hseg t ht))).eval_const _)
      have hg₂_int : IntervalIntegrable g₂ volume 0 1 :=
        (by fun_prop : Continuous g₂).intervalIntegrable 0 1
      have hg₁_eq : IntervalIntegrable
          (fun t : ℝ ↦ (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) f (a' + t • v) (fun _ ↦ v))
          volume 0 1 := (hcont_g₁.congr fun t ht ↦ by
        rw [Set.uIcc_of_le zero_le_one] at ht; dsimp only [g₁]
        rw [iteratedFDerivWithin_eq_of_mem_interior (hseg t ht)]).intervalIntegrable
      have hdiff_eq : f y' - taylorPolyWithin (m + 1) K a' f y' =
          (m.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (g₁ t - g₂ t) := by
        rw [htay, htay_poly]; simp only [smul_eq_mul, add_sub_add_left_eq_sub, ← mul_sub]; congr 1
        rw [← intervalIntegral.integral_sub hg₁_eq hg₂_int]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [Set.uIcc_of_le zero_le_one] at ht
        simp only [g₁, g₂, iteratedFDerivWithin_eq_of_mem_interior (hseg t ht)]
      let B : ℝ := (Real.sqrt s) ^ (m + 1) * cd1Seminorm s (m + 1) K f * ‖v‖ ^ (m + 2)
      have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g₁ t - g₂ t‖ ≤ ((1 - t) ^ m * t) * B := fun t ht ↦ by
        have h1mt : 0 ≤ (1 - t) ^ m := pow_nonneg (sub_nonneg.mpr ht.2) m
        rw [show g₁ t - g₂ t = (1 - t) ^ m * ((iteratedFDerivWithin ℝ (m + 1) f K (a' + t • v) -
          iteratedFDerivWithin ℝ (m + 1) f K a') (fun _ ↦ v)) by simp [g₁, g₂, mul_sub],
          Real.norm_eq_abs, abs_mul, abs_of_nonneg h1mt]
        have hstep := abs_iteratedFDerivWithin_sub_le_cd1 hK hf
          (interior_subset (hseg t ht)) (interior_subset ha') v
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1] at hstep
        exact (mul_le_mul_of_nonneg_left hstep h1mt).trans_eq (by simp only [B, pow_succ]; ring)
      rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), ← Real.norm_eq_abs]
      have hint_le : ‖∫ t in (0 : ℝ)..1, (g₁ t - g₂ t)‖ ≤
          (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ))⁻¹ * B :=
        (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans <|
          (intervalIntegral.integral_mono_on zero_le_one
            ((hcont_g₁.intervalIntegrable.sub hg₂_int).norm)
            ((by fun_prop : Continuous fun t : ℝ ↦ _).intervalIntegrable 0 1) hpt).trans_eq <| by
            rw [intervalIntegral.integral_mul_const, integral_one_sub_pow_mul_self_unit m]
      refine (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
      have hfac : ((m + 2).factorial : ℝ) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
      have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h3 : (m.factorial : ℝ) ≠ 0 := by positivity
      rw [hfac]; simp only [B, v]; field_simp
    obtain ⟨ua, hua_int, hua_lim⟩ := mem_closure_iff_seq_limit.mp (hK.closure_interior_eq ▸ ha)
    obtain ⟨uy, huy_int, huy_lim⟩ := mem_closure_iff_seq_limit.mp (hK.closure_interior_eq ▸ hy)
    have hua_K := tendsto_nhdsWithin_iff.mpr
      ⟨hua_lim, Eventually.of_forall fun n ↦ interior_subset (hua_int n)⟩
    have huy_K := tendsto_nhdsWithin_iff.mpr
      ⟨huy_lim, Eventually.of_forall fun n ↦ interior_subset (huy_int n)⟩
    have hfy_lim := (hf.1.continuousOn y hy).tendsto.comp huy_K
    have htay_lim : Tendsto (fun n ↦ taylorPolyWithin (m + 1) K (ua n) f (uy n)) atTop
        (𝓝 (taylorPolyWithin (m + 1) K a f y)) := by
      simp_rw [taylorPolyWithin_def]
      refine tendsto_finsetSum _ fun k hk ↦ Tendsto.const_mul _ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (m + 1 : ℕ) :=
        by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp_rw [multilinear_diag_expand]
      refine tendsto_finsetSum _ fun w _ ↦ Tendsto.mul
        (tendsto_finsetProd _ fun i _ ↦
          (PiLp.continuous_apply 2 _ (w i)).tendsto _ |>.comp (huy_lim.sub hua_lim))
        ((((hf.1.of_le hk_le).continuousOn_iteratedFDerivWithin le_rfl
          hK.uniqueDiffOn).eval_const _ a ha).tendsto.comp hua_K)
    exact le_of_tendsto_of_tendsto (hfy_lim.sub htay_lim).abs
      ((((huy_lim.sub hua_lim).norm).pow (m + 2)).const_mul _)
      (Eventually.of_forall fun n ↦ hint_bound (hua_int n) (huy_int n))
end Papers.arxiv_2307_07203
