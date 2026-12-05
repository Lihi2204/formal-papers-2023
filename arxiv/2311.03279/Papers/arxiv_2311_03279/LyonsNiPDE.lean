module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He and Lisa Wang,
   "A representation for the Expected Signature of Brownian motion up to the first exit time of
   the planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_03279.DiscPoisson
public import Papers.arxiv_2311_03279.TensorAlgebra

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

/-!
# The Lyons–Ni Disc Boundary Value Problem, Rotational Reduction, and Radial Recurrence

Formalizes the Lyons–Ni boundary value problem on the planar unit disc, linear and orthogonal
equivariance of path and expected signatures, polar separation of variables, radial ODE
reduction and converse, and the radial power-series tensor recurrence (`arXiv:2311.03279v1`, §§2–3).

## Main declarations

- `Papers.arxiv_2311_03279.laplacianSeries`, `Papers.arxiv_2311_03279.partialSeries`,
  `Papers.arxiv_2311_03279.derivSeries`, `Papers.arxiv_2311_03279.deriv2Series`,
  `Papers.arxiv_2311_03279.IsLyonsNiDiscSolution`, `Papers.arxiv_2311_03279.IsRadialODESolution`,
  `Papers.arxiv_2311_03279.expectedSigDisc_zero_level`,
  `Papers.arxiv_2311_03279.expectedSigDisc_one_level`,
  `Papers.arxiv_2311_03279.totalDegree_expectedSigDiscPoly_le`,
  `Papers.arxiv_2311_03279.isLyonsNiDiscSolution_expectedSigDisc`,
  `Papers.arxiv_2311_03279.eq_expectedSigDisc_of_isLyonsNiDiscSolution`,
  `Papers.arxiv_2311_03279.ae_tendsto_expectedSigDisc_at_firstExitTime`,
  `Papers.arxiv_2311_03279.pathSignature`, `Papers.arxiv_2311_03279.expectedPathSignature`,
  `Papers.arxiv_2311_03279.pathSignature_linearMap`,
  `Papers.arxiv_2311_03279.expectedPathSignature_linearMap`,
  `Papers.arxiv_2311_03279.expectedSigDisc_orthEquiv`,
  `Papers.arxiv_2311_03279.expectedSigDisc_rotEuclidean`,
  `Papers.arxiv_2311_03279.expectedSigDisc_rotEuclidean_of_mem_unitDisc`,
  `Papers.arxiv_2311_03279.expectedSigDisc_neg`, `Papers.arxiv_2311_03279.radialSig`,
  `Papers.arxiv_2311_03279.expectedSigDisc_polarPoint`, `Papers.arxiv_2311_03279.radialSig_neg`,
  `Papers.arxiv_2311_03279.isRadialODESolution_radialSig`,
  `Papers.arxiv_2311_03279.polar_lyonsNiPDE_of_isRadialODESolution`,
  `Papers.arxiv_2311_03279.cartesian_lyonsNiPDE_of_isRadialODESolution`,
  `Papers.arxiv_2311_03279.radialCoeff`,
  `Papers.arxiv_2311_03279.homogeneousProj_radialCoeff_eq_zero_of_lt`,
  `Papers.arxiv_2311_03279.radialSig_eq_sum_radialCoeff`,
  `Papers.arxiv_2311_03279.coeff_radialSig_eq_tsum`,
  `Papers.arxiv_2311_03279.rotDeriv_sq_radialCoeff_zero`,
  `Papers.arxiv_2311_03279.radialCoeff_one_add_rotDeriv_sq`,
  `Papers.arxiv_2311_03279.radialCoeff_recurrence`,
  `Papers.arxiv_2311_03279.sum_radialCoeff_eq_one`.

## Source correspondence

- `main.tex` (`arXiv:2311.03279v1`, Sections 2–3):
  - Section 2 (Lyons–Ni PDE and boundary condition): `IsLyonsNiDiscSolution`, `expectedSigDisc`,
    `isLyonsNiDiscSolution_expectedSigDisc`, `eq_expectedSigDisc_of_isLyonsNiDiscSolution`,
    `ae_tendsto_expectedSigDisc_at_firstExitTime`.
  - Lemma 2.1: `pathSignature_linearMap`, `expectedPathSignature_linearMap`,
    `expectedSigDisc_orthEquiv`.
  - Lemma 3.1, Corollary 3.2: `expectedSigDisc_rotEuclidean`,
    `expectedSigDisc_rotEuclidean_of_mem_unitDisc`, `expectedSigDisc_neg`, `radialSig`,
    `expectedSigDisc_polarPoint`, `radialSig_neg`.
  - Lemma 3.3 (radial ODE and polar Lyons–Ni PDE): `IsRadialODESolution`,
    `isRadialODESolution_radialSig`, `polar_lyonsNiPDE_of_isRadialODESolution`,
    `cartesian_lyonsNiPDE_of_isRadialODESolution`.
  - Lemma 3.4: `radialCoeff`, `homogeneousProj_radialCoeff_eq_zero_of_lt`,
    `radialSig_eq_sum_radialCoeff`, `coeff_radialSig_eq_tsum`, `rotDeriv_sq_radialCoeff_zero`,
    `radialCoeff_one_add_rotDeriv_sq`, `radialCoeff_recurrence`, `sum_radialCoeff_eq_one`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2311_03279

private lemma coeff_sub_series {R : Type*} [AddCommGroup R] (w : FreeMonoid (Fin 2))
    (a b : WordSeries (Fin 2) R) :
    WordSeries.coeff w (a - b) = WordSeries.coeff w a - WordSeries.coeff w b := by
  rw [sub_eq_add_neg, WordSeries.coeff_add, WordSeries.coeff_neg, ← sub_eq_add_neg]

private lemma coeff_sum_finset {R α : Type*} [Semiring R] (s : Finset α)
    (f : α → WordSeries (Fin 2) R) (w : FreeMonoid (Fin 2)) :
    WordSeries.coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, WordSeries.coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, WordSeries.coeff_add, ih]

private lemma coeff_X_mul (i : Fin 2) (w : FreeMonoid (Fin 2)) (a : RealTensorSeries) :
    WordSeries.coeff w (WordSeries.X i * a) = match w.toList with
      | c :: r => if c = i then WordSeries.coeff (FreeMonoid.ofList r) a else 0 | [] => 0 := by
  cases hl : w.toList with
  | nil =>
    have hw : w = 1 := FreeMonoid.ext hl; subst hw
    exact WordSeries.coeff_mul_eq_zero_of_length_lt (m := 1) (n := 0)
      (f := (WordSeries.X i : RealTensorSeries)) (g := a) (fun u hu ↦ by
        have h : u = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)); subst h; simp)
      (by simp) (w := 1) (by simp)
  | cons c rest =>
    rw [show w = FreeMonoid.of c * FreeMonoid.ofList rest from FreeMonoid.ext (by simp [hl])]
    dsimp only; by_cases hci : c = i
    · subst hci
      have hx : (WordSeries.X c : RealTensorSeries) = WordSeries.monomial (FreeMonoid.of c) 1 := by
        simpa using WordSeries.list_prod_X (R := ℝ) [c]
      rw [ite_eq_left rfl, hx, WordSeries.coeff_monomial_mul, one_mul]
    · rw [ite_eq_right hci, WordSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp' := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append] at hp'
      rw [WordSeries.coeff_X, ite_eq_right (fun hi ↦ hci <| by
        rw [hi] at hp'; simp only [FreeMonoid.toList_of, List.singleton_append,
          List.cons.injEq] at hp'; exact hp'.1.symm), zero_mul]

private lemma coeff_e1R_mul (w : FreeMonoid (Fin 2)) (a : RealTensorSeries) :
    WordSeries.coeff w (e1R * a) = match w.toList with
      | c :: r => if c = 0 then WordSeries.coeff (FreeMonoid.ofList r) a else 0
      | [] => 0 := by rw [e1R_def, coeff_X_mul]

private lemma coeff_e2R_mul (w : FreeMonoid (Fin 2)) (a : RealTensorSeries) :
    WordSeries.coeff w (e2R * a) = match w.toList with
      | c :: r => if c = 1 then WordSeries.coeff (FreeMonoid.ofList r) a else 0
      | [] => 0 := by rw [e2R_def, coeff_X_mul]

private lemma coeff_e1R_add_e2R_mul (w : FreeMonoid (Fin 2)) (a b : RealTensorSeries) :
    WordSeries.coeff w (e1R * a + e2R * b) = match w.toList with
      | [] => 0 | c :: r => if c = 0 then WordSeries.coeff (FreeMonoid.ofList r) a
          else WordSeries.coeff (FreeMonoid.ofList r) b := by
  rw [WordSeries.coeff_add, coeff_e1R_mul, coeff_e2R_mul]
  cases w.toList with | nil => simp | cons c _ => fin_cases c <;> simp

private lemma coeff_isoTensorR_mul (w : FreeMonoid (Fin 2)) (a : RealTensorSeries) :
    WordSeries.coeff w (isoTensorR * a) = match w.toList with
      | c₁ :: c₂ :: r => if c₁ = c₂ then WordSeries.coeff (FreeMonoid.ofList r) a else 0
      | _ => 0 := by
  rw [isoTensorR_def, add_mul, mul_assoc, mul_assoc, coeff_e1R_add_e2R_mul]
  cases w.toList with
  | nil => rfl
  | cons c₁ t => cases t with
    | nil => fin_cases c₁ <;> simp [coeff_e1R_mul, coeff_e2R_mul]
    | cons c₂ _ => fin_cases c₁ <;> fin_cases c₂ <;> simp [coeff_e1R_mul, coeff_e2R_mul]

/-! ### 1. Coordinate-Wise Calculus and Boundary Value Problem Predicates -/

/-- Coordinate-wise Euclidean Laplacian on planar tensor-series functions. -/
def laplacianSeries (Φ : EuclideanSpace ℝ (Fin 2) → RealTensorSeries)
    (z : EuclideanSpace ℝ (Fin 2)) : RealTensorSeries :=
  WordSeries.mk fun w ↦ Laplacian.laplacian (fun x ↦ WordSeries.coeff w (Φ x)) z

/-- Coordinate-wise directional partial derivative along the `i`-th standard basis vector. -/
def partialSeries (i : Fin 2) (Φ : EuclideanSpace ℝ (Fin 2) → RealTensorSeries)
    (z : EuclideanSpace ℝ (Fin 2)) : RealTensorSeries :=
  WordSeries.mk fun w ↦ partialZ i (fun x ↦ WordSeries.coeff w (Φ x)) z

/-- Coordinate-wise first derivative on radial tensor-series functions. -/
def derivSeries (ϕ : ℝ → RealTensorSeries) (r : ℝ) : RealTensorSeries :=
  WordSeries.mk fun w ↦ deriv (fun s ↦ WordSeries.coeff w (ϕ s)) r

/-- Coordinate-wise second derivative on radial tensor-series functions. -/
def deriv2Series (ϕ : ℝ → RealTensorSeries) (r : ℝ) : RealTensorSeries :=
  WordSeries.mk fun w ↦ iteratedDeriv 2 (fun s ↦ WordSeries.coeff w (ϕ s)) r

@[simp] theorem coeff_laplacianSeries (w : FreeMonoid (Fin 2))
    (Φ : EuclideanSpace ℝ (Fin 2) → RealTensorSeries) (z : EuclideanSpace ℝ (Fin 2)) :
    WordSeries.coeff w (laplacianSeries Φ z) =
      Laplacian.laplacian (fun x ↦ WordSeries.coeff w (Φ x)) z := WordSeries.coeff_mk _ _

@[simp] theorem coeff_partialSeries (w : FreeMonoid (Fin 2)) (i : Fin 2)
    (Φ : EuclideanSpace ℝ (Fin 2) → RealTensorSeries) (z : EuclideanSpace ℝ (Fin 2)) :
    WordSeries.coeff w (partialSeries i Φ z) =
      partialZ i (fun x ↦ WordSeries.coeff w (Φ x)) z := WordSeries.coeff_mk _ _

@[simp] theorem coeff_derivSeries (w : FreeMonoid (Fin 2)) (ϕ : ℝ → RealTensorSeries) (r : ℝ) :
    WordSeries.coeff w (derivSeries ϕ r) =
      deriv (fun s ↦ WordSeries.coeff w (ϕ s)) r := WordSeries.coeff_mk _ _

@[simp] theorem coeff_deriv2Series (w : FreeMonoid (Fin 2)) (ϕ : ℝ → RealTensorSeries) (r : ℝ) :
    WordSeries.coeff w (deriv2Series ϕ r) =
      iteratedDeriv 2 (fun s ↦ WordSeries.coeff w (ϕ s)) r := WordSeries.coeff_mk _ _

/-- Predicate for $C^2(\mathbb{D}) \cap C(\overline{\mathbb{D}})$ Lyons–Ni disc BVP solutions. -/
def IsLyonsNiDiscSolution (Φ : EuclideanSpace ℝ (Fin 2) → RealTensorSeries) : Prop :=
  (∀ w, ContDiffOn ℝ 2 (fun z ↦ WordSeries.coeff w (Φ z)) unitDisc) ∧
  (∀ w, ContinuousOn (fun z ↦ WordSeries.coeff w (Φ z)) closedUnitDisc) ∧
  (∀ z ∈ unitDisc, laplacianSeries Φ z = -isoTensorR * Φ z -
    (2 : ℝ) • (e1R * partialSeries 0 Φ z + e2R * partialSeries 1 Φ z)) ∧
  (∀ z ∈ unitCircle, Φ z = 1)

/-- Predicate for $C^2((0, 1)) \cap C([0, 1])$ radial Lyons–Ni BVP ODE solutions (`ϕ 1 = 1`). -/
def IsRadialODESolution (ϕ : ℝ → RealTensorSeries) : Prop :=
  (∀ w, ContDiffOn ℝ 2 (fun r ↦ WordSeries.coeff w (ϕ r)) (Set.Ioo 0 1)) ∧
  (∀ w, ContinuousOn (fun r ↦ WordSeries.coeff w (ϕ r)) (Set.Icc 0 1)) ∧
  (∀ r ∈ Set.Ioo (0 : ℝ) 1,
    (r ^ 2) • deriv2Series ϕ r + r • derivSeries ϕ r + rotDeriv ℝ (rotDeriv ℝ (ϕ r)) =
      -(r ^ 2) • (isoTensorR * ϕ r) -
        (2 * r) • (r • (e1R * derivSeries ϕ r) + e2R * rotDeriv ℝ (ϕ r))) ∧ ϕ 1 = 1

/-! ### 2. Polynomial Expected Signature Solution, Uniqueness, and Brownian Boundary Limit -/

/-- Recursive polynomial coordinate `expectedSigDiscPoly w ∈ ℝ[X₀, X₁]`. -/
def expectedSigDiscPoly (w : FreeMonoid (Fin 2)) : MvPolynomial (Fin 2) ℝ :=
  match hl : w.toList with
  | [] => 1 | [i] => discPoissonPoly (-2 * MvPolynomial.pderiv i 1)
  | i :: j :: rest => discPoissonPoly ((if i = j then
      -expectedSigDiscPoly (FreeMonoid.ofList rest) else 0) -
      2 * MvPolynomial.pderiv i (expectedSigDiscPoly (FreeMonoid.ofList (j :: rest))))
termination_by w.toList.length
decreasing_by all_goals simp [hl]

@[simp] theorem expectedSigDiscPoly_one : expectedSigDiscPoly 1 = 1 := by rw [expectedSigDiscPoly]

@[simp] theorem expectedSigDiscPoly_of (i : Fin 2) :
    expectedSigDiscPoly (FreeMonoid.of i) = 0 := by rw [expectedSigDiscPoly]; simp

private lemma expectedSigDiscPoly_cons (i : Fin 2) (rest : List (Fin 2)) :
    expectedSigDiscPoly (FreeMonoid.ofList (i :: rest)) = discPoissonPoly ((match rest with
      | j :: rest₂ => if i = j then -expectedSigDiscPoly (FreeMonoid.ofList rest₂) else 0
      | [] => 0) - 2 * MvPolynomial.pderiv i (expectedSigDiscPoly (FreeMonoid.ofList rest))) := by
  cases rest with | nil => rw [expectedSigDiscPoly]; simp | cons _ _ => rw [expectedSigDiscPoly]

/-- `expectedSigDiscPoly w` has total degree at most `w.toList.length`. -/
theorem totalDegree_expectedSigDiscPoly_le (w : FreeMonoid (Fin 2)) :
    (expectedSigDiscPoly w).totalDegree ≤ w.toList.length := by
  have hpdeg : ∀ (i : Fin 2) (p : MvPolynomial (Fin 2) ℝ),
      (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := fun i p ↦ by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [map_sum]; exact MvPolynomial.totalDegree_finsetSum_le fun k hk ↦
      ((MvPolynomial.homogeneousComponent_isHomogeneous k p).pderiv).totalDegree_le.trans
        (Nat.sub_le_sub_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 1)
  suffices ∀ n : ℕ, ∀ v : FreeMonoid (Fin 2), v.toList.length ≤ n →
      (expectedSigDiscPoly v).totalDegree ≤ v.toList.length from this w.toList.length w le_rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro v hv; cases hl : v.toList with
  | nil => have hv1 : v = 1 := FreeMonoid.ext hl; subst hv1; simp
  | cons i rest => cases rest with
    | nil => have hv1 : v = FreeMonoid.of i := FreeMonoid.ext hl; subst hv1; simp
    | cons j rest₂ =>
      rw [FreeMonoid.ext hl, expectedSigDiscPoly_cons]
      refine (totalDegree_discPoissonPoly_le _).trans ?_
      have h1 : (FreeMonoid.ofList (j :: rest₂)).toList.length < n := by
        simp [hl] at hv; simp; omega
      have h2 : (FreeMonoid.ofList rest₂).toList.length < n := by simp [hl] at hv; simp; omega
      let p₁ := expectedSigDiscPoly (FreeMonoid.ofList (j :: rest₂))
      have hp := (hpdeg i p₁).trans (Nat.sub_le_sub_right (ih _ h1 _ le_rfl) 1)
      have hm2 : (2 * MvPolynomial.pderiv i p₁).totalDegree ≤ rest₂.length := by
        simpa only [nsmul_eq_mul, Nat.cast_ofNat] using
          (MvPolynomial.totalDegree_smul_le (2 : ℕ) (MvPolynomial.pderiv i p₁)).trans
            (by simpa using hp)
      exact Nat.add_le_add_right ((MvPolynomial.totalDegree_sub _ _).trans <| max_le (by
        dsimp only; split_ifs
        · rw [MvPolynomial.totalDegree_neg]; simpa using ih _ h2 _ le_rfl
        · simp) hm2) 2

/-- Polynomial expected signature $\Phi_{\mathbb{D}}(z) \in T((\mathbb{R}^2))$ on the unit disc. -/
def expectedSigDisc (z : EuclideanSpace ℝ (Fin 2)) : RealTensorSeries :=
  WordSeries.mk fun w ↦ MvPolynomial.eval z (expectedSigDiscPoly w)

@[simp] theorem coeff_expectedSigDisc (w : FreeMonoid (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) :
    WordSeries.coeff w (expectedSigDisc z) =
      MvPolynomial.eval z (expectedSigDiscPoly w) := WordSeries.coeff_mk _ _

/-- Constant term (`0`-th level) of `expectedSigDisc z`. -/
theorem expectedSigDisc_zero_level (z : EuclideanSpace ℝ (Fin 2)) :
    WordSeries.constantCoeff (expectedSigDisc z) = 1 ∧
      WordSeries.homogeneousProj ℝ (Fin 2) 0 (expectedSigDisc z) = 1 := by
  refine ⟨by simp [WordSeries.constantCoeff_apply], ?_⟩; classical
  ext w; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_one]; by_cases hw : w = 1
  · subst hw; simp
  · simp [hw, show w.toList.length ≠ 0 from
      fun h ↦ hw (FreeMonoid.ext (List.length_eq_zero_iff.mp h))]

/-- First homogeneous level of `expectedSigDisc z` vanishes identically. -/
@[simp] theorem expectedSigDisc_one_level (z : EuclideanSpace ℝ (Fin 2)) :
    WordSeries.homogeneousProj ℝ (Fin 2) 1 (expectedSigDisc z) = 0 := by
  ext w; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
  by_cases hlen : w.toList.length = 1
  · obtain ⟨i, hi⟩ := List.length_eq_one_iff.mp hlen
    have hw : w = FreeMonoid.of i := FreeMonoid.ext hi; subst hw; simp
  · simp [hlen]

/-- Global polynomial PDE satisfied by `expectedSigDisc` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacianSeries_expectedSigDisc (z : EuclideanSpace ℝ (Fin 2)) :
    laplacianSeries expectedSigDisc z = -isoTensorR * expectedSigDisc z -
      (2 : ℝ) • (e1R * partialSeries 0 expectedSigDisc z +
        e2R * partialSeries 1 expectedSigDisc z) := by
  ext w; rw [coeff_laplacianSeries]; simp only [coeff_expectedSigDisc]
  rw [congrFun (MvPolynomial.laplacian_eval_euclidean (expectedSigDiscPoly w)) z,
    coeff_sub_series, neg_mul, WordSeries.coeff_neg, WordSeries.coeff_smul, smul_eq_mul,
    coeff_isoTensorR_mul, coeff_e1R_add_e2R_mul]
  cases hl : w.toList with
  | nil => have hw : w = 1 := FreeMonoid.ext hl; subst hw; simp [MvPolynomial.laplacian_apply]
  | cons i rest =>
    rw [FreeMonoid.ext hl, expectedSigDiscPoly_cons, laplacian_discPoissonPoly]
    simp only [coeff_partialSeries, coeff_expectedSigDisc, eval_pderiv_eq_partialZ, map_sub,
      map_mul, map_ofNat]
    cases rest with | nil => fin_cases i <;> simp | cons j _ => fin_cases i <;> fin_cases j <;> simp

/-- Boundary identity `expectedSigDisc z = 1` for every `z ∈ unitCircle`. -/
theorem expectedSigDisc_eq_one_of_mem_unitCircle {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ unitCircle) : expectedSigDisc z = 1 := by
  classical
  ext w; rw [coeff_expectedSigDisc, WordSeries.coeff_one]; cases hl : w.toList with
  | nil => have hw : w = 1 := FreeMonoid.ext hl; subst hw; simp
  | cons i rest =>
    rw [ite_eq_right (fun h1 ↦ by simp [h1] at hl), FreeMonoid.ext hl, expectedSigDiscPoly_cons]
    exact eval_discPoissonPoly_eq_zero_of_mem_unitCircle _ hz

private lemma analyticOnNhd_coeff_expectedSigDisc (w : FreeMonoid (Fin 2)) :
    AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ WordSeries.coeff w (expectedSigDisc z))
      Set.univ := by
  simp only [coeff_expectedSigDisc]; exact AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap (expectedSigDiscPoly w)

private lemma contDiff_coeff_expectedSigDisc (w : FreeMonoid (Fin 2)) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin 2) ↦ WordSeries.coeff w (expectedSigDisc z)) :=
  (analyticOnNhd_coeff_expectedSigDisc w).contDiff

/-- `expectedSigDisc` is a solution of the Lyons–Ni boundary value problem on `unitDisc`. -/
theorem isLyonsNiDiscSolution_expectedSigDisc : IsLyonsNiDiscSolution expectedSigDisc :=
  ⟨fun w ↦ (contDiff_coeff_expectedSigDisc w).contDiffOn,
    fun w ↦ (contDiff_coeff_expectedSigDisc (n := 2) w).continuous.continuousOn,
    fun z _ ↦ laplacianSeries_expectedSigDisc z,
    fun _ hz ↦ expectedSigDisc_eq_one_of_mem_unitCircle hz⟩

/-- Global $C^2(\mathbb{D}) \cap C(\overline{\mathbb{D}})$ uniqueness for the Lyons–Ni disc BVP. -/
theorem eq_expectedSigDisc_of_isLyonsNiDiscSolution
    {Φ : EuclideanSpace ℝ (Fin 2) → RealTensorSeries} (hΦ : IsLyonsNiDiscSolution Φ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ closedUnitDisc) : Φ z = expectedSigDisc z := by
  rcases hΦ with ⟨hcd, hcont, hpde, hbdry⟩
  have hint : interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = unitDisc :=
    interior_closedBall (0 : _) one_ne_zero
  have hfront : frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = unitCircle :=
    frontier_closedBall (0 : _) one_ne_zero
  have hsub : unitDisc ⊆ closedUnitDisc := Metric.ball_subset_closedBall
  suffices ∀ n : ℕ, ∀ w : FreeMonoid (Fin 2), w.toList.length ≤ n →
      ∀ x ∈ closedUnitDisc, WordSeries.coeff w (Φ x) = WordSeries.coeff w (expectedSigDisc x) by
    ext w; exact this w.toList.length w le_rfl z hz
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
  intro w hw x hx
  refine TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (hcont w)
    (contDiff_coeff_expectedSigDisc (n := 2) w).continuous.continuousOn
    (fun y hy ↦ by rw [hint] at hy; exact (hcd w).contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    (fun _ _ ↦ (contDiff_coeff_expectedSigDisc w).contDiffAt) (fun y hy ↦ ?_) (fun y hy ↦ ?_) hx
  · rw [hint] at hy; have h1 := congrArg (WordSeries.coeff w) (hpde y hy)
    have h2 := congrArg (WordSeries.coeff w) (laplacianSeries_expectedSigDisc y)
    rw [coeff_laplacianSeries] at h1 h2; rw [h1, h2]
    have hpderiv_eq : ∀ (v : FreeMonoid (Fin 2)) (i : Fin 2), v.toList.length < n →
        partialZ i (fun u ↦ WordSeries.coeff v (Φ u)) y =
          partialZ i (fun u ↦ WordSeries.coeff v (expectedSigDisc u)) y := fun v i hv ↦ by
      have hev : (fun u ↦ WordSeries.coeff v (Φ u)) =ᶠ[𝓝 y]
          (fun u ↦ WordSeries.coeff v (expectedSigDisc u)) := Filter.eventually_of_mem
        (Metric.isOpen_ball.mem_nhds hy) fun u hu ↦ ih v.toList.length hv v le_rfl u (hsub hu)
      rw [partialZ_def, partialZ_def, hev.fderiv_eq]
    rw [coeff_sub_series, coeff_sub_series, neg_mul, neg_mul, WordSeries.coeff_neg,
      WordSeries.coeff_neg, WordSeries.coeff_smul, WordSeries.coeff_smul, coeff_isoTensorR_mul,
      coeff_isoTensorR_mul, coeff_e1R_add_e2R_mul, coeff_e1R_add_e2R_mul]
    cases hl : w.toList with
    | nil => simp
    | cons c₁ tail =>
      have hlen1 : (FreeMonoid.ofList tail).toList.length < n := by
        have := congrArg List.length hl; simp at this ⊢; omega
      have hd0 := hpderiv_eq (FreeMonoid.ofList tail) 0 hlen1
      have hd1 := hpderiv_eq (FreeMonoid.ofList tail) 1 hlen1
      cases tail with
      | nil => fin_cases c₁ <;> simp [coeff_partialSeries] at hd0 hd1 ⊢ <;> simp [hd0, hd1]
      | cons c₂ rest =>
        have hval := ih _ (by have := congrArg List.length hl; simp at this ⊢; omega)
          (FreeMonoid.ofList rest) le_rfl y (hsub hy)
        by_cases hc : c₁ = c₂ <;> fin_cases c₁ <;>
          simp [hc, coeff_partialSeries] at hd0 hd1 ⊢ <;> simp [hval, hd0, hd1]
  · rw [hfront] at hy; rw [hbdry y hy, expectedSigDisc_eq_one_of_mem_unitCircle hy]

/-- **Probabilistic Brownian boundary limit**: for `IsIndepBrownian W P` and `z ∈ unitDisc`,
a.s. the first exit time `τ` is finite, `expectedSigDisc` at the stopped exit state equals `1`,
and every word coordinate converges to `1` as `t → τ`. -/
theorem ae_tendsto_expectedSigDisc_at_firstExitTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepBrownian W P) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ unitDisc) :
    ∀ᵐ ω ∂P, firstExitTime (euclideanDisplacedProcess z W) unitDisc ω < ⊤ ∧
      expectedSigDisc (euclideanDisplacedProcess z W
        ((firstExitTime (euclideanDisplacedProcess z W) unitDisc ω).untopD 0) ω) = 1 ∧
      ∀ w : FreeMonoid (Fin 2), Tendsto (fun t : ℝ≥0 ↦ WordSeries.coeff w
        (expectedSigDisc (euclideanDisplacedProcess z W t ω)))
        (𝓝 ((firstExitTime (euclideanDisplacedProcess z W) unitDisc ω).untopD 0))
        (𝓝 (WordSeries.coeff w (1 : RealTensorSeries))) := by
  have hfin := hW.ae_firstExitTime_lt_top_of_isBounded (U := unitDisc) z
    (by rw [unitDisc_def]; exact Metric.isBounded_ball)
  filter_upwards [hfin, (hW.coord_isBrownianReal 0).cont, (hW.coord_isBrownianReal 1).cont,
    (hW.coord_isBrownianReal 0).eval_zero_ae_eq_zero,
    (hW.coord_isBrownianReal 1).eval_zero_ae_eq_zero] with ω hτ hc0 hc1 h00 h10
  have hXcont : Continuous (fun t ↦ euclideanDisplacedProcess z W t ω) :=
    continuous_euclideanDisplacedProcess z fun i ↦ by fin_cases i <;> assumption
  have hX0 : euclideanDisplacedProcess z W 0 ω = z :=
    euclideanDisplacedProcess_zero_of_eq_zero z fun i ↦ by fin_cases i <;> assumption
  have hfr : euclideanDisplacedProcess z W
      ((firstExitTime (euclideanDisplacedProcess z W) unitDisc ω).untopD 0) ω ∈ unitCircle := by
    have hmem := mem_frontier_of_firstExitTime_lt_top
      (by rw [unitDisc_def]; exact Metric.isOpen_ball) hXcont (by rw [hX0]; exact hz) hτ
    rwa [unitDisc_def, frontier_ball (0 : _) one_ne_zero, ← unitCircle_def] at hmem
  have hstop := expectedSigDisc_eq_one_of_mem_unitCircle hfr
  exact ⟨hτ, hstop, fun w ↦ hstop ▸
    ((contDiff_coeff_expectedSigDisc (n := 2) w).continuous.comp hXcont).continuousAt.tendsto⟩

/-! ### 3. Smooth Path Signature, Linear Equivariance, and Orthogonal Equivariance -/

/-- Reversed-word iterated integral for a planar path `γ` over `[s, t]`. -/
def pathSigRev (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) : List (Fin 2) → ℝ → ℝ
  | [] => fun _ ↦ 1
  | i :: rest => fun t ↦ ∫ u in s..t, pathSigRev γ s rest u * deriv (fun τ ↦ γ τ i) u

/-- Iterated Riemann/Bochner path signature $S(\gamma)_{s, t} \in T((\mathbb{R}^2))$. -/
def pathSignature (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ) : RealTensorSeries :=
  WordSeries.mk fun w ↦ pathSigRev γ s w.toList.reverse t

/-- Coordinatewise expectation $\mathbb{E}[S(\gamma)_{0, \tau}] \in T((\mathbb{R}^2))$. -/
def expectedPathSignature {Ω : Type*} [MeasurableSpace Ω]
    (γ : Ω → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : Ω → ℝ) (P : Measure Ω) : RealTensorSeries :=
  WordSeries.mk fun w ↦ ∫ ω, WordSeries.coeff w (pathSignature (γ ω) 0 (τ ω)) ∂P

@[simp] theorem coeff_pathSignature (w : FreeMonoid (Fin 2))
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    WordSeries.coeff w (pathSignature γ s t) =
      pathSigRev γ s w.toList.reverse t := WordSeries.coeff_mk _ _

@[simp] theorem coeff_expectedPathSignature {Ω : Type*} [MeasurableSpace Ω]
    (w : FreeMonoid (Fin 2)) (γ : Ω → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : Ω → ℝ) (P : Measure Ω) :
    WordSeries.coeff w (expectedPathSignature γ τ P) =
      ∫ ω, WordSeries.coeff w (pathSignature (γ ω) 0 (τ ω)) ∂P := WordSeries.coeff_mk _ _

private lemma pathSigRev_linearMap (M : Matrix (Fin 2) (Fin 2) ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ 1 γ) (s : ℝ) (l : List (Fin 2)) (t : ℝ) :
    pathSigRev (fun τ ↦ M.toEuclideanLin (γ τ)) s l t =
      ∑ f : Fin l.length → Fin 2,
        (∏ k : Fin l.length, M (l[k]) (f k)) * pathSigRev γ s (List.ofFn f) t := by
  have hcd : ∀ j : Fin 2, ContDiff ℝ 1 (fun τ ↦ γ τ j) := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hγ
  have hcont : ∀ m : List (Fin 2), Continuous (pathSigRev γ s m) := fun m ↦ by
    induction m with
    | nil => exact continuous_const
    | cons j r ih =>
      exact intervalIntegral.continuous_primitive
        (fun a b ↦ (ih.mul ((hcd j).continuous_deriv le_rfl)).intervalIntegrable a b) s
  induction l generalizing t with
  | nil => simp [pathSigRev]
  | cons i rest ih =>
    simp only [pathSigRev]
    let term : Fin 2 × (Fin rest.length → Fin 2) → ℝ → ℝ := fun p u ↦
      (M i p.1 * ∏ k : Fin rest.length, M (rest[k]) (p.2 k)) *
        (pathSigRev γ s (List.ofFn p.2) u * deriv (fun τ ↦ γ τ p.1) u)
    have hderiv : ∀ u, deriv (fun τ ↦ M.toEuclideanLin (γ τ) i) u =
        ∑ j : Fin 2, M i j * deriv (fun τ ↦ γ τ j) u := fun u ↦ by
      rw [show (fun τ ↦ M.toEuclideanLin (γ τ) i) = fun τ ↦ ∑ j : Fin 2, M i j * γ τ j by
        ext τ; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
      exact (HasDerivAt.fun_sum fun j _ ↦
        ((hcd j).differentiable one_ne_zero u).hasDerivAt.const_mul (M i j)).deriv
    have hintegrand : ∀ u, pathSigRev (fun τ ↦ M.toEuclideanLin (γ τ)) s rest u *
        deriv (fun τ ↦ M.toEuclideanLin (γ τ) i) u =
        ∑ p : Fin 2 × (Fin rest.length → Fin 2), term p u := fun u ↦ by
      rw [ih u, hderiv u, Fintype.sum_prod_type, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [term]; ring
    simp_rw [hintegrand]
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := term) fun p _ ↦
        (continuous_const.mul ((hcont (List.ofFn p.2)).mul
          ((hcd p.1).continuous_deriv le_rfl))).intervalIntegrable s t,
      Finset.sum_congr rfl (g := fun p : Fin 2 × (Fin rest.length → Fin 2) ↦
        (M i p.1 * ∏ k : Fin rest.length, M (rest[k]) (p.2 k)) *
          pathSigRev γ s (p.1 :: List.ofFn p.2) t) fun p _ ↦ by
        dsimp [term]; rw [intervalIntegral.integral_const_mul]; rfl]
    let e : (Fin 2 × (Fin rest.length → Fin 2)) ≃ (Fin (rest.length + 1) → Fin 2) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Fin 2) p.1 p.2
        invFun := fun f ↦ (f 0, f ∘ Fin.succ)
        left_inv := fun p ↦ Prod.ext (by simp) (by ext k; simp)
        right_inv := fun f ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp }
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    have hprod : M i p.1 * ∏ k : Fin rest.length, M (rest[k]) (p.2 k) =
        ∏ k : Fin (rest.length + 1), M ((i :: rest)[k]) (e p k) := by
      rw [Fin.prod_univ_succ]; simp [e]
    have hlist : p.1 :: List.ofFn p.2 = List.ofFn (e p) :=
      List.ext_getElem (by simp) fun idx _ _ ↦ by cases idx <;> simp [e]
    rw [hlist]; exact congrArg (· * pathSigRev γ s (List.ofFn (e p)) t) hprod

/-- **Pathwise linear equivariance of iterated path signatures**. -/
theorem pathSignature_linearMap (M : Matrix (Fin 2) (Fin 2) ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContDiff ℝ 1 γ) (s t : ℝ) :
    pathSignature (fun τ ↦ M.toEuclideanLin (γ τ)) s t = tensorExtend M (pathSignature γ s t) := by
  ext w; rw [coeff_pathSignature, coeff_tensorExtend]
  rw [pathSigRev_linearMap M hγ s w.toList.reverse t]
  let eIdx : Fin w.toList.reverse.length ≃ Fin w.toList.length :=
    (finCongr List.length_reverse).trans Fin.revPerm
  refine Fintype.sum_equiv (Equiv.arrowCongr eIdx (Equiv.refl (Fin 2))) _ _ fun f ↦ ?_
  have hprod : ∏ k : Fin w.toList.reverse.length, M (w.toList.reverse[k]) (f k) =
      ∏ k : Fin w.toList.length, M (w.toList[k]) (Equiv.arrowCongr eIdx (Equiv.refl (Fin 2)) f k) :=
    Fintype.prod_equiv eIdx _ _ fun k ↦ by
      have hk : w.toList.reverse[k] = w.toList[eIdx k] := by
        simp [eIdx, List.getElem_reverse, Fin.rev, show w.toList.length - 1 - k.1 =
          w.toList.length - (k.1 + 1) by omega]
      rw [hk]; simp
  have hrev : List.ofFn f = (FreeMonoid.ofList
      (List.ofFn (Equiv.arrowCongr eIdx (Equiv.refl (Fin 2)) f))).toList.reverse :=
    List.ext_getElem (by simp) fun j hj _ ↦ by
      simp only [List.length_ofFn] at hj
      have hidx : eIdx.symm ⟨w.toList.length - 1 - j, by simp at hj; omega⟩ = ⟨j, hj⟩ := by
        ext; simp only [eIdx, Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply,
          Fin.val_rev, finCongr_symm, finCongr_apply, Fin.val_cast]
        simp only [List.length_reverse] at hj; omega
      simp [List.getElem_reverse, hidx]
  rw [hprod, coeff_pathSignature, hrev]

/-- **Expectation-level linear equivariance of path signatures**. -/
theorem expectedPathSignature_linearMap {Ω : Type*} [MeasurableSpace Ω]
    (M : Matrix (Fin 2) (Fin 2) ℝ) {γ : Ω → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ ω, ContDiff ℝ 1 (γ ω)) (τ : Ω → ℝ) (P : Measure Ω)
    (hint : ∀ w : FreeMonoid (Fin 2),
      Integrable (fun ω ↦ WordSeries.coeff w (pathSignature (γ ω) 0 (τ ω))) P) :
    expectedPathSignature (fun ω t ↦ M.toEuclideanLin (γ ω t)) τ P =
      tensorExtend M (expectedPathSignature γ τ P) := by
  ext w; rw [coeff_expectedPathSignature, coeff_tensorExtend]
  simp_rw [pathSignature_linearMap M (hγ _) 0 (τ _), coeff_tensorExtend]
  simp_rw [coeff_expectedPathSignature]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ (hint _).const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _

private lemma laplacian_sum_const_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    Laplacian.laplacian (fun y ↦ ∑ i ∈ s, c i * g i y) x =
      ∑ i ∈ s, c i * Laplacian.laplacian (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_cd := hg a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [show (fun y ↦ ∑ i ∈ insert a s, c i * g i y) =
        (c a • g a) + fun y ↦ ∑ i ∈ s, c i * g i y by ext y; simp [Finset.sum_insert ha],
      (ha_cd.const_smul (c a)).laplacian_add (f₁ := c a • g a)
        (f₂ := fun y ↦ ∑ i ∈ s, c i * g i y)
        (ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul (hs i hi)),
      Finset.sum_insert ha, ih hs, InnerProductSpace.laplacian_smul _ ha_cd, smul_eq_mul]

private lemma tensorExtend_orth_isoTensorR (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Qᵀ * Q = 1) :
    tensorExtend Qᵀ isoTensorR = isoTensorR := by
  rw [isoTensorR_def, map_add, map_mul, map_mul, e1R_def, e2R_def, tensorExtend_X, tensorExtend_X]
  ext w; rw [WordSeries.coeff_add, WordSeries.coeff_add, WordSeries.coeff_mul,
    WordSeries.coeff_mul, WordSeries.coeff_mul, WordSeries.coeff_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h00 : Q 0 0 * Q 0 0 + Q 1 0 * Q 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 0
  have h11 : Q 0 1 * Q 0 1 + Q 1 1 * Q 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 1) 1
  have h01 : Q 0 0 * Q 0 1 + Q 1 0 * Q 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hQ 0) 1
  simp only [Fin.sum_univ_two, WordSeries.coeff_add, WordSeries.coeff_smul, smul_eq_mul,
    Matrix.transpose_apply]
  linear_combination
    WordSeries.coeff p.1 (WordSeries.X 0) * WordSeries.coeff p.2 (WordSeries.X 0) * h00 +
    WordSeries.coeff p.1 (WordSeries.X 1) * WordSeries.coeff p.2 (WordSeries.X 1) * h11 +
    (WordSeries.coeff p.1 (WordSeries.X 0) * WordSeries.coeff p.2 (WordSeries.X 1) +
      WordSeries.coeff p.1 (WordSeries.X 1) * WordSeries.coeff p.2 (WordSeries.X 0)) * h01

private def orthPullback (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (eQ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : RealTensorSeries := tensorExtend Qᵀ (expectedSigDisc (eQ x))

private lemma orthPullback_analytic (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (eQ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (heQ : ∀ x, eQ x = Q.toEuclideanLin x) (w : FreeMonoid (Fin 2)) :
    AnalyticOnNhd ℝ (fun x ↦ WordSeries.coeff w (orthPullback Q eQ x)) Set.univ := by
  let P : MvPolynomial (Fin 2) ℝ := ∑ f : Fin w.toList.length → Fin 2,
    MvPolynomial.C (∏ k, Qᵀ (w.toList[k]) (f k)) *
      MvPolynomial.aeval (fun i ↦ ∑ j, MvPolynomial.C (Q i j) * MvPolynomial.X j)
        (expectedSigDiscPoly (FreeMonoid.ofList (List.ofFn f)))
  have hev : (fun x : EuclideanSpace ℝ (Fin 2) ↦ WordSeries.coeff w (orthPullback Q eQ x)) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval x P := funext fun x ↦ by
    rw [orthPullback, coeff_tensorExtend, map_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [map_mul, MvPolynomial.eval_C, coeff_expectedSigDisc]; congr 1
    induction expectedSigDiscPoly (FreeMonoid.ofList (List.ofFn f)) using
        MvPolynomial.induction_on with
    | C _ => simp | add _ _ hp hq => simp [hp, hq]
    | mul_X _ i hp =>
      rw [map_mul, map_mul, map_mul, hp]; congr 1
      simp [heQ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hev]; exact AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap P

private lemma orthPullback_laplacian (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (eQ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    laplacianSeries (orthPullback Q eQ) x =
      tensorExtend Qᵀ (laplacianSeries expectedSigDisc (eQ x)) := by
  ext w; rw [coeff_laplacianSeries, coeff_tensorExtend]
  let g := fun (f : Fin w.toList.length → Fin 2) ↦
    (fun u ↦ WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (expectedSigDisc u)) ∘ eQ
  rw [show (fun y ↦ WordSeries.coeff w (orthPullback Q eQ y)) = fun y ↦ ∑ f ∈ Finset.univ,
      (∏ k : Fin w.toList.length, Qᵀ (w.toList[k]) (f k)) * g f y from
    funext fun y ↦ coeff_tensorExtend Qᵀ w (expectedSigDisc (eQ y)),
    laplacian_sum_const_mul _ _ g x fun f _ ↦
      ((contDiff_coeff_expectedSigDisc _).comp eQ.contDiff).contDiffAt]
  exact Finset.sum_congr rfl fun f _ ↦ by
    rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right eQ _) x, Function.comp_apply,
      coeff_laplacianSeries]

private lemma orthPullback_partial (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (eQ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (heQ : ∀ x, eQ x = Q.toEuclideanLin x) (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialSeries j (orthPullback Q eQ) x =
      ∑ k : Fin 2, Q k j • tensorExtend Qᵀ (partialSeries k expectedSigDisc (eQ x)) := by
  ext w; rw [coeff_partialSeries, coeff_sum_finset]
  have hd : HasFDerivAt (fun y ↦ WordSeries.coeff w (orthPullback Q eQ y))
      (∑ f : Fin w.toList.length → Fin 2, (∏ k : Fin w.toList.length, Qᵀ (w.toList[k]) (f k)) •
        (fderiv ℝ (fun u ↦ WordSeries.coeff (FreeMonoid.ofList (List.ofFn f))
          (expectedSigDisc u)) (eQ x)).comp eQ.toContinuousLinearMap) x := by
    rw [show (fun y ↦ WordSeries.coeff w (orthPullback Q eQ y)) = fun y ↦
        ∑ f : Fin w.toList.length → Fin 2, (∏ k : Fin w.toList.length, Qᵀ (w.toList[k]) (f k)) *
          WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (expectedSigDisc (eQ y)) from
      funext fun y ↦ coeff_tensorExtend Qᵀ w (expectedSigDisc (eQ y))]
    exact HasFDerivAt.fun_sum fun f _ ↦ (((contDiff_coeff_expectedSigDisc (n := 2) _
      ).differentiable (by norm_num) (eQ x)).hasFDerivAt.comp x
        eQ.toContinuousLinearMap.hasFDerivAt).const_mul _
  have hevec : eQ (EuclideanSpace.single j 1) = ∑ k : Fin 2, Q k j • EuclideanSpace.single k 1 := by
    ext i; fin_cases i <;> fin_cases j <;>
      simp [heQ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Fin.sum_univ_two]
  rw [partialZ_def, hd.fderiv]; simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl (g := fun f : Fin w.toList.length → Fin 2 ↦
      (∏ k : Fin w.toList.length, Qᵀ (w.toList[k]) (f k)) * ∑ k : Fin 2, Q k j * partialZ k
        (fun u ↦ WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (expectedSigDisc u)) (eQ x))
    fun f _ ↦ by
      change _ * fderiv ℝ _ (eQ x) (eQ (EuclideanSpace.single j 1)) = _
      rw [hevec, map_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, partialZ_def]]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [WordSeries.coeff_smul, smul_eq_mul, coeff_tensorExtend, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_partialSeries]; ring

/-- **Orthogonal equivariance of `expectedSigDisc`**: for every orthogonal matrix
`Q : Matrix (Fin 2) (Fin 2) ℝ` (`Qᵀ * Q = 1`) and `z`,
`expectedSigDisc (Q.toEuclideanLin z) = tensorExtend Q (expectedSigDisc z)`. -/
theorem expectedSigDisc_orthEquiv (Q : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Qᵀ * Q = 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    expectedSigDisc (Q.toEuclideanLin z) = tensorExtend Q (expectedSigDisc z) := by
  let eQ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨Q, by rw [Matrix.mem_unitaryGroup_iff']; simpa [Matrix.star_eq_conjTranspose] using hQ⟩
  have heQ : ∀ x, eQ x = Q.toEuclideanLin x := fun x ↦ by
    simp [eQ, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hΨ_an := orthPullback_analytic Q eQ heQ
  have hΨ_sol : IsLyonsNiDiscSolution (orthPullback Q eQ) :=
    ⟨fun w ↦ (hΨ_an w).contDiff.contDiffOn,
      fun w ↦ (hΨ_an w).continuousOn.mono (Set.subset_univ _),
      fun x _ ↦ by
        rw [orthPullback_laplacian, laplacianSeries_expectedSigDisc (eQ x), map_sub, neg_mul,
          map_neg, map_mul, tensorExtend_orth_isoTensorR Q hQ, ← neg_mul, map_smul]; congr 2
        rw [orthPullback_partial Q eQ heQ 0 x, orthPullback_partial Q eQ heQ 1 x,
          Fin.sum_univ_two, Fin.sum_univ_two, mul_add, mul_add, mul_smul_comm, mul_smul_comm,
          mul_smul_comm, mul_smul_comm, map_add, map_mul, map_mul, e1R_def, e2R_def,
          tensorExtend_X, tensorExtend_X, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Matrix.transpose_apply, add_mul, smul_mul_assoc]; abel,
      fun x hx ↦ by
        have hex : eQ x ∈ unitCircle := by
          rw [mem_unitCircle_iff, eQ.norm_map]; exact mem_unitCircle_iff.mp hx
        simp [orthPullback, expectedSigDisc_eq_one_of_mem_unitCircle hex]⟩
  have hΨ_eq : ∀ x, orthPullback Q eQ x = expectedSigDisc x := fun x ↦ by
    ext w; exact congrFun ((hΨ_an w).eq_of_eventuallyEq (analyticOnNhd_coeff_expectedSigDisc w)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) fun y hy ↦ congrArg
        (WordSeries.coeff w) (eq_expectedSigDisc_of_isLyonsNiDiscSolution hΨ_sol
          (Metric.ball_subset_closedBall hy)))) x
  calc expectedSigDisc (Q.toEuclideanLin z)
      = tensorExtend (Q * Qᵀ) (expectedSigDisc (eQ z)) := by
          rw [mul_eq_one_comm.mp hQ, tensorExtend_one_matrix, ← heQ]; rfl
    _ = tensorExtend Q (orthPullback Q eQ z) := by rw [tensorExtend_mul_matrix]; rfl
    _ = tensorExtend Q (expectedSigDisc z) := by rw [hΨ_eq z]

/-! ### 4. Rotational Invariance, Negation Symmetry, and Separation of Variables -/

/-- **Rotational invariance of the expected signature on the unit disc**:
$\Phi_{\mathbb{D}}(R(\theta) z) = \mathbf{R}(\theta)[\Phi_{\mathbb{D}}(z)]$. -/
theorem expectedSigDisc_rotEuclidean (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    expectedSigDisc (rotEuclidean θ z) = rotSeries θ (expectedSigDisc z) := by
  have hlin : (rotMatrix θ).toEuclideanLin z = rotEuclidean θ z := by
    ext i; fin_cases i <;> simp [rotMatrix_def, rotEuclidean_def, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have horth : (rotMatrix θ)ᵀ * rotMatrix θ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination Real.cos_sq_add_sin_sq θ
    · ring
    · ring
    · linear_combination Real.cos_sq_add_sin_sq θ
  rw [← hlin, rotSeries_def]; exact expectedSigDisc_orthEquiv (rotMatrix θ) horth z

/-- Unit-disc specialization of rotational invariance. -/
theorem expectedSigDisc_rotEuclidean_of_mem_unitDisc (θ : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ unitDisc) : rotEuclidean θ z ∈ unitDisc ∧
      expectedSigDisc (rotEuclidean θ z) = rotSeries θ (expectedSigDisc z) :=
  ⟨by simpa [mem_unitDisc_iff] using hz, expectedSigDisc_rotEuclidean θ z⟩

/-- Negation equivariance $\Phi_{\mathbb{D}}(-z) = \mathbf{(-I_2)}[\Phi_{\mathbb{D}}(z)]$. -/
theorem expectedSigDisc_neg (z : EuclideanSpace ℝ (Fin 2)) :
    expectedSigDisc (-z) = tensorExtend (-1) (expectedSigDisc z) := by
  simpa [rotEuclidean_pi_eq_neg, rotSeries_def, rotMatrix_pi] using
    expectedSigDisc_rotEuclidean Real.pi z

/-- Radial expected signature $\phi(r) = \Phi_{\mathbb{D}}(r, 0) \in T((\mathbb{R}^2))$. -/
def radialSig (r : ℝ) : RealTensorSeries := expectedSigDisc (polarPoint r 0)

@[simp] theorem coeff_radialSig (w : FreeMonoid (Fin 2)) (r : ℝ) :
    WordSeries.coeff w (radialSig r) =
      Polynomial.eval r (polyAtRadial (expectedSigDiscPoly w)) := by
  rw [radialSig, coeff_expectedSigDisc, eval_polyAtRadial]

/-- **Polar separation of variables**:
$\Phi_{\mathbb{D}}(r \cos\theta, r \sin\theta) = \mathbf{R}(\theta)[\phi(r)]$. -/
theorem expectedSigDisc_polarPoint (r θ : ℝ) :
    expectedSigDisc (polarPoint r θ) = rotSeries θ (radialSig r) := by
  rw [← rotEuclidean_radial, expectedSigDisc_rotEuclidean, radialSig]

/-- Negation symmetry $\phi(-r) = \mathbf{(-I_2)}[\phi(r)]$. -/
theorem radialSig_neg (r : ℝ) : radialSig (-r) = tensorExtend (-1) (radialSig r) := by
  rw [radialSig, show polarPoint (-r) 0 = -polarPoint r 0 by
    ext i; fin_cases i <;> simp [polarPoint_def], expectedSigDisc_neg, radialSig]

/-! ### 5. Polar ODE Reduction and Converse -/

private lemma deriv_coeff_rotSeries_r (θ : ℝ) {ϕ : ℝ → RealTensorSeries} {r : ℝ}
    (hd : ∀ w, DifferentiableAt ℝ (fun ρ ↦ WordSeries.coeff w (ϕ ρ)) r) (w : FreeMonoid (Fin 2)) :
    deriv (fun ρ ↦ WordSeries.coeff w (rotSeries θ (ϕ ρ))) r =
      WordSeries.coeff w (rotSeries θ (derivSeries ϕ r)) := by
  rw [show (fun ρ ↦ WordSeries.coeff w (rotSeries θ (ϕ ρ))) = fun ρ ↦
      ∑ f : Fin w.toList.length → Fin 2, (∏ k : Fin w.toList.length, rotMatrix θ (w.toList[k])
        (f k)) * WordSeries.coeff (FreeMonoid.ofList (List.ofFn f)) (ϕ ρ) from
    funext fun _ ↦ by rw [rotSeries_def, coeff_tensorExtend],
    (HasDerivAt.fun_sum fun f _ ↦ (hd _).hasDerivAt.const_mul _).deriv, rotSeries_def,
    coeff_tensorExtend]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_derivSeries]

private lemma deriv2_coeff_rotSeries_theta (w : FreeMonoid (Fin 2)) (a : RealTensorSeries) (θ : ℝ) :
    iteratedDeriv 2 (fun φ ↦ WordSeries.coeff w (rotSeries φ a)) θ =
      WordSeries.coeff w (rotSeries θ (rotDeriv ℝ (rotDeriv ℝ a))) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun φ ↦ WordSeries.coeff w (rotSeries φ a)) =
      fun φ ↦ WordSeries.coeff w (rotSeries φ (rotDeriv ℝ a)) from
      funext fun φ ↦ (hasDerivAt_coeff_rotSeries w a φ).deriv]
  exact (hasDerivAt_coeff_rotSeries_rotDeriv w a θ).deriv

/-- **Forward radial ODE reduction** for the radial expected signature `radialSig`. -/
theorem isRadialODESolution_radialSig : IsRadialODESolution radialSig := by
  have hcd_all : ∀ w, ContDiff ℝ 2 (fun r ↦ WordSeries.coeff w (radialSig r)) := fun w ↦ by
    simp_rw [coeff_radialSig]
    simpa using (polyAtRadial (expectedSigDiscPoly w)).contDiff_aeval (𝕜 := ℝ) 2
  refine ⟨fun w ↦ (hcd_all w).contDiffOn, fun w ↦ (hcd_all w).continuous.continuousOn,
    fun r hr ↦ ?_, expectedSigDisc_eq_one_of_mem_unitCircle
      (polarPoint_mem_unitCircle_iff.mpr (by simp))⟩
  have hr0 : r ≠ 0 := hr.1.ne'; have hpde := laplacianSeries_expectedSigDisc (polarPoint r 0)
  have hrad : partialSeries 0 expectedSigDisc (polarPoint r 0) = derivSeries radialSig r := by
    ext w; rw [coeff_partialSeries, coeff_derivSeries, partialZ_zero_polar
      ((contDiff_coeff_expectedSigDisc (n := 2) w).differentiable (by norm_num) _) hr0]
    simp [radialSig]
  have hang : partialSeries 1 expectedSigDisc (polarPoint r 0) =
      (1 / r) • rotDeriv ℝ (radialSig r) := by
    ext w; rw [coeff_partialSeries, WordSeries.coeff_smul, smul_eq_mul, partialZ_one_polar
      ((contDiff_coeff_expectedSigDisc (n := 2) w).differentiable (by norm_num) _) hr0]
    simp_rw [expectedSigDisc_polarPoint]; rw [(hasDerivAt_coeff_rotSeries w (radialSig r) 0).deriv]
    simp
  have hlap : laplacianSeries expectedSigDisc (polarPoint r 0) = deriv2Series radialSig r +
      (1 / r) • derivSeries radialSig r + (1 / r ^ 2) • rotDeriv ℝ (rotDeriv ℝ (radialSig r)) := by
    ext w; rw [coeff_laplacianSeries]
    rw [laplacian_polar (contDiff_coeff_expectedSigDisc w).contDiffAt hr0]
    simp_rw [expectedSigDisc_polarPoint]; rw [deriv2_coeff_rotSeries_theta]; simp [radialSig]
  rw [hlap, hrad, hang, ← show radialSig r = expectedSigDisc (polarPoint r 0) from rfl] at hpde
  ext w; have hw := congrArg (fun a : RealTensorSeries ↦ r ^ 2 * WordSeries.coeff w a) hpde
  simp only [WordSeries.coeff_add, coeff_sub_series, WordSeries.coeff_smul, smul_eq_mul,
    neg_mul, neg_smul, WordSeries.coeff_neg, mul_smul_comm] at hw ⊢
  field_simp at hw; linarith

private lemma polar_rotSeries_derivs (ϕ : ℝ → RealTensorSeries)
    (hcd : ∀ w, ContDiffOn ℝ 2 (fun r ↦ WordSeries.coeff w (ϕ r)) (Set.Ioo 0 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    derivSeries (fun ρ ↦ rotSeries θ (ϕ ρ)) r = rotSeries θ (derivSeries ϕ r) ∧
    deriv2Series (fun ρ ↦ rotSeries θ (ϕ ρ)) r = rotSeries θ (deriv2Series ϕ r) ∧
    derivSeries (fun φ ↦ rotSeries φ (ϕ r)) θ = rotSeries θ (rotDeriv ℝ (ϕ r)) ∧
    deriv2Series (fun φ ↦ rotSeries φ (ϕ r)) θ = rotSeries θ (rotDeriv ℝ (rotDeriv ℝ (ϕ r))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext w; exact (coeff_derivSeries _ _ _).trans <| deriv_coeff_rotSeries_r θ (fun v ↦
      ((hcd v).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by norm_num)) w
  · ext w; rw [coeff_deriv2Series, iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (fun ρ ↦ WordSeries.coeff w (rotSeries θ (ϕ ρ))) =ᶠ[𝓝 r]
        fun ρ ↦ WordSeries.coeff w (rotSeries θ (derivSeries ϕ ρ)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ deriv_coeff_rotSeries_r θ
        (fun v ↦ ((hcd v).contDiffAt (isOpen_Ioo.mem_nhds hρ)).differentiableAt (by norm_num)) w
    rw [hev.deriv_eq, deriv_coeff_rotSeries_r θ]
    · congr 2; ext v
      rw [coeff_derivSeries, coeff_deriv2Series, iteratedDeriv_succ, iteratedDeriv_one]
      simp [coeff_derivSeries]
    · intro v; rw [show (fun ρ ↦ WordSeries.coeff v (derivSeries ϕ ρ)) =
        deriv (fun ρ ↦ WordSeries.coeff v (ϕ ρ)) from funext fun _ ↦ coeff_derivSeries v ϕ _]
      exact (((hcd v).deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).contDiffAt
        (isOpen_Ioo.mem_nhds hr)).differentiableAt one_ne_zero
  · ext w; rw [coeff_derivSeries, (hasDerivAt_coeff_rotSeries w (ϕ r) θ).deriv]
  · ext w; rw [coeff_deriv2Series, deriv2_coeff_rotSeries_theta]

/-- **Converse polar PDE**: `(r, θ) ↦ rotSeries θ (ϕ r)` solves the polar Lyons–Ni PDE on
`(0, 1) × ℝ` and equals `1` at `r = 1`. -/
theorem polar_lyonsNiPDE_of_isRadialODESolution {ϕ : ℝ → RealTensorSeries}
    (hϕ : IsRadialODESolution ϕ) :
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      deriv2Series (fun ρ ↦ rotSeries θ (ϕ ρ)) r +
        (1 / r) • derivSeries (fun ρ ↦ rotSeries θ (ϕ ρ)) r +
        (1 / r ^ 2) • deriv2Series (fun φ ↦ rotSeries φ (ϕ r)) θ =
      -isoTensorR * rotSeries θ (ϕ r) -
        (2 : ℝ) • ((Real.cos θ • e1R + Real.sin θ • e2R) *
          derivSeries (fun ρ ↦ rotSeries θ (ϕ ρ)) r) -
        (2 : ℝ) • (((-Real.sin θ / r) • e1R + (Real.cos θ / r) • e2R) *
          derivSeries (fun φ ↦ rotSeries φ (ϕ r)) θ)) ∧
    ∀ θ : ℝ, rotSeries θ (ϕ 1) = 1 := by
  rcases hϕ with ⟨hcd, -, hode, hbdry⟩
  refine ⟨fun r hr θ ↦ ?_, fun θ ↦ by rw [hbdry, map_one]⟩
  have hr0 : r ≠ 0 := hr.1.ne'; obtain ⟨hdr, hd2r, hdθ, hd2θ⟩ := polar_rotSeries_derivs ϕ hcd hr θ
  have he2 : ((-Real.sin θ / r) • e1R + (Real.cos θ / r) • e2R) = (1 / r) • rotSeries θ e2R := by
    rw [rotSeries_e2R, smul_add, smul_smul, smul_smul]; ring_nf
  rw [hdr, hd2r, hdθ, hd2θ, ← rotSeries_e1R θ, he2, ← map_mul, smul_mul_assoc, ← map_mul]; ext w
  have hw := congrArg (fun a ↦ WordSeries.coeff w (rotSeries θ a)) (hode r hr)
  simp only [map_add, map_sub, map_smul, neg_smul, map_neg, map_mul, rotSeries_isoTensorR,
    WordSeries.coeff_add, coeff_sub_series, WordSeries.coeff_smul, WordSeries.coeff_neg,
    smul_eq_mul, neg_mul] at hw ⊢
  field_simp; linarith

/-- **Converse Cartesian punctured-disc PDE** for separated radial solutions on `unitDisc \ {0}`. -/
theorem cartesian_lyonsNiPDE_of_isRadialODESolution {ϕ : ℝ → RealTensorSeries}
    (hϕ : IsRadialODESolution ϕ) {Φ : EuclideanSpace ℝ (Fin 2) → RealTensorSeries}
    (hΦ_cd : ∀ w, ContDiffOn ℝ 2 (fun z ↦ WordSeries.coeff w (Φ z)) (unitDisc \ {0}))
    (hΦ_polar : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, Φ (polarPoint r θ) = rotSeries θ (ϕ r)) :
    (∀ z ∈ unitDisc \ {0}, laplacianSeries Φ z =
      -isoTensorR * Φ z - (2 : ℝ) • (e1R * partialSeries 0 Φ z + e2R * partialSeries 1 Φ z)) ∧
    (∀ z ∈ unitCircle, Φ z = 1) := by
  have hpol := polar_lyonsNiPDE_of_isRadialODESolution hϕ
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨r, hrIco, θ, rfl, hrnorm⟩ := exists_polarPoint_of_mem_unitDisc hz.1
    have hrpos : 0 < r := hrnorm ▸ norm_pos_iff.mpr (Set.mem_sdiff_singleton.mp hz).2
    have hrIoo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hrpos, hrIco.2⟩
    have hΦ_at : ∀ w, ContDiffAt ℝ 2 (fun x ↦ WordSeries.coeff w (Φ x)) (polarPoint r θ) :=
      fun w ↦ (hΦ_cd w).contDiffAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
    have hev_r : ∀ w, (fun ρ ↦ WordSeries.coeff w (Φ (polarPoint ρ θ))) =ᶠ[𝓝 r]
        fun ρ ↦ WordSeries.coeff w (rotSeries θ (ϕ ρ)) := fun w ↦
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hrIoo) fun ρ hρ ↦
        congrArg (WordSeries.coeff w) (hΦ_polar ρ ⟨hρ.1.le, hρ.2.le⟩ θ)
    have hfun_θ : ∀ w, (fun φ ↦ WordSeries.coeff w (Φ (polarPoint r φ))) =
        fun φ ↦ WordSeries.coeff w (rotSeries φ (ϕ r)) := fun w ↦
      funext fun φ ↦ congrArg (WordSeries.coeff w) (hΦ_polar r ⟨hrIoo.1.le, hrIoo.2.le⟩ φ)
    have hlap : laplacianSeries Φ (polarPoint r θ) = deriv2Series (fun ρ ↦ rotSeries θ (ϕ ρ)) r +
        (1 / r) • derivSeries (fun ρ ↦ rotSeries θ (ϕ ρ)) r +
        (1 / r ^ 2) • deriv2Series (fun φ ↦ rotSeries φ (ϕ r)) θ := by
      ext w; rw [coeff_laplacianSeries, laplacian_polar (hΦ_at w) hrpos.ne', hfun_θ w]
      rw [(hev_r w).deriv_eq, show iteratedDeriv 2 (fun ρ ↦ WordSeries.coeff w
        (Φ (polarPoint ρ θ))) r = iteratedDeriv 2 (fun ρ ↦ WordSeries.coeff w
        (rotSeries θ (ϕ ρ))) r by
          simp only [iteratedDeriv_succ]
          exact (hev_r w).deriv.deriv_eq]
      simp
    have hp0 : partialSeries 0 Φ (polarPoint r θ) =
        Real.cos θ • derivSeries (fun ρ ↦ rotSeries θ (ϕ ρ)) r -
          (Real.sin θ / r) • derivSeries (fun φ ↦ rotSeries φ (ϕ r)) θ := by
      ext w; rw [coeff_partialSeries, partialZ_zero_polar ((hΦ_at w).differentiableAt (by norm_num))
        hrpos.ne', (hev_r w).deriv_eq, hfun_θ w]; simp [coeff_sub_series]
    have hp1 : partialSeries 1 Φ (polarPoint r θ) =
        Real.sin θ • derivSeries (fun ρ ↦ rotSeries θ (ϕ ρ)) r +
          (Real.cos θ / r) • derivSeries (fun φ ↦ rotSeries φ (ϕ r)) θ := by
      ext w; rw [coeff_partialSeries, partialZ_one_polar ((hΦ_at w).differentiableAt (by norm_num))
        hrpos.ne', (hev_r w).deriv_eq, hfun_θ w]; simp
    rw [hlap, hpol.1 r hrIoo θ, ← hΦ_polar r ⟨hrIoo.1.le, hrIoo.2.le⟩ θ, hp0, hp1]; ext w
    simp only [WordSeries.coeff_add, coeff_sub_series, WordSeries.coeff_smul, smul_eq_mul,
      neg_mul, WordSeries.coeff_neg, mul_add, mul_sub, add_mul, mul_smul_comm, smul_mul_assoc,
      neg_div, neg_smul]; ring
  · obtain ⟨θ, rfl⟩ := exists_polarPoint_of_mem_unitCircle hz
    rw [hΦ_polar 1 ⟨zero_le_one, le_rfl⟩ θ, hpol.2 θ]

/-! ### 6. Radial Power-Series Coefficients and Tensor Recurrence -/

/-- The `n`-th radial tensor coefficient $a_n \in T((\mathbb{R}^2))$ in
$\phi(r) = \sum_{n=0}^{\infty} a_n r^n$. -/
def radialCoeff (n : ℕ) : RealTensorSeries :=
  WordSeries.mk fun w ↦ (polyAtRadial (expectedSigDiscPoly w)).coeff n

@[simp] theorem coeff_radialCoeff (w : FreeMonoid (Fin 2)) (n : ℕ) :
    WordSeries.coeff w (radialCoeff n) =
      (polyAtRadial (expectedSigDiscPoly w)).coeff n := WordSeries.coeff_mk _ _

/-- Wordwise degree vanishing: `coeff w (radialCoeff n) = 0` when `w.toList.length < n`. -/
theorem coeff_radialCoeff_eq_zero_of_lt {w : FreeMonoid (Fin 2)} {n : ℕ}
    (h : w.toList.length < n) : WordSeries.coeff w (radialCoeff n) = 0 := by
  rw [coeff_radialCoeff]; exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((natDegree_polyAtRadial_le _).trans_lt ((totalDegree_expectedSigDiscPoly_le w).trans_lt h))

/-- Homogeneous-level vanishing: $\rho_i[a_n] = 0$ for $i < n$. -/
theorem homogeneousProj_radialCoeff_eq_zero_of_lt {i n : ℕ} (h : i < n) :
    WordSeries.homogeneousProj ℝ (Fin 2) i (radialCoeff n) = 0 := by
  ext w; rw [WordSeries.coeff_homogeneousProj, WordSeries.coeff_zero]
  split_ifs with hw; · exact coeff_radialCoeff_eq_zero_of_lt (hw ▸ h)
  · rfl

/-- Finite degree-`i` polynomial expansion of `radialSig r`. -/
theorem radialSig_eq_sum_radialCoeff (r : ℝ) (i : ℕ) :
    WordSeries.homogeneousProj ℝ (Fin 2) i (radialSig r) =
      ∑ n ∈ Finset.range (i + 1),
        (r ^ n) • WordSeries.homogeneousProj ℝ (Fin 2) i (radialCoeff n) := by
  classical
  ext w; rw [WordSeries.coeff_homogeneousProj, coeff_sum_finset]
  by_cases hw : w.toList.length = i
  · rw [ite_eq_left hw, coeff_radialSig, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      ((natDegree_polyAtRadial_le _).trans ((totalDegree_expectedSigDiscPoly_le w).trans_eq hw)))]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [WordSeries.coeff_smul, smul_eq_mul, WordSeries.coeff_homogeneousProj, ite_eq_left hw,
        coeff_radialCoeff, mul_comm]
  · rw [ite_eq_right hw]; exact (Finset.sum_eq_zero fun n _ ↦ by
      rw [WordSeries.coeff_smul, WordSeries.coeff_homogeneousProj, ite_eq_right hw, smul_zero]).symm

/-- Summability of each word coordinate of $\sum_{n=0}^{\infty} a_n r^n$. -/
theorem summable_coeff_radialCoeff_mul_pow (w : FreeMonoid (Fin 2)) (r : ℝ) :
    Summable fun n : ℕ ↦ WordSeries.coeff w (radialCoeff n) * r ^ n :=
  summable_of_ne_finset_zero (s := Finset.range (w.toList.length + 1)) fun _ hn ↦ by
    rw [coeff_radialCoeff_eq_zero_of_lt (by have := Finset.mem_range.not.mp hn; omega), zero_mul]

/-- Coordinatewise power-series expansion of `radialSig r`. -/
theorem coeff_radialSig_eq_tsum (w : FreeMonoid (Fin 2)) (r : ℝ) :
    WordSeries.coeff w (radialSig r) = ∑' n : ℕ, WordSeries.coeff w (radialCoeff n) * r ^ n := by
  rw [tsum_eq_sum (s := Finset.range (w.toList.length + 1)) fun _ hn ↦ by
      rw [coeff_radialCoeff_eq_zero_of_lt (by have := Finset.mem_range.not.mp hn; omega), zero_mul],
    coeff_radialSig, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      ((natDegree_polyAtRadial_le _).trans (totalDegree_expectedSigDiscPoly_le w)))]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_radialCoeff]

private lemma radialCoeff_ode_coeff (w : FreeMonoid (Fin 2)) (k : ℕ) :
    ((k : ℝ) ^ 2) * WordSeries.coeff w (radialCoeff k) +
      WordSeries.coeff w (rotDeriv ℝ (rotDeriv ℝ (radialCoeff k))) =
    -(if 2 ≤ k then WordSeries.coeff w (isoTensorR * radialCoeff (k - 2)) else 0) -
      2 * ((if 2 ≤ k then
          ((k - 1 : ℕ) : ℝ) * WordSeries.coeff w (e1R * radialCoeff (k - 1)) else 0) +
        (if 1 ≤ k then WordSeries.coeff w (e2R * rotDeriv ℝ (radialCoeff (k - 1))) else 0)) := by
  let P v := polyAtRadial (expectedSigDiscPoly v)
  let R1 (u : FreeMonoid (Fin 2)) : Polynomial ℝ := ∑ j : Fin u.toList.length, ∑ c : Fin 2,
    Polynomial.C (jMatrix ℝ (u.toList[j]) c) * P (FreeMonoid.ofList (u.toList.set j.1 c))
  let R2 : Polynomial ℝ := ∑ j : Fin w.toList.length, ∑ c : Fin 2,
    Polynomial.C (jMatrix ℝ (w.toList[j]) c) * R1 (FreeMonoid.ofList (w.toList.set j.1 c))
  let Iso := match w.toList with
    | c₁ :: c₂ :: rest => if c₁ = c₂ then P (FreeMonoid.ofList rest) else 0 | _ => 0
  let E1 := match w.toList with
    | c :: rest => if c = 0 then (P (FreeMonoid.ofList rest)).derivative else 0 | [] => 0
  let E2 := match w.toList with
    | c :: rest => if c = 1 then R1 (FreeMonoid.ofList rest) else 0 | [] => 0
  have hL : ∀ L : Polynomial ℝ →ₗ[ℝ] ℝ,
      (∀ u, L (R1 u) = WordSeries.coeff u (rotDeriv ℝ (WordSeries.mk fun v ↦ L (P v)))) ∧
      L R2 = WordSeries.coeff w (rotDeriv ℝ (rotDeriv ℝ (WordSeries.mk fun v ↦ L (P v)))) ∧
      L Iso = WordSeries.coeff w (isoTensorR * WordSeries.mk fun v ↦ L (P v)) ∧
      L E2 = WordSeries.coeff w (e2R * rotDeriv ℝ (WordSeries.mk fun v ↦ L (P v))) := fun L ↦ by
    have h1 : ∀ u, L (R1 u) = WordSeries.coeff u (rotDeriv ℝ (WordSeries.mk fun v ↦ L (P v))) :=
      fun u ↦ by
        dsimp only [R1]; rw [map_sum, coeff_rotDeriv]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, WordSeries.coeff_mk]
    refine ⟨h1, ?_, ?_, ?_⟩
    · dsimp only [R2]; rw [map_sum, coeff_rotDeriv]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, h1]
    · rw [coeff_isoTensorR_mul]; dsimp only [Iso]; cases w.toList with
      | nil => simp
      | cons _ t => cases t with | nil => simp | cons _ _ => dsimp only; split_ifs <;> simp
    · rw [coeff_e2R_mul]; dsimp only [E2]; cases w.toList with
      | nil => simp | cons _ _ => dsimp only; split_ifs <;> simp [h1]
  have hpoly : Polynomial.X ^ 2 * (P w).derivative.derivative + Polynomial.X * (P w).derivative +
      R2 = -(Polynomial.X ^ 2 * Iso) -
        Polynomial.C 2 * (Polynomial.X ^ 2 * E1 + Polynomial.X * E2) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite zero_lt_one).mono fun r hr ↦ ?_)
    have hode := congrArg (WordSeries.coeff w) (isRadialODESolution_radialSig.2.2.1 r hr)
    have hLr := hL ⟨⟨fun q ↦ q.eval r, fun _ _ ↦ Polynomial.eval_add⟩,
      fun c p ↦ Polynomial.eval_smul c p r⟩
    have hmk : (WordSeries.mk fun v ↦ (P v).eval r) = radialSig r := by ext v; simp [P]
    have hd1 : derivSeries radialSig r = WordSeries.mk fun v ↦ (P v).derivative.eval r := by
      ext v; rw [coeff_derivSeries, WordSeries.coeff_mk]
      rw [show (fun s ↦ WordSeries.coeff v (radialSig s)) = fun s ↦ (P v).eval s from
        funext fun s ↦ coeff_radialSig v s, Polynomial.deriv]
    have hd2 : WordSeries.coeff w (deriv2Series radialSig r) =
        (P w).derivative.derivative.eval r := by
      rw [coeff_deriv2Series, iteratedDeriv_succ, iteratedDeriv_one, show (fun s ↦ WordSeries.coeff
        w (radialSig s)) = fun s ↦ (P w).eval s from funext fun s ↦ coeff_radialSig w s, show
        deriv (fun s ↦ (P w).eval s) = fun s ↦ (P w).derivative.eval s from
          funext fun _ ↦ Polynomial.deriv _, Polynomial.deriv]
    have he1 : WordSeries.coeff w (e1R * derivSeries radialSig r) = E1.eval r := by
      rw [coeff_e1R_mul, hd1]; dsimp only [E1]
      cases w.toList with | nil => simp | cons _ _ => dsimp only; split_ifs <;> simp
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hmk] at hLr
    simp only [WordSeries.coeff_add, coeff_sub_series, WordSeries.coeff_smul, smul_eq_mul,
      neg_smul, WordSeries.coeff_neg] at hode
    have hd1w := congrArg (WordSeries.coeff w) hd1
    rw [coeff_derivSeries, WordSeries.coeff_mk] at hd1w
    rw [hd2, coeff_derivSeries, hd1w, ← hLr.2.1, ← hLr.2.2.1, he1, ← hLr.2.2.2] at hode
    simp only [Set.mem_ofPred_eq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination hode
  have hc := congrArg (fun q : Polynomial ℝ ↦ q.coeff k) hpoly
  have hLk : ∀ m, (WordSeries.mk fun v ↦ (P v).coeff m) = radialCoeff m :=
    fun m ↦ by ext v; simp [P]
  have hE1 : ∀ m, E1.coeff m =
      ((m + 1 : ℕ) : ℝ) * WordSeries.coeff w (e1R * radialCoeff (m + 1)) := fun m ↦ by
    rw [coeff_e1R_mul]; dsimp only [E1]; cases w.toList with
    | nil => simp
    | cons _ _ => dsimp only; split_ifs <;> simp [Polynomial.coeff_derivative, P, mul_comm]
  have hx1 : ∀ q : Polynomial ℝ, (Polynomial.X * q).coeff k =
      if 1 ≤ k then q.coeff (k - 1) else 0 :=
    fun q ↦ by simpa using Polynomial.coeff_X_pow_mul' q 1 k
  have hR2 := (hL (Polynomial.lcoeff ℝ k)).2.1
  have hIso := fun m ↦ (hL (Polynomial.lcoeff ℝ m)).2.2.1
  have hE2 := fun m ↦ (hL (Polynomial.lcoeff ℝ m)).2.2.2
  simp only [Polynomial.lcoeff_apply, hLk] at hR2 hIso hE2
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hx1, Polynomial.coeff_derivative] at hc
  rw [hR2] at hc
  rcases k with _ | _ | m
  · simp at hc ⊢; linarith
  · simp only [zero_add, show ¬ 2 ≤ 1 by omega, le_rfl, ↓reduceIte, Nat.sub_self, hE2,
      coeff_radialCoeff] at hc ⊢; dsimp only [P] at hc; push_cast at hc ⊢; linear_combination hc
  · rw [show m + 1 + 1 = m + 2 from rfl] at hc ⊢
    simp only [show 2 ≤ m + 2 by omega, show 1 ≤ m + 2 by omega, ↓reduceIte, Nat.add_sub_cancel,
      show m + 2 - 1 = m + 1 by omega, hIso, hE1, hE2, coeff_radialCoeff] at hc ⊢
    dsimp only [P] at hc; push_cast at hc ⊢; linear_combination hc

/-- Degree-$0$ coefficient equation: $f^2[a_0] = 0$. -/
theorem rotDeriv_sq_radialCoeff_zero : rotDeriv ℝ (rotDeriv ℝ (radialCoeff 0)) = 0 := by
  ext w; simpa using radialCoeff_ode_coeff w 0

/-- Degree-$1$ coefficient equation: $a_1 + f^2[a_1] = -2 e_2 \otimes f[a_0]$. -/
theorem radialCoeff_one_add_rotDeriv_sq :
    radialCoeff 1 + rotDeriv ℝ (rotDeriv ℝ (radialCoeff 1)) =
      -(2 : ℝ) • (e2R * rotDeriv ℝ (radialCoeff 0)) := by
  ext w; have h := radialCoeff_ode_coeff w 1
  simp only [WordSeries.coeff_add, neg_smul, WordSeries.coeff_neg, WordSeries.coeff_smul,
    smul_eq_mul]; simpa using h

/-- General degree-$n$ tensor recurrence for the radial coefficients `radialCoeff n` ($n \ge 2$). -/
theorem radialCoeff_recurrence {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) ^ 2) • radialCoeff n + rotDeriv ℝ (rotDeriv ℝ (radialCoeff n)) =
      -isoTensorR * radialCoeff (n - 2) -
        (2 : ℝ) • ((((n : ℝ) - 1) • (e1R * radialCoeff (n - 1))) +
          e2R * rotDeriv ℝ (radialCoeff (n - 1))) := by
  ext w; have h := radialCoeff_ode_coeff w n; have hn1 : 1 ≤ n := by omega
  simp only [hn, hn1, ↓reduceIte, Nat.cast_sub hn1, Nat.cast_one] at h
  simp only [WordSeries.coeff_add, coeff_sub_series, WordSeries.coeff_smul, smul_eq_mul,
    neg_mul, WordSeries.coeff_neg]; exact h

/-- Boundary sum identity from $\phi(1) = \mathbf{1}$. -/
theorem sum_radialCoeff_eq_one (w : FreeMonoid (Fin 2)) :
    ∑ n ∈ Finset.range (w.toList.length + 1), WordSeries.coeff w (radialCoeff n) =
      WordSeries.coeff w (1 : RealTensorSeries) := by
  rw [← congrArg (WordSeries.coeff w) isRadialODESolution_radialSig.2.2.2, coeff_radialSig,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      ((natDegree_polyAtRadial_le _).trans (totalDegree_expectedSigDiscPoly_le w)))]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

end Papers.arxiv_2311_03279
