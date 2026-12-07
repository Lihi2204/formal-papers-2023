
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Michael Persiianov,
   Pavel Dvurechensky, Alexander Gasnikov, "Algorithms for Euclidean-regularised Optimal
   Transport", arXiv:2307.00321 (v2), https://arxiv.org/abs/2307.00321. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.MeasureTheory.OptimalTransport.Finite.TransportMatrix

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.OptimalTransport.Finite.Duality

/-!
# Common Setup, Convex Duality, and Operator Norm for Euclidean-Regularised Optimal Transport

Formalizes the foundational setup of Section 1 and Section 3.1 of Pasechnyuk–Persiianov–
Dvurechensky–Gasnikov (`arXiv:2307.00321v2`), together with the marginal operator norm estimate
Equation (11) (`main.tex:336`) of Section 3.3, on canonical `TauCeti` and `Mathlib` carriers.

## Main declarations

* `Papers.arxiv_2307_00321.isSimplexVec`: discrete probability distributions on finite types,
  bridged to `PMF` and `TauCeti.TransportMatrix`.
* `Papers.arxiv_2307_00321.infNorm`, `Papers.arxiv_2307_00321.otCost`,
  `Papers.arxiv_2307_00321.IsOTOptimal`, `Papers.arxiv_2307_00321.IsEpsOTOptimal`:
  unregularised optimal transport objective and $\varepsilon$-optimality on
  `Matrix.transportPolytope`.
* `Papers.arxiv_2307_00321.regObj`, `Papers.arxiv_2307_00321.regOptPlan`:
  Euclidean-regularised optimal transport objective and its unique minimizer.
* `Papers.arxiv_2307_00321.lagrangian`, `Papers.arxiv_2307_00321.primalFromDual`,
  `Papers.arxiv_2307_00321.dualObj`, `Papers.arxiv_2307_00321.negDualFun`,
  `Papers.arxiv_2307_00321.negDualGrad`: Lagrangian saddle formulation, closed-form primal
  recovery $X(\lambda, \mu)$, dual objective $\varphi(\lambda, \mu)$, and global
  `TauCeti.HasLipschitzGrad` smoothness of $-\varphi$.
* `Papers.arxiv_2307_00321.weak_duality`,
  `Papers.arxiv_2307_00321.exists_optimal_dual_bounded`: weak duality, strong duality, and
  existence of optimal dual multipliers bounded by `√(n + m) * (‖C‖_∞ + γ)`.
* `Papers.arxiv_2307_00321.margOp`, `Papers.arxiv_2307_00321.norm_margOp_le`,
  `Papers.arxiv_2307_00321.opNorm_margOp_eq`: marginal operator $A[X] = (X\mathbf{1}_m,
  X^\top\mathbf{1}_n)$ and its exact operator norm `√(n + m)`.

## Source correspondence

* Section 1: `otCost`, `IsOTOptimal`,
  `IsEpsOTOptimal`, `regObj`, `regOptPlan`, `otCost_regOptPlan_sub_le`.
* Section 3.1: `lagrangian`, `primalFromDual`, `dualObj`,
  `weak_duality`, `exists_optimal_dual_bounded`.
* Section 3.3: `margOp`, `norm_margOp_le`, `opNorm_margOp_eq`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2307_00321

/-! ### Discrete probability simplex and bridges to `PMF` and `TauCeti.TransportMatrix` -/

section Simplex

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A vector `a : ι → ℝ` lies in the unit probability simplex if all entries are nonnegative and
sum to `1`. -/
def isSimplexVec (a : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1

/-- Defining formula for `isSimplexVec`. -/
theorem isSimplexVec_def (a : ι → ℝ) :
    isSimplexVec a = ((∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1) := (rfl)

@[grind =]
theorem isSimplexVec_iff {a : ι → ℝ} :
    isSimplexVec a ↔ (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 := Iff.rfl

/-- Every coordinate of a simplex vector is nonnegative. -/
theorem isSimplexVec.nonneg {a : ι → ℝ} (ha : isSimplexVec a) (i : ι) : 0 ≤ a i := ha.1 i

/-- The coordinates of a simplex vector sum to `1`. -/
theorem isSimplexVec.sum_eq_one {a : ι → ℝ} (ha : isSimplexVec a) : ∑ i, a i = 1 := ha.2

/-- Every index type carrying a simplex vector is nonempty. -/
theorem isSimplexVec.nonempty {a : ι → ℝ} (ha : isSimplexVec a) : Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.1 h
  have hs := ha.2
  simp at hs

/-- Every coordinate of a simplex vector is at most `1`. -/
theorem isSimplexVec.le_one {a : ι → ℝ} (ha : isSimplexVec a) (i : ι) : a i ≤ 1 := by
  rw [← ha.2]
  exact Finset.single_le_sum (fun j _ ↦ ha.1 j) (Finset.mem_univ i)

/-- The squared $\ell_2$ norm of a simplex vector is at most `1`. -/
theorem isSimplexVec.sum_sq_le_one {a : ι → ℝ} (ha : isSimplexVec a) :
    ∑ i, (a i) ^ 2 ≤ 1 := by
  calc ∑ i, (a i) ^ 2 ≤ ∑ i, a i := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [ha.1 i, ha.le_one i]
    _ = 1 := ha.2

/-- Construct a `PMF ι` from a simplex vector `a : ι → ℝ`. -/
def simplexVecToPMF {a : ι → ℝ} (ha : isSimplexVec a) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (a i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ha.1 i, ha.2, ENNReal.ofReal_one]

@[simp]
theorem toReal_simplexVecToPMF {a : ι → ℝ} (ha : isSimplexVec a) (i : ι) :
    (simplexVecToPMF ha i).toReal = a i := by
  simp [simplexVecToPMF, ENNReal.toReal_ofReal (ha.1 i)]

/-- Every `TauCeti.TransportMatrix` between simplex-induced `PMF`s induces an element of
`Matrix.transportPolytope`. -/
theorem transportMatrix_mem_transportPolytope {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b)
    (A : TauCeti.TransportMatrix (simplexVecToPMF ha) (simplexVecToPMF hb)) :
    (Matrix.of fun i j ↦ A.toRealFun (i, j)) ∈ Matrix.transportPolytope a b := by
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  refine ⟨fun i j ↦ A.toRealFun_nonneg (i, j), fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [toReal_simplexVecToPMF] using A.sum_toRealFun_row i
  · simpa [toReal_simplexVecToPMF] using A.sum_toRealFun_col j

/-- Every matrix in `Matrix.transportPolytope a b` yields a `TauCeti.TransportMatrix`. -/
def transportPolytopeToTransportMatrix {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {X : Matrix ι κ ℝ}
    (hX : X ∈ Matrix.transportPolytope a b) :
    TauCeti.TransportMatrix (simplexVecToPMF ha) (simplexVecToPMF hb) :=
  TauCeti.TransportMatrix.ofRealFun (f := fun q ↦ X q.1 q.2) <| by
    rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def] at hX
    refine ⟨fun q ↦ hX.1 q.1 q.2, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa [toReal_simplexVecToPMF] using hX.2.1 i
    · simpa [toReal_simplexVecToPMF] using hX.2.2 j

theorem toRealFun_transportPolytopeToTransportMatrix {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {X : Matrix ι κ ℝ}
    (hX : X ∈ Matrix.transportPolytope a b) (i : ι) (j : κ) :
    (transportPolytopeToTransportMatrix ha hb hX).toRealFun (i, j) = X i j := by
  rw [transportPolytopeToTransportMatrix, TauCeti.TransportMatrix.toRealFun_ofRealFun]

end Simplex

/-! ### Matrix infinity norm, optimal transport, and Euclidean regularisation -/

section InfNorm

variable {ι κ : Type*}

/-- Entrywise supremum norm `‖C‖_∞ = sup_{i, j} |C i j|` of a matrix (`0` if empty or
unbounded). -/
def infNorm (C : Matrix ι κ ℝ) : ℝ :=
  sSup (Set.range fun p : ι × κ ↦ |C p.1 p.2|)

theorem infNorm_def (C : Matrix ι κ ℝ) :
    infNorm C = sSup (Set.range fun p : ι × κ ↦ |C p.1 p.2|) := (rfl)

/-- The infinity norm of any matrix is nonnegative. -/
theorem infNorm_nonneg (C : Matrix ι κ ℝ) : 0 ≤ infNorm C := by
  rw [infNorm_def]
  exact Real.sSup_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ abs_nonneg (C p.1 p.2)

/-- Every entry is bounded in absolute value by `infNorm C`. -/
theorem abs_apply_le_infNorm [Finite ι] [Finite κ] (C : Matrix ι κ ℝ) (i : ι) (j : κ) :
    |C i j| ≤ infNorm C := by
  rw [infNorm_def]
  exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨(i, j), rfl⟩

/-- Every entry is at most `infNorm C`. -/
theorem apply_le_infNorm [Finite ι] [Finite κ] (C : Matrix ι κ ℝ) (i : ι) (j : κ) :
    C i j ≤ infNorm C :=
  (le_abs_self _).trans (abs_apply_le_infNorm C i j)

/-- `infNorm C ≤ M` whenever `0 ≤ M` and every entry satisfies `|C i j| ≤ M`. -/
theorem infNorm_le {C : Matrix ι κ ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i j, |C i j| ≤ M) :
    infNorm C ≤ M := by
  rw [infNorm_def]
  exact Real.sSup_le (fun _ ⟨p, hp⟩ ↦ hp ▸ h p.1 p.2) hM

end InfNorm

section Problems

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma transportPolytope_eq (a : ι → ℝ) (b : κ → ℝ) :
    Matrix.transportPolytope a b =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P a b} := by
  ext P
  exact Matrix.mem_transportPolytope

/-- Linear optimal transport cost `⟨C, X⟩ = ∑ i, ∑ j, C i j * X i j`. -/
def otCost (C X : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * X i j

theorem otCost_def (C X : Matrix ι κ ℝ) :
    otCost C X = ∑ i, ∑ j, C i j * X i j := (rfl)

/-- `otCost C X` coincides with the Frobenius inner product `⟪C, X⟫`. -/
theorem otCost_eq_inner (C X : Matrix ι κ ℝ) : otCost C X = ⟪C, X⟫ := by
  rw [otCost_def, Matrix.frobenius_real_inner_eq_sum_mul]

/-- `otCost C X` matches `TauCeti.TransportMatrix.cost`. -/
theorem otCost_eq_transportMatrix_cost {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {X : Matrix ι κ ℝ}
    (hX : X ∈ Matrix.transportPolytope a b) (C : Matrix ι κ ℝ) :
    otCost C X = (transportPolytopeToTransportMatrix ha hb hX).cost (fun q ↦ C q.1 q.2) := by
  rw [otCost_def, TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toRealFun_transportPolytopeToTransportMatrix]

/-- Continuity of `otCost C`. -/
theorem continuous_otCost (C : Matrix ι κ ℝ) : Continuous (otCost C) := by
  change Continuous fun X : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * X i j
  fun_prop

/-- Predicate asserting that `XStar` is an optimal plan for the unregularised OT problem. -/
def IsOTOptimal (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (XStar : Matrix ι κ ℝ) : Prop :=
  XStar ∈ Matrix.transportPolytope a b ∧ IsMinOn (otCost C) (Matrix.transportPolytope a b) XStar

@[grind =]
theorem isOTOptimal_iff {C : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ} {XStar : Matrix ι κ ℝ} :
    IsOTOptimal C a b XStar ↔
      XStar ∈ Matrix.transportPolytope a b ∧
        IsMinOn (otCost C) (Matrix.transportPolytope a b) XStar := Iff.rfl

/-- Predicate asserting that `X` is an `eps`-optimal feasible transportation plan. -/
def IsEpsOTOptimal (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) (eps : ℝ)
    (X : Matrix ι κ ℝ) : Prop :=
  X ∈ Matrix.transportPolytope a b ∧
    ∀ XStar ∈ Matrix.transportPolytope a b, otCost C X - eps ≤ otCost C XStar

@[grind =]
theorem isEpsOTOptimal_iff {C : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ} {eps : ℝ}
    {X : Matrix ι κ ℝ} :
    IsEpsOTOptimal C a b eps X ↔
      X ∈ Matrix.transportPolytope a b ∧
        ∀ XStar ∈ Matrix.transportPolytope a b, otCost C X - eps ≤ otCost C XStar := Iff.rfl

/-- Nonemptiness of `Matrix.transportPolytope a b` for simplex marginals via `a i * b j`. -/
theorem transportPolytope_nonempty {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) :
    (Matrix.transportPolytope a b).Nonempty := by
  refine ⟨Matrix.vecMulVec a b, ?_⟩
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def]
  refine ⟨fun i j ↦ mul_nonneg (ha.1 i) (hb.1 j), fun i ↦ ?_, fun j ↦ ?_⟩
  · simp [Matrix.vecMulVec_apply, ← Finset.mul_sum, hb.2]
  · simp [Matrix.vecMulVec_apply, ← Finset.sum_mul, ha.2]

/-- Every matrix in `Matrix.transportPolytope a b` has total sum `1` when `a` is a simplex
vector. -/
theorem sum_sum_of_mem_transportPolytope {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) {X : Matrix ι κ ℝ} (hX : X ∈ Matrix.transportPolytope a b) :
    ∑ i, ∑ j, X i j = 1 := by
  rw [Matrix.mem_transportPolytope, Matrix.hasMarginals_def] at hX
  simp_rw [hX.2.1, ha.2]

/-- Every matrix in `Matrix.transportPolytope a b` has squared Frobenius norm at most `1`. -/
theorem sum_sq_le_one_of_mem_transportPolytope {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) {X : Matrix ι κ ℝ} (hX : X ∈ Matrix.transportPolytope a b) :
    ∑ i, ∑ j, (X i j) ^ 2 ≤ 1 := by
  have h1 := sum_sum_of_mem_transportPolytope ha hX
  obtain ⟨hnonneg, hm⟩ := Matrix.mem_transportPolytope.1 hX
  rw [Matrix.hasMarginals_def] at hm
  have hle1 : ∀ i j, X i j ≤ 1 := fun i j ↦ by
    have hle : X i j ≤ ∑ j', X i j' :=
      Finset.single_le_sum (fun j' _ ↦ hnonneg i j') (Finset.mem_univ j)
    exact hle.trans ((hm.1 i).symm ▸ ha.le_one i)
  calc ∑ i, ∑ j, (X i j) ^ 2
      ≤ ∑ i, ∑ j, X i j := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        nlinarith [hnonneg i j, hle1 i j]
    _ = 1 := h1

/-- Any two feasible transport plans differ in cost by at most `infNorm C` when `0 ≤ C`. -/
theorem otCost_sub_le_infNorm {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a)
    {X Y : Matrix ι κ ℝ} (hX : X ∈ Matrix.transportPolytope a b)
    (hY : Y ∈ Matrix.transportPolytope a b) :
    otCost C X - otCost C Y ≤ infNorm C := by
  have hXnn : ∀ i j, 0 ≤ X i j := (Matrix.mem_transportPolytope.1 hX).1
  have hYnn : ∀ i j, 0 ≤ Y i j := (Matrix.mem_transportPolytope.1 hY).1
  have hY0 : 0 ≤ otCost C Y := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hC i j) (hYnn i j)
  have hXub : otCost C X ≤ infNorm C := by
    calc otCost C X = ∑ i, ∑ j, C i j * X i j := otCost_def C X
      _ ≤ ∑ i, ∑ j, infNorm C * X i j := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (apply_le_infNorm C i j) (hXnn i j)
      _ = infNorm C * ∑ i, ∑ j, X i j := by
          simp_rw [← Finset.mul_sum]
      _ = infNorm C := by rw [sum_sum_of_mem_transportPolytope ha hX, mul_one]
  linarith

/-- Existence of an optimal transportation plan for the unregularised problem. -/
theorem exists_isOTOptimal (C : Matrix ι κ ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) :
    ∃ XStar, IsOTOptimal C a b XStar := by
  obtain ⟨XStar, hmem, hmin⟩ :=
    (Matrix.isCompact_setOf_nonneg_hasMarginals a b).exists_isMinOn
      (transportPolytope_eq a b ▸ transportPolytope_nonempty ha hb)
      (continuous_otCost C).continuousOn
  rw [← transportPolytope_eq a b] at hmem hmin
  exact ⟨XStar, hmem, hmin⟩

/-- The Euclidean-regularised optimal transport objective
`f(X) = ⟨C, X⟩ + (γ / 2) * ∑ i, ∑ j, (X i j) ^ 2`. -/
def regObj (C : Matrix ι κ ℝ) (γ : ℝ) (X : Matrix ι κ ℝ) : ℝ :=
  otCost C X + (γ / 2) * ∑ i, ∑ j, (X i j) ^ 2

theorem regObj_def (C : Matrix ι κ ℝ) (γ : ℝ) (X : Matrix ι κ ℝ) :
    regObj C γ X = otCost C X + (γ / 2) * ∑ i, ∑ j, (X i j) ^ 2 := (rfl)

/-- `regObj` expressed with the Frobenius norm squared. -/
theorem regObj_eq_inner_add_norm_sq (C : Matrix ι κ ℝ) (γ : ℝ) (X : Matrix ι κ ℝ) :
    regObj C γ X = ⟪C, X⟫ + (γ / 2) * ‖X‖ ^ 2 := by
  have hnorm : ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq X, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [regObj_def, otCost_eq_inner, hnorm]

/-- Continuity of `regObj C γ`. -/
theorem continuous_regObj (C : Matrix ι κ ℝ) (γ : ℝ) : Continuous (regObj C γ) := by
  change Continuous fun X : Matrix ι κ ℝ ↦
    (∑ i, ∑ j, C i j * X i j) + (γ / 2) * ∑ i, ∑ j, (X i j) ^ 2
  fun_prop

/-- `regObj C γ` satisfies the `γ`-strong-convexity inequality with respect to the Frobenius
norm. -/
theorem strongConvexOn_regObj (C : Matrix ι κ ℝ) (γ : ℝ) :
    StrongConvexOn (Set.univ : Set (Matrix ι κ ℝ)) γ (regObj C γ) := by
  refine ⟨convex_univ, fun X _ Y _ u v _ _ huv ↦ ?_⟩
  rw [regObj_eq_inner_add_norm_sq, regObj_eq_inner_add_norm_sq, regObj_eq_inner_add_norm_sq]
  have hlin : ⟪C, u • X + v • Y⟫ = u * ⟪C, X⟫ + v * ⟪C, Y⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hexp : ∀ i j, C i j * (u • X + v • Y) i j = u * (C i j * X i j) + v * (C i j * Y i j) :=
      fun i j ↦ by
        have hpt : (u • X + v • Y) i j = u * X i j + v * Y i j := rfl
        rw [hpt]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hnorm_sq : ∀ M : Matrix ι κ ℝ, ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq M, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad : ‖u • X + v • Y‖ ^ 2 =
      u * ‖X‖ ^ 2 + v * ‖Y‖ ^ 2 - u * v * ‖X - Y‖ ^ 2 := by
    have hu1 : u = 1 - v := by linarith
    rw [hnorm_sq, hnorm_sq, hnorm_sq, hnorm_sq]
    have hpt : ∀ i j, ((u • X + v • Y) i j) ^ 2 =
        u * (X i j) ^ 2 + v * (Y i j) ^ 2 - u * v * ((X - Y) i j) ^ 2 := fun i j ↦ by
      have h1 : (u • X + v • Y) i j = u * X i j + v * Y i j := rfl
      have h2 : (X - Y) i j = X i j - Y i j := rfl
      rw [h1, h2, hu1]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, hquad]
  dsimp only [smul_eq_mul]
  exact le_of_eq (by ring)

/-- Uniqueness of minimizers of `regObj C γ` on `Matrix.transportPolytope a b` for `0 < γ`. -/
theorem eq_of_isMinOn_regObj {C : Matrix ι κ ℝ} {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} {X Y : Matrix ι κ ℝ}
    (hX : X ∈ Matrix.transportPolytope a b) (hY : Y ∈ Matrix.transportPolytope a b)
    (hXmin : IsMinOn (regObj C γ) (Matrix.transportPolytope a b) X)
    (hYmin : IsMinOn (regObj C γ) (Matrix.transportPolytope a b) Y) :
    X = Y := by
  have hmid : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y ∈ Matrix.transportPolytope a b := by
    have hconv : Convex ℝ (Matrix.transportPolytope a b) := by
      rw [transportPolytope_eq]
      exact Matrix.convex_setOf_nonneg_hasMarginals a b
    exact hconv hX hY (by norm_num) (by norm_num) (by norm_num)
  have hle1 : regObj C γ X ≤ regObj C γ ((1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y) :=
    isMinOn_iff.1 hXmin _ hmid
  have hle2 : regObj C γ Y ≤ regObj C γ X := isMinOn_iff.1 hYmin _ hX
  have hle3 : regObj C γ X ≤ regObj C γ Y := isMinOn_iff.1 hXmin _ hY
  have hsc := (strongConvexOn_regObj C γ).2 (Set.mem_univ X) (Set.mem_univ Y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp only [smul_eq_mul] at hsc
  have hsq : ‖X - Y‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
    (by nlinarith [norm_nonneg (X - Y)]) (norm_nonneg _)))

/-- Existence and uniqueness of the minimizer of `regObj C γ` on `Matrix.transportPolytope a b`. -/
theorem existsUnique_isMinOn_regObj (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    ∃! XStar ∈ Matrix.transportPolytope a b,
      IsMinOn (regObj C γ) (Matrix.transportPolytope a b) XStar := by
  obtain ⟨XStar, hmem, hmin⟩ :=
    (Matrix.isCompact_setOf_nonneg_hasMarginals a b).exists_isMinOn
      (transportPolytope_eq a b ▸ transportPolytope_nonempty ha hb)
      (continuous_regObj C γ).continuousOn
  rw [← transportPolytope_eq a b] at hmem hmin
  exact ⟨XStar, ⟨hmem, hmin⟩, fun Y ⟨hYmem, hYmin⟩ ↦
    eq_of_isMinOn_regObj hγ hYmem hmem hYmin hmin⟩

/-- The unique minimizer of the Euclidean-regularised OT problem `regObj C γ` on
`Matrix.transportPolytope a b` (defaults to `0` if `γ ≤ 0` or marginals are non-simplex). -/
def regOptPlan (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ) : Matrix ι κ ℝ := by
  classical
  exact if h : 0 < γ ∧ isSimplexVec a ∧ isSimplexVec b then
    Classical.choose (existsUnique_isMinOn_regObj C h.1 h.2.1 h.2.2)
  else 0

theorem regOptPlan_mem_transportPolytope (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    regOptPlan C γ a b ∈ Matrix.transportPolytope a b := by
  have h : 0 < γ ∧ isSimplexVec a ∧ isSimplexVec b := ⟨hγ, ha, hb⟩
  classical
  rw [regOptPlan]
  split_ifs
  exact (Classical.choose_spec (existsUnique_isMinOn_regObj C hγ ha hb)).1.1

theorem isMinOn_regObj_regOptPlan (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    IsMinOn (regObj C γ) (Matrix.transportPolytope a b) (regOptPlan C γ a b) := by
  have h : 0 < γ ∧ isSimplexVec a ∧ isSimplexVec b := ⟨hγ, ha, hb⟩
  classical
  rw [regOptPlan]
  split_ifs
  exact (Classical.choose_spec (existsUnique_isMinOn_regObj C hγ ha hb)).1.2

theorem eq_regOptPlan_of_isMinOn (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {X : Matrix ι κ ℝ} (hX : X ∈ Matrix.transportPolytope a b)
    (hmin : IsMinOn (regObj C γ) (Matrix.transportPolytope a b) X) :
    X = regOptPlan C γ a b :=
  eq_of_isMinOn_regObj hγ hX (regOptPlan_mem_transportPolytope C hγ ha hb) hmin
    (isMinOn_regObj_regOptPlan C hγ ha hb)

/-- Regularisation gap: the unregularised cost of `regOptPlan C γ a b` exceeds any feasible plan's
cost by at most `γ / 2`. -/
theorem otCost_regOptPlan_sub_le (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b)
    {X : Matrix ι κ ℝ} (hX : X ∈ Matrix.transportPolytope a b) :
    otCost C (regOptPlan C γ a b) - otCost C X ≤ γ / 2 := by
  have hmin := isMinOn_iff.1 (isMinOn_regObj_regOptPlan C hγ ha hb) X hX
  rw [regObj_def, regObj_def] at hmin
  have hnn : 0 ≤ (γ / 2) * ∑ i, ∑ j, (regOptPlan C γ a b i j) ^ 2 :=
    mul_nonneg (half_pos hγ).le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : ∑ i, ∑ j, (X i j) ^ 2 ≤ 1 := sum_sq_le_one_of_mem_transportPolytope ha hX
  nlinarith

end Problems

/-! ### Lagrangian, dual problem, weak duality, and strong duality -/

section PrimalFromDual

variable {ι κ : Type*}

/-- Closed-form primal plan `X(λ, μ)_{ij} = max 0 (-C_{ij} - λ_i - μ_j) / γ`
(`0` if `γ ≤ 0`). -/
def primalFromDual (C : Matrix ι κ ℝ) (γ : ℝ) (lam : ι → ℝ) (mu : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ if 0 < γ then max 0 (-C i j - lam i - mu j) / γ else 0

theorem primalFromDual_def (C : Matrix ι κ ℝ) (γ : ℝ) (lam : ι → ℝ) (mu : κ → ℝ) :
    primalFromDual C γ lam mu =
      Matrix.of fun i j ↦ if 0 < γ then max 0 (-C i j - lam i - mu j) / γ else 0 := (rfl)

@[simp, grind =]
theorem primalFromDual_apply {C : Matrix ι κ ℝ} {γ : ℝ} (hγ : 0 < γ)
    (lam : ι → ℝ) (mu : κ → ℝ) (i : ι) (j : κ) :
    primalFromDual C γ lam mu i j = max 0 (-C i j - lam i - mu j) / γ := by
  simp [primalFromDual_def, hγ]

theorem primalFromDual_nonneg {C : Matrix ι κ ℝ} {γ : ℝ} (hγ : 0 < γ)
    (lam : ι → ℝ) (mu : κ → ℝ) (i : ι) (j : κ) :
    0 ≤ primalFromDual C γ lam mu i j := by
  rw [primalFromDual_apply hγ]
  exact div_nonneg (le_max_left _ _) hγ.le

end PrimalFromDual

section Duality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Lagrangian
`L(X, λ, μ) = ⟨C, X⟩ + (γ / 2) ‖X‖_2^2 + λ^T (X 1_m - a) + μ^T (X^T 1_n - b)`. -/
def lagrangian (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X : Matrix ι κ ℝ) (lam : ι → ℝ) (mu : κ → ℝ) : ℝ :=
  regObj C γ X + (∑ i, lam i * ((∑ j, X i j) - a i)) +
    ∑ j, mu j * ((∑ i, X i j) - b j)

theorem lagrangian_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (X : Matrix ι κ ℝ) (lam : ι → ℝ) (mu : κ → ℝ) :
    lagrangian C γ a b X lam mu =
      regObj C γ X + (∑ i, lam i * ((∑ j, X i j) - a i)) +
        ∑ j, mu j * ((∑ i, X i j) - b j) := (rfl)

/-- When `X` has marginals `(a, b)`, `lagrangian C γ a b X lam mu = regObj C γ X`. -/
theorem lagrangian_eq_regObj_of_hasMarginals (C : Matrix ι κ ℝ) (γ : ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {X : Matrix ι κ ℝ} (hX : Matrix.HasMarginals X a b)
    (lam : ι → ℝ) (mu : κ → ℝ) :
    lagrangian C γ a b X lam mu = regObj C γ X := by
  rw [Matrix.hasMarginals_def] at hX
  simp [lagrangian_def, hX.1, hX.2]

/-- The dual objective
`φ(λ, μ) = -(1 / (2γ)) ∑ j, ∑ i, max(0, -C_{ij} - λ_i - μ_j)^2 - λ^T a - μ^T b`. -/
def dualObj (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (lam : ι → ℝ) (mu : κ → ℝ) : ℝ :=
  -(1 / (2 * γ)) * ∑ j, ∑ i, (max 0 (-C i j - lam i - mu j)) ^ 2 -
    (∑ i, lam i * a i) - ∑ j, mu j * b j

theorem dualObj_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (lam : ι → ℝ) (mu : κ → ℝ) :
    dualObj C γ a b lam mu =
      -(1 / (2 * γ)) * ∑ j, ∑ i, (max 0 (-C i j - lam i - mu j)) ^ 2 -
        (∑ i, lam i * a i) - ∑ j, mu j * b j := (rfl)

private lemma quad_compl_identity {γ s x : ℝ} (hγ : 0 < γ) :
    (γ / 2) * x ^ 2 - s * x =
      -(1 / (2 * γ)) * (max 0 s) ^ 2 + (γ / 2) * (x - max 0 s / γ) ^ 2 +
        (max 0 s - s) * x := by
  rcases le_total 0 s with hs | hs
  · rw [max_eq_right hs]
    field_simp [hγ.ne']
    ring
  · rw [max_eq_left hs]
    ring

/-- **Fundamental Lagrangian completion-of-squares identity**: for any nonnegative matrix `X` and
any `0 < γ`,
`dualObj + (γ / 2) * ‖X - primalFromDual lam mu‖_F^2 ≤ lagrangian X lam mu`,
with equality at `X = primalFromDual lam mu`. -/
theorem dualObj_add_half_mul_norm_sq_le_lagrangian (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {X : Matrix ι κ ℝ} (hX : ∀ i j, 0 ≤ X i j)
    (lam : ι → ℝ) (mu : κ → ℝ) :
    dualObj C γ a b lam mu + (γ / 2) * ∑ i, ∑ j, (X i j - primalFromDual C γ lam mu i j) ^ 2 ≤
      lagrangian C γ a b X lam mu := by
  have hexpand : lagrangian C γ a b X lam mu =
      (∑ i, ∑ j, ((γ / 2) * (X i j) ^ 2 - (-C i j - lam i - mu j) * X i j)) -
        (∑ i, lam i * a i) - ∑ j, mu j * b j := by
    rw [lagrangian_def, regObj_def, otCost_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ j, ∑ i, mu j * X i j = ∑ i, ∑ j, mu j * X i j := Finset.sum_comm
    rw [h2]
    have hsum : ∑ i, ∑ j, C i j * X i j + ∑ i, ∑ j, (γ / 2) * (X i j) ^ 2 +
        ∑ i, ∑ j, lam i * X i j + ∑ i, ∑ j, mu j * X i j =
        ∑ i, ∑ j, (γ / 2) * (X i j) ^ 2 - ∑ i, ∑ j, (-C i j - lam i - mu j) * X i j := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  have hquad : ∀ i j, -(1 / (2 * γ)) * (max 0 (-C i j - lam i - mu j)) ^ 2 +
      (γ / 2) * (X i j - primalFromDual C γ lam mu i j) ^ 2 ≤
      (γ / 2) * (X i j) ^ 2 - (-C i j - lam i - mu j) * X i j := fun i j ↦ by
    rw [primalFromDual_apply hγ]
    have hid := quad_compl_identity (γ := γ) (s := -C i j - lam i - mu j) (x := X i j) hγ
    have hnonneg : 0 ≤ (max 0 (-C i j - lam i - mu j) - (-C i j - lam i - mu j)) * X i j :=
      mul_nonneg (sub_nonneg.2 (le_max_right _ _)) (hX i j)
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hquad i j
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcomm : ∑ i, ∑ j, (max 0 (-C i j - lam i - mu j)) ^ 2 =
      ∑ j, ∑ i, (max 0 (-C i j - lam i - mu j)) ^ 2 := Finset.sum_comm
  rw [hexpand, dualObj_def, ← hcomm]
  linarith

/-- At `X = primalFromDual C γ lam mu`, the Lagrangian equals `dualObj`. -/
theorem lagrangian_primalFromDual (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) (lam : ι → ℝ) (mu : κ → ℝ) :
    lagrangian C γ a b (primalFromDual C γ lam mu) lam mu = dualObj C γ a b lam mu := by
  have hexpand : lagrangian C γ a b (primalFromDual C γ lam mu) lam mu =
      (∑ i, ∑ j, ((γ / 2) * (primalFromDual C γ lam mu i j) ^ 2 -
        (-C i j - lam i - mu j) * primalFromDual C γ lam mu i j)) -
        (∑ i, lam i * a i) - ∑ j, mu j * b j := by
    rw [lagrangian_def, regObj_def, otCost_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h2 : ∑ j, ∑ i, mu j * primalFromDual C γ lam mu i j =
        ∑ i, ∑ j, mu j * primalFromDual C γ lam mu i j := Finset.sum_comm
    rw [h2]
    have hsum : ∑ i, ∑ j, C i j * primalFromDual C γ lam mu i j +
        ∑ i, ∑ j, (γ / 2) * (primalFromDual C γ lam mu i j) ^ 2 +
        ∑ i, ∑ j, lam i * primalFromDual C γ lam mu i j +
        ∑ i, ∑ j, mu j * primalFromDual C γ lam mu i j =
        ∑ i, ∑ j, (γ / 2) * (primalFromDual C γ lam mu i j) ^ 2 -
          ∑ i, ∑ j, (-C i j - lam i - mu j) * primalFromDual C γ lam mu i j := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    linarith
  have hterm : ∀ i j,
      (γ / 2) * (primalFromDual C γ lam mu i j) ^ 2 -
        (-C i j - lam i - mu j) * primalFromDual C γ lam mu i j =
      -(1 / (2 * γ)) * (max 0 (-C i j - lam i - mu j)) ^ 2 := fun i j ↦ by
    rw [primalFromDual_apply hγ]
    rcases le_total 0 (-C i j - lam i - mu j) with hs | hs
    · rw [max_eq_right hs]; field_simp [hγ.ne']; ring
    · rw [max_eq_left hs]; simp
  simp_rw [hexpand, hterm, ← Finset.mul_sum]
  rw [dualObj_def, Finset.sum_comm]

/-- **Weak duality**: for any feasible `X ∈ Matrix.transportPolytope a b` and any `(lam, mu)`,
`dualObj C γ a b lam mu ≤ regObj C γ X`. -/
theorem weak_duality (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {X : Matrix ι κ ℝ} (hX : X ∈ Matrix.transportPolytope a b)
    (lam : ι → ℝ) (mu : κ → ℝ) :
    dualObj C γ a b lam mu ≤ regObj C γ X := by
  have h := dualObj_add_half_mul_norm_sq_le_lagrangian C hγ a b
    (Matrix.mem_transportPolytope.1 hX).1 lam mu
  rw [lagrangian_eq_regObj_of_hasMarginals C γ (Matrix.mem_transportPolytope.1 hX).2] at h
  have hnn : 0 ≤ (γ / 2) * ∑ i, ∑ j, (X i j - primalFromDual C γ lam mu i j) ^ 2 :=
    mul_nonneg (half_pos hγ).le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Lower bound on the suboptimality of a nonnegative plan `X` against the primal-dual gap at
`(lam, mu)` (needed in Section 3.3 for Theorem 3.3). -/
theorem half_mul_norm_sq_sub_regOptPlan_le_of_dual (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) {X : Matrix ι κ ℝ} (hX : ∀ i j, 0 ≤ X i j)
    (lamStar : ι → ℝ) (muStar : κ → ℝ)
    (hopt : primalFromDual C γ lamStar muStar = regOptPlan C γ a b) :
    (γ / 2) * ‖X - regOptPlan C γ a b‖ ^ 2 ≤
      lagrangian C γ a b X lamStar muStar - dualObj C γ a b lamStar muStar := by
  have h := dualObj_add_half_mul_norm_sq_le_lagrangian C hγ a b hX lamStar muStar
  rw [hopt] at h
  have hnorm : ‖X - regOptPlan C γ a b‖ ^ 2 =
      ∑ i, ∑ j, (X i j - regOptPlan C γ a b i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (X - regOptPlan C γ a b),
      Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sq]
  rw [hnorm]
  linarith

/-! ### Strong duality and bounded optimal dual multipliers -/

private lemma regOptPlan_kkt_linear (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    let XStar := regOptPlan C γ a b
    let c' : ι × κ → ℝ := fun q ↦ C q.1 q.2 + γ * XStar q.1 q.2
    ∀ B : TauCeti.TransportMatrix (simplexVecToPMF ha) (simplexVecToPMF hb),
      (transportPolytopeToTransportMatrix ha hb
        (regOptPlan_mem_transportPolytope C hγ ha hb)).cost c' ≤ B.cost c' := by
  intro XStar c' B
  let Y : Matrix ι κ ℝ := Matrix.of fun i j ↦ B.toRealFun (i, j)
  have hY : Y ∈ Matrix.transportPolytope a b := transportMatrix_mem_transportPolytope ha hb B
  have hX : XStar ∈ Matrix.transportPolytope a b := regOptPlan_mem_transportPolytope C hγ ha hb
  have hconv : Convex ℝ (Matrix.transportPolytope a b) := by
    rw [transportPolytope_eq]
    exact Matrix.convex_setOf_nonneg_hasMarginals a b
  have hmin := isMinOn_regObj_regOptPlan C hγ ha hb
  have hdiff : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ ∑ i, ∑ j, c' (i, j) * (Y i j - XStar i j) +
        t * ((γ / 2) * ∑ i, ∑ j, (Y i j - XStar i j) ^ 2) := by
    intro t ht0 ht1
    have hmem : (1 - t) • XStar + t • Y ∈ Matrix.transportPolytope a b :=
      hconv hX hY (sub_nonneg.2 ht1) ht0.le (by ring)
    have hle := isMinOn_iff.1 hmin _ hmem
    have hexp : regObj C γ ((1 - t) • XStar + t • Y) - regObj C γ XStar =
        t * (∑ i, ∑ j, c' (i, j) * (Y i j - XStar i j)) +
        t ^ 2 * ((γ / 2) * ∑ i, ∑ j, (Y i j - XStar i j) ^ 2) := by
      simp only [regObj_def, otCost_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c']
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hpos : 0 ≤ regObj C γ ((1 - t) • XStar + t • Y) - regObj C γ XStar := sub_nonneg.2 hle
    rw [hexp] at hpos
    have hdiv : 0 ≤ (t * (∑ i, ∑ j, c' (i, j) * (Y i j - XStar i j)) +
        t ^ 2 * ((γ / 2) * ∑ i, ∑ j, (Y i j - XStar i j) ^ 2)) / t :=
      div_nonneg hpos ht0.le
    refine hdiv.trans_eq ?_
    field_simp [ht0.ne']
  have hlim : 0 ≤ ∑ i, ∑ j, c' (i, j) * (Y i j - XStar i j) := by
    by_contra hlt
    push Not at hlt
    set L : ℝ := ∑ i, ∑ j, c' (i, j) * (Y i j - XStar i j)
    set Q : ℝ := (γ / 2) * ∑ i, ∑ j, (Y i j - XStar i j) ^ 2
    have hQ : 0 ≤ Q := mul_nonneg (half_pos hγ).le
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    set t : ℝ := min (1 : ℝ) ((-L) / (2 * (Q + 1)))
    have ht0 : 0 < t := lt_min one_pos (div_pos (neg_pos.2 hlt) (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have h1 := hdiff t ht0 ht1
    have htQ : t * Q ≤ (-L) / 2 := by
      have ht_le : t ≤ (-L) / (2 * (Q + 1)) := min_le_right _ _
      calc t * Q ≤ ((-L) / (2 * (Q + 1))) * Q := mul_le_mul_of_nonneg_right ht_le hQ
        _ = (-L) / 2 * (Q / (Q + 1)) := by field_simp [show Q + 1 ≠ 0 by linarith]
        _ ≤ (-L) / 2 * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by linarith)).2 (by linarith)) (by linarith)
        _ = (-L) / 2 := mul_one _
    change 0 ≤ L + t * Q at h1
    linarith
  have hXcost : (transportPolytopeToTransportMatrix ha hb hX).cost c' =
      ∑ i, ∑ j, c' (i, j) * XStar i j := by
    rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toRealFun_transportPolytopeToTransportMatrix]
  have hBcost : B.cost c' = ∑ i, ∑ j, c' (i, j) * Y i j := by
    rw [TauCeti.TransportMatrix.cost_def, Fintype.sum_prod_type]
    rfl
  rw [hXcost, hBcost]
  have hsub : ∑ i, ∑ j, c' (i, j) * Y i j - ∑ i, ∑ j, c' (i, j) * XStar i j =
      ∑ i, ∑ j, c' (i, j) * (Y i j - XStar i j) := by
    simp_rw [← Finset.sum_sub_distrib, mul_sub]
  linarith

/-- **Strong duality and bounded optimal dual multipliers**: for `0 < γ`, `0 ≤ C`, and simplex
marginals `a, b`, there exist optimal dual multipliers `(lamStar, muStar)` such that
`primalFromDual C γ lamStar muStar = regOptPlan C γ a b`,
`dualObj C γ a b lamStar muStar = regObj C γ (regOptPlan C γ a b)`, and
`∀ i, |lamStar i| ≤ infNorm C + γ` and `∀ j, |muStar j| ≤ infNorm C + γ`. -/
theorem exists_optimal_dual_bounded {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) :
    ∃ (lamStar : ι → ℝ) (muStar : κ → ℝ),
      primalFromDual C γ lamStar muStar = regOptPlan C γ a b ∧
      dualObj C γ a b lamStar muStar = regObj C γ (regOptPlan C γ a b) ∧
      (∀ i, |lamStar i| ≤ infNorm C + γ) ∧
      (∀ j, |muStar j| ≤ infNorm C + γ) ∧
      (∀ lam mu, dualObj C γ a b lam mu ≤ dualObj C γ a b lamStar muStar) := by
  classical
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  set XStar := regOptPlan C γ a b
  have hXmem : XStar ∈ Matrix.transportPolytope a b := regOptPlan_mem_transportPolytope C hγ ha hb
  set c' : ι × κ → ℝ := fun q ↦ C q.1 q.2 + γ * XStar q.1 q.2
  have hc' : ∀ i j, 0 ≤ c' (i, j) ∧ c' (i, j) ≤ infNorm C + γ := fun i j ↦ by
    obtain ⟨hXnn, hXm⟩ := Matrix.mem_transportPolytope.1 hXmem
    rw [Matrix.hasMarginals_def] at hXm
    have hXle : XStar i j ≤ 1 := by
      have hr : XStar i j ≤ ∑ j', XStar i j' :=
        Finset.single_le_sum (fun j' _ ↦ hXnn i j') (Finset.mem_univ j)
      exact hr.trans ((hXm.1 i).symm ▸ ha.le_one i)
    refine ⟨add_nonneg (hC i j) (mul_nonneg hγ.le (hXnn i j)), ?_⟩
    exact add_le_add (apply_le_infNorm C i j) (mul_le_of_le_one_right hγ.le hXle)
  let A := transportPolytopeToTransportMatrix ha hb hXmem
  have hAopt := regOptPlan_kkt_linear C hγ ha hb
  obtain ⟨φ, ψ, hfeas, hsupp⟩ :=
    (TauCeti.TransportMatrix.forall_cost_le_iff_exists_forall_add_le_and_support_subset_contactSet
      A c').1 hAopt
  have hcompl : ∀ i j, XStar i j ≠ 0 → φ i + ψ j = c' (i, j) := fun i j hij ↦ by
    have hmemA : (i, j) ∈ A.toPMF.support := by
      rw [PMF.mem_support_iff, TauCeti.TransportMatrix.toPMF_apply]
      intro h0
      have htr : A.toRealFun (i, j) = 0 := by rw [TauCeti.TransportMatrix.toRealFun_apply, h0]; simp
      rw [toRealFun_transportPolytopeToTransportMatrix] at htr
      exact hij htr
    exact (TauCeti.mk_mem_contactSet_coe_iff c' φ ψ i j).1 (hsupp hmemA)
  let ψ₁ : κ → ℝ := fun j ↦ ⨅ i, (c' (i, j) - φ i)
  let φ₁ : ι → ℝ := fun i ↦ ⨅ j, (c' (i, j) - ψ₁ j)
  have hψ₁le : ∀ i j, ψ₁ j ≤ c' (i, j) - φ i := fun i j ↦
    ciInf_le (Finite.bddBelow_range _) i
  have hφ₁le : ∀ i j, φ₁ i ≤ c' (i, j) - ψ₁ j := fun i j ↦
    ciInf_le (Finite.bddBelow_range _) j
  have hmonoψ₁ : ∀ j, ψ j ≤ ψ₁ j := fun j ↦ le_ciInf fun i ↦ by linarith [hfeas i j]
  have hmonoφ₁ : ∀ i, φ i ≤ φ₁ i := fun i ↦ le_ciInf fun j ↦ by linarith [hψ₁le i j]
  have hex_pos : ∃ p : ι × κ, XStar p.1 p.2 ≠ 0 := by
    by_contra h0
    push Not at h0
    have hsum := sum_sum_of_mem_transportPolytope ha hXmem
    have h0' : ∀ i j, XStar i j = 0 := fun i j ↦ h0 (i, j)
    simp [h0'] at hsum
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hex_pos
  let φ₂ : ι → ℝ := fun i ↦ φ₁ i - φ₁ i₀
  let ψ₂ : κ → ℝ := fun j ↦ ψ₁ j + φ₁ i₀
  let ψ₃ : κ → ℝ := fun j ↦ ⨅ i, (c' (i, j) - φ₂ i)
  have hfeas₃ : ∀ i j, φ₂ i + ψ₃ j ≤ c' (i, j) := fun i j ↦ by
    have : ψ₃ j ≤ c' (i, j) - φ₂ i := ciInf_le (Finite.bddBelow_range _) i
    linarith
  have hcompl₃ : ∀ i j, XStar i j ≠ 0 → φ₂ i + ψ₃ j = c' (i, j) := fun i j hij ↦ by
    have h1 := hcompl i j hij
    have h2 : φ₁ i + ψ₁ j ≤ c' (i, j) := by linarith [hφ₁le i j]
    have hφeq : φ₁ i = φ i := by linarith [hmonoφ₁ i, hmonoψ₁ j]
    have hψeq : ψ₁ j = ψ j := by linarith [hmonoφ₁ i, hmonoψ₁ j]
    have h2' : φ₂ i + ψ₂ j = c' (i, j) := by dsimp [φ₂, ψ₂]; linarith
    have hmono₃ : ψ₂ j ≤ ψ₃ j := le_ciInf fun i' ↦ by
      have : φ₂ i' + ψ₂ j ≤ c' (i', j) := by dsimp [φ₂, ψ₂]; linarith [hφ₁le i' j]
      linarith
    linarith [hfeas₃ i j]
  set M : ℝ := infNorm C + γ
  have hM : 0 ≤ M := add_nonneg (infNorm_nonneg C) hγ.le
  have hψ₂_ub : ∀ j, ψ₂ j ≤ M := fun j ↦ by
    have h1 := hφ₁le i₀ j
    have h2 := (hc' i₀ j).2
    dsimp [ψ₂]; linarith
  have hφ₂_i₀ : φ₂ i₀ = 0 := sub_self _
  have hψ₂_j₀ : 0 ≤ ψ₂ j₀ := by
    have h1 := hcompl i₀ j₀ hij₀
    have h2 : φ₁ i₀ + ψ₁ j₀ ≤ c' (i₀, j₀) := by linarith [hφ₁le i₀ j₀]
    have hφeq : φ₁ i₀ = φ i₀ := by linarith [hmonoφ₁ i₀, hmonoψ₁ j₀]
    have hψeq : ψ₁ j₀ = ψ j₀ := by linarith [hmonoφ₁ i₀, hmonoψ₁ j₀]
    have h0 := (hc' i₀ j₀).1
    dsimp [ψ₂]; linarith
  have hφ₂_bd : ∀ i, |φ₂ i| ≤ M := fun i ↦ by
    obtain ⟨j₁, hj₁⟩ := exists_eq_ciInf_of_finite (f := fun j ↦ c' (i, j) - ψ₁ j)
    have hlb : -M ≤ φ₂ i := by
      have hval : φ₂ i = c' (i, j₁) - ψ₂ j₁ := by dsimp [φ₂, ψ₂, φ₁]; linarith [hj₁]
      linarith [(hc' i j₁).1, hψ₂_ub j₁]
    have hub : φ₂ i ≤ M := by
      have hfeas₂ : φ₂ i + ψ₂ j₀ ≤ c' (i, j₀) := by dsimp [φ₂, ψ₂]; linarith [hφ₁le i j₀]
      linarith [(hc' i j₀).2, hψ₂_j₀]
    exact abs_le.2 ⟨hlb, hub⟩
  have hψ₃_bd : ∀ j, |ψ₃ j| ≤ M := fun j ↦ by
    refine abs_le.2 ⟨le_ciInf fun i ↦ ?_, (ciInf_le (Finite.bddBelow_range _) i₀).trans ?_⟩
    · linarith [(hc' i j).1, (abs_le.1 (hφ₂_bd i)).2]
    · rw [hφ₂_i₀, sub_zero]; exact (hc' i₀ j).2
  have hpr : primalFromDual C γ (-φ₂) (-ψ₃) = XStar := by
    ext i j
    rw [primalFromDual_apply hγ]
    simp only [Pi.neg_apply]
    by_cases hij : XStar i j = 0
    · have hle : -C i j - -φ₂ i - -ψ₃ j ≤ 0 := by
        have h1 := hfeas₃ i j
        dsimp [c'] at h1
        rw [hij, mul_zero, add_zero] at h1
        linarith
      rw [max_eq_left hle, zero_div, hij]
    · have heq := hcompl₃ i j hij
      dsimp [c'] at heq
      have hpos : 0 ≤ -C i j - -φ₂ i - -ψ₃ j := by
        have hnn : 0 ≤ XStar i j := (Matrix.mem_transportPolytope.1 hXmem).1 i j
        nlinarith [mul_nonneg hγ.le hnn]
      rw [max_eq_right hpos]
      have hval : -C i j - -φ₂ i - -ψ₃ j = γ * XStar i j := by linarith
      rw [hval]
      field_simp [hγ.ne']
  have hdeq : dualObj C γ a b (-φ₂) (-ψ₃) = regObj C γ XStar := by
    rw [← lagrangian_primalFromDual C hγ a b (-φ₂) (-ψ₃), hpr,
      lagrangian_eq_regObj_of_hasMarginals C γ (Matrix.mem_transportPolytope.1 hXmem).2]
  refine ⟨-φ₂, -ψ₃, hpr, hdeq, fun i ↦ ?_, fun j ↦ ?_, fun lam mu ↦ ?_⟩
  · simpa [abs_neg] using hφ₂_bd i
  · simpa [abs_neg] using hψ₃_bd j
  · rw [hdeq]
    exact weak_duality C hγ a b hXmem lam mu

end Duality

/-! ### Dual Euclidean space, gradient smoothness, and marginal operator norm -/

section DualVec

variable {ι κ : Type*}

/-- Pack dual vectors `(lam, mu)` into `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def pairToVec (lam : ι → ℝ) (mu : κ → ℝ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim lam mu)

/-- Extract the `λ` block from `v : EuclideanSpace ℝ (ι ⊕ κ)`. -/
def vecLam (v : EuclideanSpace ℝ (ι ⊕ κ)) (i : ι) : ℝ := v (.inl i)

/-- Extract the `μ` block from `v : EuclideanSpace ℝ (ι ⊕ κ)`. -/
def vecMu (v : EuclideanSpace ℝ (ι ⊕ κ)) (j : κ) : ℝ := v (.inr j)

@[simp, grind =]
theorem vecLam_pairToVec (lam : ι → ℝ) (mu : κ → ℝ) (i : ι) :
    vecLam (pairToVec lam mu) i = lam i := (rfl)

@[simp, grind =]
theorem vecMu_pairToVec (lam : ι → ℝ) (mu : κ → ℝ) (j : κ) :
    vecMu (pairToVec lam mu) j = mu j := (rfl)

@[simp]
theorem pairToVec_vecLam_vecMu (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    pairToVec (vecLam v) (vecMu v) = v := by
  ext x
  cases x <;> rfl

@[simp, grind =]
theorem pairToVec_apply_inl (lam : ι → ℝ) (mu : κ → ℝ) (i : ι) :
    pairToVec lam mu (.inl i) = lam i := (rfl)

@[simp, grind =]
theorem pairToVec_apply_inr (lam : ι → ℝ) (mu : κ → ℝ) (j : κ) :
    pairToVec lam mu (.inr j) = mu j := (rfl)

@[simp]
theorem pairToVec_add (lam₁ lam₂ : ι → ℝ) (mu₁ mu₂ : κ → ℝ) :
    pairToVec lam₁ mu₁ + pairToVec lam₂ mu₂ =
      pairToVec (fun i ↦ lam₁ i + lam₂ i) (fun j ↦ mu₁ j + mu₂ j) := by
  ext x
  cases x <;> rfl

@[simp]
theorem pairToVec_sub (lam₁ lam₂ : ι → ℝ) (mu₁ mu₂ : κ → ℝ) :
    pairToVec lam₁ mu₁ - pairToVec lam₂ mu₂ =
      pairToVec (fun i ↦ lam₁ i - lam₂ i) (fun j ↦ mu₁ j - mu₂ j) := by
  ext x
  cases x <;> rfl

end DualVec

section SmoothDualAndOpNorm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem norm_sq_pairToVec (lam : ι → ℝ) (mu : κ → ℝ) :
    ‖pairToVec lam mu‖ ^ 2 = (∑ i, (lam i) ^ 2) + ∑ j, (mu j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rfl

theorem inner_pairToVec (lam₁ : ι → ℝ) (mu₁ : κ → ℝ) (lam₂ : ι → ℝ) (mu₂ : κ → ℝ) :
    ⟪pairToVec lam₁ mu₁, pairToVec lam₂ mu₂⟫ =
      (∑ i, lam₁ i * lam₂ i) + ∑ j, mu₁ j * mu₂ j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, pairToVec, WithLp.ofLp_toLp,
    Sum.elim_inl, Sum.elim_inr]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `‖pairToVec lam mu‖ ≤ √(card ι + card κ) * M` whenever all entries are bounded by `M ≥ 0`. -/
theorem norm_pairToVec_le_of_abs_le {lam : ι → ℝ} {mu : κ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hlam : ∀ i, |lam i| ≤ M) (hmu : ∀ j, |mu j| ≤ M) :
    ‖pairToVec lam mu‖ ≤ Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * M := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hM)
  rw [norm_sq_pairToVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_add]
  have h1 : ∑ i, (lam i) ^ 2 ≤ (Fintype.card ι : ℝ) * M ^ 2 := by
    calc ∑ i, (lam i) ^ 2 ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hlam i) 2
      _ = (Fintype.card ι : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ j, (mu j) ^ 2 ≤ (Fintype.card κ : ℝ) * M ^ 2 := by
    calc ∑ j, (mu j) ^ 2 ≤ ∑ _j : κ, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmu j) 2
      _ = (Fintype.card κ : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Negated dual objective `-φ` on `EuclideanSpace ℝ (ι ⊕ κ)`. -/
def negDualFun (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (v : EuclideanSpace ℝ (ι ⊕ κ)) : ℝ :=
  -dualObj C γ a b (vecLam v) (vecMu v)

theorem negDualFun_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    negDualFun C γ a b v = -dualObj C γ a b (vecLam v) (vecMu v) := (rfl)

/-- Gradient of `-φ`: `(- (X(λ, μ) 1_m - a), - (X(λ, μ)^T 1_n - b))`. -/
def negDualGrad (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (v : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ (ι ⊕ κ) :=
  let X := primalFromDual C γ (vecLam v) (vecMu v)
  pairToVec (fun i ↦ a i - ∑ j, X i j) (fun j ↦ b j - ∑ i, X i j)

theorem negDualGrad_def (C : Matrix ι κ ℝ) (γ : ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (v : EuclideanSpace ℝ (ι ⊕ κ)) :
    negDualGrad C γ a b v =
      pairToVec (fun i ↦ a i - ∑ j, primalFromDual C γ (vecLam v) (vecMu v) i j)
        (fun j ↦ b j - ∑ i, primalFromDual C γ (vecLam v) (vecMu v) i j) := (rfl)

private lemma half_pos_part_sq_bound (s d : ℝ) :
    0 ≤ (max 0 (s + d)) ^ 2 - (max 0 s) ^ 2 - 2 * max 0 s * d ∧
      (max 0 (s + d)) ^ 2 - (max 0 s) ^ 2 - 2 * max 0 s * d ≤ d ^ 2 := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 (s + d) with hsd | hsd
  · rw [max_eq_right hs, max_eq_right hsd]
    exact ⟨by nlinarith [sq_nonneg d], by nlinarith [sq_nonneg d]⟩
  · rw [max_eq_right hs, max_eq_left hsd]
    have h1 : (0 : ℝ) ^ 2 - s ^ 2 - 2 * s * d = d ^ 2 - (s + d) ^ 2 := by ring
    rw [h1]
    have hle : (s + d) ^ 2 ≤ d ^ 2 := by nlinarith [sq_nonneg s]
    exact ⟨by nlinarith [sq_nonneg (s + d)], by linarith [sq_nonneg (s + d)]⟩
  · rw [max_eq_left hs, max_eq_right hsd]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg s]⟩
  · rw [max_eq_left hs, max_eq_left hsd]
    exact ⟨by norm_num, by nlinarith⟩

private lemma max_zero_sub_abs_le (x y : ℝ) : |max 0 x - max 0 y| ≤ |x - y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
    exact abs_nonneg _

/-- Quadratic first-order sandwich for `negDualFun`:
`0 ≤ negDualFun (v + h) - negDualFun v - ⟪negDualGrad v, h⟫ ≤ ((n + m) / (2 * γ)) * ‖h‖^2`. -/
theorem negDualFun_sandwich (C : Matrix ι κ ℝ) {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) (v h : EuclideanSpace ℝ (ι ⊕ κ)) :
    0 ≤ negDualFun C γ a b (v + h) - negDualFun C γ a b v -
        ⟪negDualGrad C γ a b v, h⟫ ∧
      negDualFun C γ a b (v + h) - negDualFun C γ a b v -
        ⟪negDualGrad C γ a b v, h⟫ ≤
        (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / (2 * γ)) * ‖h‖ ^ 2 := by
  have hdiff : negDualFun C γ a b (v + h) - negDualFun C γ a b v -
      ⟪negDualGrad C γ a b v, h⟫ =
      (1 / (2 * γ)) * ∑ i, ∑ j,
        ((max 0 (-C i j - vecLam v i - vecMu v j - (vecLam h i + vecMu h j))) ^ 2 -
         (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2 -
         2 * max 0 (-C i j - vecLam v i - vecMu v j) * (-(vecLam h i + vecMu h j))) := by
    rw [negDualFun_def, negDualFun_def, dualObj_def, dualObj_def, negDualGrad_def]
    have hgrad := inner_pairToVec (fun i ↦ a i - ∑ j, primalFromDual C γ (vecLam v) (vecMu v) i j)
      (fun j ↦ b j - ∑ i, primalFromDual C γ (vecLam v) (vecMu v) i j) (vecLam h) (vecMu h)
    rw [show pairToVec (vecLam h) (vecMu h) = h from pairToVec_vecLam_vecMu h] at hgrad
    rw [hgrad]
    have hl1 : ∀ i, vecLam (v + h) i = vecLam v i + vecLam h i := fun _ ↦ rfl
    have hm1 : ∀ j, vecMu (v + h) j = vecMu v j + vecMu h j := fun _ ↦ rfl
    simp_rw [hl1, hm1]
    set Xv := primalFromDual C γ (vecLam v) (vecMu v)
    have hsum1 : ∑ i, (vecLam v i + vecLam h i) * a i - ∑ i, vecLam v i * a i -
        ∑ i, (a i - ∑ j, Xv i j) * vecLam h i =
        ∑ i, ∑ j, Xv i j * vecLam h i := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_mul, Finset.sum_mul]
      ring
    have hsum2 : ∑ j, (vecMu v j + vecMu h j) * b j - ∑ j, vecMu v j * b j -
        ∑ j, (b j - ∑ i, Xv i j) * vecMu h j =
        ∑ i, ∑ j, Xv i j * vecMu h j := by
      calc ∑ j, (vecMu v j + vecMu h j) * b j - ∑ j, vecMu v j * b j -
            ∑ j, (b j - ∑ i, Xv i j) * vecMu h j
          = ∑ j, ((vecMu v j + vecMu h j) * b j - vecMu v j * b j -
              (b j - ∑ i, Xv i j) * vecMu h j) := by
            simp_rw [← Finset.sum_sub_distrib]
        _ = ∑ j, ∑ i, Xv i j * vecMu h j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sub_mul, Finset.sum_mul]
            ring
        _ = ∑ i, ∑ j, Xv i j * vecMu h j := Finset.sum_comm
    have h2 : (1 / (2 * γ)) * ∑ i, ∑ j,
        (-(2 * max 0 (-C i j - vecLam v i - vecMu v j) * (-(vecLam h i + vecMu h j)))) =
        ∑ i, ∑ j, Xv i j * vecLam h i + ∑ i, ∑ j, Xv i j * vecMu h j := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (1 / (2 * γ)) * (-(2 * max 0 (-C i j - vecLam v i - vecMu v j) *
          (-(vecLam h i + vecMu h j)))) =
        primalFromDual C γ (vecLam v) (vecMu v) i j * vecLam h i +
          primalFromDual C γ (vecLam v) (vecMu v) i j * vecMu h j
      rw [primalFromDual_apply hγ]
      field_simp [hγ.ne']
    have hcomm1 : ∑ j, ∑ i, (max 0 (-C i j - (vecLam v i + vecLam h i) -
        (vecMu v j + vecMu h j))) ^ 2 =
        ∑ i, ∑ j, (max 0 (-C i j - vecLam v i - vecMu v j - (vecLam h i + vecMu h j))) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring_nf
    have hcomm2 : ∑ j, ∑ i, (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2 =
        ∑ i, ∑ j, (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2 := Finset.sum_comm
    have hsplit : ∑ i, ∑ j,
        ((max 0 (-C i j - vecLam v i - vecMu v j - (vecLam h i + vecMu h j))) ^ 2 -
         (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2 -
         2 * max 0 (-C i j - vecLam v i - vecMu v j) * (-(vecLam h i + vecMu h j))) =
        (∑ i, ∑ j, (max 0 (-C i j - vecLam v i - vecMu v j - (vecLam h i + vecMu h j))) ^ 2) -
        (∑ i, ∑ j, (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2) +
        (∑ i, ∑ j, -(2 * max 0 (-C i j - vecLam v i - vecMu v j) *
          (-(vecLam h i + vecMu h j)))) := by
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcomm1, hcomm2, hsplit, mul_add, mul_sub]
    change -(-(1 / (2 * γ)) * (∑ i, ∑ j, (max 0 (-C i j - vecLam v i - vecMu v j -
            (vecLam h i + vecMu h j))) ^ 2) -
          ∑ i, (vecLam v i + vecLam h i) * a i - ∑ j, (vecMu v j + vecMu h j) * b j) -
        -(-(1 / (2 * γ)) * (∑ i, ∑ j, (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2) -
          ∑ i, vecLam v i * a i - ∑ j, vecMu v j * b j) -
        ((∑ i, (a i - ∑ j, Xv i j) * vecLam h i) + ∑ j, (b j - ∑ i, Xv i j) * vecMu h j) =
      (1 / (2 * γ)) * (∑ i, ∑ j, (max 0 (-C i j - vecLam v i - vecMu v j -
            (vecLam h i + vecMu h j))) ^ 2) -
        (1 / (2 * γ)) * (∑ i, ∑ j, (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2) +
        (1 / (2 * γ)) * ∑ i, ∑ j, -(2 * max 0 (-C i j - vecLam v i - vecMu v j) *
          (-(vecLam h i + vecMu h j)))
    linarith [hsum1, hsum2, h2]
  rw [hdiff]
  have h1 : 0 ≤ (1 / (2 * γ)) * ∑ i, ∑ j,
      ((max 0 (-C i j - vecLam v i - vecMu v j - (vecLam h i + vecMu h j))) ^ 2 -
       (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2 -
       2 * max 0 (-C i j - vecLam v i - vecMu v j) * (-(vecLam h i + vecMu h j))) := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    have hb := (half_pos_part_sq_bound (-C i j - vecLam v i - vecMu v j)
      (-(vecLam h i + vecMu h j))).1
    rw [← sub_eq_add_neg] at hb
    linarith
  have h2 : (1 / (2 * γ)) * ∑ i, ∑ j,
      ((max 0 (-C i j - vecLam v i - vecMu v j - (vecLam h i + vecMu h j))) ^ 2 -
       (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2 -
       2 * max 0 (-C i j - vecLam v i - vecMu v j) * (-(vecLam h i + vecMu h j))) ≤
      (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / (2 * γ)) * ‖h‖ ^ 2 := by
    have hpt : ∑ i, ∑ j,
        ((max 0 (-C i j - vecLam v i - vecMu v j - (vecLam h i + vecMu h j))) ^ 2 -
         (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2 -
         2 * max 0 (-C i j - vecLam v i - vecMu v j) * (-(vecLam h i + vecMu h j))) ≤
        ∑ i, ∑ j, (vecLam h i + vecMu h j) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hb := (half_pos_part_sq_bound (-C i j - vecLam v i - vecMu v j)
        (-(vecLam h i + vecMu h j))).2
      rw [← sub_eq_add_neg] at hb
      linarith [show (-(vecLam h i + vecMu h j)) ^ 2 = (vecLam h i + vecMu h j) ^ 2 by ring]
    have hcs : ∑ i, ∑ j, (vecLam h i + vecMu h j) ^ 2 ≤
        ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖h‖ ^ 2 := by
      have hn : ‖h‖ ^ 2 = (∑ i, (vecLam h i) ^ 2) + ∑ j, (vecMu h j) ^ 2 := by
        simpa only [pairToVec_vecLam_vecMu] using norm_sq_pairToVec (vecLam h) (vecMu h)
      have hexact : ∑ i, ∑ j, (vecLam h i + vecMu h j) ^ 2 =
          (Fintype.card κ : ℝ) * ∑ i, (vecLam h i) ^ 2 +
          2 * (∑ i, vecLam h i) * (∑ j, vecMu h j) +
          (Fintype.card ι : ℝ) * ∑ j, (vecMu h j) ^ 2 := by
        have hsq : ∀ i j, (vecLam h i + vecMu h j) ^ 2 =
            (vecLam h i) ^ 2 + 2 * (vecLam h i * vecMu h j) + (vecMu h j) ^ 2 :=
          fun _ _ ↦ by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      have hcs1 : (∑ i, vecLam h i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (vecLam h i) ^ 2 := by
        simpa [one_mul, sq] using
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (vecLam h))
      have hcs2 : (∑ j, vecMu h j) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ j, (vecMu h j) ^ 2 := by
        simpa [one_mul, sq] using
          (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ ↦ (1 : ℝ)) (vecMu h))
      have h2cross : 2 * (∑ i, vecLam h i) * (∑ j, vecMu h j) ≤
          (Fintype.card ι : ℝ) * ∑ i, (vecLam h i) ^ 2 +
          (Fintype.card κ : ℝ) * ∑ j, (vecMu h j) ^ 2 := by
        nlinarith [sq_nonneg ((∑ i, vecLam h i) - (∑ j, vecMu h j))]
      rw [hexact, hn, Nat.cast_add]
      linarith
    calc (1 / (2 * γ)) * ∑ i, ∑ j,
          ((max 0 (-C i j - vecLam v i - vecMu v j - (vecLam h i + vecMu h j))) ^ 2 -
           (max 0 (-C i j - vecLam v i - vecMu v j)) ^ 2 -
           2 * max 0 (-C i j - vecLam v i - vecMu v j) * (-(vecLam h i + vecMu h j)))
        ≤ (1 / (2 * γ)) * (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpt.trans hcs) (by positivity)
      _ = (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / (2 * γ)) * ‖h‖ ^ 2 := by ring
  exact ⟨h1, h2⟩

/-- `negDualFun` is convex on `EuclideanSpace ℝ (ι ⊕ κ)`. -/
theorem convexOn_negDualFun {C : Matrix ι κ ℝ} {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) :
    ConvexOn ℝ Set.univ (negDualFun C γ a b) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  set z : EuclideanSpace ℝ (ι ⊕ κ) := u • x + v • y
  have h1 := (negDualFun_sandwich C hγ a b z (x - z)).1
  have h2 := (negDualFun_sandwich C hγ a b z (y - z)).1
  rw [show z + (x - z) = x by abel] at h1
  rw [show z + (y - z) = y by abel] at h2
  have hzero : u * ⟪negDualGrad C γ a b z, x - z⟫ + v * ⟪negDualGrad C γ a b z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have : u • (x - z) + v • (y - z) = 0 := by
      have hu1 : u = 1 - v := by linarith
      simp only [z, smul_sub, smul_add, smul_smul]
      ext k
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      rw [hu1]; ring
    rw [this, inner_zero_right]
  have hu1 : 0 ≤ u * (negDualFun C γ a b x - negDualFun C γ a b z -
      ⟪negDualGrad C γ a b z, x - z⟫) := mul_nonneg hu h1
  have hv1 : 0 ≤ v * (negDualFun C γ a b y - negDualFun C γ a b z -
      ⟪negDualGrad C γ a b z, y - z⟫) := mul_nonneg hv h2
  have huv_f : u * negDualFun C γ a b z + v * negDualFun C γ a b z = negDualFun C γ a b z := by
    rw [← add_mul, huv, one_mul]
  dsimp only [smul_eq_mul]
  linarith

/-- Global `((card ι + card κ) / γ)`-smoothness (`TauCeti.HasLipschitzGrad`) of `negDualFun`. -/
theorem hasLipschitzGrad_negDualFun {C : Matrix ι κ ℝ} {γ : ℝ} (hγ : 0 < γ)
    (a : ι → ℝ) (b : κ → ℝ) :
    TauCeti.HasLipschitzGrad (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ)
      (negDualFun C γ a b) (negDualGrad C γ a b) := by
  set L : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ
  have hL : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) hγ.le
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨hL, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hrad : 0 < c / (L + 1) := div_pos hc (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (ι ⊕ κ)) hrad] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hs := negDualFun_sandwich C hγ a b v h
    have heq : negDualFun C γ a b (v + h) - negDualFun C γ a b v -
        (innerSL ℝ (negDualGrad C γ a b v)) h =
        negDualFun C γ a b (v + h) - negDualFun C γ a b v -
          ⟪negDualGrad C γ a b v, h⟫ := rfl
    rw [heq, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hL2 : L / 2 = ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / (2 * γ) := by
      dsimp [L]; ring
    have hbd : negDualFun C γ a b (v + h) - negDualFun C γ a b v -
        ⟪negDualGrad C γ a b v, h⟫ ≤ (L / 2) * ‖h‖ ^ 2 := hL2 ▸ hs.2
    have hmul : (L / 2) * ‖h‖ ^ 2 ≤ ((L + 1) * ‖h‖) * ‖h‖ := by
      nlinarith [sq_nonneg ‖h‖, norm_nonneg h]
    have hstep : (L + 1) * ‖h‖ ≤ c := (le_div_iff₀' (by linarith)).1 hh.le
    exact hbd.trans (hmul.trans (mul_le_mul_of_nonneg_right hstep (norm_nonneg h)))
  · refine le_of_sq_le_sq ?_ (mul_nonneg hL (norm_nonneg _))
    have hdiff : ‖negDualGrad C γ a b v₁ - negDualGrad C γ a b v₂‖ ^ 2 =
        (∑ i, (∑ j, (primalFromDual C γ (vecLam v₂) (vecMu v₂) i j -
          primalFromDual C γ (vecLam v₁) (vecMu v₁) i j)) ^ 2) +
        (∑ j, (∑ i, (primalFromDual C γ (vecLam v₂) (vecMu v₂) i j -
          primalFromDual C γ (vecLam v₁) (vecMu v₁) i j)) ^ 2) := by
      have hvec : negDualGrad C γ a b v₁ - negDualGrad C γ a b v₂ =
          pairToVec (fun i ↦ ∑ j, (primalFromDual C γ (vecLam v₂) (vecMu v₂) i j -
            primalFromDual C γ (vecLam v₁) (vecMu v₁) i j))
            (fun j ↦ ∑ i, (primalFromDual C γ (vecLam v₂) (vecMu v₂) i j -
            primalFromDual C γ (vecLam v₁) (vecMu v₁) i j)) := by
        ext x
        cases x with
        | inl i =>
          simp only [negDualGrad_def, PiLp.sub_apply, pairToVec, WithLp.ofLp_toLp, Sum.elim_inl,
            Finset.sum_sub_distrib]
          ring
        | inr j =>
          simp only [negDualGrad_def, PiLp.sub_apply, pairToVec, WithLp.ofLp_toLp, Sum.elim_inr,
            Finset.sum_sub_distrib]
          ring
      rw [hvec, norm_sq_pairToVec]
    set X₁ := primalFromDual C γ (vecLam v₁) (vecMu v₁)
    set X₂ := primalFromDual C γ (vecLam v₂) (vecMu v₂)
    have hrow : ∀ i, (∑ j, (X₂ i j - X₁ i j)) ^ 2 ≤
        (Fintype.card κ : ℝ) * ∑ j, (X₂ i j - X₁ i j) ^ 2 := fun i ↦ by
      simpa [one_mul, sq] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ ↦ (1 : ℝ)) (fun j ↦ X₂ i j - X₁ i j))
    have hcol : ∀ j, (∑ i, (X₂ i j - X₁ i j)) ^ 2 ≤
        (Fintype.card ι : ℝ) * ∑ i, (X₂ i j - X₁ i j) ^ 2 := fun j ↦ by
      simpa [one_mul, sq] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ X₂ i j - X₁ i j))
    have hA_bd : ‖negDualGrad C γ a b v₁ - negDualGrad C γ a b v₂‖ ^ 2 ≤
        ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
          ∑ i, ∑ j, (X₂ i j - X₁ i j) ^ 2 := by
      rw [hdiff]
      have hs1 : ∑ i, (∑ j, (X₂ i j - X₁ i j)) ^ 2 ≤
          (Fintype.card κ : ℝ) * ∑ i, ∑ j, (X₂ i j - X₁ i j) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hrow i
      have hs2 : ∑ j, (∑ i, (X₂ i j - X₁ i j)) ^ 2 ≤
          (Fintype.card ι : ℝ) * ∑ i, ∑ j, (X₂ i j - X₁ i j) ^ 2 := by
        rw [Finset.sum_comm (f := fun i j ↦ (X₂ i j - X₁ i j) ^ 2), Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hcol j
      rw [Nat.cast_add]; linarith
    have hX_bd : ∑ i, ∑ j, (X₂ i j - X₁ i j) ^ 2 ≤
        (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ ^ 2) * ‖v₁ - v₂‖ ^ 2 := by
      have hpt : ∀ i j, (X₂ i j - X₁ i j) ^ 2 ≤
          ((vecLam (v₁ - v₂) i + vecMu (v₁ - v₂) j) ^ 2) / γ ^ 2 := fun i j ↦ by
        simp only [X₁, X₂, primalFromDual_apply hγ]
        have hdiff_s : (-C i j - vecLam v₂ i - vecMu v₂ j) - (-C i j - vecLam v₁ i - vecMu v₁ j) =
            vecLam (v₁ - v₂) i + vecMu (v₁ - v₂) j := by
          simp only [vecLam, vecMu, PiLp.sub_apply]; ring
        have hlip := max_zero_sub_abs_le (-C i j - vecLam v₂ i - vecMu v₂ j)
          (-C i j - vecLam v₁ i - vecMu v₁ j)
        rw [hdiff_s] at hlip
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        simp only [sq_abs] at hsq
        rw [← sub_div, div_pow]
        exact div_le_div_of_nonneg_right hsq (sq_nonneg γ)
      have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt i j
      simp_rw [← Finset.sum_div] at hsum_pt
      have hdv : ∑ i, ∑ j, (vecLam (v₁ - v₂) i + vecMu (v₁ - v₂) j) ^ 2 ≤
          ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖v₁ - v₂‖ ^ 2 := by
        have hn : ‖v₁ - v₂‖ ^ 2 =
            (∑ i, (vecLam (v₁ - v₂) i) ^ 2) + ∑ j, (vecMu (v₁ - v₂) j) ^ 2 := by
          simpa only [pairToVec_vecLam_vecMu] using
            norm_sq_pairToVec (vecLam (v₁ - v₂)) (vecMu (v₁ - v₂))
        have hexact : ∑ i, ∑ j, (vecLam (v₁ - v₂) i + vecMu (v₁ - v₂) j) ^ 2 =
            (Fintype.card κ : ℝ) * ∑ i, (vecLam (v₁ - v₂) i) ^ 2 +
            2 * (∑ i, vecLam (v₁ - v₂) i) * (∑ j, vecMu (v₁ - v₂) j) +
            (Fintype.card ι : ℝ) * ∑ j, (vecMu (v₁ - v₂) j) ^ 2 := by
          have hsq : ∀ i j, (vecLam (v₁ - v₂) i + vecMu (v₁ - v₂) j) ^ 2 =
              (vecLam (v₁ - v₂) i) ^ 2 + 2 * (vecLam (v₁ - v₂) i * vecMu (v₁ - v₂) j) +
                (vecMu (v₁ - v₂) j) ^ 2 :=
            fun _ _ ↦ by ring
          simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.sum_mul]
          ring
        have hcs1 : (∑ i, vecLam (v₁ - v₂) i) ^ 2 ≤
            (Fintype.card ι : ℝ) * ∑ i, (vecLam (v₁ - v₂) i) ^ 2 := by
          simpa [one_mul, sq] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : ι ↦ (1 : ℝ)) (vecLam (v₁ - v₂)))
        have hcs2 : (∑ j, vecMu (v₁ - v₂) j) ^ 2 ≤
            (Fintype.card κ : ℝ) * ∑ j, (vecMu (v₁ - v₂) j) ^ 2 := by
          simpa [one_mul, sq] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun _ : κ ↦ (1 : ℝ)) (vecMu (v₁ - v₂)))
        have h2cross : 2 * (∑ i, vecLam (v₁ - v₂) i) * (∑ j, vecMu (v₁ - v₂) j) ≤
            (Fintype.card ι : ℝ) * ∑ i, (vecLam (v₁ - v₂) i) ^ 2 +
            (Fintype.card κ : ℝ) * ∑ j, (vecMu (v₁ - v₂) j) ^ 2 := by
          nlinarith [sq_nonneg ((∑ i, vecLam (v₁ - v₂) i) - (∑ j, vecMu (v₁ - v₂) j))]
        rw [hexact, hn, Nat.cast_add]; linarith
      calc ∑ i, ∑ j, (X₂ i j - X₁ i j) ^ 2
          ≤ (∑ i, ∑ j, (vecLam (v₁ - v₂) i + vecMu (v₁ - v₂) j) ^ 2) / γ ^ 2 := hsum_pt
        _ ≤ (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖v₁ - v₂‖ ^ 2) / γ ^ 2 :=
          div_le_div_of_nonneg_right hdv (sq_nonneg γ)
        _ = (((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ ^ 2) * ‖v₁ - v₂‖ ^ 2 := by ring
    calc ‖negDualGrad C γ a b v₁ - negDualGrad C γ a b v₂‖ ^ 2
        ≤ ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
            ((((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ ^ 2) * ‖v₁ - v₂‖ ^ 2) :=
          hA_bd.trans (mul_le_mul_of_nonneg_left hX_bd (Nat.cast_nonneg _))
      _ = (L * ‖v₁ - v₂‖) ^ 2 := by dsimp [L]; ring

/-- The linear marginal operator `A[X] = (X 1_m, X^T 1_n)`. -/
def margOp : Matrix ι κ ℝ →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun X := pairToVec (fun i ↦ ∑ j, X i j) (fun j ↦ ∑ i, X i j)
  map_add' X Y := by
    ext x
    cases x with
    | inl i => simp [pairToVec, Finset.sum_add_distrib]
    | inr j => simp [pairToVec, Finset.sum_add_distrib]
  map_smul' c X := by
    ext x
    cases x with
    | inl i => simp [pairToVec, Finset.mul_sum]
    | inr j => simp [pairToVec, Finset.mul_sum]

theorem margOp_apply_inl (X : Matrix ι κ ℝ) (i : ι) :
    (margOp X) (.inl i) = ∑ j, X i j := (rfl)

theorem margOp_apply_inr (X : Matrix ι κ ℝ) (j : κ) :
    (margOp X) (.inr j) = ∑ i, X i j := (rfl)

theorem margOp_eq_pairToVec (X : Matrix ι κ ℝ) :
    margOp X = pairToVec (fun i ↦ ∑ j, X i j) (fun j ↦ ∑ i, X i j) := (rfl)

/-- Upper bound `‖A[X]‖_2 ≤ √(n + m) * ‖X‖_F` (part 1 of Equation (11), `main.tex:336`). -/
theorem norm_margOp_le (X : Matrix ι κ ℝ) :
    ‖margOp X‖ ≤ Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖X‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg X))
  have hnormX : ‖X‖ ^ 2 = ∑ i, ∑ j, (X i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq X, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [show margOp X = pairToVec (fun i ↦ ∑ j, X i j) (fun j ↦ ∑ i, X i j) from rfl,
    norm_sq_pairToVec, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_add, hnormX]
  have hr : ∑ i, (∑ j, X i j) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ i, ∑ j, (X i j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [one_mul, sq] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : κ ↦ (1 : ℝ)) (fun j ↦ X i j))
  have hc : ∑ j, (∑ i, X i j) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, (X i j) ^ 2 := by
    rw [Finset.sum_comm (f := fun i j ↦ (X i j) ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa [one_mul, sq] using
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ X i j))
  linarith

/-- Exact operator norm (Equation (11), `main.tex:336`):
`sSup {‖margOp X‖ | ‖X‖ = 1} = √(n + m)` when `ι` and `κ` are nonempty. -/
theorem opNorm_margOp_eq [Nonempty ι] [Nonempty κ] :
    sSup {r : ℝ | ∃ X : Matrix ι κ ℝ, ‖X‖ = 1 ∧ ‖margOp X‖ = r} =
      Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set m : ℝ := (Fintype.card κ : ℝ)
  have hn : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.2 Fintype.card_pos
  let X₀ : Matrix ι κ ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt (n * m)
  have hX₀_norm : ‖X₀‖ = 1 := by
    have hsq : ‖X₀‖ ^ 2 = 1 := by
      have hsum : ‖X₀‖ ^ 2 = ∑ i : ι, ∑ j : κ, (X₀ i j) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq X₀, Matrix.frobenius_real_inner_eq_sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      simp only [X₀, Matrix.of_apply, one_div, inv_pow, Real.sq_sqrt (mul_pos hn hm).le,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * (m * (n * m)⁻¹) = 1
      field_simp [hn.ne', hm.ne']
    nlinarith [norm_nonneg X₀]
  have hX₀_op : ‖margOp X₀‖ = Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) := by
    refine ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (norm_nonneg _)).2 ?_).symm
    have hsq : ‖margOp X₀‖ ^ 2 = (∑ i, (∑ j, X₀ i j) ^ 2) + ∑ j, (∑ i, X₀ i j) ^ 2 :=
      norm_sq_pairToVec _ _
    have h1 : ∑ i : ι, (∑ j : κ, X₀ i j) ^ 2 = m := by
      simp only [X₀, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * (m * (1 / Real.sqrt (n * m))) ^ 2 = m
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (mul_pos hn hm).le]
      field_simp [hn.ne', hm.ne']
    have h2 : ∑ j : κ, (∑ i : ι, X₀ i j) ^ 2 = n := by
      simp only [X₀, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change m * (n * (1 / Real.sqrt (n * m))) ^ 2 = n
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (mul_pos hn hm).le]
      field_simp [hn.ne', hm.ne']
    rw [hsq, h1, h2, Nat.cast_add]
    change n + m = m + n
    ring
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ), X₀, hX₀_norm, hX₀_op⟩ ?_
    rintro r ⟨X, hXn, rfl⟩
    simpa [hXn] using norm_margOp_le X
  · refine le_csSup ?_ ⟨X₀, hX₀_norm, hX₀_op⟩
    refine ⟨Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ), ?_⟩
    rintro r ⟨X, hXn, rfl⟩
    simpa [hXn] using norm_margOp_le X

end SmoothDualAndOpNorm

end Papers.arxiv_2307_00321
