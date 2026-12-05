module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifu Ding, Benjamin Hobbs, "Joint
   Chance-constrained Game for Coordinating Renewable Microgrids with Service Delivery Risk: A
   Bayesian Optimization Approach", arXiv:2306.12644, https://arxiv.org/abs/2306.12644. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.PotentialGame
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_12644.VariationalGame

import PaperLib.Optimization.GameTheory.CoerciveInequality
import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Dispatch Uniqueness, Potential Game Structure, and Integrable Potential

Establishes strict convexity, variational-inequality uniqueness, exact Monderer–Shapley potential
game structure, line-integral potential equivalence (`thetaRepaired` and `coupledGameIntegral`),
and concrete non-uniqueness witnesses for the DRJCC microgrid coordination game
(`arXiv:2306.12644`, under standard Lean axioms).

## Main declarations

- **Physical dispatch uniqueness & QP bridge**: `DispatchQuadVar`, `dispatchQuadVec`,
  `dispatchQuadPg`, `dispatchQuadPs`, `dispatchQuadDiag`, `dispatchQuadHessian`,
  `dispatchQuadMinCost`, `dispatchQuadModulus`, `dispatchQuadMap`, `dispatchQuadModulus_pos`,
  `isSymm_dispatchQuadHessian`, `posDef_dispatchQuadHessian`,
  `isStronglyMonotoneOperatorOn_dispatchQuadMap`, `DispatchQuadCon`, `ptdfGen`, `ptdfMG`,
  `baseLineFlow`, `dispatchQuadMat`, `dispatchQuadRHS`, `dispatchQuadFeasibleSet`,
  `mem_dispatchQuadFeasibleSet_iff`, `isClosed_dispatchQuadFeasibleSet`,
  `convex_dispatchQuadFeasibleSet`, `existsUnique_isVariationalInequalitySol_dispatchQuad`,
  `isVariationalInequalitySol_dispatchQuad_iff_isQPPrimalOpt`,
  `existsUnique_isQPPrimalOpt_dispatchQuad`.
- **Exact potential game & integrable potential**: `DispatchPlayer`, `DispatchStrategy`,
  `dispatchPayoff`, `dispatchPotential`, `isExactPotential_dispatchPotential`,
  `isExactPotentialOn_dispatchPotential`, `exists_isNashEquilibriumOn_dispatch_of_compact`,
  `dispatchPrimalMap`, `thetaRepaired`, `thetaIntegralRepaired`, `coupledGameIntegral`,
  `thetaIntegralAsWritten`, `appAThetaAsWritten`, `thetaIntegralRepaired_eq_thetaRepaired`,
  `coupledGameIntegral_eq_thetaRepaired`, `thetaIntegralAsWritten_eq_neg_thetaRepaired`,
  `hasGradientAt_thetaRepaired`, `convexOn_thetaRepaired`,
  `isMinOn_thetaRepaired_iff_isVariationalInequalitySol`,
  `mem_and_isMinOn_thetaRepaired_iff_isVariationalInequalitySol`.
- **Non-uniqueness & Appendix A discrepancy witness**: `degenerateMarketSpec`,
  `isWellPosedMarket_degenerateMarketSpec`, `degRgA`, `degRgB`, `degDispatchPtA`, `degDispatchPtB`,
  `degCoupledPtA`, `degCoupledPtB`, `exists_nonunique_coupledGame_and_thetaRepaired_witness`.

## Source correspondence & errata

Corresponds to `root.tex` Section III (`M1`–`M3`), Section IV
(`Remark 2`), and Section VIII / Appendix A (`upper`, `discrete_points`, `game_map`,
eqs. `(50)–(51)` / `objective3`). Documents the Appendix A integration discrepancies: reversed
integration limits `∫_1^0` yield `-thetaRepaired` (`thetaIntegralAsWritten_eq_neg_thetaRepaired`),
and the explicit formula `appAThetaAsWritten` drops the Wasserstein DRO term and halves the reserve
linear terms relative to `thetaRepaired` and `coupledGameIntegral_eq_thetaRepaired`. Moreover,
while physical dispatch `(P^g, P^s)` is uniquely determined under `0 < m^g, 0 < m^s, 0 < Δt`, the
full game admits non-unique reserve schedules `R^g` when two generators have identical reserve costs
(`exists_nonunique_coupledGame_and_thetaRepaired_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2306_12644

open MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix

private lemma euclidean_inner_eq_dotProduct {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℝ ι) : inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-! ### 1. Eliminated physical dispatch subproblem, strong monotonicity, and QP uniqueness -/

section DispatchUniquenessAndVI

/-- Index type for strictly convex physical dispatch variables `(P^g, P^s)`. -/
abbrev DispatchQuadVar (nT nK nMG : ℕ) : Type := (Fin nT × Fin nK) ⊕ (Fin nMG × Fin nT)

/-- Pack `(pg, ps)` into `EuclideanSpace ℝ (DispatchQuadVar nT nK nMG)`. -/
def dispatchQuadVec {nT nK nMG : ℕ} (pg : Fin nT → Fin nK → ℝ)
    (ps : Fin nMG → Fin nT → ℝ) : EuclideanSpace ℝ (DispatchQuadVar nT nK nMG) :=
  WithLp.toLp 2 fun x ↦ match x with | Sum.inl (t, k) => pg t k | Sum.inr (i, t) => ps i t

/-- Definitional unfolding of `dispatchQuadVec`. -/
theorem dispatchQuadVec_def {nT nK nMG : ℕ} (pg : Fin nT → Fin nK → ℝ)
    (ps : Fin nMG → Fin nT → ℝ) :
    dispatchQuadVec pg ps = WithLp.toLp 2 fun x ↦
      match x with | Sum.inl (t, k) => pg t k | Sum.inr (i, t) => ps i t := rfl

@[simp, grind =] theorem dispatchQuadVec_apply_inl {nT nK nMG : ℕ} (pg : Fin nT → Fin nK → ℝ)
    (ps : Fin nMG → Fin nT → ℝ) (t : Fin nT) (k : Fin nK) :
    dispatchQuadVec pg ps (Sum.inl (t, k)) = pg t k := rfl

@[simp, grind =] theorem dispatchQuadVec_apply_inr {nT nK nMG : ℕ} (pg : Fin nT → Fin nK → ℝ)
    (ps : Fin nMG → Fin nT → ℝ) (i : Fin nMG) (t : Fin nT) :
    dispatchQuadVec pg ps (Sum.inr (i, t)) = ps i t := rfl

/-- Extract `P^g_{t,k}` from a physical dispatch vector. -/
def dispatchQuadPg {nT nK nMG : ℕ} (v : EuclideanSpace ℝ (DispatchQuadVar nT nK nMG))
    (t : Fin nT) (k : Fin nK) : ℝ := v (Sum.inl (t, k))

/-- Definitional unfolding of `dispatchQuadPg`. -/
theorem dispatchQuadPg_def {nT nK nMG : ℕ} (v : EuclideanSpace ℝ (DispatchQuadVar nT nK nMG))
    (t : Fin nT) (k : Fin nK) : dispatchQuadPg v t k = v (Sum.inl (t, k)) := rfl

/-- Extract `P^s_{i,t}` from a physical dispatch vector. -/
def dispatchQuadPs {nT nK nMG : ℕ} (v : EuclideanSpace ℝ (DispatchQuadVar nT nK nMG))
    (i : Fin nMG) (t : Fin nT) : ℝ := v (Sum.inr (i, t))

/-- Definitional unfolding of `dispatchQuadPs`. -/
theorem dispatchQuadPs_def {nT nK nMG : ℕ} (v : EuclideanSpace ℝ (DispatchQuadVar nT nK nMG))
    (i : Fin nMG) (t : Fin nT) : dispatchQuadPs v i t = v (Sum.inr (i, t)) := rfl

@[simp, grind =] theorem dispatchQuadPg_vec {nT nK nMG : ℕ} (pg : Fin nT → Fin nK → ℝ)
    (ps : Fin nMG → Fin nT → ℝ) (t : Fin nT) (k : Fin nK) :
    dispatchQuadPg (dispatchQuadVec pg ps) t k = pg t k := rfl

@[simp, grind =] theorem dispatchQuadPs_vec {nT nK nMG : ℕ} (pg : Fin nT → Fin nK → ℝ)
    (ps : Fin nMG → Fin nT → ℝ) (i : Fin nMG) (t : Fin nT) :
    dispatchQuadPs (dispatchQuadVec pg ps) i t = ps i t := rfl

/-- Diagonal curvature vector on physical dispatch variables `(P^g, P^s)`. -/
def dispatchQuadDiag (M : MarketSpec) : DispatchQuadVar M.nT M.nK M.nMG → ℝ
  | Sum.inl (_, k) => 2 * M.genCostQuad k * M.dt ^ 2
  | Sum.inr (i, _) => 2 * M.mgCostquad i * M.dt ^ 2

/-- Definitional unfolding of `dispatchQuadDiag`. -/
theorem dispatchQuadDiag_def (M : MarketSpec) (x : DispatchQuadVar M.nT M.nK M.nMG) :
    dispatchQuadDiag M x = match x with
      | Sum.inl (_, k) => 2 * M.genCostQuad k * M.dt ^ 2
      | Sum.inr (i, _) => 2 * M.mgCostquad i * M.dt ^ 2 := rfl

@[simp, grind =] theorem dispatchQuadDiag_inl (M : MarketSpec) (t : Fin M.nT) (k : Fin M.nK) :
    dispatchQuadDiag M (Sum.inl (t, k)) = 2 * M.genCostQuad k * M.dt ^ 2 := rfl

@[simp, grind =] theorem dispatchQuadDiag_inr (M : MarketSpec) (i : Fin M.nMG) (t : Fin M.nT) :
    dispatchQuadDiag M (Sum.inr (i, t)) = 2 * M.mgCostquad i * M.dt ^ 2 := rfl

/-- Positive diagonal Hessian on the physical dispatch variables `(P^g, P^s)`. -/
def dispatchQuadHessian (M : MarketSpec) :
    Matrix (DispatchQuadVar M.nT M.nK M.nMG) (DispatchQuadVar M.nT M.nK M.nMG) ℝ :=
  Matrix.diagonal (dispatchQuadDiag M)

/-- Definitional unfolding of `dispatchQuadHessian`. -/
theorem dispatchQuadHessian_def (M : MarketSpec) :
    dispatchQuadHessian M = Matrix.diagonal (dispatchQuadDiag M) := rfl

@[simp, grind =] theorem dispatchQuadHessian_apply (M : MarketSpec)
    (a b : DispatchQuadVar M.nT M.nK M.nMG) :
    dispatchQuadHessian M a b = if a = b then dispatchQuadDiag M a else 0 := by
  rw [dispatchQuadHessian_def, Matrix.diagonal_apply]

/-- Minimum quadratic cost coefficient across thermal generators and microgrids. -/
noncomputable def dispatchQuadMinCost (M : MarketSpec) : ℝ :=
  if hMG : 0 < M.nMG then
    if hK : 0 < M.nK then
      min (Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ M.genCostQuad)
          (Finset.univ.inf' ⟨⟨0, hMG⟩, Finset.mem_univ _⟩ M.mgCostquad)
    else Finset.univ.inf' ⟨⟨0, hMG⟩, Finset.mem_univ _⟩ M.mgCostquad
  else if hK : 0 < M.nK then Finset.univ.inf' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ M.genCostQuad else 1

/-- Explicit strong monotonicity modulus `2 * Δt^2 * min (inf m^g) (inf m^s)` for `(P^g, P^s)`. -/
noncomputable def dispatchQuadModulus (M : MarketSpec) : ℝ :=
  2 * M.dt ^ 2 * dispatchQuadMinCost M

/-- Definitional unfolding of `dispatchQuadModulus`. -/
theorem dispatchQuadModulus_def (M : MarketSpec) :
    dispatchQuadModulus M = 2 * M.dt ^ 2 * dispatchQuadMinCost M := rfl

/-- Affine physical dispatch operator `v ↦ dispatchQuadHessian M *ᵥ v + g`. -/
def dispatchQuadMap (M : MarketSpec) (g : DispatchQuadVar M.nT M.nK M.nMG → ℝ)
    (v : EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG)) :
    EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG) :=
  WithLp.toLp 2 (dispatchQuadHessian M *ᵥ v.ofLp + g)

/-- Definitional unfolding of `dispatchQuadMap`. -/
theorem dispatchQuadMap_def (M : MarketSpec) (g : DispatchQuadVar M.nT M.nK M.nMG → ℝ)
    (v : EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG)) :
    dispatchQuadMap M g v = WithLp.toLp 2 (dispatchQuadHessian M *ᵥ v.ofLp + g) := rfl

@[simp, grind =] theorem dispatchQuadMap_apply (M : MarketSpec)
    (g : DispatchQuadVar M.nT M.nK M.nMG → ℝ)
    (v : EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG))
    (a : DispatchQuadVar M.nT M.nK M.nMG) :
    dispatchQuadMap M g v a = dispatchQuadDiag M a * v a + g a := by
  rw [dispatchQuadMap_def]
  change (dispatchQuadHessian M *ᵥ v.ofLp + g) a = _
  rw [Pi.add_apply, dispatchQuadHessian_def, Matrix.mulVec_diagonal]

/-- Positivity of `dispatchQuadModulus M` when `0 < M.dt`, `0 < M.genCostQuad k`, and
`0 < M.mgCostquad i`. -/
theorem dispatchQuadModulus_pos (M : MarketSpec) (hdt : 0 < M.dt)
    (hgen : ∀ k : Fin M.nK, 0 < M.genCostQuad k)
    (hmg : ∀ i : Fin M.nMG, 0 < M.mgCostquad i) : 0 < dispatchQuadModulus M := by
  have hmin : 0 < dispatchQuadMinCost M := by
    dsimp [dispatchQuadMinCost]
    by_cases hMG : 0 < M.nMG <;> by_cases hK : 0 < M.nK <;> simp only [hMG, hK, ↓reduceDIte]
    · exact lt_min ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hgen k)
        ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hmg i)
    · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hmg i
    · exact (Finset.lt_inf'_iff _).mpr fun k _ ↦ hgen k
    · exact one_pos
  rw [dispatchQuadModulus_def]; positivity

private lemma dispatchQuadModulus_le_gen (M : MarketSpec) (k : Fin M.nK) :
    dispatchQuadModulus M ≤ 2 * M.genCostQuad k * M.dt ^ 2 := by
  have hK : 0 < M.nK := Fin.pos k
  have hmin : dispatchQuadMinCost M ≤ M.genCostQuad k := by
    dsimp [dispatchQuadMinCost]; by_cases hMG : 0 < M.nMG <;> simp only [hMG, hK, ↓reduceDIte]
    · exact (min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
    · exact Finset.inf'_le _ (Finset.mem_univ k)
  calc dispatchQuadModulus M = 2 * M.dt ^ 2 * dispatchQuadMinCost M := rfl
    _ ≤ 2 * M.dt ^ 2 * M.genCostQuad k := mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = 2 * M.genCostQuad k * M.dt ^ 2 := by ring

private lemma dispatchQuadModulus_le_mg (M : MarketSpec) (i : Fin M.nMG) :
    dispatchQuadModulus M ≤ 2 * M.mgCostquad i * M.dt ^ 2 := by
  have hMG : 0 < M.nMG := Fin.pos i
  have hmin : dispatchQuadMinCost M ≤ M.mgCostquad i := by
    dsimp [dispatchQuadMinCost]; by_cases hK : 0 < M.nK <;> simp only [hMG, hK, ↓reduceDIte]
    · exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
    · exact Finset.inf'_le _ (Finset.mem_univ i)
  calc dispatchQuadModulus M = 2 * M.dt ^ 2 * dispatchQuadMinCost M := rfl
    _ ≤ 2 * M.dt ^ 2 * M.mgCostquad i := mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = 2 * M.mgCostquad i * M.dt ^ 2 := by ring

/-- Symmetry of `dispatchQuadHessian M`. -/
theorem isSymm_dispatchQuadHessian (M : MarketSpec) : (dispatchQuadHessian M).IsSymm := by
  ext a b; simp [dispatchQuadHessian_def, Matrix.diagonal_apply]; split_ifs <;> simp_all

/-- Positive definiteness of `dispatchQuadHessian M` under `0 < M.dt`, `0 < M.genCostQuad k`, and
`0 < M.mgCostquad i`. -/
theorem posDef_dispatchQuadHessian (M : MarketSpec) (hdt : 0 < M.dt)
    (hgen : ∀ k : Fin M.nK, 0 < M.genCostQuad k)
    (hmg : ∀ i : Fin M.nMG, 0 < M.mgCostquad i) : (dispatchQuadHessian M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact isSymm_dispatchQuadHessian M) fun x hx ↦ ?_
  obtain ⟨idx, hidx⟩ := Function.ne_iff.mp hx
  simp only [Pi.zero_apply] at hidx
  simp only [star_trivial, dotProduct, dispatchQuadHessian_def, Matrix.mulVec_diagonal]
  have hnn : ∀ a, 0 ≤ x a * (dispatchQuadDiag M a * x a) := fun a ↦ by
    rcases a with ⟨t, k⟩ | ⟨i, t⟩
    · simp only [dispatchQuadDiag_inl]
      have : 0 ≤ 2 * M.genCostQuad k * M.dt ^ 2 := by have := hgen k; positivity
      nlinarith [sq_nonneg (x (Sum.inl (t, k)))]
    · simp only [dispatchQuadDiag_inr]
      have : 0 ≤ 2 * M.mgCostquad i * M.dt ^ 2 := by have := hmg i; positivity
      nlinarith [sq_nonneg (x (Sum.inr (i, t)))]
  have hpos : 0 < x idx * (dispatchQuadDiag M idx * x idx) := by
    rcases idx with ⟨t, k⟩ | ⟨i, t⟩
    · simp only [dispatchQuadDiag_inl]
      have : 0 < 2 * M.genCostQuad k * M.dt ^ 2 :=
        mul_pos (mul_pos two_pos (hgen k)) (sq_pos_of_pos hdt)
      nlinarith [sq_pos_of_ne_zero hidx]
    · simp only [dispatchQuadDiag_inr]
      have : 0 < 2 * M.mgCostquad i * M.dt ^ 2 :=
        mul_pos (mul_pos two_pos (hmg i)) (sq_pos_of_pos hdt)
      nlinarith [sq_pos_of_ne_zero hidx]
  exact Finset.sum_pos' (fun a _ ↦ hnn a) ⟨idx, Finset.mem_univ idx, hpos⟩

/-- Strong monotonicity of `dispatchQuadMap M g` on every subset `K` with explicit modulus
`dispatchQuadModulus M`. -/
theorem isStronglyMonotoneOperatorOn_dispatchQuadMap (M : MarketSpec)
    (g : DispatchQuadVar M.nT M.nK M.nMG → ℝ)
    (K : Set (EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG))) :
    GameTheory.IsStronglyMonotoneOperatorOn K (dispatchQuadModulus M) (dispatchQuadMap M g) := by
  intro u _ v _
  have hdiff : (dispatchQuadMap M g u - dispatchQuadMap M g v).ofLp =
      dispatchQuadHessian M *ᵥ (u - v).ofLp := by
    ext a
    change (dispatchQuadHessian M *ᵥ u.ofLp + g) a -
      (dispatchQuadHessian M *ᵥ v.ofLp + g) a = _
    rw [Pi.add_apply, Pi.add_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]; ring
  rw [real_inner_comm, euclidean_inner_eq_dotProduct, hdiff, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, dispatchQuadHessian_def, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs,
    Finset.mul_sum, WithLp.ofLp_sub, Pi.sub_apply]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rcases a with ⟨t, k⟩ | ⟨i, t⟩
  · have hmul := mul_le_mul_of_nonneg_left (dispatchQuadModulus_le_gen M k)
      (sq_nonneg (u.ofLp (Sum.inl (t, k)) - v.ofLp (Sum.inl (t, k))))
    simp only [dispatchQuadDiag_inl]
    nlinarith
  · have hmul := mul_le_mul_of_nonneg_left (dispatchQuadModulus_le_mg M i)
      (sq_nonneg (u.ofLp (Sum.inr (i, t)) - v.ofLp (Sum.inr (i, t))))
    simp only [dispatchQuadDiag_inr]
    nlinarith

/-- Constraint index type for the eliminated physical dispatch QP in `(P^g, P^s)`. -/
abbrev DispatchQuadCon (nT nK nLN nMG : ℕ) : Type :=
  (Fin 2 × Fin nT) ⊕ (Fin 2 × Fin nT × Fin nK) ⊕ (Fin 2 × Fin nT × Fin nLN) ⊕
    (Fin 3 × Fin nMG × Fin nT)

/-- PTDF sensitivity of transmission line `l` to thermal generator `k`. -/
noncomputable def ptdfGen (M : MarketSpec) (l : Fin M.nLN) (k : Fin M.nK) : ℝ :=
  ∑ b : Fin (M.nB - 1), (M.Bline * M.Bbus⁻¹) l b *
    M.Cg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ k

/-- PTDF sensitivity of transmission line `l` to microgrid `i`. -/
noncomputable def ptdfMG (M : MarketSpec) (l : Fin M.nLN) (i : Fin M.nMG) : ℝ :=
  ∑ b : Fin (M.nB - 1), (M.Bline * M.Bbus⁻¹) l b *
    M.Cmg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ i

/-- Fixed reserve and load contribution to DC line flow at `(t, l)`. -/
noncomputable def baseLineFlow (M : MarketSpec) (rg : Fin M.nT → Fin M.nK → ℝ)
    (rup : Fin M.nMG → Fin M.nT → ℝ) (t : Fin M.nT) (l : Fin M.nLN) : ℝ :=
  ((M.Bline * M.Bbus⁻¹).mulVec (dropSlack
    (M.Cg.mulVec (rg t) - M.Cmg.mulVec (fun i ↦ M.mgNetLoad t i - rup i t) -
      M.Cl.mulVec (M.netLoad t)))) l

private lemma lineFlow_eliminated_eq (M : MarketSpec) (pg rg : Fin M.nT → Fin M.nK → ℝ)
    (rup ps : Fin M.nMG → Fin M.nT → ℝ) (t : Fin M.nT) (l : Fin M.nLN) :
    lineFlow M ⟨pg, rg, 0, rup, 0, fun i t ↦ M.mgNetLoad t i - ps i t⟩ t l =
      (∑ k : Fin M.nK, ptdfGen M l k * pg t k) +
        (∑ i : Fin M.nMG, ptdfMG M l i * ps i t) + baseLineFlow M rg rup t l := by
  simp only [lineFlow_def, mgInjection_def, Matrix.mulVec, dotProduct, dropSlack_apply,
    Pi.sub_apply, ptdfGen, ptdfMG, baseLineFlow]
  have hcol : ∀ b : Fin (M.nB - 1),
      (∑ k, M.Cg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ k * (pg t k + rg t k)) -
        (∑ i, M.Cmg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ i *
          ((M.mgNetLoad t i - ps i t) - rup i t)) -
        (∑ j, M.Cl ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ j * M.netLoad t j) =
      (∑ k, M.Cg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ k * pg t k) +
        (∑ i, M.Cmg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ i * ps i t) +
        ((∑ k, M.Cg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ k * rg t k) -
          (∑ i, M.Cmg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ i *
            (M.mgNetLoad t i - rup i t)) -
          (∑ j, M.Cl ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ j * M.netLoad t j)) := by
    intro b; simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  simp_rw [hcol, mul_add, Finset.sum_add_distrib]
  have hg : ∑ b : Fin (M.nB - 1), (M.Bline * M.Bbus⁻¹) l b *
        ∑ k, M.Cg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ k * pg t k =
      ∑ k, (∑ b : Fin (M.nB - 1), (M.Bline * M.Bbus⁻¹) l b *
        M.Cg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ k) * pg t k := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have hm : ∑ b : Fin (M.nB - 1), (M.Bline * M.Bbus⁻¹) l b *
        ∑ i, M.Cmg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ i * ps i t =
      ∑ i, (∑ b : Fin (M.nB - 1), (M.Bline * M.Bbus⁻¹) l b *
        M.Cmg ⟨b.1, lt_of_lt_of_le b.isLt (Nat.sub_le M.nB 1)⟩ i) * ps i t := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  linarith [hg, hm]

/-- Constraint matrix `A` for the eliminated physical dispatch QP in `(P^g, P^s)`. -/
noncomputable def dispatchQuadMat (M : MarketSpec) :
    Matrix (DispatchQuadCon M.nT M.nK M.nLN M.nMG) (DispatchQuadVar M.nT M.nK M.nMG) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (s, t), Sum.inl (t', _) => if t = t' then (if s = 0 then 1 else -1) else 0
    | Sum.inl (s, t), Sum.inr (_, t') => if t = t' then (if s = 0 then -1 else 1) else 0
    | Sum.inr (Sum.inl (s, t, k)), Sum.inl (t', k') =>
        if t = t' ∧ k = k' then (if s = 0 then -1 else 1) else 0
    | Sum.inr (Sum.inr (Sum.inl (s, t, l))), Sum.inl (t', k') =>
        if t = t' then (if s = 0 then ptdfGen M l k' else -ptdfGen M l k') else 0
    | Sum.inr (Sum.inr (Sum.inl (s, t, l))), Sum.inr (i', t') =>
        if t = t' then (if s = 0 then ptdfMG M l i' else -ptdfMG M l i') else 0
    | Sum.inr (Sum.inr (Sum.inr (s, i, t))), Sum.inr (i', t') =>
        if i = i' ∧ t = t' then (if s = 0 then -1 else if s = 1 then 1 else -M.gamma) else 0
    | _, _ => 0

/-- Right-hand side vector `b` for the eliminated physical dispatch QP at fixed `(rg, rup)`. -/
noncomputable def dispatchQuadRHS (M : MarketSpec) (rg : Fin M.nT → Fin M.nK → ℝ)
    (rup : Fin M.nMG → Fin M.nT → ℝ) : DispatchQuadCon M.nT M.nK M.nLN M.nMG → ℝ
  | Sum.inl (s, t) =>
      let bal := (∑ j : Fin M.nJ, M.netLoad t j) - (∑ i : Fin M.nMG, M.mgNetLoad t i)
      if s = 0 then bal else -bal
  | Sum.inr (Sum.inl (s, t, k)) => if s = 0 then 0 else M.genCap t k - rg t k
  | Sum.inr (Sum.inr (Sum.inl (s, t, l))) =>
      if s = 0 then M.lineLimit l - baseLineFlow M rg rup t l
      else M.lineLimit l + baseLineFlow M rg rup t l
  | Sum.inr (Sum.inr (Sum.inr (s, i, t))) =>
      if s = 0 then M.psMin else if s = 1 then M.psMax else -rup i t

/-- Polyhedral feasible set for `(P^g, P^s)` at fixed `(rg, rup)`. -/
def dispatchQuadFeasibleSet (M : MarketSpec) (rg : Fin M.nT → Fin M.nK → ℝ)
    (rup : Fin M.nMG → Fin M.nT → ℝ) :
    Set (EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG)) :=
  {v | Optimization.IsQPFeasible (dispatchQuadMat M) (dispatchQuadRHS M rg rup) v.ofLp}

/-- Definitional unfolding of `dispatchQuadFeasibleSet`. -/
theorem dispatchQuadFeasibleSet_def (M : MarketSpec) (rg : Fin M.nT → Fin M.nK → ℝ)
    (rup : Fin M.nMG → Fin M.nT → ℝ) :
    dispatchQuadFeasibleSet M rg rup =
      {v | Optimization.IsQPFeasible (dispatchQuadMat M) (dispatchQuadRHS M rg rup) v.ofLp} :=
  rfl

private lemma dispatchQuadMat_mulVec_apply (M : MarketSpec)
    (v : EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG)) :
    (∀ s t, (dispatchQuadMat M *ᵥ v.ofLp) (Sum.inl (s, t)) =
      (if s = 0 then 1 else -1) *
        ((∑ k : Fin M.nK, dispatchQuadPg v t k) - ∑ i : Fin M.nMG, dispatchQuadPs v i t)) ∧
    (∀ s t k, (dispatchQuadMat M *ᵥ v.ofLp) (Sum.inr (Sum.inl (s, t, k))) =
      (if s = 0 then -1 else 1) * dispatchQuadPg v t k) ∧
    (∀ s t l, (dispatchQuadMat M *ᵥ v.ofLp) (Sum.inr (Sum.inr (Sum.inl (s, t, l)))) =
      (if s = 0 then 1 else -1) *
        ((∑ k : Fin M.nK, ptdfGen M l k * dispatchQuadPg v t k) +
          ∑ i : Fin M.nMG, ptdfMG M l i * dispatchQuadPs v i t)) ∧
    (∀ s i t, (dispatchQuadMat M *ᵥ v.ofLp) (Sum.inr (Sum.inr (Sum.inr (s, i, t)))) =
      (if s = 0 then -1 else if s = 1 then 1 else -M.gamma) * dispatchQuadPs v i t) := by
  refine ⟨fun s t ↦ ?_, fun s t k ↦ ?_, fun s t l ↦ ?_, fun s i t ↦ ?_⟩
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [dispatchQuadMat, Matrix.of_apply]
    have h1 : ∑ t' : Fin M.nT, ∑ k : Fin M.nK, (if t = t' then (if s = 0 then (1 : ℝ) else -1)
        else 0) * v.ofLp (Sum.inl (t', k)) =
        (if s = 0 then 1 else -1) * ∑ k, dispatchQuadPg v t k := by
      rw [Finset.sum_eq_single t]
      · simp [Finset.mul_sum, dispatchQuadPg]
      · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ht'.symm]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    have h2 : ∑ i : Fin M.nMG, ∑ t' : Fin M.nT, (if t = t' then (if s = 0 then (-1 : ℝ) else 1)
        else 0) * v.ofLp (Sum.inr (i, t')) =
        (if s = 0 then -1 else 1) * ∑ i, dispatchQuadPs v i t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single t]; · simp [dispatchQuadPs]
      · intro t' _ ht'; simp [ht'.symm]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [h1, h2]; fin_cases s <;> simp <;> ring
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [dispatchQuadMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single t, Finset.sum_eq_single k]; · simp [dispatchQuadPg]
    · intro k' _ hk'; simp [hk'.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ht'.symm]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [dispatchQuadMat, Matrix.of_apply]
    have h1 : ∑ t' : Fin M.nT, ∑ k : Fin M.nK, (if t = t' then if s = 0 then ptdfGen M l k else
        -ptdfGen M l k else 0) * v.ofLp (Sum.inl (t', k)) =
        (if s = 0 then 1 else -1) * ∑ k, ptdfGen M l k * dispatchQuadPg v t k := by
      rw [Finset.sum_eq_single t]
      · fin_cases s <;> simp [Finset.mul_sum, dispatchQuadPg]
      · intro t' _ ht'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [ht'.symm]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    have h2 : ∑ i : Fin M.nMG, ∑ t' : Fin M.nT, (if t = t' then if s = 0 then ptdfMG M l i else
        -ptdfMG M l i else 0) * v.ofLp (Sum.inr (i, t')) =
        (if s = 0 then 1 else -1) * ∑ i, ptdfMG M l i * dispatchQuadPs v i t := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single t]; · fin_cases s <;> simp [dispatchQuadPs]
      · intro t' _ ht'; simp [ht'.symm]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    rw [h1, h2]; ring
  · rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [dispatchQuadMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single t]; · simp [dispatchQuadPs]
    · intro t' _ ht'; simp [ht'.symm]
    · intro ht; exact absurd (Finset.mem_univ t) ht
    · intro i' _ hi'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi'.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact equivalence between `dispatchQuadFeasibleSet M rg rup` and combined ISO and microgrid
feasibility after eliminating `P^{ex}_{i,t} = P^{nl}_{i,t} - P^s_{i,t}`. -/
theorem mem_dispatchQuadFeasibleSet_iff (M : MarketSpec) (rg : Fin M.nT → Fin M.nK → ℝ)
    (rup : Fin M.nMG → Fin M.nT → ℝ) (hres : IsReserveAdequate M ⟨0, rg, 0, rup, 0, 0⟩)
    (hrg : ∀ t k, 0 ≤ rg t k) (hrup : ∀ i t, 0 ≤ rup i t)
    (v : EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG)) :
    v ∈ dispatchQuadFeasibleSet M rg rup ↔
      IsISODeterministicFeasible M
          ⟨dispatchQuadPg v, rg, 0, rup, 0, fun i t ↦ M.mgNetLoad t i - dispatchQuadPs v i t⟩ ∧
        ∀ i : Fin M.nMG, IsMGLowerFeasible M i (dispatchQuadPs v i)
            (fun t ↦ M.mgNetLoad t i - dispatchQuadPs v i t) (rup i) := by
  have hmv := dispatchQuadMat_mulVec_apply M v
  rw [dispatchQuadFeasibleSet, mem_ofPred_eq, Optimization.isQPFeasible_iff,
    isISODeterministicFeasible_iff, isPowerBalanced_iff, isReserveAdequate_iff,
    isThermalCapFeasible_iff, isThermalNonneg_iff, isLineLimitFeasible_iff]
  rw [isReserveAdequate_iff] at hres; simp_rw [isMGLowerFeasible_iff]
  constructor
  · intro hfeas
    refine ⟨⟨fun t ↦ ?_, hres, fun t k ↦ ?_, ⟨fun t k ↦ ?_, hrg⟩, fun t l ↦ ?_⟩,
        fun i ↦ ⟨fun _ ↦ by ring, fun t ↦ ⟨?_, ?_⟩, fun t ↦ ⟨hrup i t, ?_⟩⟩⟩
    · have h0 := hfeas (Sum.inl (0, t)); have h1 := hfeas (Sum.inl (1, t))
      rw [hmv.1 0 t] at h0; rw [hmv.1 1 t] at h1
      simp only [dispatchQuadRHS, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1
      change ∑ k, dispatchQuadPg v t k + ∑ i, (M.mgNetLoad t i - dispatchQuadPs v i t) = _
      rw [Finset.sum_sub_distrib]; linarith
    · have h1 := hfeas (Sum.inr (Sum.inl (1, t, k)))
      rw [hmv.2.1 1 t k] at h1; simp [dispatchQuadRHS] at h1; linarith
    · have h0 := hfeas (Sum.inr (Sum.inl (0, t, k)))
      rw [hmv.2.1 0 t k] at h0; simp [dispatchQuadRHS] at h0; linarith
    · have h0 := hfeas (Sum.inr (Sum.inr (Sum.inl (0, t, l))))
      have h1 := hfeas (Sum.inr (Sum.inr (Sum.inl (1, t, l))))
      rw [hmv.2.2.1 0 t l] at h0; rw [hmv.2.2.1 1 t l] at h1
      simp only [dispatchQuadRHS, Fin.isValue, ↓reduceIte, Fin.reduceEq] at h0 h1
      rw [lineFlow_eliminated_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h0 := hfeas (Sum.inr (Sum.inr (Sum.inr (0, i, t))))
      rw [hmv.2.2.2 0 i t] at h0; simp [dispatchQuadRHS] at h0; linarith
    · have h1 := hfeas (Sum.inr (Sum.inr (Sum.inr (1, i, t))))
      rw [hmv.2.2.2 1 i t] at h1; simp [dispatchQuadRHS] at h1; linarith
    · have h2 := hfeas (Sum.inr (Sum.inr (Sum.inr (2, i, t))))
      rw [hmv.2.2.2 2 i t] at h2; simp [dispatchQuadRHS] at h2; linarith
  · rintro ⟨⟨hpb, -, hcap, ⟨hpg0, -⟩, hline⟩, hmg⟩ r
    rcases r with ⟨s, t⟩ | ⟨s, t, k⟩ | ⟨s, t, l⟩ | ⟨s, i, t⟩
    · rw [hmv.1 s t]
      have hpbt : ∑ k, dispatchQuadPg v t k + ∑ i, (M.mgNetLoad t i - dispatchQuadPs v i t) =
          ∑ j, M.netLoad t j := hpb t
      rw [Finset.sum_sub_distrib] at hpbt; fin_cases s <;> simp [dispatchQuadRHS] <;> linarith
    · rw [hmv.2.1 s t k]; fin_cases s <;> simp [dispatchQuadRHS] <;> linarith [hpg0 t k, hcap t k]
    · rw [hmv.2.2.1 s t l]; have hl := abs_le.mp (hline t l); rw [lineFlow_eliminated_eq] at hl
      fin_cases s <;> simp [dispatchQuadRHS] <;> linarith [hl.1, hl.2]
    · rw [hmv.2.2.2 s i t]; fin_cases s <;> simp [dispatchQuadRHS] <;>
        linarith [((hmg i).2.1 t).1, ((hmg i).2.1 t).2, ((hmg i).2.2 t).2]

/-- Closedness of `dispatchQuadFeasibleSet M rg rup`. -/
theorem isClosed_dispatchQuadFeasibleSet (M : MarketSpec) (rg : Fin M.nT → Fin M.nK → ℝ)
    (rup : Fin M.nMG → Fin M.nT → ℝ) : IsClosed (dispatchQuadFeasibleSet M rg rup) :=
  (Optimization.isClosed_qpFeasibleSet (dispatchQuadMat M) (dispatchQuadRHS M rg rup)).preimage
    (PiLp.continuous_ofLp 2 _)

/-- Convexity of `dispatchQuadFeasibleSet M rg rup`. -/
theorem convex_dispatchQuadFeasibleSet (M : MarketSpec) (rg : Fin M.nT → Fin M.nK → ℝ)
    (rup : Fin M.nMG → Fin M.nT → ℝ) : Convex ℝ (dispatchQuadFeasibleSet M rg rup) := by
  intro u hu v hv a b ha hb hab r
  have hua : (dispatchQuadMat M *ᵥ u.ofLp) r ≤ dispatchQuadRHS M rg rup r := hu r
  have hva : (dispatchQuadMat M *ᵥ v.ofLp) r ≤ dispatchQuadRHS M rg rup r := hv r
  change (dispatchQuadMat M *ᵥ (a • u + b • v).ofLp) r ≤ dispatchQuadRHS M rg rup r
  simp_rw [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hr : dispatchQuadRHS M rg rup r =
      a * dispatchQuadRHS M rg rup r + b * dispatchQuadRHS M rg rup r := by
    rw [← add_mul, hab, one_mul]
  linarith [mul_le_mul_of_nonneg_left hua ha, mul_le_mul_of_nonneg_left hva hb]

/-- Uniqueness and existence of the physical dispatch VI equilibrium in `(P^g, P^s)`. -/
theorem existsUnique_isVariationalInequalitySol_dispatchQuad (M : MarketSpec) (hdt : 0 < M.dt)
    (hgen : ∀ k : Fin M.nK, 0 < M.genCostQuad k) (hmg : ∀ i : Fin M.nMG, 0 < M.mgCostquad i)
    (rg : Fin M.nT → Fin M.nK → ℝ) (rup : Fin M.nMG → Fin M.nT → ℝ)
    (g : DispatchQuadVar M.nT M.nK M.nMG → ℝ)
    (hne : (dispatchQuadFeasibleSet M rg rup).Nonempty) :
    ∃! vStar, GameTheory.IsVariationalInequalitySol
      (dispatchQuadFeasibleSet M rg rup) (dispatchQuadMap M g) vStar :=
  GameTheory.existsUnique_isVariationalInequalitySol_mulVec_of_direction_pos hne
    (isClosed_dispatchQuadFeasibleSet M rg rup) (convex_dispatchQuadFeasibleSet M rg rup)
    (dispatchQuadHessian M) (WithLp.toLp 2 g) fun w _ hw ↦ by
      simpa [star_trivial] using (posDef_dispatchQuadHessian M hdt hgen hmg).dotProduct_mulVec_pos
        fun h0 ↦ hw (by ext a; exact congrFun h0 a)

/-- Exact coincidence between physical dispatch VI equilibrium and global QP optimality. -/
theorem isVariationalInequalitySol_dispatchQuad_iff_isQPPrimalOpt (M : MarketSpec)
    (hgen : ∀ k : Fin M.nK, 0 ≤ M.genCostQuad k) (hmg : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i)
    (rg : Fin M.nT → Fin M.nK → ℝ) (rup : Fin M.nMG → Fin M.nT → ℝ)
    (g : DispatchQuadVar M.nT M.nK M.nMG → ℝ)
    (v : EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG)) :
    GameTheory.IsVariationalInequalitySol
        (dispatchQuadFeasibleSet M rg rup) (dispatchQuadMap M g) v ↔
      Optimization.IsQPPrimalOpt (dispatchQuadHessian M) g
        (dispatchQuadMat M) (dispatchQuadRHS M rg rup) v.ofLp := by
  have hpsd : (dispatchQuadHessian M).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact isSymm_dispatchQuadHessian M) fun x ↦ by
      simp only [star_trivial, dotProduct, dispatchQuadHessian_def, Matrix.mulVec_diagonal]
      refine Finset.sum_nonneg fun a _ ↦ ?_; rcases a with ⟨t, k⟩ | ⟨i, t⟩
      · simp only [dispatchQuadDiag_inl]
        have : 0 ≤ 2 * M.genCostQuad k * M.dt ^ 2 := by have := hgen k; positivity
        nlinarith [sq_nonneg (x (Sum.inl (t, k)))]
      · simp only [dispatchQuadDiag_inr]
        have : 0 ≤ 2 * M.mgCostquad i * M.dt ^ 2 := by have := hmg i; positivity
        nlinarith [sq_nonneg (x (Sum.inr (i, t)))]
  have hconv : ConvexOn ℝ (dispatchQuadFeasibleSet M rg rup)
      (fun w : EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG) ↦
        Optimization.qpObj (dispatchQuadHessian M) g w.ofLp) := by
    have hq := Optimization.convexOn_qpObj_of_posSemidef hpsd g
    refine ⟨convex_dispatchQuadFeasibleSet M rg rup, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul] using
      hq.2 (Set.mem_univ x.ofLp) (Set.mem_univ y.ofLp) ha hb hab
  have hgrad : ∀ w ∈ dispatchQuadFeasibleSet M rg rup,
      HasGradientAt (fun z : EuclideanSpace ℝ (DispatchQuadVar M.nT M.nK M.nMG) ↦
          Optimization.qpObj (dispatchQuadHessian M) g z.ofLp) (dispatchQuadMap M g w) w :=
    fun w _ ↦ by
      simpa only [dispatchQuadMap_def, add_comm] using
        hasGradientAt_qpObj_ofLp (isSymm_dispatchQuadHessian M) g w.ofLp
  rw [← GameTheory.mem_and_isMinOn_iff_isVariationalInequalitySol_of_convexOn hconv hgrad,
    Optimization.isQPPrimalOpt_iff_isMinOn]
  exact ⟨fun ⟨hv, hmin⟩ ↦ ⟨hv, fun q hq ↦ hmin (show WithLp.toLp 2 q ∈ _ from hq)⟩,
    fun ⟨hv, hmin⟩ ↦ ⟨hv, fun w hw ↦ hmin hw⟩⟩

/-- Existence and uniqueness of the physical dispatch QP minimizer. -/
theorem existsUnique_isQPPrimalOpt_dispatchQuad (M : MarketSpec) (hdt : 0 < M.dt)
    (hgen : ∀ k : Fin M.nK, 0 < M.genCostQuad k) (hmg : ∀ i : Fin M.nMG, 0 < M.mgCostquad i)
    (rg : Fin M.nT → Fin M.nK → ℝ) (rup : Fin M.nMG → Fin M.nT → ℝ)
    (g : DispatchQuadVar M.nT M.nK M.nMG → ℝ)
    (hne : (dispatchQuadFeasibleSet M rg rup).Nonempty) :
    ∃! p, Optimization.IsQPPrimalOpt (dispatchQuadHessian M) g
      (dispatchQuadMat M) (dispatchQuadRHS M rg rup) p :=
  Optimization.existsUnique_isQPPrimalOpt_of_posDef
    (posDef_dispatchQuadHessian M hdt hgen hmg) g (dispatchQuadMat M)
    (dispatchQuadRHS M rg rup) ⟨hne.some.ofLp, hne.some_mem⟩

end DispatchUniquenessAndVI

/-! ### 2. Exact potential game on `(P^g, P^s)` and repaired integrable potential -/

section PotentialAndIntegrability

/-- Player index `Unit ⊕ Fin nMG` for the separable physical dispatch game. -/
abbrev DispatchPlayer (nMG : ℕ) : Type := Unit ⊕ Fin nMG

/-- Strategy type per player in the physical dispatch potential game. -/
def DispatchStrategy (nT nK nMG : ℕ) : DispatchPlayer nMG → Type
  | Sum.inl () => Fin nT → Fin nK → ℝ
  | Sum.inr _ => Fin nT → ℝ

/-- Separable dispatch payoff family (negated quadratic energy costs and exchange revenue). -/
def dispatchPayoff (M : MarketSpec) (piE : Fin M.nMG → ℝ) :
    ∀ _p : DispatchPlayer M.nMG, (∀ q, DispatchStrategy M.nT M.nK M.nMG q) → ℝ
  | Sum.inl (), x => -(∑ t, ∑ k, M.genCostQuad k * (M.dt * x (Sum.inl ()) t k) ^ 2)
  | Sum.inr i, x => -(∑ t, (M.mgCostquad i * (M.dt * x (Sum.inr i) t) ^ 2 -
      M.dt * piE i * x (Sum.inr i) t))

/-- Definitional unfolding of `dispatchPayoff` on the ISO player `Sum.inl ()`. -/
theorem dispatchPayoff_inl (M : MarketSpec) (piE : Fin M.nMG → ℝ)
    (x : ∀ q, DispatchStrategy M.nT M.nK M.nMG q) :
    dispatchPayoff M piE (Sum.inl ()) x =
      -(∑ t, ∑ k, M.genCostQuad k * (M.dt * x (Sum.inl ()) t k) ^ 2) := rfl

/-- Definitional unfolding of `dispatchPayoff` on microgrid player `Sum.inr i`. -/
theorem dispatchPayoff_inr (M : MarketSpec) (piE : Fin M.nMG → ℝ) (i : Fin M.nMG)
    (x : ∀ q, DispatchStrategy M.nT M.nK M.nMG q) :
    dispatchPayoff M piE (Sum.inr i) x =
      -(∑ t, (M.mgCostquad i * (M.dt * x (Sum.inr i) t) ^ 2 -
        M.dt * piE i * x (Sum.inr i) t)) := rfl

/-- Exact potential function for `dispatchPayoff M piE`. -/
def dispatchPotential (M : MarketSpec) (piE : Fin M.nMG → ℝ)
    (x : ∀ q, DispatchStrategy M.nT M.nK M.nMG q) : ℝ :=
  -(∑ t, ∑ k, M.genCostQuad k * (M.dt * x (Sum.inl ()) t k) ^ 2) -
    ∑ i, ∑ t, (M.mgCostquad i * (M.dt * x (Sum.inr i) t) ^ 2 - M.dt * piE i * x (Sum.inr i) t)

/-- Definitional unfolding of `dispatchPotential`. -/
theorem dispatchPotential_def (M : MarketSpec) (piE : Fin M.nMG → ℝ)
    (x : ∀ q, DispatchStrategy M.nT M.nK M.nMG q) :
    dispatchPotential M piE x =
      -(∑ t, ∑ k, M.genCostQuad k * (M.dt * x (Sum.inl ()) t k) ^ 2) -
        ∑ i, ∑ t,
          (M.mgCostquad i * (M.dt * x (Sum.inr i) t) ^ 2 - M.dt * piE i * x (Sum.inr i) t) := rfl

/-- `dispatchPotential M piE` is an ambient exact potential for `dispatchPayoff M piE`. -/
theorem isExactPotential_dispatchPotential (M : MarketSpec) (piE : Fin M.nMG → ℝ) :
    GameTheory.IsExactPotential (dispatchPayoff M piE) (dispatchPotential M piE) := by
  intro x p y; rcases p with u | i
  · cases u
    simp only [dispatchPayoff_inl, dispatchPotential_def, Function.update_self]
    have ho : ∑ i, ∑ t, (M.mgCostquad i *
          (M.dt * Function.update x (Sum.inl ()) y (Sum.inr i) t) ^ 2 -
          M.dt * piE i * Function.update x (Sum.inl ()) y (Sum.inr i) t) =
        ∑ i, ∑ t, (M.mgCostquad i * (M.dt * x (Sum.inr i) t) ^ 2 -
          M.dt * piE i * x (Sum.inr i) t) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by simp [Function.update_of_ne]
    rw [ho]; ring
  · simp only [dispatchPayoff_inr, dispatchPotential_def, Function.update_self]
    have hpg : Function.update x (Sum.inr i) y (Sum.inl ()) = x (Sum.inl ()) := by
      simp [Function.update_of_ne]
    have hi_s := Finset.add_sum_erase Finset.univ
      (fun j ↦ ∑ t, (M.mgCostquad j * (M.dt * x (Sum.inr j) t) ^ 2 -
        M.dt * piE j * x (Sum.inr j) t))
      (Finset.mem_univ i)
    have hy_s := Finset.add_sum_erase Finset.univ
      (fun j ↦ ∑ t, (M.mgCostquad j * (M.dt * Function.update x (Sum.inr i) y (Sum.inr j) t) ^ 2 -
        M.dt * piE j * Function.update x (Sum.inr i) y (Sum.inr j) t)) (Finset.mem_univ i)
    have ho : ∑ j ∈ Finset.univ.erase i, ∑ t, (M.mgCostquad j *
          (M.dt * Function.update x (Sum.inr i) y (Sum.inr j) t) ^ 2 -
          M.dt * piE j * Function.update x (Sum.inr i) y (Sum.inr j) t) =
        ∑ j ∈ Finset.univ.erase i, ∑ t, (M.mgCostquad j * (M.dt * x (Sum.inr j) t) ^ 2 -
          M.dt * piE j * x (Sum.inr j) t) :=
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun t _ ↦ by
        have hne : (Sum.inr j : DispatchPlayer M.nMG) ≠ Sum.inr i :=
          fun h ↦ Finset.ne_of_mem_erase hj (Sum.inr.inj h)
        simp [Function.update_of_ne hne]
    rw [hpg, ← hi_s, ← hy_s, Function.update_self, ho]; ring

/-- Restriction of `isExactPotential_dispatchPotential` to any constrained product set `S`. -/
theorem isExactPotentialOn_dispatchPotential (M : MarketSpec) (piE : Fin M.nMG → ℝ)
    (S : ∀ p : DispatchPlayer M.nMG, Set (DispatchStrategy M.nT M.nK M.nMG p)) :
    GameTheory.IsExactPotentialOn S (dispatchPayoff M piE) (dispatchPotential M piE) :=
  (isExactPotential_dispatchPotential M piE).isExactPotentialOn S

/-- Pure Nash equilibrium existence on nonempty compact product strategy boxes. -/
theorem exists_isNashEquilibriumOn_dispatch_of_compact (M : MarketSpec) (piE : Fin M.nMG → ℝ)
    (S : ∀ p : DispatchPlayer M.nMG, Set (DispatchStrategy M.nT M.nK M.nMG p))
    [∀ p, TopologicalSpace (DispatchStrategy M.nT M.nK M.nMG p)]
    (hne : ∀ p, (S p).Nonempty) (hcomp : ∀ p, IsCompact (S p))
    (hcont : ContinuousOn (dispatchPotential M piE) (Set.pi Set.univ S)) :
    ∃ x, GameTheory.IsNashEquilibriumOn S (dispatchPayoff M piE) x ∧
      IsMaxOn (dispatchPotential M piE) (Set.pi Set.univ S) x :=
  GameTheory.exists_isNashEquilibriumOn_of_isWeightedPotentialOn_compact hne hcomp
    (fun _ ↦ zero_le_one) (isExactPotentialOn_dispatchPotential M piE S).isWeightedPotentialOn_one
    hcont

/-- Integrable primal dispatch-and-DRO operator. -/
noncomputable def dispatchPrimalMap (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG) :=
  WithLp.toLp 2 (dispatchPrimalHessian M *ᵥ x.ofLp + dispatchPrimalConst M)

/-- Definitional unfolding of `dispatchPrimalMap`. -/
theorem dispatchPrimalMap_def (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    dispatchPrimalMap M x =
      WithLp.toLp 2 (dispatchPrimalHessian M *ᵥ x.ofLp + dispatchPrimalConst M) := rfl

@[simp, grind =] theorem dispatchPrimalMap_apply (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) (a : DispatchVar M.nT M.nK M.nMG) :
    dispatchPrimalMap M x a = dispatchPrimalDiag M a * x a + dispatchPrimalConst M a := by
  rw [dispatchPrimalMap_def]
  change (dispatchPrimalHessian M *ᵥ x.ofLp + dispatchPrimalConst M) a = _
  rw [Pi.add_apply, dispatchPrimalHessian_def, Matrix.mulVec_diagonal]

/-- Repaired integrable potential `θ(x)` with positive quadratics and unhalved linear terms. -/
noncomputable def thetaRepaired (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) : ℝ :=
  (∑ t, ∑ k, (M.genCostQuad k * (M.dt * x (.pg t k)) ^ 2 + M.dt * M.genCostRes k * x (.rg t k))) +
    (∑ i, ∑ t, (M.mgCostquad i * (M.dt * x (.ps i t)) ^ 2 +
      (M.dt * M.mgCostRes i + (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s, M.samples s t)) *
        x (.rup i t))) +
    ∑ i, M.nu * x (.lL i)

/-- Definitional unfolding of `thetaRepaired`. -/
theorem thetaRepaired_def (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    thetaRepaired M x =
      (∑ t, ∑ k,
          (M.genCostQuad k * (M.dt * x (.pg t k)) ^ 2 + M.dt * M.genCostRes k * x (.rg t k))) +
        (∑ i, ∑ t, (M.mgCostquad i * (M.dt * x (.ps i t)) ^ 2 +
          (M.dt * M.mgCostRes i + (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s, M.samples s t)) *
            x (.rup i t))) +
        ∑ i, M.nu * x (.lL i) := rfl

/-- Line-integral potential `∫_0^1 ⟨dispatchPrimalMap M (γ • x), x⟩ dγ` defining `thetaRepaired`. -/
noncomputable def thetaIntegralRepaired (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) : ℝ :=
  ∫ γ in (0 : ℝ)..1, inner ℝ (dispatchPrimalMap M (γ • x)) x

/-- Definitional unfolding of `thetaIntegralRepaired`. -/
theorem thetaIntegralRepaired_def (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    thetaIntegralRepaired M x =
      ∫ γ in (0 : ℝ)..1, inner ℝ (dispatchPrimalMap M (γ • x)) x := rfl

/-- Ray line integral `∫_0^1 ⟨coupledGameMap M (γ • x), x⟩ dγ` of the full coupled game operator
along the ray from `0` to `x`. -/
noncomputable def coupledGameIntegral (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) : ℝ :=
  ∫ γ in (0 : ℝ)..1, inner ℝ (coupledGameMap M (γ • x)) x

/-- Definitional unfolding of `coupledGameIntegral`. -/
theorem coupledGameIntegral_def (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :
    coupledGameIntegral M x =
      ∫ γ in (0 : ℝ)..1, inner ℝ (coupledGameMap M (γ • x)) x := rfl

/-- As-written Appendix A line integral `∫_1^0 ⟨F(γ x), x⟩ dγ` with reversed limits. -/
noncomputable def thetaIntegralAsWritten (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) : ℝ :=
  ∫ γ in (1 : ℝ)..0, inner ℝ (dispatchPrimalMap M (γ • x)) x

/-- Definitional unfolding of `thetaIntegralAsWritten`. -/
theorem thetaIntegralAsWritten_def (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    thetaIntegralAsWritten M x =
      ∫ γ in (1 : ℝ)..0, inner ℝ (dispatchPrimalMap M (γ • x)) x := rfl

/-- As-written Appendix A objective formula from `objective3` with spurious `1/2` factors. -/
noncomputable def appAThetaAsWritten (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) : ℝ :=
  (∑ t, ∑ k, (M.genCostQuad k * (M.dt * x (.pg t k)) ^ 2 +
      (1 / 2 : ℝ) * M.dt * M.genCostRes k * x (.rg t k))) +
    (∑ i, ∑ t, (M.mgCostquad i * (M.dt * x (.ps i t)) ^ 2 +
      (1 / 2 : ℝ) * M.dt * M.mgCostRes i * x (.rup i t))) +
    ∑ i, M.nu * x (.lL i)

/-- Definitional unfolding of `appAThetaAsWritten`. -/
theorem appAThetaAsWritten_def (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    appAThetaAsWritten M x =
      (∑ t, ∑ k, (M.genCostQuad k * (M.dt * x (.pg t k)) ^ 2 +
          (1 / 2 : ℝ) * M.dt * M.genCostRes k * x (.rg t k))) +
        (∑ i, ∑ t, (M.mgCostquad i * (M.dt * x (.ps i t)) ^ 2 +
          (1 / 2 : ℝ) * M.dt * M.mgCostRes i * x (.rup i t))) +
        ∑ i, M.nu * x (.lL i) := rfl

private lemma thetaRepaired_eq_qpObj (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    thetaRepaired M x =
      Optimization.qpObj (dispatchPrimalHessian M) (dispatchPrimalConst M) x.ofLp := by
  rw [thetaRepaired_def, Optimization.qpObj_def, dotProduct, dotProduct, sum_dispatchVar,
    sum_dispatchVar]
  simp only [dispatchPrimalHessian_def, Matrix.mulVec_diagonal, dispatchPrimalDiag_pg,
    dispatchPrimalDiag_rg, dispatchPrimalDiag_pex, dispatchPrimalDiag_rup, dispatchPrimalDiag_ps,
    dispatchPrimalDiag_lL, dispatchPrimalConst_pg, dispatchPrimalConst_rg, dispatchPrimalConst_pex,
    dispatchPrimalConst_rup, dispatchPrimalConst_ps, dispatchPrimalConst_lL, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  have h2 : ∑ t, ∑ k, M.genCostQuad k * (M.dt * x (.pg t k)) ^ 2 =
      (1 / 2 : ℝ) * ∑ t, ∑ k,
        x.ofLp (.pg t k) * (2 * M.genCostQuad k * M.dt ^ 2 * x.ofLp (.pg t k)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by change _ = (1 / 2 : ℝ) * (x (.pg t k) * _); ring
  have h3 : ∑ i, ∑ t, M.mgCostquad i * (M.dt * x (.ps i t)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ t,
        x.ofLp (.ps i t) * (2 * M.mgCostquad i * M.dt ^ 2 * x.ofLp (.ps i t)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by change _ = (1 / 2 : ℝ) * (x (.ps i t) * _); ring
  rw [mul_add]; simp only [Finset.sum_add_distrib] at *; change _ = _; linarith [h2, h3]

/-- Exact integration evaluation:
`∫_0^1 ⟨dispatchPrimalMap M (γ • x), x⟩ dγ = thetaRepaired M x`. -/
theorem thetaIntegralRepaired_eq_thetaRepaired (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    thetaIntegralRepaired M x = thetaRepaired M x := by
  let a : ℝ := x.ofLp ⬝ᵥ (dispatchPrimalHessian M *ᵥ x.ofLp)
  let b : ℝ := dispatchPrimalConst M ⬝ᵥ x.ofLp
  have hquad_fn : ∀ γ : ℝ, inner ℝ (dispatchPrimalMap M (γ • x)) x = γ * a + b := fun γ ↦ by
    rw [real_inner_comm, euclidean_inner_eq_dotProduct, dispatchPrimalMap_def]
    change x.ofLp ⬝ᵥ (dispatchPrimalHessian M *ᵥ (γ • x.ofLp) + dispatchPrimalConst M) = _
    rw [Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x.ofLp (dispatchPrimalConst M)]
  have heq : thetaIntegralRepaired M x = ∫ γ in (0 : ℝ)..1, (γ * a + b) := by
    rw [thetaIntegralRepaired_def]; exact intervalIntegral.integral_congr fun γ _ ↦ hquad_fn γ
  have hf : IntervalIntegrable (fun γ : ℝ ↦ γ * a) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_add hf intervalIntegrable_const,
    intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const,
    smul_eq_mul, thetaRepaired_eq_qpObj, Optimization.qpObj_def]
  norm_num; dsimp only [a, b]; ring

/-- Exact ray integral of the full coupled game operator `coupledGameMap M`: the skew-symmetric
price-quantity off-diagonal terms cancel along rays from `0`, so
`∫_0^1 ⟨coupledGameMap M (γ • x), x⟩ dγ` equals `thetaRepaired M (coupledToDispatchLM ... x)`. -/
theorem coupledGameIntegral_eq_thetaRepaired (M : MarketSpec)
    (x : EuclideanSpace ℝ (CoupledGameVar M.nT M.nK M.nMG)) :
    coupledGameIntegral M x = thetaRepaired M (coupledToDispatchLM M.nT M.nK M.nMG x) := by
  let a : ℝ := x.ofLp ⬝ᵥ (dispatchGameMatrix M *ᵥ x.ofLp)
  let b : ℝ := coupledGameConst M ⬝ᵥ x.ofLp
  have hquad_fn : ∀ γ : ℝ, inner ℝ (coupledGameMap M (γ • x)) x = γ * a + b := fun γ ↦ by
    rw [real_inner_comm, euclidean_inner_eq_dotProduct, coupledGameMap_def]
    change x.ofLp ⬝ᵥ (dispatchGameMatrix M *ᵥ (γ • x.ofLp) + coupledGameConst M) = _
    rw [Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_comm x.ofLp (coupledGameConst M)]
  have heq : coupledGameIntegral M x = ∫ γ in (0 : ℝ)..1, (γ * a + b) := by
    rw [coupledGameIntegral_def]; exact intervalIntegral.integral_congr fun γ _ ↦ hquad_fn γ
  have hf : IntervalIntegrable (fun γ : ℝ ↦ γ * a) volume 0 1 :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_add hf intervalIntegrable_const,
    intervalIntegral.integral_mul_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  have ha : (1 / 2 : ℝ) * a =
      (∑ t, ∑ k, M.genCostQuad k * (M.dt * x (Sum.inl (.pg t k))) ^ 2) +
        ∑ i, ∑ t, M.mgCostquad i * (M.dt * x (Sum.inl (.ps i t))) ^ 2 := by
    dsimp only [a]
    rw [dotProduct_dispatchGameMatrix_mulVec, mul_add]
    have hpg : (1 / 2 : ℝ) * ∑ t, ∑ k,
          2 * M.genCostQuad k * M.dt ^ 2 * (x.ofLp (Sum.inl (.pg t k))) ^ 2 =
        ∑ t, ∑ k, M.genCostQuad k * (M.dt * x (Sum.inl (.pg t k))) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by change (1 / 2 : ℝ) * _ = _; ring
    have hps : (1 / 2 : ℝ) * ∑ i, ∑ t,
          2 * M.mgCostquad i * M.dt ^ 2 * (x.ofLp (Sum.inl (.ps i t))) ^ 2 =
        ∑ i, ∑ t, M.mgCostquad i * (M.dt * x (Sum.inl (.ps i t))) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by change (1 / 2 : ℝ) * _ = _; ring
    rw [hpg, hps]
  have hb : b =
      (∑ t, ∑ k, M.dt * M.genCostRes k * x (Sum.inl (.rg t k))) +
        (∑ i, ∑ t, (M.dt * M.mgCostRes i +
            (M.nS : ℝ)⁻¹ * M.voll i * M.dt * (∑ s, M.samples s t)) * x (Sum.inl (.rup i t))) +
        ∑ i, M.nu * x (Sum.inl (.lL i)) := by
    dsimp only [b]
    rw [dotProduct, Fintype.sum_sum_type, sum_dispatchVar]
    simp only [coupledGameConst_inl, coupledGameConst_inr, dispatchPrimalConst_pg,
      dispatchPrimalConst_rg, dispatchPrimalConst_pex, dispatchPrimalConst_rup,
      dispatchPrimalConst_ps, dispatchPrimalConst_lL, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add]
  rw [thetaRepaired_def]
  simp only [coupledToDispatchLM_apply, Finset.sum_add_distrib] at *
  norm_num at *
  linarith [ha, hb]

/-- Reversed-limit Appendix A integral `∫_1^0 ⟨F(γ x), x⟩ dγ = -thetaRepaired M x`. -/
theorem thetaIntegralAsWritten_eq_neg_thetaRepaired (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    thetaIntegralAsWritten M x = -thetaRepaired M x := by
  rw [thetaIntegralAsWritten_def, intervalIntegral.integral_symm, ← thetaIntegralRepaired_def,
    thetaIntegralRepaired_eq_thetaRepaired]

/-- Exact gradient of `thetaRepaired M`: `∇ (thetaRepaired M) x = dispatchPrimalMap M x`. -/
theorem hasGradientAt_thetaRepaired (M : MarketSpec)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    HasGradientAt (thetaRepaired M) (dispatchPrimalMap M x) x := by
  have hsymm : (dispatchPrimalHessian M).IsSymm := by
    ext a b; simp [dispatchPrimalHessian_apply]; split_ifs <;> simp_all
  rw [show thetaRepaired M = fun z ↦
      Optimization.qpObj (dispatchPrimalHessian M) (dispatchPrimalConst M) z.ofLp from
      funext (thetaRepaired_eq_qpObj M)]
  simpa only [dispatchPrimalMap_def, add_comm] using
    hasGradientAt_qpObj_ofLp hsymm (dispatchPrimalConst M) x.ofLp

/-- Global convexity of `thetaRepaired M` when `0 ≤ M.genCostQuad k` and `0 ≤ M.mgCostquad i`. -/
theorem convexOn_thetaRepaired (M : MarketSpec)
    (hgen : ∀ k : Fin M.nK, 0 ≤ M.genCostQuad k) (hmg : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i) :
    ConvexOn ℝ Set.univ (thetaRepaired M) := by
  have hpsd : (dispatchPrimalHessian M).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext a b; simp [dispatchPrimalHessian_apply]; split_ifs <;> simp_all) fun x ↦ by
      simp only [star_trivial, dotProduct, dispatchPrimalHessian_def, Matrix.mulVec_diagonal]
      refine Finset.sum_nonneg fun a _ ↦ ?_
      rcases a with ⟨t, k⟩ | ⟨t, k⟩ | ⟨i, t⟩ | ⟨i, t⟩ | ⟨i, t⟩ | i
      · simp only [dispatchPrimalDiag_pg]
        have hcoef : 0 ≤ 2 * M.genCostQuad k * M.dt ^ 2 := by have := hgen k; positivity
        nlinarith [sq_nonneg (x (.pg t k))]
      · simp [dispatchPrimalDiag_rg]
      · simp [dispatchPrimalDiag_pex]
      · simp [dispatchPrimalDiag_rup]
      · simp only [dispatchPrimalDiag_ps]
        have hcoef : 0 ≤ 2 * M.mgCostquad i * M.dt ^ 2 := by have := hmg i; positivity
        nlinarith [sq_nonneg (x (.ps i t))]
      · simp [dispatchPrimalDiag_lL]
  have hq := Optimization.convexOn_qpObj_of_posSemidef hpsd (dispatchPrimalConst M)
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [thetaRepaired_eq_qpObj, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
  exact hq.2 (Set.mem_univ u.ofLp) (Set.mem_univ v.ofLp) ha hb hab

/-- Exact equivalence between constrained minimization of `thetaRepaired M` on `K` and
solving `VI(K, dispatchPrimalMap M)`. -/
theorem isMinOn_thetaRepaired_iff_isVariationalInequalitySol (M : MarketSpec)
    (hgen : ∀ k : Fin M.nK, 0 ≤ M.genCostQuad k) (hmg : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i)
    {K : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG))} (hK : Convex ℝ K)
    {x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)} (hx : x ∈ K) :
    IsMinOn (thetaRepaired M) K x ↔
      GameTheory.IsVariationalInequalitySol K (dispatchPrimalMap M) x :=
  GameTheory.isMinOn_iff_isVariationalInequalitySol_of_convexOn
    ((convexOn_thetaRepaired M hgen hmg).subset (Set.subset_univ K) hK) hx
    (hasGradientAt_thetaRepaired M x)

/-- Feasibility-included equivalence `(x ∈ K ∧ IsMinOn (thetaRepaired M) K x) ↔ VI(K,
dispatchPrimalMap M) x`. -/
theorem mem_and_isMinOn_thetaRepaired_iff_isVariationalInequalitySol (M : MarketSpec)
    (hgen : ∀ k : Fin M.nK, 0 ≤ M.genCostQuad k) (hmg : ∀ i : Fin M.nMG, 0 ≤ M.mgCostquad i)
    {K : Set (EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG))} (hK : Convex ℝ K)
    (x : EuclideanSpace ℝ (DispatchVar M.nT M.nK M.nMG)) :
    (x ∈ K ∧ IsMinOn (thetaRepaired M) K x) ↔
      GameTheory.IsVariationalInequalitySol K (dispatchPrimalMap M) x :=
  GameTheory.mem_and_isMinOn_iff_isVariationalInequalitySol_of_convexOn
    ((convexOn_thetaRepaired M hgen hmg).subset (Set.subset_univ K) hK)
    fun z _ ↦ hasGradientAt_thetaRepaired M z

end PotentialAndIntegrability

/-! ### 3. Non-uniqueness and indefiniteness witnesses on a well-posed market -/

section NonUniquenessWitnesses

/-- Concrete well-posed 2-generator, 1-microgrid market specification with identical thermal
reserve costs `genCostRes 0 = genCostRes 1 = 1` and strictly positive quadratic costs. -/
@[reducible] noncomputable def degenerateMarketSpec : MarketSpec where
  nB := 2; nLN := 1; nK := 2; nJ := 1; nMG := 1; nT := 1; nS := 1
  Bbus := 1; Bline := 0; Cg := 0; Cl := 0; Cmg := 0
  mgCostquad := fun _ ↦ 1; mgCostRes := fun _ ↦ 2; genCostQuad := fun _ ↦ 1
  genCostRes := fun _ ↦ 1; voll := fun _ ↦ 1; genCap := fun _ _ ↦ 2
  netLoad := fun _ _ ↦ 0; mgNetLoad := fun _ _ ↦ 0; resReq := fun _ ↦ 1
  lineLimit := fun _ ↦ 10; psMin := 0; psMax := 1; gamma := 1
  rFupMax := 1; dt := 1; nu := 1; epsJot := 1 / 2; samples := fun _ ↦ 0

/-- `degenerateMarketSpec` satisfies every standing assumption in `IsWellPosedMarket`. -/
theorem isWellPosedMarket_degenerateMarketSpec : IsWellPosedMarket degenerateMarketSpec := by
  rw [isWellPosedMarket_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun _ ↦ by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_⟩
  change IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ); exact isUnit_one

/-- Degenerate reserve schedule concentrating unit reserve on generator `0`. -/
def degRgA : Fin 1 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 1 else 0

/-- Degenerate reserve schedule concentrating unit reserve on generator `1`. -/
def degRgB : Fin 1 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 0 else 1

/-- First optimal primal point on `degenerateMarketSpec` (`R^g_{0,0} = 1, R^g_{0,1} = 0`). -/
noncomputable def degDispatchPtA : EuclideanSpace ℝ (DispatchVar 1 2 1) :=
  dispatchVec 0 degRgA 0 0 0 0

/-- Second optimal primal point on `degenerateMarketSpec` (`R^g_{0,0} = 0, R^g_{0,1} = 1`). -/
noncomputable def degDispatchPtB : EuclideanSpace ℝ (DispatchVar 1 2 1) :=
  dispatchVec 0 degRgB 0 0 0 0

/-- First coupled-game equilibrium witness on `degenerateMarketSpec`. -/
noncomputable def degCoupledPtA : EuclideanSpace ℝ (CoupledGameVar 1 2 1) :=
  coupledVec 0 degRgA 0 0 0 0 0 0

/-- Second coupled-game equilibrium witness on `degenerateMarketSpec`. -/
noncomputable def degCoupledPtB : EuclideanSpace ℝ (CoupledGameVar 1 2 1) :=
  coupledVec 0 degRgB 0 0 0 0 0 0

private lemma deg_feasible_core (rg : Fin 1 → Fin 2 → ℝ)
    (h01 : rg 0 0 + rg 0 1 = 1) (hnn : ∀ k, 0 ≤ rg 0 k) (hle : ∀ k, rg 0 k ≤ 2) :
    IsDispatchFeasible degenerateMarketSpec 0 rg 0 0 0 0 := by
  rw [isDispatchFeasible_iff, isISODeterministicFeasible_iff, isPowerBalanced_iff,
    isReserveAdequate_iff, isThermalCapFeasible_iff, isThermalNonneg_iff, isLineLimitFeasible_iff]
  refine ⟨⟨fun t ↦ by fin_cases t; simp, fun t ↦ by fin_cases t; simp [Fin.sum_univ_two, h01],
      fun t k ↦ by fin_cases t; simpa using hle k,
      ⟨fun _ _ ↦ le_rfl, fun t k ↦ by fin_cases t; exact hnn k⟩,
      fun t l ↦ by fin_cases t; fin_cases l; simp [lineFlow_def]⟩,
    fun i ↦ (isMGLowerFeasible_iff _ _ _ _ _).mpr ⟨fun _ ↦ by simp,
      fun _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ ⟨le_rfl, by simp⟩⟩,
    fun i ↦ (isM2LinearDRO_iff _ _ _ _).mpr (by simp)⟩

private lemma deg_vi_dispatch (pt : EuclideanSpace ℝ (DispatchVar 1 2 1))
    (hmem : pt ∈ dispatchBoxFeasibleSet degenerateMarketSpec 1)
    (hpg0 : ∀ t k, pt (.pg t k) = 0) (hps0 : ∀ i t, pt (.ps i t) = 0)
    (hrup0 : ∀ i t, pt (.rup i t) = 0) (hlL0 : ∀ i, pt (.lL i) = 0)
    (hrg_sum : pt (.rg 0 0) + pt (.rg 0 1) = 1) :
    GameTheory.IsVariationalInequalitySol (dispatchBoxFeasibleSet degenerateMarketSpec 1)
      (dispatchPrimalMap degenerateMarketSpec) pt := by
  refine ⟨hmem, fun y hy ↦ ?_⟩
  rw [mem_dispatchBoxFeasibleSet_iff, mem_dispatchFeasibleSet_iff, isDispatchFeasible_iff,
    isISODeterministicFeasible_iff, isReserveAdequate_iff] at hy
  have hy_res : 1 ≤ y (.rg 0 0) + y (.rg 0 1) + y (.rup 0 0) := by
    have hr := hy.1.1.2.1 0
    dsimp [degenerateMarketSpec] at hr
    simpa [Fin.sum_univ_two] using hr
  have hy_rup : 0 ≤ y (.rup 0 0) := ((isMGLowerFeasible_iff _ _ _ _ _).mp (hy.1.2.1 0)).2.2 0 |>.1
  have hy_lL : 0 ≤ y (.lL 0) :=
    (norm_nonneg _).trans ((isM2LinearDRO_iff _ _ _ _).mp (hy.1.2.2 0))
  have hinner : inner ℝ (dispatchPrimalMap degenerateMarketSpec pt) (y - pt) =
      ∑ a, (y a - pt a) * dispatchPrimalMap degenerateMarketSpec pt a := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change inner ℝ (dispatchPrimalMap degenerateMarketSpec pt a) (y a - pt a) = _
    rw [RCLike.inner_apply, conj_trivial]
  rw [hinner, sum_dispatchVar]
  simp only [dispatchPrimalMap_apply, dispatchPrimalDiag_pg, dispatchPrimalDiag_rg,
    dispatchPrimalDiag_pex, dispatchPrimalDiag_rup, dispatchPrimalDiag_ps, dispatchPrimalDiag_lL,
    dispatchPrimalConst_pg, dispatchPrimalConst_rg, dispatchPrimalConst_pex,
    dispatchPrimalConst_rup, dispatchPrimalConst_ps, dispatchPrimalConst_lL, hpg0, hps0, hrup0,
    hlL0, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
  dsimp [degenerateMarketSpec]
  norm_num; linarith

private lemma deg_vi_coupled (pt : EuclideanSpace ℝ (CoupledGameVar 1 2 1))
    (hmem : pt ∈ coupledGameBoxFeasibleSet degenerateMarketSpec 1 (-1) 1 (-1) 1)
    (hpg0 : ∀ t k, pt (Sum.inl (.pg t k)) = 0) (hps0 : ∀ i t, pt (Sum.inl (.ps i t)) = 0)
    (hrup0 : ∀ i t, pt (Sum.inl (.rup i t)) = 0) (hpex0 : ∀ i t, pt (Sum.inl (.pex i t)) = 0)
    (hpiR0 : ∀ i, pt (Sum.inr (Sum.inl i)) = 0) (hpiE0 : ∀ i, pt (Sum.inr (Sum.inr i)) = 0)
    (hlL0 : ∀ i, pt (Sum.inl (.lL i)) = 0)
    (hrg_sum : pt (Sum.inl (.rg 0 0)) + pt (Sum.inl (.rg 0 1)) = 1) :
    GameTheory.IsVariationalInequalitySol
      (coupledGameBoxFeasibleSet degenerateMarketSpec 1 (-1) 1 (-1) 1)
      (coupledGameMap degenerateMarketSpec) pt := by
  refine ⟨hmem, fun y hy ↦ ?_⟩
  rw [mem_coupledGameBoxFeasibleSet_iff, mem_coupledGameFeasibleSet_iff,
    mem_dispatchFeasibleSet_iff, isDispatchFeasible_iff, isISODeterministicFeasible_iff,
    isReserveAdequate_iff] at hy
  have hy_res : 1 ≤ y (Sum.inl (.rg 0 0)) + y (Sum.inl (.rg 0 1)) + y (Sum.inl (.rup 0 0)) := by
    have hr := hy.1.1.2.1 0
    dsimp [degenerateMarketSpec] at hr
    simpa [Fin.sum_univ_two] using hr
  have hy_rup : 0 ≤ y (Sum.inl (.rup 0 0)) :=
    ((isMGLowerFeasible_iff _ _ _ _ _).mp (hy.1.2.1 0)).2.2 0 |>.1
  have hy_lL : 0 ≤ y (Sum.inl (.lL 0)) :=
    (norm_nonneg _).trans ((isM2LinearDRO_iff _ _ _ _).mp (hy.1.2.2 0))
  have hinner : inner ℝ (coupledGameMap degenerateMarketSpec pt) (y - pt) =
      ∑ a, (y a - pt a) * coupledGameMap degenerateMarketSpec pt a := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change inner ℝ (coupledGameMap degenerateMarketSpec pt a) (y a - pt a) = _
    rw [RCLike.inner_apply, conj_trivial]
  rw [hinner, Fintype.sum_sum_type, Fintype.sum_sum_type, sum_dispatchVar]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
  rw [coupledGameMap_apply_pg, coupledGameMap_apply_pg, coupledGameMap_apply_rg,
    coupledGameMap_apply_rg, coupledGameMap_apply_pex, coupledGameMap_apply_rup,
    coupledGameMap_apply_ps, coupledGameMap_apply_lL, coupledGameMap_apply_piR,
    coupledGameMap_apply_piE]
  simp only [hpg0, hps0, hrup0, hpex0, hpiR0, hpiE0, hlL0, Fin.sum_univ_one, Fin.isValue]
  dsimp [degenerateMarketSpec]
  norm_num; linarith

/-- Benchmark witness on `degenerateMarketSpec` demonstrating simultaneous full-game and
integrable-potential non-uniqueness on `R^g`, unique physical dispatch `(P^g, P^s)`, indefiniteness
of `appAAsWrittenJacobian`, and the sign/factor discrepancies of `thetaIntegralAsWritten` and
`appAThetaAsWritten`. -/
theorem exists_nonunique_coupledGame_and_thetaRepaired_witness :
    IsWellPosedMarket degenerateMarketSpec ∧ degDispatchPtA ≠ degDispatchPtB ∧
    GameTheory.IsVariationalInequalitySol (dispatchBoxFeasibleSet degenerateMarketSpec 1)
      (dispatchPrimalMap degenerateMarketSpec) degDispatchPtA ∧
    GameTheory.IsVariationalInequalitySol (dispatchBoxFeasibleSet degenerateMarketSpec 1)
      (dispatchPrimalMap degenerateMarketSpec) degDispatchPtB ∧
    IsMinOn (thetaRepaired degenerateMarketSpec) (dispatchBoxFeasibleSet degenerateMarketSpec 1)
      degDispatchPtA ∧
    IsMinOn (thetaRepaired degenerateMarketSpec) (dispatchBoxFeasibleSet degenerateMarketSpec 1)
      degDispatchPtB ∧
    degCoupledPtA ≠ degCoupledPtB ∧
    GameTheory.IsVariationalInequalitySol
      (coupledGameBoxFeasibleSet degenerateMarketSpec 1 (-1) 1 (-1) 1)
      (coupledGameMap degenerateMarketSpec) degCoupledPtA ∧
    GameTheory.IsVariationalInequalitySol
      (coupledGameBoxFeasibleSet degenerateMarketSpec 1 (-1) 1 (-1) 1)
      (coupledGameMap degenerateMarketSpec) degCoupledPtB ∧
    (0 < dispatchQuadModulus degenerateMarketSpec ∧
      ∃! vStar, GameTheory.IsVariationalInequalitySol
        (dispatchQuadFeasibleSet degenerateMarketSpec degRgA 0)
        (dispatchQuadMap degenerateMarketSpec 0) vStar) ∧
    (¬ GameTheory.IsMonotoneOperatorOn Set.univ
        (fun x ↦ WithLp.toLp 2 (appAAsWrittenJacobian degenerateMarketSpec *ᵥ x.ofLp)) ∧
      thetaIntegralAsWritten degenerateMarketSpec degDispatchPtA = -1 ∧
      appAThetaAsWritten degenerateMarketSpec degDispatchPtA = 1 / 2 ∧
      thetaRepaired degenerateMarketSpec degDispatchPtA = 1) := by
  have hmemA_d : degDispatchPtA ∈ dispatchBoxFeasibleSet degenerateMarketSpec 1 :=
    ⟨deg_feasible_core degRgA (by simp [degRgA]) (fun k ↦ by fin_cases k <;> norm_num [degRgA])
      (fun k ↦ by fin_cases k <;> norm_num [degRgA]), fun _ ↦ by dsimp [degDispatchPtA]; norm_num⟩
  have hmemB_d : degDispatchPtB ∈ dispatchBoxFeasibleSet degenerateMarketSpec 1 :=
    ⟨deg_feasible_core degRgB (by simp [degRgB]) (fun k ↦ by fin_cases k <;> norm_num [degRgB])
      (fun k ↦ by fin_cases k <;> norm_num [degRgB]), fun _ ↦ by dsimp [degDispatchPtB]; norm_num⟩
  have hviA_d := deg_vi_dispatch degDispatchPtA hmemA_d (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by dsimp [degDispatchPtA]; simp [degRgA])
  have hviB_d := deg_vi_dispatch degDispatchPtB hmemB_d (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (by dsimp [degDispatchPtB]; simp [degRgB])
  have hconv_box := convex_dispatchBoxFeasibleSet degenerateMarketSpec 1
  have hminA := (isMinOn_thetaRepaired_iff_isVariationalInequalitySol degenerateMarketSpec
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hconv_box hmemA_d).mpr hviA_d
  have hminB := (isMinOn_thetaRepaired_iff_isVariationalInequalitySol degenerateMarketSpec
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hconv_box hmemB_d).mpr hviB_d
  have hmemA_c : degCoupledPtA ∈ coupledGameBoxFeasibleSet degenerateMarketSpec 1 (-1) 1 (-1) 1 :=
    ⟨deg_feasible_core degRgA (by simp [degRgA]) (fun k ↦ by fin_cases k <;> norm_num [degRgA])
        (fun k ↦ by fin_cases k <;> norm_num [degRgA]),
      fun _ ↦ by dsimp [degCoupledPtA]; norm_num,
      fun _ ↦ by dsimp [degCoupledPtA]; norm_num,
      fun _ ↦ by dsimp [degCoupledPtA]; norm_num⟩
  have hmemB_c : degCoupledPtB ∈ coupledGameBoxFeasibleSet degenerateMarketSpec 1 (-1) 1 (-1) 1 :=
    ⟨deg_feasible_core degRgB (by simp [degRgB]) (fun k ↦ by fin_cases k <;> norm_num [degRgB])
        (fun k ↦ by fin_cases k <;> norm_num [degRgB]),
      fun _ ↦ by dsimp [degCoupledPtB]; norm_num,
      fun _ ↦ by dsimp [degCoupledPtB]; norm_num,
      fun _ ↦ by dsimp [degCoupledPtB]; norm_num⟩
  have hviA_c := deg_vi_coupled degCoupledPtA hmemA_c (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by dsimp [degCoupledPtA]; simp [degRgA])
  have hviB_c := deg_vi_coupled degCoupledPtB hmemB_c (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by dsimp [degCoupledPtB]; simp [degRgB])
  have hne_d : degDispatchPtA ≠ degDispatchPtB := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (DispatchVar 1 2 1) ↦ v (.rg 0 0)) h
    dsimp [degDispatchPtA, degDispatchPtB] at this
    simp [degRgA, degRgB] at this
  have hne_c : degCoupledPtA ≠ degCoupledPtB := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (CoupledGameVar 1 2 1) ↦ v (Sum.inl (.rg 0 0))) h
    dsimp [degCoupledPtA, degCoupledPtB] at this
    simp [degRgA, degRgB] at this
  have hquad_ne : (dispatchQuadFeasibleSet degenerateMarketSpec degRgA 0).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_dispatchQuadFeasibleSet_iff degenerateMarketSpec degRgA 0
      (fun t ↦ by fin_cases t; simp [degRgA])
      (fun t k ↦ by fin_cases t; fin_cases k <;> norm_num [degRgA]) (fun _ _ ↦ le_rfl)]
    refine ⟨⟨fun t ↦ by fin_cases t; simp [dispatchQuadPg_def, dispatchQuadPs_def],
        fun t ↦ by fin_cases t; simp [degRgA],
        fun t k ↦ by fin_cases t; fin_cases k <;> norm_num [dispatchQuadPg_def, degRgA],
        ⟨fun _ _ ↦ le_rfl, fun t k ↦ by fin_cases t; fin_cases k <;> norm_num [degRgA]⟩,
        fun t l ↦ by fin_cases t; fin_cases l; simp [lineFlow_def]⟩,
      fun i ↦ (isMGLowerFeasible_iff _ _ _ _ _).mpr ⟨fun _ ↦ by simp [dispatchQuadPs_def],
        fun _ ↦ ⟨by simp [dispatchQuadPs_def], by simp [dispatchQuadPs_def]⟩,
        fun _ ↦ ⟨le_rfl, by simp [dispatchQuadPs_def]⟩⟩⟩
  have hmod := dispatchQuadModulus_pos degenerateMarketSpec one_pos
    (fun _ ↦ one_pos) (fun _ ↦ one_pos)
  have huniq := existsUnique_isVariationalInequalitySol_dispatchQuad degenerateMarketSpec
    one_pos (fun _ ↦ one_pos) (fun _ ↦ one_pos) degRgA 0 0 hquad_ne
  have hnot_m := not_isMonotoneOperatorOn_appAAsWrittenJacobian degenerateMarketSpec
    one_pos one_pos one_pos 0
  have hthetaA : thetaRepaired degenerateMarketSpec degDispatchPtA = 1 := by
    dsimp [degDispatchPtA]
    simp [thetaRepaired_def, degRgA]
  have happA : appAThetaAsWritten degenerateMarketSpec degDispatchPtA = 1 / 2 := by
    dsimp [degDispatchPtA]
    simp [appAThetaAsWritten_def, degRgA]
  exact ⟨isWellPosedMarket_degenerateMarketSpec, hne_d, hviA_d, hviB_d, hminA, hminB,
    hne_c, hviA_c, hviB_c, ⟨hmod, huniq⟩, fun h ↦ hnot_m (by simpa using h),
    by rw [thetaIntegralAsWritten_eq_neg_thetaRepaired, hthetaA], happA, hthetaA⟩

end NonUniquenessWitnesses

end Papers.arxiv_2306_12644
