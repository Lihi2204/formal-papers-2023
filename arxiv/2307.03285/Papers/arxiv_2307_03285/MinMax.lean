module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Bérczi-Kovács, András Frank, "A
   network flow approach to a common generalization of Clar and Fries numbers",
   arXiv:2307.03285, https://arxiv.org/abs/2307.03285, DOI:
   https://doi.org/10.1016/j.disc.2024.114145. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2307_03285.AuxiliaryNetwork
public import Papers.arxiv_2307_03285.DualReduction

import PaperLib.Combinatorics.Network.MinCostFlow
import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.Decomposition

/-!
# Double-Weighted Source-Sink Min-Max Formula and Clar–Fries Consequences

This module formalizes under standard Lean axioms the primal–dual network attainment theorems on
$D^*$, the main min-max formula between double-weighted source-sink pairs and circular covers on
$\overleftrightarrow{D}$, the primal–dual optimality extraction corollaries, the Section 5.4
consequences for sink-stable sets, resonant sets, and subset covers, and the end-to-end plane
bipartite Clar–Fries min-max theorems of E. Bérczi-Kovács and A. Frank, *A network flow approach to
a common generalization of Clar and Fries numbers* (`arXiv:2307.03285`).

## Main declarations

* `IsOptimalPrimalCirculation`, `IsOptimalDualSolution`, `exists_isOptimalPrimalCirculation_real`,
  `exists_int_isOptimalDualSolution_real`, `exists_int_isOptimalPrimalCirculation`: primal and dual
  LP attainment, complementary slackness, and integral attainment on $D^*$.
* `minmax_soSiPair_circularCover`, `sSup_soSiPair_eq_sInf_circularCover`,
  `minmax_soSiPair_int_circularCover`, `optimal_primal_dual_absorbedCover_soSi`,
  `optimal_primal_dual_rawCover_soSi`: double-weighted source-sink min-max theorem and primal–dual
  optimizer extraction.
* `DiCircuitFamily`, `diCircuitAValue`, `circuitFamilyAValueSum`, `IsDiCircuitFamilyCover`,
  `minmax_sinkStable_diCircuitFamily`, `minmax_sinkStable_int_diCircuitFamily`,
  `minmax_resonant_circularCover`, `minmax_resonant_int_circularCover`, `IsSetOutCover`,
  `IsSetInCover`, `IsSetCircularCover`, `minmax_subset_soSiPair`, `minmax_resonant_subset`,
  `isResonant_iff_forall_setCircularCover_ge_card`: sink-stable, resonant, and subset-cover
  min-max consequences.
* `PlaneBipartiteGraph.minmax_doubleWeightedClarFries`,
  `PlaneBipartiteGraph.minmax_int_doubleWeightedClarFries`,
  `PlaneBipartiteGraph.friesNumber_eq_min_setCircularCover`,
  `PlaneBipartiteGraph.clarNumber_eq_min_diCircuitFamily`, `dominoPlaneGraph_clar_fries_minmax`:
  end-to-end plane bipartite Clar–Fries min-max theorems and benchmark verification.

## Source correspondence

* Section 4.1, Theorem 4.1 `\label{minmax2}` (lines 1124–1135) and Section 5.2
  `\label{maxatleastmin}` (lines 1581–1606): `minmax_soSiPair_circularCover`,
  `sSup_soSiPair_eq_sInf_circularCover`, `minmax_soSiPair_int_circularCover`.
* Section 4.2 `\label{subsec:circulation}` (lines 1262–1289): `IsOptimalPrimalCirculation`,
  `IsOptimalDualSolution`, `exists_isOptimalPrimalCirculation_real`,
  `exists_int_isOptimalDualSolution_real`, `exists_int_isOptimalPrimalCirculation`.
* Section 5.2, Corollary 5.4 `\label{optrez}` (lines 1610–1623):
  `optimal_primal_dual_absorbedCover_soSi`, `optimal_int_primal_dual_absorbedCover_soSi`,
  `optimal_primal_dual_rawCover_soSi`, `optimal_int_primal_dual_rawCover_soSi`.
* Section 5.4, Theorem 5.5 `\label{mimax.wClar}` (lines 1659–1693): `DiCircuitFamily`,
  `diCircuitAValue`, `circuitFamilyAValueSum`, `IsDiCircuitFamilyCover`,
  `IsIntDiCircuitFamilyCover`, `isDiCircuitWalk_twoArc`, `exists_isDiCircuitFamilyCover`,
  `minmax_sinkStable_diCircuitFamily`, `minmax_sinkStable_int_diCircuitFamily`.
* Section 5.4, Theorem 5.7 `\label{minmax2b}` (lines 1717–1726): `minmax_resonant_circularCover`,
  `sSup_resonant_eq_sInf_circularCover`, `minmax_resonant_int_circularCover`.
* Section 5.4, Theorem 5.8 `\label{minmaxUoUi}` (lines 1729–1754): `IsSetOutCover`, `IsSetInCover`,
  `IsSetCircularCover`, `minmax_subset_soSiPair` (proved without requiring disjointness of
  $U_{\mathrm{o}}$ and $U_{\mathrm{i}}$).
* Section 5.4, Corollary 5.9 `\label{cor:U}` (lines 1762–1770): `IsSwappedSetCircularCover`,
  `isSwappedSetCircularCover_iff_swap`, `minmax_resonant_subset`,
  `isResonant_iff_forall_setCircularCover_ge_card`,
  `isResonant_iff_forall_swappedSetCircularCover_ge_card`.

## Formalization Notes

* `\label{optrez}` (Section 5.2, lines 1610–1623): as witnessed by
  `twoNodeRawCover_counterexample` in `AuxiliaryNetwork.lean`, applying unrerouted formula
  `\label{(zozidef)}` (`rawCoverOfPrimal`) directly to an arbitrary optimal solution $z^*$ of
  `\label{(optprimal)}` need not produce a valid circulation when $0$-cost reverse middle arcs
  $u v \in \overleftarrow{A}$ carry positive flow. Rerouting middle-layer flow via
  `absorbedCoverOfPrimal` (`= rawCoverOfPrimal ∘ reroutePrimalCirculation`) satisfies all
  conclusions unconditionally (`optimal_primal_dual_absorbedCover_soSi`), and
  `optimal_primal_dual_rawCover_soSi` establishes the raw formula whenever $z^*$ vanishes on all
  middle-layer arcs in $\overleftrightarrow{A}$.
-/

@[expose] public section

namespace Papers.arxiv_2307_03285

open Finset
open scoped Matrix
universe u

/-! ### 1. Primal–Dual Strong Duality and Integral Attainment on $D^*$ -/

section PrimalDualAttainment
/-- Optimal primal circulation $x^* \in R_{\mathrm{pr}}$ on $D^*$ minimizing $c^* x^*$. -/
def IsOptimalPrimalCirculation {V K : Type*} [Fintype V] [DecidableEq V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] [Ring K] [LE K] (w_o w_i : V → K)
    (xStar : TauCeti.Assignment (StarHom Q) K) : Prop :=
  IsPrimalCirculation Q w_o w_i xStar ∧
    ∀ x' : TauCeti.Assignment (StarHom Q) K, IsPrimalCirculation Q w_o w_i x' →
      TauCeti.assignmentCost (starCost Q K) xStar ≤ TauCeti.assignmentCost (starCost Q K) x'
theorem isOptimalPrimalCirculation_def {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] [Ring K] [LE K] (w_o w_i : V → K)
    (xStar : TauCeti.Assignment (StarHom Q) K) :
    IsOptimalPrimalCirculation Q w_o w_i xStar =
      (IsPrimalCirculation Q w_o w_i xStar ∧
        ∀ x' : TauCeti.Assignment (StarHom Q) K, IsPrimalCirculation Q w_o w_i x' →
          TauCeti.assignmentCost (starCost Q K) xStar ≤
            TauCeti.assignmentCost (starCost Q K) x') := rfl
@[simp, grind =] theorem isOptimalPrimalCirculation_iff {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [Ring K] [LE K] {w_o w_i : V → K}
    {xStar : TauCeti.Assignment (StarHom Q) K} :
    IsOptimalPrimalCirculation Q w_o w_i xStar ↔
      IsPrimalCirculation Q w_o w_i xStar ∧
        ∀ x' : TauCeti.Assignment (StarHom Q) K, IsPrimalCirculation Q w_o w_i x' →
          TauCeti.assignmentCost (starCost Q K) xStar ≤
            TauCeti.assignmentCost (starCost Q K) x' := Iff.rfl

/-- Optimal dual solution $(\pi^*, y^*) \in R_{\mathrm{du}}$ on $D^*$ maximizing $M(\pi^*)$. -/
def IsOptimalDualSolution {V K : Type*} [Fintype V] (Q : V → V → Type*) [CommRing K] [LE K]
    (w_o w_i : V → K) (πStar : StarNode V → K)
    (yStar : TauCeti.Assignment (StarHom Q) K) : Prop :=
  IsDualSolution Q πStar yStar ∧
    ∀ (π' : StarNode V → K) (y' : TauCeti.Assignment (StarHom Q) K),
      IsDualSolution Q π' y' → starPotentialWeight w_o w_i π' ≤ starPotentialWeight w_o w_i πStar
theorem isOptimalDualSolution_def {V K : Type*} [Fintype V] (Q : V → V → Type*) [CommRing K]
    [LE K] (w_o w_i : V → K) (πStar : StarNode V → K)
    (yStar : TauCeti.Assignment (StarHom Q) K) :
    IsOptimalDualSolution Q w_o w_i πStar yStar =
      (IsDualSolution Q πStar yStar ∧
        ∀ (π' : StarNode V → K) (y' : TauCeti.Assignment (StarHom Q) K),
          IsDualSolution Q π' y' →
            starPotentialWeight w_o w_i π' ≤ starPotentialWeight w_o w_i πStar) := rfl
@[simp, grind =] theorem isOptimalDualSolution_iff {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [CommRing K] [LE K] {w_o w_i : V → K} {πStar : StarNode V → K}
    {yStar : TauCeti.Assignment (StarHom Q) K} :
    IsOptimalDualSolution Q w_o w_i πStar yStar ↔
      IsDualSolution Q πStar yStar ∧
        ∀ (π' : StarNode V → K) (y' : TauCeti.Assignment (StarHom Q) K),
          IsDualSolution Q π' y' →
            starPotentialWeight w_o w_i π' ≤ starPotentialWeight w_o w_i πStar := Iff.rfl
/-- Equivalence of `IsOptimalDualSolution` with maximizing $f^* y^*$ over $R_{\mathrm{du}}$. -/
theorem isOptimalDualSolution_iff_assignmentCost_starLower {V K : Type*} [Fintype V]
    [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [CommRing K] [LE K]
    {w_o w_i : V → K} {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K} :
    IsOptimalDualSolution Q w_o w_i πStar yStar ↔
      IsDualSolution Q πStar yStar ∧
        ∀ (π' : StarNode V → K) (y' : TauCeti.Assignment (StarHom Q) K),
          IsDualSolution Q π' y' →
            TauCeti.assignmentCost (starLower (Q := Q) w_o w_i) y' ≤
              TauCeti.assignmentCost (starLower (Q := Q) w_o w_i) yStar := by
  rw [isOptimalDualSolution_iff]
  refine and_congr_right fun hy ↦ forall_congr' fun π' ↦ forall_congr' fun y' ↦
    imp_congr_right fun hy' ↦ ?_
  rw [assignmentCost_starLower_eq_starPotentialWeight w_o w_i hy',
    assignmentCost_starLower_eq_starPotentialWeight w_o w_i hy]

/-- Casting an integral dual pair into a linearly ordered commutative ring preserves and reflects
`IsDualSolution`. -/
theorem isDualSolution_map_intCast_iff {V K : Type*} {Q : V → V → Type*} [CommRing K]
    [LinearOrder K] [IsStrictOrderedRing K] {πStar : StarNode V → ℤ}
    {yStar : TauCeti.Assignment (StarHom Q) ℤ} :
    IsDualSolution Q (fun p ↦ (πStar p : K)) (yStar.map (Int.castAddHom K)) ↔
      IsDualSolution Q πStar yStar := by
  have hcost : ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q),
      (starCost Q ℤ a : K) = starCost Q K a := fun _ _ a ↦ by
    rcases a with _ | _ | (_ | _) | (_ | _) | (_ | _) <;> simp
  rw [isDualSolution_iff, isDualSolution_iff]
  refine and_congr (forall_congr' fun p ↦ forall_congr' fun q ↦ forall_congr' fun a ↦ ?_)
    ⟨fun h p q a ↦ (Int.cast_le (R := K)).mp (by simpa using h p q a),
      fun h p q a ↦ by simpa using Int.cast_mono (R := K) (h p q a)⟩
  rw [TauCeti.Assignment.map_apply, Int.coe_castAddHom, ← Int.cast_sub, ← Int.cast_add, ← hcost a,
    Int.cast_inj]
/-- Zero duality gap certifies primal optimality on $D^*$. -/
theorem isOptimalPrimalCirculation_of_dual_eq {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {w_o w_i : V → K} {xStar : TauCeti.Assignment (StarHom Q) K}
    {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K}
    (hx : IsPrimalCirculation Q w_o w_i xStar) (hy : IsDualSolution Q πStar yStar)
    (heq : starPotentialWeight w_o w_i πStar = TauCeti.assignmentCost (starCost Q K) xStar) :
    IsOptimalPrimalCirculation Q w_o w_i xStar :=
  ⟨hx, fun _ hx' ↦ heq ▸ starPotentialWeight_le_assignmentCost_starCost hx' hy⟩
/-- Zero duality gap certifies dual optimality on $D^*$. -/
theorem isOptimalDualSolution_of_primal_eq {V K : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {w_o w_i : V → K} {xStar : TauCeti.Assignment (StarHom Q) K}
    {πStar : StarNode V → K} {yStar : TauCeti.Assignment (StarHom Q) K}
    (hx : IsPrimalCirculation Q w_o w_i xStar) (hy : IsDualSolution Q πStar yStar)
    (heq : starPotentialWeight w_o w_i πStar = TauCeti.assignmentCost (starCost Q K) xStar) :
    IsOptimalDualSolution Q w_o w_i πStar yStar :=
  ⟨hy, fun _ _ hy' ↦ (starPotentialWeight_le_assignmentCost_starCost hx hy').trans_eq heq.symm⟩

private lemma dotProduct_starCost_eq_assignmentCost {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] [CommSemiring K]
    (x : TauCeti.Assignment (StarHom Q) K) :
    (fun e : Arc (StarHom Q) ↦ starCost Q K e.2.2) ⬝ᵥ (fun e : Arc (StarHom Q) ↦ x e.2.2) =
      TauCeti.assignmentCost (starCost Q K) x := by
  change (∑ e : Σ p : StarNode V, Σ q : StarNode V, StarHom Q p q,
      starCost Q K e.2.2 * x e.2.2) = _
  rw [Fintype.sum_sigma, TauCeti.assignmentCost_def]
  exact sum_congr rfl fun p _ ↦ (Fintype.sum_sigma _).trans
    (sum_congr rfl fun q _ ↦ sum_congr rfl fun a _ ↦ mul_comm _ _)
private lemma dotProduct_starCost_starLower_eq_zero {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] [Semiring K] (w_o w_i : V → K) :
    (fun e : Arc (StarHom Q) ↦ starCost Q K e.2.2) ⬝ᵥ
      (fun e : Arc (StarHom Q) ↦ starLower (Q := Q) w_o w_i e.2.2) = 0 := by
  refine sum_eq_zero fun ⟨_, _, a⟩ _ ↦ ?_
  rcases a with _ | _ | (_ | _) | (_ | _) | (_ | _) <;> simp

/-- **Real primal attainment on $D^*$.** For nonnegative real weights `w_o, w_i : V → ℝ` on a
weakly connected digraph `Q` with `2 ≤ Fintype.card V`, an optimal real primal circulation exists.
-/
theorem exists_isOptimalPrimalCirculation_real {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (hconn : IsWeaklyConnected Q)
    (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℝ} (ho : 0 ≤ w_o) (hi : 0 ≤ w_i) :
    ∃ xStar : TauCeti.Assignment (StarHom Q) ℝ, IsOptimalPrimalCirculation Q w_o w_i xStar := by
  let A : Matrix (StarNode V) (Arc (StarHom Q)) ℝ := (starIncMatrix Q ℝ)ᵀ
  let fVec : Arc (StarHom Q) → ℝ := fun e ↦ starLower (Q := Q) w_o w_i e.2.2
  let cVec : Arc (StarHom Q) → ℝ := fun e ↦ starCost Q ℝ e.2.2
  let bVec : StarNode V → ℝ := -(A *ᵥ fVec)
  obtain ⟨x₀, hx₀⟩ := exists_isPrimalCirculation hconn hcard ho hi
  have hP : ∃ xTilde : Arc (StarHom Q) → ℝ, LinearProgramming.IsPrimalFeasible A bVec xTilde := by
    refine ⟨fun e ↦ x₀ e.2.2 - fVec e, ?_, fun e ↦ sub_nonneg.mpr (hx₀.2 e.1 e.2.1 e.2.2)⟩
    have hx₀_eq := ((isPrimalCirculation_iff_starIncMatrix Q w_o w_i x₀).mp hx₀).1
    change (A *ᵥ ((fun e : Arc (StarHom Q) ↦ x₀ e.2.2) - fVec)) = -(A *ᵥ fVec)
    rw [Matrix.mulVec_sub, hx₀_eq, zero_sub]
  have hD : ∃ y : StarNode V → ℝ, LinearProgramming.IsDualFeasible A cVec y :=
    ⟨0, fun e ↦ by simp only [Matrix.mulVec_zero, Pi.zero_apply, cVec]
                   exact starCost_nonneg Q e.1 e.2.1 e.2.2⟩
  obtain ⟨xTilde, -, hxOpt, -, -⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible hP hD
  let xStar : TauCeti.Assignment (StarHom Q) ℝ :=
    fun p q a ↦ starLower (Q := Q) w_o w_i a + xTilde ⟨p, q, a⟩
  have hxStar_feas : IsPrimalCirculation Q w_o w_i xStar := by
    rw [isPrimalCirculation_iff_starIncMatrix]
    refine ⟨?_, fun p q a ↦ le_add_of_nonneg_right (hxOpt.isPrimalFeasible.nonneg ⟨p, q, a⟩)⟩
    change A *ᵥ (fVec + xTilde) = 0
    rw [Matrix.mulVec_add, hxOpt.isPrimalFeasible.mulVec_eq, add_neg_cancel]
  refine ⟨xStar, hxStar_feas, fun x' hx' ↦ ?_⟩
  have hx'_tilde : LinearProgramming.IsPrimalFeasible A bVec (fun e ↦ x' e.2.2 - fVec e) := by
    refine ⟨?_, fun e ↦ sub_nonneg.mpr (hx'.2 e.1 e.2.1 e.2.2)⟩
    have hx'_eq := ((isPrimalCirculation_iff_starIncMatrix Q w_o w_i x').mp hx').1
    change A *ᵥ ((fun e : Arc (StarHom Q) ↦ x' e.2.2) - fVec) = -(A *ᵥ fVec)
    rw [Matrix.mulVec_sub, hx'_eq, zero_sub]
  have hle := hxOpt.le_dotProduct hx'_tilde
  have hcost_star : TauCeti.assignmentCost (starCost Q ℝ) xStar = cVec ⬝ᵥ xTilde := by
    rw [← dotProduct_starCost_eq_assignmentCost Q xStar]
    change cVec ⬝ᵥ (fVec + xTilde) = cVec ⬝ᵥ xTilde
    rw [dotProduct_add, dotProduct_starCost_starLower_eq_zero, zero_add]
  have hcost_x' : TauCeti.assignmentCost (starCost Q ℝ) x' =
      cVec ⬝ᵥ (fun e ↦ x' e.2.2 - fVec e) := by
    rw [← dotProduct_starCost_eq_assignmentCost Q x']
    change cVec ⬝ᵥ (fun e : Arc (StarHom Q) ↦ x' e.2.2) =
      cVec ⬝ᵥ ((fun e : Arc (StarHom Q) ↦ x' e.2.2) - fVec)
    rw [dotProduct_sub, dotProduct_starCost_starLower_eq_zero, sub_zero]
  linarith

private lemma intCast_walkCost_residual_starCost {V : Type*} {Q : V → V → Type*}
    {cap : TauCeti.Assignment (TauCeti.ResidualHom (StarHom Q)) ℝ} {p₀ q₀ : StarNode V}
    (w : TauCeti.ArrowWalk (TauCeti.PositiveHom cap) p₀ q₀) :
    ((TauCeti.walkCost (fun _ _ b ↦ TauCeti.residualCost (starCost Q ℤ) b.1) w : ℤ) : ℝ) =
      TauCeti.walkCost (TauCeti.residualCost (starCost Q ℝ)) w.coePositive := by
  have hstep : ∀ ⦃r s : StarNode V⦄ (b : TauCeti.ResidualHom (StarHom Q) r s),
      ((TauCeti.residualCost (starCost Q ℤ) b : ℤ) : ℝ) =
        TauCeti.residualCost (starCost Q ℝ) b := by
    intro r s b; rcases b with a | a <;> rcases a with _ | _ | (_ | _) | (_ | _) | (_ | _) <;> simp
  rw [TauCeti.walkCost_coePositive]
  induction w with
  | nil => simp
  | cons w e ih =>
    change ((TauCeti.walkCost _ (TauCeti.ArrowWalk.cons w e) : ℤ) : ℝ) =
      TauCeti.walkCost _ (TauCeti.ArrowWalk.cons w e)
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, Int.cast_add, ih, hstep e.1]

/-- **Integral dual attainment and complementary slackness from an optimal real circulation.** -/
theorem exists_int_isOptimalDualSolution_of_isOptimalPrimalCirculation {V : Type*} [Fintype V]
    [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] {w_o w_i : V → ℝ}
    {xStar : TauCeti.Assignment (StarHom Q) ℝ}
    (hxStar : IsOptimalPrimalCirculation Q w_o w_i xStar) :
    ∃ πStar : StarNode V → ℤ,
      let yStar := starCost Q ℤ - TauCeti.potentialDiff πStar
      IsDualSolution Q πStar yStar ∧
      IsOptimalDualSolution Q w_o w_i (fun p ↦ (πStar p : ℝ)) (yStar.map (Int.castAddHom ℝ)) ∧
      (∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q),
        (xStar a - starLower w_o w_i a) * (yStar a : ℝ) = 0) ∧
      starPotentialWeight w_o w_i (fun p ↦ (πStar p : ℝ)) =
        TauCeti.assignmentCost (starCost Q ℝ) xStar := by
  let U : ℝ := (∑ e : Arc (StarHom Q), |xStar e.2.2|) + 1
  have hlt_U : ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), xStar a < U := fun p q a ↦ by
    have hle1 : xStar a ≤ |xStar a| := le_abs_self _
    have hle2 : |xStar a| ≤ ∑ e : Arc (StarHom Q), |xStar e.2.2| :=
      single_le_sum (f := fun e : Arc (StarHom Q) ↦ |xStar e.2.2|)
        (fun _ _ ↦ abs_nonneg _) (mem_univ ⟨p, q, a⟩)
    linarith
  let lo : TauCeti.Assignment (StarHom Q) ℝ := starLower w_o w_i
  let hi : TauCeti.Assignment (StarHom Q) ℝ := fun _ _ _ ↦ U
  let fStar : TauCeti.ExcessFlow lo hi 0 :=
    ⟨xStar, ⟨hxStar.1.2, fun _ _ a ↦ (hlt_U a).le⟩,
      funext ((TauCeti.isCirculation_iff xStar).mp hxStar.1.1)⟩
  have hf_min : TauCeti.ExcessFlow.IsMinCost (starCost Q ℝ) fStar := fun g ↦
    hxStar.2 g.val ⟨(TauCeti.isCirculation_iff g.val).mpr (congrFun g.property.2), g.mem_Icc.1⟩
  have hclosed_real :=
    (TauCeti.ExcessFlow.isMinCost_iff_forall_closed_positive_walkCost_nonneg fStar).mp hf_min
  let cap := TauCeti.residualCapacity lo hi fStar.val
  have _ : ∀ p q : StarNode V, Finite (TauCeti.PositiveHom cap p q) := fun _ _ ↦ Subtype.finite
  have hclosed_int : ∀ (p₀ : StarNode V)
      (w : TauCeti.ArrowWalk (TauCeti.PositiveHom cap) p₀ p₀),
      (0 : ℤ) ≤ TauCeti.walkCost (fun _ _ b ↦ TauCeti.residualCost (starCost Q ℤ) b.1) w := by
    intro p₀ w
    have hge := (intCast_walkCost_residual_starCost w).trans_ge (hclosed_real p₀ w)
    exact_mod_cast hge
  obtain ⟨πStar, hπ⟩ := (TauCeti.exists_potential_iff_forall_closed_walkCost_nonneg
    (Q := TauCeti.PositiveHom cap)
    (c := fun _ _ b ↦ TauCeti.residualCost (starCost Q ℤ) b.1)).mpr hclosed_int
  let yStar : TauCeti.Assignment (StarHom Q) ℤ := starCost Q ℤ - TauCeti.potentialDiff πStar
  have hy_int : IsDualSolution Q πStar yStar := by
    rw [isDualSolution_iff_eq_and_le]; refine ⟨rfl, fun p q a ↦ ?_⟩
    have hpos : 0 < cap (.inl a) := by
      dsimp only [cap]; rw [TauCeti.residualCapacity_inl]; exact sub_pos.mpr (hlt_U a)
    exact hπ ⟨.inl a, hpos⟩
  have hcs : ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q),
      (xStar a - starLower w_o w_i a) * (yStar a : ℝ) = 0 := by
    intro p q a
    rcases (hxStar.1.2 p q a).eq_or_lt with heq | hgt
    · rw [← heq, sub_self, zero_mul]
    · have hpos : 0 < cap (.inr a) := by
        dsimp only [cap]; rw [TauCeti.residualCapacity_inr]; exact sub_pos.mpr hgt
      have hrev : πStar p - πStar q ≤ -starCost Q ℤ a := hπ ⟨.inr a, hpos⟩
      have hfwd := (isDualSolution_iff_eq_and_le.mp hy_int).2 a
      have hy0 : yStar a = 0 := by change starCost Q ℤ a - (πStar q - πStar p) = 0; omega
      rw [hy0, Int.cast_zero, mul_zero]
  let πR : StarNode V → ℝ := fun p ↦ (πStar p : ℝ)
  let yR : TauCeti.Assignment (StarHom Q) ℝ := yStar.map (Int.castAddHom ℝ)
  have hy_real : IsDualSolution Q πR yR := isDualSolution_map_intCast_iff.mpr hy_int
  have hval_eq : starPotentialWeight w_o w_i πR = TauCeti.assignmentCost (starCost Q ℝ) xStar := by
    rw [← assignmentCost_starLower_eq_starPotentialWeight w_o w_i hy_real]
    have h1 : TauCeti.assignmentCost (starLower (Q := Q) w_o w_i) yR =
        TauCeti.assignmentCost yR xStar := by
      simp only [TauCeti.assignmentCost_def, smul_eq_mul]
      refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun a _ ↦ ?_
      have hcs_a := hcs a; have hyR_a : yR a = (yStar a : ℝ) := rfl; rw [hyR_a]; linarith
    have h2 : TauCeti.assignmentCost yR xStar = TauCeti.assignmentCost (starCost Q ℝ) xStar := by
      rw [(isDualSolution_iff_eq_and_le.mp hy_real).1, TauCeti.assignmentCost_sub_left,
        hxStar.1.1.assignmentCost_potentialDiff_eq_zero πR, sub_zero]
    exact h1.trans h2
  exact ⟨πStar, hy_int, isOptimalDualSolution_of_primal_eq hxStar.1 hy_real hval_eq, hcs, hval_eq⟩

/-- **Simultaneous real primal and integral dual attainment on $D^*$.** -/
theorem exists_int_isOptimalDualSolution_real {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (hconn : IsWeaklyConnected Q)
    (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℝ} (ho : 0 ≤ w_o) (hi : 0 ≤ w_i) :
    ∃ (xStar : TauCeti.Assignment (StarHom Q) ℝ) (πStar : StarNode V → ℤ),
      let yStar := starCost Q ℤ - TauCeti.potentialDiff πStar
      IsOptimalPrimalCirculation Q w_o w_i xStar ∧
      IsDualSolution Q πStar yStar ∧
      IsOptimalDualSolution Q w_o w_i (fun p ↦ (πStar p : ℝ)) (yStar.map (Int.castAddHom ℝ)) ∧
      (∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q),
        (xStar a - starLower w_o w_i a) * (yStar a : ℝ) = 0) ∧
      starPotentialWeight w_o w_i (fun p ↦ (πStar p : ℝ)) =
        TauCeti.assignmentCost (starCost Q ℝ) xStar := by
  obtain ⟨xStar, hxStar⟩ := exists_isOptimalPrimalCirculation_real hconn hcard ho hi
  obtain ⟨πStar, hy_int, hy_opt, hcs, hval⟩ :=
    exists_int_isOptimalDualSolution_of_isOptimalPrimalCirculation hxStar
  exact ⟨xStar, πStar, hxStar, hy_int, hy_opt, hcs, hval⟩

/-- For nonnegative integer weights `w_o, w_i : V → ℤ`, an integral dual pair `(πStar, yStar)` is
optimal over `ℤ` iff its real cast is optimal over all real dual solutions on $D^*$. -/
theorem isOptimalDualSolution_int_iff_real {V : Type*} [Fintype V]
    {Q : V → V → Type*} [∀ u v, Finite (Q u v)] (hconn : IsWeaklyConnected Q)
    (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℤ} (ho : 0 ≤ w_o) (hi : 0 ≤ w_i)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ} :
    IsOptimalDualSolution Q w_o w_i πStar yStar ↔
      IsOptimalDualSolution Q (fun v ↦ (w_o v : ℝ)) (fun v ↦ (w_i v : ℝ))
        (fun p ↦ (πStar p : ℝ)) (yStar.map (Int.castAddHom ℝ)) := by
  classical
  let _ : ∀ u v, Fintype (Q u v) := fun _ _ ↦ Fintype.ofFinite _
  have hwt : ∀ π : StarNode V → ℤ,
      starPotentialWeight (fun v ↦ (w_o v : ℝ)) (fun v ↦ (w_i v : ℝ)) (fun p ↦ (π p : ℝ)) =
        ((starPotentialWeight w_o w_i π : ℤ) : ℝ) := fun π ↦ by simp [starPotentialWeight_def]
  refine ⟨fun ⟨hy, hmax⟩ ↦ ⟨isDualSolution_map_intCast_iff.mpr hy, fun π' y' hy' ↦ ?_⟩,
    fun ⟨hyR, hmaxR⟩ ↦ ⟨isDualSolution_map_intCast_iff.mp hyR, fun π' y' hy' ↦ ?_⟩⟩
  · have hwoR : (0 : V → ℝ) ≤ fun v ↦ (w_o v : ℝ) := fun v ↦
      by simpa using Int.cast_mono (R := ℝ) (ho v)
    have hwiR : (0 : V → ℝ) ≤ fun v ↦ (w_i v : ℝ) := fun v ↦
      by simpa using Int.cast_mono (R := ℝ) (hi v)
    obtain ⟨_, π₀, -, hy₀_int, hy₀_opt, -, -⟩ :=
      exists_int_isOptimalDualSolution_real hconn hcard hwoR hwiR
    have hle1 := hy₀_opt.2 π' y' hy'
    have hle2 : ((starPotentialWeight w_o w_i π₀ : ℤ) : ℝ) ≤
        ((starPotentialWeight w_o w_i πStar : ℤ) : ℝ) := Int.cast_mono (hmax π₀ _ hy₀_int)
    rw [hwt π₀] at hle1; rw [hwt πStar]; exact hle1.trans hle2
  · have hle := hmaxR (fun p ↦ (π' p : ℝ)) (y'.map (Int.castAddHom ℝ))
      (isDualSolution_map_intCast_iff.mpr hy')
    rw [hwt π', hwt πStar] at hle; exact Int.cast_le.mp hle
private lemma intCast_assignmentCost_starCost {V : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (z : TauCeti.Assignment (StarHom Q) ℤ) :
    ((TauCeti.assignmentCost (starCost Q ℤ) z : ℤ) : ℝ) =
      TauCeti.assignmentCost (starCost Q ℝ) (z.map (Int.castAddHom ℝ)) := by
  rw [assignmentCost_starCost_eq, assignmentCost_starCost_eq]; push_cast; rfl
/-- **Integral primal attainment on $D^*$.** For nonnegative integer weights `w_o, w_i : V → ℤ`,
there exists an integer primal circulation `zStar` optimal over both `ℤ` and `ℝ`. -/
theorem exists_int_isOptimalPrimalCirculation {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (hconn : IsWeaklyConnected Q)
    (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℤ} (ho : 0 ≤ w_o) (hi : 0 ≤ w_i) :
    ∃ zStar : TauCeti.Assignment (StarHom Q) ℤ,
      IsOptimalPrimalCirculation Q w_o w_i zStar ∧
      IsOptimalPrimalCirculation Q (fun v ↦ (w_o v : ℝ)) (fun v ↦ (w_i v : ℝ))
        (zStar.map (Int.castAddHom ℝ)) := by
  classical
  let w_oR : V → ℝ := fun v ↦ (w_o v : ℝ); let w_iR : V → ℝ := fun v ↦ (w_i v : ℝ)
  have hoR : 0 ≤ w_oR := fun v ↦ by simpa [w_oR] using Int.cast_mono (R := ℝ) (ho v)
  have hiR : 0 ≤ w_iR := fun v ↦ by simpa [w_iR] using Int.cast_mono (R := ℝ) (hi v)
  obtain ⟨xStar_real, hxStar_real⟩ := exists_isOptimalPrimalCirculation_real hconn hcard hoR hiR
  let U : ℤ := (⌈∑ e : Arc (StarHom Q), |xStar_real e.2.2|⌉₊ : ℤ) + 1
  have hle_U : ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), xStar_real a ≤ (U : ℝ) := fun p q a ↦ by
    have h2 := single_le_sum (f := fun e : Arc (StarHom Q) ↦ |xStar_real e.2.2|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ ⟨p, q, a⟩)
    have h3 := Nat.le_ceil (∑ e : Arc (StarHom Q), |xStar_real e.2.2|)
    have hU : (U : ℝ) = ((⌈∑ e : Arc (StarHom Q), |xStar_real e.2.2|⌉₊ : ℕ) : ℝ) + 1 := by
      push_cast [U]; rfl
    linarith [le_abs_self (xStar_real a)]
  let loR : TauCeti.Assignment (StarHom Q) ℝ := starLower w_oR w_iR
  let hiR : TauCeti.Assignment (StarHom Q) ℝ := fun _ _ _ ↦ (U : ℝ)
  let fReal : TauCeti.ExcessFlow loR hiR 0 :=
    ⟨xStar_real, ⟨hxStar_real.1.2, fun _ _ a ↦ hle_U a⟩,
      funext ((TauCeti.isCirculation_iff xStar_real).mp hxStar_real.1.1)⟩
  obtain ⟨fInt, hf_mem, hf_min⟩ :=
    TauCeti.ExcessFlow.exists_isMinCost_mem_zmultiples (starCost Q ℝ) zero_lt_one
      (fun _ _ a ↦ AddSubgroup.mem_zmultiples_iff.mpr
        ⟨starLower w_o w_i a, by cases a <;> simp [loR, w_oR, w_iR]⟩)
      (fun _ _ _ ↦ AddSubgroup.mem_zmultiples_iff.mpr ⟨U, by simp [hiR]⟩)
      (fun _ ↦ zero_mem _) ⟨fReal⟩
  have hex_int : ∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), ∃ z : ℤ, (z : ℝ) = fInt.val a :=
    fun _ _ a ↦ let ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp (hf_mem a)
      ⟨z, by simpa using hz⟩
  let zStar : TauCeti.Assignment (StarHom Q) ℤ := fun p q a ↦ (hex_int a).choose
  have hz_cast : zStar.map (Int.castAddHom ℝ) = fInt.val :=
    funext fun _ ↦ funext fun _ ↦ funext fun a ↦ (hex_int a).choose_spec
  have hz_primal : IsPrimalCirculation Q w_o w_i zStar := by
    refine ⟨(TauCeti.isCirculation_iff zStar).mpr fun p ↦ Int.cast_injective (α := ℝ) ?_,
      fun p q a ↦ Int.cast_le (R := ℝ).mp ?_⟩
    · change (Int.castAddHom ℝ) (TauCeti.excessAt zStar p) = (0 : ℤ)
      rw [TauCeti.map_excessAt, hz_cast, fInt.excessAt_eq]; simp
    · have hle := fInt.mem_Icc.1 p q a; rw [← hz_cast] at hle
      have hlo_eq : ((starLower (Q := Q) w_o w_i a : ℤ) : ℝ) = loR a := by
        cases a <;> simp [loR, w_oR, w_iR]
      exact hlo_eq.trans_le hle
  have hz_opt_real : IsOptimalPrimalCirculation Q w_oR w_iR (zStar.map (Int.castAddHom ℝ)) := by
    refine ⟨hz_primal.map_intCast, fun x' hx' ↦ ?_⟩
    rw [hz_cast]; exact (hf_min fReal).trans (hxStar_real.2 x' hx')
  refine ⟨zStar, ⟨hz_primal, fun z' hz' ↦ Int.cast_le (R := ℝ).mp ?_⟩, hz_opt_real⟩
  rw [intCast_assignmentCost_starCost Q zStar, intCast_assignmentCost_starCost Q z']
  exact hz_opt_real.2 _ hz'.map_intCast
end PrimalDualAttainment

/-! ### 2. Double-Weighted Source-Sink Min-Max Formula and Optimizer Extraction -/

section MinMaxFormula
/-- **Double-weighted source-sink min-max theorem (real weights).** -/
theorem minmax_soSiPair_circularCover {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (hconn : IsWeaklyConnected Q)
    (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℝ} (ho : 0 ≤ w_o) (hi : 0 ≤ w_i) :
    ∃ (Y_o Y_i : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ),
      IsSoSiPair Q Y_o Y_i ∧ IsCircularCover Q w_o w_i z_o z_i ∧
      setWeight w_o Y_o + setWeight w_i Y_i = circularCoverCost z_o z_i ∧
      IsGreatest {v : ℝ | ∃ Y_o' Y_i' : Finset V,
          IsSoSiPair Q Y_o' Y_i' ∧ setWeight w_o Y_o' + setWeight w_i Y_i' = v}
        (setWeight w_o Y_o + setWeight w_i Y_i) ∧
      IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
          IsCircularCover Q w_o w_i z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
        (circularCoverCost z_o z_i) := by
  obtain ⟨xStar, πStar, hxStar, hy_int, -, -, hval_eq⟩ :=
    exists_int_isOptimalDualSolution_real hconn hcard ho hi
  let Y_o := soSiOutOfDual (starCost Q ℤ - TauCeti.potentialDiff πStar)
  let Y_i := soSiInOfDual (starCost Q ℤ - TauCeti.potentialDiff πStar)
  let z_o := (absorbedCoverOfPrimal xStar).1; let z_i := (absorbedCoverOfPrimal xStar).2
  obtain ⟨hsosi, hwt_eq⟩ := isSoSiPair_of_int_isDualSolution hconn hcard hy_int w_o w_i
  have hcov : IsCircularCover Q w_o w_i z_o z_i := isCircularCover_absorbedCoverOfPrimal hxStar.1
  have heq : setWeight w_o Y_o + setWeight w_i Y_i = circularCoverCost z_o z_i :=
    hwt_eq.trans (hval_eq.trans (circularCoverCost_absorbedCoverOfPrimal xStar).symm)
  exact ⟨Y_o, Y_i, z_o, z_i, hsosi, hcov, heq,
    ⟨⟨Y_o, Y_i, hsosi, rfl⟩, fun _ ⟨Y_o', Y_i', hY', hEq'⟩ ↦
      hEq' ▸ (soSiWeight_le_circularCoverCost hY' hcov).trans_eq heq.symm⟩,
    ⟨⟨z_o, z_i, hcov, rfl⟩, fun _ ⟨z_o', z_i', hz', hEq'⟩ ↦
      hEq' ▸ heq.symm.trans_le (soSiWeight_le_circularCoverCost hsosi hz')⟩⟩

/-- Supremum–infimum formulation of the double-weighted source-sink min-max theorem over `ℝ`. -/
theorem sSup_soSiPair_eq_sInf_circularCover {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℝ}
    (ho : 0 ≤ w_o) (hi : 0 ≤ w_i) :
    sSup {v : ℝ | ∃ Y_o' Y_i' : Finset V,
        IsSoSiPair Q Y_o' Y_i' ∧ setWeight w_o Y_o' + setWeight w_i Y_i' = v} =
      sInf {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
        IsCircularCover Q w_o w_i z_o' z_i' ∧ circularCoverCost z_o' z_i' = v} := by
  obtain ⟨_, _, _, _, -, -, heq, hgreat, hleast⟩ :=
    minmax_soSiPair_circularCover hconn hcard ho hi
  rw [hgreat.csSup_eq, hleast.csInf_eq, heq]

/-- Casting an integer circular cover into an ordered commutative ring preserves `IsCircularCover`.
-/
theorem IsCircularCover.map_intCast {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [Ring K] [PartialOrder K] [IsOrderedRing K] {w_o w_i : V → ℤ}
    {z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ}
    (hcov : IsCircularCover Q w_o w_i z_o z_i) :
    IsCircularCover Q (fun v ↦ (w_o v : K)) (fun v ↦ (w_i v : K))
      (z_o.map (Int.castAddHom K)) (z_i.map (Int.castAddHom K)) := by
  obtain ⟨hzo0, hzi0, hwo, hwi, hcirc⟩ := hcov
  refine ⟨fun u v a ↦ by simpa using Int.cast_mono (R := K) (hzo0 u v a),
    fun u v a ↦ by simpa using Int.cast_mono (R := K) (hzi0 u v a),
    fun v ↦ by simpa [outWeightNode_def] using Int.cast_mono (R := K) (hwo v),
    fun v ↦ by simpa [inWeightNode_def] using Int.cast_mono (R := K) (hwi v),
    (TauCeti.isCirculation_iff _).mpr fun v ↦ ?_⟩
  have hmap : z_o.map (Int.castAddHom K) + z_i.map (Int.castAddHom K) =
      (z_o + z_i).map (Int.castAddHom K) := by funext _ _ _; simp
  rw [hmap, ← TauCeti.map_excessAt, (TauCeti.isCirculation_iff _).mp hcirc v, map_zero]
/-- Casting an integer cover pair into a ring commutes with `circularCoverCost`. -/
theorem circularCoverCost_map_intCast {V K : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [Ring K]
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) :
    circularCoverCost (Q := Q) (z_o.map (Int.castAddHom K)) (z_i.map (Int.castAddHom K)) =
      ((circularCoverCost (Q := Q) z_o z_i : ℤ) : K) := by
  simp only [circularCoverCost_def, TauCeti.assignmentCost_def, Fintype.sum_sum_type, arcCost_inl,
    arcCost_inr, smul_eq_mul, mul_one, mul_zero, sum_const_zero, add_zero, Pi.add_apply,
    TauCeti.Assignment.map_apply, Int.coe_castAddHom, Int.cast_sum, Int.cast_add]

/-- **Double-weighted source-sink min-max theorem (integer weights and integral circular cover).**
When `w_o, w_i : V → ℤ` are nonnegative, an integer circular cover attains the minimum over both
integer and real circular covers and matches the maximum `(w_o, w_i)`-weight of a source-sink pair.
-/
theorem minmax_soSiPair_int_circularCover {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℤ}
    (ho : 0 ≤ w_o) (hi : 0 ≤ w_i) :
    ∃ (Y_o Y_i : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ),
      IsSoSiPair Q Y_o Y_i ∧ IsCircularCover Q w_o w_i z_o z_i ∧
      setWeight w_o Y_o + setWeight w_i Y_i = circularCoverCost z_o z_i ∧
      IsGreatest {v : ℤ | ∃ Y_o' Y_i' : Finset V,
          IsSoSiPair Q Y_o' Y_i' ∧ setWeight w_o Y_o' + setWeight w_i Y_i' = v}
        (setWeight w_o Y_o + setWeight w_i Y_i) ∧
      IsLeast {v : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
          IsCircularCover Q w_o w_i z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
        (circularCoverCost z_o z_i) ∧
      IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
          IsCircularCover Q (fun u ↦ (w_o u : ℝ)) (fun u ↦ (w_i u : ℝ)) z_o' z_i' ∧
            circularCoverCost z_o' z_i' = v}
        ((circularCoverCost (Q := Q) z_o z_i : ℤ) : ℝ) := by
  obtain ⟨zStar, hz_int, hz_real⟩ := exists_int_isOptimalPrimalCirculation hconn hcard ho hi
  obtain ⟨πStar, hy_int, -, -, hval_eq⟩ :=
    exists_int_isOptimalDualSolution_of_isOptimalPrimalCirculation hz_real
  let Y_o := soSiOutOfDual (starCost Q ℤ - TauCeti.potentialDiff πStar)
  let Y_i := soSiInOfDual (starCost Q ℤ - TauCeti.potentialDiff πStar)
  let z_o := (absorbedCoverOfPrimal zStar).1; let z_i := (absorbedCoverOfPrimal zStar).2
  obtain ⟨hsosi, hwt_eq⟩ := isSoSiPair_of_int_isDualSolution hconn hcard hy_int w_o w_i
  have hcov : IsCircularCover Q w_o w_i z_o z_i := isCircularCover_absorbedCoverOfPrimal hz_int.1
  have hwt_real : ((setWeight w_o Y_o + setWeight w_i Y_i : ℤ) : ℝ) =
      starPotentialWeight (fun u ↦ (w_o u : ℝ)) (fun u ↦ (w_i u : ℝ)) (fun p ↦ (πStar p : ℝ)) := by
    rw [hwt_eq]; simp [starPotentialWeight_def]
  have heq : setWeight w_o Y_o + setWeight w_i Y_i = circularCoverCost z_o z_i := by
    apply Int.cast_injective (α := ℝ)
    rw [hwt_real, hval_eq, circularCoverCost_absorbedCoverOfPrimal zStar,
      intCast_assignmentCost_starCost Q zStar]
  have hset_cast : ((setWeight w_o Y_o + setWeight w_i Y_i : ℤ) : ℝ) =
      setWeight (fun u ↦ (w_o u : ℝ)) Y_o + setWeight (fun u ↦ (w_i u : ℝ)) Y_i := by
    simp [setWeight_def]
  refine ⟨Y_o, Y_i, z_o, z_i, hsosi, hcov, heq,
    ⟨⟨Y_o, Y_i, hsosi, rfl⟩, fun _ ⟨Y_o', Y_i', hY', hEq'⟩ ↦
      hEq' ▸ (soSiWeight_le_circularCoverCost hY' hcov).trans_eq heq.symm⟩,
    ⟨⟨z_o, z_i, hcov, rfl⟩, fun _ ⟨z_o', z_i', hz', hEq'⟩ ↦
      hEq' ▸ heq.symm.trans_le (soSiWeight_le_circularCoverCost hsosi hz')⟩,
    ⟨⟨z_o.map (Int.castAddHom ℝ), z_i.map (Int.castAddHom ℝ), hcov.map_intCast,
      circularCoverCost_map_intCast z_o z_i⟩, fun _ ⟨z_o', z_i', hz', hEq'⟩ ↦ ?_⟩⟩
  rw [← hEq', ← heq, hset_cast]; exact soSiWeight_le_circularCoverCost hsosi hz'

/-- **Primal–dual optimizer extraction via `absorbedCoverOfPrimal` (real weights).** -/
theorem optimal_primal_dual_absorbedCover_soSi {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℝ}
    {zStar : TauCeti.Assignment (StarHom Q) ℝ} (hzStar : IsOptimalPrimalCirculation Q w_o w_i zStar)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (hyStar : IsOptimalDualSolution Q w_o w_i (fun p ↦ (πStar p : ℝ))
      (yStar.map (Int.castAddHom ℝ))) :
    let z_o := (absorbedCoverOfPrimal zStar).1; let z_i := (absorbedCoverOfPrimal zStar).2
    let Y_o := soSiOutOfDual yStar; let Y_i := soSiInOfDual yStar
    IsCircularCover Q w_o w_i z_o z_i ∧ IsSoSiPair Q Y_o Y_i ∧
    circularCoverCost z_o z_i = setWeight w_o Y_o + setWeight w_i Y_i ∧
    IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
        IsCircularCover Q w_o w_i z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
      (circularCoverCost z_o z_i) ∧
    IsGreatest {v : ℝ | ∃ Y_o' Y_i' : Finset V,
        IsSoSiPair Q Y_o' Y_i' ∧ setWeight w_o Y_o' + setWeight w_i Y_i' = v}
      (setWeight w_o Y_o + setWeight w_i Y_i) ∧
    ((∀ ⦃p q : StarNode V⦄ (a : StarHom Q p q), zStar a ∈ Set.range (Int.cast : ℤ → ℝ)) →
      ∀ ⦃u v : V⦄ (a : TauCeti.ResidualHom Q u v),
        z_o a ∈ Set.range (Int.cast : ℤ → ℝ) ∧ z_i a ∈ Set.range (Int.cast : ℤ → ℝ)) := by
  obtain ⟨π₀, hy₀_int, -, -, hval₀⟩ :=
    exists_int_isOptimalDualSolution_of_isOptimalPrimalCirculation hzStar
  have hy_int : IsDualSolution Q πStar yStar := isDualSolution_map_intCast_iff.mp hyStar.1
  have hle_du : TauCeti.assignmentCost (starCost Q ℝ) zStar ≤
      starPotentialWeight w_o w_i (fun p ↦ (πStar p : ℝ)) :=
    hval₀ ▸ hyStar.2 _ _ (isDualSolution_map_intCast_iff.mpr hy₀_int)
  have hdu_eq := le_antisymm (starPotentialWeight_le_assignmentCost_starCost hzStar.1 hyStar.1)
    hle_du
  obtain ⟨hsosi, hwt_eq⟩ := isSoSiPair_of_int_isDualSolution hconn hcard hy_int w_o w_i
  have hcov := isCircularCover_absorbedCoverOfPrimal hzStar.1
  have hcost_eq : circularCoverCost (absorbedCoverOfPrimal zStar).1
      (absorbedCoverOfPrimal zStar).2 = setWeight w_o (soSiOutOfDual yStar) +
        setWeight w_i (soSiInOfDual yStar) :=
    (circularCoverCost_absorbedCoverOfPrimal zStar).trans (hdu_eq.symm.trans hwt_eq.symm)
  exact ⟨hcov, hsosi, hcost_eq,
    ⟨⟨_, _, hcov, rfl⟩, fun _ ⟨z_o', z_i', hz', hEq'⟩ ↦
      hEq' ▸ hcost_eq.trans_le (soSiWeight_le_circularCoverCost hsosi hz')⟩,
    ⟨⟨_, _, hsosi, rfl⟩, fun _ ⟨Y_o', Y_i', hY', hEq'⟩ ↦
      hEq' ▸ (soSiWeight_le_circularCoverCost hY' hcov).trans_eq hcost_eq⟩,
    fun hint _ _ a ↦ absorbedCoverOfPrimal_mem_range_intCast hint a⟩

/-- **Primal–dual optimizer extraction via `absorbedCoverOfPrimal` (integer weights).** -/
theorem optimal_int_primal_dual_absorbedCover_soSi {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℤ}
    (ho : 0 ≤ w_o) (hi : 0 ≤ w_i)
    {zStar : TauCeti.Assignment (StarHom Q) ℤ} (hzStar : IsOptimalPrimalCirculation Q w_o w_i zStar)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (hyStar : IsOptimalDualSolution Q w_o w_i πStar yStar) :
    let z_o := (absorbedCoverOfPrimal zStar).1; let z_i := (absorbedCoverOfPrimal zStar).2
    let Y_o := soSiOutOfDual yStar; let Y_i := soSiInOfDual yStar
    IsCircularCover Q w_o w_i z_o z_i ∧ IsSoSiPair Q Y_o Y_i ∧
    circularCoverCost z_o z_i = setWeight w_o Y_o + setWeight w_i Y_i ∧
    IsLeast {v : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
        IsCircularCover Q w_o w_i z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
      (circularCoverCost z_o z_i) ∧
    IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
        IsCircularCover Q (fun u ↦ (w_o u : ℝ)) (fun u ↦ (w_i u : ℝ)) z_o' z_i' ∧
          circularCoverCost z_o' z_i' = v}
      ((circularCoverCost (Q := Q) z_o z_i : ℤ) : ℝ) ∧
    IsGreatest {v : ℤ | ∃ Y_o' Y_i' : Finset V,
        IsSoSiPair Q Y_o' Y_i' ∧ setWeight w_o Y_o' + setWeight w_i Y_i' = v}
      (setWeight w_o Y_o + setWeight w_i Y_i) := by
  obtain ⟨z₀, hz₀_int, hz₀_real⟩ := exists_int_isOptimalPrimalCirculation hconn hcard ho hi
  have hcost_eq_z₀ := le_antisymm (hzStar.2 z₀ hz₀_int.1) (hz₀_int.2 zStar hzStar.1)
  have hzStar_real : IsOptimalPrimalCirculation Q (fun u ↦ (w_o u : ℝ)) (fun u ↦ (w_i u : ℝ))
      (zStar.map (Int.castAddHom ℝ)) := by
    refine ⟨hzStar.1.map_intCast, fun x' hx' ↦ ?_⟩
    rw [← intCast_assignmentCost_starCost Q zStar, hcost_eq_z₀,
      intCast_assignmentCost_starCost Q z₀]
    exact hz₀_real.2 x' hx'
  have hyStar_real := (isOptimalDualSolution_int_iff_real hconn hcard ho hi).mp hyStar
  obtain ⟨-, hsosi, hcost_real, -, -, -⟩ :=
    optimal_primal_dual_absorbedCover_soSi hconn hcard hzStar_real hyStar_real
  have hcov := isCircularCover_absorbedCoverOfPrimal hzStar.1
  have hcost_eq : circularCoverCost (absorbedCoverOfPrimal zStar).1
      (absorbedCoverOfPrimal zStar).2 = setWeight w_o (soSiOutOfDual yStar) +
        setWeight w_i (soSiInOfDual yStar) := by
    apply Int.cast_injective (α := ℝ)
    have hlhs : ((circularCoverCost (absorbedCoverOfPrimal zStar).1
        (absorbedCoverOfPrimal zStar).2 : ℤ) : ℝ) =
        circularCoverCost (absorbedCoverOfPrimal (zStar.map (Int.castAddHom ℝ))).1
          (absorbedCoverOfPrimal (zStar.map (Int.castAddHom ℝ))).2 := by
      rw [circularCoverCost_absorbedCoverOfPrimal, circularCoverCost_absorbedCoverOfPrimal,
        intCast_assignmentCost_starCost]
    rw [hlhs, hcost_real]; simp [setWeight_def]
  have hset_cast : ((setWeight w_o (soSiOutOfDual yStar) +
      setWeight w_i (soSiInOfDual yStar) : ℤ) : ℝ) =
      setWeight (fun u ↦ (w_o u : ℝ)) (soSiOutOfDual yStar) +
        setWeight (fun u ↦ (w_i u : ℝ)) (soSiInOfDual yStar) := by simp [setWeight_def]
  refine ⟨hcov, hsosi, hcost_eq,
    ⟨⟨_, _, hcov, rfl⟩, fun _ ⟨z_o', z_i', hz', hEq'⟩ ↦
      hEq' ▸ hcost_eq.trans_le (soSiWeight_le_circularCoverCost hsosi hz')⟩,
    ⟨⟨_, _, hcov.map_intCast, circularCoverCost_map_intCast _ _⟩, fun _ ⟨z_o', z_i', hz', hEq'⟩ ↦
      by rw [← hEq', hcost_eq, hset_cast]; exact soSiWeight_le_circularCoverCost hsosi hz'⟩,
    ⟨⟨_, _, hsosi, rfl⟩, fun _ ⟨Y_o', Y_i', hY', hEq'⟩ ↦
      hEq' ▸ (soSiWeight_le_circularCoverCost hY' hcov).trans_eq hcost_eq⟩⟩

/-- **Primal–dual optimizer extraction via `rawCoverOfPrimal` when middle-layer flow vanishes.** -/
theorem optimal_primal_dual_rawCover_soSi {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℝ}
    {zStar : TauCeti.Assignment (StarHom Q) ℝ} (hzStar : IsOptimalPrimalCirculation Q w_o w_i zStar)
    (hmid : ∀ ⦃u v : V⦄ (a : TauCeti.ResidualHom Q u v), zStar (.midArc a) = 0)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (hyStar : IsOptimalDualSolution Q w_o w_i (fun p ↦ (πStar p : ℝ))
      (yStar.map (Int.castAddHom ℝ))) :
    let z_o := (rawCoverOfPrimal zStar).1; let z_i := (rawCoverOfPrimal zStar).2
    let Y_o := soSiOutOfDual yStar; let Y_i := soSiInOfDual yStar
    IsCircularCover Q w_o w_i z_o z_i ∧ IsSoSiPair Q Y_o Y_i ∧
    circularCoverCost z_o z_i = setWeight w_o Y_o + setWeight w_i Y_i ∧
    IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
        IsCircularCover Q w_o w_i z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
      (circularCoverCost z_o z_i) ∧
    IsGreatest {v : ℝ | ∃ Y_o' Y_i' : Finset V,
        IsSoSiPair Q Y_o' Y_i' ∧ setWeight w_o Y_o' + setWeight w_i Y_i' = v}
      (setWeight w_o Y_o + setWeight w_i Y_i) := by
  have hraw := rawCoverOfPrimal_eq_absorbedCoverOfPrimal_of_midArc_eq_zero hmid
  obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
    optimal_primal_dual_absorbedCover_soSi hconn hcard hzStar hyStar
  dsimp only; rw [congrArg Prod.fst hraw, congrArg Prod.snd hraw]; exact ⟨h1, h2, h3, h4, h5⟩

/-- Integer-weight counterpart of `optimal_primal_dual_rawCover_soSi` when middle-layer flow is `0`.
-/
theorem optimal_int_primal_dual_rawCover_soSi {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w_o w_i : V → ℤ}
    (ho : 0 ≤ w_o) (hi : 0 ≤ w_i)
    {zStar : TauCeti.Assignment (StarHom Q) ℤ} (hzStar : IsOptimalPrimalCirculation Q w_o w_i zStar)
    (hmid : ∀ ⦃u v : V⦄ (a : TauCeti.ResidualHom Q u v), zStar (.midArc a) = 0)
    {πStar : StarNode V → ℤ} {yStar : TauCeti.Assignment (StarHom Q) ℤ}
    (hyStar : IsOptimalDualSolution Q w_o w_i πStar yStar) :
    let z_o := (rawCoverOfPrimal zStar).1; let z_i := (rawCoverOfPrimal zStar).2
    let Y_o := soSiOutOfDual yStar; let Y_i := soSiInOfDual yStar
    IsCircularCover Q w_o w_i z_o z_i ∧ IsSoSiPair Q Y_o Y_i ∧
    circularCoverCost z_o z_i = setWeight w_o Y_o + setWeight w_i Y_i ∧
    IsLeast {v : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
        IsCircularCover Q w_o w_i z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
      (circularCoverCost z_o z_i) ∧
    IsGreatest {v : ℤ | ∃ Y_o' Y_i' : Finset V,
        IsSoSiPair Q Y_o' Y_i' ∧ setWeight w_o Y_o' + setWeight w_i Y_i' = v}
      (setWeight w_o Y_o + setWeight w_i Y_i) := by
  have hraw := rawCoverOfPrimal_eq_absorbedCoverOfPrimal_of_midArc_eq_zero hmid
  obtain ⟨h1, h2, h3, h4, -, h6⟩ :=
    optimal_int_primal_dual_absorbedCover_soSi hconn hcard ho hi hzStar hyStar
  dsimp only; rw [congrArg Prod.fst hraw, congrArg Prod.snd hraw]; exact ⟨h1, h2, h3, h4, h6⟩
end MinMaxFormula

/-! ### 3. Section 5.4 Consequences: Sink-Stable Sets, Resonant Sets, and Subset Covers -/

section Consequences
/-- Finite family of one-way circuits (allowing repeated copies) of $\overleftrightarrow{D}$. -/
abbrev DiCircuitFamily {V : Type*} (Q : V → V → Type*) : Type _ :=
  List (Σ v : V, {γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v //
    IsDiCircuitWalk (TauCeti.ResidualHom Q) γ})

/-- The $A$-value $|K \cap A|$ of a closed walk in $\overleftrightarrow{D}$. -/
def diCircuitAValue {V : Type*} (Q : V → V → Type*) {v : V}
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v) : ℕ := TauCeti.walkCost (arcCost Q ℕ) γ
theorem diCircuitAValue_def {V : Type*} (Q : V → V → Type*) {v : V}
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v) :
    diCircuitAValue Q γ = TauCeti.walkCost (arcCost Q ℕ) γ := rfl
/-- Equivalent filter-length expression for `diCircuitAValue` counting `.inl` steps in `γ.arrows`.
-/
theorem diCircuitAValue_eq_filter_length {V : Type*} (Q : V → V → Type*) {v : V}
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v) :
    diCircuitAValue Q γ =
      (γ.arrows.filter fun a ↦ match a.2.2 with | .inl _ => true | .inr _ => false).length := by
  rw [diCircuitAValue_def, TauCeti.walkCost_def]
  induction γ.arrows with
  | nil => rfl
  | cons a _ ih => rcases a with ⟨_, _, _ | _⟩ <;> simp [ih, Nat.add_comm]
/-- Integer cast of `diCircuitAValue` equals `walkCost (arcCost Q ℤ)`. -/
theorem intCast_diCircuitAValue {V : Type*} (Q : V → V → Type*) {v : V}
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v) :
    (diCircuitAValue Q γ : ℤ) = TauCeti.walkCost (arcCost Q ℤ) γ := by
  rw [diCircuitAValue_def, TauCeti.walkCost_def, TauCeti.walkCost_def, Nat.cast_list_sum,
    List.map_map]
  exact congrArg List.sum (List.map_congr_left fun ⟨_, _, a⟩ _ ↦ by rcases a with _ | _ <;> rfl)

/-- Sum of $A$-values across all circuits in `fam : DiCircuitFamily Q`. -/
def circuitFamilyAValueSum {V : Type*} (Q : V → V → Type*) (fam : DiCircuitFamily Q) : ℕ :=
  (fam.map fun c ↦ diCircuitAValue Q c.2.1).sum
theorem circuitFamilyAValueSum_def {V : Type*} (Q : V → V → Type*) (fam : DiCircuitFamily Q) :
    circuitFamilyAValueSum Q fam = (fam.map fun c ↦ diCircuitAValue Q c.2.1).sum := rfl
@[simp, grind =] theorem circuitFamilyAValueSum_nil {V : Type*} (Q : V → V → Type*) :
    circuitFamilyAValueSum Q [] = 0 := rfl
@[simp, grind =] theorem circuitFamilyAValueSum_cons {V : Type*} (Q : V → V → Type*)
    (c : Σ v : V, {γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v //
      IsDiCircuitWalk (TauCeti.ResidualHom Q) γ}) (fam : DiCircuitFamily Q) :
    circuitFamilyAValueSum Q (c :: fam) = diCircuitAValue Q c.2.1 + circuitFamilyAValueSum Q fam :=
  rfl
/-- Additivity of `circuitFamilyAValueSum` under family concatenation. -/
@[simp, grind =] theorem circuitFamilyAValueSum_append {V : Type*} (Q : V → V → Type*)
    (fam₁ fam₂ : DiCircuitFamily Q) :
    circuitFamilyAValueSum Q (fam₁ ++ fam₂) =
      circuitFamilyAValueSum Q fam₁ + circuitFamilyAValueSum Q fam₂ := by
  simp [circuitFamilyAValueSum_def]

/-- On any one-way circuit `γ`, membership in `γ.vertices` agrees with `γ.vertices.tail`. -/
theorem mem_vertices_iff_mem_tail_of_isDiCircuitWalk {V : Type*} {R : V → V → Type*} {v u : V}
    {γ : TauCeti.ArrowWalk R v v} (hγ : IsDiCircuitWalk R γ) :
    u ∈ γ.vertices ↔ u ∈ γ.vertices.tail := by
  obtain ⟨hlen, _⟩ := (TauCeti.ArrowWalk.isCycle_def _).mp hγ
  cases γ with
  | nil => simp at hlen
  | @cons x _ p e =>
    change u ∈ (TauCeti.ArrowWalk.cons p e).vertices ↔
      u ∈ (TauCeti.ArrowWalk.cons p e).vertices.tail
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.tail_cons, List.mem_cons]
    refine ⟨fun h ↦ h.elim (fun huv ↦ ?_) id, Or.inr⟩
    subst huv; rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton]
    exact List.mem_append_right _ (List.mem_singleton_self _)

/-- A family `fam` of one-way circuits of $\overleftrightarrow{D}$ *covers* `w : V → ℕ` if every
node `u` belongs to at least `w u` circuits in `fam`. -/
def IsDiCircuitFamilyCover {V : Type*} [DecidableEq V] (Q : V → V → Type*) (w : V → ℕ)
    (fam : DiCircuitFamily Q) : Prop :=
  ∀ u : V, w u ≤ (fam.filter fun c ↦ u ∈ c.2.1.vertices.tail).length
theorem isDiCircuitFamilyCover_def {V : Type*} [DecidableEq V] (Q : V → V → Type*) (w : V → ℕ)
    (fam : DiCircuitFamily Q) :
    IsDiCircuitFamilyCover Q w fam =
      ∀ u : V, w u ≤ (fam.filter fun c ↦ u ∈ c.2.1.vertices.tail).length := rfl
@[simp, grind =] theorem isDiCircuitFamilyCover_iff {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} {w : V → ℕ} {fam : DiCircuitFamily Q} :
    IsDiCircuitFamilyCover Q w fam ↔
      ∀ u : V, w u ≤ (fam.filter fun c ↦ u ∈ c.2.1.vertices.tail).length := Iff.rfl
/-- Characterization of `IsDiCircuitFamilyCover` using `c.2.1.vertices` directly. -/
theorem isDiCircuitFamilyCover_iff_mem_vertices {V : Type*} [DecidableEq V] (Q : V → V → Type*)
    {w : V → ℕ} {fam : DiCircuitFamily Q} :
    IsDiCircuitFamilyCover Q w fam ↔
      ∀ u : V, w u ≤ (fam.filter fun c ↦ u ∈ c.2.1.vertices).length := by
  refine forall_congr' fun u ↦ ?_
  have hfilt : (fam.filter fun c ↦ decide (u ∈ c.2.1.vertices.tail)) =
      (fam.filter fun c ↦ decide (u ∈ c.2.1.vertices)) :=
    List.filter_congr fun c _ ↦
      decide_eq_decide.mpr (mem_vertices_iff_mem_tail_of_isDiCircuitWalk c.2.2).symm
  rw [hfilt]

/-- Integer-weight counterpart of `IsDiCircuitFamilyCover` for node weightings `w : V → ℤ`. -/
def IsIntDiCircuitFamilyCover {V : Type*} [DecidableEq V] (Q : V → V → Type*) (w : V → ℤ)
    (fam : DiCircuitFamily Q) : Prop :=
  ∀ u : V, w u ≤ ((fam.filter fun c ↦ u ∈ c.2.1.vertices.tail).length : ℤ)
theorem isIntDiCircuitFamilyCover_def {V : Type*} [DecidableEq V] (Q : V → V → Type*) (w : V → ℤ)
    (fam : DiCircuitFamily Q) :
    IsIntDiCircuitFamilyCover Q w fam =
      ∀ u : V, w u ≤ ((fam.filter fun c ↦ u ∈ c.2.1.vertices.tail).length : ℤ) := rfl
@[simp, grind =] theorem isIntDiCircuitFamilyCover_iff {V : Type*} [DecidableEq V]
    {Q : V → V → Type*} {w : V → ℤ} {fam : DiCircuitFamily Q} :
    IsIntDiCircuitFamilyCover Q w fam ↔
      ∀ u : V, w u ≤ ((fam.filter fun c ↦ u ∈ c.2.1.vertices.tail).length : ℤ) := Iff.rfl
/-- For `0 ≤ w`, `IsIntDiCircuitFamilyCover` agrees with `IsDiCircuitFamilyCover` via `.toNat`. -/
theorem isIntDiCircuitFamilyCover_iff_toNat {V : Type*} [DecidableEq V] (Q : V → V → Type*)
    {w : V → ℤ} (hw : 0 ≤ w) {fam : DiCircuitFamily Q} :
    IsIntDiCircuitFamilyCover Q w fam ↔ IsDiCircuitFamilyCover Q (fun u ↦ (w u).toNat) fam :=
  forall_congr' fun u ↦ by dsimp only; have := hw u; omega

/-- Two-element residual closed walk $u \xrightarrow{e} v \xrightarrow{\overleftarrow{e}} u$. -/
def twoArcDiCircuit {V : Type*} {Q : V → V → Type*} {u v : V} (e : Q u v) :
    TauCeti.ArrowWalk (TauCeti.ResidualHom Q) u u :=
  ((TauCeti.ArrowWalk.nil u).cons (.inl e)).cons (.inr e)
private lemma isDiCircuitWalk_twoArc_of_ne {V : Type*} {Q : V → V → Type*} {u v : V}
    (hne : u ≠ v) (e : Q u v) :
    IsDiCircuitWalk (TauCeti.ResidualHom Q) (twoArcDiCircuit e) ∧
      diCircuitAValue Q (twoArcDiCircuit e) = 1 ∧
      u ∈ (twoArcDiCircuit e).vertices.tail ∧ v ∈ (twoArcDiCircuit e).vertices.tail := by
  have htail : (twoArcDiCircuit e).vertices.tail = [v, u] := by
    rw [← TauCeti.ArrowWalk.map_target_arrows]; simp [twoArcDiCircuit]
  have hlen : 0 < (twoArcDiCircuit e).length := by simp [twoArcDiCircuit]
  exact ⟨(TauCeti.ArrowWalk.isCycle_def _).mpr ⟨hlen, by rw [htail]; simp [hne.symm]⟩,
    rfl, by rw [htail]; simp, by rw [htail]; simp⟩
/-- In a loopless digraph `Q`, $\{e, \overleftarrow{e}\}$ is a two-element one-way circuit of
$\overleftrightarrow{D}$ of $A$-value $1$ containing both endpoints of `e`. -/
theorem isDiCircuitWalk_twoArc {V : Type*} {Q : V → V → Type*} (hloop : IsLoopless Q)
    {u v : V} (e : Q u v) :
    IsDiCircuitWalk (TauCeti.ResidualHom Q) (twoArcDiCircuit e) ∧
      diCircuitAValue Q (twoArcDiCircuit e) = 1 ∧
      u ∈ (twoArcDiCircuit e).vertices.tail ∧ v ∈ (twoArcDiCircuit e).vertices.tail :=
  isDiCircuitWalk_twoArc_of_ne (ne_of_arc hloop e) e

/-- Every `w : V → ℕ` on a weakly connected digraph with `≥ 2` nodes admits a di-circuit cover. -/
theorem exists_isDiCircuitFamilyCover {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) (w : V → ℕ) :
    ∃ fam : DiCircuitFamily Q, IsDiCircuitFamilyCover Q w fam := by
  have hex_cyc : ∀ u : V, ∃ c : (Σ v : V, {γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v //
      IsDiCircuitWalk (TauCeti.ResidualHom Q) γ}), u ∈ c.2.1.vertices.tail := fun u ↦ by
    have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨z, huz⟩ := exists_ne u; obtain ⟨p⟩ := hconn.preconnected u z
    cases p with
    | nil => exact absurd rfl huz
    | @cons _ v _ hadj _ =>
      rcases hadj.2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · obtain ⟨hc, -, hu, -⟩ := isDiCircuitWalk_twoArc_of_ne hadj.1 e
        exact ⟨⟨u, ⟨twoArcDiCircuit e, hc⟩⟩, hu⟩
      · obtain ⟨hc, -, -, hu⟩ := isDiCircuitWalk_twoArc_of_ne hadj.1.symm e
        exact ⟨⟨v, ⟨twoArcDiCircuit e, hc⟩⟩, hu⟩
  choose cycOf hcycOf using hex_cyc
  refine ⟨univ.toList.flatMap fun v ↦ List.replicate (w v) (cycOf v), fun u ↦ ?_⟩
  have hsub : List.replicate (w u) (cycOf u) =
      (List.replicate (w u) (cycOf u)).filter (fun c ↦ decide (u ∈ c.2.1.vertices.tail)) :=
    (List.filter_eq_self.mpr fun c hc ↦
      decide_eq_true ((List.eq_of_mem_replicate hc) ▸ hcycOf u)).symm
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (mem_toList.mpr (mem_univ u))
  rw [hl, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
    List.length_append, List.length_append, ← hsub, List.length_replicate]; omega
/-- Every `w : V → ℤ` on a weakly connected digraph with `≥ 2` nodes admits a di-circuit cover. -/
theorem exists_isIntDiCircuitFamilyCover {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) (w : V → ℤ) :
    ∃ fam : DiCircuitFamily Q, IsIntDiCircuitFamilyCover Q w fam := by
  obtain ⟨fam, hfam⟩ := exists_isDiCircuitFamilyCover hconn hcard (fun u ↦ (w u).toNat)
  exact ⟨fam, fun u ↦ by have hu := hfam u; dsimp only at hu; omega⟩

private noncomputable def circulationOfDiCircuitFamily {V : Type*} {Q : V → V → Type*}
    (fam : DiCircuitFamily Q) : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ :=
  (fam.map fun c ↦ TauCeti.walkAssignment c.2.1 (1 : ℤ)).sum
private lemma inWeightNode_walkAssignment_eq {V : Type*} [Fintype V] [DecidableEq V]
    {R : V → V → Type*} [∀ u v, Fintype (R u v)] {v : V}
    {γ : TauCeti.ArrowWalk R v v} (hγ : IsDiCircuitWalk R γ) (u : V) :
    inWeightNode (TauCeti.walkAssignment γ (1 : ℤ)) u =
      if u ∈ γ.vertices.tail then 1 else 0 := by
  have harr : inWeightNode (TauCeti.walkAssignment γ (1 : ℤ)) u =
      TauCeti.arrowSum (TauCeti.walkAssignment γ (1 : ℤ)) univ {u} := by
    simp [inWeightNode_def, TauCeti.arrowSum_def]
  rw [harr, TauCeti.arrowSum_walkAssignment_univ_singleton]
  have hnd := ((TauCeti.ArrowWalk.isCycle_def _).mp hγ).2
  by_cases hu : u ∈ γ.vertices.tail
  · rw [List.count_eq_one_of_mem hnd hu]; simp [hu]
  · rw [List.count_eq_zero_of_not_mem hu]; simp [hu]
private lemma circulationOfDiCircuitFamily_spec {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] (fam : DiCircuitFamily Q) :
    0 ≤ circulationOfDiCircuitFamily fam ∧
    TauCeti.IsCirculation (circulationOfDiCircuitFamily fam) ∧
    (∀ u : V, inWeightNode (circulationOfDiCircuitFamily fam) u =
      ((fam.filter fun c ↦ u ∈ c.2.1.vertices.tail).length : ℤ)) ∧
    TauCeti.assignmentCost (arcCost Q ℤ) (circulationOfDiCircuitFamily fam) =
      (circuitFamilyAValueSum Q fam : ℤ) := by
  induction fam with
  | nil =>
    refine ⟨le_rfl, TauCeti.isCirculation_zero, fun _ ↦ ?_, ?_⟩
    · simp [circulationOfDiCircuitFamily, inWeightNode_def]
    · simp [circulationOfDiCircuitFamily]
  | cons c fam ih =>
    obtain ⟨h0, hcirc, hin, hcost⟩ := ih
    refine ⟨add_nonneg (TauCeti.walkAssignment_nonneg c.2.1 zero_le_one) h0,
      (TauCeti.isCirculation_walkAssignment c.2.1 (1 : ℤ)).add hcirc, fun u ↦ ?_, ?_⟩
    · change inWeightNode (TauCeti.walkAssignment c.2.1 1 + circulationOfDiCircuitFamily fam) u = _
      have hadd : inWeightNode
          (TauCeti.walkAssignment c.2.1 1 + circulationOfDiCircuitFamily fam) u =
          inWeightNode (TauCeti.walkAssignment c.2.1 1) u +
            inWeightNode (circulationOfDiCircuitFamily fam) u := by
        simp [inWeightNode_def, sum_add_distrib]
      rw [hadd, inWeightNode_walkAssignment_eq c.2.2 u, hin u, List.filter_cons]
      by_cases hu : u ∈ c.2.1.vertices.tail <;> simp [hu, add_comm]
    · change TauCeti.assignmentCost (arcCost Q ℤ)
          (TauCeti.walkAssignment c.2.1 1 + circulationOfDiCircuitFamily fam) = _
      rw [TauCeti.assignmentCost_add_right, TauCeti.assignmentCost_walkAssignment, one_smul,
        ← intCast_diCircuitAValue Q c.2.1, hcost, circuitFamilyAValueSum_cons, Nat.cast_add]
private lemma exists_diCircuitFamily_of_weightedCycles {V : Type*} {Q : V → V → Type*}
    (cs : List (TauCeti.WeightedClosedWalk (TauCeti.ResidualHom Q) ℤ))
    (hcyc : ∀ c ∈ cs, c.walk.IsCycle) (hw : ∀ c ∈ cs, 0 < c.weight) :
    ∃ fam : DiCircuitFamily Q,
      circulationOfDiCircuitFamily fam =
        (cs.map TauCeti.WeightedClosedWalk.assignment).sum := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons c cs ih =>
    obtain ⟨fam_tail, htail⟩ := ih (fun d hd ↦ hcyc d (List.mem_cons_of_mem c hd))
      (fun d hd ↦ hw d (List.mem_cons_of_mem c hd))
    let hc0 : IsDiCircuitWalk (TauCeti.ResidualHom Q) c.walk := hcyc c List.mem_cons_self
    let k : ℕ := c.weight.toNat
    have hk_eq : (k : ℤ) = c.weight := Int.toNat_of_nonneg (hw c List.mem_cons_self).le
    let rep : DiCircuitFamily Q := List.replicate k ⟨c.base, ⟨c.walk, hc0⟩⟩
    have hrep : circulationOfDiCircuitFamily rep = c.assignment := by
      classical
      rw [circulationOfDiCircuitFamily, List.map_replicate, List.sum_replicate,
        TauCeti.WeightedClosedWalk.assignment_def, ← hk_eq]
      funext x y a; simp [TauCeti.walkAssignment_apply, mul_comm]
    refine ⟨rep ++ fam_tail, ?_⟩
    rw [circulationOfDiCircuitFamily, List.map_append, List.sum_append,
      ← circulationOfDiCircuitFamily, ← circulationOfDiCircuitFamily, hrep, htail, List.map_cons,
      List.sum_cons]

/-- **Weighted sink-stable min-max theorem (`w : V → ℕ`).** -/
theorem minmax_sinkStable_diCircuitFamily {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) (w : V → ℕ) :
    ∃ (Y : Finset V) (fam : DiCircuitFamily Q),
      IsSinkStable Q Y ∧ IsDiCircuitFamilyCover Q w fam ∧
      setWeight w Y = circuitFamilyAValueSum Q fam ∧
      IsGreatest {k : ℕ | ∃ Y' : Finset V, IsSinkStable Q Y' ∧ setWeight w Y' = k}
        (setWeight w Y) ∧
      IsLeast {k : ℕ | ∃ fam' : DiCircuitFamily Q,
          IsDiCircuitFamilyCover Q w fam' ∧ circuitFamilyAValueSum Q fam' = k}
        (circuitFamilyAValueSum Q fam) := by
  let wZ : V → ℤ := fun u ↦ (w u : ℤ)
  have hwZ : 0 ≤ wZ := fun u ↦ Nat.cast_nonneg (w u)
  obtain ⟨Y_o, Y_i, z_o, z_i, hsosi, hcov, heq, hgreat_sosi, hleast_cov, -⟩ :=
    minmax_soSiPair_int_circularCover (Q := Q) hconn hcard (le_rfl : (0 : V → ℤ) ≤ 0) hwZ
  have hYi_sink : IsSinkStable Q Y_i := let ⟨_, σ, hσ, _, hsink⟩ := hsosi; ⟨σ, hσ, hsink⟩
  have hwt_Yi : ((setWeight w Y_i : ℕ) : ℤ) = setWeight (0 : V → ℤ) Y_o + setWeight wZ Y_i := by
    simp [setWeight_def, wZ]
  let z : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ := z_o + z_i
  obtain ⟨D⟩ := TauCeti.nonempty_pathCycleDecomposition (add_nonneg hcov.1 hcov.2.1 : 0 ≤ z)
  have hz_sum : (D.cycles.map TauCeti.WeightedClosedWalk.assignment).sum = z := by
    have h := D.sum_paths_add_sum_cycles
    rwa [D.paths_eq_nil hcov.2.2.2.2, List.map_nil, List.sum_nil, zero_add] at h
  obtain ⟨fam, hfam_circ⟩ :=
    exists_diCircuitFamily_of_weightedCycles D.cycles D.isCycle_walk D.weight_pos_of_mem_cycles
  obtain ⟨-, -, hfam_in, hfam_cost⟩ := circulationOfDiCircuitFamily_spec fam
  have hfam_eq_z : circulationOfDiCircuitFamily fam = z := hfam_circ.trans hz_sum
  have hfam_cov : IsDiCircuitFamilyCover Q w fam := fun u ↦ by
    have hin_z : inWeightNode z_i u ≤ inWeightNode z u := by
      have hadd : inWeightNode z u = inWeightNode z_o u + inWeightNode z_i u := by
        simp [z, inWeightNode_def, sum_add_distrib]
      have hzo_in : 0 ≤ inWeightNode z_o u :=
        sum_nonneg fun x _ ↦ sum_nonneg fun a _ ↦ hcov.1 x u a
      linarith
    exact Nat.cast_le.mp ((hcov.2.2.2.1 u).trans (hin_z.trans_eq (hfam_eq_z ▸ hfam_in u)))
  have hcost_fam : (circuitFamilyAValueSum Q fam : ℤ) = circularCoverCost z_o z_i := by
    rw [← hfam_cost, hfam_eq_z]; rfl
  have heq_nat : setWeight w Y_i = circuitFamilyAValueSum Q fam :=
    Nat.cast_injective (R := ℤ) (hwt_Yi.trans (heq.trans hcost_fam.symm))
  refine ⟨Y_i, fam, hYi_sink, hfam_cov, heq_nat,
    ⟨⟨Y_i, hYi_sink, rfl⟩, fun _ ⟨Y', ⟨σ', hσ', hsink'⟩, hEq'⟩ ↦ ?_⟩,
    ⟨⟨fam, hfam_cov, rfl⟩, fun _ ⟨fam', hfam', hEq'⟩ ↦ ?_⟩⟩
  · subst hEq'; apply Nat.cast_le (α := ℤ).mp; rw [hwt_Yi]
    have hsosi' : IsSoSiPair Q ∅ Y' := ⟨Finset.disjoint_empty_left Y', σ', hσ', by simp, hsink'⟩
    have hval' : ((setWeight w Y' : ℕ) : ℤ) = setWeight (0 : V → ℤ) ∅ + setWeight wZ Y' := by
      simp [setWeight_def, wZ]
    exact hval'.trans_le (hgreat_sosi.2 ⟨∅, Y', hsosi', rfl⟩)
  · subst hEq'; apply Nat.cast_le (α := ℤ).mp; rw [hcost_fam]
    obtain ⟨hf0', hfc', hfin', hfcost'⟩ := circulationOfDiCircuitFamily_spec fam'
    have hcov' : IsCircularCover Q (0 : V → ℤ) wZ 0 (circulationOfDiCircuitFamily fam') :=
      ⟨le_rfl, hf0', fun _ ↦ by simp [outWeightNode_def],
        fun u ↦ (Nat.cast_le.mpr (hfam' u)).trans_eq (hfin' u).symm,
        by simpa only [zero_add] using hfc'⟩
    have hc' : circularCoverCost 0 (circulationOfDiCircuitFamily fam') =
        (circuitFamilyAValueSum Q fam' : ℤ) := by
      simpa only [circularCoverCost_def, zero_add] using hfcost'
    exact hleast_cov.2 ⟨0, circulationOfDiCircuitFamily fam', hcov', hc'⟩

/-- **Weighted sink-stable min-max theorem (`w : V → ℤ`, `0 ≤ w`).** -/
theorem minmax_sinkStable_int_diCircuitFamily {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w : V → ℤ} (hw : 0 ≤ w) :
    ∃ (Y : Finset V) (fam : DiCircuitFamily Q),
      IsSinkStable Q Y ∧ IsIntDiCircuitFamilyCover Q w fam ∧
      setWeight w Y = (circuitFamilyAValueSum Q fam : ℤ) ∧
      IsGreatest {k : ℤ | ∃ Y' : Finset V, IsSinkStable Q Y' ∧ setWeight w Y' = k}
        (setWeight w Y) ∧
      IsLeast {k : ℤ | ∃ fam' : DiCircuitFamily Q,
          IsIntDiCircuitFamilyCover Q w fam' ∧ (circuitFamilyAValueSum Q fam' : ℤ) = k}
        (circuitFamilyAValueSum Q fam : ℤ) := by
  let wN : V → ℕ := fun u ↦ (w u).toNat
  have hw_eq : ∀ S : Finset V, setWeight w S = ((setWeight wN S : ℕ) : ℤ) := fun S ↦ by
    rw [setWeight_def, setWeight_def, Nat.cast_sum]
    exact sum_congr rfl fun u _ ↦ (Int.toNat_of_nonneg (hw u)).symm
  obtain ⟨Y, fam, hY, hfam, heq, hgreat, hleast⟩ :=
    minmax_sinkStable_diCircuitFamily hconn hcard wN
  refine ⟨Y, fam, hY, (isIntDiCircuitFamilyCover_iff_toNat Q hw).mpr hfam,
    (hw_eq Y).trans (congrArg Nat.cast heq),
    ⟨⟨Y, hY, rfl⟩, fun _ ⟨Y', hY', hEq'⟩ ↦ ?_⟩,
    ⟨⟨fam, (isIntDiCircuitFamilyCover_iff_toNat Q hw).mpr hfam, rfl⟩,
      fun _ ⟨fam', hfam', hEq'⟩ ↦ ?_⟩⟩
  · rw [← hEq', hw_eq Y', hw_eq Y]; exact Nat.cast_le.mpr (hgreat.2 ⟨Y', hY', rfl⟩)
  · rw [← hEq']
    exact Nat.cast_le.mpr
      (hleast.2 ⟨fam', (isIntDiCircuitFamilyCover_iff_toNat Q hw).mp hfam', rfl⟩)

private lemma resonant_setWeight_set_eq_soSi {V K : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] [AddCommMonoid K]
    (w : V → K) :
    {v : K | ∃ Y : Finset V, IsResonant Q Y ∧ setWeight w Y = v} =
      {v : K | ∃ Y_o Y_i : Finset V, IsSoSiPair Q Y_o Y_i ∧
        setWeight w Y_o + setWeight w Y_i = v} := by
  ext v; refine ⟨fun ⟨Y, ⟨Y_o, Y_i, hU, hsosi⟩, hv⟩ ↦ ?_, fun ⟨Y_o, Y_i, hsosi, hv⟩ ↦ ?_⟩
  · subst hU; exact ⟨Y_o, Y_i, hsosi, (setWeight_union_disjoint w hsosi.1).symm.trans hv⟩
  · exact ⟨Y_o ∪ Y_i, ⟨Y_o, Y_i, rfl, hsosi⟩, (setWeight_union_disjoint w hsosi.1).trans hv⟩

/-- **Weighted resonant min-max theorem (real weights).** -/
theorem minmax_resonant_circularCover {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (hconn : IsWeaklyConnected Q)
    (hcard : 2 ≤ Fintype.card V) {w : V → ℝ} (hw : 0 ≤ w) :
    ∃ (Y : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ),
      IsResonant Q Y ∧ IsCircularCover Q w w z_o z_i ∧
      setWeight w Y = circularCoverCost z_o z_i ∧
      IsGreatest {v : ℝ | ∃ Y' : Finset V, IsResonant Q Y' ∧ setWeight w Y' = v} (setWeight w Y) ∧
      IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
          IsCircularCover Q w w z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
        (circularCoverCost z_o z_i) := by
  obtain ⟨Y_o, Y_i, z_o, z_i, hsosi, hcov, heq, hgreat, hleast⟩ :=
    minmax_soSiPair_circularCover hconn hcard hw hw
  have hwt := setWeight_union_disjoint w hsosi.1
  rw [← resonant_setWeight_set_eq_soSi Q w, ← hwt] at hgreat
  exact ⟨Y_o ∪ Y_i, z_o, z_i, ⟨Y_o, Y_i, rfl, hsosi⟩, hcov, hwt.trans heq, hgreat, hleast⟩
/-- Supremum–infimum formulation of the resonant min-max theorem over `ℝ`. -/
theorem sSup_resonant_eq_sInf_circularCover {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w : V → ℝ} (hw : 0 ≤ w) :
    sSup {v : ℝ | ∃ Y' : Finset V, IsResonant Q Y' ∧ setWeight w Y' = v} =
      sInf {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
        IsCircularCover Q w w z_o' z_i' ∧ circularCoverCost z_o' z_i' = v} := by
  rw [resonant_setWeight_set_eq_soSi Q w]
  exact sSup_soSiPair_eq_sInf_circularCover hconn hcard hw hw

/-- **Weighted resonant min-max theorem (integer weights and integral circular cover).** -/
theorem minmax_resonant_int_circularCover {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) {w : V → ℤ} (hw : 0 ≤ w) :
    ∃ (Y : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ),
      IsResonant Q Y ∧ IsCircularCover Q w w z_o z_i ∧
      setWeight w Y = circularCoverCost z_o z_i ∧
      IsGreatest {v : ℤ | ∃ Y' : Finset V, IsResonant Q Y' ∧ setWeight w Y' = v} (setWeight w Y) ∧
      IsLeast {v : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
          IsCircularCover Q w w z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
        (circularCoverCost z_o z_i) ∧
      IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℝ,
          IsCircularCover Q (fun u ↦ (w u : ℝ)) (fun u ↦ (w u : ℝ)) z_o' z_i' ∧
            circularCoverCost z_o' z_i' = v}
        ((circularCoverCost (Q := Q) z_o z_i : ℤ) : ℝ) := by
  obtain ⟨Y_o, Y_i, z_o, z_i, hsosi, hcov, heq, hgreat, hleast, hleast_real⟩ :=
    minmax_soSiPair_int_circularCover hconn hcard hw hw
  have hwt := setWeight_union_disjoint w hsosi.1
  rw [← resonant_setWeight_set_eq_soSi Q w, ← hwt] at hgreat
  exact ⟨Y_o ∪ Y_i, z_o, z_i, ⟨Y_o, Y_i, rfl, hsosi⟩, hcov, hwt.trans heq, hgreat, hleast,
    hleast_real⟩

/-- Integer out-cover predicate $\delta_{z_{\mathrm{o}}}(u) \ge 1$ for $u \in U$. -/
def IsSetOutCover {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (U : Finset V) (z_o : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) : Prop :=
  0 ≤ z_o ∧ ∀ u ∈ U, 1 ≤ outWeightNode z_o u
theorem isSetOutCover_def {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (U : Finset V) (z_o : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) :
    IsSetOutCover Q U z_o = (0 ≤ z_o ∧ ∀ u ∈ U, 1 ≤ outWeightNode z_o u) := rfl
@[simp, grind =] theorem isSetOutCover_iff {V : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {U : Finset V}
    {z_o : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ} :
    IsSetOutCover Q U z_o ↔ 0 ≤ z_o ∧ ∀ u ∈ U, 1 ≤ outWeightNode z_o u := Iff.rfl

/-- Integer in-cover predicate $\varrho_{z_{\mathrm{i}}}(u) \ge 1$ for $u \in U$. -/
def IsSetInCover {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (U : Finset V) (z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) : Prop :=
  0 ≤ z_i ∧ ∀ u ∈ U, 1 ≤ inWeightNode z_i u
theorem isSetInCover_def {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (U : Finset V) (z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) :
    IsSetInCover Q U z_i = (0 ≤ z_i ∧ ∀ u ∈ U, 1 ≤ inWeightNode z_i u) := rfl
@[simp, grind =] theorem isSetInCover_iff {V : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {U : Finset V}
    {z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ} :
    IsSetInCover Q U z_i ↔ 0 ≤ z_i ∧ ∀ u ∈ U, 1 ≤ inWeightNode z_i u := Iff.rfl

/-- Integer circular cover predicate for a subset pair `(U_o, U_i)` in $\overleftrightarrow{D}$. -/
def IsSetCircularCover {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (U_o U_i : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) : Prop :=
  0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ u ∈ U_o, 1 ≤ outWeightNode z_o u) ∧
    (∀ u ∈ U_i, 1 ≤ inWeightNode z_i u) ∧ TauCeti.IsCirculation (z_o + z_i)
theorem isSetCircularCover_def {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (U_o U_i : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) :
    IsSetCircularCover Q U_o U_i z_o z_i =
      (0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ u ∈ U_o, 1 ≤ outWeightNode z_o u) ∧
        (∀ u ∈ U_i, 1 ≤ inWeightNode z_i u) ∧ TauCeti.IsCirculation (z_o + z_i)) := rfl
@[simp, grind =] theorem isSetCircularCover_iff {V : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {U_o U_i : Finset V}
    {z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ} :
    IsSetCircularCover Q U_o U_i z_o z_i ↔
      0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ u ∈ U_o, 1 ≤ outWeightNode z_o u) ∧
        (∀ u ∈ U_i, 1 ≤ inWeightNode z_i u) ∧ TauCeti.IsCirculation (z_o + z_i) := Iff.rfl

private lemma isSetCircularCover_iff_char {V : Type*} [Fintype V] [DecidableEq V]
    (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (U_o U_i : Finset V)
    {z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ} :
    IsSetCircularCover Q U_o U_i z_o z_i ↔
      IsCircularCover Q (fun u ↦ if u ∈ U_o then 1 else 0)
        (fun u ↦ if u ∈ U_i then 1 else 0) z_o z_i := by
  rw [isSetCircularCover_iff, isCircularCover_iff]
  refine and_congr_right fun hzo ↦ and_congr_right fun hzi ↦ and_congr ?_
    (and_congr ?_ Iff.rfl)
  · refine ⟨fun h u ↦ ?_, fun h u hu ↦ by simpa [hu] using h u⟩
    by_cases hu : u ∈ U_o <;> [simpa [hu] using h u hu; simp only [hu, ↓reduceIte]]
    exact sum_nonneg fun w _ ↦ sum_nonneg fun a _ ↦ hzo u w a
  · refine ⟨fun h u ↦ ?_, fun h u hu ↦ by simpa [hu] using h u⟩
    by_cases hu : u ∈ U_i <;> [simpa [hu] using h u hu; simp only [hu, ↓reduceIte]]
    exact sum_nonneg fun w _ ↦ sum_nonneg fun a _ ↦ hzi w u a

/-- Subset monotonicity of `IsSoSiPair`. -/
theorem IsSoSiPair.mono {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {Y_o Y_i Y_o' Y_i' : Finset V}
    (h : IsSoSiPair Q Y_o Y_i) (ho : Y_o' ⊆ Y_o) (hi : Y_i' ⊆ Y_i) :
    IsSoSiPair Q Y_o' Y_i' :=
  let ⟨hdisj, σ, hσ, hsrc, hsink⟩ := h
  ⟨hdisj.mono ho hi, σ, hσ, fun u hu ↦ hsrc u (ho hu), fun u hu ↦ hsink u (hi hu)⟩
/-- Subset monotonicity of `IsSinkStable`. -/
theorem IsSinkStable.mono {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] {Y Y' : Finset V}
    (h : IsSinkStable Q Y) (hsub : Y' ⊆ Y) : IsSinkStable Q Y' :=
  let ⟨σ, hσ, hsink⟩ := h; ⟨σ, hσ, fun u hu ↦ hsink u (hsub hu)⟩
private lemma setWeight_char_int_eq_card_inter {V : Type*} [DecidableEq V] (U X : Finset V) :
    setWeight (fun u ↦ if u ∈ U then (1 : ℤ) else 0) X = ((X ∩ U).card : ℤ) := by
  have hf : X.filter (· ∈ U) = X ∩ U := by ext; simp
  rw [setWeight_def, sum_boole, hf]

/-- **Subset source-sink min-max theorem** for arbitrary (not necessarily disjoint) `U_o, U_i`. -/
theorem minmax_subset_soSiPair {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (hconn : IsWeaklyConnected Q)
    (hcard : 2 ≤ Fintype.card V) (U_o U_i : Finset V) :
    ∃ (Y_o Y_i : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ),
      IsSoSiPair Q Y_o Y_i ∧ Y_o ⊆ U_o ∧ Y_i ⊆ U_i ∧
      IsSetCircularCover Q U_o U_i z_o z_i ∧
      (Y_o.card + Y_i.card : ℤ) = circularCoverCost z_o z_i ∧
      IsGreatest {k : ℤ | ∃ Y_o' Y_i' : Finset V,
          IsSoSiPair Q Y_o' Y_i' ∧ Y_o' ⊆ U_o ∧ Y_i' ⊆ U_i ∧ (Y_o'.card + Y_i'.card : ℤ) = k}
        (Y_o.card + Y_i.card : ℤ) ∧
      IsLeast {k : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
          IsSetCircularCover Q U_o U_i z_o' z_i' ∧ circularCoverCost z_o' z_i' = k}
        (circularCoverCost z_o z_i) := by
  let w_o : V → ℤ := fun u ↦ if u ∈ U_o then 1 else 0
  let w_i : V → ℤ := fun u ↦ if u ∈ U_i then 1 else 0
  have ho : 0 ≤ w_o := fun u ↦ by simp only [Pi.zero_apply, w_o]; split_ifs <;> omega
  have hi : 0 ≤ w_i := fun u ↦ by simp only [Pi.zero_apply, w_i]; split_ifs <;> omega
  obtain ⟨Y_o₀, Y_i₀, z_o, z_i, hsosi₀, hcov₀, heq₀, hgreat₀, hleast₀, -⟩ :=
    minmax_soSiPair_int_circularCover (Q := Q) hconn hcard ho hi
  let Y_o := Y_o₀ ∩ U_o; let Y_i := Y_i₀ ∩ U_i
  have hsosi : IsSoSiPair Q Y_o Y_i := hsosi₀.mono inter_subset_left inter_subset_left
  have hcard_eq : (Y_o.card + Y_i.card : ℤ) = setWeight w_o Y_o₀ + setWeight w_i Y_i₀ := by
    rw [setWeight_char_int_eq_card_inter U_o Y_o₀, setWeight_char_int_eq_card_inter U_i Y_i₀]
  have hcov : IsSetCircularCover Q U_o U_i z_o z_i :=
    (isSetCircularCover_iff_char Q U_o U_i).mpr hcov₀
  refine ⟨Y_o, Y_i, z_o, z_i, hsosi, inter_subset_right, inter_subset_right, hcov,
    hcard_eq.trans heq₀,
    ⟨⟨Y_o, Y_i, hsosi, inter_subset_right, inter_subset_right, rfl⟩,
      fun _ ⟨Y_o', Y_i', hY', ho', hi', hEq'⟩ ↦ ?_⟩,
    ⟨⟨z_o, z_i, hcov, rfl⟩, fun _ ⟨z_o', z_i', hz', hEq'⟩ ↦
      hleast₀.2 ⟨z_o', z_i', (isSetCircularCover_iff_char Q U_o U_i).mp hz', hEq'⟩⟩⟩
  rw [← hEq', hcard_eq]
  have hval' : (Y_o'.card + Y_i'.card : ℤ) = setWeight w_o Y_o' + setWeight w_i Y_i' := by
    rw [setWeight_char_int_eq_card_inter U_o Y_o', setWeight_char_int_eq_card_inter U_i Y_i',
      inter_eq_left.mpr ho', inter_eq_left.mpr hi']
  exact hval'.trans_le (hgreat₀.2 ⟨Y_o', Y_i', hY', rfl⟩)

/-- Swapped set-cover condition $\varrho_{z_{\mathrm{o}}}(u) \ge 1$ and
$\delta_{z_{\mathrm{i}}}(u) \ge 1$ for $u \in U$ on $\overleftrightarrow{D}$. -/
def IsSwappedSetCircularCover {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ u v, Fintype (Q u v)]
    (U : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) : Prop :=
  0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ u ∈ U, 1 ≤ inWeightNode z_o u ∧ 1 ≤ outWeightNode z_i u) ∧
    TauCeti.IsCirculation (z_o + z_i)
theorem isSwappedSetCircularCover_def {V : Type*} [Fintype V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] (U : Finset V)
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) :
    IsSwappedSetCircularCover Q U z_o z_i =
      (0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ u ∈ U, 1 ≤ inWeightNode z_o u ∧ 1 ≤ outWeightNode z_i u) ∧
        TauCeti.IsCirculation (z_o + z_i)) := rfl
@[simp, grind =] theorem isSwappedSetCircularCover_iff {V : Type*} [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] {U : Finset V}
    {z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ} :
    IsSwappedSetCircularCover Q U z_o z_i ↔
      0 ≤ z_o ∧ 0 ≤ z_i ∧ (∀ u ∈ U, 1 ≤ inWeightNode z_o u ∧ 1 ≤ outWeightNode z_i u) ∧
        TauCeti.IsCirculation (z_o + z_i) := Iff.rfl
/-- Exact symmetry between `IsSwappedSetCircularCover Q U z_o z_i` and
`IsSetCircularCover Q U U z_i z_o`. -/
theorem isSwappedSetCircularCover_iff_swap {V : Type*} [Fintype V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] (U : Finset V)
    (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) :
    IsSwappedSetCircularCover Q U z_o z_i ↔ IsSetCircularCover Q U U z_i z_o := by
  rw [isSwappedSetCircularCover_iff, isSetCircularCover_iff, add_comm z_o z_i]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h1, fun u hu ↦ (h3 u hu).2, fun u hu ↦ (h3 u hu).1, h4⟩,
    fun ⟨h2, h1, ho, hi, h4⟩ ↦ ⟨h1, h2, fun u hu ↦ ⟨hi u hu, ho u hu⟩, h4⟩⟩
/-- Equivalence of circulation decompositions `z = z_o + z_i` under `IsSetCircularCover` and
`IsSwappedSetCircularCover`. -/
theorem exists_isSetCircularCover_eq_iff_swapped {V : Type*} [Fintype V] (Q : V → V → Type*)
    [∀ u v, Fintype (Q u v)] (U : Finset V)
    (z : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ) :
    (∃ z_o z_i, IsSetCircularCover Q U U z_o z_i ∧ z_o + z_i = z) ↔
      ∃ z_o' z_i', IsSwappedSetCircularCover Q U z_o' z_i' ∧ z_o' + z_i' = z :=
  ⟨fun ⟨z_o, z_i, h, heq⟩ ↦
    ⟨z_i, z_o, (isSwappedSetCircularCover_iff_swap Q U z_i z_o).mpr h,
      (add_comm z_i z_o).trans heq⟩,
   fun ⟨z_o', z_i', h, heq⟩ ↦
    ⟨z_i', z_o', (isSwappedSetCircularCover_iff_swap Q U z_o' z_i').mp h,
      (add_comm z_i' z_o').trans heq⟩⟩

/-- **Resonant subset cardinality min-max corollary.** -/
theorem minmax_resonant_subset {V : Type*} [Fintype V] [DecidableEq V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)] (hconn : IsWeaklyConnected Q)
    (hcard : 2 ≤ Fintype.card V) (U : Finset V) :
    ∃ (Y : Finset V) (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ),
      IsResonant Q Y ∧ Y ⊆ U ∧ IsSetCircularCover Q U U z_o z_i ∧
      (Y.card : ℤ) = circularCoverCost z_o z_i ∧
      IsGreatest {k : ℤ | ∃ Y' : Finset V, IsResonant Q Y' ∧ Y' ⊆ U ∧ (Y'.card : ℤ) = k}
        (Y.card : ℤ) ∧
      IsLeast {k : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
          IsSetCircularCover Q U U z_o' z_i' ∧ circularCoverCost z_o' z_i' = k}
        (circularCoverCost z_o z_i) ∧
      IsLeast {k : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
          IsSwappedSetCircularCover Q U z_o' z_i' ∧ circularCoverCost z_o' z_i' = k}
        (circularCoverCost z_o z_i) := by
  obtain ⟨Y_o, Y_i, z_o, z_i, hsosi, ho, hi, hcov, heq, hgreat, hleast⟩ :=
    minmax_subset_soSiPair hconn hcard U U
  let Y := Y_o ∪ Y_i
  have hY_card : (Y.card : ℤ) = (Y_o.card + Y_i.card : ℤ) := by
    rw [← Nat.cast_add, card_union_of_disjoint hsosi.1]
  have hset_res : {k : ℤ | ∃ Y' : Finset V, IsResonant Q Y' ∧ Y' ⊆ U ∧ (Y'.card : ℤ) = k} =
      {k : ℤ | ∃ Y_o' Y_i' : Finset V,
        IsSoSiPair Q Y_o' Y_i' ∧ Y_o' ⊆ U ∧ Y_i' ⊆ U ∧ (Y_o'.card + Y_i'.card : ℤ) = k} := by
    ext k; refine ⟨fun ⟨Y', ⟨Y_o', Y_i', hU, hs'⟩, hsub, hk⟩ ↦ ?_,
      fun ⟨Y_o', Y_i', hs', ho', hi', hk⟩ ↦ ?_⟩
    · subst hU; rw [union_subset_iff] at hsub
      exact ⟨Y_o', Y_i', hs', hsub.1, hsub.2,
        by rw [← Nat.cast_add, ← card_union_of_disjoint hs'.1, hk]⟩
    · exact ⟨Y_o' ∪ Y_i', ⟨Y_o', Y_i', rfl, hs'⟩, union_subset ho' hi',
        by rw [card_union_of_disjoint hs'.1, Nat.cast_add, hk]⟩
  have hset_swap : {k : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
      IsSwappedSetCircularCover Q U z_o' z_i' ∧ circularCoverCost z_o' z_i' = k} =
      {k : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
        IsSetCircularCover Q U U z_o' z_i' ∧ circularCoverCost z_o' z_i' = k} := by
    ext k; refine ⟨fun ⟨a, b, h, hk⟩ ↦ ⟨b, a, (isSwappedSetCircularCover_iff_swap Q U a b).mp h,
        by rwa [circularCoverCost_def, add_comm b a]⟩,
      fun ⟨a, b, h, hk⟩ ↦ ⟨b, a, (isSwappedSetCircularCover_iff_swap Q U b a).mpr h,
        by rwa [circularCoverCost_def, add_comm b a]⟩⟩
  rw [← hset_res, ← hY_card] at hgreat
  exact ⟨Y, z_o, z_i, ⟨Y_o, Y_i, rfl, hsosi⟩, union_subset ho hi, hcov, hY_card.trans heq,
    hgreat, hleast, hset_swap.symm ▸ hleast⟩

/-- **Characterization of resonant sets via set circular covers.** -/
theorem isResonant_iff_forall_setCircularCover_ge_card {V : Type*} [Fintype V] [DecidableEq V]
    {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) (U : Finset V) :
    IsResonant Q U ↔
      ∀ z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
        IsSetCircularCover Q U U z_o z_i → (U.card : ℤ) ≤ circularCoverCost z_o z_i := by
  refine ⟨fun ⟨Y_o, Y_i, hunion, hsosi⟩ z_o z_i hcov ↦ ?_, fun hall ↦ ?_⟩
  · have hle := soSiWeight_le_circularCoverCost hsosi ((isSetCircularCover_iff_char Q U U).mp hcov)
    have hsub := union_subset_iff.mp hunion.le
    rw [setWeight_char_int_eq_card_inter U Y_o, setWeight_char_int_eq_card_inter U Y_i,
      inter_eq_left.mpr hsub.1, inter_eq_left.mpr hsub.2, ← Nat.cast_add,
      ← card_union_of_disjoint hsosi.1, hunion] at hle
    exact hle
  · obtain ⟨Y, z_o, z_i, hY, hsub, hcov, heq, -, -, -⟩ := minmax_resonant_subset hconn hcard U
    have hle : U.card ≤ Y.card := Nat.cast_le (α := ℤ).mp ((hall z_o z_i hcov).trans_eq heq.symm)
    rwa [eq_of_subset_of_card_le hsub hle] at hY
/-- Swapped-condition counterpart of `isResonant_iff_forall_setCircularCover_ge_card`. -/
theorem isResonant_iff_forall_swappedSetCircularCover_ge_card {V : Type*} [Fintype V]
    [DecidableEq V] {Q : V → V → Type*} [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) (U : Finset V) :
    IsResonant Q U ↔
      ∀ z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom Q) ℤ,
        IsSwappedSetCircularCover Q U z_o z_i → (U.card : ℤ) ≤ circularCoverCost z_o z_i :=
  (isResonant_iff_forall_setCircularCover_ge_card hconn hcard U).trans
    ⟨fun h z_o z_i hsw ↦ by
      rw [circularCoverCost_def, add_comm z_o z_i]
      exact h z_i z_o ((isSwappedSetCircularCover_iff_swap Q U z_o z_i).mp hsw),
     fun h z_o z_i hcov ↦ by
      rw [circularCoverCost_def, add_comm z_o z_i]
      exact h z_i z_o ((isSwappedSetCircularCover_iff_swap Q U z_i z_o).mpr hcov)⟩
end Consequences

/-! ### 4. End-to-End Plane Bipartite Clar–Fries Min-Max Corollaries and Benchmark -/

namespace PlaneBipartiteGraph
/-- **End-to-end double-weighted Clar–Fries min-max theorem (real weights).** -/
theorem minmax_doubleWeightedClarFries {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) {w₁ w₂ : G.map.Face → ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    ∃ (M_opt : Finset G.map.Edge)
      (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℝ),
      G.IsPerfectMatching M_opt ∧ IsCircularCover (G.dualHom M) w₂ w₁ z_o z_i ∧
      G.doubleWeightedClarFriesObj w₁ w₂ M_opt = circularCoverCost z_o z_i ∧
      IsGreatest {v : ℝ | ∃ M' : Finset G.map.Edge,
          G.IsPerfectMatching M' ∧ G.doubleWeightedClarFriesObj w₁ w₂ M' = v}
        (G.doubleWeightedClarFriesObj w₁ w₂ M_opt) ∧
      IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℝ,
          IsCircularCover (G.dualHom M) w₂ w₁ z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
        (circularCoverCost z_o z_i) := by
  obtain ⟨Y_o, Y_i, z_o, z_i, hsosi, hcov, heq, hgreat_sosi, hleast⟩ :=
    minmax_soSiPair_circularCover (G.isWeaklyConnected_dualHom M) G.two_le_card_face hw₂ hw₁
  obtain ⟨-, σ, hσ, hsrc, hsink⟩ := hsosi
  obtain ⟨hM_opt, -, -, hobj_eq, hmax⟩ :=
    G.clarFries_maximizer_of_isSoSiPair_maximizer hM hσ hsrc hsink hw₁ hw₂
      (fun Z_o Z_i hZ ↦ hgreat_sosi.2 ⟨Z_o, Z_i, hZ, rfl⟩)
  exact ⟨G.matchingOfDualFlip M σ, z_o, z_i, hM_opt, hcov, hobj_eq.trans heq,
    ⟨⟨_, hM_opt, rfl⟩, fun _ ⟨M', hM', hv⟩ ↦ hv ▸ hmax M' hM'⟩, hleast⟩
/-- Supremum–infimum formulation of the double-weighted Clar–Fries min-max theorem over `ℝ`. -/
theorem sSup_doubleWeightedClarFries_eq_sInf_circularCover {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) {w₁ w₂ : G.map.Face → ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    sSup {v : ℝ | ∃ M' : Finset G.map.Edge,
        G.IsPerfectMatching M' ∧ G.doubleWeightedClarFriesObj w₁ w₂ M' = v} =
      sInf {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℝ,
        IsCircularCover (G.dualHom M) w₂ w₁ z_o' z_i' ∧ circularCoverCost z_o' z_i' = v} := by
  obtain ⟨_, _, _, -, -, heq, hgreat, hleast⟩ := G.minmax_doubleWeightedClarFries hM hw₁ hw₂
  rw [hgreat.csSup_eq, hleast.csInf_eq, heq]

/-- **End-to-end double-weighted Clar–Fries min-max theorem (integer weights and integral circular
cover).** -/
theorem minmax_int_doubleWeightedClarFries {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) {w₁ w₂ : G.map.Face → ℤ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    ∃ (M_opt : Finset G.map.Edge)
      (z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℤ),
      G.IsPerfectMatching M_opt ∧ IsCircularCover (G.dualHom M) w₂ w₁ z_o z_i ∧
      G.doubleWeightedClarFriesObj w₁ w₂ M_opt = circularCoverCost z_o z_i ∧
      IsGreatest {v : ℤ | ∃ M' : Finset G.map.Edge,
          G.IsPerfectMatching M' ∧ G.doubleWeightedClarFriesObj w₁ w₂ M' = v}
        (G.doubleWeightedClarFriesObj w₁ w₂ M_opt) ∧
      IsLeast {v : ℤ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℤ,
          IsCircularCover (G.dualHom M) w₂ w₁ z_o' z_i' ∧ circularCoverCost z_o' z_i' = v}
        (circularCoverCost z_o z_i) ∧
      IsLeast {v : ℝ | ∃ z_o' z_i' : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℝ,
          IsCircularCover (G.dualHom M) (fun F ↦ (w₂ F : ℝ)) (fun F ↦ (w₁ F : ℝ)) z_o' z_i' ∧
            circularCoverCost z_o' z_i' = v}
        ((circularCoverCost (Q := G.dualHom M) z_o z_i : ℤ) : ℝ) := by
  obtain ⟨Y_o, Y_i, z_o, z_i, hsosi, hcov, heq, hgreat_sosi, hleast, hleast_real⟩ :=
    minmax_soSiPair_int_circularCover (G.isWeaklyConnected_dualHom M) G.two_le_card_face hw₂ hw₁
  obtain ⟨-, σ, hσ, hsrc, hsink⟩ := hsosi
  obtain ⟨hM_opt, -, -, hobj_eq, hmax⟩ :=
    G.clarFries_maximizer_of_isSoSiPair_maximizer hM hσ hsrc hsink hw₁ hw₂
      (fun Z_o Z_i hZ ↦ hgreat_sosi.2 ⟨Z_o, Z_i, hZ, rfl⟩)
  exact ⟨G.matchingOfDualFlip M σ, z_o, z_i, hM_opt, hcov, hobj_eq.trans heq,
    ⟨⟨_, hM_opt, rfl⟩, fun _ ⟨M', hM', hv⟩ ↦ hv ▸ hmax M' hM'⟩, hleast, hleast_real⟩

/-- **Fries-number min-max specialization within `U`.** -/
theorem friesNumberWithin_eq_min_setCircularCover {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (U : Finset G.map.Face) :
    IsLeast {k : ℤ | ∃ z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℤ,
        IsSetCircularCover (G.dualHom M) U U z_o z_i ∧ circularCoverCost z_o z_i = k}
      (G.friesNumberWithin U : ℤ) := by
  obtain ⟨Y, z_o, z_i, hY_res, hY_sub, -, heq, hgreat_res, hleast_cov, -⟩ :=
    minmax_resonant_subset (G.isWeaklyConnected_dualHom M) G.two_le_card_face U
  have hval_eq : G.friesNumberWithin U = Y.card := by
    refine le_antisymm (Finset.sup_le fun S hS ↦ Nat.cast_le (α := ℤ).mp ?_) ?_
    · obtain ⟨_, hSU, hSF⟩ := mem_filter.mp hS
      exact hgreat_res.2 ⟨S, (G.isResonant_dualHom_iff_isFriesSet hM S).mpr hSF, hSU, rfl⟩
    · exact Finset.le_sup (f := Finset.card) (mem_filter.mpr
        ⟨mem_univ Y, hY_sub, (G.isResonant_dualHom_iff_isFriesSet hM Y).mp hY_res⟩)
  rwa [hval_eq, heq]
/-- **Fries-number min-max theorem.** -/
theorem friesNumber_eq_min_setCircularCover {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) :
    IsLeast {k : ℤ | ∃ z_o z_i : TauCeti.Assignment (TauCeti.ResidualHom (G.dualHom M)) ℤ,
        IsSetCircularCover (G.dualHom M) G.innerFaces G.innerFaces z_o z_i ∧
          circularCoverCost z_o z_i = k}
      (G.friesNumber : ℤ) :=
  G.friesNumberWithin_eq_min_setCircularCover hM G.innerFaces

/-- **Clar-number min-max specialization within `U`.** -/
theorem clarNumberWithin_eq_min_diCircuitFamily {G : PlaneBipartiteGraph.{u}}
    {M : Finset G.map.Edge} (hM : G.IsPerfectMatching M) (U : Finset G.map.Face) :
    IsLeast {k : ℕ | ∃ fam : DiCircuitFamily (G.dualHom M),
        IsDiCircuitFamilyCover (G.dualHom M) (fun F ↦ if F ∈ U then 1 else 0) fam ∧
          circuitFamilyAValueSum (G.dualHom M) fam = k}
      (G.clarNumberWithin U) := by
  let w : G.map.Face → ℕ := fun F ↦ if F ∈ U then 1 else 0
  have hw_card : ∀ S : Finset G.map.Face, setWeight w S = (S ∩ U).card := fun S ↦ by
    have hf : S.filter (· ∈ U) = S ∩ U := by ext; simp
    rw [setWeight_def, sum_boole, Nat.cast_id, hf]
  obtain ⟨Y, fam, hY_sink, -, heq, hgreat_sink, hleast_fam⟩ :=
    minmax_sinkStable_diCircuitFamily (G.isWeaklyConnected_dualHom M) G.two_le_card_face w
  have hval_eq : G.clarNumberWithin U = setWeight w Y := by
    refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) ?_
    · obtain ⟨_, hSU, hSC⟩ := mem_filter.mp hS
      have hwtS : S.card = setWeight w S := by rw [hw_card, inter_eq_left.mpr hSU]
      exact hwtS.trans_le
        (hgreat_sink.2 ⟨S, (G.isSinkStable_dualHom_iff_isClarSet hM S).mpr hSC, rfl⟩)
    · rw [hw_card]
      exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, inter_subset_right,
        (G.isSinkStable_dualHom_iff_isClarSet hM _).mp (hY_sink.mono inter_subset_left)⟩)
  rwa [hval_eq, heq]
/-- **Clar-number min-max theorem.** -/
theorem clarNumber_eq_min_diCircuitFamily {G : PlaneBipartiteGraph.{u}} {M : Finset G.map.Edge}
    (hM : G.IsPerfectMatching M) :
    IsLeast {k : ℕ | ∃ fam : DiCircuitFamily (G.dualHom M),
        IsDiCircuitFamilyCover (G.dualHom M) (fun F ↦ if F ∈ G.innerFaces then 1 else 0) fam ∧
          circuitFamilyAValueSum (G.dualHom M) fam = k}
      G.clarNumber :=
  G.clarNumberWithin_eq_min_diCircuitFamily hM G.innerFaces
end PlaneBipartiteGraph

/-- Concrete benchmark verification on `dominoPlaneGraph` with `dominoCenterMatching`: the minimum
`circularCoverCost` of a set circular cover of `(innerFaces, innerFaces)` in
$\overleftrightarrow{D_M}$ equals `2`, whereas the minimum `circuitFamilyAValueSum` of a di-circuit
family covering `innerFaces` equals `1`. -/
theorem dominoPlaneGraph_clar_fries_minmax :
    IsLeast {k : ℤ | ∃ z_o z_i :
        TauCeti.Assignment
          (TauCeti.ResidualHom (dominoPlaneGraph.dualHom dominoCenterMatching)) ℤ,
        IsSetCircularCover (dominoPlaneGraph.dualHom dominoCenterMatching)
          dominoPlaneGraph.innerFaces dominoPlaneGraph.innerFaces z_o z_i ∧
          circularCoverCost z_o z_i = k} 2 ∧
    IsLeast {k : ℕ | ∃ fam : DiCircuitFamily (dominoPlaneGraph.dualHom dominoCenterMatching),
        IsDiCircuitFamilyCover (dominoPlaneGraph.dualHom dominoCenterMatching)
          (fun F ↦ if F ∈ dominoPlaneGraph.innerFaces then 1 else 0) fam ∧
          circuitFamilyAValueSum (dominoPlaneGraph.dualHom dominoCenterMatching) fam = k} 1 := by
  have hf := dominoPlaneGraph.friesNumber_eq_min_setCircularCover
    isPerfectMatching_dominoCenterMatching
  have hc := dominoPlaneGraph.clarNumber_eq_min_diCircuitFamily
    isPerfectMatching_dominoCenterMatching
  rw [friesNumber_dominoPlaneGraph] at hf; rw [clarNumber_dominoPlaneGraph] at hc
  exact ⟨hf, hc⟩

end Papers.arxiv_2307_03285
