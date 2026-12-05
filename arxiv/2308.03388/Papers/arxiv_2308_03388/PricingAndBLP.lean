module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joni Driessen, Joost de Kruijf, Joachim
   Arts, Geert-Jan van Houtum, "Optimal Design of Lines Replaceable Units", arXiv:2308.03388 (v1),
   https://arxiv.org/abs/2308.03388. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2308_03388.Model

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Restricted Master Column Generation, Pricing Linearization, BLP, and Acyclic Edge Indexing

This module formalizes Sections 3.2, 4, and 5.1 of Driessen, de Kruijff, Arts, and van Houtum,
*Optimal Design of Line Replaceable Units* (`arXiv:2308.03388v1`):

1. **Restricted Master Program (`RLPM`) & Pricing Problem (`main4.tex:1059–1095`)**:
   - `IsRLPMFeasible`, `IsRLPMOptimal`, and `pricingReducedCost`.
   - Sufficiency of `c* ≥ 0` on dual multipliers `r` from `RLPM` optimality for global `LPM`
     optimality (`isLPMOptimal_of_rlpm_pricing_nonneg`), and exact zero-gap strong-duality
     necessity/existence of optimal dual multipliers `r` via
     `LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal` when `lam ∅ = 0`
     (`exists_dual_isLPM_pricing_nonneg_of_isLPMOptimal`,
     `exists_dual_isRLPM_pricing_nonneg_of_isRLPMOptimal`,
     `isLPMOptimal_iff_exists_dual_pricing_nonneg`).
2. **Pricing Problem for Additive Failure Rates (`main4.tex:1097–1128`)**:
   - Nonlinear binary program `IsPricingNonlinFeasible`, `pricingNonlinObj` and McCormick binary
     linear program `IsPricingLinFeasible`,
     `pricingLinObj`.
   - Exact correspondence between `Q : Finset V`, nonlinear feasible pairs `(gamma, k)`, and
     McCormick-linearized tuples `(k, gamma, eta, delta)` yielding equality of optimal reduced
     costs with `pricingReducedCost` under `IsAdditiveFailureRate lam` and `0 ≤ w e`.
3. **Binary Nonlinear (`BNLP`) and Binary Linear (`BLP`) Formulations (`main4.tex:1139–1195`)**:
   - Indexed formulations over `i : Fin (Fintype.card V)`: `IsBNLPFeasible`, `bnlpObj` and
     McCormick-linearized `IsBLPFeasible`, `blpObj`.
   - Exact equivalence of feasibility and optimal objective values between `LRU Design`
     (`partitionCost`), `BNLP`, and `BLP` under `IsAdditiveFailureRate lam` and `0 ≤ w e`.
4. **Edge-Indexing Precedence Orientation (`main4.tex:1221`)**:
   - Constructing `edgeIndexDigraph I adjPairs` from an edge indexing `I : G.edgeSet → ℕ`
     (extending arbitrary tie-breaking on adjacent edges), proving `IsAdjacentEdgePrecedence`
     and `Digraph.IsAcyclic`.

## Main declarations

- `Papers.arxiv_2308_03388.IsRLPMFeasible`, `Papers.arxiv_2308_03388.IsRLPMOptimal`,
  `Papers.arxiv_2308_03388.pricingReducedCost`
- `Papers.arxiv_2308_03388.isLPMOptimal_of_rlpm_pricing_nonneg`,
  `Papers.arxiv_2308_03388.exists_dual_isLPM_pricing_nonneg_of_isLPMOptimal`,
  `Papers.arxiv_2308_03388.exists_dual_isRLPM_pricing_nonneg_of_isRLPMOptimal`,
  `Papers.arxiv_2308_03388.isLPMOptimal_iff_exists_dual_pricing_nonneg`
- `Papers.arxiv_2308_03388.IsPricingNonlinFeasible`, `Papers.arxiv_2308_03388.pricingNonlinObj`,
  `Papers.arxiv_2308_03388.IsPricingLinFeasible`, `Papers.arxiv_2308_03388.pricingLinObj`,
  `Papers.arxiv_2308_03388.pricingLinObj_eq_pricingNonlinObj`,
  `Papers.arxiv_2308_03388.pricingNonlinFeasible_of_finset`,
  `Papers.arxiv_2308_03388.pricingReducedCost_le_pricingNonlinObj`,
  `Papers.arxiv_2308_03388.exists_isPricingLinFeasible_le_pricingReducedCost`,
  `Papers.arxiv_2308_03388.pricingReducedCost_le_pricingLinObj`
- `Papers.arxiv_2308_03388.IsBNLPFeasible`, `Papers.arxiv_2308_03388.bnlpObj`,
  `Papers.arxiv_2308_03388.IsBLPFeasible`, `Papers.arxiv_2308_03388.blpObj`,
  `Papers.arxiv_2308_03388.blpObj_eq_bnlpObj`,
  `Papers.arxiv_2308_03388.exists_bnlp_blp_of_finpartition`,
  `Papers.arxiv_2308_03388.exists_finpartition_le_bnlpObj`,
  `Papers.arxiv_2308_03388.isOptimalLRUDesign_iff_exists_bnlpOptimal`,
  `Papers.arxiv_2308_03388.isBLPOptimal_iff_isBNLPOptimal`
- `Papers.arxiv_2308_03388.edgeIndexDigraph`,
  `Papers.arxiv_2308_03388.isAdjacentEdgePrecedence_edgeIndexDigraph`,
  `Papers.arxiv_2308_03388.isAcyclic_edgeIndexDigraph`

## Source correspondence

- `main4.tex` (`arXiv:2308.03388v1`):
  - Section 3.2 (`\label{sec:solving_LPM}`, lines 1059–1128): `RLPM`, `\label{eq:pricing_lin}`.
  - Section 4 (`\label{sec:bp}`, lines 1139–1195): `\label{eq:bnlp}`, `\label{eq:blp}`.
  - Section 5.1 (`\label{sec:num_exp_instance_generator}`, line 1221): edge-indexing DAG generator.

## Formalization Notes

- None in the formalized statements of Sections 3.2, 4, and 5.1 (`arXiv:2308.03388v1`); routine
  domain/normalization hypotheses (`0 ≤ w e`, `lam ∅ = 0`, `IsAdditiveFailureRate lam`, and
  `I e₁ < I e₂` for distinct adjacent edges in Section 5.1) are stated explicitly. Note that the
  pricing optimality test `∀ Q, 0 ≤ pricingReducedCost G D w ell lam r Q` does not require `Q ≠ ∅`
  separately once `lam ∅ = 0` (`pricingReducedCost ... ∅ = 0`), whereas dual strong-duality recovery
  from `RLPM` keeps `x ∅ = 0` when `∅ ∉ S_tilde` so `r : V → ℝ` alone satisfies
  `(Z^T r)_Q ≤ ω(Q)`.
-/

@[expose] public section

namespace Papers.arxiv_2308_03388

open Finset Relation LinearProgramming
open scoped Matrix

/-! ### Section 3.2: Restricted Master (`RLPM`), Dual Pricing Condition, and Strong Duality -/

section RestrictedMasterAndPricing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility for the Restricted Master Program (`RLPM`) restricted to column subset
`S_tilde : Finset (Finset V)`: `x` is `LPM`-feasible and vanishes outside `S_tilde`. -/
def IsRLPMFeasible (S_tilde : Finset (Finset V)) (x : Finset V → ℝ) : Prop :=
  IsLPMFeasible x ∧ ∀ Q ∉ S_tilde, x Q = 0

/-- Definitional unfolding of `IsRLPMFeasible`. -/
lemma isRLPMFeasible_def (S_tilde : Finset (Finset V)) (x : Finset V → ℝ) :
    IsRLPMFeasible S_tilde x = (IsLPMFeasible x ∧ ∀ Q ∉ S_tilde, x Q = 0) :=
  rfl

@[simp, grind =]
lemma isRLPMFeasible_iff {S_tilde : Finset (Finset V)} {x : Finset V → ℝ} :
    IsRLPMFeasible S_tilde x ↔ IsLPMFeasible x ∧ ∀ Q ∉ S_tilde, x Q = 0 :=
  Iff.rfl

/-- Every `RLPM`-feasible solution is `LPM`-feasible. -/
theorem IsRLPMFeasible.isLPMFeasible {S_tilde : Finset (Finset V)} {x : Finset V → ℝ}
    (hx : IsRLPMFeasible S_tilde x) : IsLPMFeasible x :=
  hx.1

/-- Optimality for the Restricted Master Program (`RLPM`) restricted to `S_tilde`. -/
def IsRLPMOptimal (G : SimpleGraph V) (D : Digraph G.edgeSet) (w : G.edgeSet → ℝ)
    (ell : V → ℝ) (lam : Finset V → ℝ) (S_tilde : Finset (Finset V))
    (x : Finset V → ℝ) : Prop :=
  IsRLPMFeasible S_tilde x ∧
    ∀ y : Finset V → ℝ, IsRLPMFeasible S_tilde y → lpmObj G D w ell lam x ≤ lpmObj G D w ell lam y

/-- Definitional unfolding of `IsRLPMOptimal`. -/
lemma isRLPMOptimal_def (G : SimpleGraph V) (D : Digraph G.edgeSet) (w : G.edgeSet → ℝ)
    (ell : V → ℝ) (lam : Finset V → ℝ) (S_tilde : Finset (Finset V)) (x : Finset V → ℝ) :
    IsRLPMOptimal G D w ell lam S_tilde x =
      (IsRLPMFeasible S_tilde x ∧
        ∀ y : Finset V → ℝ, IsRLPMFeasible S_tilde y →
          lpmObj G D w ell lam x ≤ lpmObj G D w ell lam y) :=
  rfl

/-- Reduced cost $\omega(Q) - \sum_{v \in Q} r_v$ of candidate LRU `Q` with dual multipliers `r`. -/
noncomputable def pricingReducedCost (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (r : V → ℝ) (Q : Finset V) : ℝ :=
  lruCost G D w ell lam Q - ∑ v ∈ Q, r v

omit [DecidableEq V] in
/-- Definitional unfolding of `pricingReducedCost`. -/
lemma pricingReducedCost_def (G : SimpleGraph V) (D : Digraph G.edgeSet) (w : G.edgeSet → ℝ)
    (ell : V → ℝ) (lam : Finset V → ℝ) (r : V → ℝ) (Q : Finset V) :
    pricingReducedCost G D w ell lam r Q = lruCost G D w ell lam Q - ∑ v ∈ Q, r v :=
  rfl

omit [DecidableEq V] in
@[simp]
lemma pricingReducedCost_empty (G : SimpleGraph V) (D : Digraph G.edgeSet) (w : G.edgeSet → ℝ)
    (ell : V → ℝ) {lam : Finset V → ℝ} (hlam0 : lam ∅ = 0) (r : V → ℝ) :
    pricingReducedCost G D w ell lam r ∅ = 0 := by
  simp [pricingReducedCost, lruCost_def, hlam0]

private lemma sum_vertex_sum_lru_eq (y : Finset V → ℝ) (r_v : V → ℝ) :
    ∑ v : V, r_v v * ∑ Q : Finset V, (if v ∈ Q then y Q else 0) =
      ∑ Q : Finset V, (∑ v ∈ Q, r_v v) * y Q := by
  have h1 : ∀ v : V, r_v v * ∑ Q : Finset V, (if v ∈ Q then y Q else 0) =
      ∑ Q : Finset V, if v ∈ Q then r_v v * y Q else 0 := fun v ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- Exact duality gap between `lpmObj x` and dual objective `∑ v, r v` for any `LPM`-feasible
`x` (`∑_{Q ∈ 2^V} pricingReducedCost r Q * x Q = lpmObj x - ∑ v, r v`). -/
theorem sum_pricingReducedCost_mul_eq (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (r : V → ℝ)
    {x : Finset V → ℝ} (hx : IsLPMFeasible x) :
    ∑ Q : Finset V, pricingReducedCost G D w ell lam r Q * x Q =
      lpmObj G D w ell lam x - ∑ v : V, r v := by
  have hr : ∑ v : V, r v = ∑ v : V, r v * ∑ Q : Finset V, (if v ∈ Q then x Q else 0) :=
    Finset.sum_congr rfl fun v _ ↦ by rw [hx.1 v, mul_one]
  have hswap := sum_vertex_sum_lru_eq x r
  simp_rw [pricingReducedCost_def, sub_mul, Finset.sum_sub_distrib, ← lpmObj_def]
  linarith

/-- If `x` is `RLPM`-feasible and `r : V → ℝ` satisfies `∑ v, r v = lpmObj x` together with
`0 ≤ pricingReducedCost r Q` for every `Q : Finset V`, then `x` is globally optimal for `LPM`. -/
theorem isLPMOptimal_of_rlpm_pricing_nonneg {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ} {S_tilde : Finset (Finset V)}
    {x : Finset V → ℝ} (hx : IsRLPMFeasible S_tilde x) {r : V → ℝ}
    (heq : ∑ v : V, r v = lpmObj G D w ell lam x)
    (hnonneg : ∀ Q : Finset V, 0 ≤ pricingReducedCost G D w ell lam r Q) :
    IsLPMOptimal G D w ell lam x := by
  refine ⟨hx.isLPMFeasible, fun y hy ↦ ?_⟩
  have hgap := sum_pricingReducedCost_mul_eq G D w ell lam r hy
  have hpos : 0 ≤ ∑ Q : Finset V, pricingReducedCost G D w ell lam r Q * y Q :=
    Finset.sum_nonneg fun Q _ ↦ mul_nonneg (hnonneg Q) (hy.2 Q).1
  linarith

/-- Strong LP duality for `LPM` (`LinearProgramming.exists_isDualOptimal_of_isPrimalOptimal`):
if `lam ∅ = 0` and `x` is optimal for `LPM`, then there exists dual multiplier `r : V → ℝ`
achieving `∑ v, r v = lpmObj x` and `0 ≤ pricingReducedCost r Q` for every `Q : Finset V`. -/
theorem exists_dual_isLPM_pricing_nonneg_of_isLPMOptimal {G : SimpleGraph V}
    {D : Digraph G.edgeSet} {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    (hlam0 : lam ∅ = 0) {x : Finset V → ℝ} (hopt : IsLPMOptimal G D w ell lam x) :
    ∃ r : V → ℝ, ∑ v : V, r v = lpmObj G D w ell lam x ∧
      ∀ Q : Finset V, 0 ≤ pricingReducedCost G D w ell lam r Q := by
  let A : Matrix V (Finset V) ℝ := (lruIncidenceMatrix V).map (Int.cast : ℤ → ℝ)
  let b : V → ℝ := fun _ ↦ 1
  let c : Finset V → ℝ := lruCost G D w ell lam
  have hP_opt : IsPrimalOptimal A b c x := by
    refine ⟨⟨funext fun v ↦ ?_, fun Q ↦ (hopt.1.2 Q).1⟩, fun y hy ↦ ?_⟩
    · have hv := hopt.1.1 v
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, lruIncidenceMatrix_apply]
      rw [← hv]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      split_ifs <;> simp
    · let y' : Finset V → ℝ := fun Q ↦ if Q = ∅ then 0 else y Q
      have hy'_feas : IsLPMFeasible y' := by
        rw [isLPMFeasible_iff]
        refine ⟨fun v ↦ ?_, fun Q ↦ ?_⟩
        · have hv := congrFun hy.1 v
          simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply,
            lruIncidenceMatrix_apply] at hv
          rw [← hv]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          by_cases hQ0 : Q = ∅
          · subst hQ0; simp [y']
          · simp only [y', hQ0, ↓reduceIte]; split_ifs <;> simp
        · by_cases hQ0 : Q = ∅
          · subst hQ0; simp [y']
          · refine ⟨by simp [y', hQ0, hy.2 Q], ?_⟩
            obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hQ0
            have hv1 := congrFun hy.1 v
            simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply,
              lruIncidenceMatrix_apply] at hv1
            have hle_sum : y Q ≤ ∑ R : Finset V,
                ((if v ∈ R then (1 : ℤ) else 0 : ℤ) : ℝ) * y R := by
              calc y Q = ((if v ∈ Q then (1 : ℤ) else 0 : ℤ) : ℝ) * y Q := by simp [hv]
                _ ≤ _ := Finset.single_le_sum
                    (f := fun R : Finset V ↦ ((if v ∈ R then (1 : ℤ) else 0 : ℤ) : ℝ) * y R)
                    (fun R _ ↦ by split_ifs <;> simp [hy.2 R]) (Finset.mem_univ Q)
            simp only [y', hQ0, ↓reduceIte]
            linarith
      have hle := hopt.2 y' hy'_feas
      simp only [lpmObj_def] at hle
      have hsum_eq : ∑ Q : Finset V, c Q * y' Q = ∑ Q : Finset V, c Q * y Q := by
        refine Finset.sum_congr rfl fun Q _ ↦ ?_
        by_cases hQ0 : Q = ∅
        · subst hQ0; simp [c, y', lruCost_def, hlam0]
        · simp [y', hQ0]
      change ∑ Q : Finset V, c Q * x Q ≤ ∑ Q : Finset V, c Q * y Q
      exact hle.trans_eq hsum_eq
  obtain ⟨r, hr_dual, hEq⟩ := exists_isDualOptimal_of_isPrimalOptimal hP_opt
  refine ⟨r, ?_, fun Q ↦ ?_⟩
  · simpa [b, dotProduct, c, lpmObj_def, mul_comm] using hEq
  · have hQ := hr_dual.1 Q
    simp only [pricingReducedCost_def, c, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.map_apply, lruIncidenceMatrix_apply] at hQ ⊢
    have hsumQ : ∑ v : V, ((if v ∈ Q then (1 : ℤ) else 0 : ℤ) : ℝ) * r v = ∑ v ∈ Q, r v := by
      have h1 : ∀ v : V, ((if v ∈ Q then (1 : ℤ) else 0 : ℤ) : ℝ) * r v =
          if v ∈ Q then r v else 0 := fun v ↦ by split_ifs <;> simp
      simp_rw [h1]
      rw [← Finset.sum_filter]
      congr 1; ext v; simp
    linarith

/-- Strong LP duality for `RLPM`: if `x` is optimal for `RLPM` on `S_tilde` (and `lam ∅ = 0`),
then `RLPM` admits an optimal dual multiplier `r : V → ℝ` with `∑ v, r v = lpmObj x` and
`0 ≤ pricingReducedCost r Q` for all `Q ∈ S_tilde`. -/
theorem exists_dual_isRLPM_pricing_nonneg_of_isRLPMOptimal {G : SimpleGraph V}
    {D : Digraph G.edgeSet} {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    (hlam0 : lam ∅ = 0) {S_tilde : Finset (Finset V)} {x : Finset V → ℝ}
    (hopt : IsRLPMOptimal G D w ell lam S_tilde x) :
    ∃ r : V → ℝ, ∑ v : V, r v = lpmObj G D w ell lam x ∧
      ∀ Q ∈ S_tilde, 0 ≤ pricingReducedCost G D w ell lam r Q := by
  let A : Matrix V S_tilde ℝ :=
    ((lruIncidenceMatrix V).submatrix id Subtype.val).map (Int.cast : ℤ → ℝ)
  let b : V → ℝ := fun _ ↦ 1
  let c : S_tilde → ℝ := fun q ↦ lruCost G D w ell lam q.1
  let xS : S_tilde → ℝ := fun q ↦ x q.1
  have hx_lpm := hopt.1.isLPMFeasible
  have hP_opt : IsPrimalOptimal A b c xS := by
    refine ⟨⟨funext fun v ↦ ?_, fun q ↦ (hx_lpm.2 q.1).1⟩, fun yS hyS ↦ ?_⟩
    · have hv := hx_lpm.1 v
      simp only [A, b, xS, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
        id_eq, lruIncidenceMatrix_apply]
      have hmul : ∑ q : S_tilde, ((if v ∈ q.1 then (1 : ℤ) else 0 : ℤ) : ℝ) * x q.1 =
          ∑ Q ∈ S_tilde, if v ∈ Q then x Q else 0 := by
        have h1 : ∑ q : S_tilde, ((if v ∈ q.1 then (1 : ℤ) else 0 : ℤ) : ℝ) * x q.1 =
            ∑ q : S_tilde, if v ∈ q.1 then x q.1 else 0 :=
          Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
        rw [h1, Finset.sum_coe_sort S_tilde fun Q ↦ if v ∈ Q then x Q else 0]
      rw [hmul, ← hv]
      exact Finset.sum_subset (Finset.subset_univ S_tilde) fun Q _ hQ ↦ by
        simp [hopt.1.2 Q hQ]
    · let y : Finset V → ℝ := fun Q ↦
        if hQ : Q ∈ S_tilde then (if Q = ∅ then 0 else yS ⟨Q, hQ⟩) else 0
      have hy_feas : IsRLPMFeasible S_tilde y := by
        refine ⟨⟨fun v ↦ ?_, fun Q ↦ ?_⟩, fun Q hQ ↦ by simp [y, hQ]⟩
        · have hv := congrFun hyS.1 v
          simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
            id_eq, lruIncidenceMatrix_apply] at hv
          rw [← hv]
          have hsub : ∑ Q : Finset V, (if v ∈ Q then y Q else 0) =
              ∑ Q ∈ S_tilde, if v ∈ Q then y Q else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ S_tilde) fun Q _ hQ ↦ ?_
            simp [y, hQ]
          rw [hsub, ← Finset.sum_coe_sort S_tilde fun Q ↦ if v ∈ Q then y Q else 0]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hq0 : q.1 = ∅
          · simp [hq0]
          · simp only [y, q.2, ↓reduceDIte, hq0, ↓reduceIte]
            split_ifs <;> simp
        · by_cases hQ : Q ∈ S_tilde
          · by_cases hQ0 : Q = ∅
            · subst hQ0; simp [y, hQ]
            · refine ⟨by simp [y, hQ, hQ0, hyS.2 ⟨Q, hQ⟩], ?_⟩
              obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hQ0
              have hv1 := congrFun hyS.1 v
              simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
                id_eq, lruIncidenceMatrix_apply] at hv1
              have hle : yS ⟨Q, hQ⟩ ≤ ∑ q : S_tilde,
                  ((if v ∈ q.1 then (1 : ℤ) else 0 : ℤ) : ℝ) * yS q := by
                calc yS ⟨Q, hQ⟩ = ((if v ∈ Q then (1 : ℤ) else 0 : ℤ) : ℝ) * yS ⟨Q, hQ⟩ := by
                      simp [hv]
                  _ ≤ _ := Finset.single_le_sum
                      (f := fun q : S_tilde ↦ ((if v ∈ q.1 then (1 : ℤ) else 0 : ℤ) : ℝ) * yS q)
                      (fun q _ ↦ by split_ifs <;> simp [hyS.2 q])
                      (Finset.mem_univ ⟨Q, hQ⟩)
              simp only [y, hQ, ↓reduceDIte, hQ0, ↓reduceIte]
              linarith
          · simp [y, hQ]
      have hle := hopt.2 y hy_feas
      simp only [lpmObj_def] at hle
      have hx_sub : ∑ Q : Finset V, lruCost G D w ell lam Q * x Q = c ⬝ᵥ xS := by
        have h1 : ∑ Q : Finset V, lruCost G D w ell lam Q * x Q =
            ∑ Q ∈ S_tilde, lruCost G D w ell lam Q * x Q := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hQ ↦ ?_
          rw [hopt.1.2 Q hQ, mul_zero]
        rw [h1, ← Finset.sum_coe_sort S_tilde fun Q ↦ lruCost G D w ell lam Q * x Q]
        rfl
      have hy_sub : ∑ Q : Finset V, lruCost G D w ell lam Q * y Q = c ⬝ᵥ yS := by
        have h1 : ∑ Q : Finset V, lruCost G D w ell lam Q * y Q =
            ∑ Q ∈ S_tilde, lruCost G D w ell lam Q * y Q := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hQ ↦ ?_
          simp [y, hQ]
        rw [h1, ← Finset.sum_coe_sort S_tilde fun Q ↦ lruCost G D w ell lam Q * y Q]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hq0 : q.1 = ∅
        · simp [c, hq0, lruCost_def, hlam0]
        · simp [c, y, q.2, hq0]
      linarith
  obtain ⟨r, hr_dual, hEq⟩ := exists_isDualOptimal_of_isPrimalOptimal hP_opt
  refine ⟨r, ?_, fun Q hQ ↦ ?_⟩
  · have hx_sub : lpmObj G D w ell lam x = c ⬝ᵥ xS := by
      have h1 : lpmObj G D w ell lam x = ∑ Q ∈ S_tilde, lruCost G D w ell lam Q * x Q := by
        rw [lpmObj_def]
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hQ ↦ ?_
        rw [hopt.1.2 Q hQ, mul_zero]
      rw [h1, ← Finset.sum_coe_sort S_tilde fun Q ↦ lruCost G D w ell lam Q * x Q]
      rfl
    simpa [b, dotProduct, mul_comm, hx_sub] using hEq
  · have hq := hr_dual.1 ⟨Q, hQ⟩
    simp only [pricingReducedCost_def, c, A, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.submatrix_apply, id_eq, lruIncidenceMatrix_apply] at hq ⊢
    have hsumQ : ∑ v : V, ((if v ∈ Q then (1 : ℤ) else 0 : ℤ) : ℝ) * r v = ∑ v ∈ Q, r v := by
      have h1 : ∀ v : V, ((if v ∈ Q then (1 : ℤ) else 0 : ℤ) : ℝ) * r v =
          if v ∈ Q then r v else 0 := fun v ↦ by split_ifs <;> simp
      simp_rw [h1]
      rw [← Finset.sum_filter]
      congr 1; ext v; simp
    linarith

/-- For any `RLPM`-feasible `x` with `lam ∅ = 0`, `x` is optimal for the full `LPM` iff there
exists a dual vector `r : V → ℝ` matching `∑ v, r v = lpmObj x` and having nonnegative reduced cost
`0 ≤ pricingReducedCost r Q` for all `Q : Finset V`. -/
theorem isLPMOptimal_iff_exists_dual_pricing_nonneg {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ} (hlam0 : lam ∅ = 0)
    {S_tilde : Finset (Finset V)} {x : Finset V → ℝ} (hx : IsRLPMFeasible S_tilde x) :
    IsLPMOptimal G D w ell lam x ↔
      ∃ r : V → ℝ, ∑ v : V, r v = lpmObj G D w ell lam x ∧
        ∀ Q : Finset V, 0 ≤ pricingReducedCost G D w ell lam r Q :=
  ⟨fun hopt ↦ exists_dual_isLPM_pricing_nonneg_of_isLPMOptimal hlam0 hopt,
    fun ⟨_r, heq, hnonneg⟩ ↦ isLPMOptimal_of_rlpm_pricing_nonneg hx heq hnonneg⟩

end RestrictedMasterAndPricing

/-! ### Section 3.2.1: Additive Pricing (`eq:pricing_nonlin`, `eq:pricing_lin`) -/

section PricingAdditive

variable {V : Type*} [Fintype V]

/-- Feasible binary pair `(gamma, k)` for the nonlinear pricing program: `gamma v ∈ {0, 1}`,
`k e ∈ {0, 1}`, and `gamma u - gamma v ≤ k e` whenever `e ∈ H({u, v})`. -/
def IsPricingNonlinFeasible (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (gamma : V → ℝ) (k : G.edgeSet → ℝ) : Prop :=
  (∀ v : V, gamma v = 0 ∨ gamma v = 1) ∧
    (∀ e : G.edgeSet, k e = 0 ∨ k e = 1) ∧
    ∀ ⦃u v : V⦄ (huv : G.Adj u v) ⦃e : G.edgeSet⦄,
      e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → gamma u - gamma v ≤ k e

/-- Definitional unfolding of `IsPricingNonlinFeasible`. -/
lemma isPricingNonlinFeasible_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (gamma : V → ℝ) (k : G.edgeSet → ℝ) :
    IsPricingNonlinFeasible G D gamma k =
      ((∀ v : V, gamma v = 0 ∨ gamma v = 1) ∧
        (∀ e : G.edgeSet, k e = 0 ∨ k e = 1) ∧
        ∀ ⦃u v : V⦄ (huv : G.Adj u v) ⦃e : G.edgeSet⦄,
          e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → gamma u - gamma v ≤ k e) :=
  rfl

/-- Objective of the nonlinear binary pricing program. -/
noncomputable def pricingNonlinObj (G : SimpleGraph V) (w : G.edgeSet → ℝ) (ell : V → ℝ)
    (lam : Finset V → ℝ) (r : V → ℝ) (gamma : V → ℝ) (k : G.edgeSet → ℝ) : ℝ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  (∑ e : G.edgeSet, k e * w e * ∑ v : V, gamma v * lam {v}) +
    (∑ u : V, gamma u * ell u * ∑ v : V, gamma v * lam {v}) -
    ∑ v : V, gamma v * r v

/-- Definitional unfolding of `pricingNonlinObj`. -/
lemma pricingNonlinObj_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (ell : V → ℝ)
    (lam : Finset V → ℝ) (r : V → ℝ) (gamma : V → ℝ) (k : G.edgeSet → ℝ) :
    pricingNonlinObj G w ell lam r gamma k =
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      (∑ e : G.edgeSet, k e * w e * ∑ v : V, gamma v * lam {v}) +
        (∑ u : V, gamma u * ell u * ∑ v : V, gamma v * lam {v}) -
        ∑ v : V, gamma v * r v :=
  rfl

/-- Feasible tuple `(k, gamma, eta, delta)` for the McCormick-linearized binary pricing program. -/
def IsPricingLinFeasible (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (k : G.edgeSet → ℝ) (gamma : V → ℝ) (eta : G.edgeSet → V → ℝ) (delta : V → V → ℝ) : Prop :=
  (∀ v : V, gamma v = 0 ∨ gamma v = 1) ∧
    (∀ e : G.edgeSet, k e = 0 ∨ k e = 1) ∧
    (∀ ⦃u v : V⦄ (huv : G.Adj u v) ⦃e : G.edgeSet⦄,
      e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → gamma u - gamma v ≤ k e) ∧
    (∀ (e : G.edgeSet) (v : V), 0 ≤ eta e v ∧ eta e v ≤ k e ∧ eta e v ≤ gamma v ∧
      k e + gamma v - 1 ≤ eta e v) ∧
    (∀ (u v : V), 0 ≤ delta u v ∧ delta u v ≤ gamma u ∧ delta u v ≤ gamma v ∧
      gamma u + gamma v - 1 ≤ delta u v)

/-- Definitional unfolding of `IsPricingLinFeasible`. -/
lemma isPricingLinFeasible_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (k : G.edgeSet → ℝ) (gamma : V → ℝ) (eta : G.edgeSet → V → ℝ) (delta : V → V → ℝ) :
    IsPricingLinFeasible G D k gamma eta delta =
      ((∀ v : V, gamma v = 0 ∨ gamma v = 1) ∧
        (∀ e : G.edgeSet, k e = 0 ∨ k e = 1) ∧
        (∀ ⦃u v : V⦄ (huv : G.Adj u v) ⦃e : G.edgeSet⦄,
          e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → gamma u - gamma v ≤ k e) ∧
        (∀ (e : G.edgeSet) (v : V), 0 ≤ eta e v ∧ eta e v ≤ k e ∧ eta e v ≤ gamma v ∧
          k e + gamma v - 1 ≤ eta e v) ∧
        (∀ (u v : V), 0 ≤ delta u v ∧ delta u v ≤ gamma u ∧ delta u v ≤ gamma v ∧
          gamma u + gamma v - 1 ≤ delta u v)) :=
  rfl

/-- Objective of the McCormick-linearized binary pricing program. -/
noncomputable def pricingLinObj (G : SimpleGraph V) (w : G.edgeSet → ℝ) (ell : V → ℝ)
    (lam : Finset V → ℝ) (r : V → ℝ) (gamma : V → ℝ) (eta : G.edgeSet → V → ℝ)
    (delta : V → V → ℝ) : ℝ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  (∑ e : G.edgeSet, ∑ v : V, eta e v * lam {v} * w e) +
    (∑ u : V, ∑ v : V, delta u v * ell u * lam {v}) -
    ∑ v : V, gamma v * r v

/-- Definitional unfolding of `pricingLinObj`. -/
lemma pricingLinObj_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (ell : V → ℝ)
    (lam : Finset V → ℝ) (r : V → ℝ) (gamma : V → ℝ) (eta : G.edgeSet → V → ℝ)
    (delta : V → V → ℝ) :
    pricingLinObj G w ell lam r gamma eta delta =
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      (∑ e : G.edgeSet, ∑ v : V, eta e v * lam {v} * w e) +
        (∑ u : V, ∑ v : V, delta u v * ell u * lam {v}) -
        ∑ v : V, gamma v * r v :=
  rfl

private lemma mccormick_eq_mul {a b z : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hz0 : 0 ≤ z) (hza : z ≤ a) (hzb : z ≤ b) (hzab : a + b - 1 ≤ z) : z = a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith

private lemma mccormick_bounds {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    0 ≤ a * b ∧ a * b ≤ a ∧ a * b ≤ b ∧ a + b - 1 ≤ a * b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma indicator_pair_eq_of_isPricingLinFeasible {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {k : G.edgeSet → ℝ} {gamma : V → ℝ} {eta : G.edgeSet → V → ℝ} {delta : V → V → ℝ}
    (hfeas : IsPricingLinFeasible G D k gamma eta delta) :
    IsPricingNonlinFeasible G D gamma k ∧
      (∀ e v, eta e v = k e * gamma v) ∧ (∀ u v, delta u v = gamma u * gamma v) := by
  refine ⟨⟨hfeas.1, hfeas.2.1, hfeas.2.2.1⟩, fun e v ↦ ?_, fun u v ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := hfeas.2.2.2.1 e v
    exact mccormick_eq_mul (hfeas.2.1 e) (hfeas.1 v) h0 h1 h2 h3
  · obtain ⟨h0, h1, h2, h3⟩ := hfeas.2.2.2.2 u v
    exact mccormick_eq_mul (hfeas.1 u) (hfeas.1 v) h0 h1 h2 h3

/-- Under `IsPricingLinFeasible`, `pricingLinObj` reduces identically to `pricingNonlinObj`. -/
theorem pricingLinObj_eq_pricingNonlinObj {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ) (r : V → ℝ)
    {k : G.edgeSet → ℝ} {gamma : V → ℝ} {eta : G.edgeSet → V → ℝ} {delta : V → V → ℝ}
    (hfeas : IsPricingLinFeasible G D k gamma eta delta) :
    pricingLinObj G w ell lam r gamma eta delta =
      pricingNonlinObj G w ell lam r gamma k := by
  obtain ⟨-, heta, hdelta⟩ := indicator_pair_eq_of_isPricingLinFeasible hfeas
  simp only [pricingLinObj_def, pricingNonlinObj_def]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [heta e v]; ring
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hdelta u v]; ring

/-- Indicator encoding `Q ↦ (gamma_Q, k_Q)` maps any subset `Q : Finset V` into a feasible
solution of `IsPricingNonlinFeasible` achieving exact `pricingReducedCost G D w ell lam r Q`
when `IsAdditiveFailureRate lam`. -/
theorem pricingNonlinFeasible_of_finset {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ} (hadd : IsAdditiveFailureRate lam)
    (r : V → ℝ) (Q : Finset V) :
    let gamma : V → ℝ :=
      let _ := Classical.propDecidable
      fun v ↦ if v ∈ Q then 1 else 0
    let k : G.edgeSet → ℝ :=
      let _ := Classical.propDecidable
      fun e ↦ if e ∈ disassemblyEdges G D Q then 1 else 0
    IsPricingNonlinFeasible G D gamma k ∧
      pricingNonlinObj G w ell lam r gamma k = pricingReducedCost G D w ell lam r Q := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  intro gamma k
  have hgamma_ite (v : V) : gamma v = if v ∈ Q then 1 else 0 := by
    dsimp only [gamma]; split_ifs <;> simp
  have hk_ite (e : G.edgeSet) : k e = if e ∈ disassemblyEdges G D Q then 1 else 0 := by
    dsimp only [k]; split_ifs <;> simp
  have hlamQ : ∑ v : V, gamma v * lam {v} = lam Q := by
    rw [hadd Q]
    have h1 : ∀ v : V, gamma v * lam {v} = if v ∈ Q then lam {v} else 0 := fun v ↦ by
      rw [hgamma_ite v]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext v; simp
  have hellQ : ∑ u : V, gamma u * ell u = ∑ u ∈ Q, ell u := by
    have h1 : ∀ u : V, gamma u * ell u = if u ∈ Q then ell u else 0 := fun u ↦ by
      rw [hgamma_ite u]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext u; simp
  have hrQ : ∑ v : V, gamma v * r v = ∑ v ∈ Q, r v := by
    have h1 : ∀ v : V, gamma v * r v = if v ∈ Q then r v else 0 := fun v ↦ by
      rw [hgamma_ite v]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext v; simp
  have hwQ : ∑ e : G.edgeSet, k e * w e = disassemblyCost G D w Q := by
    rw [disassemblyCost_def]
    have h1 : ∀ e : G.edgeSet, k e * w e = if e ∈ disassemblyEdges G D Q then w e else 0 :=
      fun e ↦ by rw [hk_ite e]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext e; simp
  refine ⟨⟨fun v ↦ by rw [hgamma_ite v]; split_ifs <;> simp,
      fun e ↦ by rw [hk_ite e]; split_ifs <;> simp,
      fun u v huv e he ↦ ?_⟩, ?_⟩
  · by_cases hu : u ∈ Q
    · by_cases hv : v ∈ Q
      · simp only [hgamma_ite u, hgamma_ite v, hu, hv, ↓reduceIte, sub_self]
        rw [hk_ite e]; split_ifs <;> norm_num
      · have hb : ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ boundaryEdges G Q :=
          mem_boundaryEdges_iff.mpr ⟨u, v, rfl, hu, hv⟩
        have heG : e ∈ disassemblyEdges G D Q := mem_disassemblyEdges_iff.mpr ⟨_, hb, he⟩
        simp only [hgamma_ite u, hgamma_ite v, hk_ite e, hu, hv, heG, ↓reduceIte]
        norm_num
    · simp only [hgamma_ite u, hu, ↓reduceIte]
      rw [hgamma_ite v, hk_ite e]; split_ifs <;> norm_num
  · simp only [pricingNonlinObj_def, pricingReducedCost_def, lruCost_def]
    simp_rw [← Finset.sum_mul, hlamQ, hellQ, hrQ]
    have hwQ' : ∑ e : G.edgeSet, k e * w e = disassemblyCost G D w Q := by
      convert hwQ using 1
    rw [hwQ']
    ring

/-- Every feasible `(gamma, k)` for `IsPricingNonlinFeasible` induces `Q = {v | gamma v = 1}`
such that `pricingReducedCost G D w ell lam r Q ≤ pricingNonlinObj G w ell lam r gamma k`
whenever `0 ≤ w e`, `IsAdditiveFailureRate lam`, and `0 ≤ lam {v}`. -/
theorem pricingReducedCost_le_pricingNonlinObj {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} {lam : Finset V → ℝ}
    (hadd : IsAdditiveFailureRate lam) (hlam_pos : ∀ v : V, 0 ≤ lam {v}) (r : V → ℝ)
    {gamma : V → ℝ} {k : G.edgeSet → ℝ} (hfeas : IsPricingNonlinFeasible G D gamma k) :
    let Q : Finset V :=
      let _ := Classical.propDecidable
      Finset.univ.filter fun v ↦ gamma v = 1
    pricingReducedCost G D w ell lam r Q ≤ pricingNonlinObj G w ell lam r gamma k := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  intro Q
  have hQ_mem (v : V) : v ∈ Q ↔ gamma v = 1 := by simp [Q]
  have hgamma_ite (v : V) : gamma v = if v ∈ Q then 1 else 0 := by
    by_cases hv : v ∈ Q
    · simp only [hv, ↓reduceIte]; exact (hQ_mem v).mp hv
    · simp only [hv, ↓reduceIte]; exact (hfeas.1 v).resolve_right (fun h ↦ hv ((hQ_mem v).mpr h))
  have hlamQ : ∑ v : V, gamma v * lam {v} = lam Q := by
    rw [hadd Q]
    have h1 : ∀ v : V, gamma v * lam {v} = if v ∈ Q then lam {v} else 0 := fun v ↦ by
      rw [hgamma_ite v]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext v; simp
  have hellQ : ∑ u : V, gamma u * ell u = ∑ u ∈ Q, ell u := by
    have h1 : ∀ u : V, gamma u * ell u = if u ∈ Q then ell u else 0 := fun u ↦ by
      rw [hgamma_ite u]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext u; simp
  have hrQ : ∑ v : V, gamma v * r v = ∑ v ∈ Q, r v := by
    have h1 : ∀ v : V, gamma v * r v = if v ∈ Q then r v else 0 := fun v ↦ by
      rw [hgamma_ite v]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext v; simp
  have hk_ge : disassemblyCost G D w Q ≤ ∑ e : G.edgeSet, k e * w e := by
    rw [disassemblyCost_def]
    have hk_one : ∀ e ∈ disassemblyEdges G D Q, k e = 1 := fun e he ↦ by
      obtain ⟨b, hb, heb⟩ := mem_disassemblyEdges_iff.mp he
      obtain ⟨u, v, hbuv, hu, hv⟩ := mem_boundaryEdges_iff.mp hb
      have hadj : G.Adj u v := G.mem_edgeSet.mp (hbuv ▸ b.2)
      have he_sub : e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ := by
        have hb_eq : b = ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ := Subtype.ext hbuv
        exact hb_eq ▸ heb
      have hge := hfeas.2.2 hadj he_sub
      have hgu : gamma u = 1 := by rw [hgamma_ite u]; simp [hu]
      have hgv : gamma v = 0 := by rw [hgamma_ite v]; simp [hv]
      rw [hgu, hgv] at hge
      rcases hfeas.2.1 e with hk0 | hk1 <;> linarith
    have hk_nn : ∀ e : G.edgeSet, 0 ≤ k e * w e := fun e ↦
      mul_nonneg (by rcases hfeas.2.1 e with h | h <;> linarith) (hw e)
    calc ∑ e ∈ disassemblyEdges G D Q, w e
        = ∑ e ∈ disassemblyEdges G D Q, k e * w e :=
          Finset.sum_congr rfl fun e he ↦ by rw [hk_one e he, one_mul]
      _ ≤ ∑ e : G.edgeSet, k e * w e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hk_nn e
  have hlam_nn : 0 ≤ lam Q := by
    rw [hadd Q]; exact Finset.sum_nonneg fun v _ ↦ hlam_pos v
  simp only [pricingNonlinObj_def, pricingReducedCost_def, lruCost_def]
  simp_rw [← Finset.sum_mul, hlamQ, hellQ, hrQ]
  have hk_ge' : disassemblyCost G D w Q ≤
      @Finset.sum G.edgeSet ℝ _ (@Finset.univ G.edgeSet (Fintype.ofFinite G.edgeSet))
        fun e ↦ k e * w e := by
    convert hk_ge using 1
  have hmul_le := mul_le_mul_of_nonneg_right hk_ge' hlam_nn
  linarith

/-- For every subset `Q : Finset V` under `IsAdditiveFailureRate lam`, there exists a feasible
tuple `(k, gamma, eta, delta)` of `IsPricingLinFeasible` whose objective equals
`pricingReducedCost G D w ell lam r Q`. -/
theorem exists_isPricingLinFeasible_le_pricingReducedCost {G : SimpleGraph V}
    {D : Digraph G.edgeSet} {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    (hadd : IsAdditiveFailureRate lam) (r : V → ℝ) (Q : Finset V) :
    ∃ k gamma eta delta, IsPricingLinFeasible G D k gamma eta delta ∧
      pricingLinObj G w ell lam r gamma eta delta = pricingReducedCost G D w ell lam r Q := by
  let gamma : V → ℝ :=
    let _ := Classical.propDecidable
    fun v ↦ if v ∈ Q then 1 else 0
  let k : G.edgeSet → ℝ :=
    let _ := Classical.propDecidable
    fun e ↦ if e ∈ disassemblyEdges G D Q then 1 else 0
  let eta : G.edgeSet → V → ℝ := fun e v ↦ k e * gamma v
  let delta : V → V → ℝ := fun u v ↦ gamma u * gamma v
  obtain ⟨hn_feas, hn_eq⟩ := pricingNonlinFeasible_of_finset (G := G) (D := D) (w := w)
    (ell := ell) hadd r Q
  have hl_feas : IsPricingLinFeasible G D k gamma eta delta :=
    ⟨hn_feas.1, hn_feas.2.1, hn_feas.2.2,
      fun e v ↦ mccormick_bounds (hn_feas.2.1 e) (hn_feas.1 v),
      fun u v ↦ mccormick_bounds (hn_feas.1 u) (hn_feas.1 v)⟩
  refine ⟨k, gamma, eta, delta, hl_feas, ?_⟩
  rw [pricingLinObj_eq_pricingNonlinObj w ell lam r hl_feas]
  exact hn_eq

/-- Every feasible tuple `(k, gamma, eta, delta)` of `IsPricingLinFeasible` satisfies
`pricingReducedCost G D w ell lam r Q ≤ pricingLinObj G w ell lam r gamma eta delta` at
`Q = {v | gamma v = 1}` when `0 ≤ w e`, `IsAdditiveFailureRate lam`, and `0 ≤ lam {v}`. -/
theorem pricingReducedCost_le_pricingLinObj {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} {lam : Finset V → ℝ}
    (hadd : IsAdditiveFailureRate lam) (hlam_pos : ∀ v : V, 0 ≤ lam {v}) (r : V → ℝ)
    {k : G.edgeSet → ℝ} {gamma : V → ℝ} {eta : G.edgeSet → V → ℝ} {delta : V → V → ℝ}
    (hfeas : IsPricingLinFeasible G D k gamma eta delta) :
    let Q : Finset V :=
      let _ := Classical.propDecidable
      Finset.univ.filter fun v ↦ gamma v = 1
    pricingReducedCost G D w ell lam r Q ≤ pricingLinObj G w ell lam r gamma eta delta := by
  intro Q
  rw [pricingLinObj_eq_pricingNonlinObj w ell lam r hfeas]
  exact pricingReducedCost_le_pricingNonlinObj hw hadd hlam_pos r
    ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1⟩

end PricingAdditive

/-! ### Section 4: Binary Nonlinear (`BNLP`) and Binary Linear (`BLP`) Formulations -/

section BNLPAndBLP

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Feasible `(Y, K)` pair for `BNLP`, indexing possibly-empty LRU slots by
`i : Fin (Fintype.card V)`. -/
def IsBNLPFeasible (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (Y : V → Fin (Fintype.card V) → ℝ) (K : Fin (Fintype.card V) → G.edgeSet → ℝ) : Prop :=
  (∀ v : V, ∑ i : Fin (Fintype.card V), Y v i = 1) ∧
    (∀ (u v : V) (huv : G.Adj u v) (i : Fin (Fintype.card V)) (e : G.edgeSet),
      e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → Y u i - Y v i ≤ K i e) ∧
    (∀ (v : V) (i : Fin (Fintype.card V)), Y v i = 0 ∨ Y v i = 1) ∧
    ∀ (i : Fin (Fintype.card V)) (e : G.edgeSet), K i e = 0 ∨ K i e = 1

omit [DecidableEq V] in
/-- Definitional unfolding of `IsBNLPFeasible`. -/
lemma isBNLPFeasible_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (Y : V → Fin (Fintype.card V) → ℝ) (K : Fin (Fintype.card V) → G.edgeSet → ℝ) :
    IsBNLPFeasible G D Y K =
      ((∀ v : V, ∑ i : Fin (Fintype.card V), Y v i = 1) ∧
        (∀ (u v : V) (huv : G.Adj u v) (i : Fin (Fintype.card V)) (e : G.edgeSet),
          e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → Y u i - Y v i ≤ K i e) ∧
        (∀ (v : V) (i : Fin (Fintype.card V)), Y v i = 0 ∨ Y v i = 1) ∧
        ∀ (i : Fin (Fintype.card V)) (e : G.edgeSet), K i e = 0 ∨ K i e = 1) :=
  rfl

omit [DecidableEq V] in
/-- Objective of the binary nonlinear program `BNLP`. -/
noncomputable def bnlpObj (G : SimpleGraph V) (w : G.edgeSet → ℝ) (ell : V → ℝ)
    (lam : Finset V → ℝ) (Y : V → Fin (Fintype.card V) → ℝ)
    (K : Fin (Fintype.card V) → G.edgeSet → ℝ) : ℝ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  (∑ i : Fin (Fintype.card V), ∑ e : G.edgeSet, K i e * w e * ∑ v : V, Y v i * lam {v}) +
    ∑ i : Fin (Fintype.card V), ∑ u : V, Y u i * ell u * ∑ v : V, Y v i * lam {v}

omit [DecidableEq V] in
/-- Definitional unfolding of `bnlpObj`. -/
lemma bnlpObj_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (ell : V → ℝ)
    (lam : Finset V → ℝ) (Y : V → Fin (Fintype.card V) → ℝ)
    (K : Fin (Fintype.card V) → G.edgeSet → ℝ) :
    bnlpObj G w ell lam Y K =
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      (∑ i : Fin (Fintype.card V), ∑ e : G.edgeSet, K i e * w e * ∑ v : V, Y v i * lam {v}) +
        ∑ i : Fin (Fintype.card V), ∑ u : V, Y u i * ell u * ∑ v : V, Y v i * lam {v} :=
  rfl

omit [DecidableEq V] in
/-- Feasible tuple `(Y, K, rho, sigma)` for the McCormick-linearized binary linear program `BLP`. -/
def IsBLPFeasible (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (Y : V → Fin (Fintype.card V) → ℝ) (K : Fin (Fintype.card V) → G.edgeSet → ℝ)
    (rho : Fin (Fintype.card V) → G.edgeSet → V → ℝ)
    (sigma : Fin (Fintype.card V) → V → V → ℝ) : Prop :=
  (∀ v : V, ∑ i : Fin (Fintype.card V), Y v i = 1) ∧
    (∀ (u v : V) (huv : G.Adj u v) (i : Fin (Fintype.card V)) (e : G.edgeSet),
      e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → Y u i - Y v i ≤ K i e) ∧
    (∀ (i : Fin (Fintype.card V)) (e : G.edgeSet) (v : V),
      0 ≤ rho i e v ∧ rho i e v ≤ Y v i ∧ rho i e v ≤ K i e ∧ Y v i + K i e - 1 ≤ rho i e v) ∧
    (∀ (i : Fin (Fintype.card V)) (u v : V),
      0 ≤ sigma i u v ∧ sigma i u v ≤ Y u i ∧ sigma i u v ≤ Y v i ∧
        Y u i + Y v i - 1 ≤ sigma i u v) ∧
    (∀ (v : V) (i : Fin (Fintype.card V)), Y v i = 0 ∨ Y v i = 1) ∧
    ∀ (i : Fin (Fintype.card V)) (e : G.edgeSet), K i e = 0 ∨ K i e = 1

omit [DecidableEq V] in
/-- Definitional unfolding of `IsBLPFeasible`. -/
lemma isBLPFeasible_def (G : SimpleGraph V) (D : Digraph G.edgeSet)
    (Y : V → Fin (Fintype.card V) → ℝ) (K : Fin (Fintype.card V) → G.edgeSet → ℝ)
    (rho : Fin (Fintype.card V) → G.edgeSet → V → ℝ)
    (sigma : Fin (Fintype.card V) → V → V → ℝ) :
    IsBLPFeasible G D Y K rho sigma =
      ((∀ v : V, ∑ i : Fin (Fintype.card V), Y v i = 1) ∧
        (∀ (u v : V) (huv : G.Adj u v) (i : Fin (Fintype.card V)) (e : G.edgeSet),
          e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → Y u i - Y v i ≤ K i e) ∧
        (∀ (i : Fin (Fintype.card V)) (e : G.edgeSet) (v : V),
          0 ≤ rho i e v ∧ rho i e v ≤ Y v i ∧ rho i e v ≤ K i e ∧
            Y v i + K i e - 1 ≤ rho i e v) ∧
        (∀ (i : Fin (Fintype.card V)) (u v : V),
          0 ≤ sigma i u v ∧ sigma i u v ≤ Y u i ∧ sigma i u v ≤ Y v i ∧
            Y u i + Y v i - 1 ≤ sigma i u v) ∧
        (∀ (v : V) (i : Fin (Fintype.card V)), Y v i = 0 ∨ Y v i = 1) ∧
        ∀ (i : Fin (Fintype.card V)) (e : G.edgeSet), K i e = 0 ∨ K i e = 1) :=
  rfl

omit [DecidableEq V] in
/-- Objective of the McCormick-linearized binary linear program `BLP`. -/
noncomputable def blpObj (G : SimpleGraph V) (w : G.edgeSet → ℝ) (ell : V → ℝ)
    (lam : Finset V → ℝ) (rho : Fin (Fintype.card V) → G.edgeSet → V → ℝ)
    (sigma : Fin (Fintype.card V) → V → V → ℝ) : ℝ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  (∑ i : Fin (Fintype.card V), ∑ e : G.edgeSet, ∑ v : V, rho i e v * lam {v} * w e) +
    ∑ i : Fin (Fintype.card V), ∑ u : V, ∑ v : V, sigma i u v * ell u * lam {v}

omit [DecidableEq V] in
/-- Definitional unfolding of `blpObj`. -/
lemma blpObj_def (G : SimpleGraph V) (w : G.edgeSet → ℝ) (ell : V → ℝ)
    (lam : Finset V → ℝ) (rho : Fin (Fintype.card V) → G.edgeSet → V → ℝ)
    (sigma : Fin (Fintype.card V) → V → V → ℝ) :
    blpObj G w ell lam rho sigma =
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      (∑ i : Fin (Fintype.card V), ∑ e : G.edgeSet, ∑ v : V, rho i e v * lam {v} * w e) +
        ∑ i : Fin (Fintype.card V), ∑ u : V, ∑ v : V, sigma i u v * ell u * lam {v} :=
  rfl

omit [DecidableEq V] in
/-- Under `IsBLPFeasible`, `rho i e v = Y v i * K i e`, `sigma i u v = Y u i * Y v i`, and
`blpObj` coincides with `bnlpObj`. -/
theorem blpObj_eq_bnlpObj {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    {Y : V → Fin (Fintype.card V) → ℝ} {K : Fin (Fintype.card V) → G.edgeSet → ℝ}
    {rho : Fin (Fintype.card V) → G.edgeSet → V → ℝ}
    {sigma : Fin (Fintype.card V) → V → V → ℝ}
    (hfeas : IsBLPFeasible G D Y K rho sigma) :
    IsBNLPFeasible G D Y K ∧ blpObj G w ell lam rho sigma = bnlpObj G w ell lam Y K := by
  have hrho (i : Fin (Fintype.card V)) (e : G.edgeSet) (v : V) : rho i e v = Y v i * K i e := by
    obtain ⟨h0, h1, h2, h3⟩ := hfeas.2.2.1 i e v
    exact mccormick_eq_mul (hfeas.2.2.2.2.1 v i) (hfeas.2.2.2.2.2 i e) h0 h1 h2 h3
  have hsigma (i : Fin (Fintype.card V)) (u v : V) : sigma i u v = Y u i * Y v i := by
    obtain ⟨h0, h1, h2, h3⟩ := hfeas.2.2.2.1 i u v
    exact mccormick_eq_mul (hfeas.2.2.2.2.1 u i) (hfeas.2.2.2.2.1 v i) h0 h1 h2 h3
  refine ⟨⟨hfeas.1, hfeas.2.1, hfeas.2.2.2.2.1, hfeas.2.2.2.2.2⟩, ?_⟩
  simp only [blpObj_def, bnlpObj_def]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hrho i e v]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hsigma i u v]; ring

/-- Canonical embedding of a partition `S : Finpartition Finset.univ` into `BNLP`-feasible and
`BLP`-feasible arrays `(Y, K, rho, sigma)` preserving exact objective cost. -/
theorem exists_bnlp_blp_of_finpartition {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ} (hadd : IsAdditiveFailureRate lam)
    (S : Finpartition (Finset.univ : Finset V)) :
    ∃ Y K rho sigma, IsBNLPFeasible G D Y K ∧ IsBLPFeasible G D Y K rho sigma ∧
      bnlpObj G w ell lam Y K = partitionCost G D w ell lam S ∧
      blpObj G w ell lam rho sigma = partitionCost G D w ell lam S := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hcard_parts : S.parts.card ≤ Fintype.card V := by
    have hinj : ∀ P ∈ S.parts, P.Nonempty :=
      fun P hP ↦ Finset.nonempty_iff_ne_empty.mpr (S.ne_bot hP)
    have hsum : ∑ P ∈ S.parts, P.card = Fintype.card V := by
      have hb : S.parts.biUnion id = Finset.univ := by
        simpa [Finset.sup_eq_biUnion] using S.sup_parts
      have hcb : (S.parts.biUnion id).card = (Finset.univ : Finset V).card :=
        congrArg Finset.card hb
      rw [Finset.card_biUnion S.disjoint, Finset.card_univ] at hcb
      simpa using hcb
    have hle_sum : S.parts.card ≤ ∑ P ∈ S.parts, P.card := by
      calc S.parts.card = ∑ _ ∈ S.parts, 1 := by simp
        _ ≤ ∑ P ∈ S.parts, P.card := Finset.sum_le_sum fun P hP ↦
            Nat.succ_le_of_lt (Finset.card_pos.mpr (hinj P hP))
    omega
  let enumParts : S.parts ↪ Fin (Fintype.card V) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S.parts)).toEmbedding.trans
      (Fin.castLEEmb hcard_parts)
  let slot (i : Fin (Fintype.card V)) : Finset V :=
    if h : ∃ p : S.parts, enumParts p = i then (Classical.choose h).1 else ∅
  have hslot_val (p : S.parts) : slot (enumParts p) = p.1 := by
    have hex : ∃ q : S.parts, enumParts q = enumParts p := ⟨p, rfl⟩
    simp only [slot, hex, ↓reduceDIte]
    exact congrArg Subtype.val (enumParts.injective (Classical.choose_spec hex))
  let Y : V → Fin (Fintype.card V) → ℝ := fun v i ↦ if v ∈ slot i then 1 else 0
  let K : Fin (Fintype.card V) → G.edgeSet → ℝ := fun i e ↦
    if e ∈ disassemblyEdges G D (slot i) then 1 else 0
  let rho : Fin (Fintype.card V) → G.edgeSet → V → ℝ := fun i e v ↦ Y v i * K i e
  let sigma : Fin (Fintype.card V) → V → V → ℝ := fun i u v ↦ Y u i * Y v i
  have hY01 : ∀ v i, Y v i = 0 ∨ Y v i = 1 :=
    fun v i ↦ by by_cases h : v ∈ slot i <;> simp [Y, h]
  have hK01 : ∀ i e, K i e = 0 ∨ K i e = 1 := fun i e ↦ by
    dsimp only [K]; split_ifs <;> simp
  have hYrow : ∀ v : V, ∑ i : Fin (Fintype.card V), Y v i = 1 := fun v ↦ by
    obtain ⟨P, hP, hvP⟩ := S.exists_mem (Finset.mem_univ v)
    let i₀ := enumParts ⟨P, hP⟩
    rw [Finset.sum_eq_single i₀]
    · simp [Y, i₀, hslot_val ⟨P, hP⟩, hvP]
    · intro j _ hji
      by_cases hex : ∃ p : S.parts, enumParts p = j
      · have hne_P : (Classical.choose hex).1 ≠ P := fun heq ↦
          hji ((congrArg enumParts (Subtype.ext heq)).symm.trans (Classical.choose_spec hex)).symm
        have hv_not : v ∉ slot j := by
          simp only [slot, hex, ↓reduceDIte]
          exact Finset.disjoint_left.mp (S.disjoint hP (Classical.choose hex).2 hne_P.symm) hvP
        simp [Y, hv_not]
      · have hEmp : slot j = ∅ := by simp only [slot, hex, ↓reduceDIte]
        simp [Y, hEmp]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
  have hKprec : ∀ (u v : V) (huv : G.Adj u v) (i : Fin (Fintype.card V)) (e : G.edgeSet),
      e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ → Y u i - Y v i ≤ K i e := by
    intro u v huv i e he
    by_cases hu : u ∈ slot i
    · by_cases hv : v ∈ slot i
      · dsimp only [Y]; simp only [hu, hv, ↓reduceIte, sub_self]
        rcases hK01 i e with h | h <;> linarith
      · have hb : ⟨s(u, v), G.mem_edgeSet.mpr huv⟩ ∈ boundaryEdges G (slot i) :=
          mem_boundaryEdges_iff.mpr ⟨u, v, rfl, hu, hv⟩
        have heG : e ∈ disassemblyEdges G D (slot i) := mem_disassemblyEdges_iff.mpr ⟨_, hb, he⟩
        have hK1 : K i e = 1 := by
          dsimp only [K]; simp [heG]
        simp [Y, hu, hv, hK1]
    · by_cases hv : v ∈ slot i
      · dsimp only [Y]; simp only [hu, hv, ↓reduceIte, zero_sub]
        rcases hK01 i e with h | h <;> linarith
      · dsimp only [Y]; simp only [hu, hv, ↓reduceIte, sub_self]
        rcases hK01 i e with h | h <;> linarith
  have hbnlp_feas : IsBNLPFeasible G D Y K := ⟨hYrow, hKprec, hY01, hK01⟩
  have hblp_feas : IsBLPFeasible G D Y K rho sigma :=
    ⟨hYrow, hKprec, fun i e v ↦ mccormick_bounds (hY01 v i) (hK01 i e),
      fun i u v ↦ mccormick_bounds (hY01 u i) (hY01 v i), hY01, hK01⟩
  have hslot_cost (i : Fin (Fintype.card V)) :
      (∑ e : G.edgeSet, K i e * w e * ∑ v : V, Y v i * lam {v}) +
        (∑ u : V, Y u i * ell u * ∑ v : V, Y v i * lam {v}) =
          lruCost G D w ell lam (slot i) := by
    have hlam_s : ∑ v : V, Y v i * lam {v} = lam (slot i) := by
      rw [hadd (slot i)]
      have h1 : ∀ v : V, Y v i * lam {v} = if v ∈ slot i then lam {v} else 0 :=
        fun v ↦ by simp [Y]
      simp_rw [h1, ← Finset.sum_filter]
      congr 1; ext v; simp
    have hell_s : ∑ u : V, Y u i * ell u = ∑ u ∈ slot i, ell u := by
      have h1 : ∀ u : V, Y u i * ell u = if u ∈ slot i then ell u else 0 := fun u ↦ by simp [Y]
      simp_rw [h1, ← Finset.sum_filter]
      congr 1; ext u; simp
    have hw_s : ∑ e : G.edgeSet, K i e * w e = disassemblyCost G D w (slot i) := by
      rw [disassemblyCost_def]
      have h1 : ∀ e : G.edgeSet, K i e * w e =
          if e ∈ disassemblyEdges G D (slot i) then w e else 0 := fun e ↦ by
        dsimp only [K]; split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_filter]
      congr 1; ext e; simp
    simp_rw [← Finset.sum_mul, hlam_s, hell_s, hw_s, lruCost_def]
    ring
  have hbnlp_eq : bnlpObj G w ell lam Y K = partitionCost G D w ell lam S := by
    rw [bnlpObj_def, ← Finset.sum_add_distrib]
    have hslot_cost' (i : Fin (Fintype.card V)) :
        (∑ e ∈ (@Finset.univ G.edgeSet (Fintype.ofFinite G.edgeSet)),
            K i e * w e * ∑ v : V, Y v i * lam {v}) +
          (∑ u : V, Y u i * ell u * ∑ v : V, Y v i * lam {v}) =
            lruCost G D w ell lam (slot i) := by
      convert hslot_cost i using 2
    simp_rw [hslot_cost']
    rw [partitionCost_def]
    have hparts_eq : ∑ i : Fin (Fintype.card V), lruCost G D w ell lam (slot i) =
        ∑ i ∈ Finset.univ.image (fun p : S.parts ↦ enumParts p),
          lruCost G D w ell lam (slot i) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hno : ¬ ∃ p : S.parts, enumParts p = i := by
        rintro ⟨p, hp⟩
        exact hi (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
      have hEmp : slot i = ∅ := by simp only [slot, hno, ↓reduceDIte]
      rw [hEmp, lruCost_def, hadd ∅, Finset.sum_empty, zero_mul]
    rw [hparts_eq, Finset.sum_image (fun a _ b _ hab ↦ enumParts.injective hab)]
    rw [← Finset.sum_coe_sort S.parts fun P ↦ lruCost G D w ell lam P]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hslot_val p]
  refine ⟨Y, K, rho, sigma, hbnlp_feas, hblp_feas, hbnlp_eq, ?_⟩
  rw [(blpObj_eq_bnlpObj w ell lam hblp_feas).2, hbnlp_eq]

/-- Extracts a `Finpartition Finset.univ` from any `BNLP`-feasible `(Y, K)` with cost at most
`bnlpObj Y K` when `IsAdditiveFailureRate lam`, `0 ≤ lam {v}`, and `0 ≤ w e`. -/
theorem exists_finpartition_le_bnlpObj {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} {lam : Finset V → ℝ}
    (hadd : IsAdditiveFailureRate lam) (hlam_pos : ∀ v : V, 0 ≤ lam {v})
    {Y : V → Fin (Fintype.card V) → ℝ} {K : Fin (Fintype.card V) → G.edgeSet → ℝ}
    (hfeas : IsBNLPFeasible G D Y K) :
    ∃ S : Finpartition (Finset.univ : Finset V),
      partitionCost G D w ell lam S ≤ bnlpObj G w ell lam Y K := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let slot (i : Fin (Fintype.card V)) : Finset V := Finset.univ.filter fun v ↦ Y v i = 1
  have hY_sum_one (v : V) : ∃! i : Fin (Fintype.card V), v ∈ slot i := by
    have hex : ∃ i, Y v i = 1 := by
      by_contra hno; push Not at hno
      have hz : ∑ i : Fin (Fintype.card V), Y v i = 0 := Finset.sum_eq_zero fun i _ ↦
        (hfeas.2.2.1 v i).resolve_right (hno i)
      linarith [hfeas.1 v]
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, by simp [slot, hi], fun j hj ↦ ?_⟩
    simp only [slot, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hji
    have hge2 : 2 ≤ ∑ k : Fin (Fintype.card V), Y v k := by
      have hpair : ∑ k ∈ ({j, i} : Finset (Fin (Fintype.card V))), Y v k = 2 := by
        rw [Finset.sum_pair hji, hj, hi]; norm_num
      have hnn : ∀ k, 0 ≤ Y v k := fun k ↦ by rcases hfeas.2.2.1 v k with h | h <;> linarith
      calc (2 : ℝ) = ∑ k ∈ ({j, i} : Finset (Fin (Fintype.card V))), Y v k := hpair.symm
        _ ≤ ∑ k : Fin (Fintype.card V), Y v k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hnn k
    linarith [hfeas.1 v]
  let nonemptySlots : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun i ↦ (slot i).Nonempty
  have hslot_inj : Set.InjOn slot (nonemptySlots : Set (Fin (Fintype.card V))) := by
    intro i hi j _ hij
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
    exact (hY_sum_one v).unique hv (hij ▸ hv)
  let parts : Finset (Finset V) := nonemptySlots.image slot
  have hpdisj : (parts : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨j, _, rfl⟩
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ hAB ?_
    rw [(hY_sum_one v).unique hvi hvj]
  have hsup : parts.sup id = Finset.univ := by
    ext v
    simp only [Finset.sup_eq_biUnion, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true,
      parts, Finset.mem_image, nonemptySlots, Finset.mem_filter, true_and]
    obtain ⟨i, hi, -⟩ := hY_sum_one v
    exact ⟨slot i, ⟨i, ⟨v, hi⟩, rfl⟩, hi⟩
  have hbot : (⊥ : Finset V) ∉ parts := by
    intro hb
    rcases Finset.mem_image.mp hb with ⟨i, hi, heq⟩
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hi).2
    have hv_bot : v ∈ (⊥ : Finset V) := heq ▸ hv
    exact Finset.notMem_empty v hv_bot
  let S : Finpartition (Finset.univ : Finset V) :=
    { parts := parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hpdisj
      sup_parts := hsup
      bot_notMem := hbot }
  have hslot_le (i : Fin (Fintype.card V)) :
      lruCost G D w ell lam (slot i) ≤
        (∑ e : G.edgeSet, K i e * w e * ∑ v : V, Y v i * lam {v}) +
          (∑ u : V, Y u i * ell u * ∑ v : V, Y v i * lam {v}) := by
    have hY_ite (v : V) : Y v i = if v ∈ slot i then 1 else 0 := by
      by_cases hv : v ∈ slot i
      · simp only [hv, ↓reduceIte]; exact (Finset.mem_filter.mp hv).2
      · simp only [hv, ↓reduceIte]
        exact (hfeas.2.2.1 v i).resolve_right fun h ↦
          hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hlam_s : ∑ v : V, Y v i * lam {v} = lam (slot i) := by
      rw [hadd (slot i)]
      have h1 : ∀ v : V, Y v i * lam {v} = if v ∈ slot i then lam {v} else 0 := fun v ↦ by
        rw [hY_ite v]; split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_filter]
      congr 1; ext v; simp
    have hell_s : ∑ u : V, Y u i * ell u = ∑ u ∈ slot i, ell u := by
      have h1 : ∀ u : V, Y u i * ell u = if u ∈ slot i then ell u else 0 := fun u ↦ by
        rw [hY_ite u]; split_ifs <;> simp
      simp_rw [h1, ← Finset.sum_filter]
      congr 1; ext u; simp
    have hK_ge : disassemblyCost G D w (slot i) ≤ ∑ e : G.edgeSet, K i e * w e := by
      rw [disassemblyCost_def]
      have hK_one : ∀ e ∈ disassemblyEdges G D (slot i), K i e = 1 := fun e he ↦ by
        obtain ⟨b, hb, heb⟩ := mem_disassemblyEdges_iff.mp he
        obtain ⟨u, v, hbuv, hu, hv⟩ := mem_boundaryEdges_iff.mp hb
        have hadj : G.Adj u v := G.mem_edgeSet.mp (hbuv ▸ b.2)
        have he_sub : e ∈ successorEdges D ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ :=
          (show b = ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩ from Subtype.ext hbuv) ▸ heb
        have hge := hfeas.2.1 u v hadj i e he_sub
        have hyu : Y u i = 1 := by rw [hY_ite u]; simp [hu]
        have hyv : Y v i = 0 := by rw [hY_ite v]; simp [hv]
        rw [hyu, hyv] at hge
        rcases hfeas.2.2.2 i e with h0 | h1 <;> linarith
      have hK_nn : ∀ e : G.edgeSet, 0 ≤ K i e * w e := fun e ↦
        mul_nonneg (by rcases hfeas.2.2.2 i e with h | h <;> linarith) (hw e)
      calc ∑ e ∈ disassemblyEdges G D (slot i), w e
          = ∑ e ∈ disassemblyEdges G D (slot i), K i e * w e :=
            Finset.sum_congr rfl fun e he ↦ by rw [hK_one e he, one_mul]
        _ ≤ ∑ e : G.edgeSet, K i e * w e :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦ hK_nn e
    have hlam_nn : 0 ≤ lam (slot i) := by
      rw [hadd (slot i)]; exact Finset.sum_nonneg fun v _ ↦ hlam_pos v
    simp_rw [← Finset.sum_mul, hlam_s, hell_s, lruCost_def]
    have hmul_le := mul_le_mul_of_nonneg_right hK_ge hlam_nn
    linarith
  have hS_le : partitionCost G D w ell lam S ≤ bnlpObj G w ell lam Y K := by
    rw [partitionCost_def, bnlpObj_def, ← Finset.sum_add_distrib]
    change ∑ Q ∈ nonemptySlots.image slot, lruCost G D w ell lam Q ≤ _
    rw [Finset.sum_image (fun a ha b hb hab ↦ hslot_inj ha hb hab)]
    have hsub : ∑ i ∈ nonemptySlots, lruCost G D w ell lam (slot i) ≤
        ∑ i : Fin (Fintype.card V), lruCost G D w ell lam (slot i) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hne : ¬ (slot i).Nonempty := fun hne ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have h0 : slot i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [h0, lruCost_def, hadd ∅, Finset.sum_empty, zero_mul]
    refine hsub.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    convert hslot_le i using 2
  exact ⟨S, hS_le⟩

/-- Under `IsAdditiveFailureRate lam`, `0 ≤ lam {v}`, and `0 ≤ w e`, the optimal values of `BNLP`
and `partitionCost` agree, and a partition `S : Finpartition Finset.univ` is optimal for
`LRU Design` iff its canonical `(Y, K)` achieves optimality for `BNLP`. -/
theorem isOptimalLRUDesign_iff_exists_bnlpOptimal {G : SimpleGraph V} {D : Digraph G.edgeSet}
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} {lam : Finset V → ℝ}
    (hadd : IsAdditiveFailureRate lam) (hlam_pos : ∀ v : V, 0 ≤ lam {v})
    (S : Finpartition (Finset.univ : Finset V)) :
    IsOptimalLRUDesign G D w ell lam S ↔
      ∃ Y K, IsBNLPFeasible G D Y K ∧
        bnlpObj G w ell lam Y K = partitionCost G D w ell lam S ∧
        ∀ Y' K', IsBNLPFeasible G D Y' K' →
          bnlpObj G w ell lam Y K ≤ bnlpObj G w ell lam Y' K' := by
  constructor
  · intro hopt
    obtain ⟨Y, K, _, _, hbnlp, _, hbnlp_eq, _⟩ :=
      exists_bnlp_blp_of_finpartition (G := G) (D := D) (w := w) (ell := ell) hadd S
    refine ⟨Y, K, hbnlp, hbnlp_eq, fun Y' K' hfeas' ↦ ?_⟩
    obtain ⟨S', hS'_le⟩ := exists_finpartition_le_bnlpObj hw hadd hlam_pos hfeas'
    exact hbnlp_eq.symm ▸ (hopt S').trans hS'_le
  · rintro ⟨Y, K, hbnlp, heq, hmin⟩ S'
    obtain ⟨Y', K', _, _, hbnlp', _, hbnlp_eq', _⟩ :=
      exists_bnlp_blp_of_finpartition (G := G) (D := D) (w := w) (ell := ell) hadd S'
    exact heq.symm.trans_le ((hmin Y' K' hbnlp').trans_eq hbnlp_eq')

omit [DecidableEq V] in
/-- For every feasible tuple `(Y, K, rho, sigma)` of `BLP`, `(Y, K, rho, sigma)` minimizes
`blpObj` over `IsBLPFeasible` iff `(Y, K)` minimizes `bnlpObj` over `IsBNLPFeasible` (with
identical objective value). -/
theorem isBLPOptimal_iff_isBNLPOptimal {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (w : G.edgeSet → ℝ) (ell : V → ℝ) (lam : Finset V → ℝ)
    {Y : V → Fin (Fintype.card V) → ℝ} {K : Fin (Fintype.card V) → G.edgeSet → ℝ}
    {rho : Fin (Fintype.card V) → G.edgeSet → V → ℝ}
    {sigma : Fin (Fintype.card V) → V → V → ℝ}
    (hfeas : IsBLPFeasible G D Y K rho sigma) :
    (∀ Y' K' rho' sigma', IsBLPFeasible G D Y' K' rho' sigma' →
      blpObj G w ell lam rho sigma ≤ blpObj G w ell lam rho' sigma') ↔
      (∀ Y' K', IsBNLPFeasible G D Y' K' →
        bnlpObj G w ell lam Y K ≤ bnlpObj G w ell lam Y' K') := by
  obtain ⟨_, hEq⟩ := blpObj_eq_bnlpObj w ell lam hfeas
  constructor
  · intro hblp Y' K' hbnlp'
    let rho' : Fin (Fintype.card V) → G.edgeSet → V → ℝ := fun i e v ↦ Y' v i * K' i e
    let sigma' : Fin (Fintype.card V) → V → V → ℝ := fun i u v ↦ Y' u i * Y' v i
    have hfeas' : IsBLPFeasible G D Y' K' rho' sigma' :=
      ⟨hbnlp'.1, hbnlp'.2.1,
        fun i e v ↦ mccormick_bounds (hbnlp'.2.2.1 v i) (hbnlp'.2.2.2 i e),
        fun i u v ↦ mccormick_bounds (hbnlp'.2.2.1 u i) (hbnlp'.2.2.1 v i),
        hbnlp'.2.2.1, hbnlp'.2.2.2⟩
    have hle := hblp Y' K' rho' sigma' hfeas'
    rwa [hEq, (blpObj_eq_bnlpObj w ell lam hfeas').2] at hle
  · intro hbnlp Y' K' rho' sigma' hfeas'
    obtain ⟨hbnlp', hEq'⟩ := blpObj_eq_bnlpObj w ell lam hfeas'
    rw [hEq, hEq']
    exact hbnlp Y' K' hbnlp'

end BNLPAndBLP

/-! ### Section 5.1: Edge-Indexing Acyclic Precedence Orientation (`main4.tex:1221`) -/

section EdgeIndexGenerator

variable {V : Type*}

/-- Precedence digraph generated by an edge indexing `I : G.edgeSet → ℕ` on adjacent pairs
`adjPairs`: directs `(e₁, e₂)` when `e₁` and `e₂` are distinct, share a vertex in `G`, are
selected by `adjPairs`, and satisfy `I e₁ < I e₂` (note an injective `I` agrees with `≤` on
distinct edges). -/
def edgeIndexDigraph (G : SimpleGraph V) (I : G.edgeSet → ℕ)
    (adjPairs : G.edgeSet → G.edgeSet → Prop) : Digraph G.edgeSet where
  Adj e₁ e₂ :=
    adjPairs e₁ e₂ ∧ e₁ ≠ e₂ ∧ (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) ∧ I e₁ < I e₂

/-- Definitional unfolding of `edgeIndexDigraph`. -/
lemma edgeIndexDigraph_def (G : SimpleGraph V) (I : G.edgeSet → ℕ)
    (adjPairs : G.edgeSet → G.edgeSet → Prop) :
    edgeIndexDigraph G I adjPairs =
      { Adj := fun e₁ e₂ ↦
          adjPairs e₁ e₂ ∧ e₁ ≠ e₂ ∧ (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) ∧
            I e₁ < I e₂ } :=
  rfl

/-- `edgeIndexDigraph` always satisfies `IsAdjacentEdgePrecedence G`. -/
theorem isAdjacentEdgePrecedence_edgeIndexDigraph (G : SimpleGraph V) (I : G.edgeSet → ℕ)
    (adjPairs : G.edgeSet → G.edgeSet → Prop) :
    IsAdjacentEdgePrecedence G (edgeIndexDigraph G I adjPairs) :=
  fun _ _ h ↦ ⟨h.2.1, h.2.2.1⟩

/-- Because `I` strictly increases along every directed arc, `edgeIndexDigraph G I adjPairs` is
unconditionally acyclic. -/
theorem isAcyclic_edgeIndexDigraph (G : SimpleGraph V) (I : G.edgeSet → ℕ)
    (adjPairs : G.edgeSet → G.edgeSet → Prop) :
    (edgeIndexDigraph G I adjPairs).IsAcyclic := by
  have hmono : ∀ ⦃a b : G.edgeSet⦄, TransGen (edgeIndexDigraph G I adjPairs).Adj a b →
      I a < I b := by
    intro a b hab
    induction hab with
    | single h => exact h.2.2.2
    | tail _ hbc ih => exact ih.trans hbc.2.2.2
  rw [Digraph.isAcyclic_iff]
  intro e hee
  exact (hmono hee).false

end EdgeIndexGenerator

end Papers.arxiv_2308_03388

