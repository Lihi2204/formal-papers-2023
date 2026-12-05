module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Khoshbakhtian, Hamidreza Validi,
   Mario Ventresca, Dionne Aleman, "Optimal design of vaccination policies: A case study for
   Newfoundland and Labrador", arXiv:2308.05204, https://arxiv.org/abs/2308.05204. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05204.CombinatorialDCNDP
public import Papers.arxiv_2308_05204.OneDCNDP
public import Papers.arxiv_2308_05204.TwoDCNDP

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples, Network Density, Basic Reproduction Number, and LP Separation

Formalization of the concrete examples and network metrics in `arXiv:2308.05204`:
1. The $3 \times 3$ grid instance (Figure 1): exact 1-hop and 2-hop
   objective evaluations and optimality of deleting the center vertex `4 : Fin 9` (vertex `5` in
   the paper) under budget `b = 1` for combinatorial $k$-DCNDP and both MIP formulations.
2. Network density `graphDensity` (Table `\ref{aggregated_results}`) and the epidemic basic
   reproduction number `basicReproductionNumber` (`\eqref{eq:r0}`), its degree-distribution and
   mean-degree identities, and a 5-vertex witness (`P_3 ⊔ K_2`) proving that $R_0$ is not
   monotonically non-increasing under vertex deletion.
3. A fractional LP separation witness on $C_4$ demonstrating that the aggregated 2-DCNDP
   inequalities (`\eqref{aggregated_ineq}`) do not imply the disaggregated inequalities
   (`\eqref{dcnp01}`) without integrality (`Lemma \ref{implied_ineq}`).

## Main declarations

- Figure 1 ($3 \times 3$ grid): `grid3x3Adj`, `grid3x3Graph`,
  `dcndpObjective_grid3x3Graph_one_empty`, `dcndpObjective_grid3x3Graph_one_center`,
  `isDCNDPOptimal_grid3x3Graph_one`, `isOneDCNDPOptimal_grid3x3Graph`,
  `dcndpObjective_grid3x3Graph_two_empty`, `dcndpObjective_grid3x3Graph_two_center`,
  `isDCNDPOptimal_grid3x3Graph_two`, `isTwoDCNDPDisaggOptimal_grid3x3Graph`,
  `isTwoDCNDPAggIntOptimal_grid3x3Graph`.
- Graph density and basic reproduction number $R_0$: `graphDensity`, `degreeProb`, `meanDegree`,
  `meanSqDegree`, `basicReproductionNumber`, `basicReproductionNumber_eq_meanDeg`,
  `basicReproductionNumber_eq_degreeDist`, `nonMonotoneR0Graph`,
  `basicReproductionNumber_nonMonotoneR0Graph`,
  `basicReproductionNumber_residualGraph_nonMonotoneR0Graph`,
  `exists_basicReproductionNumber_lt_residualGraph`.
- 2-DCNDP fractional LP separation witness: `cycle4Graph`, `cycle4SepPoint`,
  `aggregatedIneqHolds_cycle4SepPoint`, `not_disagg_ineq_cycle4SepPoint`,
  `not_isTwoDCNDPLPRelaxFeasible_cycle4SepPoint`.

## Source correspondence

`main.tex` (`arXiv:2308.05204`):
- Figure 1: `grid3x3Adj`, `grid3x3Graph`,
  `isDCNDPOptimal_grid3x3Graph_one`, `isOneDCNDPOptimal_grid3x3Graph`,
  `isDCNDPOptimal_grid3x3Graph_two`, `isTwoDCNDPDisaggOptimal_grid3x3Graph`,
  `isTwoDCNDPAggIntOptimal_grid3x3Graph`.
- Lemma `\ref{implied_ineq}` (integrality necessity): `cycle4Graph`, `cycle4SepPoint`,
  `aggregatedIneqHolds_cycle4SepPoint`, `not_isTwoDCNDPLPRelaxFeasible_cycle4SepPoint`.
- Table `\ref{aggregated_results}` and Equation `\eqref{eq:r0}`: `graphDensity`, `degreeProb`,
  `meanDegree`, `meanSqDegree`, `basicReproductionNumber`,
  `basicReproductionNumber_eq_degreeDist`, `basicReproductionNumber_eq_meanDeg`,
  `exists_basicReproductionNumber_lt_residualGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2308_05204

open Finset SimpleGraph Set

/-- Local decidability of adjacency in `residualGraph G D` inherited from `G`. -/
local instance instDecidableRelResidualGraphAdj {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    DecidableRel (residualGraph G D).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-! ### Figure 1: The $3 \times 3$ Grid Example -/

/-- Adjacency relation of the $3 \times 3$ grid graph on `{0, ..., 8}` (vertices `1..9` of
Figure 1, with `4 : Fin 9` corresponding to the center vertex `5`). -/
@[reducible] def grid3x3Adj (u v : Fin 9) : Prop :=
  (u.1 / 3 = v.1 / 3 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
  (u.1 % 3 = v.1 % 3 ∧ (u.1 + 3 = v.1 ∨ v.1 + 3 = u.1))

theorem grid3x3Adj_def (u v : Fin 9) :
    grid3x3Adj u v =
      ((u.1 / 3 = v.1 / 3 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) ∨
       (u.1 % 3 = v.1 % 3 ∧ (u.1 + 3 = v.1 ∨ v.1 + 3 = u.1))) := rfl

/-- The $3 \times 3$ grid graph on `Fin 9` with 6 horizontal and 6 vertical edges. -/
def grid3x3Graph : SimpleGraph (Fin 9) where
  Adj := grid3x3Adj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hrow, hstep⟩ | ⟨hcol, hstep⟩
    · exact Or.inl ⟨hrow.symm, hstep.symm⟩
    · exact Or.inr ⟨hcol.symm, hstep.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h1 | h1⟩ | ⟨_, h3 | h3⟩ <;> omega⟩

@[simp]
theorem grid3x3Graph_adj (u v : Fin 9) :
    grid3x3Graph.Adj u v ↔ grid3x3Adj u v := Iff.rfl

instance instDecidableRelGrid3x3Adj : DecidableRel grid3x3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (grid3x3Adj u v))

noncomputable instance instFintypeEdgeSquaredSetGrid3x3 :
    Fintype (edgeSquaredSet grid3x3Graph) :=
  Fintype.ofFinite _

@[reducible] private def grid3x3AdjNat (a b : ℕ) : Prop :=
  (a / 3 = b / 3 ∧ (a + 1 = b ∨ b + 1 = a)) ∨
  (a % 3 = b % 3 ∧ (a + 3 = b ∨ b + 3 = a))

private theorem grid3x3Adj_iff_nat (u v : Fin 9) :
    grid3x3Adj u v ↔ grid3x3AdjNat u.1 v.1 := Iff.rfl

private theorem grid3x3AdjNat_symm {a b : ℕ} (h : grid3x3AdjNat a b) : grid3x3AdjNat b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

private theorem grid3x3AdjNat_irrefl {a : ℕ} (h : grid3x3AdjNat a a) : False := by
  rcases h with ⟨_, h1 | h1⟩ | ⟨_, h3 | h3⟩ <;> omega

private theorem ncard_setOf_sym2_eq_card_range9 (S : Set (Sym2 (Fin 9)))
    (p : ℕ → ℕ → Prop) [DecidableRel p]
    (hiff : ∀ u v : Fin 9, s(u, v) ∈ S ↔ p u.1 v.1)
    (hsymm : ∀ a b, a < 9 → b < 9 → p a b → p b a)
    (hirrefl : ∀ a, a < 9 → ¬ p a a) :
    S.ncard =
      ((Finset.range 9 ×ˢ Finset.range 9).filter
        (fun x : ℕ × ℕ ↦ x.1 < x.2 ∧ p x.1 x.2)).card := by
  let F : Finset (ℕ × ℕ) :=
    (Finset.range 9 ×ˢ Finset.range 9).filter (fun x : ℕ × ℕ ↦ x.1 < x.2 ∧ p x.1 x.2)
  have hS : S =
      (F.attach.image
        (fun x : {x : ℕ × ℕ // x ∈ F} ↦
          let hx := Finset.mem_product.mp (Finset.mem_filter.mp x.2).1
          s((⟨x.1.1, Finset.mem_range.mp hx.1⟩ : Fin 9),
            ⟨x.1.2, Finset.mem_range.mp hx.2⟩)) : Set (Sym2 (Fin 9))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [hiff, Finset.mem_coe, Finset.mem_image]
      refine ⟨fun huv ↦ ?_, ?_⟩
      · have hne : u.1 ≠ v.1 := fun h ↦ hirrefl u.1 u.2 (h ▸ huv)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : (u.1, v.1) ∈ F :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr u.2, Finset.mem_range.mpr v.2⟩,
               hlt, huv⟩
          exact ⟨⟨(u.1, v.1), hmem⟩, Finset.mem_attach _ _, rfl⟩
        · have hmem : (v.1, u.1) ∈ F :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr v.2, Finset.mem_range.mpr u.2⟩,
               hgt, hsymm u.1 v.1 u.2 v.2 huv⟩
          exact ⟨⟨(v.1, u.1), hmem⟩, Finset.mem_attach _ _, Sym2.eq_swap⟩
      · rintro ⟨⟨⟨a, b⟩, hab⟩, -, heq⟩
        obtain ⟨hprod, hlt, hpab⟩ := Finset.mem_filter.mp hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · rw [← hu, ← hv]; exact hpab
        · rw [← hu, ← hv]; exact hsymm a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hpab
  rw [hS, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_attach]
  intro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
  have hlt₁ : a₁ < b₁ := (Finset.mem_filter.mp h₁).2.1
  have hlt₂ : a₂ < b₂ := (Finset.mem_filter.mp h₂).2.1
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha : a₁ = a₂ := congrArg Fin.val h1
    have hb : b₁ = b₂ := congrArg Fin.val h2
    subst ha; subst hb; rfl
  · have ha : a₁ = b₂ := congrArg Fin.val h1
    have hb : b₁ = a₂ := congrArg Fin.val h2
    exfalso; omega

private theorem dcndpObjective_grid3x3Graph_one_eq (D : Finset (Fin 9)) (S : Finset ℕ)
    (hS : ∀ u : Fin 9, u ∈ D ↔ u.1 ∈ S) :
    dcndpObjective grid3x3Graph 1 D =
      ((Finset.range 9 ×ˢ Finset.range 9).filter
        (fun x : ℕ × ℕ ↦ x.1 < x.2 ∧ grid3x3AdjNat x.1 x.2 ∧
          x.1 ∉ S ∧ x.2 ∉ S)).card := by
  rw [dcndpObjective_def]
  refine ncard_setOf_sym2_eq_card_range9
    (kHopConnectedPairs grid3x3Graph D 1)
    (fun a b ↦ grid3x3AdjNat a b ∧ a ∉ S ∧ b ∉ S)
    (fun u v ↦ ?_)
    (fun _ _ _ _ ⟨hadj, haS, hbS⟩ ↦ ⟨grid3x3AdjNat_symm hadj, hbS, haS⟩)
    (fun _ _ ⟨hadj, _, _⟩ ↦ grid3x3AdjNat_irrefl hadj)
  rw [mem_kHopConnectedPairs_one_mk, grid3x3Graph_adj, grid3x3Adj_iff_nat, hS, hS]

private theorem dcndpObjective_grid3x3Graph_two_eq (D : Finset (Fin 9)) (S : Finset ℕ)
    (hS : ∀ u : Fin 9, u ∈ D ↔ u.1 ∈ S) :
    dcndpObjective grid3x3Graph 2 D =
      ((Finset.range 9 ×ˢ Finset.range 9).filter
        (fun x : ℕ × ℕ ↦ x.1 < x.2 ∧ x.1 ≠ x.2 ∧
          x.1 ∉ S ∧ x.2 ∉ S ∧
          (grid3x3AdjNat x.1 x.2 ∨
            ∃ c ∈ Finset.range 9, c ∉ S ∧
              grid3x3AdjNat x.1 c ∧ grid3x3AdjNat x.2 c))).card := by
  rw [dcndpObjective_def]
  refine ncard_setOf_sym2_eq_card_range9
    (kHopConnectedPairs grid3x3Graph D 2)
    (fun a b ↦ a ≠ b ∧ a ∉ S ∧ b ∉ S ∧
      (grid3x3AdjNat a b ∨
        ∃ c ∈ Finset.range 9, c ∉ S ∧ grid3x3AdjNat a c ∧ grid3x3AdjNat b c))
    (fun u v ↦ ?_)
    (fun _ _ _ _ ⟨hne, haS, hbS, hpath⟩ ↦ ⟨hne.symm, hbS, haS, hpath.imp
      grid3x3AdjNat_symm
      (fun ⟨c, hc, hcS, hac, hbc⟩ ↦ ⟨c, hc, hcS, hbc, hac⟩)⟩)
    (fun _ _ ⟨hne, _, _, _⟩ ↦ hne rfl)
  rw [mem_kHopConnectedPairs_two_mk]
  simp only [ne_eq, Fin.ext_iff, hS, grid3x3Graph_adj, grid3x3Adj_iff_nat, Finset.mem_range]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    or_congr_right ⟨fun ⟨w, hw, huw, hvw⟩ ↦ ⟨w.1, w.2, hw, huw, hvw⟩,
      fun ⟨c, hc, hcS, huc, hvc⟩ ↦ ⟨⟨c, hc⟩, hcS, huc, hvc⟩⟩

/-- Before any deletions (`D = ∅`), the $3 \times 3$ grid has 12 1-hop connected pairs. -/
theorem dcndpObjective_grid3x3Graph_one_empty :
    dcndpObjective grid3x3Graph 1 ∅ = 12 := by
  rw [dcndpObjective_grid3x3Graph_one_eq ∅ ∅ (fun _ ↦ by simp)]
  decide

/-- Deleting center vertex `4` (`5` in Figure 1(a)) reduces 1-hop connected pairs from 12 to 8. -/
theorem dcndpObjective_grid3x3Graph_one_center :
    dcndpObjective grid3x3Graph 1 {4} = 8 := by
  rw [dcndpObjective_grid3x3Graph_one_eq {4} {4} (fun u ↦ by simp [Fin.ext_iff])]
  decide

/-- Deleting center vertex `4` is optimal for combinatorial 1-DCNDP on `grid3x3Graph` with
budget `b = 1`. -/
theorem isDCNDPOptimal_grid3x3Graph_one :
    IsDCNDPOptimal grid3x3Graph 1 1 {4} := by
  refine ⟨by simp, fun D' hD' ↦ ?_⟩
  have hcard : D'.card ≤ 1 := by simpa using hD'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · obtain rfl := Finset.card_eq_zero.mp h0
    rw [dcndpObjective_grid3x3Graph_one_center, dcndpObjective_grid3x3Graph_one_empty]
    omega
  · obtain ⟨⟨k, hk⟩, rfl⟩ := Finset.card_eq_one.mp h1
    rw [dcndpObjective_grid3x3Graph_one_center,
      dcndpObjective_grid3x3Graph_one_eq {⟨k, hk⟩} {k} (fun u ↦ by simp [Fin.ext_iff])]
    interval_cases k <;> decide

/-- Deleting center vertex `4` yields an optimal 1-DCNDP MIP solution on `grid3x3Graph` with
budget `b = 1`. -/
theorem isOneDCNDPOptimal_grid3x3Graph :
    IsOneDCNDPOptimal grid3x3Graph 1 (oneDCNDPSolOfFinset grid3x3Graph {4}) :=
  isOneDCNDPOptimal_solOfFinset isDCNDPOptimal_grid3x3Graph_one

/-- Before any deletions (`D = ∅`), the $3 \times 3$ grid has 26 pairs within hop distance 2
(12 edges plus 14 pairs at distance 2; Figure 1(b)'s diagram omits `{1, 7}` and `{3, 5}` through
center vertex `4`). -/
theorem dcndpObjective_grid3x3Graph_two_empty :
    dcndpObjective grid3x3Graph 2 ∅ = 26 := by
  rw [dcndpObjective_grid3x3Graph_two_eq ∅ ∅ (fun _ ↦ by simp)]
  decide

/-- Deleting center vertex `4` (`5` in Figure 1(b)) leaves an 8-cycle with 16 pairs within hop
distance 2. -/
theorem dcndpObjective_grid3x3Graph_two_center :
    dcndpObjective grid3x3Graph 2 {4} = 16 := by
  rw [dcndpObjective_grid3x3Graph_two_eq {4} {4} (fun u ↦ by simp [Fin.ext_iff])]
  decide

/-- Deleting center vertex `4` is optimal for combinatorial 2-DCNDP on `grid3x3Graph` with
budget `b = 1`. -/
theorem isDCNDPOptimal_grid3x3Graph_two :
    IsDCNDPOptimal grid3x3Graph 1 2 {4} := by
  refine ⟨by simp, fun D' hD' ↦ ?_⟩
  have hcard : D'.card ≤ 1 := by simpa using hD'
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · obtain rfl := Finset.card_eq_zero.mp h0
    rw [dcndpObjective_grid3x3Graph_two_center, dcndpObjective_grid3x3Graph_two_empty]
    omega
  · obtain ⟨⟨k, hk⟩, rfl⟩ := Finset.card_eq_one.mp h1
    rw [dcndpObjective_grid3x3Graph_two_center,
      dcndpObjective_grid3x3Graph_two_eq {⟨k, hk⟩} {k} (fun u ↦ by simp [Fin.ext_iff])]
    interval_cases k <;> decide

/-- Deleting center vertex `4` yields an optimal disaggregated 2-DCNDP MIP solution on
`grid3x3Graph` with budget `b = 1`. -/
theorem isTwoDCNDPDisaggOptimal_grid3x3Graph :
    IsTwoDCNDPDisaggOptimal grid3x3Graph 1 (twoDCNDPSolOfFinset grid3x3Graph {4}) :=
  isTwoDCNDPDisaggOptimal_solOfFinset isDCNDPOptimal_grid3x3Graph_two

/-- Deleting center vertex `4` yields an optimal aggregated integer 2-DCNDP MIP solution on
`grid3x3Graph` with budget `b = 1`. -/
theorem isTwoDCNDPAggIntOptimal_grid3x3Graph :
    IsTwoDCNDPAggIntOptimal grid3x3Graph 1 (twoDCNDPSolOfFinset grid3x3Graph {4}) :=
  isTwoDCNDPAggIntOptimal_solOfFinset isDCNDPOptimal_grid3x3Graph_two

/-! ### Graph Density and Basic Reproduction Number $R_0$ -/

/-- Edge density `2 |E| / (|V| (|V| - 1))` of a finite simple graph (Table 1). -/
noncomputable def graphDensity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (2 * (G.edgeFinset.card : ℝ)) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

theorem graphDensity_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    graphDensity G =
      (2 * (G.edgeFinset.card : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := rfl

theorem graphDensity_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 ≤ graphDensity G := by
  rw [graphDensity_def]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr hpos
    exact div_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr h1))

/-- Empirical probability `p_d = |{v ∈ V : deg(v) = d}| / |V|` of degree `d`. -/
noncomputable def degreeProb {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) : ℝ :=
  ((Finset.univ.filter (fun v : V ↦ G.degree v = d)).card : ℝ) / (Fintype.card V : ℝ)

theorem degreeProb_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    degreeProb G d =
      ((Finset.univ.filter (fun v : V ↦ G.degree v = d)).card : ℝ) / (Fintype.card V : ℝ) :=
  rfl

/-- Mean vertex degree `⟨d⟩ = (∑ v, deg(v)) / |V|`. -/
noncomputable def meanDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

theorem meanDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    meanDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- Mean squared vertex degree `⟨d²⟩ = (∑ v, deg(v)²) / |V|`. -/
noncomputable def meanSqDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ) ^ 2) / (Fintype.card V : ℝ)

theorem meanSqDegree_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    meanSqDegree G = (∑ v : V, (G.degree v : ℝ) ^ 2) / (Fintype.card V : ℝ) := rfl

/-- Basic reproduction number `R₀ = T ((∑ v, deg(v)²) / (∑ v, deg(v)) - 1)` (`\eqref{eq:r0}`). -/
noncomputable def basicReproductionNumber {V : Type*} [Fintype V] (T : ℝ)
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  T * ((∑ v : V, (G.degree v : ℝ) ^ 2) / (∑ v : V, (G.degree v : ℝ)) - 1)

theorem basicReproductionNumber_def {V : Type*} [Fintype V] (T : ℝ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    basicReproductionNumber T G =
      T * ((∑ v : V, (G.degree v : ℝ) ^ 2) / (∑ v : V, (G.degree v : ℝ)) - 1) := rfl

/-- Equation `\eqref{eq:r0}`: `R₀ = T (⟨d²⟩ / ⟨d⟩ - 1)` in terms of mean and mean-squared
degrees. -/
theorem basicReproductionNumber_eq_meanDeg {V : Type*} [Fintype V]
    (hV : 0 < Fintype.card V) (T : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    basicReproductionNumber T G = T * (meanSqDegree G / meanDegree G - 1) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hV)
  rw [basicReproductionNumber_def, meanSqDegree_def, meanDegree_def,
    div_div_div_cancel_right₀ hcard]

private theorem sum_degreeProb_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : ℕ → ℝ) :
    ∑ d ∈ Finset.range (Fintype.card V + 1), degreeProb G d * f d =
      (∑ v : V, f (G.degree v)) / (Fintype.card V : ℝ) := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset V),
      G.degree v ∈ Finset.range (Fintype.card V + 1) := fun v _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_lt (G.degree_lt_card_verts v))
  have hfib : ∑ d ∈ Finset.range (Fintype.card V + 1),
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = d), f (G.degree v) =
      ∑ v : V, f (G.degree v) :=
    Finset.sum_fiberwise_of_maps_to hmaps (fun v ↦ f (G.degree v))
  calc
    ∑ d ∈ Finset.range (Fintype.card V + 1), degreeProb G d * f d
      = ∑ d ∈ Finset.range (Fintype.card V + 1),
          (((Finset.univ.filter (fun v : V ↦ G.degree v = d)).card : ℝ) * f d) /
            (Fintype.card V : ℝ) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [degreeProb_def, div_mul_eq_mul_div]
    _ = (∑ d ∈ Finset.range (Fintype.card V + 1),
          ((Finset.univ.filter (fun v : V ↦ G.degree v = d)).card : ℝ) * f d) /
            (Fintype.card V : ℝ) := by
          rw [← Finset.sum_div]
    _ = (∑ d ∈ Finset.range (Fintype.card V + 1),
          ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = d), f (G.degree v)) /
            (Fintype.card V : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hconst : ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = d), f (G.degree v) =
              ∑ _v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = d), f d :=
            Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
    _ = (∑ v : V, f (G.degree v)) / (Fintype.card V : ℝ) := by
          rw [hfib]

/-- Equation `\eqref{eq:r0}`: `R₀` expressed via the empirical degree distribution `p_d`. -/
theorem basicReproductionNumber_eq_degreeDist {V : Type*} [Fintype V]
    (hV : 0 < Fintype.card V) (T : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    basicReproductionNumber T G =
      T * ((∑ d ∈ Finset.range (Fintype.card V + 1), degreeProb G d * (d : ℝ) ^ 2) /
        (∑ d ∈ Finset.range (Fintype.card V + 1), degreeProb G d * (d : ℝ)) - 1) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hV)
  rw [sum_degreeProb_mul G (fun d ↦ (d : ℝ) ^ 2), sum_degreeProb_mul G (fun d ↦ (d : ℝ)),
    div_div_div_cancel_right₀ hcard, basicReproductionNumber_def]

/-- Adjacency relation for `P_3 ⊔ K_2` on `Fin 5` (edges `{0, 1}, {1, 2}` and `{3, 4}`). -/
@[reducible] def nonMonotoneR0Adj (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

/-- The 5-vertex graph `P_3 ⊔ K_2` demonstrating that vertex deletion can increase $R_0$. -/
def nonMonotoneR0Graph : SimpleGraph (Fin 5) where
  Adj := nonMonotoneR0Adj
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

instance instDecidableRelNonMonotoneR0Adj : DecidableRel nonMonotoneR0Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (nonMonotoneR0Adj u v))

/-- On `P_3 ⊔ K_2` (degrees `1, 2, 1, 1, 1`) with `T = 1`, `R₀ = 1 * (8 / 6 - 1) = 1 / 3`. -/
theorem basicReproductionNumber_nonMonotoneR0Graph :
    basicReproductionNumber 1 nonMonotoneR0Graph = 1 / 3 := by
  rw [basicReproductionNumber_def]
  have hsum2 : (∑ v : Fin 5, (nonMonotoneR0Graph.degree v : ℝ) ^ 2) = 8 := by
    have hnat : (∑ v : Fin 5, nonMonotoneR0Graph.degree v ^ 2) = 8 := by decide
    exact_mod_cast hnat
  have hsum1 : (∑ v : Fin 5, (nonMonotoneR0Graph.degree v : ℝ)) = 6 := by
    have hnat : (∑ v : Fin 5, nonMonotoneR0Graph.degree v) = 6 := by decide
    exact_mod_cast hnat
  rw [hsum2, hsum1]
  norm_num

/-- Deleting vertex `3` isolates vertex `4` (degrees `1, 2, 1, 0`), increasing `R₀` to
`1 * (6 / 4 - 1) = 1 / 2`. -/
theorem basicReproductionNumber_residualGraph_nonMonotoneR0Graph :
    basicReproductionNumber 1 (residualGraph nonMonotoneR0Graph {3}) = 1 / 2 := by
  rw [basicReproductionNumber_def]
  have hsum2 :
      (∑ v : {v : Fin 5 // v ∉ ({3} : Finset (Fin 5))},
        ((residualGraph nonMonotoneR0Graph {3}).degree v : ℝ) ^ 2) = 6 := by
    have hnat :
        (∑ v : {v : Fin 5 // v ∉ ({3} : Finset (Fin 5))},
          (residualGraph nonMonotoneR0Graph {3}).degree v ^ 2) = 6 := by decide
    exact_mod_cast hnat
  have hsum1 :
      (∑ v : {v : Fin 5 // v ∉ ({3} : Finset (Fin 5))},
        ((residualGraph nonMonotoneR0Graph {3}).degree v : ℝ)) = 4 := by
    have hnat :
        (∑ v : {v : Fin 5 // v ∉ ({3} : Finset (Fin 5))},
          (residualGraph nonMonotoneR0Graph {3}).degree v) = 4 := by decide
    exact_mod_cast hnat
  rw [hsum2, hsum1]
  norm_num

/-- Non-monotonicity of $R_0$ under vaccination (vertex deletion): removing vertex `3` from
`P_3 ⊔ K_2` strictly increases $R_0$ from `1 / 3` to `1 / 2`. -/
theorem exists_basicReproductionNumber_lt_residualGraph :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (D : Finset (Fin 5)),
      basicReproductionNumber 1 G < basicReproductionNumber 1 (residualGraph G D) := by
  refine ⟨nonMonotoneR0Graph, inferInstance, {3}, ?_⟩
  rw [basicReproductionNumber_nonMonotoneR0Graph,
    basicReproductionNumber_residualGraph_nonMonotoneR0Graph]
  norm_num

/-! ### 2-DCNDP Fractional LP Separation Witness on $C_4$ -/

/-- Adjacency relation for the 4-cycle graph $C_4$ (`0 - 1 - 2 - 3 - 0`) on `Fin 4`. -/
@[reducible] def cycle4Adj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)

/-- The 4-cycle graph $C_4$ (`0 - 1 - 2 - 3 - 0`) on `Fin 4`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj := cycle4Adj
  symm := ⟨by intro u v; revert u v; decide⟩
  loopless := ⟨by intro u; revert u; decide⟩

instance instDecidableRelCycle4Adj : DecidableRel cycle4Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cycle4Adj u v))

/-- Fractional LP point on $C_4$ with `y = (0, 1, 0, 0)`, `x_{0,2} = 1 / 2`, and `x_e = 1` on
all other pairs in `E^2`. -/
noncomputable def cycle4SepPoint : (edgeSquaredSet cycle4Graph → ℝ) × (Fin 4 → ℝ) :=
  (fun e ↦ if e.1 = s(0, 2) then 1 / 2 else 1,
   fun v ↦ if v = 1 then 1 else 0)

theorem mem_sdiff_cycle4Graph_0_2 :
    s((0 : Fin 4), 2) ∈ edgeSquaredSet cycle4Graph \ cycle4Graph.edgeSet := by
  rw [mem_edgeSquaredSet_sdiff_edgeSet_iff]
  exact ⟨by decide, by decide, ⟨1, by decide⟩⟩

theorem three_mem_commonNeighbors_cycle4Graph_0_2 :
    (3 : Fin 4) ∈ cycle4Graph.commonNeighbors 0 2 := by
  decide

/-- The fractional point `cycle4SepPoint` satisfies all aggregated inequalities
(`\eqref{aggregated_ineq}`) on $C_4$. -/
theorem aggregatedIneqHolds_cycle4SepPoint :
    aggregatedIneqHolds cycle4Graph cycle4SepPoint := by
  intro u v h
  rw [mem_edgeSquaredSet_sdiff_edgeSet_iff] at h
  obtain ⟨hne, hnadj, -⟩ := h
  have hcases : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
    clear h
    revert u v hne hnadj
    decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcn : commonNeighborFinset cycle4Graph 0 2 = {1, 3} := by decide
    rw [hcn]
    simp [cycle4SepPoint]
    norm_num
  · have hcn : commonNeighborFinset cycle4Graph 2 0 = {1, 3} := by decide
    have heq : s((2 : Fin 4), 0) = s(0, 2) := Sym2.eq_swap
    rw [hcn]
    simp [cycle4SepPoint, heq]
    norm_num
  · have hcn : commonNeighborFinset cycle4Graph 1 3 = {0, 2} := by decide
    rw [hcn]
    simp [cycle4SepPoint]
  · have hcn : commonNeighborFinset cycle4Graph 3 1 = {0, 2} := by decide
    have heq : s((3 : Fin 4), 1) = s(1, 3) := Sym2.eq_swap
    rw [hcn]
    simp [cycle4SepPoint, heq]

/-- `cycle4SepPoint` violates the disaggregated 2-DCNDP constraint `\eqref{dcnp01}` at pair
`{0, 2}` and common neighbor `3` (`1 - 0 - 0 - 0 ≤ 1 / 2` fails). -/
theorem not_disagg_ineq_cycle4SepPoint :
    ¬ (1 - cycle4SepPoint.2 0 - cycle4SepPoint.2 2 - cycle4SepPoint.2 3 ≤
      cycle4SepPoint.1 ⟨s(0, 2), mem_sdiff_cycle4Graph_0_2.1⟩) := by
  dsimp [cycle4SepPoint]
  norm_num

/-- Consequently, `cycle4SepPoint` is not feasible for the disaggregated 2-DCNDP LP relaxation
with budget `b = 1`, showing that Lemma `\ref{implied_ineq}` requires integrality. -/
theorem not_isTwoDCNDPLPRelaxFeasible_cycle4SepPoint :
    ¬ IsTwoDCNDPLPRelaxFeasible cycle4Graph 1 cycle4SepPoint := by
  intro hlp
  exact not_disagg_ineq_cycle4SepPoint
    (hlp.1 0 2 mem_sdiff_cycle4Graph_0_2 3 three_mem_commonNeighbors_cycle4Graph_0_2)

end Papers.arxiv_2308_05204
