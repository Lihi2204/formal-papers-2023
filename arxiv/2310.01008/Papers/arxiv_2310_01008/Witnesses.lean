module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Dell'Erba, Arthur Dumas, Sven
   Schewe, "An Objective Improvement Approach to Solving Discounted Payoff Games",
   arXiv:2310.01008, https://arxiv.org/abs/2310.01008, DOI:
   https://doi.org/10.4204/EPTCS.390.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01008.Perturbation

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Running Examples and Joint Non-Vacuity Witnesses

This module formalizes the two motivating discounted payoff games from Section 3 (Figure 1,
`sec:outline`) of Dell'Erba, Dumas, and Schewe,
*An Objective Improvement Approach to Solving Discounted Payoff Games* (`arXiv:2310.01008`),
and proves joint non-vacuity of the hypotheses of all main theorems on a concrete non-degenerate
2-vertex game with both minimizer and maximizer vertices, non-uniform discounts, multiple bases,
and an optimal non-terminating basic valuation having no local improvements.

## Main definitions

- `uniformExampleGame`: The Figure 1 game with uniform discount factor $\lambda \in [0, 1)$
  (vertices `0` = Min vertex $a$, `1` = Max vertex $b$).
- `motivatingGame`: The Section 3 non-uniform discount variant (discounts $2/3$ on $(a,a)$ and
  $(b,a)$, and $1/3$ on $(b,b)$), whose LP optimum for the initial self-loop strategy is
  `![0, 0] ≠ gameVal` with no local improvements.

## Main results

- `uniformExampleGame_gameVal`: $\mathrm{val}(a) = \frac{1}{1-\lambda}$ and
  $\mathrm{val}(b) = \frac{\lambda}{1-\lambda}$ (Section 3, Figure 1).
- `joint_witness_main_theorems`: Simultaneous non-vacuity witness on `motivatingGame` inhabiting
  all hypotheses of Observations 1–3, Lemmas 1–4, Theorems 1–4, and Corollaries 1–2.
-/

public section

namespace Papers.arxiv_2310_01008

open DiscountedPayoffGame

/-- The Figure 1 discounted payoff game with uniform discount factor $\lambda \in [0, 1)$:
minimizer vertex `0` ($a$) has self-loop weight `1`; maximizer vertex `1` ($b$) has self-loop
weight `0` and edge `(1, 0)` of weight `0`. -/
def uniformExampleGame (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) : DiscountedPayoffGame (Fin 2) where
  owner v := if v = 0 then .min else .max
  edges := {(0, 0), (1, 1), (1, 0)}
  no_sinks v := by
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  weight e := if e = (0, 0) then 1 else 0
  discount _ := lam
  discount_nonneg _ _ := h0
  discount_lt_one _ _ := h1

/-- Exact game valuation of Figure 1 with uniform discount $\lambda \in [0, 1)$:
$\mathrm{val}(a) = \frac{1}{1-\lambda}$ and $\mathrm{val}(b) = \frac{\lambda}{1-\lambda}$. -/
theorem uniformExampleGame_gameVal (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (uniformExampleGame lam h0 h1).gameVal 0 = 1 / (1 - lam) ∧
    (uniformExampleGame lam h0 h1).gameVal 1 = lam / (1 - lam) := by
  let G := uniformExampleGame lam h0 h1
  let val : Fin 2 → ℝ := ![1 / (1 - lam), lam / (1 - lam)]
  have h1m : 1 - lam ≠ 0 := by linarith
  have h0_eq : val 0 = 1 + lam * val 0 := by
    simp only [val, Matrix.cons_val_zero]
    field_simp [h1m]
    ring
  have h1_eq : val 1 = 0 + lam * val 0 := by
    simp only [val, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [h1m]
    ring
  have h1_ge : 0 + lam * val 1 ≤ val 1 := by
    have hnonneg : 0 ≤ val 1 := div_nonneg h0 (by linarith)
    nlinarith
  have hown0 : G.owner 0 = .min := by simp [G, uniformExampleGame]
  have hown1 : G.owner 1 = .max := by simp [G, uniformExampleGame]
  have hH : G.SatisfiesH val := by
    rw [satisfiesH_iff]
    intro e he
    have he' : e = (0, 0) ∨ e = (1, 1) ∨ e = (1, 0) := by
      simpa [G, uniformExampleGame] using he
    rcases he' with rfl | rfl | rfl
    · rw [G.offset_of_min hown0]
      change (1 + lam * val 0) - val 0 ≥ 0
      linarith
    · rw [G.offset_of_max hown1]
      change val 1 - (0 + lam * val 1) ≥ 0
      linarith
    · rw [G.offset_of_max hown1]
      change val 1 - (0 + lam * val 0) ≥ 0
      linarith
  have hdef : G.DefinesStrategies val := by
    rw [definesStrategies_iff]
    intro v
    fin_cases v
    · refine ⟨0, by simp [G, uniformExampleGame], ?_⟩
      change G.offset val (0, 0) = 0
      rw [G.offset_of_min hown0]
      change (1 + lam * val 0) - val 0 = 0
      linarith
    · refine ⟨0, by simp [G, uniformExampleGame], ?_⟩
      change G.offset val (1, 0) = 0
      rw [G.offset_of_max hown1]
      change val 1 - (0 + lam * val 0) = 0
      linarith
  have hEq : val = G.gameVal := G.eq_gameVal_of_satisfiesH_of_definesStrategies hH hdef
  exact ⟨by rw [← hEq]; rfl, by rw [← hEq]; rfl⟩

/-- The Section 3 non-uniform discount motivating game:
minimizer vertex `0` ($a$) has self-loop `(0, 0)` with weight `1` and discount `2/3`;
maximizer vertex `1` ($b$) has self-loop `(1, 1)` with weight `0` and discount `1/3`, and edge
`(1, 0)` with weight `0` and discount `2/3`. -/
noncomputable def motivatingGame : DiscountedPayoffGame (Fin 2) where
  owner v := if v = 0 then .min else .max
  edges := {(0, 0), (1, 1), (1, 0)}
  no_sinks v := by
    fin_cases v
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
  weight e := if e = (0, 0) then 1 else 0
  discount e := if e = (1, 1) then (1 / 3 : ℝ) else (2 / 3 : ℝ)
  discount_nonneg e _ := by split_ifs <;> norm_num
  discount_lt_one e _ := by split_ifs <;> norm_num

/-- Initial (non-co-optimal) strategy choosing both self-loops: $a \mapsto a$, $b \mapsto b$. -/
def motivatingInitStrategy : motivatingGame.JointStrategy where
  toFun v := v
  mem_edges v := by fin_cases v <;> decide

/-- Co-optimal strategy: $a \mapsto a$, $b \mapsto a$. -/
def motivatingOptStrategy : motivatingGame.JointStrategy where
  toFun _ := 0
  mem_edges v := by fin_cases v <;> decide

/-- The initial basis $\{(b, b), (b, a)\}$ giving valuation $(0, 0)$. -/
def motivatingInitBasis : Finset (Fin 2 × Fin 2) := {(1, 1), (1, 0)}

/-- The optimal basis $\{(a, a), (b, a)\}$ giving valuation $(3, 2)$. -/
def motivatingOptBasis : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}

private lemma motivatingGame_offset_00 (x : Fin 2 → ℝ) :
    motivatingGame.offset x (0, 0) = 1 - (1 / 3 : ℝ) * x 0 := by
  rw [motivatingGame.offset_of_min (by decide)]
  change (1 + (2 / 3 : ℝ) * x 0) - x 0 = _
  ring

private lemma motivatingGame_offset_11 (x : Fin 2 → ℝ) :
    motivatingGame.offset x (1, 1) = (2 / 3 : ℝ) * x 1 := by
  rw [motivatingGame.offset_of_max (by decide)]
  change x 1 - (0 + (1 / 3 : ℝ) * x 1) = _
  ring

private lemma motivatingGame_offset_10 (x : Fin 2 → ℝ) :
    motivatingGame.offset x (1, 0) = x 1 - (2 / 3 : ℝ) * x 0 := by
  rw [motivatingGame.offset_of_max (by decide)]
  change x 1 - (0 + (2 / 3 : ℝ) * x 0) = _
  ring

private lemma motivatingGame_satisfiesH_iff (x : Fin 2 → ℝ) :
    motivatingGame.SatisfiesH x ↔ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ (2 / 3 : ℝ) * x 0 ≤ x 1 := by
  rw [satisfiesH_iff]
  constructor
  · intro h
    have h00 := h (0, 0) (by decide)
    have h11 := h (1, 1) (by decide)
    have h10 := h (1, 0) (by decide)
    rw [motivatingGame_offset_00] at h00
    rw [motivatingGame_offset_11] at h11
    rw [motivatingGame_offset_10] at h10
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ e he
    have he' : e = (0, 0) ∨ e = (1, 1) ∨ e = (1, 0) := by
      simpa [motivatingGame] using he
    rcases he' with rfl | rfl | rfl
    · rw [motivatingGame_offset_00]; linarith
    · rw [motivatingGame_offset_11]; linarith
    · rw [motivatingGame_offset_10]; linarith

theorem motivatingGame_gameVal :
    motivatingGame.gameVal 0 = 3 ∧ motivatingGame.gameVal 1 = 2 := by
  let val : Fin 2 → ℝ := ![3, 2]
  have hH : motivatingGame.SatisfiesH val := by
    rw [motivatingGame_satisfiesH_iff]
    norm_num [val]
  have hdef : motivatingGame.DefinesStrategies val := by
    rw [definesStrategies_iff]
    intro v
    fin_cases v
    · refine ⟨0, by decide, ?_⟩
      change motivatingGame.offset val (0, 0) = 0
      rw [motivatingGame_offset_00]; norm_num [val]
    · refine ⟨0, by decide, ?_⟩
      change motivatingGame.offset val (1, 0) = 0
      rw [motivatingGame_offset_10]; norm_num [val]
  have hEq : val = motivatingGame.gameVal :=
    motivatingGame.eq_gameVal_of_satisfiesH_of_definesStrategies hH hdef
  exact ⟨by rw [← hEq]; rfl, by rw [← hEq]; rfl⟩

theorem motivatingOptStrategy_isCoOptimal : motivatingOptStrategy.IsCoOptimal := by
  rw [isCoOptimal_iff_offset_eq_zero]
  intro v
  obtain ⟨hv0, hv1⟩ := motivatingGame_gameVal
  fin_cases v
  · change motivatingGame.offset motivatingGame.gameVal (0, 0) = 0
    rw [motivatingGame_offset_00, hv0]; norm_num
  · change motivatingGame.offset motivatingGame.gameVal (1, 0) = 0
    rw [motivatingGame_offset_10, hv0, hv1]; norm_num

theorem motivatingInitStrategy_not_isCoOptimal : ¬ motivatingInitStrategy.IsCoOptimal := by
  rw [isCoOptimal_iff_offset_eq_zero]
  intro h
  have h1 := h 1
  change motivatingGame.offset motivatingGame.gameVal (1, 1) = 0 at h1
  rw [motivatingGame_offset_11, motivatingGame_gameVal.2] at h1
  norm_num at h1

theorem motivatingInitBasis_isBasis : motivatingGame.IsBasis motivatingInitBasis := by
  rw [isBasis_iff]
  refine ⟨by decide, by decide, ![0, 0], ?_, ?_⟩
  · intro e he
    have he' : e = (1, 1) ∨ e = (1, 0) := by simpa [motivatingInitBasis] using he
    rcases he' with rfl | rfl
    · rw [motivatingGame_offset_11]; norm_num
    · rw [motivatingGame_offset_10]; norm_num
  · intro x hx
    have h11 := hx (1, 1) (by decide)
    have h10 := hx (1, 0) (by decide)
    rw [motivatingGame_offset_11] at h11
    rw [motivatingGame_offset_10] at h10
    ext v
    fin_cases v
    · simp; linarith
    · simp; linarith

theorem motivatingInitBasis_val :
    motivatingGame.basisVal motivatingInitBasis motivatingInitBasis_isBasis = ![0, 0] := by
  symm
  apply motivatingGame.eq_basisVal_of_offset_eq_zero motivatingInitBasis_isBasis
  intro e he
  have he' : e = (1, 1) ∨ e = (1, 0) := by simpa [motivatingInitBasis] using he
  rcases he' with rfl | rfl
  · rw [motivatingGame_offset_11]; norm_num
  · rw [motivatingGame_offset_10]; norm_num

theorem motivatingGame_isSharp : motivatingGame.IsSharp := by
  rw [isSharp_iff]
  intro b hb hfeas
  have hsub : b ⊆ {(0, 0), (1, 1), (1, 0)} := hb.subset
  have hcard : b.card = 2 := by simpa using hb.card_eq
  -- The three 2-element subsets of the 3 edges: `{(1,1),(1,0)}`, `{(0,0),(1,0)}`, `{(0,0),(1,1)}`.
  have hcases : b = {(1, 1), (1, 0)} ∨ b = {(0, 0), (1, 0)} ∨ b = {(0, 0), (1, 1)} := by
    have hmem : b ∈ ({(0, 0), (1, 1), (1, 0)} : Finset (Fin 2 × Fin 2)).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩
    have hpow : ({(0, 0), (1, 1), (1, 0)} : Finset (Fin 2 × Fin 2)).powersetCard 2 =
        {{(1, 1), (1, 0)}, {(0, 0), (1, 0)}, {(0, 0), (1, 1)}} := by decide
    rw [hpow] at hmem
    simpa using hmem
  rcases hcases with rfl | rfl | rfl
  · have hval : motivatingGame.basisVal {(1, 1), (1, 0)} hb = ![0, 0] := by
      simpa [motivatingInitBasis] using motivatingInitBasis_val
    have hsharp : motivatingGame.sharpEdges (![0, 0] : Fin 2 → ℝ) = {(1, 1), (1, 0)} := by
      ext e
      rw [mem_sharpEdges]
      constructor
      · rintro ⟨he, h0⟩
        have he' : e = (0, 0) ∨ e = (1, 1) ∨ e = (1, 0) := by
          simpa [motivatingGame] using he
        rcases he' with rfl | rfl | rfl
        · rw [motivatingGame_offset_00] at h0; norm_num at h0
        · decide
        · decide
      · intro he
        have he' : e = (1, 1) ∨ e = (1, 0) := by simpa using he
        rcases he' with rfl | rfl
        · exact ⟨by decide, by rw [motivatingGame_offset_11]; norm_num⟩
        · exact ⟨by decide, by rw [motivatingGame_offset_10]; norm_num⟩
    rw [hval, hsharp]
    decide
  · have hval : motivatingGame.basisVal {(0, 0), (1, 0)} hb = ![3, 2] := by
      symm
      apply motivatingGame.eq_basisVal_of_offset_eq_zero hb
      intro e he
      have he' : e = (0, 0) ∨ e = (1, 0) := by simpa using he
      rcases he' with rfl | rfl
      · rw [motivatingGame_offset_00]; norm_num
      · rw [motivatingGame_offset_10]; norm_num
    have hsharp : motivatingGame.sharpEdges (![3, 2] : Fin 2 → ℝ) = {(0, 0), (1, 0)} := by
      ext e
      rw [mem_sharpEdges]
      constructor
      · rintro ⟨he, h0⟩
        have he' : e = (0, 0) ∨ e = (1, 1) ∨ e = (1, 0) := by
          simpa [motivatingGame] using he
        rcases he' with rfl | rfl | rfl
        · decide
        · rw [motivatingGame_offset_11] at h0; norm_num at h0
        · decide
      · intro he
        have he' : e = (0, 0) ∨ e = (1, 0) := by simpa using he
        rcases he' with rfl | rfl
        · exact ⟨by decide, by rw [motivatingGame_offset_00]; norm_num⟩
        · exact ⟨by decide, by rw [motivatingGame_offset_10]; norm_num⟩
    rw [hval, hsharp]
    decide
  · exfalso
    have h00 := motivatingGame.offset_basisVal_of_mem hb (e := (0, 0)) (by decide)
    have h11 := motivatingGame.offset_basisVal_of_mem hb (e := (1, 1)) (by decide)
    rw [motivatingGame_offset_00] at h00
    rw [motivatingGame_offset_11] at h11
    have hH := (motivatingGame_satisfiesH_iff _).mp hfeas
    linarith

theorem motivatingInitVal_isBasicOptimal :
    motivatingGame.IsBasicOptimalVal (fun _ ↦ 1) motivatingInitStrategy ![0, 0] := by
  rw [isBasicOptimalVal_iff]
  refine ⟨?_, motivatingInitBasis, motivatingInitBasis_isBasis, motivatingInitBasis_val.symm⟩
  rw [isOptimalVal_iff]
  refine ⟨(motivatingGame_satisfiesH_iff _).mpr (by norm_num), fun x hx ↦ ?_⟩
  obtain ⟨hx0, hx1, hx10⟩ := (motivatingGame_satisfiesH_iff x).mp hx
  rw [weightedObjFun_one, weightedObjFun_one, objFun_eq_sum, objFun_eq_sum]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change motivatingGame.offset ![0, 0] (0, 0) + motivatingGame.offset ![0, 0] (1, 1) ≤
    motivatingGame.offset x (0, 0) + motivatingGame.offset x (1, 1)
  rw [motivatingGame_offset_00, motivatingGame_offset_11,
    motivatingGame_offset_00, motivatingGame_offset_11]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hsign : 0 ≤ x 0 <;> linarith

theorem motivatingInitVal_hasNoLocalImprovement :
    motivatingGame.HasNoLocalImprovement (fun _ ↦ 1) motivatingInitStrategy ![0, 0] := by
  rw [hasNoLocalImprovement_iff]
  intro v v' he
  rw [weightedOffset_one, weightedOffset_one]
  have he' : (v, v') = (0, 0) ∨ (v, v') = (1, 1) ∨ (v, v') = (1, 0) := by
    simpa [motivatingGame] using he
  rcases he' with h | h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact le_rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact le_rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    change motivatingGame.offset ![0, 0] (1, 1) ≤ motivatingGame.offset ![0, 0] (1, 0)
    rw [motivatingGame_offset_11, motivatingGame_offset_10]
    norm_num

theorem motivatingInitVal_not_definesStrategies :
    ¬ motivatingGame.DefinesStrategies ![0, 0] := by
  rw [definesStrategies_iff]
  intro h
  obtain ⟨v', hv'E, hv'0⟩ := h 0
  have hv' : v' = 0 := by
    have hmem : (0, v') = (0, 0) ∨ (0, v') = (1, 1) ∨ (0, v') = (1, 0) := by
      simpa [motivatingGame] using hv'E
    rcases hmem with h1 | h1 | h1
    · exact (Prod.mk.inj h1).2
    · exact absurd (Prod.mk.inj h1).1 (by decide)
    · exact absurd (Prod.mk.inj h1).1 (by decide)
  subst hv'
  rw [motivatingGame_offset_00] at hv'0
  norm_num at hv'0

/-- **Joint Non-Vacuity Witness**: On the concrete 2-vertex non-uniform DPG `motivatingGame` from
Section 3, ALL hypotheses of the main theorems hold simultaneously:
- `motivatingGame` is sharp and improving;
- `![0, 0]` is an optimal basic feasible valuation for `motivatingInitStrategy`;
- `motivatingInitStrategy` has no local improvements at `![0, 0]`;
- `![0, 0]` does not define strategies for both players;
- `motivatingGame` has a non-co-optimal strategy (`motivatingInitStrategy`) and strictly positive
  gap;
- applying Theorem 2 (`thm_improve_default`) yields a neighbouring valuation and a strictly better
  strategy in `defaultStaleEdgeSet`. -/
theorem joint_witness_main_theorems :
    motivatingGame.IsSharp ∧
    motivatingGame.IsImproving (fun _ ↦ 1) ∧
    motivatingGame.IsBasicOptimalVal (fun _ ↦ 1) motivatingInitStrategy ![0, 0] ∧
    motivatingGame.HasNoLocalImprovement (fun _ ↦ 1) motivatingInitStrategy ![0, 0] ∧
    ¬ motivatingGame.DefinesStrategies ![0, 0] ∧
    (∃ hnc : ∃ σ : motivatingGame.JointStrategy, ¬ σ.IsCoOptimal,
      0 < motivatingGame.gameGap hnc) ∧
    (∃ (val'' : Fin 2 → ℝ) (σ' : motivatingGame.JointStrategy),
      motivatingGame.IsNeighbourVal ![0, 0] val'' ∧
      motivatingGame.IsBetterStrategy (fun _ ↦ 1) σ' motivatingInitStrategy ∧
      motivatingGame.objFun σ' val'' < motivatingGame.objFun motivatingInitStrategy ![0, 0] ∧
      (∀ v : Fin 2,
        (v, σ'.toFun v) ∈ motivatingGame.defaultStaleEdgeSet motivatingInitStrategy ![0, 0])) := by
  have himp : motivatingGame.IsImproving (fun _ ↦ 1) :=
    motivatingGame.isImproving_of_isSharp motivatingGame_isSharp (fun _ _ ↦ zero_lt_one)
  have hnc : ∃ σ : motivatingGame.JointStrategy, ¬ σ.IsCoOptimal :=
    ⟨motivatingInitStrategy, motivatingInitStrategy_not_isCoOptimal⟩
  refine ⟨motivatingGame_isSharp, himp, motivatingInitVal_isBasicOptimal,
    motivatingInitVal_hasNoLocalImprovement, motivatingInitVal_not_definesStrategies,
    ⟨hnc, motivatingGame.gameGap_pos hnc⟩, ?_⟩
  exact motivatingGame.thm_improve_default himp motivatingInitVal_isBasicOptimal
    motivatingInitVal_hasNoLocalImprovement motivatingInitVal_not_definesStrategies

end Papers.arxiv_2310_01008
