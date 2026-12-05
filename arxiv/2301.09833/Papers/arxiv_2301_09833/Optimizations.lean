module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moshe Y. Vardi, Zhiwei Zhang, "Solving
   Quantum-Inspired Perfect Matching Problems via Tutte's Theorem-Based Hybrid Boolean
   Constraints", arXiv:2301.09833 (v2), https://arxiv.org/abs/2301.09833v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09833.TutteEncoding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5.3.1: Connected-Component Index Symmetry Breaking (`OPT`)

Formalizes the first optimization (`OPT`) from Section 5.3 of Vardi and Zhang
(2023), `arXiv:2301.09833v2`, under standard Lean axioms:

- `TutteOptVar n G` retains only connected-component variables `cc v i` with `i ≤ v`,
  eliminating exactly `n * (n - 1) / 2` variables (`optSavedVars_card`, `tutteOptVar_card`).
- `optRemainingEdges`, `optConnectedComponent`, `optValidComponent`, `optOddConstraints`,
  `optTutteCondition`, `optConstraints`, and `tutteOptEncoding` formalize `TutteEncoding + Opt`.
- `satisfies_tutteEncoding_extendOpt` proves soundness by lifting any `OPT` assignment via
  `extendOpt` to `tutteEncoding`.
- `tutteOptEncoding_satisfies_of_tutteSet` and `tutteOptEncoding_isSatisfiable_iff_not_forallPMVC`
  prove completeness and equisatisfiability with `¬ G.SatisfiesForallPMVC C` by indexing each
  non-empty connected component `A j` by its minimum vertex.

## Source correspondence

- `mainPaper.tex`:
  - Section 5.3.1 (`\label{para:opt}`, `mainPaper.tex:399-408`): `TutteOptVar`,
    `optSavedVars_card`, `tutteOptVar_card`, `optConstraints`, `tutteOptEncoding`,
    `tutteOptEncoding_isSatisfiable_iff_not_forallPMVC`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2301_09833

open Finset PropositionalLogic
open scoped Graph

/-! ### 1. Reduced Variable Set (`TutteOptVar`) and Exact Variable Reduction -/

/-- Variable type for `TutteEncoding + Opt` on vertex set `Fin n`, keeping only component
variables `cc v i` with `i ≤ v`. -/
inductive TutteOptVar (n : ℕ) {β : Type*} {d : ℕ} (G : BicoloredGraph (Fin n) β d) : Type _
  | vc (v : Fin n) (i : Fin d)
  | inTutte (v : Fin n)
  | remEdge (e : E(G.toGraph))
  | cc (v i : Fin n) (hle : i ≤ v)
  | oddComp (i : Fin n)

/-- Decomposition of `Fin n × Fin n` into lower-triangle (`i ≤ v`) and strict upper-triangle
(`v < i`) pairs. -/
def triangleSplitEquiv (n : ℕ) :
    {p : Fin n × Fin n // p.2 ≤ p.1} ⊕ {p : Fin n × Fin n // p.1 < p.2} ≃ Fin n × Fin n where
  toFun
    | .inl p => p.1
    | .inr p => p.1
  invFun p := if h : p.2 ≤ p.1 then .inl ⟨p, h⟩ else .inr ⟨p, lt_of_not_ge h⟩
  left_inv x := by
    rcases x with ⟨⟨v, i⟩, h⟩ | ⟨⟨v, i⟩, h⟩
    · simp [h]
    · have hnot : ¬ i ≤ v := not_le_of_gt h
      simp [hnot]
  right_inv p := by
    by_cases h : p.2 ≤ p.1 <;> simp [h]

private def strictUpperSuccEquiv (n : ℕ) :
    {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2} ≃
      {p : Fin n × Fin n // p.1 < p.2} ⊕ Fin n where
  toFun p :=
    if h : p.1.2.1 < n then
      .inl ⟨(⟨p.1.1.1, lt_trans p.2 h⟩, ⟨p.1.2.1, h⟩), p.2⟩
    else
      .inr ⟨p.1.1.1, by have := p.1.2.2; have := p.2; omega⟩
  invFun
    | .inl q => ⟨(q.1.1.castSucc, q.1.2.castSucc), q.2⟩
    | .inr i => ⟨(i.castSucc, Fin.last n), by simp [Fin.lt_def]⟩
  left_inv p := by
    rcases p with ⟨⟨u, v⟩, huv⟩
    dsimp only
    by_cases hv : v.1 < n
    · simp [hv]
    · have hvn : v.1 = n := by have := v.2; omega
      simp [hvn, Fin.ext_iff]
  right_inv x := by
    rcases x with ⟨⟨u, v⟩, huv⟩ | i
    · simp [v.2]
    · simp

/-- Exact count of removed variables `{p : Fin n × Fin n // p.1 < p.2}` (`n * (n - 1) / 2`). -/
theorem optSavedVars_card (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fintype.card_congr (strictUpperSuccEquiv m), Fintype.card_sum, Fintype.card_fin, ih]
    simp only [Nat.add_one_sub_one]
    rw [show (m + 1) * m = m * (m - 1) + 2 * m by
      cases m with
      | zero => simp
      | succ k => simp only [Nat.add_one_sub_one]; ring]
    rw [Nat.add_mul_div_left _ _ (by omega)]

/-- Decomposition of `TutteOptVar n G` into finite product and sum components. -/
def tutteOptVarEquiv {n : ℕ} {β : Type*} {d : ℕ} (G : BicoloredGraph (Fin n) β d) :
    TutteOptVar n G ≃
      (Fin n × Fin d) ⊕ Fin n ⊕ E(G.toGraph) ⊕ {p : Fin n × Fin n // p.2 ≤ p.1} ⊕ Fin n where
  toFun
    | .vc v i => .inl (v, i)
    | .inTutte v => .inr (.inl v)
    | .remEdge e => .inr (.inr (.inl e))
    | .cc v i h => .inr (.inr (.inr (.inl ⟨(v, i), h⟩)))
    | .oddComp i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl (v, i) => .vc v i
    | .inr (.inl v) => .inTutte v
    | .inr (.inr (.inl e)) => .remEdge e
    | .inr (.inr (.inr (.inl ⟨(v, i), h⟩))) => .cc v i h
    | .inr (.inr (.inr (.inr i))) => .oddComp i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | ⟨⟨_, _⟩, _⟩ | _ <;> rfl

noncomputable instance instFintypeTutteOptVar {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) [Fintype E(G.toGraph)] :
    Fintype (TutteOptVar n G) :=
  Fintype.ofEquiv _ (tutteOptVarEquiv G).symm

/-- Exact variable savings (`mainPaper.tex:399`): `TutteOptVar n G` eliminates `n * (n - 1) / 2`
variables relative to `TutteVar (Fin n) β d G`. -/
theorem tutteOptVar_card {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) [Fintype E(G.toGraph)] :
    Fintype.card (TutteOptVar n G) + n * (n - 1) / 2 =
      Fintype.card (TutteVar (Fin n) β d G) := by
  classical
  rw [Fintype.card_congr (tutteOptVarEquiv G), Fintype.card_congr (tutteVarEquiv _ _ _ G),
    ← optSavedVars_card n]
  have hsplit := Fintype.card_congr (triangleSplitEquiv n)
  rw [Fintype.card_sum] at hsplit
  simp only [Fintype.card_sum]
  omega

/-! ### 2. `OPT` Constraints and Soundness Lifting -/

/-- Canonical embedding of reduced `TutteOptVar n G` variables into `TutteVar (Fin n) β d G`. -/
def optEmbed {n : ℕ} {β : Type*} {d : ℕ} {G : BicoloredGraph (Fin n) β d} :
    TutteOptVar n G → TutteVar (Fin n) β d G
  | .vc v i => .vc v i
  | .inTutte v => .inTutte v
  | .remEdge e => .remEdge e
  | .cc v i _ => .cc v i
  | .oddComp i => .oddComp i

/-- Extend an assignment `τ` on `TutteOptVar n G` to `TutteVar (Fin n) β d G` by setting
out-of-range `cc v i` (`v < i`) to `false`. -/
def extendOpt {n : ℕ} {β : Type*} {d : ℕ} {G : BicoloredGraph (Fin n) β d}
    (τ : TutteOptVar n G → Bool) : TutteVar (Fin n) β d G → Bool
  | .vc v i => τ (.vc v i)
  | .inTutte v => τ (.inTutte v)
  | .remEdge e => τ (.remEdge e)
  | .cc v i => if h : i ≤ v then τ (.cc v i h) else false
  | .oddComp i => τ (.oddComp i)

@[simp]
theorem extendOpt_optEmbed {n : ℕ} {β : Type*} {d : ℕ} {G : BicoloredGraph (Fin n) β d}
    (τ : TutteOptVar n G → Bool) (x : TutteOptVar n G) :
    extendOpt τ (optEmbed x) = τ x := by
  cases x with
  | cc v i h => simp [optEmbed, extendOpt, h]
  | _ => rfl

/-- Reduced `RemainingEdges` constraint over `TutteOptVar n G`. -/
def optRemainingEdges {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) : HybridFormula (TutteOptVar n G) :=
  { c | ∃ (e : E(G.toGraph)) (u v : Fin n), G.toGraph.IsLink e.1 u v ∧
    c = HybridConstraint.prop
      (PropositionalLogic.iff (.var (.remEdge e))
        (.and (.neg (.var (.inTutte u)))
          (.and (.neg (.var (.inTutte v)))
            (.and (.var (.vc u (G.endpointColor e.1 u)))
              (.var (.vc v (G.endpointColor e.1 v))))))) }

/-- Reduced `ConnectedComponent` constraint over `TutteOptVar n G`
(`cc v i` omitted for `i > v`). -/
noncomputable def optConnectedComponent {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) : HybridFormula (TutteOptVar n G) :=
  { c | ∃ (e : E(G.toGraph)) (u v : Fin n), G.toGraph.IsLink e.1 u v ∧
    c = HybridConstraint.prop
      (PropositionalLogic.imp (.var (.remEdge e))
        (conjList ((Finset.univ : Finset (Fin n)).toList.map fun i ↦
          if h₁ : i ≤ v then
            if h₂ : i ≤ u then
              PropositionalLogic.iff (.var (.cc v i h₁)) (.var (.cc u i h₂))
            else .neg (.var (.cc v i h₁))
          else
            if h₂ : i ≤ u then .neg (.var (.cc u i h₂))
            else .top))) }

/-- Reduced `ValidComponent` constraint over `TutteOptVar n G`: `v` lies either in `S` or in a
unique component `i ≤ v`. -/
noncomputable def optValidComponent {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) : HybridFormula (TutteOptVar n G) :=
  { c | ∃ v : Fin n,
    c = HybridConstraint.exactOne
      (((Finset.univ : Finset {i : Fin n // i ≤ v}).toList.map fun i ↦
          TutteOptVar.cc v i.1 i.2) ++ [.inTutte v]) }

/-- Reduced `Odd` constraint over `TutteOptVar n G`, summing only over `v ≥ i`. -/
noncomputable def optOddConstraints {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) : HybridFormula (TutteOptVar n G) :=
  { c | ∃ i : Fin n,
    c = HybridConstraint.iffXor (.oddComp i)
      ((Finset.univ : Finset {v : Fin n // i ≤ v}).toList.map fun v ↦
        TutteOptVar.cc v.1 i v.2) }

/-- Reduced `TutteCondition` constraint over `TutteOptVar n G`. -/
noncomputable def optTutteCondition {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) : HybridFormula (TutteOptVar n G) :=
  { HybridConstraint.pseudoBool
      (((Finset.univ : Finset (Fin n)).toList.map fun i ↦ ((1 : ℤ), TutteOptVar.oddComp i)) ++
       ((Finset.univ : Finset (Fin n)).toList.map fun v ↦ ((-1 : ℤ), TutteOptVar.inTutte v)))
      1 }

/-- `OPT` symmetry-breaking constraints (`mainPaper.tex:405-406`) over `TutteOptVar n G`:
1. `T_v → ⋀_{v ≤ u} ¬ cc_u^v`,
2. `(⋁_{i < v} cc_v^i) → ⋀_{v ≤ u} ¬ cc_u^v`. -/
noncomputable def optConstraints {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) : HybridFormula (TutteOptVar n G) :=
  { c | ∃ v : Fin n,
    c = HybridConstraint.prop
      (PropositionalLogic.imp (.var (.inTutte v))
        (conjList ((Finset.univ : Finset {u : Fin n // v ≤ u}).toList.map fun u ↦
          .neg (.var (.cc u.1 v u.2))))) } ∪
  { c | ∃ v : Fin n,
    c = HybridConstraint.prop
      (PropositionalLogic.imp
        (disjList ((Finset.univ : Finset {i : Fin n // i < v}).toList.map fun i ↦
          .var (.cc v i.1 (le_of_lt i.2))))
        (conjList ((Finset.univ : Finset {u : Fin n // v ≤ u}).toList.map fun u ↦
          .neg (.var (.cc u.1 v u.2))))) }

/-- Full `TutteEncoding + Opt` hybrid Boolean formula on `TutteOptVar n G`. -/
noncomputable def tutteOptEncoding {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) (legalF : HybridFormula (Fin n × Fin d)) :
    HybridFormula (TutteOptVar n G) :=
  HybridFormula.map (fun p ↦ .vc p.1 p.2) (validColoringFormula (Fin n) d) ∪
  HybridFormula.map (fun p ↦ .vc p.1 p.2) legalF ∪
  optRemainingEdges G ∪
  optConnectedComponent G ∪
  optValidComponent G ∪
  optOddConstraints G ∪
  optTutteCondition G ∪
  optConstraints G

theorem tutteOptEncoding_def {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) (legalF : HybridFormula (Fin n × Fin d)) :
    tutteOptEncoding G legalF =
      HybridFormula.map (fun p ↦ .vc p.1 p.2) (validColoringFormula (Fin n) d) ∪
      HybridFormula.map (fun p ↦ .vc p.1 p.2) legalF ∪
      optRemainingEdges G ∪
      optConnectedComponent G ∪
      optValidComponent G ∪
      optOddConstraints G ∪
      optTutteCondition G ∪
      optConstraints G := by
  rfl

/-- Soundness lifting: every solution `τ` of `tutteOptEncoding G legalF` extends via `extendOpt`
to a solution of the vanilla `tutteEncoding G legalF`. -/
theorem satisfies_tutteEncoding_extendOpt {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) {legalF : HybridFormula (Fin n × Fin d)}
    {τ : TutteOptVar n G → Bool}
    (hτ : SatisfiesFormula τ (tutteOptEncoding G legalF)) :
    SatisfiesFormula (extendOpt τ) (tutteEncoding G legalF) := by
  classical
  simp only [tutteOptEncoding, satisfiesFormula_union] at hτ
  rcases hτ with ⟨⟨⟨⟨⟨⟨⟨hval, hleg⟩, hrem⟩, hcc⟩, hvcmp⟩, hodd⟩, htc⟩, _⟩
  rw [tutteEncoding_def]
  simp only [satisfiesFormula_union]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [satisfiesFormula_map] at hval ⊢; exact hval
  · rw [satisfiesFormula_map] at hleg ⊢; exact hleg
  · rw [satisfiesFormula_iff, remainingEdgesConstraints_def]
    rintro k ⟨e, u, v, hlink, rfl⟩
    have hk := (satisfiesFormula_iff.mp hrem) _ ⟨e, u, v, hlink, rfl⟩
    simpa [HybridConstraint.satisfies_prop, eval_iff, eval_var, eval_and, eval_neg,
      extendOpt] using hk
  · rw [satisfiesFormula_iff, connectedComponentConstraints_def]
    rintro k ⟨e, u, v, hlink, rfl⟩
    have hk := (satisfiesFormula_iff.mp hcc) _ ⟨e, u, v, hlink, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Bool.or_eq_true,
      Bool.not_eq_true'] at hk ⊢
    rcases hk with hnot | hall
    · exact .inl hnot
    · right
      rw [eval_conjList_eq_true_iff] at hall ⊢
      rintro _ hmem
      rw [List.mem_map] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      have hi := hall _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩)
      simp only [eval_iff, eval_var, beq_iff_eq]
      by_cases h1 : i ≤ v <;> by_cases h2 : i ≤ u
      · simp only [h1, h2, ↓reduceDIte, eval_iff, eval_var, beq_iff_eq] at hi
        simpa [extendOpt, h1, h2] using hi
      · simp only [h1, h2, ↓reduceDIte, eval_neg, eval_var, Bool.not_eq_true'] at hi
        simp [extendOpt, h1, h2, hi]
      · simp only [h1, h2, ↓reduceDIte, eval_neg, eval_var, Bool.not_eq_true'] at hi
        simp [extendOpt, h1, h2, hi]
      · simp [extendOpt, h1, h2]
  · rw [satisfiesFormula_iff, validComponentConstraints_def]
    rintro k ⟨v, rfl⟩
    have hk := (satisfiesFormula_iff.mp hvcmp) _ ⟨v, rfl⟩
    simp only [HybridConstraint.satisfies_exactK, List.filter_append, List.length_append,
      List.filter_map, List.length_map, Function.comp_def] at hk ⊢
    rw [length_filter_univ_toList (fun i ↦ extendOpt τ (.cc v i))]
    rw [length_filter_univ_toList (fun i : {i : Fin n // i ≤ v} ↦ τ (.cc v i.1 i.2))] at hk
    have hset : (Finset.univ.filter fun i : Fin n ↦ extendOpt τ (.cc v i) = true) =
        (Finset.univ.filter fun i : {i : Fin n // i ≤ v} ↦ τ (.cc v i.1 i.2) = true).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · intro hi
        by_cases hle : i ≤ v
        · exact ⟨hle, by simpa [extendOpt, hle] using hi⟩
        · simp [extendOpt, hle] at hi
      · rintro ⟨hle, hi⟩
        simpa [extendOpt, hle] using hi
    rw [hset, Finset.card_map]
    cases htv : τ (.inTutte v) <;> simpa [extendOpt, htv] using hk
  · rw [satisfiesFormula_iff, oddConstraints_def]
    rintro k ⟨i, rfl⟩
    have hk := (satisfiesFormula_iff.mp hodd) _ ⟨i, rfl⟩
    simp only [HybridConstraint.satisfies_iffXor, List.filter_map, List.length_map,
      Function.comp_def] at hk ⊢
    rw [length_filter_univ_toList (fun v ↦ extendOpt τ (.cc v i))]
    rw [length_filter_univ_toList (fun v : {v : Fin n // i ≤ v} ↦ τ (.cc v.1 i v.2))] at hk
    have hset : (Finset.univ.filter fun v : Fin n ↦ extendOpt τ (.cc v i) = true) =
        (Finset.univ.filter fun v : {v : Fin n // i ≤ v} ↦ τ (.cc v.1 i v.2) = true).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · intro hv
        by_cases hle : i ≤ v
        · exact ⟨hle, by simpa [extendOpt, hle] using hv⟩
        · simp [extendOpt, hle] at hv
      · rintro ⟨hle, hv⟩
        simpa [extendOpt, hle] using hv
    rw [hset, Finset.card_map]
    simpa [extendOpt] using hk
  · rw [satisfiesFormula_iff, tutteConditionConstraints_def]
    rw [satisfiesFormula_iff] at htc
    have htc' := htc _ (Set.mem_singleton _)
    simp only [Set.mem_singleton_iff, forall_eq, HybridConstraint.satisfies_pseudoBool,
      List.map_append, List.sum_append, List.map_map, Function.comp_def] at htc' ⊢
    rw [sum_map_univ_toList (fun i : Fin n ↦ if extendOpt τ (.oddComp i) then (1 : ℤ) else 0),
      sum_map_univ_toList (fun v : Fin n ↦ if extendOpt τ (.inTutte v) then (-1 : ℤ) else 0)]
    rw [sum_map_univ_toList (fun i : Fin n ↦ if τ (.oddComp i) then (1 : ℤ) else 0),
      sum_map_univ_toList (fun v : Fin n ↦ if τ (.inTutte v) then (-1 : ℤ) else 0)] at htc'
    exact htc'

/-! ### 3. Completeness and Equisatisfiability of `tutteOptEncoding` -/

/-- Witness construction for `tutteOptEncoding`: given a legal coloring `c ∈ C` and a Tutte set
`S` for `G_c`, indexing each non-empty component by its minimum vertex produces a satisfying
assignment `τ` of `tutteOptEncoding G legalF` whose `inTutte` indicators match `S`. -/
theorem tutteOptEncoding_satisfies_of_tutteSet {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) {C : Set (Fin n → Fin d)}
    {legalF : HybridFormula (Fin n × Fin d)} (hrep : RepresentsLegalColorings C legalF)
    (c : Fin n → Fin d) (hcC : c ∈ C) (S : Finset (Fin n)) (hS_tutte :
      S.card < oddComponentsCount (G.inducedColorGraph c).toGraph
        (G.inducedColorGraph c).vertexSet_eq_univ S) :
    ∃ τ : TutteOptVar n G → Bool,
      SatisfiesFormula τ (tutteOptEncoding G legalF) ∧
      (∀ v : Fin n, τ (.inTutte v) = true ↔ v ∈ S) := by
  classical
  rw [representsLegalColorings_iff] at hrep
  let Gc := (G.inducedColorGraph c).toGraph
  let hV : V(Gc) = Set.univ := (G.inducedColorGraph c).vertexSet_eq_univ
  let _ : Gc.Loopless := (G.inducedColorGraph c).loopless
  obtain ⟨m, A, hdisjS, hpair, hcov, hconn, hno⟩ := exists_components_deleteVerts Gc hV S
  have hAne : ∀ j : Fin m, (A j).Nonempty := fun j ↦ by
    obtain ⟨x⟩ := (hconn j).nonempty
    have hxA : x.1.1 ∈ A j := by
      simpa [Finset.mem_coe, Finset.mem_map, Subtype.ext_iff, vertexSetEmb_apply] using x.2
    exact ⟨x.1.1, hxA⟩
  let rep : Fin m → Fin n := fun j ↦ (A j).min' (hAne j)
  have hrep_mem : ∀ j : Fin m, rep j ∈ A j := fun j ↦ Finset.min'_mem (A j) (hAne j)
  have hrep_le : ∀ j : Fin m, ∀ v ∈ A j, rep j ≤ v := fun j v hv ↦ Finset.min'_le (A j) v hv
  have hrep_inj : Function.Injective rep := fun j₁ j₂ heq ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (hpair hne) (hrep_mem j₁) (heq ▸ hrep_mem j₂)
  let τ : TutteOptVar n G → Bool
    | .vc v i => decide (c v = i)
    | .inTutte v => decide (v ∈ S)
    | .remEdge e =>
        decide (∀ u v : Fin n, G.toGraph.IsLink e.1 u v →
          u ∉ S ∧ v ∉ S ∧ G.endpointColor e.1 u = c u ∧ G.endpointColor e.1 v = c v)
    | .cc v i _ => decide (∃ j : Fin m, rep j = i ∧ v ∈ A j)
    | .oddComp i => decide (∃ j : Fin m, rep j = i ∧ Odd (A j).card)
  refine ⟨τ, ?_, fun v ↦ by simp [τ]⟩
  simp only [tutteOptEncoding, satisfiesFormula_union]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [satisfiesFormula_map, satisfiesFormula_validColoringFormula_iff]
    exact ⟨c, fun _ _ ↦ rfl⟩
  · rw [satisfiesFormula_map]
    exact (hrep _ c fun _ _ ↦ rfl).mpr hcC
  · rw [satisfiesFormula_iff]
    rintro k ⟨e, u, v, hlink, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_iff, eval_var, eval_and, eval_neg,
      beq_iff_eq]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', τ, decide_eq_true_eq,
      decide_eq_false_iff_not]
    constructor
    · intro hall
      obtain ⟨huS, hvS, hcu, hcv⟩ := hall u v hlink
      exact ⟨huS, hvS, hcu.symm, hcv.symm⟩
    · rintro ⟨huS, hvS, hcu, hcv⟩ x y hxy
      rcases Graph.IsLink.eq_and_eq_or_eq_and_eq hlink hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨huS, hvS, hcu.symm, hcv.symm⟩
      · exact ⟨hvS, huS, hcv.symm, hcu.symm⟩
  · rw [satisfiesFormula_iff]
    rintro k ⟨e, u, v, hlink, rfl⟩
    simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Bool.or_eq_true,
      Bool.not_eq_true']
    by_cases hrem : τ (.remEdge e) = true
    · right
      rw [eval_conjList_eq_true_iff]
      rintro _ hmem
      rw [List.mem_map] at hmem
      obtain ⟨i, _, rfl⟩ := hmem
      obtain ⟨huS, hvS, hcu, hcv⟩ := of_decide_eq_true hrem u v hlink
      rcases hcov u with h | ⟨j₁, hj₁⟩; · exact (huS h).elim
      rcases hcov v with h | ⟨j₂, hj₂⟩; · exact (hvS h).elim
      have hj12 : j₁ = j₂ := by
        by_contra hne
        have hadj : Gc.Adj u v :=
          ⟨e.1, (G.inducedColorGraph_isLink_iff c).mpr ⟨hlink, hcu, hcv⟩⟩
        exact hno hne hj₁ hj₂ hadj
      subst hj12
      by_cases h1 : i ≤ v <;> by_cases h2 : i ≤ u
      · simp only [h1, h2, ↓reduceDIte, eval_iff, eval_var, beq_iff_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [τ, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hji, hvj⟩
          have heq : j = j₁ := by
            by_contra hne; exact Finset.disjoint_left.mp (hpair hne) hvj hj₂
          exact ⟨j₁, heq ▸ hji, hj₁⟩
        · rintro ⟨j, hji, huj⟩
          have heq : j = j₁ := by
            by_contra hne; exact Finset.disjoint_left.mp (hpair hne) huj hj₁
          exact ⟨j₁, heq ▸ hji, hj₂⟩
      · simp only [h1, h2, ↓reduceDIte, eval_neg, eval_var, Bool.not_eq_true', τ,
          decide_eq_false_iff_not]
        rintro ⟨j, rfl, hvj⟩
        have heq : j = j₁ := by
          by_contra hne; exact Finset.disjoint_left.mp (hpair hne) hvj hj₂
        subst heq; exact h2 (hrep_le j u hj₁)
      · simp only [h1, h2, ↓reduceDIte, eval_neg, eval_var, Bool.not_eq_true', τ,
          decide_eq_false_iff_not]
        rintro ⟨j, rfl, huj⟩
        have heq : j = j₁ := by
          by_contra hne; exact Finset.disjoint_left.mp (hpair hne) huj hj₁
        subst heq; exact h1 (hrep_le j v hj₂)
      · simp [h1, h2]
    · left; exact Bool.eq_false_iff.mpr hrem
  · rw [satisfiesFormula_iff]
    rintro k ⟨v, rfl⟩
    simp only [HybridConstraint.satisfies_exactK, List.filter_append, List.length_append,
      List.filter_map, List.length_map, Function.comp_def]
    rw [length_filter_univ_toList (fun i : {i : Fin n // i ≤ v} ↦ τ (.cc v i.1 i.2))]
    rcases hcov v with hvS | ⟨j₀, hj₀⟩
    · have hemp : (Finset.univ.filter fun i : {i : Fin n // i ≤ v} ↦ τ (.cc v i.1 i.2) = true) =
          ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨i, hi⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ, decide_eq_true_eq] at hmem
        obtain ⟨j, _, hvj⟩ := hmem
        exact Finset.disjoint_left.mp (hdisjS j) hvS hvj
      rw [hemp, Finset.card_empty]
      simp [τ, hvS]
    · have hvS : v ∉ S := fun hS ↦ Finset.disjoint_left.mp (hdisjS j₀) hS hj₀
      let i₀ : {i : Fin n // i ≤ v} := ⟨rep j₀, hrep_le j₀ v hj₀⟩
      have hsing : (Finset.univ.filter fun i : {i : Fin n // i ≤ v} ↦
          τ (.cc v i.1 i.2) = true) = {i₀} := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Subtype.ext_iff, τ, decide_eq_true_eq, i₀]
        constructor
        · rintro ⟨j, rfl, hvj⟩
          have heq : j = j₀ := by
            by_contra hne; exact Finset.disjoint_left.mp (hpair hne) hvj hj₀
          exact congrArg rep heq
        · rintro rfl; exact ⟨j₀, rfl, hj₀⟩
      rw [hsing, Finset.card_singleton]
      simp [τ, hvS]
  · rw [satisfiesFormula_iff]
    rintro k ⟨i, rfl⟩
    simp only [HybridConstraint.satisfies_iffXor, List.filter_map, List.length_map,
      Function.comp_def]
    rw [length_filter_univ_toList (fun v : {v : Fin n // i ≤ v} ↦ τ (.cc v.1 i v.2))]
    by_cases hi : ∃ j : Fin m, rep j = i
    · obtain ⟨j, rfl⟩ := hi
      let Aj : Finset {v : Fin n // rep j ≤ v} := Finset.univ.filter fun v ↦ v.1 ∈ A j
      have hAj_card : Aj.card = (A j).card := by
        refine Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ (Finset.mem_filter.mp hv).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦ ?_
        exact ⟨⟨v, hrep_le j v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      have hset : (Finset.univ.filter fun v : {v : Fin n // rep j ≤ v} ↦
          τ (.cc v.1 (rep j) v.2) = true) = Aj := by
        ext ⟨v, hv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Aj, τ, decide_eq_true_eq]
        exact ⟨fun ⟨j', hj', hvj'⟩ ↦ hrep_inj hj' ▸ hvj', fun hvj ↦ ⟨j, rfl, hvj⟩⟩
      rw [hset, hAj_card]
      simp only [τ, decide_eq_true_eq]
      exact ⟨fun ⟨j', hj', hoddj⟩ ↦ hrep_inj hj' ▸ hoddj, fun hoddj ↦ ⟨j, rfl, hoddj⟩⟩
    · have hemp : (Finset.univ.filter fun v : {v : Fin n // i ≤ v} ↦ τ (.cc v.1 i v.2) = true) =
          ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        rintro ⟨v, hv⟩ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ, decide_eq_true_eq] at hmem
        exact hi ⟨hmem.choose, hmem.choose_spec.1⟩
      rw [hemp, Finset.card_empty]
      simp only [τ, decide_eq_true_eq, Nat.not_odd_zero, iff_false]
      rintro ⟨j, hj, _⟩; exact hi ⟨j, hj⟩
  · rw [satisfiesFormula_iff]
    simp only [optTutteCondition, Set.mem_singleton_iff, forall_eq,
      HybridConstraint.satisfies_pseudoBool, List.map_append, List.sum_append, List.map_map,
      Function.comp_def]
    rw [sum_map_univ_toList (fun i : Fin n ↦ if τ (.oddComp i) then (1 : ℤ) else 0),
      sum_map_univ_toList (fun v : Fin n ↦ if τ (.inTutte v) then (-1 : ℤ) else 0)]
    have hodd_card : ((Finset.univ.filter fun i : Fin n ↦ τ (.oddComp i) = true).card : ℤ) =
        ((Finset.univ.filter fun j : Fin m ↦ Odd (A j).card).card : ℤ) := by
      congr 1
      let oddJ : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ Odd (A j).card
      let oddI : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ τ (.oddComp i) = true
      have himg : oddJ.image rep = oddI := by
        ext i
        simp only [oddI, oddJ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          τ, decide_eq_true_eq]
        exact ⟨fun ⟨j, hj, hij⟩ ↦ ⟨j, hij, hj⟩, fun ⟨j, hij, hj⟩ ↦ ⟨j, hj, hij⟩⟩
      change oddI.card = oddJ.card
      rw [← himg, Finset.card_image_of_injective _ hrep_inj]
    have h1 : (∑ i : Fin n, if τ (.oddComp i) = true then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun j : Fin m ↦ Odd (A j).card).card : ℤ) := by
      rw [← hodd_card, int_card_filter_eq_sum Finset.univ (fun i ↦ τ (.oddComp i))]
    have h2 : (∑ v : Fin n, if τ (.inTutte v) = true then (-1 : ℤ) else 0) = -(S.card : ℤ) := by
      have hS_eq : (Finset.univ.filter fun v : Fin n ↦ τ (.inTutte v) = true) = S := by
        ext v; simp [τ]
      rw [← hS_eq, int_card_filter_eq_sum Finset.univ (fun v ↦ τ (.inTutte v)),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      cases τ (.inTutte v) <;> rfl
    have hcount := oddComponentsCount_eq_card_filter_odd_of_components Gc hV hdisjS hpair hcov
      hconn (fun i j hij u hu v hv hadj ↦ hno hij hu hv hadj)
    have hlt_tutte : S.card < oddComponentsCount Gc hV S := hS_tutte
    rw [h1, h2, ← hcount]
    omega
  · rw [optConstraints, satisfiesFormula_union]
    constructor
    · rw [satisfiesFormula_iff]
      rintro k ⟨v, rfl⟩
      simp only [HybridConstraint.satisfies_prop, eval_imp, eval_var, Bool.or_eq_true,
        Bool.not_eq_true']
      by_cases hvS : v ∈ S
      · right
        rw [eval_conjList_eq_true_iff]
        rintro _ hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨u, hu⟩, _, rfl⟩ := hmem
        simp only [eval_neg, eval_var, Bool.not_eq_true', τ, decide_eq_false_iff_not]
        rintro ⟨j, hj, _⟩
        exact Finset.disjoint_left.mp (hdisjS j) hvS (hj ▸ hrep_mem j)
      · left; simp [τ, hvS]
    · rw [satisfiesFormula_iff]
      rintro k ⟨v, rfl⟩
      simp only [HybridConstraint.satisfies_prop, eval_imp, Bool.or_eq_true, Bool.not_eq_true']
      by_cases hlt : ∃ i : {i : Fin n // i < v}, τ (.cc v i.1 (le_of_lt i.2)) = true
      · right
        obtain ⟨⟨i, hiv⟩, hi⟩ := hlt
        simp only [τ, decide_eq_true_eq] at hi
        obtain ⟨j, rfl, hvj⟩ := hi
        rw [eval_conjList_eq_true_iff]
        rintro _ hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨u, hu⟩, _, rfl⟩ := hmem
        simp only [eval_neg, eval_var, Bool.not_eq_true', τ, decide_eq_false_iff_not]
        rintro ⟨j', hj', _⟩
        have hv_mem' : v ∈ A j' := hj' ▸ hrep_mem j'
        have heq : j' = j := by
          by_contra hne; exact Finset.disjoint_left.mp (hpair hne) hv_mem' hvj
        subst heq
        rw [hj'] at hiv
        exact lt_irrefl _ hiv
      · left
        push Not at hlt
        rw [Bool.eq_false_iff]
        intro hdisj
        rw [eval_disjList_eq_true_iff] at hdisj
        obtain ⟨_, hmem, hi⟩ := hdisj
        rw [List.mem_map] at hmem
        obtain ⟨i, _, rfl⟩ := hmem
        simp only [eval_var] at hi
        exact absurd hi (hlt i)

/-- Completeness of `OPT`: if `G` violates `FORALL-PMVC`, then `tutteOptEncoding G legalF` is
satisfiable, indexing each connected component by its minimum vertex. -/
theorem tutteOptEncoding_isSatisfiable_of_not_forallPMVC {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) {C : Set (Fin n → Fin d)}
    {legalF : HybridFormula (Fin n × Fin d)}
    (hrep : RepresentsLegalColorings C legalF) (hnot : ¬ G.SatisfiesForallPMVC C) :
    IsSatisfiableFormula (tutteOptEncoding G legalF) := by
  classical
  rw [BicoloredGraph.satisfiesForallPMVC_iff] at hnot
  push Not at hnot
  obtain ⟨c, hcC, hno_col⟩ := hnot
  let Gc := (G.inducedColorGraph c).toGraph
  let hV : V(Gc) = Set.univ := (G.inducedColorGraph c).vertexSet_eq_univ
  let _ : Gc.Loopless := (G.inducedColorGraph c).loopless
  have hno_pm : ¬ ∃ M : Set E(Gc), Gc.IsPerfectMatching M := by
    rwa [← G.hasPerfectMatchingWithColoring_iff_inducedColorGraph c]
  rw [not_exists_isPerfectMatching_iff_exists_tutteSet Gc hV] at hno_pm
  obtain ⟨S, hS_tutte⟩ := hno_pm
  obtain ⟨τ, hτ, _⟩ := tutteOptEncoding_satisfies_of_tutteSet G hrep c hcC S hS_tutte
  exact isSatisfiableFormula_iff.mpr ⟨τ, hτ⟩

/-- Equisatisfiability of `tutteOptEncoding G legalF` and `¬ G.SatisfiesForallPMVC C` (and hence
with `tutteEncoding G legalF`). -/
theorem tutteOptEncoding_isSatisfiable_iff_not_forallPMVC {n : ℕ} {β : Type*} {d : ℕ}
    (G : BicoloredGraph (Fin n) β d) {C : Set (Fin n → Fin d)}
    {legalF : HybridFormula (Fin n × Fin d)} (hrep : RepresentsLegalColorings C legalF) :
    IsSatisfiableFormula (tutteOptEncoding G legalF) ↔ ¬ G.SatisfiesForallPMVC C := by
  constructor
  · rw [isSatisfiableFormula_iff]
    rintro ⟨τ, hτ⟩
    exact (tutteEncoding_isSatisfiable_iff_not_forallPMVC G hrep).mp
      (isSatisfiableFormula_iff.mpr ⟨extendOpt τ, satisfies_tutteEncoding_extendOpt G hτ⟩)
  · exact tutteOptEncoding_isSatisfiable_of_not_forallPMVC G hrep

end Papers.arxiv_2301_09833
