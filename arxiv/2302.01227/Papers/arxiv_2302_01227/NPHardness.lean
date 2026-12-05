module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2302_01227.VimaxReduction
public import PaperLib.Computability.Complexity.CookLevin.Reduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# NP-Hardness of the All-Pairs Vitality-Maximization (VIMAX) Problem

Completes the Karp reduction correctness (`threeSATToVimax_mem_iff`), polynomial-time
computability (`computableInPolyTime_threeSATToVimax`), and Theorem 1 (,
proved in Appendix A, ) showing unconditional $\mathrm{NP}$-hardness of
VIMAX (`vimaxLanguage_isNPHard`).

## Main declarations

- **3-SAT to VIMAX reduction correctness**: `threeSATToVimax_mem_iff`.
- **Polynomial-time reduction & $\mathrm{NP}$-hardness**:
  `computableInPolyTime_threeSATToVimax`, `polyTimeManyOneReducible_threeSAT_vimax`,
  `vimaxLanguage_isNPHard`, `threeSATToVimax_satWitness_mem`,
  `threeSATToVimax_unsatWitness_not_mem`, `exists_mem_and_not_mem_vimaxLanguage`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Section 3.2, lines 341–348,
  and Appendix A, , lines 730–794, Figure `np_proof.png`):
  - Reduction soundness and completeness (lines 775–792): `threeSATToVimax_mem_iff`.
  - Polynomial-time computability & Theorem 1 (, lines 341–343 & 734–736):
    `computableInPolyTime_threeSATToVimax`, `polyTimeManyOneReducible_threeSAT_vimax`,
    `vimaxLanguage_isNPHard`.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset
open scoped Papers.arxiv_2302_01227

/-! ### 1. Walk-Sum Flow Constructions and Reduction Soundness/Completeness -/

section ReductionProof

private abbrev edge {V : Type*} (u w : V) : UnitHom V u w := .edge

private lemma notMem_union_singleton {α : Type*} {S : Set α} {k x : α}
    (hxS : x ∉ S) (hxk : x ≠ k) : x ∉ S ∪ {k} := by simp [hxS, hxk]

private lemma sigma_edge_eq_iff {V : Type*} (u w a b : V) :
    (⟨u, w, edge u w⟩ : Σ x y, UnitHom V x y) = ⟨a, b, edge a b⟩ ↔ u = a ∧ w = b := by
  constructor
  · rintro ⟨rfl, rfl, _⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma ite_eq_zero_of_val_ne {n : ℕ} {u₁ u₂ w₁ w₂ : Fin n} {q : ℤ}
    (h : u₁.1 ≠ u₂.1 ∨ w₁.1 ≠ w₂.1) :
    (if u₁ = u₂ ∧ w₁ = w₂ then q else 0) = 0 := by
  rw [ite_eq_right]
  rintro ⟨hu, hw⟩
  exact h.elim (fun hu' ↦ hu' (congrArg Fin.val hu)) (fun hw' ↦ hw' (congrArg Fin.val hw))

private abbrev redStep {Φ : Computability.ThreeSATInstance} (a b : Fin (vimaxRedNV Φ)) :
    ArrowWalk (UnitHom (Fin (vimaxRedNV Φ))) a b :=
  ArrowWalk.cons (s := a) (t := a) (x := b) (ArrowWalk.nil a) (edge a b)

private lemma walkAssignment_step {Φ : Computability.ThreeSATInstance}
    (a b u w : Fin (vimaxRedNV Φ)) (q : ℤ) :
    walkAssignment (redStep a b) q (edge u w) = if u = a ∧ w = b then q else 0 := by
  rw [walkAssignment_apply]
  simp only [redStep, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
    List.count_singleton, beq_iff_eq, sigma_edge_eq_iff]
  by_cases hua : u = a
  · subst hua
    by_cases hwb : w = b
    · subst hwb; simp
    · simp [Ne.symm hwb, hwb]
  · simp [Ne.symm hua, hua]

private lemma walkAssignment_comp {V : Type*} {x y z : V}
    (p₁ : ArrowWalk (UnitHom V) x y) (p₂ : ArrowWalk (UnitHom V) y z)
    (q : ℤ) {u w : V} (e : UnitHom V u w) :
    walkAssignment (p₁.comp p₂) q e = walkAssignment p₁ q e + walkAssignment p₂ q e := by
  simp only [walkAssignment_apply, ArrowWalk.arrows_comp, List.count_append, add_nsmul]

private def redWalk3 (Φ : Computability.ThreeSATInstance) (x₁ x₂ : Fin (vimaxRedNV Φ)) :
    ArrowWalk (UnitHom (Fin (vimaxRedNV Φ))) (redD1 Φ) (redD2 Φ) :=
  ((redStep (redD1 Φ) x₁).comp (redStep x₁ x₂)).comp (redStep x₂ (redD2 Φ))

private lemma walkAssignment_redWalk3 (Φ : Computability.ThreeSATInstance)
    (x₁ x₂ u w : Fin (vimaxRedNV Φ)) (q : ℤ) :
    walkAssignment (redWalk3 Φ x₁ x₂) q (edge u w) =
      (if u = redD1 Φ ∧ w = x₁ then q else 0) +
      (if u = x₁ ∧ w = x₂ then q else 0) +
      (if u = x₂ ∧ w = redD2 Φ then q else 0) := by
  simp only [redWalk3, walkAssignment_comp, walkAssignment_step]

private lemma walkAssignment_redWalk3_e1 {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h2 : (redD1 Φ).1 ≠ x₁.1 ∨ x₁.1 ≠ x₂.1)
    (h3 : (redD1 Φ).1 ≠ x₂.1 ∨ x₁.1 ≠ (redD2 Φ).1) :
    walkAssignment (redWalk3 Φ x₁ x₂) q (edge (redD1 Φ) x₁) = q := by
  rw [walkAssignment_redWalk3, ite_eq_zero_of_val_ne h2, ite_eq_zero_of_val_ne h3]; simp

private lemma walkAssignment_redWalk3_e2 {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h1 : x₁.1 ≠ (redD1 Φ).1 ∨ x₂.1 ≠ x₁.1)
    (h3 : x₁.1 ≠ x₂.1 ∨ x₂.1 ≠ (redD2 Φ).1) :
    walkAssignment (redWalk3 Φ x₁ x₂) q (edge x₁ x₂) = q := by
  rw [walkAssignment_redWalk3, ite_eq_zero_of_val_ne h1, ite_eq_zero_of_val_ne h3]; simp

private lemma walkAssignment_redWalk3_e3 {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h1 : x₂.1 ≠ (redD1 Φ).1 ∨ (redD2 Φ).1 ≠ x₁.1)
    (h2 : x₂.1 ≠ x₁.1 ∨ (redD2 Φ).1 ≠ x₂.1) :
    walkAssignment (redWalk3 Φ x₁ x₂) q (edge x₂ (redD2 Φ)) = q := by
  rw [walkAssignment_redWalk3, ite_eq_zero_of_val_ne h1, ite_eq_zero_of_val_ne h2]; simp

private lemma walkAssignment_redWalk3_zero {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ u w : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h1 : u.1 ≠ (redD1 Φ).1 ∨ w.1 ≠ x₁.1)
    (h2 : u.1 ≠ x₁.1 ∨ w.1 ≠ x₂.1)
    (h3 : u.1 ≠ x₂.1 ∨ w.1 ≠ (redD2 Φ).1) :
    walkAssignment (redWalk3 Φ x₁ x₂) q (edge u w) = 0 := by
  rw [walkAssignment_redWalk3, ite_eq_zero_of_val_ne h1, ite_eq_zero_of_val_ne h2,
    ite_eq_zero_of_val_ne h3, add_zero, add_zero]

private def redWalk5 (Φ : Computability.ThreeSATInstance) (x₁ x₂ x₃ : Fin (vimaxRedNV Φ)) :
    ArrowWalk (UnitHom (Fin (vimaxRedNV Φ))) (redD1 Φ) (redD2 Φ) :=
  ((((redStep (redD1 Φ) x₁).comp (redStep x₁ x₂)).comp (redStep x₂ x₃)).comp
    (redStep x₃ (redK Φ))).comp (redStep (redK Φ) (redD2 Φ))

private lemma walkAssignment_redWalk5 (Φ : Computability.ThreeSATInstance)
    (x₁ x₂ x₃ u w : Fin (vimaxRedNV Φ)) (q : ℤ) :
    walkAssignment (redWalk5 Φ x₁ x₂ x₃) q (edge u w) =
      (if u = redD1 Φ ∧ w = x₁ then q else 0) +
      (if u = x₁ ∧ w = x₂ then q else 0) +
      (if u = x₂ ∧ w = x₃ then q else 0) +
      (if u = x₃ ∧ w = redK Φ then q else 0) +
      (if u = redK Φ ∧ w = redD2 Φ then q else 0) := by
  simp only [redWalk5, walkAssignment_comp, walkAssignment_step]

private lemma walkAssignment_redWalk5_e1 {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ x₃ : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h2 : (redD1 Φ).1 ≠ x₁.1 ∨ x₁.1 ≠ x₂.1)
    (h3 : (redD1 Φ).1 ≠ x₂.1 ∨ x₁.1 ≠ x₃.1)
    (h4 : (redD1 Φ).1 ≠ x₃.1 ∨ x₁.1 ≠ (redK Φ).1)
    (h5 : (redD1 Φ).1 ≠ (redK Φ).1 ∨ x₁.1 ≠ (redD2 Φ).1) :
    walkAssignment (redWalk5 Φ x₁ x₂ x₃) q (edge (redD1 Φ) x₁) = q := by
  rw [walkAssignment_redWalk5, ite_eq_zero_of_val_ne h2, ite_eq_zero_of_val_ne h3,
    ite_eq_zero_of_val_ne h4, ite_eq_zero_of_val_ne h5]; simp

private lemma walkAssignment_redWalk5_e2 {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ x₃ : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h1 : x₁.1 ≠ (redD1 Φ).1 ∨ x₂.1 ≠ x₁.1)
    (h3 : x₁.1 ≠ x₂.1 ∨ x₂.1 ≠ x₃.1)
    (h4 : x₁.1 ≠ x₃.1 ∨ x₂.1 ≠ (redK Φ).1)
    (h5 : x₁.1 ≠ (redK Φ).1 ∨ x₂.1 ≠ (redD2 Φ).1) :
    walkAssignment (redWalk5 Φ x₁ x₂ x₃) q (edge x₁ x₂) = q := by
  rw [walkAssignment_redWalk5, ite_eq_zero_of_val_ne h1, ite_eq_zero_of_val_ne h3,
    ite_eq_zero_of_val_ne h4, ite_eq_zero_of_val_ne h5]; simp

private lemma walkAssignment_redWalk5_e3 {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ x₃ : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h1 : x₂.1 ≠ (redD1 Φ).1 ∨ x₃.1 ≠ x₁.1)
    (h2 : x₂.1 ≠ x₁.1 ∨ x₃.1 ≠ x₂.1)
    (h4 : x₂.1 ≠ x₃.1 ∨ x₃.1 ≠ (redK Φ).1)
    (h5 : x₂.1 ≠ (redK Φ).1 ∨ x₃.1 ≠ (redD2 Φ).1) :
    walkAssignment (redWalk5 Φ x₁ x₂ x₃) q (edge x₂ x₃) = q := by
  rw [walkAssignment_redWalk5, ite_eq_zero_of_val_ne h1, ite_eq_zero_of_val_ne h2,
    ite_eq_zero_of_val_ne h4, ite_eq_zero_of_val_ne h5]; simp

private lemma walkAssignment_redWalk5_e4 {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ x₃ : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h1 : x₃.1 ≠ (redD1 Φ).1 ∨ (redK Φ).1 ≠ x₁.1)
    (h2 : x₃.1 ≠ x₁.1 ∨ (redK Φ).1 ≠ x₂.1)
    (h3 : x₃.1 ≠ x₂.1 ∨ (redK Φ).1 ≠ x₃.1)
    (h5 : x₃.1 ≠ (redK Φ).1 ∨ (redK Φ).1 ≠ (redD2 Φ).1) :
    walkAssignment (redWalk5 Φ x₁ x₂ x₃) q (edge x₃ (redK Φ)) = q := by
  rw [walkAssignment_redWalk5, ite_eq_zero_of_val_ne h1, ite_eq_zero_of_val_ne h2,
    ite_eq_zero_of_val_ne h3, ite_eq_zero_of_val_ne h5]; simp

private lemma walkAssignment_redWalk5_e5 {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ x₃ : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h1 : (redK Φ).1 ≠ (redD1 Φ).1 ∨ (redD2 Φ).1 ≠ x₁.1)
    (h2 : (redK Φ).1 ≠ x₁.1 ∨ (redD2 Φ).1 ≠ x₂.1)
    (h3 : (redK Φ).1 ≠ x₂.1 ∨ (redD2 Φ).1 ≠ x₃.1)
    (h4 : (redK Φ).1 ≠ x₃.1 ∨ (redD2 Φ).1 ≠ (redK Φ).1) :
    walkAssignment (redWalk5 Φ x₁ x₂ x₃) q (edge (redK Φ) (redD2 Φ)) = q := by
  rw [walkAssignment_redWalk5, ite_eq_zero_of_val_ne h1, ite_eq_zero_of_val_ne h2,
    ite_eq_zero_of_val_ne h3, ite_eq_zero_of_val_ne h4]; simp

private lemma walkAssignment_redWalk5_zero {Φ : Computability.ThreeSATInstance}
    {x₁ x₂ x₃ u w : Fin (vimaxRedNV Φ)} {q : ℤ}
    (h1 : u.1 ≠ (redD1 Φ).1 ∨ w.1 ≠ x₁.1)
    (h2 : u.1 ≠ x₁.1 ∨ w.1 ≠ x₂.1)
    (h3 : u.1 ≠ x₂.1 ∨ w.1 ≠ x₃.1)
    (h4 : u.1 ≠ x₃.1 ∨ w.1 ≠ (redK Φ).1)
    (h5 : u.1 ≠ (redK Φ).1 ∨ w.1 ≠ (redD2 Φ).1) :
    walkAssignment (redWalk5 Φ x₁ x₂ x₃) q (edge u w) = 0 := by
  rw [walkAssignment_redWalk5, ite_eq_zero_of_val_ne h1, ite_eq_zero_of_val_ne h2,
    ite_eq_zero_of_val_ne h3, ite_eq_zero_of_val_ne h4, ite_eq_zero_of_val_ne h5]; simp

private lemma exists_sat_lit_node {Φ : Computability.ThreeSATInstance}
    {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ)
    (j : Fin Φ.clauses.length) :
    ∃ (i : Fin Φ.numVars) (pol : Bool),
      clauseHasLit Φ j.1 i.1 pol = true ∧ τ i = pol := by
  have hc := hτ (Φ.clauses[j.1]'j.2) (List.getElem_mem j.2)
  rcases Computability.ThreeSATClause.satisfies_iff.mp hc with h1 | h2 | h3
  · exact ⟨_, _, (clauseHasLit_iff j.2 _ _).mpr (Or.inl rfl), h1⟩
  · exact ⟨_, _, (clauseHasLit_iff j.2 _ _).mpr (Or.inr (Or.inl rfl)), h2⟩
  · exact ⟨_, _, (clauseHasLit_iff j.2 _ _).mpr (Or.inr (Or.inr rfl)), h3⟩

private def satDelSet (Φ : Computability.ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    Finset (Fin (vimaxRedNV Φ)) :=
  ((univ.filter fun i : Fin Φ.numVars ↦ τ i = false).image (redVarT Φ)) ∪
  ((univ.filter fun i : Fin Φ.numVars ↦ τ i = true).image (redVarF Φ))

private lemma notMem_satDelSet_of_ne (Φ : Computability.ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    {x : Fin (vimaxRedNV Φ)} (hx : ∀ i : Fin Φ.numVars, x ≠ redVarT Φ i ∧ x ≠ redVarF Φ i) :
    x ∉ satDelSet Φ τ := by
  simp only [satDelSet, mem_union, mem_image, mem_filter, mem_univ, true_and, not_or,
    not_exists, not_and]
  exact ⟨fun i _ h ↦ (hx i).1 h.symm, fun i _ h ↦ (hx i).2 h.symm⟩

private lemma redVarT_mem_satDelSet_iff (Φ : Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars) :
    redVarT Φ i ∈ satDelSet Φ τ ↔ τ i = false := by
  simp only [satDelSet, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨i', hi', h⟩ | ⟨i', _, h⟩)
    · obtain rfl : i' = i := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      exact hi'
    · exact absurd (congrArg Fin.val h) (by simp; omega)
  · intro h; exact Or.inl ⟨i, h, rfl⟩

private lemma redVarF_mem_satDelSet_iff (Φ : Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) (i : Fin Φ.numVars) :
    redVarF Φ i ∈ satDelSet Φ τ ↔ τ i = true := by
  simp only [satDelSet, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨i', _, h⟩ | ⟨i', hi', h⟩)
    · exact absurd (congrArg Fin.val h) (by simp; omega)
    · obtain rfl : i' = i := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
      exact hi'
  · intro h; exact Or.inr ⟨i, h, rfl⟩

private lemma maxFlowVal_capSK_ge (Φ : Computability.ThreeSATInstance)
    (S : Finset (Fin (vimaxRedNV Φ))) (hd1S : redD1 Φ ∉ S) (hd2S : redD2 Φ ∉ S) :
    (∑ i : Fin Φ.numVars,
      ((if redVarA Φ i ∉ S ∧ redVarT Φ i ∉ S then (1 : ℤ) else 0) +
       (if redVarA Φ i ∉ S ∧ redVarF Φ i ∉ S then (1 : ℤ) else 0))) ≤
      maxFlowVal (deleteVertsCap (deleteVertsCap (redCap Φ)
        (S : Set (Fin (vimaxRedNV Φ)))) {redK Φ}) (redD1 Φ) (redD2 Φ) := by
  let capSK := deleteVertsCap (deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ)))) {redK Φ}
  have hcapSK : 0 ≤ capSK := deleteVertsCap_nonneg (deleteVertsCap_nonneg (redCap_nonneg Φ) _) _
  let survT (i : Fin Φ.numVars) : Bool := decide (redVarA Φ i ∉ S ∧ redVarT Φ i ∉ S)
  let survF (i : Fin Φ.numVars) : Bool := decide (redVarA Φ i ∉ S ∧ redVarF Φ i ∉ S)
  have hd1SK := notMem_union_singleton (k := redK Φ) hd1S (redVal_ne (by simp))
  have hd2SK := notMem_union_singleton (k := redK Φ) hd2S (redVal_ne (by simp))
  let idxSK := Fin Φ.numVars ⊕ Fin Φ.numVars
  let pSK : idxSK → ArrowWalk (UnitHom (Fin (vimaxRedNV Φ))) (redD1 Φ) (redD2 Φ)
    | .inl i => redWalk3 Φ (redVarA Φ i) (redVarT Φ i)
    | .inr i => redWalk3 Φ (redVarA Φ i) (redVarF Φ i)
  let qSK : idxSK → ℤ
    | .inl i => if survT i then 1 else 0
    | .inr i => if survF i then 1 else 0
  have hsumEq : (∑ i : Fin Φ.numVars,
      ((if redVarA Φ i ∉ S ∧ redVarT Φ i ∉ S then (1 : ℤ) else 0) +
       (if redVarA Φ i ∉ S ∧ redVarF Φ i ∉ S then (1 : ℤ) else 0))) = ∑ r : idxSK, qSK r := by
    rw [Fintype.sum_sum_type, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only [qSK, survT, survF]; simp
  rw [hsumEq]
  refine le_maxFlowVal_of_walkSum hcapSK (redVal_ne (by simp))
    univ pSK qSK (fun r _ ↦ by rcases r with i | i <;> dsimp [qSK] <;> split_ifs <;> omega)
    fun u w ↦ ?_
  rw [Fintype.sum_sum_type, ← sum_add_distrib]
  let term (i : Fin Φ.numVars) : ℤ :=
    walkAssignment (pSK (.inl i)) (qSK (.inl i)) (edge u w) +
    walkAssignment (pSK (.inr i)) (qSK (.inr i)) (edge u w)
  have htermLe : ∀ i : Fin Φ.numVars, term i ≤ capSK (edge u w) := by
    intro i; dsimp only [term, pSK, qSK]
    by_cases h1 : u = redD1 Φ ∧ w = redVarA Φ i
    · rcases h1 with ⟨rfl, rfl⟩
      rw [walkAssignment_redWalk3_e1 (Or.inl (by simp; omega)) (Or.inl (by simp)),
        walkAssignment_redWalk3_e1 (Or.inl (by simp; omega)) (Or.inl (by simp))]
      by_cases haS : redVarA Φ i ∈ S
      · have hstF : survT i = false := by simp [survT, haS]
        have hsfF : survF i = false := by simp [survF, haS]
        simp only [hstF, hsfF, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact hcapSK _ _ (edge _ _)
      · have haSK := notMem_union_singleton (k := redK Φ) haS (redVal_ne (by simp; omega))
        dsimp only [capSK]
        rw [deleteVertsCap_deleteVertsCap, deleteVertsCap_red_of_notMem hd1SK haSK,
          cap_eval_d1_varA]
        norm_num; split_ifs <;> omega
    · by_cases h2 : u = redVarA Φ i ∧ w = redVarT Φ i
      · rcases h2 with ⟨rfl, rfl⟩
        rw [walkAssignment_redWalk3_e2 (Or.inl (by simp)) (Or.inr (by simp)),
          walkAssignment_redWalk3_zero (Or.inl (by simp)) (Or.inr (by simp))
            (Or.inl (by simp))]
        by_cases hst : survT i = true
        · have hst' : redVarA Φ i ∉ S ∧ redVarT Φ i ∉ S := by simpa [survT] using hst
          have haSK := notMem_union_singleton (k := redK Φ) hst'.1 (redVal_ne (by simp; omega))
          have htSK := notMem_union_singleton (k := redK Φ) hst'.2 (redVal_ne (by simp))
          simp only [hst, ↓reduceIte, add_zero]
          dsimp only [capSK]
          rw [deleteVertsCap_deleteVertsCap, deleteVertsCap_red_of_notMem haSK htSK,
            cap_eval_varA_varT]
          norm_num
        · have hstF : survT i = false := Bool.eq_false_iff.mpr hst
          simp only [hstF, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact hcapSK _ _ (edge _ _)
      · by_cases h3 : u = redVarA Φ i ∧ w = redVarF Φ i
        · rcases h3 with ⟨rfl, rfl⟩
          rw [walkAssignment_redWalk3_zero (Or.inl (by simp)) (Or.inr (by simp))
              (Or.inl (by simp)),
            walkAssignment_redWalk3_e2 (Or.inl (by simp)) (Or.inr (by simp))]
          by_cases hsf : survF i = true
          · have hsf' : redVarA Φ i ∉ S ∧ redVarF Φ i ∉ S := by simpa [survF] using hsf
            have haSK := notMem_union_singleton (k := redK Φ) hsf'.1 (redVal_ne (by simp; omega))
            have hfSK := notMem_union_singleton (k := redK Φ) hsf'.2 (redVal_ne (by simp))
            simp only [hsf, ↓reduceIte, zero_add]
            dsimp only [capSK]
            rw [deleteVertsCap_deleteVertsCap, deleteVertsCap_red_of_notMem haSK hfSK,
              cap_eval_varA_varF]
            norm_num
          · have hsfF : survF i = false := Bool.eq_false_iff.mpr hsf
            simp only [hsfF, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact hcapSK _ _ (edge _ _)
        · by_cases h4 : u = redVarT Φ i ∧ w = redD2 Φ
          · rcases h4 with ⟨rfl, rfl⟩
            rw [walkAssignment_redWalk3_e3 (Or.inl (by simp)) (Or.inl (by simp)),
              walkAssignment_redWalk3_zero (Or.inl (by simp)) (Or.inl (by simp))
                (Or.inl (by simp))]
            by_cases hst : survT i = true
            · have hst' : redVarA Φ i ∉ S ∧ redVarT Φ i ∉ S := by simpa [survT] using hst
              have htSK := notMem_union_singleton (k := redK Φ) hst'.2 (redVal_ne (by simp))
              simp only [hst, ↓reduceIte, add_zero]
              dsimp only [capSK]
              rw [deleteVertsCap_deleteVertsCap, deleteVertsCap_red_of_notMem htSK hd2SK,
                cap_eval_varT_d2]
              norm_num
            · have hstF : survT i = false := Bool.eq_false_iff.mpr hst
              simp only [hstF, Bool.false_eq_true, ↓reduceIte, add_zero]
              exact hcapSK _ _ (edge _ _)
          · by_cases h5 : u = redVarF Φ i ∧ w = redD2 Φ
            · rcases h5 with ⟨rfl, rfl⟩
              rw [walkAssignment_redWalk3_zero (Or.inl (by simp)) (Or.inl (by simp))
                  (Or.inl (by simp)),
                walkAssignment_redWalk3_e3 (Or.inl (by simp)) (Or.inl (by simp))]
              by_cases hsf : survF i = true
              · have hsf' : redVarA Φ i ∉ S ∧ redVarF Φ i ∉ S := by simpa [survF] using hsf
                have hfSK :=
                  notMem_union_singleton (k := redK Φ) hsf'.2 (redVal_ne (by simp))
                simp only [hsf, ↓reduceIte, zero_add]
                dsimp only [capSK]
                rw [deleteVertsCap_deleteVertsCap, deleteVertsCap_red_of_notMem hfSK hd2SK,
                  cap_eval_varF_d2]
                norm_num
              · have hsfF : survF i = false := Bool.eq_false_iff.mpr hsf
                simp only [hsfF, Bool.false_eq_true, ↓reduceIte, zero_add]
                exact hcapSK _ _ (edge _ _)
            · simp only [walkAssignment_redWalk3, h1, h2, h3, h4, h5, ↓reduceIte, add_zero]
              exact hcapSK u w (edge u w)
  have huniq : ∀ i₁ i₂ : Fin Φ.numVars, term i₁ ≠ 0 → term i₂ ≠ 0 → i₁ = i₂ := by
    intro i₁ i₂ h1 h2; simp only [term, pSK, qSK, walkAssignment_redWalk3] at h1 h2
    have hb : ∀ i : Fin Φ.numVars,
        (if u = redD1 Φ ∧ w = redVarA Φ i then (if survT i then (1 : ℤ) else 0) else 0) +
        (if u = redVarA Φ i ∧ w = redVarT Φ i then (if survT i then 1 else 0) else 0) +
        (if u = redVarT Φ i ∧ w = redD2 Φ then (if survT i then 1 else 0) else 0) +
        ((if u = redD1 Φ ∧ w = redVarA Φ i then (if survF i then 1 else 0) else 0) +
         (if u = redVarA Φ i ∧ w = redVarF Φ i then (if survF i then 1 else 0) else 0) +
         (if u = redVarF Φ i ∧ w = redD2 Φ then (if survF i then 1 else 0) else 0)) ≠ 0 →
        (u.1 = 0 ∧ w.1 = 3 + 4 * i.1) ∨
        (3 + 4 * i.1 ≤ u.1 ∧ u.1 ≤ 3 + 4 * i.1 + 3) := by
      intro i hi; by_contra hno
      have hno1 : ¬ (u.1 = 0 ∧ w.1 = 3 + 4 * i.1) := mt Or.inl hno
      have hno2 : ¬ (3 + 4 * i.1 ≤ u.1 ∧ u.1 ≤ 3 + 4 * i.1 + 3) := mt Or.inr hno
      apply hi
      have e1 : ¬ (u = redD1 Φ ∧ w = redVarA Φ i) := fun ⟨hu, hw⟩ ↦ hno1
        ⟨congrArg Fin.val hu, congrArg Fin.val hw⟩
      have e2 : ¬ (u = redVarA Φ i ∧ w = redVarT Φ i) := fun ⟨hu, _⟩ ↦ hno2
        ⟨by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hu; simp at this; omega⟩
      have e3 : ¬ (u = redVarT Φ i ∧ w = redD2 Φ) := fun ⟨hu, _⟩ ↦ hno2
        ⟨by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hu; simp at this; omega⟩
      have e4 : ¬ (u = redVarA Φ i ∧ w = redVarF Φ i) := fun ⟨hu, _⟩ ↦ hno2
        ⟨by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hu; simp at this; omega⟩
      have e5 : ¬ (u = redVarF Φ i ∧ w = redD2 Φ) := fun ⟨hu, _⟩ ↦ hno2
        ⟨by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hu; simp at this; omega⟩
      simp [e1, e2, e3, e4, e5]
    rcases hb i₁ h1 with ⟨hu1, hw1⟩ | ⟨ha1, hb1⟩ <;> rcases hb i₂ h2 with ⟨hu2, hw2⟩ | ⟨ha2, hb2⟩
    all_goals exact Fin.ext (by omega)
  by_cases hex : ∃ i₀ : Fin Φ.numVars, term i₀ ≠ 0
  · rcases hex with ⟨i₀, hi₀⟩
    rw [sum_eq_single i₀ (fun i _ hne ↦ by_contra fun h ↦ hne (huniq i i₀ h hi₀))
      (fun h ↦ absurd (mem_univ i₀) h)]
    exact htermLe i₀
  · push Not at hex; rw [sum_eq_zero fun i _ ↦ hex i]; exact hcapSK u w (edge u w)

private lemma maxFlowVal_capS_le (Φ : Computability.ThreeSATInstance)
    (S : Finset (Fin (vimaxRedNV Φ))) :
    maxFlowVal (deleteVertsCap (redCap Φ)
      (S : Set (Fin (vimaxRedNV Φ)))) (redD1 Φ) (redD2 Φ) ≤
      (∑ i : Fin Φ.numVars,
        if 1 ≤ (if redVarA Φ i ∉ S ∧ redVarT Φ i ∉ S then 1 else 0) +
               (if redVarA Φ i ∉ S ∧ redVarF Φ i ∉ S then 1 else 0) then (2 : ℤ) else 0) +
      (∑ j : Fin Φ.clauses.length,
        if redClauseU Φ j ∉ S ∧ ∃ i : Fin Φ.numVars,
            (clauseHasLit Φ j.1 i.1 true = true ∧ redVarT Φ i ∉ S) ∨
            (clauseHasLit Φ j.1 i.1 false = true ∧ redVarF Φ i ∉ S) then (1 : ℤ) else 0) := by
  classical
  let capS := deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ)))
  have hcapS : 0 ≤ capS := deleteVertsCap_nonneg (redCap_nonneg Φ) _
  let survLits (i : Fin Φ.numVars) : ℕ :=
    (if redVarA Φ i ∉ S ∧ redVarT Φ i ∉ S then 1 else 0) +
    (if redVarA Φ i ∉ S ∧ redVarF Φ i ∉ S then 1 else 0)
  let clauseOpen (j : Fin Φ.clauses.length) : Prop :=
    redClauseU Φ j ∉ S ∧ ∃ i : Fin Φ.numVars,
      (clauseHasLit Φ j.1 i.1 true = true ∧ redVarT Φ i ∉ S) ∨
      (clauseHasLit Φ j.1 i.1 false = true ∧ redVarF Φ i ∉ S)
  let U0 : Finset (Fin (vimaxRedNV Φ)) :=
    insert (redD1 Φ) (redSrcSet Φ ∪
      ((univ.filter fun i : Fin Φ.numVars ↦ survLits i = 0).image (redVarA Φ)) ∪
      ((univ.filter fun j : Fin Φ.clauses.length ↦ ¬ clauseOpen j).image (redClauseU Φ)))
  have hd1U0 : redD1 Φ ∈ U0 := mem_insert_self _ _
  have hd2U0 : redD2 Φ ∉ U0 := by
    dsimp only [U0]
    rw [redSrcSet_def]
    simp only [mem_insert, mem_union, mem_image, mem_filter, mem_univ,
      true_and, not_or, not_exists, not_and]
    exact ⟨redVal_ne (by simp),
      ⟨fun p ↦ redVal_ne (by have := p.2; simp; omega),
       fun i _ ↦ redVal_ne (by simp; omega)⟩,
      fun j _ ↦ redVal_ne (by simp; omega)⟩
  calc
    maxFlowVal capS (redD1 Φ) (redD2 Φ) ≤ arrowSum capS U0 U0ᶜ :=
      maxFlowVal_le_arrowSum hcapS hd1U0 hd2U0
    _ ≤ (∑ i : Fin Φ.numVars, if 1 ≤ survLits i then (2 : ℤ) else 0) +
        (∑ j : Fin Φ.clauses.length, if clauseOpen j then (1 : ℤ) else 0) := by
      rw [arrowSum_def]
      have hrow0 : ∀ u ∈ U0, u ≠ redD1 Φ → (∑ w ∈ U0ᶜ, ∑ e : UnitHom _ u w, capS e) = 0 := by
        intro u hu hud1; refine sum_eq_zero fun w hw ↦ sum_eq_zero fun .edge _ ↦ ?_
        have hwNot : w ∉ U0 := mem_compl.mp hw
        dsimp only [U0] at hu
        rw [redSrcSet_def] at hu
        simp only [mem_insert, mem_union, mem_image, mem_filter, mem_univ,
          true_and] at hu
        rcases hu with rfl | ((⟨p, rfl⟩ | ⟨i, hsurv0, rfl⟩) | ⟨j, hclClosed, rfl⟩)
        · exact absurd rfl hud1
        · by_cases hwd1 : w = redD1 Φ
          · subst hwd1; exact False.elim (hwNot hd1U0)
          · refine deleteVertsCap_red_eq_zero Φ _ ?_
            have hp := p.2
            have hwd1' : w.1 ≠ 0 := fun h ↦ hwd1 (Fin.ext h)
            exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
              (by rintro ⟨h, _⟩; simp at h)
              (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
              (by rintro ⟨i, h | h, _⟩ <;> (have := i.2; simp at h; omega))
              (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
              (by simp)
              (by rintro ⟨j, h, _⟩; have := j.2; simp at h; omega)
              (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
              (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
              (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
              (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
              (by rintro ⟨_, _, h⟩; exact hwd1' h)
              (by simp; omega)
        · by_cases haS : redVarA Φ i ∈ S
          · exact deleteVertsCap_apply_of_mem_left (redCap Φ) haS (edge _ _)
          · have htS : redVarT Φ i ∈ S := by
              by_contra hnt; dsimp [survLits] at hsurv0; simp [haS, hnt] at hsurv0
            have hfS : redVarF Φ i ∈ S := by
              by_contra hnf; dsimp [survLits] at hsurv0; simp [haS, hnf] at hsurv0
            by_cases hwt : w = redVarT Φ i
            · subst hwt; exact deleteVertsCap_apply_of_mem_right (redCap Φ) htS (edge _ _)
            · by_cases hwf : w = redVarF Φ i
              · subst hwf; exact deleteVertsCap_apply_of_mem_right (redCap Φ) hfS (edge _ _)
              · refine deleteVertsCap_red_eq_zero Φ _ ?_
                have hi := i.2
                have hwt' : w.1 ≠ 3 + 4 * i.1 + 2 := fun h ↦ hwt (Fin.ext h)
                have hwf' : w.1 ≠ 3 + 4 * i.1 + 3 := fun h ↦ hwf (Fin.ext h)
                exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
                  (by rintro ⟨h, _⟩; simp at h)
                  (by
                    rintro ⟨i', hi', h | h⟩
                    · obtain rfl : i' = i := Fin.ext (by simp at hi'; omega)
                      exact hwt' h
                    · obtain rfl : i' = i := Fin.ext (by simp at hi'; omega)
                      exact hwf' h)
                  (by rintro ⟨i', h | h, _⟩ <;> (simp at h; omega))
                  (by rintro ⟨i', h, _⟩; simp at h; omega)
                  (by simp) (by rintro ⟨j, h, _⟩; simp at h; omega)
                  (by rintro ⟨j, _, h, _⟩; simp at h; omega)
                  (by rintro ⟨j, _, h, _⟩; simp at h; omega)
                  (by rintro ⟨i', j, h, _⟩; simp at h; omega)
                  (by rintro ⟨i', j, h, _⟩; simp at h; omega)
                  (by rintro ⟨p, h, _⟩; simp at h; omega)
                  (by rintro ⟨h, _⟩; simp at h; omega)
        · by_cases huS : redClauseU Φ j ∈ S
          · exact deleteVertsCap_apply_of_mem_left (redCap Φ) huS (edge _ _)
          · by_cases hwT : ∃ i : Fin Φ.numVars, w = redVarT Φ i ∧
                clauseHasLit Φ j.1 i.1 true = true
            · rcases hwT with ⟨i, rfl, hc⟩
              exact deleteVertsCap_apply_of_mem_right (redCap Φ) (by
                by_contra hnt; exact hclClosed ⟨huS, ⟨i, Or.inl ⟨hc, hnt⟩⟩⟩) (edge _ _)
            · by_cases hwF : ∃ i : Fin Φ.numVars, w = redVarF Φ i ∧
                  clauseHasLit Φ j.1 i.1 false = true
              · rcases hwF with ⟨i, rfl, hc⟩
                exact deleteVertsCap_apply_of_mem_right (redCap Φ) (by
                  by_contra hnf; exact hclClosed ⟨huS, ⟨i, Or.inr ⟨hc, hnf⟩⟩⟩) (edge _ _)
              · refine deleteVertsCap_red_eq_zero Φ _ ?_
                have hj := j.2
                exact vimaxRedCapRaw_eq_zero_of (by rintro ⟨h, _⟩; simp at h; omega)
                  (by rintro ⟨h, _⟩; simp at h)
                  (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
                  (by rintro ⟨i, h | h, _⟩ <;> (have := i.2; simp at h; omega))
                  (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
                  (by simp) (by rintro ⟨j', h, _⟩; simp at h; omega)
                  (by
                    rintro ⟨j', i, hj', hw', hc⟩
                    obtain rfl : j' = j := Fin.ext (by simp at hj'; omega)
                    exact hwT ⟨i, Fin.ext hw', hc⟩)
                  (by
                    rintro ⟨j', i, hj', hw', hc⟩
                    obtain rfl : j' = j := Fin.ext (by simp at hj'; omega)
                    exact hwF ⟨i, Fin.ext hw', hc⟩)
                  (by rintro ⟨i, j', h, _⟩; have := i.2; simp at h; omega)
                  (by rintro ⟨i, j', h, _⟩; have := i.2; simp at h; omega)
                  (by rintro ⟨p, h, _⟩; simp at h; omega)
                  (by rintro ⟨h, _⟩; simp at h; omega)
      rw [← sum_subset (singleton_subset_iff.mpr hd1U0)
        (fun u hu huNot ↦ hrow0 u hu (mt mem_singleton.mpr huNot)), sum_singleton]
      simp only [Fintype.sum_unique]
      let T1 : Finset (Fin (vimaxRedNV Φ)) :=
        ((univ.filter fun i : Fin Φ.numVars ↦ 1 ≤ survLits i).image (redVarA Φ)) ∪
        ((univ.filter fun j : Fin Φ.clauses.length ↦ clauseOpen j).image (redClauseU Φ))
      have hT1sub : T1 ⊆ U0ᶜ := by
        intro w hw; rw [mem_compl]
        dsimp only [T1, U0] at hw ⊢
        rw [redSrcSet_def]
        simp only [mem_union, mem_image, mem_filter, mem_univ,
          true_and, mem_insert, not_or, not_exists, not_and] at hw ⊢
        rcases hw with ⟨i, h1, rfl⟩ | ⟨j, hjop, rfl⟩
        · refine ⟨redVal_ne (by simp),
            ⟨fun p ↦ redVal_ne (by have := p.2; simp; omega),
             fun i' h0 h ↦ by
              obtain rfl : i' = i := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
              omega⟩,
            fun j _ ↦ redVal_ne (by simp; omega)⟩
        · refine ⟨redVal_ne (by simp),
            ⟨fun p ↦ redVal_ne (by have := p.2; simp; omega),
             fun i _ ↦ redVal_ne (by simp; omega)⟩,
            fun j' hcl h ↦ by
              obtain rfl : j' = j := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
              exact hcl hjop⟩
      rw [← sum_subset hT1sub fun w hw hwNot ↦ ?_]
      · have hdisjT1 : Disjoint
            ((univ.filter fun i : Fin Φ.numVars ↦ 1 ≤ survLits i).image (redVarA Φ))
            ((univ.filter fun j : Fin Φ.clauses.length ↦ clauseOpen j).image (redClauseU Φ)) := by
          rw [disjoint_left]; intro x hx1 hx2
          rcases mem_image.mp hx1 with ⟨i, _, rfl⟩; rcases mem_image.mp hx2 with ⟨j, _, h⟩
          have := congrArg Fin.val h; simp at this; omega
        rw [sum_union hdisjT1, sum_image ((redVarA_inj Φ).mono (filter_subset _ _)),
          sum_image ((redClauseU_inj Φ).mono (filter_subset _ _)), ← sum_filter, ← sum_filter]
        refine add_le_add (sum_le_sum fun i _ ↦ ?_) (sum_le_sum fun j _ ↦ ?_)
        · refine (deleteVertsCap_le (redCap_nonneg Φ) _ _ _ (edge _ _)).trans ?_
          rw [redCap_apply, cap_eval_d1_varA]; norm_num
        · refine (deleteVertsCap_le (redCap_nonneg Φ) _ _ _ (edge _ _)).trans ?_
          rw [redCap_apply, cap_eval_d1_clauseU]; norm_num
      · dsimp only [T1] at hwNot
        simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, not_or,
          not_exists, not_and] at hwNot
        refine deleteVertsCap_red_eq_zero Φ _ ?_
        exact vimaxRedCapRaw_eq_zero_of (by simp)
          (by
            rintro ⟨_, i, hi⟩
            have hwEq : w = redVarA Φ i := Fin.ext hi
            have h0 : survLits i = 0 := by
              by_contra hne0; exact hwNot.1 i (by omega) hwEq.symm
            exact absurd (show w ∈ U0 by
              dsimp only [U0]
              exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
                (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h0⟩, hwEq.symm⟩)))))))
              (mem_compl.mp hw))
          (by rintro ⟨i, h, _⟩; simp at h; omega)
          (by rintro ⟨i, h | h, _⟩ <;> simp at h)
          (by rintro ⟨i, h, _⟩; simp at h)
          (by
            rintro ⟨_, j, hj⟩
            have hwEq : w = redClauseU Φ j := Fin.ext hj
            have hclClosed : ¬ clauseOpen j := fun hop ↦ hwNot.2 j hop hwEq.symm
            exact absurd (show w ∈ U0 by
              dsimp only [U0]
              exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr
                (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hclClosed⟩, hwEq.symm⟩)))))
              (mem_compl.mp hw))
          (by rintro ⟨j, h, _⟩; simp at h)
          (by rintro ⟨j, i, h, _⟩; simp at h; omega)
          (by rintro ⟨j, i, h, _⟩; simp at h; omega)
          (by rintro ⟨i, j, h, _⟩; simp at h)
          (by rintro ⟨i, j, h, _⟩; simp at h)
          (by rintro ⟨p, h, _⟩; simp at h; omega)
          (by simp)

private lemma maxFlowVal_capS_ge_of_sat (Φ : Computability.ThreeSATInstance)
    {τ : Fin Φ.numVars → Bool} (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    ((2 * Φ.numVars + Φ.clauses.length : ℕ) : ℤ) ≤
      maxFlowVal (deleteVertsCap (redCap Φ)
        ((satDelSet Φ τ : Finset (Fin (vimaxRedNV Φ))) : Set (Fin (vimaxRedNV Φ))))
        (redD1 Φ) (redD2 Φ) := by
  let S := satDelSet Φ τ
  let capS := deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ)))
  have hcapS : 0 ≤ capS := deleteVertsCap_nonneg (redCap_nonneg Φ) _
  have hkS : redK Φ ∉ S := notMem_satDelSet_of_ne Φ τ fun i ↦
    ⟨redVal_ne (by simp), redVal_ne (by simp)⟩
  have hd1S : redD1 Φ ∉ S := notMem_satDelSet_of_ne Φ τ fun i ↦
    ⟨redVal_ne (by simp), redVal_ne (by simp)⟩
  have hd2S : redD2 Φ ∉ S := notMem_satDelSet_of_ne Φ τ fun i ↦
    ⟨redVal_ne (by simp), redVal_ne (by simp)⟩
  have hvarAS : ∀ i : Fin Φ.numVars, redVarA Φ i ∉ S := fun i ↦ notMem_satDelSet_of_ne Φ τ fun i' ↦
    ⟨redVal_ne (by simp; omega), redVal_ne (by simp; omega)⟩
  have hvarBS : ∀ i : Fin Φ.numVars, redVarB Φ i ∉ S := fun i ↦ notMem_satDelSet_of_ne Φ τ fun i' ↦
    ⟨redVal_ne (by simp; omega), redVal_ne (by simp; omega)⟩
  have hclUS : ∀ j : Fin Φ.clauses.length, redClauseU Φ j ∉ S := fun j ↦
    notMem_satDelSet_of_ne Φ τ fun i ↦
      ⟨redVal_ne (by simp; omega), redVal_ne (by simp; omega)⟩
  have hclVS : ∀ j : Fin Φ.clauses.length, redClauseV Φ j ∉ S := fun j ↦
    notMem_satDelSet_of_ne Φ τ fun i ↦
      ⟨redVal_ne (by simp; omega), redVal_ne (by simp; omega)⟩
  let varLitNode (i : Fin Φ.numVars) : Fin (vimaxRedNV Φ) :=
    if τ i then redVarT Φ i else redVarF Φ i
  have hvarLitNotS : ∀ i : Fin Φ.numVars, varLitNode i ∉ S := fun i ↦ by
    dsimp [varLitNode]; split_ifs with ht
    · intro h; have := (redVarT_mem_satDelSet_iff Φ τ i).mp h; rw [ht] at this; cases this
    · have hf : τ i = false := Bool.eq_false_iff.mpr ht
      intro h; have := (redVarF_mem_satDelSet_iff Φ τ i).mp h; rw [hf] at this; cases this
  let pickVar (j : Fin Φ.clauses.length) : Fin Φ.numVars := (exists_sat_lit_node hτ j).choose
  let pickPol (j : Fin Φ.clauses.length) : Bool := (exists_sat_lit_node hτ j).choose_spec.choose
  have hpickSpec : ∀ j : Fin Φ.clauses.length,
      clauseHasLit Φ j.1 (pickVar j).1 (pickPol j) = true ∧ τ (pickVar j) = pickPol j :=
    fun j ↦ (exists_sat_lit_node hτ j).choose_spec.choose_spec
  let clLitNode (j : Fin Φ.clauses.length) : Fin (vimaxRedNV Φ) :=
    if pickPol j then redVarT Φ (pickVar j) else redVarF Φ (pickVar j)
  have hclLitEq : ∀ j : Fin Φ.clauses.length, clLitNode j = varLitNode (pickVar j) := fun j ↦ by
    simp [clLitNode, varLitNode, (hpickSpec j).2]
  let idxS := Fin Φ.numVars ⊕ (Fin Φ.numVars ⊕ Fin Φ.clauses.length)
  let pS : idxS → ArrowWalk (UnitHom (Fin (vimaxRedNV Φ))) (redD1 Φ) (redD2 Φ)
    | .inl i => redWalk5 Φ (redVarA Φ i) (varLitNode i) (redVarB Φ i)
    | .inr (.inl i) => redWalk3 Φ (redVarA Φ i) (varLitNode i)
    | .inr (.inr j) => redWalk5 Φ (redClauseU Φ j) (clLitNode j) (redClauseV Φ j)
  rw [show ((2 * Φ.numVars + Φ.clauses.length : ℕ) : ℤ) = ∑ _r : idxS, (1 : ℤ) by
    simp [idxS, Fintype.card_sum]; ring]
  refine le_maxFlowVal_of_walkSum hcapS (redVal_ne (by simp))
    univ pS (fun _ ↦ 1) (fun _ _ ↦ zero_le_one) fun u w ↦ ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc, ← sum_add_distrib]
  let varTerm (i : Fin Φ.numVars) : ℤ :=
    walkAssignment (pS (.inl i)) 1 (edge u w) + walkAssignment (pS (.inr (.inl i))) 1 (edge u w)
  let clTerm (j : Fin Φ.clauses.length) : ℤ := walkAssignment (pS (.inr (.inr j))) 1 (edge u w)
  by_cases hkd2 : u = redK Φ ∧ w = redD2 Φ
  · rcases hkd2 with ⟨rfl, rfl⟩
    have hvar1 : ∀ i : Fin Φ.numVars, varTerm i = 1 := fun i ↦ by
      have hvl : 3 ≤ (varLitNode i).1 := by dsimp [varLitNode]; split_ifs <;> simp; omega
      dsimp only [varTerm, pS]
      rw [walkAssignment_redWalk5_e5 (Or.inl (by simp)) (Or.inr (by simp; omega))
          (Or.inr (by simp; omega)) (Or.inr (by simp)),
        walkAssignment_redWalk3_zero (Or.inl (by simp)) (Or.inl (by simp; omega))
          (Or.inl (by simp; omega))]
      norm_num
    have hcl1 : ∀ j : Fin Φ.clauses.length, clTerm j = 1 := fun j ↦ by
      have hcl : 3 ≤ (clLitNode j).1 := by
        have := (pickVar j).2; dsimp [clLitNode]; split_ifs <;> simp; omega
      dsimp only [clTerm, pS]
      rw [walkAssignment_redWalk5_e5 (Or.inl (by simp)) (Or.inr (by simp; omega))
        (Or.inr (by simp; omega)) (Or.inr (by simp))]
    change (∑ i, varTerm i) + (∑ j, clTerm j) ≤ capS (edge (redK Φ) (redD2 Φ))
    simp only [hvar1, hcl1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    dsimp only [capS]; rw [deleteVertsCap_red_of_notMem hkS hd2S, cap_eval_kd2]; push_cast
    exact le_rfl
  · have hvarLoc : ∀ i : Fin Φ.numVars, varTerm i ≠ 0 →
        (u.1 = 0 ∧ w.1 = 3 + 4 * i.1) ∨
        (3 + 4 * i.1 ≤ u.1 ∧ u.1 ≤ 3 + 4 * i.1 + 3 ∧ w.1 < 3 + 4 * Φ.numVars) := by
      intro i hi; by_contra hno
      have hno1 : ¬ (u.1 = 0 ∧ w.1 = 3 + 4 * i.1) := mt Or.inl hno
      have hno2 : ¬ (3 + 4 * i.1 ≤ u.1 ∧ u.1 ≤ 3 + 4 * i.1 + 3 ∧ w.1 < 3 + 4 * Φ.numVars) :=
        mt Or.inr hno
      apply hi
      simp only [varTerm, pS, walkAssignment_redWalk5, walkAssignment_redWalk3, hkd2,
        ↓reduceIte, add_zero]
      have hwLt : ∀ {y : Fin (vimaxRedNV Φ)},
          y = varLitNode i ∨ y = redVarB Φ i ∨ y = redK Φ ∨ y = redD2 Φ →
          y.1 < 3 + 4 * Φ.numVars := by
        intro y hy
        have hiLt := i.2
        rcases hy with rfl | rfl | rfl | rfl
        · dsimp [varLitNode]; split_ifs <;> simp <;> omega
        · simp; omega
        · simp; omega
        · simp; omega
      have e1 : ¬ (u = redD1 Φ ∧ w = redVarA Φ i) := fun ⟨hu, hw⟩ ↦ hno1
        ⟨congrArg Fin.val hu, congrArg Fin.val hw⟩
      have e2 : ¬ (u = redVarA Φ i ∧ w = varLitNode i) := fun ⟨hu, hw⟩ ↦ hno2
        ⟨by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hu; simp at this; omega,
         hw ▸ hwLt (Or.inl rfl)⟩
      have e3 : ¬ (u = varLitNode i ∧ w = redVarB Φ i) := fun ⟨hu, hw⟩ ↦ hno2
        ⟨by
          have := congrArg Fin.val hu
          dsimp [varLitNode] at this; split_ifs at this <;> simp at this <;> omega,
         by
          have := congrArg Fin.val hu
          dsimp [varLitNode] at this; split_ifs at this <;> simp at this <;> omega,
         hw ▸ hwLt (Or.inr (Or.inl rfl))⟩
      have e4 : ¬ (u = redVarB Φ i ∧ w = redK Φ) := fun ⟨hu, hw⟩ ↦ hno2
        ⟨by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hu; simp at this; omega,
         hw ▸ hwLt (Or.inr (Or.inr (Or.inl rfl)))⟩
      have e5 : ¬ (u = varLitNode i ∧ w = redD2 Φ) := fun ⟨hu, hw⟩ ↦ hno2
        ⟨by
          have := congrArg Fin.val hu
          dsimp [varLitNode] at this; split_ifs at this <;> simp at this <;> omega,
         by
          have := congrArg Fin.val hu
          dsimp [varLitNode] at this; split_ifs at this <;> simp at this <;> omega,
         hw ▸ hwLt (Or.inr (Or.inr (Or.inr rfl)))⟩
      simp [e1, e2, e3, e4, e5]
    have hclLoc : ∀ j : Fin Φ.clauses.length, clTerm j ≠ 0 →
        (u.1 = 0 ∧ w.1 = 3 + 4 * Φ.numVars + 2 * j.1) ∨
        (3 + 4 * Φ.numVars + 2 * j.1 ≤ u.1 ∧
          u.1 ≤ 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧ w.1 < 3 + 4 * Φ.numVars) ∨
        (w.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧ u.1 < 3 + 4 * Φ.numVars) := by
      intro j hj; by_contra hno
      have hno1 : ¬ (u.1 = 0 ∧ w.1 = 3 + 4 * Φ.numVars + 2 * j.1) := mt Or.inl hno
      have hno2 : ¬ (3 + 4 * Φ.numVars + 2 * j.1 ≤ u.1 ∧
          u.1 ≤ 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧ w.1 < 3 + 4 * Φ.numVars) :=
        fun h ↦ hno (Or.inr (Or.inl h))
      have hno3 : ¬ (w.1 = 3 + 4 * Φ.numVars + 2 * j.1 + 1 ∧ u.1 < 3 + 4 * Φ.numVars) :=
        fun h ↦ hno (Or.inr (Or.inr h))
      apply hj
      simp only [clTerm, pS, walkAssignment_redWalk5, hkd2, ↓reduceIte, add_zero]
      have hlitLt : (clLitNode j).1 < 3 + 4 * Φ.numVars := by
        have hpv := (pickVar j).2
        dsimp [clLitNode]; split_ifs <;> simp <;> omega
      have e1 : ¬ (u = redD1 Φ ∧ w = redClauseU Φ j) := fun ⟨hu, hw⟩ ↦ hno1
        ⟨congrArg Fin.val hu, congrArg Fin.val hw⟩
      have e2 : ¬ (u = redClauseU Φ j ∧ w = clLitNode j) := fun ⟨hu, hw⟩ ↦ hno2
        ⟨by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hu; simp at this; omega,
         hw ▸ hlitLt⟩
      have e3 : ¬ (u = clLitNode j ∧ w = redClauseV Φ j) := fun ⟨hu, hw⟩ ↦ hno3
        ⟨by have := congrArg Fin.val hw; simp at this; omega, hu ▸ hlitLt⟩
      have e4 : ¬ (u = redClauseV Φ j ∧ w = redK Φ) := fun ⟨hu, hw⟩ ↦ hno2
        ⟨by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hu; simp at this; omega,
         by have := congrArg Fin.val hw; simp at this; omega⟩
      simp [e1, e2, e3, e4]
    have hdisjVC : ∀ (i : Fin Φ.numVars) (j : Fin Φ.clauses.length),
        varTerm i ≠ 0 → clTerm j ≠ 0 → False := by
      intro i j hi hj
      have hiLt := i.2
      rcases hvarLoc i hi with ⟨hu1, hw1⟩ | ⟨ha1, hb1, hw1⟩ <;>
        rcases hclLoc j hj with ⟨hu2, hw2⟩ | ⟨ha2, hb2, hw2⟩ | ⟨hw2, hu2⟩
      all_goals omega
    have hvarLe : ∀ i : Fin Φ.numVars, varTerm i ≤ capS (edge u w) := by
      intro i
      have hvl : 3 + 4 * i.1 + 2 ≤ (varLitNode i).1 ∧ (varLitNode i).1 ≤ 3 + 4 * i.1 + 3 := by
        dsimp [varLitNode]; split_ifs <;> simp
      dsimp only [varTerm, pS]
      by_cases h1 : u = redD1 Φ ∧ w = redVarA Φ i
      · rcases h1 with ⟨rfl, rfl⟩
        rw [walkAssignment_redWalk5_e1 (Or.inl (by simp; omega)) (Or.inl (by simp; omega))
            (Or.inl (by simp)) (Or.inl (by simp)),
          walkAssignment_redWalk3_e1 (Or.inl (by simp; omega)) (Or.inl (by simp; omega))]
        dsimp only [capS]; rw [deleteVertsCap_red_of_notMem hd1S (hvarAS i), cap_eval_d1_varA]
        norm_num
      · by_cases h2 : u = redVarA Φ i ∧ w = varLitNode i
        · rcases h2 with ⟨rfl, rfl⟩
          rw [walkAssignment_redWalk5_e2 (Or.inl (by simp)) (Or.inr (by simp; omega))
              (Or.inr (by simp; omega)) (Or.inr (by simp; omega)),
            walkAssignment_redWalk3_e2 (Or.inl (by simp)) (Or.inr (by simp; omega))]
          dsimp only [capS]; rw [deleteVertsCap_red_of_notMem (hvarAS i) (hvarLitNotS i)]
          dsimp only [varLitNode]; split_ifs
          · rw [cap_eval_varA_varT]; norm_num
          · rw [cap_eval_varA_varF]; norm_num
        · by_cases h3 : u = varLitNode i ∧ w = redVarB Φ i
          · rcases h3 with ⟨rfl, rfl⟩
            rw [walkAssignment_redWalk5_e3 (Or.inl (by simp; omega)) (Or.inl (by simp; omega))
                (Or.inr (by simp)) (Or.inr (by simp; omega)),
              walkAssignment_redWalk3_zero (Or.inl (by simp; omega)) (Or.inr (by simp; omega))
                (Or.inr (by simp; omega))]
            dsimp only [capS]; rw [deleteVertsCap_red_of_notMem (hvarLitNotS i) (hvarBS i)]
            dsimp only [varLitNode]; split_ifs
            · rw [cap_eval_varT_varB]; norm_num
            · rw [cap_eval_varF_varB]; norm_num
          · by_cases h4 : u = redVarB Φ i ∧ w = redK Φ
            · rcases h4 with ⟨rfl, rfl⟩
              rw [walkAssignment_redWalk5_e4 (Or.inl (by simp)) (Or.inr (by simp; omega))
                  (Or.inr (by simp)) (Or.inr (by simp)),
                walkAssignment_redWalk3_zero (Or.inl (by simp)) (Or.inr (by simp; omega))
                  (Or.inr (by simp))]
              dsimp only [capS]; rw [deleteVertsCap_red_of_notMem (hvarBS i) hkS, cap_eval_varB_k]
              norm_num
            · by_cases h5 : u = varLitNode i ∧ w = redD2 Φ
              · rcases h5 with ⟨rfl, rfl⟩
                rw [walkAssignment_redWalk5_zero (Or.inl (by simp; omega))
                    (Or.inr (by simp; omega)) (Or.inr (by simp; omega)) (Or.inr (by simp))
                    (Or.inl (by simp; omega)),
                  walkAssignment_redWalk3_e3 (Or.inl (by simp; omega)) (Or.inl (by simp; omega))]
                dsimp only [capS]; rw [deleteVertsCap_red_of_notMem (hvarLitNotS i) hd2S]
                dsimp only [varLitNode]; split_ifs
                · rw [cap_eval_varT_d2]; norm_num
                · rw [cap_eval_varF_d2]; norm_num
              · simp only [walkAssignment_redWalk5, walkAssignment_redWalk3, hkd2, h1, h2, h3, h4,
                  h5, ↓reduceIte, add_zero]
                exact hcapS u w (edge u w)
    have hclLe : ∀ j : Fin Φ.clauses.length, clTerm j ≤ capS (edge u w) := by
      intro j
      have hcl : 3 ≤ (clLitNode j).1 ∧ (clLitNode j).1 < 3 + 4 * Φ.numVars := by
        have := (pickVar j).2; dsimp [clLitNode]; split_ifs <;> simp <;> omega
      dsimp only [clTerm, pS]
      by_cases h1 : u = redD1 Φ ∧ w = redClauseU Φ j
      · rcases h1 with ⟨rfl, rfl⟩
        rw [walkAssignment_redWalk5_e1 (Or.inl (by simp; omega)) (Or.inl (by simp; omega))
          (Or.inl (by simp)) (Or.inl (by simp))]
        dsimp only [capS]; rw [deleteVertsCap_red_of_notMem hd1S (hclUS j), cap_eval_d1_clauseU]
        norm_num
      · by_cases h2 : u = redClauseU Φ j ∧ w = clLitNode j
        · rcases h2 with ⟨rfl, rfl⟩
          rw [walkAssignment_redWalk5_e2 (Or.inl (by simp)) (Or.inr (by simp; omega))
            (Or.inr (by simp; omega)) (Or.inr (by simp; omega))]
          dsimp only [capS]
          rw [deleteVertsCap_red_of_notMem (hclUS j) (hclLitEq j ▸ hvarLitNotS (pickVar j))]
          have hspec := hpickSpec j
          dsimp only [clLitNode] at hspec ⊢; split_ifs with hp
          · rw [hp] at hspec; rw [cap_eval_clauseU_varT Φ j (pickVar j) hspec.1]; norm_num
          · have hpf : pickPol j = false := Bool.eq_false_iff.mpr hp
            rw [hpf] at hspec; rw [cap_eval_clauseU_varF Φ j (pickVar j) hspec.1]; norm_num
        · by_cases h3 : u = clLitNode j ∧ w = redClauseV Φ j
          · rcases h3 with ⟨rfl, rfl⟩
            rw [walkAssignment_redWalk5_e3 (Or.inl (by simp; omega)) (Or.inl (by simp; omega))
              (Or.inr (by simp)) (Or.inr (by simp; omega))]
            dsimp only [capS]
            rw [deleteVertsCap_red_of_notMem (hclLitEq j ▸ hvarLitNotS (pickVar j)) (hclVS j)]
            have hspec := hpickSpec j
            dsimp only [clLitNode] at hspec ⊢; split_ifs with hp
            · rw [hp] at hspec; rw [cap_eval_varT_clauseV Φ (pickVar j) j hspec.1]; norm_num
            · have hpf : pickPol j = false := Bool.eq_false_iff.mpr hp
              rw [hpf] at hspec; rw [cap_eval_varF_clauseV Φ (pickVar j) j hspec.1]; norm_num
          · by_cases h4 : u = redClauseV Φ j ∧ w = redK Φ
            · rcases h4 with ⟨rfl, rfl⟩
              rw [walkAssignment_redWalk5_e4 (Or.inl (by simp)) (Or.inr (by simp; omega))
                (Or.inr (by simp)) (Or.inr (by simp))]
              dsimp only [capS]; rw [deleteVertsCap_red_of_notMem (hclVS j) hkS, cap_eval_clauseV_k]
              norm_num
            · simp only [walkAssignment_redWalk5, hkd2, h1, h2, h3, h4, ↓reduceIte, add_zero]
              exact hcapS u w (edge u w)
    by_cases hexV : ∃ i₀ : Fin Φ.numVars, varTerm i₀ ≠ 0
    · rcases hexV with ⟨i₀, hi₀⟩
      rw [sum_eq_zero fun j _ ↦ by_contra fun hj ↦ hdisjVC i₀ j hi₀ hj, add_zero,
        sum_eq_single i₀ (fun i _ hne ↦ by_contra fun hi ↦ hne (by
          rcases hvarLoc i hi with ⟨_, hw1⟩ | ⟨ha1, hb1, _⟩ <;>
            rcases hvarLoc i₀ hi₀ with ⟨_, hw2⟩ | ⟨ha2, hb2, _⟩
          all_goals exact Fin.ext (by omega))) (fun h ↦ absurd (mem_univ i₀) h)]
      exact hvarLe i₀
    · push Not at hexV; rw [sum_eq_zero fun i _ ↦ hexV i, zero_add]
      by_cases hexC : ∃ j₀ : Fin Φ.clauses.length, clTerm j₀ ≠ 0
      · rcases hexC with ⟨j₀, hj₀⟩
        rw [sum_eq_single j₀ (fun j _ hne ↦ by_contra fun hj ↦ hne (by
          rcases hclLoc j hj with ⟨_, hw1⟩ | ⟨ha1, hb1, _⟩ | ⟨hw1, _⟩ <;>
            rcases hclLoc j₀ hj₀ with ⟨_, hw2⟩ | ⟨ha2, hb2, _⟩ | ⟨hw2, _⟩
          all_goals exact Fin.ext (by omega))) (fun h ↦ absurd (mem_univ j₀) h)]
        exact hclLe j₀
      · push Not at hexC; rw [sum_eq_zero fun j _ ↦ hexC j]; exact hcapS u w (edge u w)

private lemma maxFlowVal_capSK_le_of_sat (Φ : Computability.ThreeSATInstance)
    (τ : Fin Φ.numVars → Bool) :
    maxFlowVal (deleteVertsCap (deleteVertsCap (redCap Φ)
      ((satDelSet Φ τ : Finset (Fin (vimaxRedNV Φ))) : Set (Fin (vimaxRedNV Φ)))) {redK Φ})
      (redD1 Φ) (redD2 Φ) ≤ (Φ.numVars : ℤ) := by
  let S := satDelSet Φ τ
  let capS := deleteVertsCap (redCap Φ) (S : Set (Fin (vimaxRedNV Φ)))
  let capSK := deleteVertsCap capS {redK Φ}
  have hcapSK : 0 ≤ capSK := deleteVertsCap_nonneg (deleteVertsCap_nonneg (redCap_nonneg Φ) _) _
  let varLitNode (i : Fin Φ.numVars) : Fin (vimaxRedNV Φ) :=
    if τ i then redVarT Φ i else redVarF Φ i
  let W : Finset (Fin (vimaxRedNV Φ)) := (redKeyRightSet Φ)ᶜ
  have hd1W : redD1 Φ ∈ W := by
    rw [mem_compl, ← mem_redLeftSet_iff_notMem_redKeyRightSet, redLeftSet_def]
    exact mem_insert_self _ _
  have hd2W : redD2 Φ ∉ W := by
    dsimp only [W]
    rw [redKeyRightSet_def, redRightSet_def]
    simp
  calc
    maxFlowVal capSK (redD1 Φ) (redD2 Φ) ≤ arrowSum capSK W Wᶜ :=
      maxFlowVal_le_arrowSum hcapSK hd1W hd2W
    _ ≤ ((univ.image varLitNode).card : ℤ) := by
      rw [compl_compl, arrowSum_def]
      have hcolD2 : ∀ u ∈ W, (∑ w ∈ redKeyRightSet Φ, ∑ e : UnitHom _ u w, capSK e) =
          capSK (edge u (redD2 Φ)) := by
        intro u hu; rw [mem_compl] at hu
        rw [← sum_subset (singleton_subset_iff.mpr (by
            rw [redKeyRightSet_def, redRightSet_def]
            exact mem_insert.mpr (Or.inr (mem_insert_self _ _))))
            (fun w hw hwNot ↦ ?_), sum_singleton, Fintype.sum_unique]
        have hwNe : w ≠ redD2 Φ := mt mem_singleton.mpr hwNot
        rw [redKeyRightSet_def, redRightSet_def, redSnkSet_def] at hw
        simp only [mem_insert, mem_image, mem_univ, true_and] at hw
        refine sum_eq_zero fun .edge _ ↦ ?_
        rcases hw with rfl | rfl | ⟨q, rfl⟩
        · exact deleteVertsCap_apply_of_mem_right capS (Set.mem_singleton _) (edge _ _)
        · exact absurd rfl hwNe
        · dsimp only [capSK, capS]
          rw [deleteVertsCap_deleteVertsCap]
          refine deleteVertsCap_red_eq_zero Φ _ ?_
          have hq := q.2
          have hud2 : u.1 ≠ 2 := fun h ↦ hu (by
            rw [redKeyRightSet_def, redRightSet_def]
            exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (Fin.ext h)))))
          exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
            (by rintro ⟨_, i, h⟩; have := i.2; simp at h; omega)
            (by rintro ⟨i, _, h | h⟩ <;> (have := i.2; simp at h; omega))
            (by rintro ⟨i, _, h | h⟩ <;> (have := i.2; simp at h; omega))
            (by simp; omega)
            (by rintro ⟨_, j, h⟩; have := j.2; simp at h; omega)
            (by simp; omega)
            (by rintro ⟨j, i, _, h, _⟩; have := i.2; simp at h; omega)
            (by rintro ⟨j, i, _, h, _⟩; have := i.2; simp at h; omega)
            (by rintro ⟨i, j, _, h, _⟩; have := j.2; simp at h; omega)
            (by rintro ⟨i, j, _, h, _⟩; have := j.2; simp at h; omega)
            (by simp) (by rintro ⟨h, _⟩; exact hud2 h)
      rw [sum_congr rfl hcolD2, sum_subset (subset_univ W) fun u _ huW ↦ ?_]
      · rw [← sum_subset (subset_univ (univ.image varLitNode)) fun u _ huNot ↦ ?_]
        · calc
            ∑ u ∈ univ.image varLitNode, capSK (edge u (redD2 Φ))
                ≤ ∑ _u ∈ univ.image varLitNode, (1 : ℤ) := sum_le_sum fun u hu ↦ by
                  rcases mem_image.mp hu with ⟨i, _, rfl⟩
                  refine (deleteVertsCap_le (deleteVertsCap_nonneg (redCap_nonneg Φ) _)
                    {redK Φ} _ _ (edge _ _)).trans
                    ((deleteVertsCap_le (redCap_nonneg Φ) (S : Set _) _ _ (edge _ _)).trans ?_)
                  rw [redCap_apply]
                  dsimp only [varLitNode]
                  split_ifs
                  · rw [cap_eval_varT_d2]; norm_num
                  · rw [cap_eval_varF_d2]; norm_num
            _ = ((univ.image varLitNode).card : ℤ) := by simp
        · simp only [mem_image, mem_univ, true_and, not_exists] at huNot
          by_cases huk : u = redK Φ
          · subst huk; exact deleteVertsCap_apply_of_mem_left capS (Set.mem_singleton _) (edge _ _)
          · by_cases huT : ∃ i : Fin Φ.numVars, u = redVarT Φ i
            · rcases huT with ⟨i, rfl⟩
              have htf : τ i = false := by
                by_contra hnt
                have hti : τ i = true := Bool.eq_true_of_not_eq_false hnt
                exact huNot i (by simp [varLitNode, hti])
              dsimp only [capSK, capS]
              rw [deleteVertsCap_deleteVertsCap]
              exact deleteVertsCap_apply_of_mem_left (redCap Φ)
                (Set.mem_union_left _ ((redVarT_mem_satDelSet_iff Φ τ i).mpr htf)) (edge _ _)
            · by_cases huF : ∃ i : Fin Φ.numVars, u = redVarF Φ i
              · rcases huF with ⟨i, rfl⟩
                have htt : τ i = true := by
                  by_contra hnf
                  have hfi : τ i = false := Bool.eq_false_of_not_eq_true hnf
                  exact huNot i (by simp [varLitNode, hfi])
                dsimp only [capSK, capS]
                rw [deleteVertsCap_deleteVertsCap]
                exact deleteVertsCap_apply_of_mem_left (redCap Φ)
                  (Set.mem_union_left _ ((redVarF_mem_satDelSet_iff Φ τ i).mpr htt)) (edge _ _)
              · dsimp only [capSK, capS]
                rw [deleteVertsCap_deleteVertsCap]
                refine deleteVertsCap_red_eq_zero Φ _ ?_
                have hu1 : u.1 ≠ 1 := fun h ↦ huk (Fin.ext h)
                have huT' : ∀ i : Fin Φ.numVars, u.1 ≠ 3 + 4 * i.1 + 2 := fun i h ↦
                  huT ⟨i, Fin.ext h⟩
                have huF' : ∀ i : Fin Φ.numVars, u.1 ≠ 3 + 4 * i.1 + 3 := fun i h ↦
                  huF ⟨i, Fin.ext h⟩
                exact vimaxRedCapRaw_eq_zero_of (by rintro ⟨h, _⟩; exact hu1 h)
                  (by rintro ⟨_, i, h⟩; simp at h; omega)
                  (by rintro ⟨i, _, h | h⟩ <;> simp at h)
                  (by
                    rintro ⟨i, h | h, _⟩
                    · exact huT' i h
                    · exact huF' i h)
                  (by simp) (by rintro ⟨_, j, h⟩; simp at h; omega) (by simp)
                  (by rintro ⟨j, i, _, h, _⟩; simp at h)
                  (by rintro ⟨j, i, _, h, _⟩; simp at h)
                  (by rintro ⟨i, j, _, h, _⟩; simp at h; omega)
                  (by rintro ⟨i, j, _, h, _⟩; simp at h; omega)
                  (by simp) (by rintro ⟨_, q, h⟩; simp at h; omega)
      · simp only [W, mem_compl] at huW; push Not at huW
        rw [redKeyRightSet_def] at huW
        rcases mem_insert.mp huW with rfl | huR
        · exact deleteVertsCap_apply_of_mem_left capS (Set.mem_singleton _) (edge _ _)
        · dsimp only [capSK, capS]
          rw [deleteVertsCap_deleteVertsCap]
          refine deleteVertsCap_red_eq_zero Φ _ ?_
          rw [redRightSet_def, redSnkSet_def] at huR
          simp only [mem_insert, mem_image, mem_univ, true_and] at huR
          rcases huR with rfl | ⟨q, rfl⟩
          · exact vimaxRedCapRaw_eq_zero_of (by simp)
              (by rintro ⟨h, _⟩; simp at h) (by rintro ⟨i, h, _⟩; simp at h; omega)
              (by rintro ⟨i, h | h, _⟩ <;> simp at h)
              (by rintro ⟨i, h, _⟩; simp at h; omega)
              (by simp) (by rintro ⟨j, h, _⟩; simp at h; omega)
              (by rintro ⟨j, i, h, _⟩; simp at h; omega)
              (by rintro ⟨j, i, h, _⟩; simp at h; omega)
              (by rintro ⟨i, j, h, _⟩; simp at h)
              (by rintro ⟨i, j, h, _⟩; simp at h)
              (by rintro ⟨p, h, _⟩; simp at h; omega) (by rintro ⟨_, q, h⟩; simp at h; omega)
          · have hq := q.2
            exact vimaxRedCapRaw_eq_zero_of (by simp; omega)
              (by rintro ⟨h, _⟩; simp at h)
              (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
              (by rintro ⟨i, h | h, _⟩ <;> (have := i.2; simp at h; omega))
              (by rintro ⟨i, h, _⟩; have := i.2; simp at h; omega)
              (by simp) (by rintro ⟨j, h, _⟩; have := j.2; simp at h; omega)
              (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
              (by rintro ⟨j, i, h, _⟩; have := j.2; simp at h; omega)
              (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
              (by rintro ⟨i, j, h, _⟩; have := i.2; simp at h; omega)
              (by rintro ⟨p, h, _⟩; have := p.2; simp at h; omega) (by simp; omega)
    _ ≤ (Φ.numVars : ℤ) := by
      have hc : (univ.image varLitNode).card ≤ Φ.numVars := card_image_le.trans (by simp)
      omega

/-- **Reduction Soundness and Completeness** (`arXiv:2302.01227v1`, Appendix A, lines 752–792):
`threeSATToVimax Φ` belongs to `vimaxLanguage` if and only if `Φ` is satisfiable. -/
theorem threeSATToVimax_mem_iff (Φ : Computability.ThreeSATInstance) :
    threeSATToVimax Φ ∈ vimaxLanguage ↔ Φ ∈ Computability.threeSATLanguage := by
  classical
  rw [mem_vimaxLanguage_threeSATToVimax_iff, Computability.mem_threeSATLanguage_iff,
    Computability.ThreeSATInstance.isSatisfiable_iff]
  rcases eq_or_ne (Φ.numVars + Φ.clauses.length) 0 with hnm0 | hnmpos
  · have hn0 : Φ.numVars = 0 := by omega
    have hm0 : Φ.clauses.length = 0 := by omega
    have hclNil : Φ.clauses = [] := List.length_eq_zero_iff.mp hm0
    constructor
    · intro _; exact ⟨fun i ↦ Fin.elim0 (hn0 ▸ i), fun c hc ↦ by rw [hclNil] at hc; cases hc⟩
    · intro _; refine ⟨∅, notMem_empty _, ?_⟩
      rw [vimaxRedThreshold_def, hnm0, mul_zero, Nat.cast_zero]
      exact allPairsVitality_nonneg (deleteVertsCap_nonneg (redCap_nonneg Φ) _) (redK Φ)
  · have hpos : 0 < Φ.numVars + Φ.clauses.length := Nat.pos_of_ne_zero hnmpos
    constructor
    · rintro ⟨S, hkS, hC⟩
      obtain ⟨hd1S, hd2S, hpvGe⟩ :=
        le_pairVitality_d1_d2_of_vimaxRedThreshold_le Φ hpos S hkS hC
      let survT (i : Fin Φ.numVars) : Prop := redVarA Φ i ∉ S ∧ redVarT Φ i ∉ S
      let survF (i : Fin Φ.numVars) : Prop := redVarA Φ i ∉ S ∧ redVarF Φ i ∉ S
      let survLits (i : Fin Φ.numVars) : ℕ :=
        (if survT i then 1 else 0) + (if survF i then 1 else 0)
      let clauseOpen (j : Fin Φ.clauses.length) : Prop :=
        redClauseU Φ j ∉ S ∧ ∃ i : Fin Φ.numVars,
          (clauseHasLit Φ j.1 i.1 true = true ∧ redVarT Φ i ∉ S) ∨
          (clauseHasLit Φ j.1 i.1 false = true ∧ redVarF Φ i ∉ S)
      have hlowSK : (∑ i : Fin Φ.numVars, (survLits i : ℤ)) ≤
          maxFlowVal (deleteVertsCap (deleteVertsCap (redCap Φ)
            (S : Set (Fin (vimaxRedNV Φ)))) {redK Φ}) (redD1 Φ) (redD2 Φ) := by
        simpa [survLits, survT, survF] using maxFlowVal_capSK_ge Φ S hd1S hd2S
      have hupS : maxFlowVal (deleteVertsCap (redCap Φ)
            (S : Set (Fin (vimaxRedNV Φ)))) (redD1 Φ) (redD2 Φ) ≤
          (∑ i : Fin Φ.numVars, if 1 ≤ survLits i then (2 : ℤ) else 0) +
          (∑ j : Fin Φ.clauses.length, if clauseOpen j then (1 : ℤ) else 0) := by
        simpa [survLits, survT, survF, clauseOpen] using maxFlowVal_capS_le Φ S
      have hdiff : ((Φ.numVars + Φ.clauses.length : ℕ) : ℤ) ≤
          (∑ i : Fin Φ.numVars, ((if 1 ≤ survLits i then (2 : ℤ) else 0) - (survLits i : ℤ))) +
          (∑ j : Fin Φ.clauses.length, if clauseOpen j then (1 : ℤ) else 0) := by
        rw [pairVitality_def] at hpvGe; rw [sum_sub_distrib]; linarith
      have hvarTermLe : ∀ i : Fin Φ.numVars,
          (if 1 ≤ survLits i then (2 : ℤ) else 0) - (survLits i : ℤ) ≤ 1 := fun i ↦ by
        dsimp [survLits]; split_ifs <;> omega
      have hclTermLe : ∀ j : Fin Φ.clauses.length,
          (if clauseOpen j then (1 : ℤ) else 0) ≤ 1 := fun j ↦ by split_ifs <;> omega
      have hvarSumLe : (∑ i : Fin Φ.numVars,
          ((if 1 ≤ survLits i then (2 : ℤ) else 0) - (survLits i : ℤ))) ≤ Φ.numVars :=
        (sum_le_sum fun i (_ : i ∈ univ) ↦ hvarTermLe i).trans (by simp)
      have hclSumLe : (∑ j : Fin Φ.clauses.length, if clauseOpen j then (1 : ℤ) else 0) ≤
          Φ.clauses.length :=
        (sum_le_sum fun j (_ : j ∈ univ) ↦ hclTermLe j).trans (by simp)
      have hvarSumEq : (∑ i : Fin Φ.numVars,
          ((if 1 ≤ survLits i then (2 : ℤ) else 0) - (survLits i : ℤ))) =
          ∑ _i : Fin Φ.numVars, (1 : ℤ) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; omega
      have hclSumEq : (∑ j : Fin Φ.clauses.length, if clauseOpen j then (1 : ℤ) else 0) =
          ∑ _j : Fin Φ.clauses.length, (1 : ℤ) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; omega
      have hvarAll : ∀ i : Fin Φ.numVars,
          (if 1 ≤ survLits i then (2 : ℤ) else 0) - (survLits i : ℤ) = 1 :=
        fun i ↦ (sum_eq_sum_iff_of_le fun i' _ ↦ hvarTermLe i').mp hvarSumEq i (mem_univ i)
      have hclAll : ∀ j : Fin Φ.clauses.length, (if clauseOpen j then (1 : ℤ) else 0) = 1 :=
        fun j ↦ (sum_eq_sum_iff_of_le fun j' _ ↦ hclTermLe j').mp hclSumEq j (mem_univ j)
      let τ : Fin Φ.numVars → Bool := fun i ↦ decide (redVarT Φ i ∉ S)
      refine ⟨τ, fun c hc ↦ ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      have hjopen : clauseOpen ⟨j, hj⟩ := by
        have h1 := hclAll ⟨j, hj⟩; split_ifs at h1 with hop
        · exact hop
        · simp at h1
      rcases hjopen.2 with ⟨i, ⟨hclT, htNotS⟩ | ⟨hclF, hfNotS⟩⟩
      · have htau : τ i = true := decide_eq_true htNotS
        rcases (clauseHasLit_iff hj i.2 true).mp hclT with h1 | h2 | h3
        · exact Computability.ThreeSATClause.satisfies_iff.mpr (Or.inl (by simp [h1, htau]))
        · exact Computability.ThreeSATClause.satisfies_iff.mpr
            (Or.inr (Or.inl (by simp [h2, htau])))
        · exact Computability.ThreeSATClause.satisfies_iff.mpr
            (Or.inr (Or.inr (by simp [h3, htau])))
      · have hvi := hvarAll i; dsimp [survLits, survT, survF] at hvi
        have htInS : redVarT Φ i ∈ S := by
          by_contra htNotS; simp [htNotS, hfNotS] at hvi
          by_cases ha : redVarA Φ i ∈ S <;> simp [ha] at hvi
        have htau : τ i = false := decide_eq_false (not_not.mpr htInS)
        rcases (clauseHasLit_iff hj i.2 false).mp hclF with h1 | h2 | h3
        · exact Computability.ThreeSATClause.satisfies_iff.mpr (Or.inl (by simp [h1, htau]))
        · exact Computability.ThreeSATClause.satisfies_iff.mpr
            (Or.inr (Or.inl (by simp [h2, htau])))
        · exact Computability.ThreeSATClause.satisfies_iff.mpr
            (Or.inr (Or.inr (by simp [h3, htau])))
    · rintro ⟨τ, hτ⟩
      let S := satDelSet Φ τ
      have hkS : redK Φ ∉ S := notMem_satDelSet_of_ne Φ τ fun i ↦
        ⟨redVal_ne (by simp), redVal_ne (by simp)⟩
      have hd1S : redD1 Φ ∉ S := notMem_satDelSet_of_ne Φ τ fun i ↦
        ⟨redVal_ne (by simp), redVal_ne (by simp)⟩
      have hd2S : redD2 Φ ∉ S := notMem_satDelSet_of_ne Φ τ fun i ↦
        ⟨redVal_ne (by simp), redVal_ne (by simp)⟩
      have hsrcS : ∀ p : Fin (vimaxRedM Φ), redSrcLeaf Φ p ∉ S := fun p ↦
        notMem_satDelSet_of_ne Φ τ fun i ↦
          ⟨redVal_ne (by have := p.2; simp; omega), redVal_ne (by have := p.2; simp; omega)⟩
      have hsnkS : ∀ q : Fin (vimaxRedM Φ), redSnkLeaf Φ q ∉ S := fun q ↦
        notMem_satDelSet_of_ne Φ τ fun i ↦
          ⟨redVal_ne (by have := q.2; simp; omega), redVal_ne (by have := q.2; simp; omega)⟩
      refine ⟨S, hkS, vimaxRedThreshold_le_of_notMem_leaves Φ S hkS hsrcS hsnkS hd1S hd2S ?_⟩
      have hflowS := maxFlowVal_capS_ge_of_sat Φ hτ
      have hupSK := maxFlowVal_capSK_le_of_sat Φ τ
      dsimp only [S]
      rw [pairVitality_def]; push_cast at hflowS hupSK ⊢; linarith

end ReductionProof

/-! ### 4. Polynomial-Time Computability and $\mathrm{NP}$-Hardness (Theorem 1, ) -/

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

section PolyHelpers
open Computability
variable {α αΓ : Type} {ea : α → List αΓ}
private lemma pconst [Finite αΓ] {β : Type} (eb : β → List Bool) (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pconstU [Finite αΓ] (k : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ k) := computableInPolyTime_const ea unaryUnit k
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end PolyHelpers

private lemma polyClauseHasLit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → Computability.ThreeSATInstance} {fj fi : α → ℕ} (pol : Bool)
    (hΦ : Computability.ComputableInPolyTime ea Computability.encodeThreeSAT fΦ)
    (hj : Computability.ComputableInPolyTime ea Computability.unaryUnit fj)
    (hi : Computability.ComputableInPolyTime ea Computability.unaryUnit fi) :
    Computability.ComputableInPolyTime ea Computability.encodeBool
      (fun x ↦ clauseHasLit (fΦ x) (fj x) (fi x) pol) := by
  let l1 := (peq ((hΦ.prodMk hj).comp Computability.computableInPolyTime_clauseLit1Var) hi).and
    (((hΦ.prodMk hj).comp Computability.computableInPolyTime_clauseLit1Pol).beq_bool
      (pconst Computability.encodeBool pol))
  let l2 := (peq ((hΦ.prodMk hj).comp Computability.computableInPolyTime_clauseLit2Var) hi).and
    (((hΦ.prodMk hj).comp Computability.computableInPolyTime_clauseLit2Pol).beq_bool
      (pconst Computability.encodeBool pol))
  let l3 := (peq ((hΦ.prodMk hj).comp Computability.computableInPolyTime_clauseLit3Var) hi).and
    (((hΦ.prodMk hj).comp Computability.computableInPolyTime_clauseLit3Pol).beq_bool
      (pconst Computability.encodeBool pol))
  exact ((l1.or l2).or l3).of_eq fun x ↦ by rw [clauseHasLit_def]; rfl

/-- `threeSATToVimax` is computable in polynomial time from `Computability.encodeThreeSAT` to
`encodeVimaxInstance` (`arXiv:2302.01227v1`, Appendix A, lines 750–751). -/
theorem computableInPolyTime_threeSATToVimax :
    Computability.ComputableInPolyTime
      Computability.encodeThreeSAT encodeVimaxInstance threeSATToVimax := by
  open Computability in
  let enc0 := encodeThreeSAT
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have pfst1 : ComputableInPolyTime enc1 enc0 Prod.fst := computableInPolyTime_fst enc0 unaryUnit
  have psnd1 : ComputableInPolyTime enc1 unaryUnit Prod.snd :=
    computableInPolyTime_snd enc0 unaryUnit
  have pfst2 : ComputableInPolyTime enc2 enc1 Prod.fst := computableInPolyTime_fst enc1 unaryUnit
  have psnd2 : ComputableInPolyTime enc2 unaryUnit Prod.snd :=
    computableInPolyTime_snd enc1 unaryUnit
  have hn0 := computableInPolyTime_numVars_threeSAT
  have hm0 := computableInPolyTime_numClauses_threeSAT
  have hbase0 := padd (padd hn0 hm0) (pconstU 1)
  have hM0 : ComputableInPolyTime enc0 unaryUnit vimaxRedM :=
    (padd (pmul (pconstU 40) (pmul hbase0 hbase0)) (pconstU 1)).of_eq fun _ ↦ by
      rw [vimaxRedM_def]; ring
  have hNV0 : ComputableInPolyTime enc0 unaryUnit vimaxRedNV :=
    (padd (padd (padd (pconstU 3) (pmul (pconstU 4) hn0)) (pmul (pconstU 2) hm0))
      (pmul (pconstU 2) hM0)).of_eq fun _ ↦ by rw [vimaxRedNV_def]
  have hThr0 : ComputableInPolyTime enc0 unaryUnit vimaxRedThreshold :=
    (pmul (pmul (padd hM0 (pconstU 1)) (padd hM0 (pconstU 1))) (padd hn0 hm0)).of_eq fun _ ↦ by
      rw [vimaxRedThreshold_def]; ring
  have hΦ2 : ComputableInPolyTime enc2 enc0 (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) :=
    pfst2.comp pfst1
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) :=
    pfst2.comp psnd1
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.2) :=
    psnd2
  have hn2 := hΦ2.comp hn0
  have hm2 := hΦ2.comp hm0
  have hM2 := hΦ2.comp hM0
  have hbVar := padd (pconstU 3) (pmul (pconstU 4) hn2)
  have hbCl := padd hbVar (pmul (pconstU 2) hm2)
  have hbSrc := padd hbCl hM2
  have hbSnk := padd hbSrc hM2
  let isVar (r : ℕ) (f : (ThreeSATInstance × ℕ) × ℕ → ℕ)
      (fx : ComputableInPolyTime enc2 unaryUnit f) :=
    ((ple (pconstU 3) fx).and (plt fx hbVar)).and
      (peq (pmod (psub fx (pconstU 3)) (pconstU 4)) (pconstU r))
  let isCl (r : ℕ) (f : (ThreeSATInstance × ℕ) × ℕ → ℕ)
      (fx : ComputableInPolyTime enc2 unaryUnit f) :=
    ((ple hbVar fx).and (plt fx hbCl)).and (peq (pmod (psub fx hbVar) (pconstU 2)) (pconstU r))
  have b1 := (peq hu2 (pconstU 1)).and (peq hv2 (pconstU 2))
  have b2 := ((peq hu2 (pconstU 0)).and (isVar 0 _ hv2)).or
    ((isVar 0 _ hu2).and ((peq hv2 (padd hu2 (pconstU 2))).or (peq hv2 (padd hu2 (pconstU 3)))))
  have huCl := pdiv (psub hu2 hbVar) (pconstU 2)
  have hvCl := pdiv (psub hv2 hbVar) (pconstU 2)
  have huVar := pdiv (psub hu2 (pconstU 3)) (pconstU 4)
  have hvVar := pdiv (psub hv2 (pconstU 3)) (pconstU 4)
  have b3 :=
    ((((isVar 2 _ hu2).or (isVar 3 _ hu2)).and
      ((peq hv2 (padd (pmul (pconstU 4) huVar) (pconstU 4))).or (peq hv2 (pconstU 2)))).or
    (((isVar 1 _ hu2).and (peq hv2 (pconstU 1))).or
    (((peq hu2 (pconstU 0)).and (isCl 0 _ hv2)).or
    (((isCl 1 _ hu2).and (peq hv2 (pconstU 1))).or
    ((((isCl 0 _ hu2).and (isVar 2 _ hv2)).and (polyClauseHasLit true hΦ2 huCl hvVar)).or
    ((((isCl 0 _ hu2).and (isVar 3 _ hv2)).and (polyClauseHasLit false hΦ2 huCl hvVar)).or
    ((((isVar 2 _ hu2).and (isCl 1 _ hv2)).and (polyClauseHasLit true hΦ2 hvCl huVar)).or
     (((isVar 3 _ hu2).and (isCl 1 _ hv2)).and (polyClauseHasLit false hΦ2 hvCl huVar)))))))))
  have b4 := (((ple hbCl hu2).and (plt hu2 hbSrc)).and (peq hv2 (pconstU 0))).or
    ((peq hu2 (pconstU 2)).and ((ple hbSrc hv2).and (plt hv2 hbSnk)))
  have hcap2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ vimaxRedCapRaw q.1.1 q.1.2 q.2) :=
    (b1.ite (padd hn2 hm2)
      (b2.ite (pconstU 2)
        (b3.ite (pconstU 1) (b4.ite (padd (pmul (pconstU 3) hn2) hm2) (pconstU 0))))).of_eq
      fun _ ↦ by dsimp only [Function.comp_apply]; rw [vimaxRedCapRaw_def]
  have hcell : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ encodeUnaryNat (vimaxRedCapRaw q.1.1 q.1.2 q.2)) :=
    hcap2.comp computableInPolyTime_encodeUnaryNat
  have hrow : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : ThreeSATInstance × ℕ ↦
        (List.range (vimaxRedNV p.1)).flatMap fun v ↦ encodeUnaryNat (vimaxRedCapRaw p.1 p.2 v)) :=
    (pfst1.comp hNV0).build_flatMap_bool hcell
  have hmat : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun Φ : ThreeSATInstance ↦
        (List.range (vimaxRedNV Φ)).flatMap fun u ↦
          (List.range (vimaxRedNV Φ)).flatMap fun v ↦ encodeUnaryNat (vimaxRedCapRaw Φ u v)) :=
    hNV0.build_flatMap_bool hrow
  have hhdr : ComputableInPolyTime enc0 (id : List Bool → List Bool)
      (fun Φ : ThreeSATInstance ↦
        encodeUnaryNat (vimaxRedNV Φ) ++ encodeUnaryNat 1 ++
          encodeUnaryNat (vimaxRedThreshold Φ)) :=
    papp (papp (hNV0.comp computableInPolyTime_encodeUnaryNat)
      ((pconstU 1).comp computableInPolyTime_encodeUnaryNat))
      (hThr0.comp computableInPolyTime_encodeUnaryNat)
  refine (papp hhdr hmat).of_encode_eq fun Φ ↦ ?_
  rw [encodeVimaxInstance_def, threeSATToVimax_def]
  congr 1
  refine flatMap_finRange_eq_range (vimaxRedNV Φ) _ _ fun u ↦ ?_
  exact flatMap_finRange_eq_range (vimaxRedNV Φ) _ _ fun _ ↦ rfl

/-- Polynomial-time many-one reduction from `Computability.threeSATLanguage` to
`vimaxLanguage` (`arXiv:2302.01227v1`, Theorem 1, ). -/
theorem polyTimeManyOneReducible_threeSAT_vimax :
    Computability.PolyTimeManyOneReducible
      Computability.encodeThreeSAT encodeVimaxInstance
      Computability.threeSATLanguage vimaxLanguage :=
  Computability.polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToVimax, computableInPolyTime_threeSATToVimax,
      fun Φ ↦ (threeSATToVimax_mem_iff Φ).symm⟩

/-- **Theorem 1** (, `arXiv:2302.01227v1`, Section 3.2 & Appendix A):
The all-pairs vitality-maximization decision problem `vimaxLanguage` is unconditionally
$\mathrm{NP}$-hard under `encodeVimaxInstance`. -/
theorem vimaxLanguage_isNPHard :
    Computability.IsNPHard encodeVimaxInstance vimaxLanguage :=
  Computability.IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_vimax

/-- Concrete yes-instance witness under `threeSATToVimax`:
`threeSATToVimax Computability.satWitnessThreeSAT ∈ vimaxLanguage`. -/
theorem threeSATToVimax_satWitness_mem :
    threeSATToVimax Computability.satWitnessThreeSAT ∈ vimaxLanguage :=
  (threeSATToVimax_mem_iff Computability.satWitnessThreeSAT).mpr
    Computability.satWitnessThreeSAT_mem

/-- Concrete no-instance witness under `threeSATToVimax`:
`threeSATToVimax Computability.unsatWitnessThreeSAT ∉ vimaxLanguage`. -/
theorem threeSATToVimax_unsatWitness_not_mem :
    threeSATToVimax Computability.unsatWitnessThreeSAT ∉ vimaxLanguage :=
  fun h ↦ Computability.unsatWitnessThreeSAT_not_mem
    ((threeSATToVimax_mem_iff Computability.unsatWitnessThreeSAT).mp h)

/-- Non-triviality witness: `vimaxLanguage` contains both positive and negative instances. -/
theorem exists_mem_and_not_mem_vimaxLanguage :
    ∃ I₁ I₂ : VimaxInstance, I₁ ∈ vimaxLanguage ∧ I₂ ∉ vimaxLanguage :=
  ⟨threeSATToVimax Computability.satWitnessThreeSAT,
   threeSATToVimax Computability.unsatWitnessThreeSAT,
   threeSATToVimax_satWitness_mem, threeSATToVimax_unsatWitness_not_mem⟩

end Papers.arxiv_2302_01227
