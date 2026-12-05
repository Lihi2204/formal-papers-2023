module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josu Oca, Montserrat Hermo, Alexander
   Bolotov, "A Correct Algorithm for Identifying Independent Variable Sets in Reactive Systems",
   arXiv:2307.00540, https://arxiv.org/abs/2307.00540. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00540.Projection
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# The `Partition` and `Look_for_dependent_variables` Algorithms, Correctness, and Complexity

This module formalizes Algorithms 1 and 2 (`Partition` and `Look_for_dependent_variables`) from
Section 3 and Theorem 1 (`theorem:algorithm-correct`) and Proposition 1 (`prop:complexity`) from
Section 4 of Oca, Hermo, and Bolotov (`arXiv:2307.00540`).

## Main definitions

- `Papers.arxiv_2307_00540.LTLSolver`: Sound and complete LTL satisfiability oracle over
  `ExtVar E S`, with non-degenerate classical inhabitant `classicalLTLSolver`.
- `Papers.arxiv_2307_00540.diffFormula`, `eqPrimed`, `diffVars`: Auxiliary formulae
  `φ'_W ∧ φ'_Y ∧ ¬φ`, `□(z ↔ z')`, and differing variable set `Z`.
- `Papers.arxiv_2307_00540.whileLoop`, `lookForDependentVariables`: Algorithm 2
  (`Look_for_dependent_variables`) returning `(W, queryCount)`.
- `Papers.arxiv_2307_00540.partition`: Algorithm 1 (`Partition`) returning
  `(partitionSets, queryCount)`.

## Main results

- `Papers.arxiv_2307_00540.lookForDependentVariables_correct`: Theorem 1
  (`theorem:algorithm-correct`) — `Look_for_dependent_variables` returns an independent set `W`
  satisfying `IsInseparable φ W` (no proper nonempty subset splits `Σ_φ ↾ W`).
- `Papers.arxiv_2307_00540.partition_correct`: Soundness, completeness (minimality),
  partitioning, and canonical uniqueness of `Partition`.
- `Papers.arxiv_2307_00540.partition_queries_le`, `partition_univ_queries_le`: Proposition 1
  (`prop:complexity`) — `Partition` always terminates and makes at most `|𝒮|(|𝒮| + 1) / 2`
  queries to the LTL solver.
-/

public section

namespace Papers.arxiv_2307_00540

universe u v

variable {E : Type u} {S : Type v}

/-! ### Abstract sound and complete LTL solver oracle -/

/-- A sound and complete LTL satisfiability solver over extended variables `ℰ ∪ 𝒮 ∪ 𝒮'`. -/
@[ext]
structure LTLSolver (E : Type u) (S : Type v) : Type (max u v) where
  /-- Decision procedure returning `some α` with `α ⊨ ψ` when satisfiable, or `none` when UNSAT. -/
  solve : LTLFormula (ExtVar E S) → Option (ExtTrace E S)
  /-- Soundness: any returned trace models the queried formula. -/
  sound : ∀ ψ α, solve ψ = some α → Sat α ψ
  /-- Completeness: returning `none` certifies unsatisfiability. -/
  complete : ∀ ψ, solve ψ = none → ∀ α, ¬ Sat α ψ

/-- Classical sound and complete LTL solver (witnessing non-vacuity of `LTLSolver E S` for all
alphabets `E` and `S`). -/
noncomputable def classicalLTLSolver : LTLSolver E S where
  solve ψ :=
    @dite _ (∃ α : ExtTrace E S, Sat α ψ) (Classical.propDecidable _)
      (fun h => some h.choose) (fun _ => none)
  sound ψ α h := by
    classical
    by_cases hsat : ∃ β : ExtTrace E S, Sat β ψ
    · simp only [hsat, ↓reduceDIte, Option.some.injEq] at h
      exact h ▸ hsat.choose_spec
    · simp [hsat] at h
  complete ψ h α hα := by
    classical
    have hsat : ∃ β : ExtTrace E S, Sat β ψ := ⟨α, hα⟩
    simp [hsat] at h

/-! ### Auxiliary formulae and differing variable set -/

/-- The query formula `Φ = φ'_W ∧ φ'_Y ∧ ¬φ` constructed by Algorithms 1 and 2. -/
def diffFormula [DecidableEq S] (φ : LTLFormula (E ⊕ S)) (W Y : Finset S) :
    LTLFormula (ExtVar E S) :=
  ((projFormulaFinset W φ).and (projFormulaFinset Y φ)).and (embedFormula φ).neg

/-- The equality lock `□(z ↔ z')` appended in each while-loop iteration of Algorithm 2. -/
def eqPrimed (z : S) : LTLFormula (ExtVar E S) :=
  LTLFormula.always (LTLFormula.iff (.atom (.sys z)) (.atom (.primed z)))

/-- The differing variable set `Z = {z ∈ Y : ∃ i, z ∈ μ_i ↔ z' ∉ μ_i}` (lines 828, 855, 863). -/
noncomputable def diffVars (Y : Finset S) (μ : ExtTrace E S) : Finset S :=
  @Finset.filter S (fun z => ∃ i : ℕ, (ExtVar.sys z ∈ μ i ↔ ExtVar.primed z ∉ μ i))
    (fun _ => Classical.propDecidable _) Y

theorem mem_diffVars_iff {Y : Finset S} {μ : ExtTrace E S} {z : S} :
    z ∈ diffVars Y μ ↔ z ∈ Y ∧ ∃ i : ℕ, (ExtVar.sys z ∈ μ i ↔ ExtVar.primed z ∉ μ i) := by
  classical
  simp [diffVars]

theorem diffVars_subset (Y : Finset S) (μ : ExtTrace E S) : diffVars Y μ ⊆ Y := by
  classical
  exact Finset.filter_subset _ _

theorem sat_diffFormula_iff [DecidableEq S] {φ : LTLFormula (E ⊕ S)} {W Y : Finset S}
    {α : ExtTrace E S} :
    Sat α (diffFormula φ W Y) ↔
      Sat α ((projFormula (W : Set S) φ).and (projFormula (Y : Set S) φ)) ∧
      Sat α (embedFormula φ).neg := by
  simp [diffFormula, projFormulaFinset_eq]

theorem sat_eqPrimed_iff {z : S} {α : ExtTrace E S} :
    Sat α (eqPrimed z) ↔ ∀ i : ℕ, ExtVar.sys z ∈ α i ↔ ExtVar.primed z ∈ α i := by
  simp [eqPrimed, sat_always_iff, Cslib.ωSequence.get_drop]

theorem size_diffFormula [DecidableEq S] (φ : LTLFormula (E ⊕ S)) (W Y : Finset S) :
    (diffFormula φ W Y).size = 3 * φ.size + 3 := by
  simp only [diffFormula, LTLFormula.size_and, LTLFormula.size_neg,
    size_projFormulaFinset, size_embedFormula]
  omega

theorem size_eqPrimed (z : S) : (eqPrimed (E := E) z).size = 20 := by
  rfl

theorem not_mem_diffVars_of_sat_eqPrimed {Y : Finset S} {μ : ExtTrace E S} {z : S}
    (hz : Sat μ (eqPrimed z)) : z ∉ diffVars Y μ := by
  rw [mem_diffVars_iff]
  rintro ⟨_, i, hdiff⟩
  have heq := (sat_eqPrimed_iff.mp hz) i
  tauto

theorem diffVars_subset_sdiff_of_sat_locks [DecidableEq S] {Y R : Finset S} {μ : ExtTrace E S}
    (hR : ∀ v ∈ R, Sat μ (eqPrimed v)) :
    diffVars Y μ ⊆ Y \ R := by
  intro z hz
  rw [Finset.mem_sdiff]
  refine ⟨diffVars_subset Y μ hz, fun hzR => ?_⟩
  exact not_mem_diffVars_of_sat_eqPrimed (hR z hzR) hz

theorem diffVars_nonempty_of_sat_diffFormula [DecidableEq S] {φ : LTLFormula (E ⊕ S)}
    {W Y : Finset S} {μ : ExtTrace E S} (hμ : Sat μ (diffFormula φ W Y)) :
    (diffVars Y μ).Nonempty := by
  rw [sat_diffFormula_iff, sat_and] at hμ
  obtain ⟨i, v, hv, hdiff⟩ := exists_differing_var_in_set φ hμ.1.2 hμ.2
  refine ⟨v, mem_diffVars_iff.mpr ⟨hv, i, ?_⟩⟩
  tauto

/-! ### Semantic invariance lemmas for Algorithms 1 and 2 -/

/-- If `W` and `Y` are disjoint, `U = (W ∪ Y)ᶜ` is independent in `φ`, and `φ'_W ∧ φ'_Y ∧ ¬φ` is
unsatisfiable, then `W` is independent in `φ`. -/
theorem isIndependent_of_diffFormula_unsat [DecidableEq S] (φ : LTLFormula (E ⊕ S))
    {W Y : Finset S} (hdisj : Disjoint W Y)
    (hUind : IsIndependent φ (((W : Set S) ∪ (Y : Set S))ᶜ))
    (hunsat : ∀ α : ExtTrace E S, ¬ Sat α (diffFormula φ W Y)) :
    IsIndependent φ (W : Set S) := by
  rw [isIndependent_iff_forall_sat_projFormula]
  intro α hα
  let U : Set S := ((W : Set S) ∪ (Y : Set S))ᶜ
  have hdisjSet : Disjoint (W : Set S) (Y : Set S) := Finset.disjoint_coe.mpr hdisj
  have hWU : Disjoint (W : Set S) U := by
    rw [Set.disjoint_left]; intro s hsW hsU; exact hsU (Or.inl hsW)
  have hUY : Disjoint U (Y : Set S) := by
    rw [Set.disjoint_left]; intro s hsU hsY; exact hsU (Or.inr hsY)
  have hWcEq : (W : Set S)ᶜ = U ∪ (Y : Set S) := by
    ext s
    simp only [U, Set.mem_compl_iff, Set.mem_union]
    constructor
    · intro hsW
      by_cases hsY : s ∈ (Y : Set S)
      · exact Or.inr hsY
      · exact Or.inl (by rintro (h | h) <;> contradiction)
    · rintro (hU | hY) hW
      · exact hU (Or.inl hW)
      · exact Set.disjoint_left.mp hdisjSet hW hY
  have hmem : restrictUnprimed α ∈
      traceJoin (W : Set S) (U ∪ (Y : Set S))
        (traceSetProj (W : Set S) (models φ))
        (traceSetProj (U ∪ (Y : Set S)) (models φ)) := by
    have h := mem_traceJoin_of_sat_projFormula_and φ disjoint_compl_right hα
    rw [Set.union_compl_self, traceProj_univ, hWcEq] at h
    exact h
  have hUYsplit : traceSetProj (U ∪ (Y : Set S)) (models φ) =
      traceJoin U (Y : Set S) (traceSetProj U (models φ))
        (traceSetProj (Y : Set S) (models φ)) := by
    rw [Set.union_comm, (isIndependent_iff_forall_disjoint_join φ U).mp hUind (Y : Set S) hUY.symm,
      traceJoin_comm]
  have hWUsplit : traceSetProj ((W : Set S) ∪ U) (models φ) =
      traceJoin (W : Set S) U (traceSetProj (W : Set S) (models φ))
        (traceSetProj U (models φ)) :=
    (isIndependent_iff_forall_disjoint_join φ U).mp hUind (W : Set S) hWU
  have hmem' : restrictUnprimed α ∈
      traceJoin ((W : Set S) ∪ U) (U ∪ (Y : Set S))
        (traceSetProj ((W : Set S) ∪ U) (models φ))
        (traceSetProj (U ∪ (Y : Set S)) (models φ)) := by
    rw [mem_traceJoin_iff] at hmem ⊢
    rcases hmem with ⟨hover, hWmem, hUYmem⟩
    refine ⟨?_, ?_, hUYmem⟩
    · have hunion : ((W : Set S) ∪ U) ∪ (U ∪ (Y : Set S)) = Set.univ := by
        ext s; simp only [U, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
      rw [hunion]; exact isTraceOver_univ _
    · rw [hWUsplit, mem_traceJoin_iff]
      have hUY' := hUYmem
      rw [hUYsplit, mem_traceJoin_iff] at hUY'
      refine ⟨isTraceOver_traceProj _ _, ?_, ?_⟩
      · rw [traceProj_traceProj_of_subset Set.subset_union_left]
        exact hWmem
      · rw [traceProj_traceProj_of_subset Set.subset_union_right]
        have hprojU : traceProj U (traceProj (U ∪ (Y : Set S)) (restrictUnprimed α)) =
            traceProj U (restrictUnprimed α) :=
          traceProj_traceProj_of_subset Set.subset_union_left _
        rw [← hprojU]
        exact hUY'.2.1
  have hcov : (W : Set S) ∪ (Y : Set S) ∪ U = Set.univ := by
    ext s; simp only [U, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
  obtain ⟨αhat, hrest, hsatWY⟩ :=
    exists_extTrace_sat_projFormula_and φ hdisjSet hcov hmem'
  by_contra hnot
  apply hunsat αhat
  rw [sat_diffFormula_iff]
  refine ⟨hsatWY, ?_⟩
  rw [sat_neg, sat_embedFormula_iff, hrest, ← mem_models_iff]
  exact hnot

/-- Core Boolean-algebra step for Theorem 1: if `W` is an atomic subset (`IsAtomicSubset φ W`),
`U = (W ∪ Y)ᶜ` is independent in `φ`, `z ∈ Y`, and the while-loop exits at `z` (so
`diffFormula φ W Y ∧ ⋀_{v ∈ R'} □(v ↔ v')` is satisfiable while conjoining `□(z ↔ z')` is
unsatisfiable), then `W ∪ {z}` remains an atomic subset (`IsAtomicSubset φ (W ∪ {z})`). -/
theorem isAtomicSubset_insert_of_whileLoop_unsat [DecidableEq S] (φ : LTLFormula (E ⊕ S))
    {W Y R' : Finset S} {z : S}
    (hdisj : Disjoint W Y)
    (hUind : IsIndependent φ (((W : Set S) ∪ (Y : Set S))ᶜ))
    (hAtom : IsAtomicSubset φ (W : Set S))
    (hz : z ∈ Y)
    (hSat : ∃ ν : ExtTrace E S, Sat ν (diffFormula φ W Y) ∧ ∀ v ∈ R', Sat ν (eqPrimed v))
    (hUnsat : ∀ α : ExtTrace E S,
      Sat α (diffFormula φ W Y) → (∀ v ∈ R', Sat α (eqPrimed v)) → ¬ Sat α (eqPrimed z)) :
    IsAtomicSubset φ ((insert z W : Finset S) : Set S) := by
  have hdisjSet : Disjoint (W : Set S) (Y : Set S) := Finset.disjoint_coe.mpr hdisj
  have hmemOfSub : ∀ A : Set S, IsIndependent φ A → (W : Set S) ⊆ A → z ∈ A := by
    intro A hA hWA
    by_contra hzNotA
    let U : Set S := ((W : Set S) ∪ (Y : Set S))ᶜ
    let V : Set S := (Y : Set S) \ A
    have hVeq : V = Uᶜ ∩ Aᶜ := by
      ext s
      simp only [V, U, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff, not_not, Set.mem_union]
      constructor
      · rintro ⟨hsY, hsNotA⟩
        exact ⟨Or.inr hsY, hsNotA⟩
      · rintro ⟨hsW | hsY, hsNotA⟩
        · exact (hsNotA (hWA hsW)).elim
        · exact ⟨hsY, hsNotA⟩
    have hVind : IsIndependent φ V := by
      rw [hVeq]
      exact isIndependent_inter (isIndependent_compl hUind) (isIndependent_compl hA)
    obtain ⟨ν, hνDiff, hνLocks⟩ := hSat
    rw [sat_diffFormula_iff, sat_and] at hνDiff
    rcases hνDiff with ⟨⟨hνW, hνY⟩, hνNeg⟩
    rw [sat_projFormula_iff] at hνW hνY
    let νtilde : ExtTrace E S :=
      ⟨fun i => {v | match v with
        | .env e => ExtVar.env e ∈ ν i
        | .sys s => ExtVar.sys s ∈ ν i
        | .primed s => (s ∈ V ∧ ExtVar.sys s ∈ ν i) ∨ (s ∉ V ∧ ExtVar.primed s ∈ ν i)}⟩
    have hrest : restrictUnprimed νtilde = restrictUnprimed ν := by
      apply Cslib.ωSequence.ext
      intro i; ext v
      cases v <;> simp [νtilde]
    have hdisjWV : Disjoint (W : Set S) V := by
      rw [Set.disjoint_left]
      intro s hsW hsV
      exact hsV.2 (hWA hsW)
    have hunpW : unprimeTrace (W : Set S) νtilde = unprimeTrace (W : Set S) ν := by
      apply Cslib.ωSequence.ext
      intro i; ext v
      cases v with
      | inl e => simp [νtilde]
      | inr s =>
        by_cases hsW : s ∈ (W : Set S)
        · have hsNotV : s ∉ V := Set.disjoint_left.mp hdisjWV hsW
          rw [mem_unprimeTrace_inr_of_mem hsW, mem_unprimeTrace_inr_of_mem hsW]
          simp [νtilde, hsNotV]
        · rw [mem_unprimeTrace_inr_of_not_mem hsW, mem_unprimeTrace_inr_of_not_mem hsW]
          simp [νtilde]
    have hγ_V : traceProj V (unprimeTrace (Y : Set S) νtilde) =
        traceProj V (unprimeTrace (W : Set S) ν) := by
      apply Cslib.ωSequence.ext
      intro i; ext v
      cases v with
      | inl e => simp [νtilde]
      | inr s =>
        simp only [mem_traceProj_inr_iff]
        by_cases hsV : s ∈ V
        · have hsY : s ∈ (Y : Set S) := hsV.1
          have hsNotW : s ∉ (W : Set S) := Set.disjoint_right.mp hdisjWV hsV
          rw [mem_unprimeTrace_inr_of_mem hsY, mem_unprimeTrace_inr_of_not_mem hsNotW]
          simp [νtilde, hsV]
        · simp [hsV]
    have hγ_Vc : traceProj Vᶜ (unprimeTrace (Y : Set S) νtilde) =
        traceProj Vᶜ (unprimeTrace (Y : Set S) ν) := by
      apply Cslib.ωSequence.ext
      intro i; ext v
      cases v with
      | inl e => simp [νtilde]
      | inr s =>
        simp only [mem_traceProj_inr_iff, Set.mem_compl_iff]
        by_cases hsV : s ∈ V
        · simp [hsV]
        · by_cases hsY : s ∈ (Y : Set S)
          · rw [mem_unprimeTrace_inr_of_mem hsY, mem_unprimeTrace_inr_of_mem hsY]
            simp [νtilde, hsV]
          · rw [mem_unprimeTrace_inr_of_not_mem hsY, mem_unprimeTrace_inr_of_not_mem hsY]
            simp [νtilde]
    have hνtildeY : Sat (unprimeTrace (Y : Set S) νtilde) φ := by
      rw [← mem_models_iff, ← isIndependent_iff.mp hVind, mem_traceJoin_iff,
        mem_traceSetProj_iff, mem_traceSetProj_iff]
      refine ⟨by rw [Set.union_compl_self]; exact isTraceOver_univ _, ?_, ?_⟩
      · rw [hγ_V]; exact ⟨unprimeTrace (W : Set S) ν, mem_models_iff.mpr hνW, rfl⟩
      · rw [hγ_Vc]; exact ⟨unprimeTrace (Y : Set S) ν, mem_models_iff.mpr hνY, rfl⟩
    have hνtildeDiff : Sat νtilde (diffFormula φ W Y) := by
      rw [sat_diffFormula_iff, sat_and, sat_projFormula_iff, sat_projFormula_iff, sat_neg,
        sat_embedFormula_iff, hunpW, hrest]
      rw [sat_neg, sat_embedFormula_iff] at hνNeg
      exact ⟨⟨hνW, hνtildeY⟩, hνNeg⟩
    have hνtildeLocks : ∀ v ∈ R', Sat νtilde (eqPrimed v) := by
      intro v hv
      rw [sat_eqPrimed_iff]
      intro i
      by_cases hvV : v ∈ V
      · simp [νtilde, hvV]
      · have heq := sat_eqPrimed_iff.mp (hνLocks v hv) i
        simpa [νtilde, hvV] using heq
    have hνtildeZ : Sat νtilde (eqPrimed z) := by
      rw [sat_eqPrimed_iff]
      intro i
      have hzV : z ∈ V := ⟨hz, hzNotA⟩
      simp [νtilde, hzV]
    exact hUnsat νtilde hνtildeDiff hνtildeLocks hνtildeZ
  rw [isAtomicSubset_iff]
  intro A hA
  rcases isAtomicSubset_iff.mp hAtom A hA with hWA | hDisjWA
  · left
    have hzA : z ∈ A := hmemOfSub A hA hWA
    intro s hs
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hs
    rcases hs with rfl | hsW
    · exact hzA
    · exact hWA hsW
  · right
    have hWAc : (W : Set S) ⊆ Aᶜ := hDisjWA.subset_compl_right
    have hzAc : z ∈ Aᶜ := hmemOfSub Aᶜ (isIndependent_compl hA) hWAc
    rw [Finset.coe_insert, Set.disjoint_insert_left]
    exact ⟨hzAc, hDisjWA⟩

/-! ### Algorithm 2 (`Look_for_dependent_variables`) and its while-loop -/

/-- The inner `while model` loop of Algorithm 2 (`Look_for_dependent_variables`, lines 847–857),
returning `(some z, queryCount)` when a variable `z ∈ Y \ R` makes `Φ ∧ □(z ↔ z')` unsatisfiable.
Termination is guaranteed by `Finset.card (Y \ R)`. -/
noncomputable def whileLoop [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (Y R : Finset S)
    (Φ : LTLFormula (ExtVar E S))
    (Z : Finset S) : Option S × ℕ :=
  if hZ : (Z ∩ (Y \ R)).Nonempty then
    let z := (chooseDep Φ (Z ∩ (Y \ R)) hZ).1
    let hzMem : z ∈ Z ∩ (Y \ R) := (chooseDep Φ (Z ∩ (Y \ R)) hZ).2
    let Φ' := Φ.and (eqPrimed z)
    match solver.solve Φ' with
    | none => (some z, 1)
    | some ν =>
        let Z' := diffVars Y ν
        have hlt : (Y \ insert z R).card < (Y \ R).card := by
          have hzYR : z ∈ Y \ R := (Finset.mem_inter.mp hzMem).2
          have heq : Y \ insert z R = (Y \ R).erase z := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto
          rw [heq]
          exact Finset.card_erase_lt_of_mem hzYR
        let res := whileLoop solver chooseDep Y (insert z R) Φ' Z'
        (res.1, res.2 + 1)
  else
    (none, 0)
termination_by (Y \ R).card

/-- Semantic invariant for the accumulated loop formula `Φ` inside `whileLoop`. -/
def LoopFormulaOk [DecidableEq S] (φ : LTLFormula (E ⊕ S)) (W Y R : Finset S)
    (Φ : LTLFormula (ExtVar E S)) : Prop :=
  ∀ α : ExtTrace E S, Sat α Φ ↔ Sat α (diffFormula φ W Y) ∧ ∀ v ∈ R, Sat α (eqPrimed v)

/-- Specification of `whileLoop`: under the loop invariant, `whileLoop` returns `(some z, q)`
with `z ∈ Y \ R`, an exact SAT/UNSAT lock set `R'` (`R ⊆ R' ⊆ Y`, `z ∉ R'`), and
`1 ≤ q ≤ (Y \ R).card`. -/
theorem whileLoop_spec [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S)) (W Y : Finset S) :
    ∀ (k : ℕ) (R : Finset S) (Φ : LTLFormula (ExtVar E S)) (Z : Finset S) (μ : ExtTrace E S),
      (Y \ R).card = k →
      R ⊆ Y →
      LoopFormulaOk φ W Y R Φ →
      Sat μ Φ →
      Z = diffVars Y μ →
      ∃ (z : S) (q : ℕ) (R' : Finset S),
        whileLoop solver chooseDep Y R Φ Z = (some z, q) ∧
        z ∈ Y \ R ∧
        R ⊆ R' ∧ R' ⊆ Y ∧ z ∉ R' ∧
        (∃ ν : ExtTrace E S, Sat ν (diffFormula φ W Y) ∧ ∀ v ∈ R', Sat ν (eqPrimed v)) ∧
        (∀ α : ExtTrace E S, Sat α (diffFormula φ W Y) →
          (∀ v ∈ R', Sat α (eqPrimed v)) → ¬ Sat α (eqPrimed z)) ∧
        1 ≤ q ∧ q ≤ (Y \ R).card := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro R Φ Z μ hk hRY hOk hμ hZeq
    have hμParts : Sat μ (diffFormula φ W Y) ∧ ∀ v ∈ R, Sat μ (eqPrimed v) := (hOk μ).mp hμ
    have hZsub : Z ⊆ Y \ R := hZeq ▸ diffVars_subset_sdiff_of_sat_locks hμParts.2
    have hZne : Z.Nonempty := hZeq ▸ diffVars_nonempty_of_sat_diffFormula hμParts.1
    have hinterEq : Z ∩ (Y \ R) = Z := Finset.inter_eq_left.mpr hZsub
    have hZinterNe : (Z ∩ (Y \ R)).Nonempty := hinterEq.symm ▸ hZne
    rw [whileLoop]
    simp only [hZinterNe, ↓reduceDIte]
    set z := (chooseDep Φ (Z ∩ (Y \ R)) hZinterNe).1
    have hzMem : z ∈ Z ∩ (Y \ R) := (chooseDep Φ (Z ∩ (Y \ R)) hZinterNe).2
    have hzYR : z ∈ Y \ R := (Finset.mem_inter.mp hzMem).2
    have hzY : z ∈ Y := (Finset.mem_sdiff.mp hzYR).1
    have hzNotR : z ∉ R := (Finset.mem_sdiff.mp hzYR).2
    let Φ' := Φ.and (eqPrimed z)
    cases hsolve : solver.solve Φ' with
    | none =>
      refine ⟨z, 1, R, rfl, hzYR, Finset.Subset.rfl, hRY, hzNotR, ⟨μ, hμParts⟩, ?_, le_rfl, ?_⟩
      · intro α hαDiff hαLocks hαZ
        exact solver.complete Φ' hsolve α ((sat_and _ _ _).mpr ⟨(hOk α).mpr ⟨hαDiff, hαLocks⟩, hαZ⟩)
      · exact Finset.card_pos.mpr ⟨z, hzYR⟩
    | some ν =>
      have hνSat : Sat ν Φ' := solver.sound Φ' ν hsolve
      have hOk' : LoopFormulaOk φ W Y (insert z R) Φ' := by
        intro α
        simp only [Φ', sat_and, hOk α, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, ?_⟩
          rintro v (rfl | hv)
          · exact h3
          · exact h2 v hv
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun v hv => h2 v (Or.inr hv)⟩, h2 z (Or.inl rfl)⟩
      have heqSdiff : Y \ insert z R = (Y \ R).erase z := by
        ext x; simp [Finset.mem_sdiff, Finset.mem_insert]; tauto
      have hcardEq : (Y \ insert z R).card + 1 = (Y \ R).card := by
        rw [heqSdiff]
        exact Finset.card_erase_add_one hzYR
      have hlt : (Y \ insert z R).card < k := by omega
      have hR'sub : insert z R ⊆ Y := Finset.insert_subset_iff.mpr ⟨hzY, hRY⟩
      obtain ⟨zOut, qRec, R', hrec, hzOutMem, hRsub, hR'Y, hzOutNotR', hSatR', hUnsatR', hq1,
        hq2⟩ := ih (Y \ insert z R).card hlt (insert z R) Φ' (diffVars Y ν) ν rfl hR'sub hOk'
          hνSat rfl
      refine ⟨zOut, qRec + 1, R', by simp [Φ', hrec],
        ?_, (Finset.subset_insert z R).trans hRsub, hR'Y, hzOutNotR', hSatR', hUnsatR',
        by omega, by omega⟩
      have hsubYR : Y \ insert z R ⊆ Y \ R := Finset.sdiff_subset_sdiff Finset.Subset.rfl
        (Finset.subset_insert z R)
      exact hsubYR hzOutMem

/-- Algorithm 2 (`Look_for_dependent_variables`, lines 839–867), returning `(W_out, queryCount)`.
Termination is guaranteed by `Y.card`. -/
noncomputable def lookForDependentVariables [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S))
    (Φ : LTLFormula (ExtVar E S))
    (Z W Y : Finset S) : Finset S × ℕ :=
  let loopRes := whileLoop solver chooseDep Y ∅ Φ Z
  match loopRes.1 with
  | none => (W, loopRes.2)
  | some z =>
      if hz : z ∈ Y then
        let W' := insert z W
        let Y' := Y.erase z
        let Φ' := diffFormula φ W' Y'
        match solver.solve Φ' with
        | none => (W', loopRes.2 + 1)
        | some ν =>
            let Z' := diffVars Y' ν
            have hlt : Y'.card < Y.card := Finset.card_erase_lt_of_mem hz
            let recRes := lookForDependentVariables solver chooseDep φ Φ' Z' W' Y'
            (recRes.1, loopRes.2 + 1 + recRes.2)
      else
        (W, loopRes.2)
termination_by Y.card

/-- Inductive correctness and query-count specification of `lookForDependentVariables`. -/
theorem lookForDependentVariables_spec [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S)) :
    ∀ (k : ℕ) (Φ : LTLFormula (ExtVar E S)) (Z W Y : Finset S) (μ : ExtTrace E S),
      Y.card = k →
      Disjoint W Y →
      IsIndependent φ (((W : Set S) ∪ (Y : Set S))ᶜ) →
      IsAtomicSubset φ (W : Set S) →
      Φ = diffFormula φ W Y →
      Sat μ Φ →
      Z = diffVars Y μ →
      let res := lookForDependentVariables solver chooseDep φ Φ Z W Y
      W ⊆ res.1 ∧
      res.1 ⊆ W ∪ Y ∧
      IsIndependent φ (res.1 : Set S) ∧
      IsInseparable φ (res.1 : Set S) ∧
      2 * res.2 + (((W ∪ Y) \ res.1).card + 1) * (((W ∪ Y) \ res.1).card + 2) ≤
        (Y.card + 1) * (Y.card + 2) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro Φ Z W Y μ hk hdisj hUind hAtom hΦ hμ hZeq
    have hOk0 : LoopFormulaOk φ W Y ∅ Φ := by
      intro α; simp [hΦ]
    obtain ⟨z, q₁, R', hloop, hzY0, _, _, _, hSatR', hUnsatR', _, hq₁le⟩ :=
      whileLoop_spec solver chooseDep φ W Y Y.card ∅ Φ Z μ (by simp) (Finset.empty_subset Y)
        hOk0 hμ hZeq
    have hzY : z ∈ Y := (Finset.mem_sdiff.mp hzY0).1
    have hq₁leY : q₁ ≤ Y.card := by simpa using hq₁le
    have hAtom' : IsAtomicSubset φ ((insert z W : Finset S) : Set S) :=
      isAtomicSubset_insert_of_whileLoop_unsat φ hdisj hUind hAtom hzY hSatR' hUnsatR'
    let W' := insert z W
    let Y' := Y.erase z
    have hdisj' : Disjoint W' Y' := by
      rw [Finset.disjoint_left]
      intro x hxW' hxY'
      rw [Finset.mem_insert] at hxW'
      rw [Finset.mem_erase] at hxY'
      rcases hxW' with rfl | hxW
      · exact hxY'.1 rfl
      · exact Finset.disjoint_left.mp hdisj hxW hxY'.2
    have hunionEq : W' ∪ Y' = W ∪ Y := by
      ext x
      simp only [W', Y', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hxz : x = z
      · subst hxz; simp [hzY]
      · simp [hxz]
    have hUind' : IsIndependent φ (((W' : Set S) ∪ (Y' : Set S))ᶜ) := by
      have hset : ((W' : Set S) ∪ (Y' : Set S)) = ((W : Set S) ∪ (Y : Set S)) := by
        rw [← Finset.coe_union, ← Finset.coe_union, hunionEq]
      rwa [hset]
    have hY'card : Y'.card + 1 = Y.card := Finset.card_erase_add_one hzY
    have hlt : Y'.card < k := by omega
    rw [lookForDependentVariables]
    simp only [hloop, hzY, ↓reduceDIte]
    cases hsolve : solver.solve (diffFormula φ W' Y') with
    | none =>
      have hIndW' : IsIndependent φ (W' : Set S) :=
        isIndependent_of_diffFormula_unsat φ hdisj' hUind' (solver.complete _ hsolve)
      have hInsepW' : IsInseparable φ (W' : Set S) :=
        isInseparable_of_isIndependent_of_isAtomicSubset hIndW' hAtom'
      have hremEq : (W ∪ Y) \ W' = Y' := by
        rw [← hunionEq]
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h2, hnot⟩
          · exact (hnot h1).elim
          · exact h2
        · intro hxY'
          exact ⟨Or.inr hxY', fun hxW' => Finset.disjoint_left.mp hdisj' hxW' hxY'⟩
      refine ⟨Finset.subset_insert z W, ?_, hIndW', hInsepW', ?_⟩
      · rw [← hunionEq]; exact Finset.subset_union_left
      · rw [hremEq]
        nlinarith
    | some ν =>
      have hνSat : Sat ν (diffFormula φ W' Y') := solver.sound _ ν hsolve
      obtain ⟨hW'sub, hSubUnion', hIndOut, hInsepOut, hqRec⟩ :=
        ih Y'.card hlt (diffFormula φ W' Y') (diffVars Y' ν) W' Y' ν rfl hdisj' hUind' hAtom'
          rfl hνSat rfl
      refine ⟨(Finset.subset_insert z W).trans hW'sub, ?_, hIndOut, hInsepOut, ?_⟩
      · rwa [← hunionEq]
      · rw [← hunionEq]
        nlinarith

/-- Theorem 1 (`theorem:algorithm-correct`, `main.tex:918-922`):
Given an LTL specification `φ`, a partition `𝒮 = W ∪ U ∪ Y` with `U` independent in `φ`,
`W` satisfying the minimality precondition (`IsInseparable φ W`, e.g. `W = {x}`), and a model `μ`
of `Φ = φ'_W ∧ φ'_Y ∧ ¬φ` with `Z = {z ∈ Y : ∃ i, z ∈ μ_i ↔ z' ∉ μ_i}`, the function
`Look_for_dependent_variables` returns `W_out` guaranteeing that:
1. `W_out` is independent in `φ`, and
2. for every proper nonempty subset `U' ⊂ W_out`,
   `Σ_φ ↾ W_out ≠ (Σ_φ ↾ U') ⋈ (Σ_φ ↾ (W_out \ U'))` (hence no proper nonempty subset of
   `W_out` is independent in `φ`). -/
theorem lookForDependentVariables_correct [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S)) {Φ : LTLFormula (ExtVar E S)} {Z W Y : Finset S}
    {μ : ExtTrace E S}
    (hdisj : Disjoint W Y)
    (hUind : IsIndependent φ (((W : Set S) ∪ (Y : Set S))ᶜ))
    (hPre : IsInseparable φ (W : Set S))
    (hΦ : Φ = diffFormula φ W Y)
    (hμ : Sat μ Φ)
    (hZeq : Z = diffVars Y μ) :
    let W_out := (lookForDependentVariables solver chooseDep φ Φ Z W Y).1
    IsIndependent φ (W_out : Set S) ∧
    ∀ U' : Set S, U' ⊂ (W_out : Set S) → U'.Nonempty →
      traceSetProj (W_out : Set S) (models φ) ≠
        traceJoin U' ((W_out : Set S) \ U')
          (traceSetProj U' (models φ)) (traceSetProj ((W_out : Set S) \ U') (models φ)) := by
  have hspec := lookForDependentVariables_spec solver chooseDep φ Y.card Φ Z W Y μ rfl hdisj
    hUind (isAtomicSubset_of_isInseparable hPre) hΦ hμ hZeq
  exact ⟨hspec.2.2.1, isInseparable_iff.mp hspec.2.2.2.1⟩

/-! ### Algorithm 1 (`Partition`), full correctness, and polynomial query complexity -/

/-- Algorithm 1 (`Partition`, lines 811–833), returning `(partitionSets, queryCount)`.
Termination is guaranteed by `rem.card`. -/
noncomputable def partition [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseSeed : (rem : Finset S) → rem.Nonempty → {x : S // x ∈ rem})
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S))
    (rem : Finset S) : Finset (Finset S) × ℕ :=
  if hrem : rem.Nonempty then
    let x := (chooseSeed rem hrem).1
    let W₀ : Finset S := {x}
    let Y₀ : Finset S := rem.erase x
    let Φ := diffFormula φ W₀ Y₀
    let stepRes : Finset S × ℕ :=
      match solver.solve Φ with
      | none => (W₀, 1)
      | some μ =>
          let Z := diffVars Y₀ μ
          let depRes := lookForDependentVariables solver chooseDep φ Φ Z W₀ Y₀
          (depRes.1, 1 + depRes.2)
    let W := stepRes.1
    let q₁ := stepRes.2
    if hsub : W.Nonempty ∧ W ⊆ rem then
      have hlt : (rem \ W).card < rem.card := by
        obtain ⟨w, hw⟩ := hsub.1
        have hwRem : w ∈ rem := hsub.2 hw
        have hss : rem \ W ⊂ rem := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          intro hEq
          have hwSdiff : w ∈ rem \ W := hEq.symm ▸ hwRem
          exact (Finset.mem_sdiff.mp hwSdiff).2 hw
        exact Finset.card_lt_card hss
      let restRes := partition solver chooseSeed chooseDep φ (rem \ W)
      (insert W restRes.1, q₁ + restRes.2)
    else
      ({W}, q₁)
  else
    (∅, 0)
termination_by rem.card

/-- Inductive soundness, completeness (minimality), partitioning, and quadratic query bound
for `partition` on any remaining variable set `rem` whose complement is independent in `φ`. -/
theorem partition_spec [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseSeed : (rem : Finset S) → rem.Nonempty → {x : S // x ∈ rem})
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S)) :
    ∀ (k : ℕ) (rem : Finset S),
      rem.card = k →
      IsIndependent φ (rem : Set S)ᶜ →
      let res := partition solver chooseSeed chooseDep φ rem
      (∀ W ∈ res.1, W.Nonempty ∧ IsIndependent φ (W : Set S) ∧ IsInseparable φ (W : Set S)) ∧
      (∀ W₁ ∈ res.1, ∀ W₂ ∈ res.1, W₁ ≠ W₂ → Disjoint W₁ W₂) ∧
      res.1.biUnion id = rem ∧
      2 * res.2 ≤ rem.card * (rem.card + 1) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro rem hk hUind
    rw [partition]
    by_cases hrem : rem.Nonempty
    · simp only [hrem, ↓reduceDIte]
      set x := (chooseSeed rem hrem).1
      have hxRem : x ∈ rem := (chooseSeed rem hrem).2
      let W₀ : Finset S := {x}
      let Y₀ : Finset S := rem.erase x
      have hdisj0 : Disjoint W₀ Y₀ := by
        simp [W₀, Y₀]
      have hunion0 : W₀ ∪ Y₀ = rem := by
        ext s
        simp only [W₀, Y₀, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
        by_cases hsx : s = x
        · subst hsx; simp [hxRem]
        · simp [hsx]
      have hUind0 : IsIndependent φ (((W₀ : Set S) ∪ (Y₀ : Set S))ᶜ) := by
        rwa [← Finset.coe_union, hunion0]
      have hY₀card : Y₀.card + 1 = rem.card := Finset.card_erase_add_one hxRem
      -- Obtain stepRes properties uniformly for UNSAT and SAT branches.
      have hstep : ∃ (W : Finset S) (q₁ : ℕ),
          (match solver.solve (diffFormula φ W₀ Y₀) with
            | none => (W₀, 1)
            | some μ =>
                let depRes := lookForDependentVariables solver chooseDep φ
                  (diffFormula φ W₀ Y₀) (diffVars Y₀ μ) W₀ Y₀
                (depRes.1, 1 + depRes.2)) = (W, q₁) ∧
          W.Nonempty ∧ W ⊆ rem ∧
          IsIndependent φ (W : Set S) ∧
          IsInseparable φ (W : Set S) ∧
          2 * q₁ + (rem \ W).card * ((rem \ W).card + 1) ≤ rem.card * (rem.card + 1) := by
        cases hsolve : solver.solve (diffFormula φ W₀ Y₀) with
        | none =>
          have hIndW₀ : IsIndependent φ (W₀ : Set S) :=
            isIndependent_of_diffFormula_unsat φ hdisj0 hUind0 (solver.complete _ hsolve)
          have hInsepW₀ : IsInseparable φ (W₀ : Set S) :=
            isInseparable_of_isIndependent_of_isAtomicSubset hIndW₀
              (by simpa [W₀] using isAtomicSubset_singleton φ x)
          have hremSdiff : rem \ W₀ = Y₀ := by
            ext s; simp [W₀, Y₀, Finset.mem_sdiff, Finset.mem_erase, and_comm]
          refine ⟨W₀, 1, rfl, ⟨x, Finset.mem_singleton_self x⟩,
            Finset.singleton_subset_iff.mpr hxRem, hIndW₀, hInsepW₀, ?_⟩
          rw [hremSdiff]
          nlinarith
        | some μ =>
          have hμSat : Sat μ (diffFormula φ W₀ Y₀) := solver.sound _ μ hsolve
          have hspec := lookForDependentVariables_spec solver chooseDep φ Y₀.card
            (diffFormula φ W₀ Y₀) (diffVars Y₀ μ) W₀ Y₀ μ rfl hdisj0 hUind0
            (by simpa [W₀] using isAtomicSubset_singleton φ x) rfl hμSat rfl
          set depRes := lookForDependentVariables solver chooseDep φ
            (diffFormula φ W₀ Y₀) (diffVars Y₀ μ) W₀ Y₀
          have hWne : depRes.1.Nonempty := ⟨x, hspec.1 (Finset.mem_singleton_self x)⟩
          have hWsub : depRes.1 ⊆ rem := hunion0 ▸ hspec.2.1
          refine ⟨depRes.1, 1 + depRes.2, rfl, hWne, hWsub, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
          have hq := hspec.2.2.2.2
          rw [hunion0] at hq
          nlinarith
      rcases hstep with ⟨W, q₁, hstepEq, hWne, hWsub, hWind, hWinsep, hq₁bound⟩
      rw [hstepEq]
      dsimp only
      have hsubPair : W.Nonempty ∧ W ⊆ rem := ⟨hWne, hWsub⟩
      simp only [hsubPair, and_self, ↓reduceDIte]
      have hlt : (rem \ W).card < k := by
        obtain ⟨w, hw⟩ := hWne
        have hss : rem \ W ⊂ rem := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          intro hEq
          exact (Finset.mem_sdiff.mp (hEq.symm ▸ hWsub hw)).2 hw
        rw [← hk]
        exact Finset.card_lt_card hss
      have hUindNext : IsIndependent φ ((rem \ W : Finset S) : Set S)ᶜ := by
        have hcompl : ((rem \ W : Finset S) : Set S)ᶜ = (rem : Set S)ᶜ ∪ (W : Set S) := by
          ext s; simp only [Finset.coe_sdiff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]
          tauto
        rw [hcompl]
        exact isIndependent_union hUind hWind
      obtain ⟨hrestProps, hrestDisj, hrestCover, hrestQ⟩ :=
        ih (rem \ W).card hlt (rem \ W) rfl hUindNext
      set restRes := partition solver chooseSeed chooseDep φ (rem \ W)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        rw [Finset.mem_insert] at hA
        rcases hA with rfl | hArest
        · exact ⟨hWne, hWind, hWinsep⟩
        · exact hrestProps A hArest
      · intro W₁ hW₁ W₂ hW₂ hne
        have hsubSdiff : ∀ A ∈ restRes.1, A ⊆ rem \ W := by
          intro A hA x hx
          rw [← hrestCover, Finset.mem_biUnion]
          exact ⟨A, hA, hx⟩
        rw [Finset.mem_insert] at hW₁ hW₂
        rcases hW₁ with rfl | hW₁ <;> rcases hW₂ with rfl | hW₂
        · exact (hne rfl).elim
        · exact Finset.disjoint_sdiff.mono_right (hsubSdiff W₂ hW₂)
        · exact (Finset.disjoint_sdiff.mono_right (hsubSdiff W₁ hW₁)).symm
        · exact hrestDisj W₁ hW₁ W₂ hW₂ hne
      · rw [Finset.biUnion_insert, id_eq, hrestCover, Finset.union_sdiff_of_subset hWsub]
      · omega
    · simp only [hrem, ↓reduceDIte]
      have hremEmpty : rem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
      subst hremEmpty
      simp

/-- Full soundness, completeness (minimality), partitioning, and canonical uniqueness of
`Partition` (`Algorithm 1`) on the full system variable set `𝒮` (`Finset.univ`). -/
theorem partition_correct [Fintype S] [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseSeed : (rem : Finset S) → rem.Nonempty → {x : S // x ∈ rem})
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S)) :
    let P := (partition solver chooseSeed chooseDep φ Finset.univ).1
    (∀ W ∈ P, W.Nonempty ∧ IsIndependent φ (W : Set S) ∧ IsInseparable φ (W : Set S)) ∧
    (∀ W₁ ∈ P, ∀ W₂ ∈ P, W₁ ≠ W₂ → Disjoint W₁ W₂) ∧
    P.biUnion id = Finset.univ ∧
    (∀ A : Finset S, A.Nonempty → IsIndependent φ (A : Set S) → IsInseparable φ (A : Set S) →
      A ∈ P) := by
  have hUind : IsIndependent φ ((Finset.univ : Finset S) : Set S)ᶜ := by
    simpa using isIndependent_empty φ
  obtain ⟨hProps, hDisj, hCover, _⟩ :=
    partition_spec solver chooseSeed chooseDep φ (Fintype.card S) Finset.univ
      Finset.card_univ hUind
  refine ⟨hProps, hDisj, hCover, ?_⟩
  intro A hAne hAind hAinsep
  obtain ⟨a, ha⟩ := hAne
  have haCov : a ∈ (partition solver chooseSeed chooseDep φ Finset.univ).1.biUnion id := by
    rw [hCover]; exact Finset.mem_univ a
  rw [Finset.mem_biUnion] at haCov
  obtain ⟨W, hWP, haW⟩ := haCov
  obtain ⟨_, hWind, hWinsep⟩ := hProps W hWP
  have hAtomA : IsAtomicSubset φ (A : Set S) := isAtomicSubset_of_isInseparable hAinsep
  have hAtomW : IsAtomicSubset φ (W : Set S) := isAtomicSubset_of_isInseparable hWinsep
  have hAW : (A : Set S) ⊆ (W : Set S) := by
    rcases isAtomicSubset_iff.mp hAtomA (W : Set S) hWind with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj ha haW).elim
  have hWA : (W : Set S) ⊆ (A : Set S) := by
    rcases isAtomicSubset_iff.mp hAtomW (A : Set S) hAind with hsub | hdisj
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj haW ha).elim
  have hEq : A = W := Finset.coe_injective (Set.Subset.antisymm hAW hWA)
  exact hEq ▸ hWP

/-- Proposition 1 (`prop:complexity`, `main.tex:1012-1015`):
`Partition` always terminates and makes at most `|rem|(|rem| + 1) / 2` queries to the LTL solver. -/
theorem partition_queries_le [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseSeed : (rem : Finset S) → rem.Nonempty → {x : S // x ∈ rem})
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S)) (rem : Finset S)
    (hUind : IsIndependent φ (rem : Set S)ᶜ) :
    (partition solver chooseSeed chooseDep φ rem).2 ≤ rem.card * (rem.card + 1) / 2 := by
  have h := (partition_spec solver chooseSeed chooseDep φ rem.card rem rfl hUind).2.2.2
  omega

/-- Proposition 1 specialized to the full system variable set `𝒮`:
`Partition` terminates and makes at most `|𝒮|(|𝒮| + 1) / 2` queries to the LTL solver. -/
theorem partition_univ_queries_le [Fintype S] [DecidableEq S]
    (solver : LTLSolver E S)
    (chooseSeed : (rem : Finset S) → rem.Nonempty → {x : S // x ∈ rem})
    (chooseDep : LTLFormula (ExtVar E S) → (A : Finset S) → A.Nonempty → {z : S // z ∈ A})
    (φ : LTLFormula (E ⊕ S)) :
    (partition solver chooseSeed chooseDep φ Finset.univ).2 ≤
      Fintype.card S * (Fintype.card S + 1) / 2 := by
  have hUind : IsIndependent φ ((Finset.univ : Finset S) : Set S)ᶜ := by
    simpa using isIndependent_empty φ
  simpa [Finset.card_univ] using partition_queries_le solver chooseSeed chooseDep φ
    Finset.univ hUind

/-- Every query formula constructed during iteration `r ≤ |𝒮|` of `whileLoop` (starting from
`diffFormula φ W Y` and appending `r` equality locks `□(z_j ↔ z'_j)`) has syntactic size
bounded linearly in `φ.size + r`. -/
theorem queryFormula_size_bound [DecidableEq S] (φ : LTLFormula (E ⊕ S))
    (W Y : Finset S) (locks : List S) :
    (locks.foldl (fun acc z => acc.and (eqPrimed z)) (diffFormula φ W Y)).size =
      3 * φ.size + 3 + 21 * locks.length := by
  induction locks using List.reverseRecOn with
  | nil => simp [size_diffFormula]
  | append_singleton l z ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, LTLFormula.size_and,
      size_eqPrimed, List.length_append, List.length_singleton]
    omega

end Papers.arxiv_2307_00540
