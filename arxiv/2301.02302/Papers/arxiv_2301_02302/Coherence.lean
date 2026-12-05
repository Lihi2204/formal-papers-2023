module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Proof-theoretic Semantics and Tactical Proof", arXiv:2301.02302,
   https://arxiv.org/abs/2301.02302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02302.ArgumentSpace
public import Papers.arxiv_2301_02302.IPLValidity
import Mathlib.Data.List.Forall2

/-!
# The Correctness Theorems: Coherence, Counterexamples, Repairs, and Soundness

Formalization of Section 5.2 (`sec:main:correctness`, `main.tex:819-859`) of
Alexander V. Gheorghiu and David J. Pym, *"Proof-theoretic Semantics and Tactical Proof"*
(`arXiv:2301.02302`).

## Main definitions

- `Coherent`: the coherence condition `∀ g, T.achievement (L.ergo (I.goal g)) g`
  (`thm:coherence`, `main.tex:839`).
- `RightUniqueAchievement`: right-uniqueness of achievement (`e₁ ∝ g → e₂ ∝ g → e₁ = e₂`).

## Main results

- `coherence_exists_achieving`: faithful consequence of Theorem `thm:coherence`'s exact
  hypotheses — any tactic application `τ : g ↦ ⟨gs, π⟩` yields an `L`-rule witnessing an
  inference from `gs.map (e ∘ ⟦-⟧)` to some event `s` achieving `g`.
- `coherence_repaired_of_tactic` and `coherence_repaired`: sharp repairs of Theorem
  `thm:coherence` (`main.tex:836-845`) recovering the exact conclusion `e ⟦g⟧` under
  `RightUniqueAchievement` (and `I.IsExact` when starting from `⟦τ⟧ ⟦g⟧`).
- `coherence_literal_counterexample` and `coherence_interpretation_converse_counterexample`:
  counterexamples showing that both `RightUniqueAchievement` and `I.IsExact` are strictly
  necessary for the literal statement of Theorem `thm:coherence`.
- `corollary_soundness_refuted`: counterexample refutation of the Corollary (`main.tex:849-851`,
  "Calculus `L` is sound for `ℒ`") even under all hypotheses of `coherence_repaired` and the
  literal conclusion of `thm:coherence`.
- `coherence_incompatible_with_sound_achievement`: proves that for any LAS with an unprovable
  goal, unconditional coherence `∀ g, e ⟦g⟧ ∝ g` is incompatible with achievement soundness
  `∀ s g, s ∝ g → ⊢_ℒ s`.
- `isSoundForLAS_of_achievement_sound_and_covered`: positive structural soundness criterion
  yielding `IsSoundForLAS calcL L` when achievement implies `L.consequence` and every rule
  instance on `L`-valid premises is covered by a valid tactic.
- `coherence_repaired_nonvacuous_ipl_witness` and
  `positive_soundness_criterion_nonvacuous_ipl_witness`: non-degenerate intended-domain IPL
  witnesses establishing joint satisfiability of the framework hypotheses.
-/

public section

namespace Papers.arxiv_2301_02302

universe u v w

/-- The coherence condition of Theorem `thm:coherence` (`main.tex:839`): for every goal `g`,
the sequent `e ⟦g⟧` achieves `g`. -/
public def Coherent {Goal : Type u} {S : Type v} {Arg : Type w}
    {T : TacticalSystem Goal S} (L : LogicalArgumentSpace Arg S)
    (I : Interpretation T L.space) : Prop :=
  ∀ g : Goal, T.achievement (L.ergo (I.goal g)) g

/-- Characterization of `Coherent`. -/
public theorem coherent_iff {Goal : Type u} {S : Type v} {Arg : Type w}
    {T : TacticalSystem Goal S} {L : LogicalArgumentSpace Arg S}
    {I : Interpretation T L.space} :
    Coherent L I ↔ ∀ g : Goal, T.achievement (L.ergo (I.goal g)) g := Iff.rfl

/-- Right-uniqueness (functionality on the left) of an achievement relation: at most one event
achieves any given goal. -/
public def RightUniqueAchievement {Event : Type u} {Goal : Type v}
    (α : Achievement Event Goal) : Prop :=
  ∀ g e₁ e₂, α e₁ g → α e₂ g → e₁ = e₂

/-- Characterization of `RightUniqueAchievement`. -/
public theorem rightUniqueAchievement_iff {Event : Type u} {Goal : Type v}
    {α : Achievement Event Goal} :
    RightUniqueAchievement α ↔ ∀ g e₁ e₂, α e₁ g → α e₂ g → e₁ = e₂ := Iff.rfl

/-! ### Repaired Forms of Theorem `thm:coherence` (`main.tex:836-848`) -/

/-- Faithful consequence of Theorem `thm:coherence`'s exact hypotheses without adding uniqueness of
achievement: whenever `τ ∈ T.tactics` maps `g` to `⟨gs, π⟩`, there exists an event `s` achieving
`g` and a rule `r ∈ calcL.rules` witnessing the inference from `gs.map (e ∘ ⟦-⟧)` to `s`. -/
public theorem coherence_exists_achieving {Goal : Type u} {S : Type v} {Arg : Type w}
    {calcL : Calculus S} {L : LogicalArgumentSpace Arg S}
    {T : TacticalSystem Goal S} {I : Interpretation T L.space}
    (hcoh : Coherent L I) (hsyn : IsSynthesizer calcL T)
    {τ : Tactic Goal S} (hτ : τ ∈ T.tactics)
    {g : Goal} {gs : List Goal} {π : Procedure S} (happ : (gs, π) ∈ τ g) :
    ∃ s : S, T.achievement s g ∧
      ∃ r ∈ calcL.rules, r (gs.map (L.ergo ∘ I.goal)) s := by
  have hforAll : ∀ l : List Goal, List.Forall₂ T.achievement (l.map (L.ergo ∘ I.goal)) l := by
    intro l
    induction l with
    | nil => exact .nil
    | cons x xs ih => exact .cons (coherent_iff.mp hcoh x) ih
  have hfor := hforAll gs
  rcases (isValidTactic_iff.mp (T.tactics_valid τ hτ)) g gs π happ
      (gs.map (L.ergo ∘ I.goal)) hfor with ⟨s, hs, hα⟩
  have hr : π.toRule ∈ calcL.rules := by
    rw [← isSynthesizer_iff.mp hsyn]
    exact mem_procedureRules_iff.mpr ⟨τ, hτ, g, gs, π, happ, rfl⟩
  exact ⟨s, hα, π.toRule, hr, procedure_toRule_iff.mpr hs⟩

/-- Sharp repair of Theorem `thm:coherence` (`main.tex:836-845`) starting from `τ : g ↦ ⟨gs, π⟩`:
adding right-uniqueness of achievement forces the witnessing `L`-rule's conclusion to be exactly
`e ⟦g⟧`. -/
public theorem coherence_repaired_of_tactic {Goal : Type u} {S : Type v} {Arg : Type w}
    {calcL : Calculus S} {L : LogicalArgumentSpace Arg S}
    {T : TacticalSystem Goal S} {I : Interpretation T L.space}
    (hcoh : Coherent L I) (hsyn : IsSynthesizer calcL T)
    (huniq : RightUniqueAchievement T.achievement)
    {τ : Tactic Goal S} (hτ : τ ∈ T.tactics)
    {g : Goal} {gs : List Goal} {π : Procedure S} (happ : (gs, π) ∈ τ g) :
    ∃ r ∈ calcL.rules, r (gs.map (L.ergo ∘ I.goal)) (L.ergo (I.goal g)) := by
  rcases coherence_exists_achieving hcoh hsyn hτ happ with ⟨s, hs, r, hr, hstep⟩
  have hEq : s = L.ergo (I.goal g) := huniq g s (L.ergo (I.goal g)) hs (hcoh g)
  exact ⟨r, hr, hEq ▸ hstep⟩

/-- Sharp repair of Theorem `thm:coherence` (`main.tex:836-845`) starting from the interpreted
reduction `⟦τ⟧ ⟦g⟧ ↦ gs.map ⟦-⟧`: adding `RightUniqueAchievement` and `I.IsExact` yields an
`L`-rule witnessing the inference from `gs.map (e ∘ ⟦-⟧)` to `e ⟦g⟧`. -/
public theorem coherence_repaired {Goal : Type u} {S : Type v} {Arg : Type w}
    {calcL : Calculus S} {L : LogicalArgumentSpace Arg S}
    {T : TacticalSystem Goal S} {I : Interpretation T L.space}
    (hcoh : Coherent L I) (hsyn : IsSynthesizer calcL T)
    (huniq : RightUniqueAchievement T.achievement) (hexact : I.IsExact)
    {τ : Tactic Goal S} (hτ : τ ∈ T.tactics)
    {g : Goal} {gs : List Goal} (hint : gs.map I.goal ∈ I.tactic τ (I.goal g)) :
    ∃ r ∈ calcL.rules, r (gs.map (L.ergo ∘ I.goal)) (L.ergo (I.goal g)) := by
  rcases (Interpretation.isExact_iff.mp hexact) τ hτ g gs hint with ⟨π, happ⟩
  exact coherence_repaired_of_tactic hcoh hsyn huniq hτ happ

/-! ### Shared Non-Degenerate Counterexample & Witness Helpers -/

/-- Two-element non-degenerate logical argument space with valid argument `0`, invalid argument
`1`, and total identity justification and closure operators. -/
private def fin2TestLAS : LogicalArgumentSpace (Fin 2) (Fin 2) where
  space := {
    canonicalProofs := {0}
    justifications := {PFun.id (Fin 2)}
    closures := {PFun.id (Fin 2)}
  }
  ergo := id

/-- Characterization of validity in `fin2TestLAS`. -/
private theorem fin2TestLAS_valid_iff (a : Fin 2) :
    IsArgValid fin2TestLAS.space a ↔ a = 0 :=
  isArgValid_id_iff Set.Subset.rfl rfl

/-- `0` is a consequence of `fin2TestLAS`. -/
private theorem fin2TestLAS_consequence_zero : fin2TestLAS.consequence 0 :=
  lasConsequence_iff.mpr ⟨0, (fin2TestLAS_valid_iff 0).mpr rfl, rfl⟩

/-- `1` is not a consequence of `fin2TestLAS`. -/
private theorem fin2TestLAS_not_consequence_one : ¬ fin2TestLAS.consequence 1 := by
  intro h1
  rcases lasConsequence_iff.mp h1 with ⟨a, ha, heq⟩
  have ha0 : a = 0 := (fin2TestLAS_valid_iff a).mp ha
  subst ha0
  exact absurd heq (by decide)

/-- Constant zero-premise procedure returning `c : Fin 2` on `[]`. -/
private def fin2ConstProc (c : Fin 2) : Procedure (Fin 2) := fun ps ↦ match ps with
  | [] => Part.some c
  | _ => Part.none

/-- Single-axiom calculus on `Fin 2` whose sole rule is `fin2ConstProc c`. -/
private def fin2ConstCalculus (c : Fin 2) : Calculus (Fin 2) where
  rules := {(fin2ConstProc c).toRule}
  hasAxiom := ⟨(fin2ConstProc c).toRule, Set.mem_singleton _, isAxiomRule_iff.mpr fun ps s h ↦ by
    rw [procedure_toRule_iff] at h
    cases ps with
    | nil => rfl
    | cons _ _ => simp [fin2ConstProc] at h⟩

/-- Single-goal tactic on `Fin 2` reducing goal `g₀` to `[]` via `fin2ConstProc c`. -/
private def fin2SingleTactic (g₀ c : Fin 2) : Tactic (Fin 2) (Fin 2) := fun g ↦
  if g = g₀ then Part.some ([], fin2ConstProc c) else Part.none

/-- Helper establishing `IsSynthesizer (fin2ConstCalculus c) T` when
`T.tactics = {fin2SingleTactic g₀ c}`. -/
private theorem fin2SingleTactic_isSynthesizer (g₀ c : Fin 2)
    (T : TacticalSystem (Fin 2) (Fin 2)) (htacs : T.tactics = {fin2SingleTactic g₀ c}) :
    IsSynthesizer (fin2ConstCalculus c) T := by
  rw [isSynthesizer_iff]
  ext r
  rw [mem_procedureRules_iff]
  constructor
  · rintro ⟨τ', hτ', g, gs, π, happ, rfl⟩
    rw [htacs] at hτ'
    rcases Set.mem_singleton_iff.mp hτ' with rfl
    dsimp only [fin2SingleTactic] at happ
    split_ifs at happ with hg
    · simp only [Part.mem_some_iff, Prod.mk.injEq] at happ
      rcases happ with ⟨rfl, rfl⟩
      exact Set.mem_singleton _
    · simp at happ
  · intro hr
    rcases Set.mem_singleton_iff.mp hr with rfl
    refine ⟨fin2SingleTactic g₀ c, by rw [htacs]; exact Set.mem_singleton _,
      g₀, [], fin2ConstProc c, by simp [fin2SingleTactic], rfl⟩

/-- Single-tactic `TacticalSystem` on `Fin 2` containing `fin2SingleTactic g₀ c` whenever
`α c g₀`. -/
private def fin2SingleTacticalSystem (g₀ c : Fin 2)
    (α : Achievement (Fin 2) (Fin 2)) (hα : α c g₀) : TacticalSystem (Fin 2) (Fin 2) where
  achievement := α
  tactics := {fin2SingleTactic g₀ c}
  tacticals := ∅
  tactics_valid := by
    intro τ' hτ'
    rw [isValidTactic_iff]
    intro g gs π happ es hes
    rcases Set.mem_singleton_iff.mp hτ' with rfl
    dsimp only [fin2SingleTactic] at happ
    split_ifs at happ with hg
    · subst hg
      simp only [Part.mem_some_iff, Prod.mk.injEq] at happ
      rcases happ with ⟨rfl, rfl⟩
      cases hes
      exact ⟨c, by simp [fin2ConstProc], hα⟩
    · simp at happ
  tacticals_valid := fun _ hc ↦ False.elim hc

/-- Exact identity-goal interpretation on `Fin 2` mapping every tactic to `if a = g₀ then []`. -/
private def fin2ExactInterpretation (g₀ c : Fin 2)
    (α : Achievement (Fin 2) (Fin 2)) (hα : α c g₀) :
    Interpretation (fin2SingleTacticalSystem g₀ c α hα) fin2TestLAS.space where
  goal := id
  tactic := fun _ a ↦ if a = g₀ then Part.some [] else Part.none
  tactical := fun _ _ _ _ ↦ Part.none
  map_tactic := by
    intro τ' hτ' g gs π happ
    rcases Set.mem_singleton_iff.mp hτ' with rfl
    dsimp only [fin2SingleTactic] at happ
    split_ifs at happ with hg
    · subst hg
      simp only [Part.mem_some_iff, Prod.mk.injEq] at happ
      rcases happ with ⟨rfl, rfl⟩
      simp
    · simp at happ

/-- `fin2ExactInterpretation` is exact. -/
private theorem fin2ExactInterpretation_isExact (g₀ c : Fin 2)
    (α : Achievement (Fin 2) (Fin 2)) (hα : α c g₀) :
    (fin2ExactInterpretation g₀ c α hα).IsExact := by
  rw [Interpretation.isExact_iff]
  intro τ' hτ' g gs hint
  rcases Set.mem_singleton_iff.mp hτ' with rfl
  dsimp only [fin2ExactInterpretation] at hint
  split_ifs at hint with hg
  · subst hg
    simp only [Part.mem_some_iff, List.map_eq_nil_iff] at hint
    subst hint
    exact ⟨fin2ConstProc c, by simp [fin2SingleTactic]⟩
  · simp at hint

/-! ### Counterexamples to the Literal Statement of Theorem `thm:coherence` -/

/-- Counterexample 1 to the literal statement of Theorem `thm:coherence` (`main.tex:836-845`):
all stated hypotheses (`Coherent L I`, `IsSynthesizer calcL T`, non-degenerate `L` with both valid
and invalid arguments, bijective `I.goal`, and even `I.IsExact`) hold, and `τ ∈ T.tactics`
satisfies `([], π) ∈ τ 0` and `[] ∈ I.tactic τ (I.goal 0)`, yet no rule in `calcL` concludes
`L.ergo (I.goal 0) = 0`. Shows `RightUniqueAchievement` is strictly necessary. -/
public theorem coherence_literal_counterexample :
    ∃ (calcL : Calculus (Fin 2)) (L : LogicalArgumentSpace (Fin 2) (Fin 2))
      (T : TacticalSystem (Fin 2) (Fin 2)) (I : Interpretation T L.space)
      (τ : Tactic (Fin 2) (Fin 2)),
      L.consequence 0 ∧ ¬ L.consequence 1 ∧
      Coherent L I ∧ IsSynthesizer calcL T ∧ I.IsExact ∧ Function.Bijective I.goal ∧
      τ ∈ T.tactics ∧ ([] : List (Fin 2)).map I.goal ∈ I.tactic τ (I.goal 0) ∧
      (∃ π, ([], π) ∈ τ 0) ∧
      ¬ ∃ r ∈ calcL.rules, r (([] : List (Fin 2)).map (L.ergo ∘ I.goal)) (L.ergo (I.goal 0)) := by
  let T := fin2SingleTacticalSystem 0 1 (fun _ _ ↦ True) trivial
  let I := fin2ExactInterpretation 0 1 (fun _ _ ↦ True) trivial
  refine ⟨fin2ConstCalculus 1, fin2TestLAS, T, I, fin2SingleTactic 0 1,
    fin2TestLAS_consequence_zero, fin2TestLAS_not_consequence_one,
    fun _ ↦ trivial, fin2SingleTactic_isSynthesizer 0 1 T rfl,
    fin2ExactInterpretation_isExact 0 1 _ trivial, Function.bijective_id,
    Set.mem_singleton _, by simp [I, fin2ExactInterpretation],
    ⟨fin2ConstProc 1, by simp [fin2SingleTactic]⟩, ?_⟩
  rintro ⟨r, hr, hstep⟩
  rcases Set.mem_singleton_iff.mp hr with rfl
  rw [procedure_toRule_iff] at hstep
  simp only [List.map_nil, fin2ConstProc, Part.mem_some_iff] at hstep
  exact absurd hstep (by decide)

/-- Counterexample 2 to the literal statement of Theorem `thm:coherence` (`main.tex:836-845`):
even WITH `RightUniqueAchievement` (achievement = equality) and bijective `I.goal`, starting from
`[] ∈ I.tactic τ (I.goal 1)` without `I.IsExact` fails because `def:interpretation` does not
constrain `I.tactic τ (I.goal g)` when `τ g` is undefined. -/
public theorem coherence_interpretation_converse_counterexample :
    ∃ (calcL : Calculus (Fin 2)) (L : LogicalArgumentSpace (Fin 2) (Fin 2))
      (T : TacticalSystem (Fin 2) (Fin 2)) (I : Interpretation T L.space)
      (τ : Tactic (Fin 2) (Fin 2)),
      L.consequence 0 ∧ ¬ L.consequence 1 ∧
      Coherent L I ∧ IsSynthesizer calcL T ∧ RightUniqueAchievement T.achievement ∧
      Function.Bijective I.goal ∧
      τ ∈ T.tactics ∧ ([] : List (Fin 2)).map I.goal ∈ I.tactic τ (I.goal 1) ∧
      ¬ ∃ r ∈ calcL.rules, r (([] : List (Fin 2)).map (L.ergo ∘ I.goal)) (L.ergo (I.goal 1)) := by
  let T := fin2SingleTacticalSystem 0 0 (fun e g ↦ e = g) rfl
  let I : Interpretation T fin2TestLAS.space := {
    goal := id
    tactic := fun _ _ ↦ Part.some []
    tactical := fun _ _ _ _ ↦ Part.none
    map_tactic := by
      intro τ' hτ' g gs π happ
      rcases Set.mem_singleton_iff.mp hτ' with rfl
      dsimp only [fin2SingleTactic] at happ
      split_ifs at happ with hg
      · simp only [Part.mem_some_iff, Prod.mk.injEq] at happ
        rcases happ with ⟨rfl, rfl⟩
        simp
      · simp at happ
  }
  refine ⟨fin2ConstCalculus 0, fin2TestLAS, T, I, fin2SingleTactic 0 0,
    fin2TestLAS_consequence_zero, fin2TestLAS_not_consequence_one,
    fun _ ↦ rfl, fin2SingleTactic_isSynthesizer 0 0 T rfl, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm,
    Function.bijective_id, Set.mem_singleton _, by simp [I], ?_⟩
  rintro ⟨r, hr, hstep⟩
  rcases Set.mem_singleton_iff.mp hr with rfl
  rw [procedure_toRule_iff] at hstep
  simp only [List.map_nil, fin2ConstProc, Part.mem_some_iff] at hstep
  exact absurd hstep (by decide)

/-! ### Refutation of the Soundness Corollary (`main.tex:849-854`) -/

/-- Counterexample refutation of the Corollary (`main.tex:849-851`, "Calculus `L` is sound for
`ℒ`"):
even when ALL hypotheses of Theorem `thm:coherence`, ALL strengthened hypotheses of
`coherence_repaired` (`RightUniqueAchievement`, `I.IsExact`, bijective `I.goal`), AND the literal
conclusion of Theorem `thm:coherence` hold on a non-degenerate logical argument space `L`
(with nonempty `canonicalProofs`, nonempty invalid complement, and total nonempty `justifications`
and `closures`), the calculus `calcL` need NOT be sound for `L`. -/
public theorem corollary_soundness_refuted :
    ∃ (calcL : Calculus (Fin 2)) (L : LogicalArgumentSpace (Fin 2) (Fin 2))
      (T : TacticalSystem (Fin 2) (Fin 2)) (I : Interpretation T L.space),
      L.consequence 0 ∧ ¬ L.consequence 1 ∧
      L.space.justifications = {PFun.id (Fin 2)} ∧ L.space.closures = {PFun.id (Fin 2)} ∧
      Coherent L I ∧ IsSynthesizer calcL T ∧
      RightUniqueAchievement T.achievement ∧ I.IsExact ∧ Function.Bijective I.goal ∧
      (∀ τ ∈ T.tactics, ∀ (g : Fin 2) (gs : List (Fin 2)),
        gs.map I.goal ∈ I.tactic τ (I.goal g) →
        ∃ r ∈ calcL.rules, r (gs.map (L.ergo ∘ I.goal)) (L.ergo (I.goal g))) ∧
      ¬ IsSoundForLAS calcL L := by
  let T := fin2SingleTacticalSystem 1 1 (fun e g ↦ e = g) rfl
  let I := fin2ExactInterpretation 1 1 (fun e g ↦ e = g) rfl
  have hcoh : Coherent fin2TestLAS I := fun _ ↦ rfl
  have hsyn : IsSynthesizer (fin2ConstCalculus 1) T :=
    fin2SingleTactic_isSynthesizer 1 1 T rfl
  have huniq : RightUniqueAchievement T.achievement := fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm
  have hexact : I.IsExact := fin2ExactInterpretation_isExact 1 1 _ rfl
  refine ⟨fin2ConstCalculus 1, fin2TestLAS, T, I,
    fin2TestLAS_consequence_zero, fin2TestLAS_not_consequence_one,
    rfl, rfl, hcoh, hsyn, huniq, hexact, Function.bijective_id,
    fun τ' hτ' g gs hint ↦ coherence_repaired hcoh hsyn huniq hexact hτ' hint, ?_⟩
  intro hsound
  have hprov1 : Provable (fin2ConstCalculus 1) 1 :=
    provable_of_rule (r := (fin2ConstProc 1).toRule) (ps := []) (Set.mem_singleton _)
      (procedure_toRule_iff.mpr (by simp [fin2ConstProc])) (by simp)
  exact fin2TestLAS_not_consequence_one
    ((isSound_iff.mp (isSoundForLAS_iff_isSound.mp hsound)) 1 hprov1)

/-- Incompatibility of unconditional coherence (`∀ g, e ⟦g⟧ ∝ g`) with achievement soundness
(`∀ s g, s ∝ g → ⊢_ℒ s`) on any LAS admitting an unprovable goal. -/
public theorem coherence_incompatible_with_sound_achievement
    {Goal : Type u} {S : Type v} {Arg : Type w}
    {T : TacticalSystem Goal S} {L : LogicalArgumentSpace Arg S}
    {I : Interpretation T L.space}
    (hcoh : Coherent L I)
    (hsoundAch : ∀ s g, T.achievement s g → L.consequence s)
    (hunprov : ∃ g : Goal, ¬ L.consequence (L.ergo (I.goal g))) : False := by
  rcases hunprov with ⟨g, hg⟩
  exact hg (hsoundAch (L.ergo (I.goal g)) g (hcoh g))

/-! ### Positive Soundness Criterion -/

/-- Positive structural soundness criterion: if achievement implies `L`-consequence and every rule
instance of `calcL` on `L`-valid premises is realized by a valid tactic in `T`, then every rule of
`calcL` is admissible for `L.consequence` and therefore `calcL` is sound for `L`. -/
public theorem isSoundForLAS_of_achievement_sound_and_covered
    {Goal : Type u} {S : Type v} {Arg : Type w}
    {calcL : Calculus S} {L : LogicalArgumentSpace Arg S}
    {T : TacticalSystem Goal S}
    (hsoundAch : ∀ s g, T.achievement s g → L.consequence s)
    (hcov : ∀ r ∈ calcL.rules, ∀ ps s, r ps s → (∀ p ∈ ps, L.consequence p) →
      ∃ τ ∈ T.tactics, ∃ g gs π, (gs, π) ∈ τ g ∧ s ∈ π ps ∧
        List.Forall₂ T.achievement ps gs) :
    IsSoundForLAS calcL L := by
  rw [isSoundForLAS_iff_isSound]
  apply isSound_of_rules_admissible
  intro r hr
  rw [isAdmissibleFor_iff]
  intro ps s hstep hprems
  rcases hcov r hr ps s hstep hprems with ⟨τ, hτ, g, gs, π, happ, hs, hfor⟩
  have hα : T.achievement s g :=
    (isWeaklyValidTactic_iff.mp (T.tactics_valid τ hτ).toWeak) g gs π happ ps s hfor hs
  exact hsoundAch s g hα

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witnesses (IPL) -/

/-- Intended-domain IPL logical argument space on `IPLListSequent ℕ` whose valid arguments are
`LJ`-provable sequents. -/
private def iplTestLAS : LogicalArgumentSpace (IPLListSequent ℕ) (IPLListSequent ℕ) where
  space := {
    canonicalProofs := { s | LJProof s.1 (some s.2) }
    justifications := {PFun.id (IPLListSequent ℕ)}
    closures := {PFun.id (IPLListSequent ℕ)}
  }
  ergo := id

/-- Characterization of `iplTestLAS.consequence` as `LJ`-provability. -/
private theorem iplTestLAS_consequence_iff (s : IPLListSequent ℕ) :
    iplTestLAS.consequence s ↔ LJProof s.1 (some s.2) := by
  rw [lasConsequence_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (isArgValid_id_iff Set.Subset.rfl rfl).mp ha
  · intro h
    exact ⟨s, .canonical h, rfl⟩

/-- No bare atomic formula is a theorem of `iplTestLAS` from the empty antecedent. -/
private theorem iplTestLAS_not_consequence_empty_atom (n : ℕ) :
    ¬ iplTestLAS.consequence ([], .atom n) := by
  intro h
  have hg : G3ipProvable ∅ (.atom n) := by
    simpa using ljProof_some_iff_g3ip.mp ((iplTestLAS_consequence_iff _).mp h)
  have hbool := g3ip_sound_bool hg (fun _ ↦ false)
    (fun _ hmem ↦ False.elim (Finset.notMem_empty _ hmem))
  simp at hbool

/-- Non-degenerate intended-domain witness for the full coherence framework on `IPLListSequent ℕ`:
constructs a LAS `L` whose consequence relation is `LJ`-provability (having infinitely many valid
sequents `[atom n] ▷ atom n` and infinitely many invalid sequents `[] ▷ atom n`), together with a
calculus `calcL`, a tactical system `T`, and an interpretation `I` simultaneously satisfying
`Coherent L I`, `IsSynthesizer calcL T`, `RightUniqueAchievement T.achievement`, `I.IsExact`,
and `IsSoundForLAS calcL L`. -/
public theorem coherence_repaired_nonvacuous_ipl_witness :
    ∃ (calcL : Calculus (IPLListSequent ℕ))
      (L : LogicalArgumentSpace (IPLListSequent ℕ) (IPLListSequent ℕ))
      (T : TacticalSystem (IPLListSequent ℕ) (IPLListSequent ℕ))
      (I : Interpretation T L.space),
      (∀ n : ℕ, L.consequence ([.atom n], .atom n)) ∧
      (∀ n : ℕ, ¬ L.consequence ([], .atom n)) ∧
      Coherent L I ∧ IsSynthesizer calcL T ∧
      RightUniqueAchievement T.achievement ∧ I.IsExact ∧
      IsSoundForLAS calcL L := by
  let axProc (φ : IPLFormula ℕ) : Procedure (IPLListSequent ℕ) := fun ps ↦ match ps with
    | [] => Part.some ([φ], φ)
    | _ => Part.none
  let axTac (φ : IPLFormula ℕ) : Tactic (IPLListSequent ℕ) (IPLListSequent ℕ) := fun g ↦
    if g = ([φ], φ) then Part.some ([], axProc φ) else Part.none
  let calcL : Calculus (IPLListSequent ℕ) := {
    rules := { r | ∃ φ : IPLFormula ℕ, r = (axProc φ).toRule }
    hasAxiom := ⟨(axProc .falsum).toRule, ⟨.falsum, rfl⟩, isAxiomRule_iff.mpr fun ps s h ↦ by
      rw [procedure_toRule_iff] at h
      cases ps with
      | nil => rfl
      | cons _ _ => simp [axProc] at h⟩
  }
  let T : TacticalSystem (IPLListSequent ℕ) (IPLListSequent ℕ) := {
    achievement := fun e g ↦ e = g
    tactics := { τ | ∃ φ : IPLFormula ℕ, τ = axTac φ }
    tacticals := ∅
    tactics_valid := by
      rintro τ ⟨φ, rfl⟩
      rw [isValidTactic_iff]
      intro g gs π happ es hes
      dsimp only [axTac] at happ
      split_ifs at happ with hg
      · subst hg
        simp only [Part.mem_some_iff, Prod.mk.injEq] at happ
        rcases happ with ⟨rfl, rfl⟩
        cases hes
        exact ⟨([φ], φ), by simp [axProc], rfl⟩
      · simp at happ
    tacticals_valid := fun _ hc ↦ False.elim hc
  }
  let I : Interpretation T iplTestLAS.space := {
    goal := id
    tactic := fun τ a ↦ (τ a).map Prod.fst
    tactical := fun _ _ _ _ ↦ Part.none
    map_tactic := by
      intro τ _ g gs π happ
      simp only [id_eq, List.map_id, Part.mem_map_iff]
      exact ⟨(gs, π), happ, rfl⟩
  }
  refine ⟨calcL, iplTestLAS, T, I,
    fun n ↦ (iplTestLAS_consequence_iff _).mpr (.ax (.atom n)),
    iplTestLAS_not_consequence_empty_atom,
    fun _ ↦ rfl, ?_, fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm, ?_, ?_⟩
  · rw [isSynthesizer_iff]
    ext r
    rw [mem_procedureRules_iff]
    constructor
    · rintro ⟨τ, ⟨φ, rfl⟩, g, gs, π, happ, rfl⟩
      dsimp only [axTac] at happ
      split_ifs at happ with hg
      · simp only [Part.mem_some_iff, Prod.mk.injEq] at happ
        rcases happ with ⟨rfl, rfl⟩
        exact ⟨φ, rfl⟩
      · simp at happ
    · rintro ⟨φ, rfl⟩
      exact ⟨axTac φ, ⟨φ, rfl⟩, ([φ], φ), [], axProc φ, by simp [axTac], rfl⟩
  · rw [Interpretation.isExact_iff]
    intro τ _ g gs hint
    simp only [I, id_eq, List.map_id, Part.mem_map_iff, Prod.exists] at hint
    rcases hint with ⟨gs', π, happ, rfl⟩
    exact ⟨π, happ⟩
  · rw [isSoundForLAS_iff_isSound]
    apply isSound_of_rules_admissible
    rintro r ⟨φ, rfl⟩
    rw [isAdmissibleFor_iff]
    intro ps s hstep _
    rw [procedure_toRule_iff] at hstep
    cases ps with
    | nil =>
      simp only [axProc, Part.mem_some_iff] at hstep
      subst hstep
      exact (iplTestLAS_consequence_iff _).mpr (.ax φ)
    | cons _ _ => simp [axProc] at hstep

/-- Non-degenerate intended-domain witness for `isSoundForLAS_of_achievement_sound_and_covered`
using `iplAchievement ℕ` and `iplTacticAndI ℕ` on `IPLListSequent ℕ`. -/
public theorem positive_soundness_criterion_nonvacuous_ipl_witness :
    ∃ (calcL : Calculus (IPLListSequent ℕ))
      (L : LogicalArgumentSpace (IPLListSequent ℕ) (IPLListSequent ℕ))
      (T : TacticalSystem (IPLListSequent ℕ) (IPLListSequent ℕ)),
      (∀ n : ℕ, L.consequence ([.atom n], .atom n)) ∧
      (∀ n : ℕ, ¬ L.consequence ([], .atom n)) ∧
      (∀ s g, T.achievement s g → L.consequence s) ∧
      (∀ r ∈ calcL.rules, ∀ ps s, r ps s → (∀ p ∈ ps, L.consequence p) →
        ∃ τ ∈ T.tactics, ∃ g gs π, (gs, π) ∈ τ g ∧ s ∈ π ps ∧
          List.Forall₂ T.achievement ps gs) ∧
      IsSoundForLAS calcL L := by
  let axProc : Procedure (IPLListSequent ℕ) := fun ps ↦ match ps with
    | [] => Part.some ([.atom 0], .atom 0)
    | _ => Part.none
  let axTac : Tactic (IPLListSequent ℕ) (IPLListSequent ℕ) := fun g ↦
    if g = ([.atom 0], .atom 0) then Part.some ([], axProc) else Part.none
  let calcL : Calculus (IPLListSequent ℕ) := {
    rules := {axProc.toRule, (iplProcAndI ℕ).toRule}
    hasAxiom := ⟨axProc.toRule, Or.inl rfl, isAxiomRule_iff.mpr fun ps s h ↦ by
      rw [procedure_toRule_iff] at h
      cases ps with
      | nil => rfl
      | cons _ _ => simp [axProc] at h⟩
  }
  let T : TacticalSystem (IPLListSequent ℕ) (IPLListSequent ℕ) := {
    achievement := iplAchievement ℕ
    tactics := {axTac, iplTacticAndI ℕ}
    tacticals := ∅
    tactics_valid := by
      intro τ hτ
      rcases hτ with rfl | rfl
      · rw [isValidTactic_iff]
        intro g gs π happ es hes
        dsimp only [axTac] at happ
        split_ifs at happ with hg
        · subst hg
          simp only [Part.mem_some_iff, Prod.mk.injEq] at happ
          rcases happ with ⟨rfl, rfl⟩
          cases hes
          exact ⟨([.atom 0], .atom 0), by simp [axProc],
            iplAchievement_iff.mpr ⟨rfl, fun _ h ↦ h, .ax (.atom 0)⟩⟩
        · simp at happ
      · exact iplTacticAndI_valid
    tacticals_valid := fun _ hc ↦ False.elim hc
  }
  have hsoundAch : ∀ s g, T.achievement s g → iplTestLAS.consequence s := fun s g h ↦
    (iplTestLAS_consequence_iff s).mpr (iplAchievement_iff.mp h).2.2
  have hcov : ∀ r ∈ calcL.rules, ∀ ps s, r ps s → (∀ p ∈ ps, iplTestLAS.consequence p) →
      ∃ τ ∈ T.tactics, ∃ g gs π, (gs, π) ∈ τ g ∧ s ∈ π ps ∧
        List.Forall₂ T.achievement ps gs := by
    intro r hr ps s hstep hprems
    rcases hr with rfl | rfl
    · rw [procedure_toRule_iff] at hstep
      cases ps with
      | nil =>
        simp only [axProc, Part.mem_some_iff] at hstep
        subst hstep
        exact ⟨axTac, Or.inl rfl, ([.atom 0], .atom 0), [], axProc, by simp [axTac],
          by simp [axProc], .nil⟩
      | cons _ _ => simp [axProc] at hstep
    · rw [procedure_toRule_iff, mem_iplProcAndI_iff] at hstep
      rcases hstep with ⟨Δ₁, Δ₂, φ, ψ, rfl, rfl⟩
      have h₁ : LJProof Δ₁ (some φ) := (iplTestLAS_consequence_iff _).mp (hprems (Δ₁, φ) (by simp))
      have h₂ : LJProof Δ₂ (some ψ) := (iplTestLAS_consequence_iff _).mp (hprems (Δ₂, ψ) (by simp))
      refine ⟨iplTacticAndI ℕ, Or.inr rfl, (Δ₁ ++ Δ₂, .and φ ψ),
        [(Δ₁ ++ Δ₂, φ), (Δ₁ ++ Δ₂, ψ)], iplProcAndI ℕ, mem_iplTacticAndI_and _ _ _,
        mem_iplProcAndI_iff.mpr ⟨Δ₁, Δ₂, φ, ψ, rfl, rfl⟩, ?_⟩
      exact .cons
        (iplAchievement_iff.mpr ⟨rfl, fun x hx ↦ List.mem_append_left _ hx, h₁⟩)
        (.cons (iplAchievement_iff.mpr ⟨rfl, fun x hx ↦ List.mem_append_right _ hx, h₂⟩)
          .nil)
  exact ⟨calcL, iplTestLAS, T,
    fun n ↦ (iplTestLAS_consequence_iff _).mpr (.ax (.atom n)),
    iplTestLAS_not_consequence_empty_atom,
    hsoundAch, hcov,
    isSoundForLAS_of_achievement_sound_and_covered hsoundAch hcov⟩

end Papers.arxiv_2301_02302
