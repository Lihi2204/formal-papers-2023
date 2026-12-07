module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v3,
   https://arxiv.org/abs/2301.02125v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.LogicProgramming

/-!
# Fresh-Nominal Adequacy and One-Shot Completeness for `LB ⊕ U`

Formalization of fresh-nominal adequacy and completeness for single-shot `LB` derivations in the
nominal unification constraint system `LB ⊕ U` from Section 7.2 (,
Proposition 7.7) of Alexander V. Gheorghiu and David J. Pym, *Defining Logical Systems via
Algebraic Constraints on Proofs* (`arXiv:2301.02125v3`).

## Main declarations

- `Papers.arxiv_2301_02125.LBDeriv.IsOneShotAux`,
  `Papers.arxiv_2301_02125.LBDeriv.IsOneShotAux.erase`,
  `Papers.arxiv_2301_02125.LBDeriv.IsOneShot`
- `Papers.arxiv_2301_02125.LBUDeriv.adequate`
- `Papers.arxiv_2301_02125.LBUDeriv.complete_of_isOneShot`

## Source correspondence

- Section 7.2: Proposition 7.7 (`main.tex`, lines 2358–2360),
  restricted to one-shot derivations `LBDeriv.IsOneShot` (see `LogicProgrammingExamples` for
  boundary witnesses `lbuDeriv_non_oneShot_incomplete` and
  `lbuDeriv_chained_exR_not_tree_adequate`).
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

open FirstOrder FirstOrder.Language

universe u v w z

/-- Tracks `LB` derivations whose quantifier steps (`allL`, `exR`) never act on already
substituted formulas, matching single-shot unification in `LB ⊕ U`. -/
inductive LBDeriv.IsOneShotAux {L : FirstOrder.Language.{u, v}} {V : Type w} :
    List (DefClause L V × Bool) → GoalFormula L V → Bool → Type (max u v w)
  | impR {P D G bg} : LBDeriv.IsOneShotAux ((D, bg) :: P) G bg →
      LBDeriv.IsOneShotAux P (.imp D G) bg
  | andR {P G₀ G₁ bg} : LBDeriv.IsOneShotAux P G₀ bg → LBDeriv.IsOneShotAux P G₁ bg →
      LBDeriv.IsOneShotAux P (.and G₀ G₁) bg
  | orR0 {P G₀ G₁ bg} : LBDeriv.IsOneShotAux P G₀ bg → LBDeriv.IsOneShotAux P (.or G₀ G₁) bg
  | orR1 {P G₀ G₁ bg} : LBDeriv.IsOneShotAux P G₁ bg → LBDeriv.IsOneShotAux P (.or G₀ G₁) bg
  | ax {P A b bg} : (DefClause.atom A, b) ∈ P → LBDeriv.IsOneShotAux P (.atom A) bg
  | impL {P G A b bg} : (DefClause.imp G A, b) ∈ P → LBDeriv.IsOneShotAux P G b →
      LBDeriv.IsOneShotAux P (.atom A) bg
  | andL {P D₀ D₁ A b bg} : (DefClause.and D₀ D₁, b) ∈ P →
      LBDeriv.IsOneShotAux ((D₀, b) :: (D₁, b) :: P) (.atom A) bg →
      LBDeriv.IsOneShotAux P (.atom A) bg
  | allL {P D A bg} (θ : V → L.Term V) : (D, true) ∈ P →
      LBDeriv.IsOneShotAux ((D.subst θ, false) :: P) (.atom A) bg →
      LBDeriv.IsOneShotAux P (.atom A) bg
  | exR {P G} (θ : V → L.Term V) :
      LBDeriv.IsOneShotAux P (G.subst θ) false → LBDeriv.IsOneShotAux P G true

/-- Erases a one-shot derivation back to an `LB` derivation. -/
def LBDeriv.IsOneShotAux.erase {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {G : GoalFormula L V} {bg : Bool} :
    LBDeriv.IsOneShotAux P G bg → LBDeriv (P.map Prod.fst) G
  | .impR d => .impR d.erase | .andR d₀ d₁ => .andR d₀.erase d₁.erase
  | .orR0 d => .orR0 d.erase | .orR1 d => .orR1 d.erase
  | .ax h => .ax (List.mem_map_of_mem h) | .impL h d => .impL (List.mem_map_of_mem h) d.erase
  | .andL h d => .andL (List.mem_map_of_mem h) d.erase
  | .allL θ h d => .allL θ (List.mem_map_of_mem h) d.erase | .exR θ d => .exR θ d.erase

theorem LBDeriv.IsOneShotAux.erase_impR {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {D : DefClause L V} {G : GoalFormula L V} {bg : Bool}
    (d : LBDeriv.IsOneShotAux ((D, bg) :: P) G bg) :
    (LBDeriv.IsOneShotAux.impR d).erase = .impR d.erase := rfl
theorem LBDeriv.IsOneShotAux.erase_andR {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {G₀ G₁ : GoalFormula L V} {bg : Bool}
    (d₀ : LBDeriv.IsOneShotAux P G₀ bg) (d₁ : LBDeriv.IsOneShotAux P G₁ bg) :
    (LBDeriv.IsOneShotAux.andR d₀ d₁).erase = .andR d₀.erase d₁.erase := rfl
theorem LBDeriv.IsOneShotAux.erase_orR0 {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {G₀ G₁ : GoalFormula L V} {bg : Bool}
    (d : LBDeriv.IsOneShotAux P G₀ bg) :
    (LBDeriv.IsOneShotAux.orR0 (G₁ := G₁) d).erase = .orR0 d.erase := rfl
theorem LBDeriv.IsOneShotAux.erase_orR1 {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {G₀ G₁ : GoalFormula L V} {bg : Bool}
    (d : LBDeriv.IsOneShotAux P G₁ bg) :
    (LBDeriv.IsOneShotAux.orR1 (G₀ := G₀) d).erase = .orR1 d.erase := rfl
theorem LBDeriv.IsOneShotAux.erase_ax {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {A : LPAtom L V} {b bg : Bool}
    (h : (DefClause.atom A, b) ∈ P) :
    (LBDeriv.IsOneShotAux.ax (bg := bg) h).erase = .ax (List.mem_map_of_mem h) := rfl
theorem LBDeriv.IsOneShotAux.erase_impL {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {G : GoalFormula L V} {A : LPAtom L V} {b bg : Bool}
    (h : (DefClause.imp G A, b) ∈ P) (d : LBDeriv.IsOneShotAux P G b) :
    (LBDeriv.IsOneShotAux.impL (bg := bg) h d).erase =
      .impL (List.mem_map_of_mem h) d.erase := rfl
theorem LBDeriv.IsOneShotAux.erase_andL {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {D₀ D₁ : DefClause L V} {A : LPAtom L V} {b bg : Bool}
    (h : (DefClause.and D₀ D₁, b) ∈ P)
    (d : LBDeriv.IsOneShotAux ((D₀, b) :: (D₁, b) :: P) (.atom A) bg) :
    (LBDeriv.IsOneShotAux.andL (bg := bg) h d).erase =
      .andL (List.mem_map_of_mem h) d.erase := rfl
theorem LBDeriv.IsOneShotAux.erase_allL {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {D : DefClause L V} {A : LPAtom L V} {bg : Bool}
    (θ : V → L.Term V) (h : (D, true) ∈ P)
    (d : LBDeriv.IsOneShotAux ((D.subst θ, false) :: P) (.atom A) bg) :
    (LBDeriv.IsOneShotAux.allL (bg := bg) θ h d).erase =
      .allL θ (List.mem_map_of_mem h) d.erase := rfl
theorem LBDeriv.IsOneShotAux.erase_exR {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : List (DefClause L V × Bool)} {G : GoalFormula L V} (θ : V → L.Term V)
    (d : LBDeriv.IsOneShotAux P (G.subst θ) false) :
    (LBDeriv.IsOneShotAux.exR θ d).erase = .exR θ d.erase := rfl

/-- One-shot `LB` derivations whose quantifier steps never re-instantiate substituted formulas. -/
def LBDeriv.IsOneShot {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P : LPProgram L V} {G : GoalFormula L V} (D : LBDeriv P G) : Prop :=
  ∃ d : LBDeriv.IsOneShotAux (P.map (·, true)) G true,
    d.erase.cast (by simp [Function.comp_def]) rfl = D


private lemma unifEvalTerm_relabel_nom {L : FirstOrder.Language.{u, v}} {V : Type w}
    (k : ℕ) (θ : V → L.Term V) (I : ℕ × V → L.Term V) (hI : ∀ v, I (k, v) = θ v) :
    ∀ (t : L.Term V), unifEvalTerm I ((t.relabel (Sum.inl : V → V ⊕ (ℕ × V))).subst
      (nominalSubst (fun v ↦ (k, v)))) = t.subst θ
  | .var v => by simp [unifEvalTerm, nominalSubst, hI]
  | .func _ ts => by
    simp only [Term.relabel, Term.subst, unifEvalTerm]
    congr 1; funext i; exact unifEvalTerm_relabel_nom k θ I hI (ts i)

private lemma unifEvalAtom_relabel_nom {L : FirstOrder.Language.{u, v}} {V : Type w}
    (k : ℕ) (θ : V → L.Term V) (I : ℕ × V → L.Term V) (hI : ∀ v, I (k, v) = θ v)
    (A : LPAtom L V) :
    unifEvalAtom I ((A.relabel (Sum.inl : V → V ⊕ (ℕ × V))).subst
      (nominalSubst (fun v ↦ (k, v)))) = A.subst θ := by
  cases A
  simp only [LPAtom.relabel_mk, LPAtom.subst_mk, unifEvalAtom_mk, LPAtom.mk_eq_mk_iff, true_and]
  funext i; rw [← term_relabel_eq_subst]; exact unifEvalTerm_relabel_nom k θ I hI _

mutual
  private lemma unifEvalGoal_relabel_nom {L : FirstOrder.Language.{u, v}} {V : Type w}
      (k : ℕ) (θ : V → L.Term V) (I : ℕ × V → L.Term V) (hI : ∀ v, I (k, v) = θ v) :
      ∀ (G : GoalFormula L V), unifEvalGoal I ((G.relabel (Sum.inl : V → V ⊕ (ℕ × V))).subst
        (nominalSubst (fun v ↦ (k, v)))) = G.subst θ
    | .atom A => congrArg GoalFormula.atom (unifEvalAtom_relabel_nom k θ I hI A)
    | .imp D G => congrArg₂ GoalFormula.imp (unifEvalClause_relabel_nom k θ I hI D)
        (unifEvalGoal_relabel_nom k θ I hI G)
    | .and G₀ G₁ => congrArg₂ GoalFormula.and (unifEvalGoal_relabel_nom k θ I hI G₀)
        (unifEvalGoal_relabel_nom k θ I hI G₁)
    | .or G₀ G₁ => congrArg₂ GoalFormula.or (unifEvalGoal_relabel_nom k θ I hI G₀)
        (unifEvalGoal_relabel_nom k θ I hI G₁)
  private lemma unifEvalClause_relabel_nom {L : FirstOrder.Language.{u, v}} {V : Type w}
      (k : ℕ) (θ : V → L.Term V) (I : ℕ × V → L.Term V) (hI : ∀ v, I (k, v) = θ v) :
      ∀ (D : DefClause L V), unifEvalClause I ((D.relabel (Sum.inl : V → V ⊕ (ℕ × V))).subst
        (nominalSubst (fun v ↦ (k, v)))) = D.subst θ
    | .atom A => congrArg DefClause.atom (unifEvalAtom_relabel_nom k θ I hI A)
    | .imp G A => congrArg₂ DefClause.imp (unifEvalGoal_relabel_nom k θ I hI G)
        (unifEvalAtom_relabel_nom k θ I hI A)
    | .and D₀ D₁ => congrArg₂ DefClause.and (unifEvalClause_relabel_nom k θ I hI D₀)
        (unifEvalClause_relabel_nom k θ I hI D₁)
end

private lemma unifEvalTerm_congr {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I₁ I₂ : N → L.Term V} : ∀ {t : L.Term (V ⊕ N)},
    (∀ n ∈ termNominals t, I₁ n = I₂ n) → unifEvalTerm I₁ t = unifEvalTerm I₂ t
  | .var (.inl _), _ => rfl | .var (.inr n), hn => hn n rfl
  | .func _ ts, hn => by
    simp only [unifEvalTerm, Term.subst]; congr 1; funext i
    exact unifEvalTerm_congr fun n hm ↦ hn n (Set.mem_iUnion.mpr ⟨i, hm⟩)

private lemma unifEvalAtom_congr {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I₁ I₂ : N → L.Term V} {A : LPAtom L (V ⊕ N)}
    (hn : ∀ n ∈ atomNominals A, I₁ n = I₂ n) : unifEvalAtom I₁ A = unifEvalAtom I₂ A := by
  cases A; simp only [unifEvalAtom_mk, LPAtom.mk_eq_mk_iff, true_and]
  exact funext fun i ↦ unifEvalTerm_congr fun n hm ↦ hn n (Set.mem_iUnion.mpr ⟨i, hm⟩)

mutual
  private lemma unifEvalGoal_congr {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
      {I₁ I₂ : N → L.Term V} : ∀ {G : GoalFormula L (V ⊕ N)},
      (∀ n ∈ goalNominals G, I₁ n = I₂ n) → unifEvalGoal I₁ G = unifEvalGoal I₂ G
    | .atom _, hn => congrArg GoalFormula.atom (unifEvalAtom_congr hn)
    | .imp _ _, hn => congrArg₂ GoalFormula.imp (unifEvalClause_congr fun n h ↦ hn n (Or.inl h))
        (unifEvalGoal_congr fun n h ↦ hn n (Or.inr h))
    | .and _ _, hn => congrArg₂ GoalFormula.and (unifEvalGoal_congr fun n h ↦ hn n (Or.inl h))
        (unifEvalGoal_congr fun n h ↦ hn n (Or.inr h))
    | .or _ _, hn => congrArg₂ GoalFormula.or (unifEvalGoal_congr fun n h ↦ hn n (Or.inl h))
        (unifEvalGoal_congr fun n h ↦ hn n (Or.inr h))
  private lemma unifEvalClause_congr {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
      {I₁ I₂ : N → L.Term V} : ∀ {D : DefClause L (V ⊕ N)},
      (∀ n ∈ clauseNominals D, I₁ n = I₂ n) → unifEvalClause I₁ D = unifEvalClause I₂ D
    | .atom _, hn => congrArg DefClause.atom (unifEvalAtom_congr hn)
    | .imp _ _, hn => congrArg₂ DefClause.imp (unifEvalGoal_congr fun n h ↦ hn n (Or.inl h))
        (unifEvalAtom_congr fun n h ↦ hn n (Or.inr h))
    | .and _ _, hn => congrArg₂ DefClause.and (unifEvalClause_congr fun n h ↦ hn n (Or.inl h))
        (unifEvalClause_congr fun n h ↦ hn n (Or.inr h))
end

private lemma unifEvalProg_congr {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I₁ I₂ : N → L.Term V} {P : LPProgram L (V ⊕ N)}
    (hn : ∀ n ∈ progNominals P, I₁ n = I₂ n) : unifEvalProg I₁ P = unifEvalProg I₂ P := by
  induction P with
  | nil => rfl
  | cons _ _ ih =>
    simp [unifEvalClause_congr fun n h ↦ hn n (Or.inl h), ih fun n h ↦ hn n (Or.inr h)]

private lemma termNominals_nomSubst {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    (ρ : V → N) : ∀ (t : L.Term (V ⊕ N)),
    termNominals (t.subst (nominalSubst ρ)) ⊆ termNominals t ∪ ρ '' termObjVars t
  | .var (.inl v) => fun _ h ↦
    Or.inr ⟨v, rfl, Eq.symm (by simpa [termNominals, nominalSubst] using h)⟩
  | .var (.inr _) => fun _ h ↦ Or.inl h
  | .func _ ts => fun _ hn ↦ by
    simp only [Term.subst, termNominals, Set.mem_iUnion] at hn; rcases hn with ⟨i, hi⟩
    rcases termNominals_nomSubst ρ (ts i) hi with h | ⟨v, hv, rfl⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
    · exact Or.inr ⟨v, Set.mem_iUnion.mpr ⟨i, hv⟩, rfl⟩

private lemma atomNominals_nomSubst {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    (ρ : V → N) (A : LPAtom L (V ⊕ N)) :
    atomNominals (A.subst (nominalSubst ρ)) ⊆ atomNominals A ∪ ρ '' atomObjVars A := by
  intro _ hn
  simp only [atomNominals_def, LPAtom.subst_def, Set.mem_iUnion] at hn; rcases hn with ⟨i, hi⟩
  rcases termNominals_nomSubst ρ (A.args i) hi with h | ⟨v, hv, rfl⟩
  · exact Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
  · exact Or.inr ⟨v, Set.mem_iUnion.mpr ⟨i, hv⟩, rfl⟩

mutual
  private lemma goalNominals_nomSubst {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
      (ρ : V → N) : ∀ (G : GoalFormula L (V ⊕ N)),
      goalNominals (G.subst (nominalSubst ρ)) ⊆ goalNominals G ∪ ρ '' goalObjVars G
    | .atom A => atomNominals_nomSubst ρ A
    | .imp D G => fun _ hn ↦ hn.elim
        (fun h ↦ (clauseNominals_nomSubst ρ D h).elim (fun x ↦ Or.inl (Or.inl x))
          fun ⟨v, hv, e⟩ ↦ Or.inr ⟨v, Or.inl hv, e⟩)
        (fun h ↦ (goalNominals_nomSubst ρ G h).elim (fun x ↦ Or.inl (Or.inr x))
          fun ⟨v, hv, e⟩ ↦ Or.inr ⟨v, Or.inr hv, e⟩)
    | .and G₀ G₁ | .or G₀ G₁ => fun _ hn ↦ hn.elim
        (fun h ↦ (goalNominals_nomSubst ρ G₀ h).elim (fun x ↦ Or.inl (Or.inl x))
          fun ⟨v, hv, e⟩ ↦ Or.inr ⟨v, Or.inl hv, e⟩)
        (fun h ↦ (goalNominals_nomSubst ρ G₁ h).elim (fun x ↦ Or.inl (Or.inr x))
          fun ⟨v, hv, e⟩ ↦ Or.inr ⟨v, Or.inr hv, e⟩)
  private lemma clauseNominals_nomSubst {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
      (ρ : V → N) : ∀ (D : DefClause L (V ⊕ N)),
      clauseNominals (D.subst (nominalSubst ρ)) ⊆ clauseNominals D ∪ ρ '' clauseObjVars D
    | .atom A => atomNominals_nomSubst ρ A
    | .imp G A => fun _ hn ↦ hn.elim
        (fun h ↦ (goalNominals_nomSubst ρ G h).elim (fun x ↦ Or.inl (Or.inl x))
          fun ⟨v, hv, e⟩ ↦ Or.inr ⟨v, Or.inl hv, e⟩)
        (fun h ↦ (atomNominals_nomSubst ρ A h).elim (fun x ↦ Or.inl (Or.inr x))
          fun ⟨v, hv, e⟩ ↦ Or.inr ⟨v, Or.inr hv, e⟩)
    | .and D₀ D₁ => fun _ hn ↦ hn.elim
        (fun h ↦ (clauseNominals_nomSubst ρ D₀ h).elim (fun x ↦ Or.inl (Or.inl x))
          fun ⟨v, hv, e⟩ ↦ Or.inr ⟨v, Or.inl hv, e⟩)
        (fun h ↦ (clauseNominals_nomSubst ρ D₁ h).elim (fun x ↦ Or.inl (Or.inr x))
          fun ⟨v, hv, e⟩ ↦ Or.inr ⟨v, Or.inr hv, e⟩)
end

private lemma axConstraint_congr {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I₁ I₂ : N → L.Term V} {P : LPProgram L (V ⊕ N)} {B : LPAtom L (V ⊕ N)}
    (hP : ∀ n ∈ progNominals P, I₁ n = I₂ n) (hB : ∀ n ∈ atomNominals B, I₁ n = I₂ n) :
    axConstraint P B I₁ ↔ axConstraint P B I₂ := by
  simp only [axConstraint_iff, atomUnifyEq_iff_unifEvalAtom_eq]
  refine exists_congr fun A ↦ and_congr_right fun hm ↦ ?_
  rw [unifEvalAtom_congr fun n hn ↦ hP n (mem_progNominals_iff.mpr ⟨.atom A, hm, hn⟩),
    unifEvalAtom_congr hB]

@[simp] private def LBUDeriv.NomsLt {L : FirstOrder.Language.{u, v}} {V : Type w} (k : ℕ) :
    ∀ {P : LPProgram L (V ⊕ (ℕ × V))} {G : GoalFormula L (V ⊕ (ℕ × V))},
      LBUDeriv P G → Prop
  | P, _, .impR (D := D) (G := G) d =>
    (∀ n ∈ queryNominals (P, .imp D G), n.1 < k) ∧ LBUDeriv.NomsLt k d
  | P, _, .andR (G₀ := G₀) (G₁ := G₁) d₀ d₁ =>
    (∀ n ∈ queryNominals (P, .and G₀ G₁), n.1 < k) ∧ LBUDeriv.NomsLt k d₀ ∧ LBUDeriv.NomsLt k d₁
  | P, _, .orR0 (G₀ := G₀) (G₁ := G₁) d =>
    (∀ n ∈ queryNominals (P, .or G₀ G₁), n.1 < k) ∧ LBUDeriv.NomsLt k d
  | P, _, .orR1 (G₀ := G₀) (G₁ := G₁) d =>
    (∀ n ∈ queryNominals (P, .or G₀ G₁), n.1 < k) ∧ LBUDeriv.NomsLt k d
  | P, _, .ax (B := B) => ∀ n ∈ queryNominals (P, .atom B), n.1 < k
  | P, _, .impL (B := B) _ d =>
    (∀ n ∈ queryNominals (P, .atom B), n.1 < k) ∧ LBUDeriv.NomsLt k d
  | P, _, .andL _ (A := B) d =>
    (∀ n ∈ queryNominals (P, .atom B), n.1 < k) ∧ LBUDeriv.NomsLt k d
  | P, _, .allL _ _ (A := B) _ d =>
    (∀ n ∈ queryNominals (P, .atom B), n.1 < k) ∧ LBUDeriv.NomsLt k d
  | P, G, .exR _ _ d => (∀ n ∈ queryNominals (P, G), n.1 < k) ∧ LBUDeriv.NomsLt k d

private lemma lbuDeriv_nomsLt_mono {L : FirstOrder.Language.{u, v}} {V : Type w} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    ∀ {P : LPProgram L (V ⊕ (ℕ × V))} {G : GoalFormula L (V ⊕ (ℕ × V))} {R : LBUDeriv P G},
      R.NomsLt k₁ → R.NomsLt k₂
  | _, _, .impR _, h => by
    simp only [LBUDeriv.NomsLt] at h ⊢
    exact ⟨fun n hn ↦ lt_of_lt_of_le (h.1 n hn) hk, lbuDeriv_nomsLt_mono hk h.2⟩
  | _, _, .andR _ _, h => by
    simp only [LBUDeriv.NomsLt] at h ⊢
    exact ⟨fun n hn ↦ lt_of_lt_of_le (h.1 n hn) hk, lbuDeriv_nomsLt_mono hk h.2.1,
      lbuDeriv_nomsLt_mono hk h.2.2⟩
  | _, _, .orR0 _, h => by
    simp only [LBUDeriv.NomsLt] at h ⊢
    exact ⟨fun n hn ↦ lt_of_lt_of_le (h.1 n hn) hk, lbuDeriv_nomsLt_mono hk h.2⟩
  | _, _, .orR1 _, h => by
    simp only [LBUDeriv.NomsLt] at h ⊢
    exact ⟨fun n hn ↦ lt_of_lt_of_le (h.1 n hn) hk, lbuDeriv_nomsLt_mono hk h.2⟩
  | _, _, .ax, hr => fun n hn ↦ lt_of_lt_of_le (hr n hn) hk
  | _, _, .impL _ _, h => by
    simp only [LBUDeriv.NomsLt] at h ⊢
    exact ⟨fun n hn ↦ lt_of_lt_of_le (h.1 n hn) hk, lbuDeriv_nomsLt_mono hk h.2⟩
  | _, _, .andL _ _, h => by
    simp only [LBUDeriv.NomsLt] at h ⊢
    exact ⟨fun n hn ↦ lt_of_lt_of_le (h.1 n hn) hk, lbuDeriv_nomsLt_mono hk h.2⟩
  | _, _, .allL _ _ _ _, h => by
    simp only [LBUDeriv.NomsLt] at h ⊢
    exact ⟨fun n hn ↦ lt_of_lt_of_le (h.1 n hn) hk, lbuDeriv_nomsLt_mono hk h.2⟩
  | _, _, .exR _ _ _, h => by
    simp only [LBUDeriv.NomsLt] at h ⊢
    exact ⟨fun n hn ↦ lt_of_lt_of_le (h.1 n hn) hk, lbuDeriv_nomsLt_mono hk h.2⟩

private lemma lbuDeriv_nomsLt_root {L : FirstOrder.Language.{u, v}} {V : Type w} {k : ℕ} :
    ∀ {P : LPProgram L (V ⊕ (ℕ × V))} {G : GoalFormula L (V ⊕ (ℕ × V))} {R : LBUDeriv P G},
      R.NomsLt k → ∀ n ∈ queryNominals (P, G), n.1 < k
  | _, _, .impR _, h => by simp only [LBUDeriv.NomsLt] at h; exact h.1
  | _, _, .andR _ _, h => by simp only [LBUDeriv.NomsLt] at h; exact h.1
  | _, _, .orR0 _, h => by simp only [LBUDeriv.NomsLt] at h; exact h.1
  | _, _, .orR1 _, h => by simp only [LBUDeriv.NomsLt] at h; exact h.1
  | _, _, .ax, hr => hr
  | _, _, .impL _ _, h => by simp only [LBUDeriv.NomsLt] at h; exact h.1
  | _, _, .andL _ _, h => by simp only [LBUDeriv.NomsLt] at h; exact h.1
  | _, _, .allL _ _ _ _, h => by simp only [LBUDeriv.NomsLt] at h; exact h.1
  | _, _, .exR _ _ _, h => by simp only [LBUDeriv.NomsLt] at h; exact h.1

private lemma lbuDeriv_nomsLt_cast {L : FirstOrder.Language.{u, v}} {V : Type w} (k : ℕ)
    {P₁ P₂ : LPProgram L (V ⊕ (ℕ × V))} {G₁ G₂ : GoalFormula L (V ⊕ (ℕ × V))}
    (hP : P₁ = P₂) (hG : G₁ = G₂) (R : LBUDeriv P₁ G₁) :
    (R.cast hP hG).NomsLt k ↔ R.NomsLt k := by subst hP hG; rfl

private lemma unifEvalQuery_congr {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I₁ I₂ : N → L.Term V} {P : LPProgram L (V ⊕ N)} {G : GoalFormula L (V ⊕ N)}
    (hn : ∀ n ∈ queryNominals (P, G), I₁ n = I₂ n) :
    unifEvalQuery I₁ (P, G) = unifEvalQuery I₂ (P, G) :=
  Prod.ext (unifEvalProg_congr fun n h ↦ hn n (Or.inl h))
    (unifEvalGoal_congr fun n h ↦ hn n (Or.inr h))

private lemma lbuDeriv_congr_lt {L : FirstOrder.Language.{u, v}} {V : Type w} :
    ∀ {P : LPProgram L (V ⊕ (ℕ × V))} {G : GoalFormula L (V ⊕ (ℕ × V))} (R : LBUDeriv P G)
      (k : ℕ), R.NomsLt k → {I₁ I₂ : ℕ × V → L.Term V} → (∀ n, n.1 < k → I₁ n = I₂ n) →
      (R.Satisfies I₁ ↔ R.Satisfies I₂) ∧ R.evalTree I₁ = R.evalTree I₂
  | P, _, .impR (D := D) (G := G) d, k, hN, I₁, I₂, hI => by
    simp only [LBUDeriv.NomsLt] at hN; rcases hN with ⟨hr, hd⟩
    have ih := lbuDeriv_congr_lt d k hd hI
    have hq := unifEvalQuery_congr (P := P) (G := .imp D G) fun n hn ↦ hI n (hr n hn)
    refine ⟨ih.1, ?_⟩
    simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_impR, LPTree.map_node, List.map_cons,
      List.map_nil, hq]
    exact congrArg _ (congrArg (· :: []) ih.2)
  | P, _, .andR (G₀ := G₀) (G₁ := G₁) d₀ d₁, k, hN, I₁, I₂, hI => by
    simp only [LBUDeriv.NomsLt] at hN; rcases hN with ⟨hr, hd₀, hd₁⟩
    have ih₀ := lbuDeriv_congr_lt d₀ k hd₀ hI
    have ih₁ := lbuDeriv_congr_lt d₁ k hd₁ hI
    have hq := unifEvalQuery_congr (P := P) (G := .and G₀ G₁) fun n hn ↦ hI n (hr n hn)
    refine ⟨and_congr ih₀.1 ih₁.1, ?_⟩
    simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_andR, LPTree.map_node, List.map_cons,
      List.map_nil, hq]
    exact congrArg _ (congrArg₂ (fun a b ↦ [a, b]) ih₀.2 ih₁.2)
  | P, _, .orR0 (G₀ := G₀) (G₁ := G₁) d, k, hN, I₁, I₂, hI => by
    simp only [LBUDeriv.NomsLt] at hN; rcases hN with ⟨hr, hd⟩
    have ih := lbuDeriv_congr_lt d k hd hI
    have hq := unifEvalQuery_congr (P := P) (G := .or G₀ G₁) fun n hn ↦ hI n (hr n hn)
    refine ⟨ih.1, ?_⟩
    simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_orR0, LPTree.map_node, List.map_cons,
      List.map_nil, hq]
    exact congrArg _ (congrArg (· :: []) ih.2)
  | P, _, .orR1 (G₀ := G₀) (G₁ := G₁) d, k, hN, I₁, I₂, hI => by
    simp only [LBUDeriv.NomsLt] at hN; rcases hN with ⟨hr, hd⟩
    have ih := lbuDeriv_congr_lt d k hd hI
    have hq := unifEvalQuery_congr (P := P) (G := .or G₀ G₁) fun n hn ↦ hI n (hr n hn)
    refine ⟨ih.1, ?_⟩
    simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_orR1, LPTree.map_node, List.map_cons,
      List.map_nil, hq]
    exact congrArg _ (congrArg (· :: []) ih.2)
  | P, _, .ax (B := B), k, hr, I₁, I₂, hI => by
    have hq := unifEvalQuery_congr (P := P) (G := .atom B) fun n hn ↦ hI n (hr n hn)
    refine ⟨axConstraint_congr (fun n hn ↦ hI n (hr n (Or.inl hn)))
      (fun n hn ↦ hI n (hr n (Or.inr hn))), ?_⟩
    simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_ax, LPTree.map_node, List.map_nil, hq]
  | P, _, .impL (A := A) (B := B) hmem d, k, hN, I₁, I₂, hI => by
    simp only [LBUDeriv.NomsLt] at hN; rcases hN with ⟨hr, hd⟩
    have ih := lbuDeriv_congr_lt d k hd hI
    have hq := unifEvalQuery_congr (P := P) (G := .atom B) fun n hn ↦ hI n (hr n hn)
    have hA : unifEvalAtom I₁ A = unifEvalAtom I₂ A := unifEvalAtom_congr fun n hn ↦
      hI n (hr n (Or.inl (mem_progNominals_iff.mpr ⟨_, hmem, Or.inr hn⟩)))
    have hB : unifEvalAtom I₁ B = unifEvalAtom I₂ B :=
      unifEvalAtom_congr fun n hn ↦ hI n (hr n (Or.inr hn))
    refine ⟨and_congr ih.1 ?_, ?_⟩
    · simp only [atomUnifyEq_iff_unifEvalAtom_eq, hA, hB]
    · simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_impL, LPTree.map_node, List.map_cons,
        List.map_nil, hq]
      exact congrArg _ (congrArg (· :: []) ih.2)
  | P, _, .andL (A := A) _ d, k, hN, I₁, I₂, hI => by
    simp only [LBUDeriv.NomsLt] at hN; rcases hN with ⟨hr, hd⟩
    have ih := lbuDeriv_congr_lt d k hd hI
    have hq := unifEvalQuery_congr (P := P) (G := .atom A) fun n hn ↦ hI n (hr n hn)
    refine ⟨ih.1, ?_⟩
    simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_andL, LPTree.map_node, List.map_cons,
      List.map_nil, hq]
    exact congrArg _ (congrArg (· :: []) ih.2)
  | P, _, .allL (A := A) _ _ _ d, k, hN, I₁, I₂, hI => by
    simp only [LBUDeriv.NomsLt] at hN; rcases hN with ⟨hr, hd⟩
    have ih := lbuDeriv_congr_lt d k hd hI
    have hq := unifEvalQuery_congr (P := P) (G := .atom A) fun n hn ↦ hI n (hr n hn)
    refine ⟨ih.1, ?_⟩
    simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_allL, LPTree.map_node, List.map_cons,
      List.map_nil, hq]
    exact congrArg _ (congrArg (· :: []) ih.2)
  | P, G, .exR _ _ d, k, hN, I₁, I₂, hI => by
    simp only [LBUDeriv.NomsLt] at hN; rcases hN with ⟨hr, hd⟩
    have ih := lbuDeriv_congr_lt d k hd hI
    have hq := unifEvalQuery_congr (P := P) (G := G) fun n hn ↦ hI n (hr n hn)
    refine ⟨ih.1, ?_⟩
    simp only [LBUDeriv.evalTree_def, LBUDeriv.toTree_exR, LPTree.map_node, List.map_cons,
      List.map_nil, hq]
    exact congrArg _ (congrArg (· :: []) ih.2)

private lemma goalMatch_atom {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I : N → L.Term V} {G_R : GoalFormula L (V ⊕ N)} {A : LPAtom L V} {bg : Bool}
    (h : if bg then G_R = (GoalFormula.atom A).relabel Sum.inl else unifEvalGoal I G_R = .atom A) :
    ∃ B_R, G_R = .atom B_R ∧ unifEvalAtom I B_R = A := by
  cases bg with
  | true => exact ⟨A.relabel Sum.inl, h, by simp⟩
  | false =>
    cases G_R with
    | atom B_R =>
      simp only [unifEvalGoal_atom, GoalFormula.atom.injEq, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨B_R, rfl, h⟩
    | imp _ _ | and _ _ | or _ _ => simp at h

private lemma goalMatch_imp {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I : N → L.Term V} {G_R : GoalFormula L (V ⊕ N)} {D : DefClause L V} {G : GoalFormula L V}
    {bg : Bool}
    (h : if bg then G_R = (GoalFormula.imp D G).relabel Sum.inl
      else unifEvalGoal I G_R = .imp D G) :
    ∃ D_R G_R', G_R = .imp D_R G_R' ∧
      (if bg then D_R = D.relabel Sum.inl else unifEvalClause I D_R = D) ∧
      (if bg then G_R' = G.relabel Sum.inl else unifEvalGoal I G_R' = G) := by
  cases bg with
  | true => exact ⟨D.relabel Sum.inl, G.relabel Sum.inl, h, rfl, rfl⟩
  | false =>
    cases G_R with
    | imp D_R G_R' =>
      simp only [unifEvalGoal_imp, GoalFormula.imp.injEq] at h
      exact ⟨D_R, G_R', rfl, h.1, h.2⟩
    | atom _ | and _ _ | or _ _ => simp at h

private lemma goalMatch_and {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I : N → L.Term V} {G_R : GoalFormula L (V ⊕ N)} {G₀ G₁ : GoalFormula L V} {bg : Bool}
    (h : if bg then G_R = (GoalFormula.and G₀ G₁).relabel Sum.inl
      else unifEvalGoal I G_R = .and G₀ G₁) :
    ∃ G₀_R G₁_R, G_R = .and G₀_R G₁_R ∧
      (if bg then G₀_R = G₀.relabel Sum.inl else unifEvalGoal I G₀_R = G₀) ∧
      (if bg then G₁_R = G₁.relabel Sum.inl else unifEvalGoal I G₁_R = G₁) := by
  cases bg with
  | true => exact ⟨G₀.relabel Sum.inl, G₁.relabel Sum.inl, h, rfl, rfl⟩
  | false =>
    cases G_R with
    | and G₀_R G₁_R =>
      simp only [unifEvalGoal_and, GoalFormula.and.injEq] at h
      exact ⟨G₀_R, G₁_R, rfl, h.1, h.2⟩
    | atom _ | imp _ _ | or _ _ => simp at h

private lemma goalMatch_or {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I : N → L.Term V} {G_R : GoalFormula L (V ⊕ N)} {G₀ G₁ : GoalFormula L V} {bg : Bool}
    (h : if bg then G_R = (GoalFormula.or G₀ G₁).relabel Sum.inl
      else unifEvalGoal I G_R = .or G₀ G₁) :
    ∃ G₀_R G₁_R, G_R = .or G₀_R G₁_R ∧
      (if bg then G₀_R = G₀.relabel Sum.inl else unifEvalGoal I G₀_R = G₀) ∧
      (if bg then G₁_R = G₁.relabel Sum.inl else unifEvalGoal I G₁_R = G₁) := by
  cases bg with
  | true => exact ⟨G₀.relabel Sum.inl, G₁.relabel Sum.inl, h, rfl, rfl⟩
  | false =>
    cases G_R with
    | or G₀_R G₁_R =>
      simp only [unifEvalGoal_or, GoalFormula.or.injEq] at h
      exact ⟨G₀_R, G₁_R, rfl, h.1, h.2⟩
    | atom _ | imp _ _ | and _ _ => simp at h

private lemma clauseMatch_atom {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I : N → L.Term V} {D_R : DefClause L (V ⊕ N)} {A : LPAtom L V} {b : Bool}
    (h : if b then D_R = (DefClause.atom A).relabel Sum.inl else unifEvalClause I D_R = .atom A) :
    ∃ A_R, D_R = .atom A_R ∧ unifEvalAtom I A_R = A := by
  cases b with
  | true => exact ⟨A.relabel Sum.inl, h, by simp⟩
  | false =>
    cases D_R with
    | atom A_R =>
      simp only [unifEvalClause_atom, DefClause.atom.injEq, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨A_R, rfl, h⟩
    | imp _ _ | and _ _ => simp at h

private lemma clauseMatch_imp {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I : N → L.Term V} {D_R : DefClause L (V ⊕ N)} {G : GoalFormula L V} {A : LPAtom L V}
    {b : Bool}
    (h : if b then D_R = (DefClause.imp G A).relabel Sum.inl
      else unifEvalClause I D_R = .imp G A) :
    ∃ G_R A_R, D_R = .imp G_R A_R ∧
      (if b then G_R = G.relabel Sum.inl else unifEvalGoal I G_R = G) ∧
      unifEvalAtom I A_R = A := by
  cases b with
  | true => exact ⟨G.relabel Sum.inl, A.relabel Sum.inl, h, rfl, by simp⟩
  | false =>
    cases D_R with
    | imp G_R A_R =>
      simp only [unifEvalClause_imp, DefClause.imp.injEq] at h
      exact ⟨G_R, A_R, rfl, h.1, h.2⟩
    | atom _ | and _ _ => simp at h

private lemma clauseMatch_and {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    {I : N → L.Term V} {D_R : DefClause L (V ⊕ N)} {D₀ D₁ : DefClause L V} {b : Bool}
    (h : if b then D_R = (DefClause.and D₀ D₁).relabel Sum.inl
      else unifEvalClause I D_R = .and D₀ D₁) :
    ∃ D₀_R D₁_R, D_R = .and D₀_R D₁_R ∧
      (if b then D₀_R = D₀.relabel Sum.inl else unifEvalClause I D₀_R = D₀) ∧
      (if b then D₁_R = D₁.relabel Sum.inl else unifEvalClause I D₁_R = D₁) := by
  cases b with
  | true => exact ⟨D₀.relabel Sum.inl, D₁.relabel Sum.inl, h, rfl, rfl⟩
  | false =>
    cases D_R with
    | and D₀_R D₁_R =>
      simp only [unifEvalClause_and, DefClause.and.injEq] at h
      exact ⟨D₀_R, D₁_R, rfl, h.1, h.2⟩
    | atom _ | imp _ _ => simp at h

private lemma unifEvalProg_eq_of_hRel {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    (I : N → L.Term V) {P : List (DefClause L V × Bool)} {P_R : LPProgram L (V ⊕ N)}
    (hLen : P_R.length = P.length)
    (hRel : ∀ i (hi : i < P.length),
      let p := P[i]; let pr := P_R[i]'(hLen ▸ hi)
      if p.2 then pr = p.1.relabel Sum.inl else unifEvalClause I pr = p.1) :
    unifEvalProg I P_R = P.map Prod.fst := by
  refine List.ext_getElem (by simp [unifEvalProg_def, LPProgram.subst_def, hLen]) fun i h1 h2 ↦ ?_
  have hi : i < P.length := by simpa using h2
  have hr := hRel i hi
  dsimp only at hr
  simp only [unifEvalProg_def, LPProgram.subst_def, List.getElem_map]
  change unifEvalClause I (P_R[i]'(hLen ▸ hi)) = P[i].1
  cases hb : P[i].2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hr; exact hr
  · simp only [hb, ↓reduceIte] at hr; rw [hr, unifEvalClause_relabel_inl]

private lemma unifEvalGoal_eq_of_hGoal {L : FirstOrder.Language.{u, v}} {V : Type w} {N : Type z}
    (I : N → L.Term V) {G : GoalFormula L V} {G_R : GoalFormula L (V ⊕ N)} {bg : Bool}
    (hGoal : if bg then G_R = G.relabel Sum.inl else unifEvalGoal I G_R = G) :
    unifEvalGoal I G_R = G := by cases bg <;> simp_all [unifEvalGoal_relabel_inl]

private lemma hRel_congr_lt {L : FirstOrder.Language.{u, v}} {V : Type w} {k : ℕ}
    {I₀ I₁ : ℕ × V → L.Term V} {P : List (DefClause L V × Bool)}
    {P_R : LPProgram L (V ⊕ (ℕ × V))} (hLen : P_R.length = P.length)
    (hRel : ∀ i (hi : i < P.length),
      let p := P[i]; let pr := P_R[i]'(hLen ▸ hi)
      if p.2 then pr = p.1.relabel Sum.inl else unifEvalClause I₀ pr = p.1)
    (hNom : ∀ n ∈ progNominals P_R, n.1 < k) (hAgree : ∀ n, n.1 < k → I₁ n = I₀ n) :
    ∀ i (hi : i < P.length),
      let p := P[i]; let pr := P_R[i]'(hLen ▸ hi)
      if p.2 then pr = p.1.relabel Sum.inl else unifEvalClause I₁ pr = p.1 := by
  intro i hi
  have hr := hRel i hi
  dsimp only at hr ⊢
  by_cases hb : P[i].2 = true
  · simp only [hb] at hr ⊢; exact hr
  · simp only [hb] at hr ⊢
    rw [← hr]
    exact unifEvalClause_congr fun n hn ↦
      hAgree n (hNom n (mem_progNominals_iff.mpr ⟨_, List.getElem_mem _, hn⟩))

private lemma hGoal_congr_lt {L : FirstOrder.Language.{u, v}} {V : Type w} {k : ℕ}
    {I₀ I₁ : ℕ × V → L.Term V} {G : GoalFormula L V} {G_R : GoalFormula L (V ⊕ (ℕ × V))}
    {bg : Bool} (hGoal : if bg then G_R = G.relabel Sum.inl else unifEvalGoal I₀ G_R = G)
    (hNom : ∀ n ∈ goalNominals G_R, n.1 < k) (hAgree : ∀ n, n.1 < k → I₁ n = I₀ n) :
    if bg then G_R = G.relabel Sum.inl else unifEvalGoal I₁ G_R = G := by
  cases bg with
  | true => exact hGoal
  | false =>
    change unifEvalGoal I₀ G_R = G at hGoal
    change unifEvalGoal I₁ G_R = G
    rw [← hGoal]
    exact unifEvalGoal_congr fun n hn ↦ hAgree n (hNom n hn)

private def OneShotRes {L : FirstOrder.Language.{u, v}} {V : Type w} (k₀ : ℕ)
    (I₀ : ℕ × V → L.Term V) (P_R : LPProgram L (V ⊕ (ℕ × V)))
    (G_R : GoalFormula L (V ⊕ (ℕ × V))) (t : LPTree L V) : Type (max u v w) :=
  Σ (k₁ : ℕ) (I₁ : ℕ × V → L.Term V), { R : LBUDeriv P_R G_R //
    k₀ ≤ k₁ ∧ (∀ n, n.1 < k₀ → I₁ n = I₀ n) ∧ R.Satisfies I₁ ∧
      R.evalTree I₁ = t ∧ R.NomsLt k₁ }

private noncomputable def oneShot_to_lbuDeriv {L : FirstOrder.Language.{u, v}} {V : Type w} :
    ∀ {P : List (DefClause L V × Bool)} {G : GoalFormula L V} {bg : Bool}
      (d : LBDeriv.IsOneShotAux P G bg) (k₀ : ℕ) (I₀ : ℕ × V → L.Term V)
      (P_R : LPProgram L (V ⊕ (ℕ × V))) (G_R : GoalFormula L (V ⊕ (ℕ × V)))
      (hLen : P_R.length = P.length),
      (∀ i (hi : i < P.length),
        let p := P[i]; let pr := P_R[i]'(hLen ▸ hi)
        if p.2 then pr = p.1.relabel Sum.inl else unifEvalClause I₀ pr = p.1) →
      (if bg then G_R = G.relabel Sum.inl else unifEvalGoal I₀ G_R = G) →
      (∀ n ∈ queryNominals (P_R, G_R), n.1 < k₀) →
      OneShotRes k₀ I₀ P_R G_R d.erase.toTree
  | P, _, bg, .impR (D := D) (G := G) d, k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    have hm := goalMatch_imp hGoal
    let D_R := Classical.choose hm
    let G_R' := Classical.choose (Classical.choose_spec hm)
    have hSpec := Classical.choose_spec (Classical.choose_spec hm)
    have hRel' : ∀ i (hi : i < ((D, bg) :: P).length),
        let p := ((D, bg) :: P)[i]
        let pr := (D_R :: P_R)[i]'(by simp only [List.length_cons, hLen] at hi ⊢; exact hi)
        if p.2 then pr = p.1.relabel Sum.inl else unifEvalClause I₀ pr = p.1 := by
      intro i hi
      cases i with
      | zero => exact hSpec.2.1
      | succ j => exact hRel j (Nat.succ_lt_succ_iff.mp hi)
    have hNom' : ∀ n ∈ queryNominals (D_R :: P_R, G_R'), n.1 < k₀ := by
      intro n hn
      apply hNom
      rw [hSpec.1]
      rcases hn with (h | h) | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have res :=
      oneShot_to_lbuDeriv d k₀ I₀ (D_R :: P_R) G_R' (by simp [hLen]) hRel' hSpec.2.2 hNom'
    rcases res with ⟨k₁, I₁, R', hk₀₁, hAgree, hSat, hTree, hNoms⟩
    have hNom₁ : ∀ n ∈ queryNominals (P_R, G_R), n.1 < k₁ :=
      fun n hn ↦ lt_of_lt_of_le (hNom n hn) hk₀₁
    have hP_eval : unifEvalProg I₁ P_R = P.map Prod.fst :=
      unifEvalProg_eq_of_hRel I₁ hLen
        (hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree)
    have hG_eval : unifEvalGoal I₁ G_R = .imp D G :=
      unifEvalGoal_eq_of_hGoal I₁ (hGoal_congr_lt hGoal (fun n hn ↦ hNom n (Or.inr hn)) hAgree)
    refine ⟨k₁, I₁, LBUDeriv.cast rfl hSpec.1.symm (.impR R'), hk₀₁, hAgree, ?_, ?_, ?_⟩
    · simpa [LBUDeriv.satisfies_cast] using hSat
    · rw [LBUDeriv.evalTree_cast]
      rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_impR,
        LBDeriv.IsOneShotAux.erase_impR, LBDeriv.toTree_impR]
      rw [LPTree.map_node, List.map_cons, List.map_nil]
      change LPTree.node .impR (unifEvalQuery I₁ (P_R, .imp D_R G_R')) [R'.evalTree I₁] = _
      rw [hTree, ← hSpec.1, unifEvalQuery_mk]
      exact congrArg (fun q ↦ LPTree.node .impR q [d.erase.toTree]) (Prod.ext hP_eval hG_eval)
    · rw [lbuDeriv_nomsLt_cast]; simp only [LBUDeriv.NomsLt]; rw [← hSpec.1]
      exact ⟨hNom₁, hNoms⟩
  | P, _, _, .andR (G₀ := G₀) (G₁ := G₁) d₀ d₁, k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    have hm := goalMatch_and hGoal
    let G₀_R := Classical.choose hm
    let G₁_R := Classical.choose (Classical.choose_spec hm)
    have hSpec := Classical.choose_spec (Classical.choose_spec hm)
    have hNom₀ : ∀ n ∈ queryNominals (P_R, G₀_R), n.1 < k₀ := by
      intro n hn; apply hNom; rw [hSpec.1]
      exact hn.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    have hNom₁ : ∀ n ∈ queryNominals (P_R, G₁_R), n.1 < k₀ := by
      intro n hn; apply hNom; rw [hSpec.1]
      exact hn.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
    have res₀ := oneShot_to_lbuDeriv d₀ k₀ I₀ P_R G₀_R hLen hRel hSpec.2.1 hNom₀
    rcases res₀ with ⟨k₁, I₁, R₀, hk₀₁, hAgree₀₁, hSat₀, hTree₀, hNoms₀⟩
    have hRel₁ := hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree₀₁
    have hGoal₁ := hGoal_congr_lt hSpec.2.2 (fun n hn ↦ hNom₁ n (Or.inr hn)) hAgree₀₁
    have hNom₁' : ∀ n ∈ queryNominals (P_R, G₁_R), n.1 < k₁ :=
      fun n hn ↦ lt_of_lt_of_le (hNom₁ n hn) hk₀₁
    have res₁ := oneShot_to_lbuDeriv d₁ k₁ I₁ P_R G₁_R hLen hRel₁ hGoal₁ hNom₁'
    rcases res₁ with ⟨k₂, I₂, R₁, hk₁₂, hAgree₁₂, hSat₁, hTree₁, hNoms₁⟩
    have hAgree₀₂ : ∀ n, n.1 < k₀ → I₂ n = I₀ n :=
      fun n hn ↦ (hAgree₁₂ n (lt_of_lt_of_le hn hk₀₁)).trans (hAgree₀₁ n hn)
    have hCongr₀ := lbuDeriv_congr_lt R₀ k₁ hNoms₀ hAgree₁₂
    have hNom₂ : ∀ n ∈ queryNominals (P_R, G_R), n.1 < k₂ :=
      fun n hn ↦ lt_of_lt_of_le (hNom n hn) (hk₀₁.trans hk₁₂)
    have hP_eval : unifEvalProg I₂ P_R = P.map Prod.fst :=
      unifEvalProg_eq_of_hRel I₂ hLen
        (hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree₀₂)
    have hG_eval : unifEvalGoal I₂ G_R = .and G₀ G₁ :=
      unifEvalGoal_eq_of_hGoal I₂ (hGoal_congr_lt hGoal (fun n hn ↦ hNom n (Or.inr hn)) hAgree₀₂)
    refine ⟨k₂, I₂, LBUDeriv.cast rfl hSpec.1.symm (.andR R₀ R₁),
      hk₀₁.trans hk₁₂, hAgree₀₂, ?_, ?_, ?_⟩
    · rw [LBUDeriv.satisfies_cast]; exact ⟨hCongr₀.1.mpr hSat₀, hSat₁⟩
    · rw [LBUDeriv.evalTree_cast]
      rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_andR,
        LBDeriv.IsOneShotAux.erase_andR, LBDeriv.toTree_andR]
      rw [LPTree.map_node, List.map_cons, List.map_cons, List.map_nil]
      change LPTree.node .andR (unifEvalQuery I₂ (P_R, .and G₀_R G₁_R))
        [R₀.evalTree I₂, R₁.evalTree I₂] = _
      rw [hCongr₀.2, hTree₀, hTree₁, ← hSpec.1, unifEvalQuery_mk]
      exact congrArg (fun q ↦ LPTree.node .andR q [d₀.erase.toTree, d₁.erase.toTree])
        (Prod.ext hP_eval hG_eval)
    · rw [lbuDeriv_nomsLt_cast]; simp only [LBUDeriv.NomsLt]; rw [← hSpec.1]
      exact ⟨hNom₂, lbuDeriv_nomsLt_mono hk₁₂ hNoms₀, hNoms₁⟩
  | P, _, _, .orR0 (G₀ := G₀) (G₁ := G₁) d, k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    have hm := goalMatch_or hGoal
    let G₀_R := Classical.choose hm
    let G₁_R := Classical.choose (Classical.choose_spec hm)
    have hSpec := Classical.choose_spec (Classical.choose_spec hm)
    have hNom₀ : ∀ n ∈ queryNominals (P_R, G₀_R), n.1 < k₀ := by
      intro n hn; apply hNom; rw [hSpec.1]
      exact hn.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
    have res := oneShot_to_lbuDeriv d k₀ I₀ P_R G₀_R hLen hRel hSpec.2.1 hNom₀
    rcases res with ⟨k₁, I₁, R', hk₀₁, hAgree, hSat, hTree, hNoms⟩
    have hNom₁ : ∀ n ∈ queryNominals (P_R, G_R), n.1 < k₁ :=
      fun n hn ↦ lt_of_lt_of_le (hNom n hn) hk₀₁
    have hP_eval : unifEvalProg I₁ P_R = P.map Prod.fst :=
      unifEvalProg_eq_of_hRel I₁ hLen
        (hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree)
    have hG_eval : unifEvalGoal I₁ G_R = .or G₀ G₁ :=
      unifEvalGoal_eq_of_hGoal I₁ (hGoal_congr_lt hGoal (fun n hn ↦ hNom n (Or.inr hn)) hAgree)
    refine ⟨k₁, I₁, LBUDeriv.cast rfl hSpec.1.symm (.orR0 R'), hk₀₁, hAgree, ?_, ?_, ?_⟩
    · simpa [LBUDeriv.satisfies_cast] using hSat
    · rw [LBUDeriv.evalTree_cast]
      rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_orR0,
        LBDeriv.IsOneShotAux.erase_orR0, LBDeriv.toTree_orR0]
      rw [LPTree.map_node, List.map_cons, List.map_nil]
      change LPTree.node .orR0 (unifEvalQuery I₁ (P_R, .or G₀_R G₁_R)) [R'.evalTree I₁] = _
      rw [hTree, ← hSpec.1, unifEvalQuery_mk]
      exact congrArg (fun q ↦ LPTree.node .orR0 q [d.erase.toTree]) (Prod.ext hP_eval hG_eval)
    · rw [lbuDeriv_nomsLt_cast]; simp only [LBUDeriv.NomsLt]; rw [← hSpec.1]
      exact ⟨hNom₁, hNoms⟩
  | P, _, _, .orR1 (G₀ := G₀) (G₁ := G₁) d, k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    have hm := goalMatch_or hGoal
    let G₀_R := Classical.choose hm
    let G₁_R := Classical.choose (Classical.choose_spec hm)
    have hSpec := Classical.choose_spec (Classical.choose_spec hm)
    have hNom₁ : ∀ n ∈ queryNominals (P_R, G₁_R), n.1 < k₀ := by
      intro n hn; apply hNom; rw [hSpec.1]
      exact hn.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
    have res := oneShot_to_lbuDeriv d k₀ I₀ P_R G₁_R hLen hRel hSpec.2.2 hNom₁
    rcases res with ⟨k₁, I₁, R', hk₀₁, hAgree, hSat, hTree, hNoms⟩
    have hNom₁' : ∀ n ∈ queryNominals (P_R, G_R), n.1 < k₁ :=
      fun n hn ↦ lt_of_lt_of_le (hNom n hn) hk₀₁
    have hP_eval : unifEvalProg I₁ P_R = P.map Prod.fst :=
      unifEvalProg_eq_of_hRel I₁ hLen
        (hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree)
    have hG_eval : unifEvalGoal I₁ G_R = .or G₀ G₁ :=
      unifEvalGoal_eq_of_hGoal I₁ (hGoal_congr_lt hGoal (fun n hn ↦ hNom n (Or.inr hn)) hAgree)
    refine ⟨k₁, I₁, LBUDeriv.cast rfl hSpec.1.symm (.orR1 R'), hk₀₁, hAgree, ?_, ?_, ?_⟩
    · simpa [LBUDeriv.satisfies_cast] using hSat
    · rw [LBUDeriv.evalTree_cast]
      rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_orR1,
        LBDeriv.IsOneShotAux.erase_orR1, LBDeriv.toTree_orR1]
      rw [LPTree.map_node, List.map_cons, List.map_nil]
      change LPTree.node .orR1 (unifEvalQuery I₁ (P_R, .or G₀_R G₁_R)) [R'.evalTree I₁] = _
      rw [hTree, ← hSpec.1, unifEvalQuery_mk]
      exact congrArg (fun q ↦ LPTree.node .orR1 q [d.erase.toTree]) (Prod.ext hP_eval hG_eval)
    · rw [lbuDeriv_nomsLt_cast]; simp only [LBUDeriv.NomsLt]; rw [← hSpec.1]
      exact ⟨hNom₁', hNoms⟩
  | P, _, _, .ax (A := A) (b := b) hmem, k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    have hIdx := List.mem_iff_getElem.mp hmem
    let i := Classical.choose hIdx
    have hi : i < P.length := Classical.choose (Classical.choose_spec hIdx)
    have hPi : P[i] = (.atom A, b) := Classical.choose_spec (Classical.choose_spec hIdx)
    have hReli := hRel i hi
    dsimp only at hReli; rw [hPi] at hReli
    have hcm := clauseMatch_atom hReli
    let A_R := Classical.choose hcm
    have hAc := Classical.choose_spec hcm
    have hgm := goalMatch_atom hGoal
    let B_R := Classical.choose hgm
    have hBg := Classical.choose_spec hgm
    have hP_eval : unifEvalProg I₀ P_R = P.map Prod.fst := unifEvalProg_eq_of_hRel I₀ hLen hRel
    have hG_eval : unifEvalGoal I₀ G_R = .atom A := unifEvalGoal_eq_of_hGoal I₀ hGoal
    refine ⟨k₀, I₀, LBUDeriv.cast rfl hBg.1.symm .ax, le_rfl, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
    · rw [LBUDeriv.satisfies_cast, LBUDeriv.satisfies_ax, axConstraint_iff]
      refine ⟨A_R, hAc.1 ▸ List.getElem_mem (hLen ▸ hi), ?_⟩
      exact (atomUnifyEq_iff_unifEvalAtom_eq _ _ _).mpr (hAc.2.trans hBg.2.symm)
    · rw [LBUDeriv.evalTree_cast]
      rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_ax,
        LBDeriv.IsOneShotAux.erase_ax, LBDeriv.toTree_ax]
      rw [LPTree.map_node, List.map_nil, ← hBg.1, unifEvalQuery_mk]
      exact congrArg (fun q ↦ LPTree.node .ax q []) (Prod.ext hP_eval hG_eval)
    · rw [lbuDeriv_nomsLt_cast]; simp only [LBUDeriv.NomsLt]; rw [← hBg.1]; exact hNom
  | P, _, _, .impL (G := G_c) (A := A) (b := b) hmem d,
      k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    have hIdx := List.mem_iff_getElem.mp hmem
    let i := Classical.choose hIdx
    have hi : i < P.length := Classical.choose (Classical.choose_spec hIdx)
    have hPi : P[i] = (.imp G_c A, b) := Classical.choose_spec (Classical.choose_spec hIdx)
    have hReli := hRel i hi
    dsimp only at hReli; rw [hPi] at hReli
    have hcm := clauseMatch_imp hReli
    let G_R_c := Classical.choose hcm
    let A_R_c := Classical.choose (Classical.choose_spec hcm)
    have hSpecC := Classical.choose_spec (Classical.choose_spec hcm)
    have hgm := goalMatch_atom hGoal
    let B_R := Classical.choose hgm
    have hBg := Classical.choose_spec hgm
    have hNomC : ∀ n ∈ queryNominals (P_R, G_R_c), n.1 < k₀ := by
      intro n hn; apply hNom
      rcases hn with h | h
      · exact Or.inl h
      · exact Or.inl (mem_progNominals_iff.mpr ⟨_, List.getElem_mem (hLen ▸ hi),
          hSpecC.1 ▸ Or.inl h⟩)
    have res := oneShot_to_lbuDeriv d k₀ I₀ P_R G_R_c hLen hRel hSpecC.2.1 hNomC
    rcases res with ⟨k₁, I₁, R', hk₀₁, hAgree, hSat, hTree, hNoms⟩
    have hNom₁ : ∀ n ∈ queryNominals (P_R, G_R), n.1 < k₁ :=
      fun n hn ↦ lt_of_lt_of_le (hNom n hn) hk₀₁
    have hA_eq : unifEvalAtom I₁ A_R_c = unifEvalAtom I₀ A_R_c := unifEvalAtom_congr fun n hn ↦
      hAgree n (hNom n (Or.inl (mem_progNominals_iff.mpr ⟨_, List.getElem_mem (hLen ▸ hi),
        hSpecC.1 ▸ Or.inr hn⟩)))
    have hB_eq : unifEvalAtom I₁ B_R = unifEvalAtom I₀ B_R := unifEvalAtom_congr fun n hn ↦
      hAgree n (hNom n (Or.inr (hBg.1 ▸ hn)))
    have hP_eval : unifEvalProg I₁ P_R = P.map Prod.fst :=
      unifEvalProg_eq_of_hRel I₁ hLen
        (hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree)
    have hG_eval : unifEvalGoal I₁ G_R = .atom A :=
      unifEvalGoal_eq_of_hGoal I₁ (hGoal_congr_lt hGoal (fun n hn ↦ hNom n (Or.inr hn)) hAgree)
    have hMemR : DefClause.imp G_R_c A_R_c ∈ P_R := hSpecC.1 ▸ List.getElem_mem (hLen ▸ hi)
    refine ⟨k₁, I₁, LBUDeriv.cast rfl hBg.1.symm (.impL hMemR R'), hk₀₁, hAgree, ?_, ?_, ?_⟩
    · rw [LBUDeriv.satisfies_cast]
      refine ⟨hSat, (atomUnifyEq_iff_unifEvalAtom_eq _ _ _).mpr ?_⟩
      exact hA_eq.trans (hSpecC.2.2.trans (hBg.2.symm.trans hB_eq.symm))
    · rw [LBUDeriv.evalTree_cast]
      rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_impL,
        LBDeriv.IsOneShotAux.erase_impL, LBDeriv.toTree_impL]
      rw [LPTree.map_node, List.map_cons, List.map_nil]
      change LPTree.node .impL (unifEvalQuery I₁ (P_R, .atom B_R)) [R'.evalTree I₁] = _
      rw [hTree, ← hBg.1, unifEvalQuery_mk]
      exact congrArg (fun q ↦ LPTree.node .impL q [d.erase.toTree]) (Prod.ext hP_eval hG_eval)
    · rw [lbuDeriv_nomsLt_cast]; simp only [LBUDeriv.NomsLt]; rw [← hBg.1]
      exact ⟨hNom₁, hNoms⟩
  | P, _, _, .andL (D₀ := D₀) (D₁ := D₁) (A := A) (b := b) hmem d,
      k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    have hIdx := List.mem_iff_getElem.mp hmem
    let i := Classical.choose hIdx
    have hi : i < P.length := Classical.choose (Classical.choose_spec hIdx)
    have hPi : P[i] = (.and D₀ D₁, b) := Classical.choose_spec (Classical.choose_spec hIdx)
    have hReli := hRel i hi
    dsimp only at hReli; rw [hPi] at hReli
    have hcm := clauseMatch_and hReli
    let D₀_R := Classical.choose hcm
    let D₁_R := Classical.choose (Classical.choose_spec hcm)
    have hSpecC := Classical.choose_spec (Classical.choose_spec hcm)
    have hgm := goalMatch_atom hGoal
    let B_R := Classical.choose hgm
    have hBg := Classical.choose_spec hgm
    have hRel' : ∀ j (hj : j < ((D₀, b) :: (D₁, b) :: P).length),
        let p := ((D₀, b) :: (D₁, b) :: P)[j]
        let pr := (D₀_R :: D₁_R :: P_R)[j]'(by
          simp only [List.length_cons, hLen] at hj ⊢; exact hj)
        if p.2 then pr = p.1.relabel Sum.inl else unifEvalClause I₀ pr = p.1 := by
      intro j hj
      cases j with
      | zero => exact hSpecC.2.1
      | succ j' => cases j' with
        | zero => exact hSpecC.2.2
        | succ j'' => exact hRel j'' (Nat.succ_lt_succ_iff.mp (Nat.succ_lt_succ_iff.mp hj))
    have hNom' : ∀ n ∈ queryNominals (D₀_R :: D₁_R :: P_R, .atom B_R), n.1 < k₀ := by
      intro n hn; apply hNom
      rcases hn with (h | h | h) | h
      · exact Or.inl (mem_progNominals_iff.mpr ⟨_, List.getElem_mem (hLen ▸ hi),
          hSpecC.1 ▸ Or.inl h⟩)
      · exact Or.inl (mem_progNominals_iff.mpr ⟨_, List.getElem_mem (hLen ▸ hi),
          hSpecC.1 ▸ Or.inr h⟩)
      · exact Or.inl h
      · exact Or.inr (hBg.1 ▸ h)
    have res := oneShot_to_lbuDeriv d k₀ I₀ (D₀_R :: D₁_R :: P_R) (.atom B_R)
      (by simp [hLen]) hRel' (hBg.1 ▸ hGoal) hNom'
    rcases res with ⟨k₁, I₁, R', hk₀₁, hAgree, hSat, hTree, hNoms⟩
    have hNom₁ : ∀ n ∈ queryNominals (P_R, G_R), n.1 < k₁ :=
      fun n hn ↦ lt_of_lt_of_le (hNom n hn) hk₀₁
    have hP_eval : unifEvalProg I₁ P_R = P.map Prod.fst :=
      unifEvalProg_eq_of_hRel I₁ hLen
        (hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree)
    have hG_eval : unifEvalGoal I₁ G_R = .atom A :=
      unifEvalGoal_eq_of_hGoal I₁ (hGoal_congr_lt hGoal (fun n hn ↦ hNom n (Or.inr hn)) hAgree)
    have hMemR : DefClause.and D₀_R D₁_R ∈ P_R := hSpecC.1 ▸ List.getElem_mem (hLen ▸ hi)
    refine ⟨k₁, I₁, LBUDeriv.cast rfl hBg.1.symm (.andL hMemR R'), hk₀₁, hAgree, ?_, ?_, ?_⟩
    · simpa [LBUDeriv.satisfies_cast] using hSat
    · rw [LBUDeriv.evalTree_cast]
      rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_andL,
        LBDeriv.IsOneShotAux.erase_andL, LBDeriv.toTree_andL]
      rw [LPTree.map_node, List.map_cons, List.map_nil]
      change LPTree.node .andL (unifEvalQuery I₁ (P_R, .atom B_R)) [R'.evalTree I₁] = _
      rw [hTree, ← hBg.1, unifEvalQuery_mk]
      exact congrArg (fun q ↦ LPTree.node .andL q [d.erase.toTree]) (Prod.ext hP_eval hG_eval)
    · rw [lbuDeriv_nomsLt_cast]; simp only [LBUDeriv.NomsLt]
      exact ⟨fun n hn ↦ hNom₁ n (hBg.1 ▸ hn), hNoms⟩
  | P, _, _, .allL (D := D) (A := A) θ hmem d, k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    have hIdx := List.mem_iff_getElem.mp hmem
    let i := Classical.choose hIdx
    have hi : i < P.length := Classical.choose (Classical.choose_spec hIdx)
    have hPi : P[i] = (D, true) := Classical.choose_spec (Classical.choose_spec hIdx)
    have hReli := hRel i hi
    dsimp only at hReli; rw [hPi] at hReli
    simp only [↓reduceIte] at hReli
    have hgm := goalMatch_atom hGoal
    let B_R := Classical.choose hgm
    have hBg := Classical.choose_spec hgm
    let ρ : V → ℕ × V := fun v ↦ (k₀, v)
    let I₁ : ℕ × V → L.Term V := fun n ↦ if n.1 = k₀ then θ n.2 else I₀ n
    have hFresh : FreshNominalFor
        (clauseObjVars (D.relabel (Sum.inl : V → V ⊕ (ℕ × V))))
        (queryNominals (P_R, .atom B_R)) ρ := by
      refine ⟨fun a _ b _ h ↦ (Prod.ext_iff.mp h).2, fun v _ hv ↦ ?_⟩
      have hlt := hNom _ (hBg.1 ▸ hv)
      simp [ρ] at hlt
    have hAgree₀₁ : ∀ n, n.1 < k₀ → I₁ n = I₀ n := fun n hn ↦ by simp [I₁, Nat.ne_of_lt hn]
    have hRelBase := hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree₀₁
    have hRel' : ∀ j (hj : j < ((D.subst θ, false) :: P).length),
        let p := ((D.subst θ, false) :: P)[j]
        let pr := ((D.relabel (Sum.inl : V → V ⊕ (ℕ × V))).subst
          (nominalSubst ρ) :: P_R)[j]'(by
          simp only [List.length_cons, hLen] at hj ⊢; exact hj)
        if p.2 then pr = p.1.relabel Sum.inl else unifEvalClause I₁ pr = p.1 := by
      intro j hj
      cases j with
      | zero => exact unifEvalClause_relabel_nom k₀ θ I₁ (fun v ↦ by simp [I₁]) D
      | succ j' => exact hRelBase j' (Nat.succ_lt_succ_iff.mp hj)
    have hGoal' := hGoal_congr_lt hGoal (fun n hn ↦ hNom n (Or.inr hn)) hAgree₀₁
    have hNom' :
        ∀ n ∈ queryNominals
          ((D.relabel (Sum.inl : V → V ⊕ (ℕ × V))).subst (nominalSubst ρ) :: P_R, .atom B_R),
          n.1 < k₀ + 1 := by
      intro n hn
      rcases hn with (h | h) | h
      · rcases clauseNominals_nomSubst ρ (D.relabel (Sum.inl : V → V ⊕ (ℕ × V))) h with
            h' | ⟨v, _, rfl⟩
        · exact False.elim (clauseNominals_relabel_inl D n h')
        · simp [ρ]
      · exact Nat.lt_succ_of_lt (hNom n (Or.inl h))
      · exact Nat.lt_succ_of_lt (hNom n (Or.inr (hBg.1 ▸ h)))
    have res := oneShot_to_lbuDeriv d (k₀ + 1) I₁
      ((D.relabel (Sum.inl : V → V ⊕ (ℕ × V))).subst (nominalSubst ρ) :: P_R) (.atom B_R)
      (by simp [hLen]) hRel' (hBg.1 ▸ hGoal') hNom'
    rcases res with ⟨k₂, I₂, R', hk₁₂, hAgree₁₂, hSat, hTree, hNoms⟩
    have hk₀₂ : k₀ ≤ k₂ := Nat.le_trans (Nat.le_succ k₀) hk₁₂
    have hAgree₀₂ : ∀ n, n.1 < k₀ → I₂ n = I₀ n :=
      fun n hn ↦ (hAgree₁₂ n (Nat.lt_succ_of_lt hn)).trans (hAgree₀₁ n hn)
    have hNom₂ : ∀ n ∈ queryNominals (P_R, G_R), n.1 < k₂ :=
      fun n hn ↦ lt_of_lt_of_le (hNom n hn) hk₀₂
    have hP_eval : unifEvalProg I₂ P_R = P.map Prod.fst :=
      unifEvalProg_eq_of_hRel I₂ hLen
        (hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree₀₂)
    have hG_eval : unifEvalGoal I₂ G_R = .atom A :=
      unifEvalGoal_eq_of_hGoal I₂ (hGoal_congr_lt hGoal (fun n hn ↦ hNom n (Or.inr hn)) hAgree₀₂)
    have hMemR : D.relabel (Sum.inl : V → V ⊕ (ℕ × V)) ∈ P_R :=
      hReli ▸ List.getElem_mem (hLen ▸ hi)
    refine ⟨k₂, I₂, LBUDeriv.cast rfl hBg.1.symm (.allL ρ hMemR hFresh R'), hk₀₂, hAgree₀₂,
      ?_, ?_, ?_⟩
    · simpa [LBUDeriv.satisfies_cast] using hSat
    · rw [LBUDeriv.evalTree_cast]
      rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_allL,
        LBDeriv.IsOneShotAux.erase_allL, LBDeriv.toTree_allL]
      rw [LPTree.map_node, List.map_cons, List.map_nil]
      change LPTree.node .allL (unifEvalQuery I₂ (P_R, .atom B_R)) [R'.evalTree I₂] = _
      rw [hTree, ← hBg.1, unifEvalQuery_mk]
      exact congrArg (fun q ↦ LPTree.node .allL q [d.erase.toTree]) (Prod.ext hP_eval hG_eval)
    · rw [lbuDeriv_nomsLt_cast]; simp only [LBUDeriv.NomsLt]
      exact ⟨fun n hn ↦ hNom₂ n (hBg.1 ▸ hn), hNoms⟩
  | P, _, _, .exR (G := G) θ d, k₀, I₀, P_R, G_R, hLen, hRel, hGoal, hNom => by
    simp only [↓reduceIte] at hGoal
    let ρ : V → ℕ × V := fun v ↦ (k₀, v)
    let I₁ : ℕ × V → L.Term V := fun n ↦ if n.1 = k₀ then θ n.2 else I₀ n
    have hFresh : FreshNominalFor (goalObjVars G_R) (queryNominals (P_R, G_R)) ρ := by
      refine ⟨fun a _ b _ h ↦ (Prod.ext_iff.mp h).2, fun v _ hv ↦ ?_⟩
      have hlt := hNom _ hv
      simp [ρ] at hlt
    have hAgree₀₁ : ∀ n, n.1 < k₀ → I₁ n = I₀ n := fun n hn ↦ by simp [I₁, Nat.ne_of_lt hn]
    have hRel' := hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree₀₁
    have hGoal' : unifEvalGoal I₁ (G_R.subst (nominalSubst ρ)) = G.subst θ := by
      rw [hGoal]; exact unifEvalGoal_relabel_nom k₀ θ I₁ (fun v ↦ by simp [I₁]) G
    have hNom' : ∀ n ∈ queryNominals (P_R, G_R.subst (nominalSubst ρ)), n.1 < k₀ + 1 := by
      intro n hn
      rcases hn with h | h
      · exact Nat.lt_succ_of_lt (hNom n (Or.inl h))
      · rcases goalNominals_nomSubst ρ G_R h with h' | ⟨v, _, rfl⟩
        · exact Nat.lt_succ_of_lt (hNom n (Or.inr h'))
        · simp [ρ]
    have res := oneShot_to_lbuDeriv d (k₀ + 1) I₁ P_R (G_R.subst (nominalSubst ρ))
      hLen hRel' hGoal' hNom'
    rcases res with ⟨k₂, I₂, R', hk₁₂, hAgree₁₂, hSat, hTree, hNoms⟩
    have hk₀₂ : k₀ ≤ k₂ := Nat.le_trans (Nat.le_succ k₀) hk₁₂
    have hAgree₀₂ : ∀ n, n.1 < k₀ → I₂ n = I₀ n :=
      fun n hn ↦ (hAgree₁₂ n (Nat.lt_succ_of_lt hn)).trans (hAgree₀₁ n hn)
    have hNom₂ : ∀ n ∈ queryNominals (P_R, G_R), n.1 < k₂ :=
      fun n hn ↦ lt_of_lt_of_le (hNom n hn) hk₀₂
    have hP_eval : unifEvalProg I₂ P_R = P.map Prod.fst :=
      unifEvalProg_eq_of_hRel I₂ hLen
        (hRel_congr_lt hLen hRel (fun n hn ↦ hNom n (Or.inl hn)) hAgree₀₂)
    have hG_eval : unifEvalGoal I₂ G_R = G := by
      rw [hGoal]; exact unifEvalGoal_relabel_inl I₂ G
    refine ⟨k₂, I₂, .exR ρ hFresh R', hk₀₂, hAgree₀₂, hSat, ?_, hNom₂, hNoms⟩
    rw [LBUDeriv.evalTree_def, LBUDeriv.toTree_exR,
      LBDeriv.IsOneShotAux.erase_exR, LBDeriv.toTree_exR]
    rw [LPTree.map_node, List.map_cons, List.map_nil]
    change LPTree.node .exR (unifEvalQuery I₂ (P_R, G_R)) [R'.evalTree I₂] = _
    rw [hTree, unifEvalQuery_mk]
    exact congrArg (fun q ↦ LPTree.node .exR q [d.erase.toTree]) (Prod.ext hP_eval hG_eval)

/-- Genuine fresh-nominal adequacy of `LB ⊕ U` with respect to `LB`: for every one-shot `LB`
derivation `D`, there is a fresh-nominal `LB ⊕ U` reduction starting from the lifted BLP query
whose `σ_I`-evaluation reproduces `D.toTree` identically. -/
theorem LBUDeriv.adequate {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P₀ : LPProgram L V} {G₀ : GoalFormula L V} (D : LBDeriv P₀ G₀) (hOne : D.IsOneShot) :
    ∃ (R : LBUDeriv (LPProgram.relabel (Sum.inl : V → V ⊕ (ℕ × V)) P₀) (G₀.relabel Sum.inl))
      (I : ℕ × V → L.Term V), R.Satisfies I ∧ R.evalTree I = D.toTree := by
  rcases hOne with ⟨d, rfl⟩
  have res := oneShot_to_lbuDeriv d 0 (fun n ↦ .var n.2)
    (LPProgram.relabel Sum.inl P₀) (G₀.relabel Sum.inl)
    (by simp [LPProgram.relabel_def, LPProgram.subst_def])
    (fun i hi ↦ by simp [LPProgram.relabel_def, LPProgram.subst_def, DefClause.relabel_def])
    rfl
    (fun n hn ↦ False.elim (hn.elim progNominals_relabel_inl (goalNominals_relabel_inl G₀ n)))
  rcases res with ⟨_, I₁, R, _, _, hSat, hTree, _⟩
  exact ⟨R, I₁, hSat, by simpa [LBDeriv.toTree_cast] using hTree⟩

/-- Completeness of `LB ⊕ U` for one-shot `LB` derivations: every one-shot `LB` derivation
admits a coherent fresh-nominal `LB ⊕ U` reduction evaluating to a valid `LB` proof tree. -/
theorem LBUDeriv.complete_of_isOneShot {L : FirstOrder.Language.{u, v}} {V : Type w}
    {P₀ : LPProgram L V} {G₀ : GoalFormula L V} (D : LBDeriv P₀ G₀) (hOne : D.IsOneShot) :
    ∃ (R : LBUDeriv (LPProgram.relabel (Sum.inl : V → V ⊕ (ℕ × V)) P₀) (G₀.relabel Sum.inl))
      (I : ℕ × V → L.Term V), R.Satisfies I ∧ IsLBProof (R.evalTree I) := by
  rcases LBUDeriv.adequate D hOne with ⟨R, I, hSat, hTree⟩
  exact ⟨R, I, hSat, hTree ▸ D.isLBProof⟩


end Papers.arxiv_2301_02125
