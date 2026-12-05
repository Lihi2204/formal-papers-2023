module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Hetzl, Jannik Vierling,
   "Quantifier-free induction for lists", arXiv:2305.08682, https://arxiv.org/abs/2305.08682,
   DOI: https://doi.org/10.1007/s00153-024-00923-8. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08682.NonstandardSequences
public import Papers.arxiv_2305_08682.Theories

/-!
# Non-Standard Model $M_1^m$ and Big-Step Open Induction Independence (`arXiv:2305.08682`)

Formalizes the non-standard structure $M_1^m$ over the canonical non-standard $\omega$-sequences
$\mathcal{N}$ from `NonstandardSequences`, term-variable and equation stabilization lemmas,
satisfaction of base list axioms and quantifier-free $j$-step induction for $1 \le j < m$,
counterexample to $m$-step induction on the unary predicate $A$, the main independence proposition
of Section 3, its one-step $m = 2$ corollary, and the Section 3 $\forall_1$-clause conjecture from
Stefan Hetzl and Jannik Vierling, *Quantifier-free induction for lists* (`arXiv:2305.08682`,
Section 3).

## Main declarations

- **Non-standard structure $M_1^m$** (`Papers.arxiv_2305_08682`): `modelOneStepSet`,
  `modelOneStepCarrier`, `instNonemptyModelOneStepSet`, `instNonemptyModelOneStep`,
  `modelOneStepFunMap`, `modelOneStepRelMap`, `instMSStructureModelOneStep`,
  `listNilVal_modelOneStep`, `listConsVal_modelOneStep`, `consMultVal_modelOneStep`,
  `predASet_modelOneStep`.
- **Semantic & stabilization lemmas**: `modelOneStepCarrier_models_theoryListBase`, `termUsesZero`,
  `realize_eq_of_not_termUsesZero`, `exists_const_of_not_termUsesZero`,
  `exists_ofList_append_of_termUsesZero`, `predA_realize_tailSeq_eventually`,
  `exists_counterexample_predA_eventually_const`, `equations_stabilize_modelOneStep`.
- **Independence theorems & Section 3 conjecture**:
  `modelOneStepCarrier_models_bigStepInductionSchema`, `not_models_bigStepPredASentence`,
  `not_hilbertProves_bigStepPredASentence`, `not_hilbertProves_oneStep_twoStepPredA`,
  `bigStepClauseConjecture`.

## Source correspondence (`paper.tex`, `arXiv:2305.08682`)

- `\label{def:two_step:non_standard_model}`: `modelOneStepSet`, `modelOneStepCarrier`,
  `instNonemptyModelOneStep`, `instMSStructureModelOneStep`.
- `\label{lem:two_step:structure_satisfies_base_theory}`:
  `modelOneStepCarrier_models_theoryListBase`.
- `\label{lem:A_atoms_eventually_true_on_even_main_suffixes}`: `termUsesZero`,
  `predA_realize_tailSeq_eventually`, `exists_counterexample_predA_eventually_const`.
- `\label{lem:list_equations_stabilize}`: `equations_stabilize_modelOneStep`.
- `\label{lem:two_step:structure_satisfies_open_induction}`:
  `modelOneStepCarrier_models_bigStepInductionSchema`.
- `\label{lem:two_step_induction_counterexample}`: `not_models_bigStepPredASentence`.
- `\label{pro:two_step:main_claim}` & one-step corollary: `not_hilbertProves_bigStepPredASentence`,
  `not_hilbertProves_oneStep_twoStepPredA`.
- Section 3 open conjecture: `bigStepClauseConjecture`.

## Formalization Notes

- Statement discrepancy in `\label{lem:A_atoms_eventually_true_on_even_main_suffixes}`: for
  `m ≥ 2`, the conclusion fails for constant terms such as `t(X) = N_0`, witnessed for `m = 2` by
  `exists_counterexample_predA_eventually_const` (since `t(N_k) = N_0` independently of `X` and
  `N_0` never satisfies `A` in `M_1^m`, as `w_{N_0} = ε` and `m ∣ 0`). The formalization restores
  the intended non-constant variable hypothesis `termUsesZero t` (`X ∈ Var(t)`) in
  `predA_realize_tailSeq_eventually`, and handles constant atoms `A(t)` by constancy inside the
  proof of `\label{lem:two_step:structure_satisfies_open_induction}`.
- Formalization note on `\label{lem:two_step:structure_satisfies_open_induction}`: the informal
  proof takes `m ∣ (K'' - 1)` when establishing `¬ (m ∣ (K'' + i))` for `0 ≤ i < j`; aligning the
  residue to `K'' ≡ j [MOD m]` ensures `¬ (m ∣ (K'' - i))` for every `0 ≤ i < j` as required.
- Note on `\label{lem:two_step:structure_satisfies_base_theory}`, and
  `\label{lem:two_step_induction_counterexample}`:
  the conclusions hold unconditionally for every `m : ℕ`
  (`modelOneStepCarrier_models_theoryListBase`, `equations_stabilize_modelOneStep`,
  `not_models_bigStepPredASentence`), generalizing the $m \ge 1$ and $m \ge 2$ hypotheses of the
  informal text; likewise `predA_realize_tailSeq_eventually` holds for every `m : ℕ` when
  `termUsesZero t` holds.
-/

@[expose] public section

universe u v w₁

namespace Papers.arxiv_2305_08682

open FirstOrder MSLanguage
open scoped FirstOrder.MSLanguage

/-! ### 1. The Non-Standard Model $M_1^m$ -/

section ModelOneStep

/-- Domain of the list sort in $M_1^m$: finite lists of natural numbers together with
`NonstandardN`. -/
def modelOneStepSet : Set (Ordinal.Seq.{0, 0} ℕ) :=
  { s | (∃ w : List ℕ, s = Ordinal.Seq.ofList w) ∨ s ∈ NonstandardN }

@[simp, grind =]
lemma mem_modelOneStepSet_iff {s : Ordinal.Seq.{0, 0} ℕ} :
    s ∈ modelOneStepSet ↔ (∃ w : List ℕ, s = Ordinal.Seq.ofList w) ∨ s ∈ NonstandardN :=
  Iff.rfl

/-- Every finite list embedding `Ordinal.Seq.ofList w` lies in `modelOneStepSet`. -/
theorem ofList_mem_modelOneStepSet (w : List ℕ) : Ordinal.Seq.ofList w ∈ modelOneStepSet :=
  Or.inl ⟨w, rfl⟩

/-- Every `tailSeq k` lies in `modelOneStepSet`. -/
theorem tailSeq_mem_modelOneStepSet (k : ℕ) : tailSeq k ∈ modelOneStepSet :=
  Or.inr (tailSeq_mem_NonstandardN k)

/-- `modelOneStepSet` is closed under `Ordinal.Seq.cons`. -/
theorem cons_mem_modelOneStepSet (a : ℕ) {s : Ordinal.Seq.{0, 0} ℕ} (hs : s ∈ modelOneStepSet) :
    Ordinal.Seq.cons a s ∈ modelOneStepSet := by
  rcases hs with ⟨w, rfl⟩ | hs
  · exact Or.inl ⟨a :: w, by simp⟩
  · exact Or.inr (cons_mem_NonstandardN a hs)

/-- `modelOneStepSet` is closed under prepending any finite list `Ordinal.Seq.ofList w`. -/
theorem ofList_append_mem_modelOneStepSet (w : List ℕ) {s : Ordinal.Seq.{0, 0} ℕ}
    (hs : s ∈ modelOneStepSet) : (Ordinal.Seq.ofList w).append s ∈ modelOneStepSet := by
  rcases hs with ⟨v, rfl⟩ | hs
  · exact Or.inl ⟨w ++ v, by simp⟩
  · exact Or.inr (ofList_append_mem_NonstandardN w hs)

/-- `modelOneStepSet` is closed under predecessors (`cons` inversion). -/
theorem mem_modelOneStepSet_of_cons {a : ℕ} {s : Ordinal.Seq.{0, 0} ℕ}
    (h : Ordinal.Seq.cons a s ∈ modelOneStepSet) : s ∈ modelOneStepSet := by
  rcases h with ⟨v, hv⟩ | hs
  · cases v with
    | nil =>
      rw [Ordinal.Seq.ofList_nil] at hv
      exact absurd hv (Ordinal.Seq.cons_ne_empty a s)
    | cons b v' =>
      rw [Ordinal.Seq.ofList_cons] at hv
      exact Or.inl ⟨v', (Ordinal.Seq.cons_inj.mp hv).2⟩
  · exact Or.inr (mem_NonstandardN_of_cons hs)

/-- `modelOneStepSet` is closed under stripping a finite prefix `Ordinal.Seq.ofList w`. -/
theorem mem_modelOneStepSet_of_ofList_append (w : List ℕ) {s : Ordinal.Seq.{0, 0} ℕ}
    (h : (Ordinal.Seq.ofList w).append s ∈ modelOneStepSet) : s ∈ modelOneStepSet := by
  induction w with
  | nil => simpa using h
  | cons a w ih =>
    rw [Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append] at h
    exact ih (mem_modelOneStepSet_of_cons h)

/-- Sort-indexed carrier of the non-standard structure $M_1^m$: `ULift.{1} ℕ` on `.elem` and
`modelOneStepSet` on `.list`. -/
abbrev modelOneStepCarrier (_m : ℕ) : ListSort → Type 1
  | .elem => ULift.{1} ℕ
  | .list => modelOneStepSet

/-- `modelOneStepSet` is nonempty (witnessed by the empty sequence). -/
instance instNonemptyModelOneStepSet : Nonempty modelOneStepSet :=
  ⟨⟨Ordinal.Seq.empty, Ordinal.Seq.ofList_nil ▸ ofList_mem_modelOneStepSet []⟩⟩

/-- Every sort carrier of `modelOneStepCarrier m` is nonempty. -/
instance instNonemptyModelOneStep (m : ℕ) (s : ListSort) : Nonempty (modelOneStepCarrier m s) :=
  match s with
  | .elem => ⟨ULift.up 0⟩
  | .list => instNonemptyModelOneStepSet

/-- Function symbol interpretation on `modelOneStepCarrier m`. -/
noncomputable def modelOneStepFunMap (m : ℕ) : ∀ {n : ℕ} {σ : Fin n → ListSort} {s : ListSort},
    ListBaseFunc n σ s → (∀ i, modelOneStepCarrier m (σ i)) → modelOneStepCarrier m s
  | _, _, _, .nil, _ => ⟨Ordinal.Seq.empty, Ordinal.Seq.ofList_nil ▸ ofList_mem_modelOneStepSet []⟩
  | _, _, _, .cons, x =>
      ⟨Ordinal.Seq.cons (x 0).down (x 1).1, cons_mem_modelOneStepSet (x 0).down (x 1).2⟩

/-- Relation symbol interpretation on `modelOneStepCarrier m`: `A` holds on standard lists and on
non-standard `s ∈ NonstandardN` having either `mainPrefix s ≠ []` or `¬ (m ∣ mainIndex s)`. -/
def modelOneStepRelMap (m : ℕ) : ∀ {n : ℕ} {σ : Fin n → ListSort},
    ListPredRel n σ → Set (∀ i, modelOneStepCarrier m (σ i))
  | _, _, .predA =>
      { x | (∃ w : List ℕ, (x 0).1 = Ordinal.Seq.ofList w) ∨
        ((x 0).1 ∈ NonstandardN ∧ (mainPrefix (x 0).1 ≠ [] ∨ ¬ (m ∣ mainIndex (x 0).1))) }

/-- Canonical `listPredLang`-structure on `modelOneStepCarrier m` ($M_1^m$). -/
noncomputable instance instMSStructureModelOneStep (m : ℕ) :
    listPredLang.MSStructure (modelOneStepCarrier m) where
  funMap := modelOneStepFunMap m
  relMap := modelOneStepRelMap m

@[simp]
lemma listNilVal_modelOneStep (m : ℕ) :
    listNilVal lhomBasePred (modelOneStepCarrier m) =
      ⟨Ordinal.Seq.empty, Ordinal.Seq.ofList_nil ▸ ofList_mem_modelOneStepSet []⟩ := rfl

@[simp]
lemma listConsVal_modelOneStep (m : ℕ) (a : ULift.{1} ℕ) (l : modelOneStepSet) :
    listConsVal lhomBasePred (modelOneStepCarrier m) a l =
      ⟨Ordinal.Seq.cons a.down l.1, cons_mem_modelOneStepSet a.down l.2⟩ := rfl

@[simp]
lemma consMultVal_modelOneStep (m : ℕ) :
    ∀ {k : ℕ} (as : Fin k → ULift.{1} ℕ) (l : modelOneStepSet),
      consMultVal (listConsVal lhomBasePred (modelOneStepCarrier m)) as l =
        ⟨(Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1,
          ofList_append_mem_modelOneStepSet _ l.2⟩
  | 0, _, l => Subtype.ext (by simp)
  | _ + 1, as, l => by
    rw [consMultVal_cons, consMultVal_modelOneStep m (Fin.tail as) l, listConsVal_modelOneStep]
    apply Subtype.ext
    change Ordinal.Seq.cons (as 0).down
      ((Ordinal.Seq.ofList (List.ofFn fun i ↦ (Fin.tail as i).down)).append l.1) =
      (Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1
    rw [List.ofFn_succ, Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append]
    rfl

@[simp]
lemma predASet_modelOneStep (m : ℕ) :
    predASet (modelOneStepCarrier m) =
      { l : modelOneStepSet | (∃ w : List ℕ, l.1 = Ordinal.Seq.ofList w) ∨
        (l.1 ∈ NonstandardN ∧ (mainPrefix l.1 ≠ [] ∨ ¬ (m ∣ mainIndex l.1))) } := rfl

end ModelOneStep

/-! ### 2. Base Theory, Term-Variable Analysis, and Stabilization Lemmas -/

section HelperLemmas

private noncomputable abbrev wcStr (m : ℕ) :
    (listPredLang[[fun r ↦ modelOneStepCarrier m r]]).MSStructure (modelOneStepCarrier m) :=
  MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x)

private abbrev wcEnv (m : ℕ) (l : modelOneStepCarrier m .list) :
    ∀ r, Empty ⊕ BVar [.list] r → modelOneStepCarrier m r :=
  fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list [] l BVar.elimNil r)

/-- $M_1^m$ models `lhomBasePred.onTheory theoryListBase` for every `m : ℕ`. -/
theorem modelOneStepCarrier_models_theoryListBase (m : ℕ) :
    modelOneStepCarrier m ⊨ lhomBasePred.onTheory theoryListBase := by
  let _ := lhomBasePred.reduct (modelOneStepCarrier m)
  have _ : lhomBasePred.IsExpansionOn (modelOneStepCarrier m) :=
    lhomBasePred.isExpansionOn_reduct (modelOneStepCarrier m)
  rw [LHom.models_onTheory, models_theoryListBase_iff]
  have hnil : listNilVal (LHom.id listBaseLang) (modelOneStepCarrier m) =
      listNilVal lhomBasePred (modelOneStepCarrier m) :=
    (listNilVal_comp lhomBasePred (LHom.id listBaseLang) (modelOneStepCarrier m)).symm
  have hcons : listConsVal (LHom.id listBaseLang) (modelOneStepCarrier m) =
      listConsVal lhomBasePred (modelOneStepCarrier m) :=
    (listConsVal_comp lhomBasePred (LHom.id listBaseLang) (modelOneStepCarrier m)).symm
  rw [hnil, hcons]
  refine ⟨fun a l h ↦ ?_, fun a₁ a₂ l₁ l₂ h ↦ ?_⟩
  · have h1 := congrArg Subtype.val h
    simp only [listNilVal_modelOneStep, listConsVal_modelOneStep] at h1
    exact (Ordinal.Seq.cons_ne_empty a.down l.1) h1.symm
  · have h1 := congrArg Subtype.val h
    simp only [listConsVal_modelOneStep] at h1
    obtain ⟨ha, hl⟩ := Ordinal.Seq.cons_inj.mp h1
    exact ⟨ULift.ext ha, Subtype.ext hl⟩

/-- Checks whether the single bound variable `BVar.zero : BVar [.list] .list` occurs in a term
`t : L.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) s`. -/
def termUsesZero {L : MSLanguage.{u, v, 0} ListSort} {α : ListSort → Type*} :
    ∀ {s : ListSort}, L.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) s → Prop
  | _, .var (.inl _) => False
  | _, .var (.inr .zero) => True
  | _, .var (.inr (.succ u)) => nomatch u
  | _, .func _ ts => ∃ i, termUsesZero (ts i)

@[simp, grind =]
lemma termUsesZero_var_inl {L : MSLanguage.{u, v, 0} ListSort} {α : ListSort → Type*}
    {s : ListSort} (a : α s) :
    termUsesZero (MSTerm.var (Sum.inl a) : L.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) s) ↔
      False := Iff.rfl

@[simp, grind =]
lemma termUsesZero_var_inr_zero {L : MSLanguage.{u, v, 0} ListSort} {α : ListSort → Type*} :
    termUsesZero (MSTerm.var (Sum.inr BVar.zero) :
      L.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) .list) ↔ True := Iff.rfl

@[simp, grind =]
lemma termUsesZero_func {L : MSLanguage.{u, v, 0} ListSort} {α : ListSort → Type*}
    {n : ℕ} {σ : Fin n → ListSort} {s : ListSort} (f : L.Functions n σ s)
    (ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) (σ i)) :
    termUsesZero (MSTerm.func f ts) ↔ ∃ i, termUsesZero (ts i) := Iff.rfl

/-- If `¬ termUsesZero t`, then `t.realize` does not depend on the list assignment at `BVar.zero`.
-/
theorem realize_eq_of_not_termUsesZero {L : MSLanguage.{u, v, 0} ListSort} {α : ListSort → Type*}
    {M : ListSort → Type*} [L.MSStructure M] (v : ∀ r, α r → M r) {s : ListSort}
    (t : L.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) s) (ht : ¬ termUsesZero t)
    (l₁ l₂ : M .list) :
    t.realize (fun r ↦ Sum.elim (v r) (@BVar.cons _ M .list [] l₁ BVar.elimNil r)) =
      t.realize (fun r ↦ Sum.elim (v r) (@BVar.cons _ M .list [] l₂ BVar.elimNil r)) := by
  induction t with
  | var x =>
    rcases x with a | u
    · rfl
    · cases u with | zero => exact False.elim (ht trivial) | succ w => exact nomatch w
  | func f ts ih =>
    simp only [MSTerm.realize_func]
    exact congrArg (MSStructure.funMap f) (funext fun i ↦ ih i (fun hi ↦ ht ⟨i, hi⟩))

/-- If `¬ termUsesZero t` and `M .list` is nonempty, then `t.realize` is constant. -/
theorem exists_const_of_not_termUsesZero {L : MSLanguage.{u, v, 0} ListSort} {α : ListSort → Type*}
    {M : ListSort → Type*} [L.MSStructure M] [Nonempty (M .list)] (v : ∀ r, α r → M r)
    {s : ListSort} (t : L.MSTerm (fun r ↦ α r ⊕ BVar [.list] r) s) (ht : ¬ termUsesZero t) :
    ∃ y : M s, ∀ l : M .list,
      t.realize (fun r ↦ Sum.elim (v r) (@BVar.cons _ M .list [] l BVar.elimNil r)) = y := by
  obtain ⟨l₀⟩ := ‹Nonempty (M .list)›
  exact ⟨_, fun l ↦ realize_eq_of_not_termUsesZero v t ht l l₀⟩

/-- Every `listPredLang[[β]]`-term of sort `.elem` with no `.elem` free/bound variables satisfies
`¬ termUsesZero`. -/
lemma not_termUsesZero_of_elem {β : ListSort → Type*}
    (t : (listPredLang[[β]]).MSTerm (fun r ↦ Empty ⊕ BVar [.list] r) .elem) :
    ¬ termUsesZero t := by
  cases t with
  | var x =>
    rcases x with e | u
    · exact e.elim
    · cases u with | succ w => exact nomatch w
  | @func n _ _ sym _ =>
    cases sym with
    | inl f => cases f
    | inr c =>
      cases n with
      | zero => rintro ⟨i, _⟩; exact i.elim0
      | succ _ => exact c.elim

private lemma realize_withConstants_func {m : ℕ} {n : ℕ} {σ : Fin n → ListSort} {s : ListSort}
    (f : listPredLang.Functions n σ s)
    (ts : ∀ i, (listPredLang[[fun r ↦ modelOneStepCarrier m r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) (σ i))
    (l : modelOneStepCarrier m .list) :
    @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
      (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) s (.func (Sum.inl f) ts) =
    @MSStructure.funMap _ listPredLang (modelOneStepCarrier m) _ n σ s f
      (fun j ↦ @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
        (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) (σ j) (ts j)) :=
  (@LHom.map_onFunction ListSort listPredLang
    (listPredLang[[fun r ↦ modelOneStepCarrier m r]]) (modelOneStepCarrier m) _ (wcStr m)
    (listPredLang.lhomWithConstants (fun r ↦ modelOneStepCarrier m r))
    (LHom.isExpansionOn_withConstants (L := listPredLang) (fun _ x ↦ x)) n σ s f _).symm

private lemma exists_ofList_append_of_termUsesZero_aux {m : ℕ} :
    ∀ {s : ListSort}
      (t : (listPredLang[[fun r ↦ modelOneStepCarrier m r]]).MSTerm
        (fun r ↦ Empty ⊕ BVar [.list] r) s),
      termUsesZero t →
      match s with
      | .elem => False
      | .list => ∃ w : List ℕ, ∀ l : modelOneStepCarrier m .list,
          (@MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
            (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) .list t).1 =
            (Ordinal.Seq.ofList w).append l.1 := by
  intro s t ht
  induction t with
  | @var _ x =>
    rcases x with e | u
    · exact e.elim
    · cases u with | zero => exact ⟨[], fun _ ↦ by simp⟩ | succ w => exact nomatch w
  | @func n _ _ sym ts ih =>
    cases sym with
    | inl f =>
      have hreal_all := fun l ↦ realize_withConstants_func f ts l
      cases f with
      | nil => obtain ⟨i, _⟩ := ht; exact i.elim0
      | cons =>
        obtain ⟨i, hi⟩ := ht
        match i with
        | ⟨0, _⟩ => exact False.elim (not_termUsesZero_of_elem (ts 0) hi)
        | ⟨1, _⟩ =>
          obtain ⟨a, ha⟩ := @exists_const_of_not_termUsesZero _ _ (modelOneStepCarrier m)
            (wcStr m) _ (fun _ ↦ Empty.elim) .elem (ts 0) (not_termUsesZero_of_elem (ts 0))
          obtain ⟨w', hw'⟩ := ih 1 hi
          refine ⟨a.down :: w', fun l ↦ ?_⟩
          have hcons_eq := congrArg Subtype.val (hreal_all l)
          have hfun : (fun j : Fin 2 ↦ @MSTerm.realize _
              (listPredLang[[fun r ↦ modelOneStepCarrier m r]]) (modelOneStepCarrier m)
              (wcStr m) _ (wcEnv m l) (![.elem, .list] j) (ts j)) =
              (fun j : Fin 2 ↦ match j with
                | ⟨0, _⟩ => a
                | ⟨1, _⟩ => @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
                  (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) .list (ts 1)) := by
            funext j; match j with | ⟨0, _⟩ => exact ha l | ⟨1, _⟩ => rfl
          rw [hfun] at hcons_eq
          rw [hcons_eq]
          change (listConsVal lhomBasePred (modelOneStepCarrier m) a _).1 = _
          rw [listConsVal_modelOneStep]
          change Ordinal.Seq.cons a.down _ = _
          rw [hw' l, Ordinal.Seq.ofList_cons, Ordinal.Seq.cons_append]
    | inr c =>
      cases n with
      | zero => obtain ⟨i, _⟩ := ht; exact i.elim0
      | succ _ => exact c.elim

/-- Every `listPredLang[[modelOneStepCarrier m]]`-term `t` of sort `.list` satisfying
`termUsesZero t` acts by prepending a fixed finite list `w : List ℕ`. -/
theorem exists_ofList_append_of_termUsesZero {m : ℕ}
    (t : (listPredLang[[fun r ↦ modelOneStepCarrier m r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) .list)
    (ht : termUsesZero t) :
    ∃ w : List ℕ, ∀ l : modelOneStepCarrier m .list,
      (@MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
        (modelOneStepCarrier m)
        (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list [] l
          BVar.elimNil r)) .list t).1 = (Ordinal.Seq.ofList w).append l.1 :=
  exists_ofList_append_of_termUsesZero_aux t ht

/-- Eventually periodic satisfaction of $A(t(N_k))$ on `tailSeq k` when `termUsesZero t`. -/
theorem predA_realize_tailSeq_eventually {m : ℕ}
    (t : (listPredLang[[fun r ↦ modelOneStepCarrier m r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) .list)
    (ht : termUsesZero t) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ¬ (m ∣ k) →
      @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
        (modelOneStepCarrier m)
        (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list []
          ⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩ BVar.elimNil r)) .list t ∈
        predASet (modelOneStepCarrier m) := by
  obtain ⟨w, hw⟩ := exists_ofList_append_of_termUsesZero t ht
  by_cases hne : w = []
  · refine ⟨0, fun k _ hndvd ↦ ?_⟩
    rw [predASet_modelOneStep, Set.mem_ofPred_eq]
    refine Or.inr ⟨?_, Or.inr ?_⟩
    · rw [hw, hne, Ordinal.Seq.ofList_nil, Ordinal.Seq.empty_append]
      exact tailSeq_mem_NonstandardN k
    · rw [hw, hne, Ordinal.Seq.ofList_nil, Ordinal.Seq.empty_append, mainIndex_tailSeq]
      exact hndvd
  · refine ⟨w.getLast hne + 2, fun k hk _ ↦ ?_⟩
    rw [predASet_modelOneStep, Set.mem_ofPred_eq]
    refine Or.inr ⟨⟨w, k, hw _⟩, Or.inl ?_⟩
    rw [hw, mainPrefix_ofList_append_tailSeq_of_lt hne (by omega)]
    exact hne

/-- Sharpness counterexample for `predA_realize_tailSeq_eventually` at `m = 2`: the constant term
`t(X) = N_0` satisfies `¬ termUsesZero t` and falsifies eventual satisfaction of `A(t(N_k))` on
indices `k ≥ K` not divisible by `2`. -/
theorem exists_counterexample_predA_eventually_const :
    ∃ t : (listPredLang[[fun r ↦ modelOneStepCarrier 2 r]]).MSTerm
        (fun r ↦ Empty ⊕ BVar [.list] r) .list,
      ¬ termUsesZero t ∧
      ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ¬ (2 ∣ k) ∧
        @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier 2 r]])
          (modelOneStepCarrier 2)
          (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
          _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier 2) .list []
            ⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩ BVar.elimNil r)) .list t ∉
          predASet (modelOneStepCarrier 2) := by
  let _ : (listPredLang[[fun r ↦ modelOneStepCarrier 2 r]]).MSStructure (modelOneStepCarrier 2) :=
    MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x)
  let t : (listPredLang[[fun r ↦ modelOneStepCarrier 2 r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) .list :=
    conTerm (L := listPredLang) (α := fun r ↦ modelOneStepCarrier 2 r) (s := .list)
      ⟨tailSeq 0, tailSeq_mem_modelOneStepSet 0⟩
  refine ⟨t, ?_, fun K ↦ ⟨2 * K + 1, by omega, by omega, ?_⟩⟩
  · dsimp only [t]
    rw [conTerm_def, termUsesZero_func]
    rintro ⟨i, _⟩
    exact i.elim0
  · dsimp only [t]
    rw [realize_conTerm, constantMap_withConstants_con, predASet_modelOneStep, Set.mem_ofPred_eq]
    rintro (⟨w, hw⟩ | ⟨_, hpref | hndvd⟩)
    · exact ne_ofList_of_mem_NonstandardN (tailSeq_mem_NonstandardN 0) w hw
    · rw [mainPrefix_tailSeq] at hpref
      exact hpref rfl
    · rw [mainIndex_tailSeq] at hndvd
      exact hndvd (dvd_zero 2)

private lemma ofList_append_ne_const_eventually (w : List ℕ) (l' : modelOneStepSet) :
    ∃ K : ℕ,
      (∀ v : List ℕ, K ≤ v.length →
        (Ordinal.Seq.ofList w).append (Ordinal.Seq.ofList v) ≠ l'.1) ∧
      (∀ k : ℕ, K ≤ k → (Ordinal.Seq.ofList w).append (tailSeq k) ≠ l'.1) := by
  rcases l'.2 with ⟨u, hu⟩ | hl'
  · refine ⟨u.length + 1, fun v hv h ↦ ?_, fun k _ h ↦ ?_⟩
    · have hlen := congrArg Ordinal.Seq.len h
      rw [hu, Ordinal.Seq.len_append, Ordinal.Seq.len_ofList, Ordinal.Seq.len_ofList,
        Ordinal.Seq.len_ofList, ← Nat.cast_add, Nat.cast_inj] at hlen
      omega
    · exact ne_ofList_of_mem_NonstandardN ⟨w, k, rfl⟩ u (h.trans hu)
  · have hlt : (w.length : Ordinal.{0}) < l'.1.len := by
      rw [len_eq_omega0_of_mem_NonstandardN hl']
      exact Ordinal.natCast_lt_omega0 w.length
    refine ⟨l'.1.get w.length hlt + 1, fun v _ h ↦ ?_, fun k hk h ↦ ?_⟩
    · rw [← Ordinal.Seq.ofList_append] at h
      exact ne_ofList_of_mem_NonstandardN hl' (w ++ v) h.symm
    · have hidx := Ordinal.Seq.get_congr h rfl (natCast_lt_ofList_append_tailSeq_len w k w.length)
        hlt
      rw [ofList_append_tailSeq_get_natCast] at hidx
      have hnot : ¬ (w.length < w.length) := lt_irrefl _
      simp only [hnot, ↓reduceDIte, Nat.sub_self, add_zero] at hidx
      omega

/-- Stabilization of non-valid unary equations over $M_1^m$. -/
theorem equations_stabilize_modelOneStep {m : ℕ} {s : ListSort}
    (t₁ t₂ : (listPredLang[[fun r ↦ modelOneStepCarrier m r]]).MSTerm
      (fun r ↦ Empty ⊕ BVar [.list] r) s)
    (hne : ¬ ∀ l : modelOneStepCarrier m .list,
      @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
        (modelOneStepCarrier m)
        (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list [] l
          BVar.elimNil r)) s t₁ =
      @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
        (modelOneStepCarrier m)
        (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
        _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list [] l
          BVar.elimNil r)) s t₂) :
    ∃ K : ℕ,
      (∀ w : List ℕ, K ≤ w.length →
        @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
          (modelOneStepCarrier m)
          (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
          _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list []
            ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩ BVar.elimNil r)) s t₁ ≠
        @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
          (modelOneStepCarrier m)
          (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
          _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list []
            ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩ BVar.elimNil r)) s t₂) ∧
      (∀ k : ℕ, K ≤ k →
        @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
          (modelOneStepCarrier m)
          (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
          _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list []
            ⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩ BVar.elimNil r)) s t₁ ≠
        @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
          (modelOneStepCarrier m)
          (MSStructure.withConstants (L := listPredLang) (fun _ x ↦ x))
          _ (fun r ↦ Sum.elim Empty.elim (@BVar.cons _ (modelOneStepCarrier m) .list []
            ⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩ BVar.elimNil r)) s t₂) := by
  classical
  push Not at hne
  obtain ⟨l₀, hl₀⟩ := hne
  have hconst_ne : ∀ (ht₁ : ¬ termUsesZero t₁) (ht₂ : ¬ termUsesZero t₂),
      ∀ l : modelOneStepCarrier m .list,
        @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
          (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) s t₁ ≠
        @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
          (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) s t₂ := fun ht₁ ht₂ l h ↦ by
    apply hl₀
    rw [@realize_eq_of_not_termUsesZero _ _ (modelOneStepCarrier m) (wcStr m)
        (fun _ ↦ Empty.elim) s t₁ ht₁ l₀ l,
      @realize_eq_of_not_termUsesZero _ _ (modelOneStepCarrier m) (wcStr m)
        (fun _ ↦ Empty.elim) s t₂ ht₂ l₀ l, h]
  cases s with
  | elem =>
    exact ⟨0, fun w _ ↦ hconst_ne (not_termUsesZero_of_elem t₁) (not_termUsesZero_of_elem t₂) _,
      fun k _ ↦ hconst_ne (not_termUsesZero_of_elem t₁) (not_termUsesZero_of_elem t₂) _⟩
  | list =>
    by_cases h1 : termUsesZero t₁ <;> by_cases h2 : termUsesZero t₂
    · obtain ⟨w₁, hw₁⟩ := exists_ofList_append_of_termUsesZero t₁ h1
      obtain ⟨w₂, hw₂⟩ := exists_ofList_append_of_termUsesZero t₂ h2
      have hne_w : w₁ ≠ w₂ := fun heq ↦ hl₀ (Subtype.ext (by rw [hw₁, hw₂, heq]))
      refine ⟨0, fun w _ h ↦ hne_w ?_, fun k _ h ↦ hne_w ?_⟩
      · have hseq := congrArg Subtype.val h
        rw [hw₁, hw₂, ← Ordinal.Seq.ofList_append, ← Ordinal.Seq.ofList_append,
          Ordinal.Seq.ofList_inj] at hseq
        exact List.append_cancel_right hseq
      · have hseq := congrArg Subtype.val h
        rw [hw₁, hw₂] at hseq
        exact ofList_append_tailSeq_right_cancel hseq
    · obtain ⟨w₁, hw₁⟩ := exists_ofList_append_of_termUsesZero t₁ h1
      obtain ⟨l', hl'⟩ := @exists_const_of_not_termUsesZero _ _ (modelOneStepCarrier m)
        (wcStr m) _ (fun _ ↦ Empty.elim) .list t₂ h2
      obtain ⟨K, hKw, hKk⟩ := ofList_append_ne_const_eventually w₁ l'
      refine ⟨K, fun w hw h ↦ hKw w hw ?_, fun k hk h ↦ hKk k hk ?_⟩
      · have hseq := congrArg Subtype.val h; rwa [hw₁, hl'] at hseq
      · have hseq := congrArg Subtype.val h; rwa [hw₁, hl'] at hseq
    · obtain ⟨l', hl'⟩ := @exists_const_of_not_termUsesZero _ _ (modelOneStepCarrier m)
        (wcStr m) _ (fun _ ↦ Empty.elim) .list t₁ h1
      obtain ⟨w₂, hw₂⟩ := exists_ofList_append_of_termUsesZero t₂ h2
      obtain ⟨K, hKw, hKk⟩ := ofList_append_ne_const_eventually w₂ l'
      refine ⟨K, fun w hw h ↦ hKw w hw ?_, fun k hk h ↦ hKk k hk ?_⟩
      · have hseq := congrArg Subtype.val h.symm; rwa [hw₂, hl'] at hseq
      · have hseq := congrArg Subtype.val h.symm; rwa [hw₂, hl'] at hseq
    · exact ⟨0, fun w _ ↦ hconst_ne h1 h2 _, fun k _ ↦ hconst_ne h1 h2 _⟩

end HelperLemmas

/-! ### 3. Open Induction Satisfaction, Counterexample, and Main Independence Proposition -/

section MainTheorems

private lemma exists_stabilize_of_isQF_aux {m : ℕ} :
    ∀ {Γ : List ListSort}
      (ψ : (listPredLang[[fun r ↦ modelOneStepCarrier m r]]).MSBoundedFormula
        (fun _ ↦ Empty) Γ),
      ψ.IsQF →
      match Γ with
      | [.list] =>
        ∃ K : ℕ, ∀ (w : List ℕ), K ≤ w.length → ∀ k : ℕ, K ≤ k → ¬ (m ∣ k) →
          (@MSBoundedFormula.Realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
            (modelOneStepCarrier m) (wcStr m) _ _ ψ (fun _ ↦ Empty.elim) (BVar.cons
              (⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩ :
                modelOneStepCarrier m .list) BVar.elimNil) ↔
          @MSBoundedFormula.Realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
            (modelOneStepCarrier m) (wcStr m) _ _ ψ (fun _ ↦ Empty.elim) (BVar.cons
              (⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩ :
                modelOneStepCarrier m .list) BVar.elimNil))
      | _ => True := by
  classical
  intro Γ ψ hψ
  induction ψ with
  | @falsum Γ₀ =>
    match Γ₀ with
    | [.list] => exact ⟨0, fun _ _ _ _ _ ↦ Iff.rfl⟩
    | [] | .elem :: _ | .list :: _ :: _ => trivial
  | @equal Γ₀ s t₁ t₂ =>
    match Γ₀ with
    | [.list] =>
      by_cases heq : ∀ l : modelOneStepCarrier m .list,
          @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
            (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) s t₁ =
          @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
            (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) s t₂
      · exact ⟨0, fun _ _ _ _ _ ↦ ⟨fun _ ↦ heq _, fun _ ↦ heq _⟩⟩
      · obtain ⟨K, hKw, hKk⟩ := equations_stabilize_modelOneStep t₁ t₂ heq
        exact ⟨K, fun w hw k hk _ ↦
          ⟨fun h ↦ False.elim (hKw w hw h), fun h ↦ False.elim (hKk k hk h)⟩⟩
    | [] | .elem :: _ | .list :: _ :: _ => trivial
  | @rel Γ₀ n σ R ts =>
    match Γ₀ with
    | [.list] =>
      cases R with
      | inr e => exact e.elim
      | inl r =>
        have hmap_all := @LHom.map_onRelation ListSort listPredLang
          (listPredLang[[fun r ↦ modelOneStepCarrier m r]]) (modelOneStepCarrier m) _ (wcStr m)
          (listPredLang.lhomWithConstants (fun r ↦ modelOneStepCarrier m r))
          (LHom.isExpansionOn_withConstants (L := listPredLang) (fun _ x ↦ x)) n σ r
        have hrel_all : ∀ (l : modelOneStepCarrier m .list),
            @MSBoundedFormula.Realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
              (modelOneStepCarrier m) (wcStr m) _ [.list] (MSBoundedFormula.rel (Sum.inl r) ts)
              (fun _ ↦ Empty.elim) (BVar.cons l BVar.elimNil) ↔
            (fun i ↦ @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
              (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) (σ i) (ts i)) ∈
              MSStructure.relMap (L := listPredLang) r := fun l ↦
          iff_of_eq (congrArg (fun S : Set (∀ i, modelOneStepCarrier m (σ i)) ↦
            (fun i ↦ @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
              (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) (σ i) (ts i)) ∈ S) hmap_all)
        match n, σ, r, ts, hrel_all with
        | _, _, .predA, ts, hrel_all =>
          have hrel : ∀ (l : modelOneStepCarrier m .list),
              @MSBoundedFormula.Realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
                (modelOneStepCarrier m) (wcStr m) _ [.list]
                (MSBoundedFormula.rel (Sum.inl ListPredRel.predA) ts)
                (fun _ ↦ Empty.elim) (BVar.cons l BVar.elimNil) ↔
              @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
                (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) .list (ts 0) ∈
                predASet (modelOneStepCarrier m) := by
            intro l
            refine (hrel_all l).trans ?_
            rw [predASet_def]
            change (fun i ↦ @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
                (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) (![.list] i) (ts i)) ∈
                MSStructure.relMap (L := listPredLang) ListPredRel.predA ↔
              (fun i : Fin 1 ↦ match i with
                | ⟨0, _⟩ => @MSTerm.realize _ (listPredLang[[fun r ↦ modelOneStepCarrier m r]])
                  (modelOneStepCarrier m) (wcStr m) _ (wcEnv m l) .list (ts 0)) ∈
                MSStructure.relMap (L := listPredLang) ListPredRel.predA
            refine iff_of_eq (congrArg (· ∈ MSStructure.relMap (L := listPredLang)
              ListPredRel.predA) ?_)
            funext i; match i with | ⟨0, _⟩ => rfl
          by_cases ht : termUsesZero (ts 0)
          · obtain ⟨u, hu⟩ := exists_ofList_append_of_termUsesZero (ts 0) ht
            obtain ⟨K, hK⟩ := predA_realize_tailSeq_eventually (ts 0) ht
            refine ⟨K, fun w _ k hk hndvd ↦ ?_⟩
            have hL := hrel ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩
            have hR := hrel ⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩
            change _ ↔ _ at hL hR
            rw [hL, hR]
            refine ⟨fun _ ↦ hK k hk hndvd, fun _ ↦ ?_⟩
            rw [predASet_modelOneStep, Set.mem_ofPred_eq]
            exact Or.inl ⟨u ++ w, by rw [hu, Ordinal.Seq.ofList_append]⟩
          · refine ⟨0, fun w _ k _ _ ↦ ?_⟩
            have hL := hrel ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩
            have hR := hrel ⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩
            change _ ↔ _ at hL hR
            rw [hL, hR, @realize_eq_of_not_termUsesZero _ _ (modelOneStepCarrier m) (wcStr m)
              (fun _ ↦ Empty.elim) .list (ts 0) ht
              ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩
              ⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩]
    | [] | .elem :: _ | .list :: _ :: _ => trivial
  | @imp Γ₀ _ _ ih₁ ih₂ =>
    rw [MSBoundedFormula.isQF_iff, MSBoundedFormula.isQFBool_imp, Bool.and_eq_true] at hψ
    have h1 := ih₁ hψ.1
    have h2 := ih₂ hψ.2
    match Γ₀ with
    | [.list] =>
      obtain ⟨K₁, hK₁⟩ := h1
      obtain ⟨K₂, hK₂⟩ := h2
      refine ⟨max K₁ K₂, fun w hw k hk hndvd ↦ ?_⟩
      simp only [MSBoundedFormula.realize_imp]
      exact imp_congr (hK₁ w ((le_max_left _ _).trans hw) k ((le_max_left _ _).trans hk) hndvd)
        (hK₂ w ((le_max_right _ _).trans hw) k ((le_max_right _ _).trans hk) hndvd)
    | [] | .elem :: _ | .list :: _ :: _ => trivial
  | all s _ => exact absurd hψ (MSBoundedFormula.not_all_isQF s _)

private lemma list_ofFn_getElem_eq (w : List ℕ) :
    List.ofFn (fun i : Fin w.length ↦ w[i.val]) = w := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp

private lemma drop_ofList_ofFn_add_eq (w₀ : List ℕ) (k₀ t d : ℕ) (hd : d ≤ t) :
    (w₀ ++ List.ofFn (fun p : Fin t ↦ k₀ + p.val)).drop (w₀.length + (t - d)) =
      List.ofFn (fun q : Fin d ↦ (k₀ + t - d) + q.val) := by
  rw [List.drop_append, List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append]
  have hsub : w₀.length + (t - d) - w₀.length = t - d := Nat.add_sub_cancel_left _ _
  rw [hsub]
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_drop, List.getElem_ofFn]
  omega

private lemma realize_ofList_of_bigStep {m j : ℕ} (hj1 : 1 ≤ j)
    (P : modelOneStepCarrier m .list → Prop)
    (hbase : ∀ (k : Fin j) (as : Fin k.val → ULift.{1} ℕ),
      P ⟨(Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append Ordinal.Seq.empty,
        ofList_append_mem_modelOneStepSet _
          (Ordinal.Seq.ofList_nil ▸ ofList_mem_modelOneStepSet [])⟩)
    (hstep : ∀ (l : modelOneStepCarrier m .list) (as : Fin j → ULift.{1} ℕ), P l →
      P ⟨(Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1,
        ofList_append_mem_modelOneStepSet _ l.2⟩) :
    ∀ w : List ℕ, P ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩ := by
  intro w
  suffices hN : ∀ n : ℕ, ∀ w : List ℕ, w.length = n →
      P ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩ from hN w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hn
    subst hn
    by_cases hlt : w.length < j
    · have h0 := hbase ⟨w.length, hlt⟩ (fun i ↦ ULift.up.{1} w[i.val])
      have hfn : List.ofFn (fun i : Fin w.length ↦ (ULift.up.{1} w[i.val]).down) = w :=
        list_ofFn_getElem_eq w
      have heq : (⟨(Ordinal.Seq.ofList (List.ofFn fun i : Fin w.length ↦
          (ULift.up.{1} w[i.val]).down)).append Ordinal.Seq.empty,
          ofList_append_mem_modelOneStepSet _
            (Ordinal.Seq.ofList_nil ▸ ofList_mem_modelOneStepSet [])⟩ :
          modelOneStepCarrier m .list) =
          ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩ := by
        apply Subtype.ext; simp [hfn]
      exact heq ▸ h0
    · have hjle : j ≤ w.length := le_of_not_gt hlt
      have hdrop : (w.drop j).length < w.length := by rw [List.length_drop]; omega
      have hid := ih (w.drop j).length hdrop (w.drop j) rfl
      let as : Fin j → ULift.{1} ℕ :=
        fun i ↦ ULift.up (w[i.val]'(lt_of_lt_of_le i.isLt hjle))
      have hstep1 := hstep ⟨Ordinal.Seq.ofList (w.drop j), ofList_mem_modelOneStepSet _⟩ as hid
      have htake : List.ofFn (fun i : Fin j ↦ (as i).down) = w.take j := by
        refine List.ext_getElem (by simp [hjle]) fun i hi₁ hi₂ ↦ ?_
        simp [as]
      have heq : (⟨(Ordinal.Seq.ofList (List.ofFn fun i : Fin j ↦ (as i).down)).append
          (Ordinal.Seq.ofList (w.drop j)),
          ofList_append_mem_modelOneStepSet _ (ofList_mem_modelOneStepSet _)⟩ :
          modelOneStepCarrier m .list) =
          ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩ := by
        apply Subtype.ext
        change (Ordinal.Seq.ofList (List.ofFn fun i : Fin j ↦ (as i).down)).append
          (Ordinal.Seq.ofList (w.drop j)) = Ordinal.Seq.ofList w
        rw [htake, ← Ordinal.Seq.ofList_append, List.take_append_drop]
      exact heq ▸ hstep1

private lemma realize_nonstandard_of_bigStep {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j < m)
    (P : modelOneStepCarrier m .list → Prop)
    (hstep : ∀ (l : modelOneStepCarrier m .list) (as : Fin j → ULift.{1} ℕ), P l →
      P ⟨(Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1,
        ofList_append_mem_modelOneStepSet _ l.2⟩)
    (K : ℕ) (hstab : ∀ k : ℕ, K ≤ k → ¬ (m ∣ k) →
      P ⟨tailSeq k, tailSeq_mem_modelOneStepSet k⟩)
    {l : modelOneStepCarrier m .list} (hl : l.1 ∈ NonstandardN) : P l := by
  obtain ⟨w₀, k₀, hw₀⟩ := hl
  let M₀ := max K k₀ + j
  let K'' := M₀ + (m - M₀ % m) + j
  have hm0 : 0 < m := by omega
  have hmod_add : (M₀ + (m - M₀ % m)) % m = 0 := by
    have hlt_mod : M₀ % m < m := Nat.mod_lt M₀ hm0
    have hdiv := Nat.div_add_mod M₀ m
    have hre : M₀ + (m - M₀ % m) = m * (M₀ / m + 1) := by rw [Nat.mul_add_one]; omega
    rw [hre, Nat.mul_mod_right]
  have hM0_le : M₀ ≤ K'' := by omega
  let t := K'' - k₀
  have ht_ge : j ≤ t := by omega
  have hk0_t : k₀ + t = K'' := by omega
  let w := w₀ ++ List.ofFn (fun p : Fin t ↦ k₀ + p.val)
  have hw_len : w.length = w₀.length + t := by simp [w]
  have hl_eq : (Ordinal.Seq.ofList w).append (tailSeq K'') = l.1 := by
    change (Ordinal.Seq.ofList (w₀ ++ List.ofFn (fun p : Fin t ↦ k₀ + p.val))).append
      (tailSeq K'') = l.1
    rw [Ordinal.Seq.ofList_append, Ordinal.Seq.append_assoc, ← hk0_t, tailSeq_split, hw₀]
  have hP_tail : ∀ d : ℕ, d < j →
      P ⟨tailSeq (K'' - d), tailSeq_mem_modelOneStepSet (K'' - d)⟩ := by
    intro d hd
    have hKd : K ≤ K'' - d := by omega
    have hndvd : ¬ (m ∣ (K'' - d)) := by
      intro hdvd
      have hmod_sub : (K'' - d) % m = j - d := by
        have hsub : K'' - d = (M₀ + (m - M₀ % m)) + (j - d) := by omega
        rw [hsub, Nat.add_mod, hmod_add, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.dvd_iff_mod_eq_zero, hmod_sub] at hdvd
      omega
    exact hstab (K'' - d) hKd hndvd
  have hQ : ∀ d : ℕ, d ≤ w.length →
      P ⟨(Ordinal.Seq.ofList (w.drop (w.length - d))).append (tailSeq K''),
        ofList_append_mem_modelOneStepSet _ (tailSeq_mem_modelOneStepSet K'')⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd_le
      by_cases hdj : d < j
      · have hd_le_t : d ≤ t := le_trans hdj.le ht_ge
        have hsub_len : w.length - d = w₀.length + (t - d) := by omega
        have hdrop := drop_ofList_ofFn_add_eq w₀ k₀ t d hd_le_t
        rw [hsub_len]
        have htail : (Ordinal.Seq.ofList (w.drop (w₀.length + (t - d)))).append (tailSeq K'') =
            tailSeq (K'' - d) := by
          change (Ordinal.Seq.ofList ((w₀ ++ List.ofFn (fun p : Fin t ↦ k₀ + p.val)).drop
            (w₀.length + (t - d)))).append (tailSeq K'') = tailSeq (K'' - d)
          rw [hdrop]
          have hfn_eq : (fun q : Fin d ↦ (k₀ + t - d) + q.val) =
              fun q : Fin d ↦ (K'' - d) + q.val := by
            funext q; omega
          have hadd_d : (K'' - d) + d = K'' := by omega
          rw [hfn_eq]
          have hts := tailSeq_split (K'' - d) d
          rwa [hadd_d] at hts
        have hsub_eq : (⟨(Ordinal.Seq.ofList (w.drop (w₀.length + (t - d)))).append
            (tailSeq K''), ofList_append_mem_modelOneStepSet _
            (tailSeq_mem_modelOneStepSet K'')⟩ : modelOneStepCarrier m .list) =
            ⟨tailSeq (K'' - d), tailSeq_mem_modelOneStepSet (K'' - d)⟩ := Subtype.ext htail
        exact hsub_eq ▸ hP_tail d hdj
      · have hj_le_d : j ≤ d := le_of_not_gt hdj
        have ih_prev := ih (d - j) (by omega) (by omega)
        let n := w.length - d
        have hnj : w.length - (d - j) = n + j := by omega
        rw [hnj] at ih_prev
        have hj_le_drop : j ≤ (w.drop n).length := by dsimp only [n]; rw [List.length_drop]; omega
        let as : Fin j → ULift.{1} ℕ :=
          fun i ↦ ULift.up ((w.drop n)[i.val]'(lt_of_lt_of_le i.isLt hj_le_drop))
        have hstep1 := hstep _ as ih_prev
        have htake : List.ofFn (fun i : Fin j ↦ (as i).down) = (w.drop n).take j := by
          refine List.ext_getElem (by simpa using hj_le_drop) fun i hi₁ hi₂ ↦ ?_
          simp [as]
        have heq_seq : (⟨(Ordinal.Seq.ofList (List.ofFn fun i : Fin j ↦ (as i).down)).append
            ((Ordinal.Seq.ofList (w.drop (n + j))).append (tailSeq K'')),
            ofList_append_mem_modelOneStepSet _ (ofList_append_mem_modelOneStepSet _
            (tailSeq_mem_modelOneStepSet K''))⟩ : modelOneStepCarrier m .list) =
            ⟨(Ordinal.Seq.ofList (w.drop (w.length - d))).append (tailSeq K''),
            ofList_append_mem_modelOneStepSet _ (tailSeq_mem_modelOneStepSet K'')⟩ := by
          apply Subtype.ext
          change (Ordinal.Seq.ofList (List.ofFn fun i : Fin j ↦ (as i).down)).append
            ((Ordinal.Seq.ofList (w.drop (n + j))).append (tailSeq K'')) =
            (Ordinal.Seq.ofList (w.drop (w.length - d))).append (tailSeq K'')
          rw [htake, ← Ordinal.Seq.append_assoc, ← Ordinal.Seq.ofList_append]
          have hdd : (w.drop n).drop j = w.drop (n + j) := by rw [List.drop_drop, Nat.add_comm]
          have hdrop_split :
              (w.drop n).take j ++ w.drop (n + j) = w.drop (w.length - d) := by
            change (w.drop n).take j ++ w.drop (n + j) = w.drop n
            rw [← hdd, List.take_append_drop]
          rw [hdrop_split]
        exact heq_seq ▸ hstep1
  have hfinal := hQ w.length le_rfl
  rw [Nat.sub_self, List.drop_zero] at hfinal
  have heq_l : (⟨(Ordinal.Seq.ofList w).append (tailSeq K''),
      ofList_append_mem_modelOneStepSet _ (tailSeq_mem_modelOneStepSet K'')⟩ :
      modelOneStepCarrier m .list) = l := Subtype.ext hl_eq
  exact heq_l ▸ hfinal

/-- $M_1^m$ satisfies quantifier-free $j$-step induction over $\mathcal{L}_A$ for all
$1 \le j < m$. -/
theorem modelOneStepCarrier_models_bigStepInductionSchema (m : ℕ) (hm : 2 ≤ m) {j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j < m) :
    modelOneStepCarrier m ⊨
      listBigStepInductionSchema lhomBasePred j (openFormulas listPredLang) := by
  rw [models_listBigStepInductionSchema_open_iff_constants]
  intro ψ hψ
  let _ : (listPredLang[[fun r ↦ modelOneStepCarrier m r]]).MSStructure
      (modelOneStepCarrier m) := wcStr m
  have _ : (listPredLang.lhomWithConstants (fun r ↦ modelOneStepCarrier m r)).IsExpansionOn
      (modelOneStepCarrier m) :=
    LHom.isExpansionOn_withConstants (L := listPredLang) (fun _ x ↦ x)
  rw [MSSentence.realize_iff, realize_listBigStepInductionAxiom_iff]
  simp only [listNilVal_comp, listConsVal_comp, listNilVal_modelOneStep, consMultVal_modelOneStep]
  rintro ⟨hbase, hstep⟩
  let P (l : modelOneStepCarrier m .list) : Prop :=
    ψ.Realize (fun _ ↦ Empty.elim) (BVar.cons l BVar.elimNil)
  change ∀ l : modelOneStepCarrier m .list, P l
  have hstd := realize_ofList_of_bigStep hj1 P hbase hstep
  intro l
  rcases l.2 with ⟨w, hw⟩ | hl
  · exact (Subtype.ext hw : l = ⟨Ordinal.Seq.ofList w, ofList_mem_modelOneStepSet w⟩) ▸ hstd w
  · obtain ⟨K, hK⟩ := exists_stabilize_of_isQF_aux ψ hψ
    exact realize_nonstandard_of_bigStep hm hj1 hjm P hstep K
      (fun k hk hndvd ↦ (hK (List.replicate K 0) (by simp) k hk hndvd).mp
        (hstd (List.replicate K 0))) hl

/-- $M_1^m$ falsifies the $m$-step induction axiom $I_{X \curvearrowright m} A(X)$ for every
$m : \mathbb{N}$. -/
theorem not_models_bigStepPredASentence (m : ℕ) :
    ¬ (modelOneStepCarrier m ⊨ bigStepPredASentence m) := by
  rw [realize_bigStepPredASentence_iff]
  simp only [listNilVal_modelOneStep, consMultVal_modelOneStep, predASet_modelOneStep,
    Set.mem_ofPred_eq]
  intro h
  have hall : ∀ l : modelOneStepCarrier m .list,
      (∃ w : List ℕ, l.1 = Ordinal.Seq.ofList w) ∨
        (l.1 ∈ NonstandardN ∧ (mainPrefix l.1 ≠ [] ∨ ¬ (m ∣ mainIndex l.1))) := by
    apply h
    refine ⟨fun k as ↦ Or.inl ⟨List.ofFn fun i ↦ (as i).down, by simp⟩, fun l as hl ↦ ?_⟩
    by_contra hnot
    simp only [not_or, not_and, not_not] at hnot
    rcases hnot with ⟨hnot_std, hnot_ns⟩
    have hmem_ns : (Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1 ∈
        NonstandardN := by
      rcases ofList_append_mem_modelOneStepSet (List.ofFn fun i ↦ (as i).down) l.2 with
        ⟨v, hv⟩ | hns
      · exact False.elim (hnot_std ⟨v, hv⟩)
      · exact hns
    obtain ⟨hpref_nil, hdvd⟩ := hnot_ns hmem_ns
    let k := mainIndex ((Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1)
    have heq_tail : (Ordinal.Seq.ofList (List.ofFn fun i ↦ (as i).down)).append l.1 =
        tailSeq k := by
      have hmp := mainPrefix_append_mainIndex_eq hmem_ns
      rw [hpref_nil, Ordinal.Seq.ofList_nil, Ordinal.Seq.empty_append] at hmp
      exact hmp.symm
    rw [← tailSeq_split k m] at heq_tail
    have hl_eq : l.1 = tailSeq (k + m) := by
      have hlen1 : (Ordinal.Seq.ofList (List.ofFn fun i : Fin m ↦ (as i).down)).len =
          (m : Ordinal.{0}) := by rw [Ordinal.Seq.len_ofList, List.length_ofFn]
      have hlen2 : (Ordinal.Seq.ofList (List.ofFn fun i : Fin m ↦ k + i.val)).len =
          (m : Ordinal.{0}) := by rw [Ordinal.Seq.len_ofList, List.length_ofFn]
      have hsuf := congrArg (fun s : Ordinal.Seq.{0, 0} ℕ ↦ s.suffix (m : Ordinal.{0})) heq_tail
      have hL : ((Ordinal.Seq.ofList (List.ofFn fun i : Fin m ↦ (as i).down)).append
          l.1).suffix (m : Ordinal.{0}) = l.1 := by
        rw [← hlen1, Ordinal.Seq.suffix_append_right _ _ le_rfl, Ordinal.sub_self,
          Ordinal.Seq.suffix_zero]
      have hR : ((Ordinal.Seq.ofList (List.ofFn fun i : Fin m ↦ k + i.val)).append
          (tailSeq (k + m))).suffix (m : Ordinal.{0}) = tailSeq (k + m) := by
        rw [← hlen2, Ordinal.Seq.suffix_append_right _ _ le_rfl, Ordinal.sub_self,
          Ordinal.Seq.suffix_zero]
      rwa [hL, hR] at hsuf
    rcases hl with ⟨w, hw⟩ | ⟨_, hmain⟩
    · exact ne_ofList_of_mem_NonstandardN (tailSeq_mem_NonstandardN (k + m)) w (hl_eq ▸ hw)
    · rcases hmain with hpref | hndvd
      · rw [hl_eq, mainPrefix_tailSeq] at hpref; exact hpref rfl
      · rw [hl_eq, mainIndex_tailSeq] at hndvd; exact hndvd (Nat.dvd_add hdvd (dvd_refl m))
  rcases hall ⟨tailSeq 0, tailSeq_mem_modelOneStepSet 0⟩ with ⟨w, hw⟩ | ⟨_, hmain⟩
  · exact ne_ofList_of_mem_NonstandardN (tailSeq_mem_NonstandardN 0) w hw
  · rcases hmain with hpref | hndvd
    · rw [mainPrefix_tailSeq] at hpref; exact hpref rfl
    · rw [mainIndex_tailSeq] at hndvd; exact hndvd (dvd_zero m)

/-- Independence of $m$-step induction from smaller big-step quantifier-free inductions: for
$m \ge 2$, the base list theory augmented with quantifier-free $j$-step induction for all
$1 \le j < m$ does not prove $m$-step induction on $A(X)$. -/
theorem not_hilbertProves_bigStepPredASentence (m : ℕ) (hm : 2 ≤ m) :
    ¬ (lhomBasePred.onTheory theoryListBase ∪
        ⋃ j ∈ Set.Ico 1 m,
          listBigStepInductionSchema lhomBasePred j (openFormulas listPredLang)).HilbertProves
      (bigStepPredASentence m) := by
  intro hprov
  have hmod : modelOneStepCarrier m ⊨
      lhomBasePred.onTheory theoryListBase ∪
        ⋃ j ∈ Set.Ico 1 m,
          listBigStepInductionSchema lhomBasePred j (openFormulas listPredLang) := by
    rw [MSTheory.models_union]
    refine ⟨modelOneStepCarrier_models_theoryListBase m, fun σ hσ ↦ ?_⟩
    simp only [Set.mem_iUnion, Set.mem_Ico, exists_prop] at hσ
    obtain ⟨j, ⟨hj1, hjm⟩, hjσ⟩ := hσ
    exact modelOneStepCarrier_models_bigStepInductionSchema m hm hj1 hjm σ hjσ
  exact not_models_bigStepPredASentence m (hprov.sound (modelOneStepCarrier m) hmod BVar.elimNil)

private lemma models_listInductionSchema_of_models_oneStep {L : MSLanguage.{u, v, 0} ListSort}
    (ϕ : listBaseLang →ᴸ L) (Φ : FormulaFamily L)
    (M : ListSort → Type w₁) [L.MSStructure M]
    (h : M ⊨ listBigStepInductionSchema ϕ 1 Φ) :
    M ⊨ listInductionSchema ϕ Φ := by
  rw [models_listBigStepInductionSchema_iff] at h
  rw [models_listInductionSchema_iff]
  intro Δ φ hφ xs ⟨hbase, hstep⟩
  refine h Δ φ hφ xs ⟨fun k as ↦ ?_, fun l as hl ↦ ?_⟩
  · have hzero : ∀ (n : ℕ) (hn : n = 0) (as : Fin n → M .elem),
        consMultVal (listConsVal ϕ M) as (listNilVal ϕ M) = listNilVal ϕ M := fun _ hn _ ↦ by
      subst hn; rfl
    rwa [hzero k.val (Nat.lt_one_iff.mp k.isLt) as]
  · have h1 : consMultVal (listConsVal ϕ M) as l = listConsVal ϕ M (as 0) l := by
      rw [consMultVal_cons, consMultVal_zero]
    rw [h1]
    exact hstep l (as 0) hl

/-- Explicit $m = 2$ corollary: the base list theory with one-step quantifier-free induction over
$\mathcal{L}_A$ does not prove two-step induction on $A(X)$. -/
theorem not_hilbertProves_oneStep_twoStepPredA :
    ¬ (lhomBasePred.onTheory theoryListBase ∪
        listInductionSchema lhomBasePred (openFormulas listPredLang)).HilbertProves
      (bigStepPredASentence 2) := by
  intro hprov
  have hmod : modelOneStepCarrier 2 ⊨
      lhomBasePred.onTheory theoryListBase ∪
        listInductionSchema lhomBasePred (openFormulas listPredLang) := by
    rw [MSTheory.models_union]
    exact ⟨modelOneStepCarrier_models_theoryListBase 2,
      models_listInductionSchema_of_models_oneStep lhomBasePred (openFormulas listPredLang)
        (modelOneStepCarrier 2)
        (modelOneStepCarrier_models_bigStepInductionSchema 2 le_rfl le_rfl (by omega))⟩
  exact not_models_bigStepPredASentence 2
    (hprov.sound (modelOneStepCarrier 2) hmod BVar.elimNil)

/-- Conjecture that for every $m \ge 2$, the base list theory augmented with $\forall_1$-clause
$j$-step induction for all $1 \le j < m$ does not prove $m$-step induction on $A(X)$. -/
def bigStepClauseConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    ¬ (lhomBasePred.onTheory theoryListBase ∪
        ⋃ j ∈ Set.Ico 1 m,
          listBigStepInductionSchema lhomBasePred j (forallOneClauses listPredLang)).HilbertProves
      (bigStepPredASentence m)

/-- Definitional unfolding of `bigStepClauseConjecture`. -/
lemma bigStepClauseConjecture_def :
    bigStepClauseConjecture =
      (∀ m : ℕ, 2 ≤ m →
        ¬ (lhomBasePred.onTheory theoryListBase ∪
            ⋃ j ∈ Set.Ico 1 m,
              listBigStepInductionSchema lhomBasePred j
                (forallOneClauses listPredLang)).HilbertProves
          (bigStepPredASentence m)) := rfl

end MainTheorems

end Papers.arxiv_2305_08682
