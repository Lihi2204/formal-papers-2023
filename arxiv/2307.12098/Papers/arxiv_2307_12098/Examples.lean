module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Rebola-Pardo, "Even shorter proofs
   without new variables", arXiv:2307.12098, https://arxiv.org/abs/2307.12098. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12098.WSR
import Mathlib.Data.Finset.Card

/-!
# Concrete Examples of WSR Applications (Sections 5.2 and 5.3)

This module formalizes Example 1 (`main.tex:1037-1064`, smaller unsatisfiable cores and shorter
checking runtime) and Example 2 (`exp:lemmas`, `main.tex:1099-1118`, interference-free
interference lemmas) of Adrián Rebola-Pardo, *Even shorter proofs without new variables*
(`arXiv:2307.12098`). Every positive and negative RUP, SR, WSR, and satisfiability claim in
both examples is proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2307_12098.Ex1Var`, `ex1MPlain`, `ex1MBullet`, `ex1M`, `ex1Delta`, `ex1Gamma`,
  `ex1F`, `ex1C`, `ex1Sigma`: the nine-variable CNF formulas, clause `C = [x ū]`, and
  substitution `σ = {x ↦ ⊤, a ↦ ⊤, v ↦ ⊥, t ↦ ⊤}` of Example 1 (`main.tex:1037-1050`).
* `Papers.arxiv_2307_12098.Ex2Var`, `ex2F`, `ex2C`, `ex2Sigma`, `ex2L1`, `ex2L2`, `ex2Lemmas`:
  the eight-variable CNF formula, clause `C = [x]`, substitution `σ = {x ↦ ⊤, y ↦ z, z ↦ y}`,
  and RUP lemmas `L₁ = [ā y v]`, `L₂ = [ā y]` of Example 2 (`main.tex:1099-1111`).

## Main results

* `Papers.arxiv_2307_12098.ex1_trivializes_C`, `ex1_plain_ok_over_M`, `ex1_bullet_fail_over_M`,
  `ex1_isWSR_M_union_Delta`, `ex1_not_isSR_M_union_Delta`, `ex1_isSR_F`,
  `ex1_not_satisfiable_M_union_Delta`, `ex1_not_satisfiable_F`, `ex1_satisfiable_M`:
  full verification of Example 1 (`main.tex:1037-1064`).
* `Papers.arxiv_2307_12098.ex2_not_isRUP_C`, `ex2_not_isSR_F`, `ex2_isRUP_L1`,
  `ex2_isRUP_L2`, `ex2_isWSR_with_lemmas`, `ex2_wsrProof_intro_C`, `ex2_not_isSR_with_lemmas`:
  full verification of Example 2 (`exp:lemmas`, `main.tex:1099-1118`).
-/

public section

namespace Papers.arxiv_2307_12098

open Cslib.Logic.PL

/-! ### Generic Raw-List Builders and Sound RUP / SR Checkers -/

/-- Build a clause from a raw list of literals verified free of complementary pairs. -/
private def mkClause {V : Type*} [DecidableEq V] (ls : List (Literal V))
    (h : ls.all (fun l => !ls.contains (Std.Sat.Literal.negate l)) = true) : Clause V where
  lits := ls.toFinset
  notTaut := by
    intro l hl hneg
    rw [List.mem_toFinset] at hl hneg
    have := List.all_eq_true.mp h l hl
    simp [List.contains_eq_mem, hneg] at this

private theorem mem_mkClause {V : Type*} [DecidableEq V] {ls : List (Literal V)}
    {h : ls.all (fun l => !ls.contains (Std.Sat.Literal.negate l)) = true} {m : Literal V} :
    m ∈ mkClause ls h ↔ m ∈ ls :=
  List.mem_toFinset

/-- Build a `CNFFormula` from a raw list of literal lists, each verified non-tautological. -/
private def mkFormula {V : Type*} [DecidableEq V] (raw : List (List (Literal V)))
    (h : raw.all (fun ls => ls.all fun l => !ls.contains (Std.Sat.Literal.negate l)) = true) :
    CNFFormula V :=
  (raw.attach.map fun ⟨ls, hls⟩ => mkClause ls (List.all_eq_true.mp h ls hls)).toFinset

private theorem mkFormula_fwd {V : Type*} [DecidableEq V] {raw : List (List (Literal V))}
    {h : raw.all (fun ls => ls.all fun l => !ls.contains (Std.Sat.Literal.negate l)) = true} :
    ∀ E ∈ raw, ∃ C' ∈ mkFormula raw h, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro E hE
  refine ⟨mkClause E (List.all_eq_true.mp h E hE), ?_, fun _ => mem_mkClause⟩
  rw [mkFormula, List.mem_toFinset, List.mem_map]
  exact ⟨⟨E, hE⟩, List.mem_attach _ _, rfl⟩

private theorem mkFormula_bwd {V : Type*} [DecidableEq V] {raw : List (List (Literal V))}
    {h : raw.all (fun ls => ls.all fun l => !ls.contains (Std.Sat.Literal.negate l)) = true} :
    ∀ C' ∈ mkFormula raw h, ∃ E ∈ raw, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro C' hC'
  rw [mkFormula, List.mem_toFinset, List.mem_map] at hC'
  obtain ⟨⟨E, hE⟩, _, rfl⟩ := hC'
  exact ⟨E, hE, fun _ => mem_mkClause⟩

private theorem mem_mkFormula_of_mem {V : Type*} [DecidableEq V] {raw : List (List (Literal V))}
    {h : raw.all (fun ls => ls.all fun l => !ls.contains (Std.Sat.Literal.negate l)) = true}
    {E : List (Literal V)} (hE : E ∈ raw)
    (hE' : E.all (fun l => !E.contains (Std.Sat.Literal.negate l)) = true) :
    mkClause E hE' ∈ mkFormula raw h := by
  rw [mkFormula, List.mem_toFinset, List.mem_map]
  exact ⟨⟨E, hE⟩, List.mem_attach _ _, rfl⟩

/-- Computable disjointness check between two raw clause lists (comparing as literal sets). -/
private def rawDisjoint {V : Type*} [DecidableEq V] (r₁ r₂ : List (List (Literal V))) : Bool :=
  r₁.all fun c₁ => r₂.all fun c₂ =>
    !(c₁.all (fun l => c₂.contains l) && c₂.all (fun l => c₁.contains l))

private theorem disjoint_of_rawDisjoint {V : Type*} [DecidableEq V] {F₁ F₂ : CNFFormula V}
    {r₁ r₂ : List (List (Literal V))}
    (h1 : ∀ C ∈ F₁, ∃ e ∈ r₁, ∀ m, m ∈ C ↔ m ∈ e)
    (h2 : ∀ C ∈ F₂, ∃ e ∈ r₂, ∀ m, m ∈ C ↔ m ∈ e)
    (hd : rawDisjoint r₁ r₂ = true) : Disjoint F₁ F₂ := by
  rw [Finset.disjoint_left]
  intro C hC₁ hC₂
  obtain ⟨e₁, he₁, hCe₁⟩ := h1 C hC₁
  obtain ⟨e₂, he₂, hCe₂⟩ := h2 C hC₂
  simp only [rawDisjoint, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    List.all_eq_false, List.contains_eq_mem, decide_eq_true_eq] at hd
  rcases hd e₁ he₁ e₂ he₂ with ⟨m, hm₁, hm₂⟩ | ⟨m, hm₂, hm₁⟩
  · exact hm₂ ((hCe₂ m).mp ((hCe₁ m).mpr hm₁))
  · exact hm₁ ((hCe₁ m).mp ((hCe₂ m).mpr hm₂))

/-- Computable RUP check directly on `List (List (Literal V))`. -/
private def rawRUPCheck {V : Type*} [DecidableEq V] (clauses : List (List (Literal V)))
    (allLits : List (Literal V)) : ℕ → List (Literal V) → Bool
  | 0, C => clauses.any fun E => E.all fun m => C.contains m
  | fuel + 1, C =>
    if clauses.any fun E => E.all fun m => C.contains m then true
    else
      match clauses.findSome? (fun E =>
        allLits.find? (fun l =>
          E.contains (Std.Sat.Literal.negate l) &&
          !C.contains l &&
          !C.contains (Std.Sat.Literal.negate l) &&
          (E.filter (· != Std.Sat.Literal.negate l)).all fun m => C.contains m)) with
      | none => false
      | some l => rawRUPCheck clauses allLits fuel (l :: C)

private theorem isRUP_of_rawRUPCheck {V : Type*} [DecidableEq V] {F : CNFFormula V}
    {rawClauses : List (List (Literal V))} (allLits : List (Literal V))
    (hcov : ∀ E ∈ rawClauses, ∃ C' ∈ F, ∀ m, m ∈ C' ↔ m ∈ E) :
    ∀ {fuel : ℕ} (cList : List (Literal V)) {C : Clause V},
      (∀ m, m ∈ C ↔ m ∈ cList) →
      rawRUPCheck rawClauses allLits fuel cList = true → IsRUP F C
  | 0, cList, C, hc, h => by
    simp only [rawRUPCheck, List.any_eq_true, List.all_eq_true, List.contains_eq_mem,
      decide_eq_true_eq] at h
    obtain ⟨E, hEr, hEC⟩ := h
    obtain ⟨C', hC'F, hC'E⟩ := hcov E hEr
    exact .subsumed hC'F fun m hm => (hc m).mpr (hEC m ((hC'E m).mp hm))
  | fuel + 1, cList, C, hc, h => by
    simp only [rawRUPCheck] at h
    split at h
    · rename_i hany
      simp only [List.any_eq_true, List.all_eq_true, List.contains_eq_mem,
        decide_eq_true_eq] at hany
      obtain ⟨E, hEr, hEC⟩ := hany
      obtain ⟨C', hC'F, hC'E⟩ := hcov E hEr
      exact .subsumed hC'F fun m hm => (hc m).mpr (hEC m ((hC'E m).mp hm))
    · split at h
      · simp at h
      · rename_i l hfind
        rw [List.findSome?_eq_some_iff] at hfind
        obtain ⟨l₁, E, l₂, hcl, hEl, _⟩ := hfind
        have hEr : E ∈ rawClauses := by simp [hcl]
        obtain ⟨C', hC'F, hC'E⟩ := hcov E hEr
        have hpred := List.find?_some hEl
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.mem_filter,
          bne_iff_ne] at hpred
        obtain ⟨⟨⟨hnlE, hlC⟩, hnlC⟩, hrest⟩ := hpred
        have hnlC' : Std.Sat.Literal.negate l ∉ C := fun hm => hnlC ((hc _).mp hm)
        have hlC' : l ∉ C := fun hm => hlC ((hc _).mp hm)
        have hnlC'_E : Std.Sat.Literal.negate l ∈ C' := (hC'E _).mpr hnlE
        have hrest' : C'.erase (Std.Sat.Literal.negate l) ⊆ C := by
          intro m hm
          obtain ⟨hne, hmC'⟩ := Clause.mem_erase.mp hm
          exact (hc m).mpr (hrest m ⟨(hC'E m).mp hmC', hne⟩)
        refine .unitProp l hC'F hnlC'_E hlC' hnlC' hrest'
          (isRUP_of_rawRUPCheck allLits hcov (l :: cList) (C := C.insert l hnlC') ?_ h)
        intro m
        rw [Clause.mem_insert, List.mem_cons, hc m]

/-- Computable unit-closure check on raw lists for certifying `¬ IsRUP F C`. -/
private def rawIsUnitClosed {V : Type*} [DecidableEq V] (rawClauses : List (List (Literal V)))
    (allLits : List (Literal V)) (sList : List (Literal V)) : Bool :=
  rawClauses.all (fun E => !(E.all fun m => sList.contains m)) &&
  rawClauses.all (fun E =>
    allLits.all fun l =>
      !(E.contains (Std.Sat.Literal.negate l) &&
        !sList.contains l &&
        !sList.contains (Std.Sat.Literal.negate l) &&
        (E.filter (· != Std.Sat.Literal.negate l)).all fun m => sList.contains m))

private theorem not_isRUP_of_rawIsUnitClosed {V : Type*} [DecidableEq V] {F : CNFFormula V}
    {rawClauses : List (List (Literal V))} (allLits sList : List (Literal V))
    {C : Clause V}
    (hFcov : ∀ E ∈ F, ∃ r ∈ rawClauses, ∀ m, m ∈ E ↔ m ∈ r)
    (hlits : ∀ l : Literal V, l ∈ allLits)
    (hsNoTaut : sList.all (fun l => !sList.contains (Std.Sat.Literal.negate l)) = true)
    (hCS : ∀ m ∈ C, m ∈ sList)
    (hchk : rawIsUnitClosed rawClauses allLits sList = true) :
    ¬ IsRUP F C := by
  let S : Clause V := mkClause sList hsNoTaut
  have hs : ∀ m, m ∈ S ↔ m ∈ sList := fun _ => mem_mkClause
  have hsub : C ⊆ S := fun m hm => (hs m).mpr (hCS m hm)
  simp only [rawIsUnitClosed, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_false, List.mem_filter, bne_iff_ne] at hchk
  refine not_isRUP_of_unitClosed hsub ⟨?_, ?_⟩
  · intro E hE hES
    obtain ⟨r, hr, hEr⟩ := hFcov E hE
    obtain ⟨m, hmr, hmnotS⟩ := hchk.1 r hr
    exact hmnotS ((hs m).mp (hES ((hEr m).mpr hmr)))
  · intro E hE l hnl hl hnlS hrest
    obtain ⟨r, hr, hEr⟩ := hFcov E hE
    have hcase := hchk.2 r hr l (hlits l)
    rcases hcase with ((h1 | h2) | h3) | ⟨m, ⟨hmr, hne⟩, hmnotS⟩
    · exact h1 ((hEr _).mp hnl)
    · exact hl ((hs l).mpr h2)
    · exact hnlS ((hs _).mpr h3)
    · exact hmnotS ((hs m).mp (hrest (Clause.mem_erase.mpr ⟨hne, (hEr m).mpr hmr⟩)))

/-- Compute the unit-propagation closure of `cList` on raw lists. -/
private def rawUPClosure {V : Type*} [DecidableEq V] (clauses : List (List (Literal V)))
    (allLits : List (Literal V)) : ℕ → List (Literal V) → List (Literal V)
  | 0, C => C
  | fuel + 1, C =>
    match clauses.findSome? (fun E =>
      allLits.find? (fun l =>
        E.contains (Std.Sat.Literal.negate l) &&
        !C.contains l &&
        !C.contains (Std.Sat.Literal.negate l) &&
        (E.filter (· != Std.Sat.Literal.negate l)).all fun m => C.contains m)) with
    | none => C
    | some l => rawUPClosure clauses allLits fuel (l :: C)

/-- Transparent test whether an atom equals `.top`. -/
private def atomIsTop {V : Type*} : Atom V → Bool
  | .top => true
  | _ => false

private theorem atomIsTop_eq_true_iff {V : Type*} {a : Atom V} :
    atomIsTop a = true ↔ a = .top := by
  cases a <;> simp [atomIsTop]

/-- Transparent test whether `a = b.comp`, avoiding `instDecidableEqAtom` during `decide`. -/
private def atomIsComp {V : Type*} [DecidableEq V] : Atom V → Atom V → Bool
  | .top, .bot => true
  | .bot, .top => true
  | .lit l₁, .lit l₂ => decide (l₁ = Std.Sat.Literal.negate l₂)
  | _, _ => false

private theorem atomIsComp_eq_true_iff {V : Type*} [DecidableEq V] {a b : Atom V} :
    atomIsComp a b = true ↔ a = b.comp := by
  cases a <;> cases b <;> simp [atomIsComp]

/-- Raw reduct of a literal list `dList` under a literal map `f : Literal V → Atom V`:
returns `none` iff `f` trivializes `dList`, otherwise `some` of the surviving literals. -/
private def rawReduct {V : Type*} [DecidableEq V] (f : Literal V → Atom V)
    (dList : List (Literal V)) : Option (List (Literal V)) :=
  if dList.any (fun l => atomIsTop (f l)) then none
  else if dList.any (fun l => dList.any (fun k => atomIsComp (f l) (f k))) then none
  else some (dList.filterMap fun l => match f l with | .lit m => some m | _ => none)

/-- Computable check of `SatisfiesSRCond F C σ D` on raw lists. -/
private def rawCheckSRCond {V : Type*} [DecidableEq V] (rawClauses : List (List (Literal V)))
    (allLits : List (Literal V)) (fuel : ℕ) (cList : List (Literal V))
    (f : Literal V → Atom V) (dList : List (Literal V)) : Bool :=
  match rawReduct f dList with
  | none => true
  | some rList =>
    if cList.any (fun l => rList.contains (Std.Sat.Literal.negate l)) then true
    else rawRUPCheck rawClauses allLits fuel (cList ++ rList)

private theorem satisfiesSRCond_of_rawCheckSRCond {V : Type*} [DecidableEq V]
    {F : CNFFormula V} {C D : Clause V} {σ : AtomicSubst V}
    {rawClauses : List (List (Literal V))} (allLits : List (Literal V)) (fuel : ℕ)
    (cList dList : List (Literal V)) (f : Literal V → Atom V)
    (hcov : ∀ E ∈ rawClauses, ∃ C' ∈ F, ∀ m, m ∈ C' ↔ m ∈ E)
    (hf : ∀ l, σ (.lit l) = f l)
    (hC : ∀ m, m ∈ C ↔ m ∈ cList)
    (hD : ∀ m, m ∈ D ↔ m ∈ dList)
    (hchk : rawCheckSRCond rawClauses allLits fuel cList f dList = true) :
    SatisfiesSRCond F C σ D := by
  intro hnt hcomp
  unfold rawCheckSRCond at hchk
  cases hred : rawReduct f dList with
  | none =>
    exfalso
    unfold rawReduct at hred
    split at hred
    · rename_i htop
      simp only [List.any_eq_true, atomIsTop_eq_true_iff] at htop
      obtain ⟨l, hl, hfl⟩ := htop
      exact hnt (Or.inl ⟨l, (hD l).mpr hl, (hf l).trans hfl⟩)
    · split at hred
      · rename_i hpair
        simp only [List.any_eq_true, atomIsComp_eq_true_iff] at hpair
        obtain ⟨l, hl, k, hk, hflk⟩ := hpair
        exact hnt (Or.inr ⟨l, (hD l).mpr hl, k, (hD k).mpr hk, by rw [hf l, hf k, hflk]⟩)
      · cases hred
  | some rList =>
    rw [hred] at hchk
    dsimp only at hchk
    have hrList_eq : ∀ m, m ∈ D.reduct σ hnt ↔ m ∈ rList := by
      unfold rawReduct at hred
      split at hred
      · cases hred
      · split at hred
        · cases hred
        · injection hred with hr
          subst hr
          intro m
          rw [Clause.mem_reduct_iff, List.mem_filterMap]
          constructor
          · rintro ⟨l, hlD, hσl⟩
            exact ⟨l, (hD l).mp hlD, by rw [← hf l, hσl]⟩
          · rintro ⟨l, hld, hfm⟩
            cases hfl : f l with
            | top => simp [hfl] at hfm
            | bot => simp [hfl] at hfm
            | lit m' =>
              simp only [hfl, Option.some.injEq] at hfm
              subst hfm
              exact ⟨l, (hD l).mpr hld, (hf l).trans hfl⟩
    split at hchk
    · rename_i hincomp
      exfalso
      simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hincomp
      obtain ⟨l, hlC, hnlr⟩ := hincomp
      exact hcomp l ((hC l).mpr hlC) ((hrList_eq _).mpr hnlr)
    · refine isRUP_of_rawRUPCheck allLits hcov (cList ++ rList) ?_ hchk
      intro m
      rw [Clause.mem_union, List.mem_append, hC m, hrList_eq m]

/-- Batch soundness: verify `SatisfiesSRCond F C σ D` for every `D ∈ G` in a single `decide`. -/
private theorem forall_satisfiesSRCond_of_raw {V : Type*} [DecidableEq V]
    {F G : CNFFormula V} {C : Clause V} {σ : AtomicSubst V}
    {rawF rawG : List (List (Literal V))} (allLits : List (Literal V)) (fuel : ℕ)
    (cList : List (Literal V)) (f : Literal V → Atom V)
    (hFcov : ∀ E ∈ rawF, ∃ C' ∈ F, ∀ m, m ∈ C' ↔ m ∈ E)
    (hGbwd : ∀ D ∈ G, ∃ dList ∈ rawG, ∀ m, m ∈ D ↔ m ∈ dList)
    (hf : ∀ l, σ (.lit l) = f l)
    (hC : ∀ m, m ∈ C ↔ m ∈ cList)
    (hchk : rawG.all (fun dList => rawCheckSRCond rawF allLits fuel cList f dList) = true) :
    ∀ D ∈ G, SatisfiesSRCond F C σ D := by
  intro D hD
  obtain ⟨dList, hdMem, hDd⟩ := hGbwd D hD
  exact satisfiesSRCond_of_rawCheckSRCond allLits fuel cList dList f hFcov hf hC hDd
    (List.all_eq_true.mp hchk dList hdMem)

/-- Computable refutation check of `SatisfiesSRCond F C σ D` via unit-propagation closure. -/
private def rawRefuteSRCond {V : Type*} [DecidableEq V] (rawClauses : List (List (Literal V)))
    (allLits : List (Literal V)) (fuel : ℕ) (cList : List (Literal V))
    (f : Literal V → Atom V) (dList : List (Literal V)) : Bool :=
  match rawReduct f dList with
  | none => false
  | some rList =>
    let u := cList ++ rList
    let s := rawUPClosure rawClauses allLits fuel u
    cList.all (fun l => !rList.contains (Std.Sat.Literal.negate l)) &&
    s.all (fun l => !s.contains (Std.Sat.Literal.negate l)) &&
    u.all (fun m => s.contains m) &&
    rawIsUnitClosed rawClauses allLits s

private theorem not_satisfiesSRCond_of_rawRefute {V : Type*} [DecidableEq V]
    {F : CNFFormula V} {C D : Clause V} {σ : AtomicSubst V}
    {rawClauses : List (List (Literal V))} (allLits : List (Literal V)) (fuel : ℕ)
    (cList dList : List (Literal V)) (f : Literal V → Atom V)
    (hFcov : ∀ E ∈ F, ∃ r ∈ rawClauses, ∀ m, m ∈ E ↔ m ∈ r)
    (hlits : ∀ l : Literal V, l ∈ allLits)
    (hf : ∀ l, σ (.lit l) = f l)
    (hC : ∀ m, m ∈ C ↔ m ∈ cList)
    (hD : ∀ m, m ∈ D ↔ m ∈ dList)
    (hchk : rawRefuteSRCond rawClauses allLits fuel cList f dList = true) :
    ¬ SatisfiesSRCond F C σ D := by
  unfold rawRefuteSRCond at hchk
  cases hred : rawReduct f dList with
  | none => rw [hred] at hchk; simp at hchk
  | some rList =>
    rw [hred] at hchk
    dsimp only at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hcompRaw, hsNoTaut⟩, hsubRaw⟩, huc⟩ := hchk
    have hnt : ¬ σ.Trivializes D := by
      unfold rawReduct at hred
      split at hred
      · cases hred
      · split at hred
        · cases hred
        · rename_i hnotTop hnotPair
          rintro (⟨l, hlD, htop⟩ | ⟨l, hlD, k, hkD, hpair⟩)
          · exact hnotTop (List.any_eq_true.mpr
              ⟨l, (hD l).mp hlD, atomIsTop_eq_true_iff.mpr ((hf l).symm.trans htop)⟩)
          · exact hnotPair (List.any_eq_true.mpr
              ⟨l, (hD l).mp hlD, List.any_eq_true.mpr
                ⟨k, (hD k).mp hkD,
                  atomIsComp_eq_true_iff.mpr (by rw [← hf l, ← hf k]; exact hpair)⟩⟩)
    have hrList_eq : ∀ m, m ∈ D.reduct σ hnt ↔ m ∈ rList := by
      unfold rawReduct at hred
      split at hred
      · cases hred
      · split at hred
        · cases hred
        · injection hred with hr
          subst hr
          intro m
          rw [Clause.mem_reduct_iff, List.mem_filterMap]
          constructor
          · rintro ⟨l, hlD, hσl⟩
            exact ⟨l, (hD l).mp hlD, by rw [← hf l, hσl]⟩
          · rintro ⟨l, hld, hfm⟩
            cases hfl : f l with
            | top => simp [hfl] at hfm
            | bot => simp [hfl] at hfm
            | lit m' =>
              simp only [hfl, Option.some.injEq] at hfm
              subst hfm
              exact ⟨l, (hD l).mpr hld, (hf l).trans hfl⟩
    have hcomp : C.Compatible (D.reduct σ hnt) := by
      intro l hlC hnlRed
      have h1 := List.all_eq_true.mp hcompRaw l ((hC l).mp hlC)
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
      exact h1 ((hrList_eq _).mp hnlRed)
    intro hcond
    refine not_isRUP_of_rawIsUnitClosed allLits
      (rawUPClosure rawClauses allLits fuel (cList ++ rList))
      hFcov hlits hsNoTaut (fun m hm => ?_) huc (hcond hnt hcomp)
    rw [Clause.mem_union, hC m, hrList_eq m] at hm
    have := List.all_eq_true.mp hsubRaw m (List.mem_append.mpr hm)
    simpa [List.contains_eq_mem] using this

/-! ### Example 1 (`main.tex:1037-1064`): Smaller Cores and Shorter Checking Runtime -/

/-- Variables of Example 1 (`main.tex:1037-1064`): `a, b, c, t, u, v, x, y, z`. -/
inductive Ex1Var where
  | a | b | c | t | u | v | x | y | z
deriving DecidableEq

private def ex1AllLits : List (Literal Ex1Var) :=
  [(.a, true), (.a, false), (.b, true), (.b, false), (.c, true), (.c, false),
   (.t, true), (.t, false), (.u, true), (.u, false), (.v, true), (.v, false),
   (.x, true), (.x, false), (.y, true), (.y, false), (.z, true), (.z, false)]

private theorem mem_ex1AllLits (l : Literal Ex1Var) : l ∈ ex1AllLits := by
  rcases l with ⟨w, pol⟩; cases w <;> cases pol <;> decide

private abbrev p1 (w : Ex1Var) : Literal Ex1Var := (w, true)
private abbrev n1 (w : Ex1Var) : Literal Ex1Var := (w, false)

private def ex1MPlainRaw : List (List (Literal Ex1Var)) :=
  [ [p1 .a, n1 .c, p1 .x], [n1 .a, n1 .u, n1 .v, n1 .x], [p1 .c, n1 .u, n1 .v, p1 .x],
    [p1 .a, n1 .x, n1 .y, n1 .z], [p1 .a, n1 .c, n1 .x, p1 .y], [n1 .a, p1 .b, p1 .u],
    [p1 .c, p1 .u], [n1 .u, p1 .y, p1 .z], [n1 .a, n1 .b, n1 .c] ]

private def ex1MBulletRaw : List (List (Literal Ex1Var)) :=
  [ [p1 .c, n1 .x, n1 .z], [n1 .c, n1 .x, p1 .z],
    [p1 .c, n1 .x, n1 .y], [n1 .a, p1 .b, n1 .u, p1 .v, n1 .x] ]

private def ex1DeltaRaw : List (List (Literal Ex1Var)) :=
  [ [p1 .b, n1 .u, p1 .x], [n1 .b, n1 .t, p1 .v, p1 .x, n1 .y],
    [n1 .b, p1 .t, p1 .v, p1 .x, n1 .z], [p1 .t, p1 .v, n1 .y, p1 .z],
    [n1 .t, p1 .v, p1 .y, n1 .z] ]

private def ex1GammaRaw : List (List (Literal Ex1Var)) :=
  [ [n1 .b, p1 .x, n1 .u, p1 .y, n1 .z] ]

/-- Non-highlighted subformula of `M` in Example 1 (`main.tex:1040-1041`). -/
def ex1MPlain : CNFFormula Ex1Var := mkFormula ex1MPlainRaw (by decide)

/-- Highlighted (`•`) subformula of `M` in Example 1 (`main.tex:1041`). -/
def ex1MBullet : CNFFormula Ex1Var := mkFormula ex1MBulletRaw (by decide)

/-- Formula `M` of Example 1 (`main.tex:1038-1042`). -/
def ex1M : CNFFormula Ex1Var := ex1MPlain ∪ ex1MBullet

/-- Formula `Δ` of Example 1 (`main.tex:1043-1046`). -/
def ex1Delta : CNFFormula Ex1Var := mkFormula ex1DeltaRaw (by decide)

/-- Formula `Γ` of Example 1 (`main.tex:1047`). -/
def ex1Gamma : CNFFormula Ex1Var := mkFormula ex1GammaRaw (by decide)

/-- Full formula `F = M ∪ Δ ∪ Γ` of Example 1 (`main.tex:1048`). -/
def ex1F : CNFFormula Ex1Var := ex1M ∪ ex1Delta ∪ ex1Gamma

/-- Clause `C = [x ū]` of Example 1 (`main.tex:1049`). -/
def ex1C : Clause Ex1Var := mkClause [p1 .x, n1 .u] (by decide)

/-- Atomic substitution `σ = {x ↦ ⊤, a ↦ ⊤, v ↦ ⊥, t ↦ ⊤}` of Example 1 (`main.tex:1049`). -/
def ex1Sigma : AtomicSubst Ex1Var :=
  AtomicSubst.ofList [(.x, .top), (.a, .top), (.v, .bot), (.t, .top)]

private def ex1SigmaFn : Literal Ex1Var → Atom Ex1Var
  | (.x, true) => .top | (.x, false) => .bot
  | (.a, true) => .top | (.a, false) => .bot
  | (.v, true) => .bot | (.v, false) => .top
  | (.t, true) => .top | (.t, false) => .bot
  | l => .lit l

private theorem ex1Sigma_eq_fn (l : Literal Ex1Var) : ex1Sigma (.lit l) = ex1SigmaFn l := by
  rcases l with ⟨w, pol⟩; cases w <;> cases pol <;> rfl

private theorem ex1M_fwd :
    ∀ E ∈ ex1MPlainRaw ++ ex1MBulletRaw, ∃ C' ∈ ex1M, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro E hE
  rcases List.mem_append.mp hE with hP | hB
  · obtain ⟨C', hC', heq⟩ := mkFormula_fwd E hP
    exact ⟨C', Finset.mem_union_left _ hC', heq⟩
  · obtain ⟨C', hC', heq⟩ := mkFormula_fwd E hB
    exact ⟨C', Finset.mem_union_right _ hC', heq⟩

private theorem ex1M_bwd :
    ∀ C' ∈ ex1M, ∃ E ∈ ex1MPlainRaw ++ ex1MBulletRaw, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro C' hC'
  rcases Finset.mem_union.mp hC' with hP | hB
  · obtain ⟨E, hE, heq⟩ := mkFormula_bwd C' hP
    exact ⟨E, List.mem_append_left _ hE, heq⟩
  · obtain ⟨E, hE, heq⟩ := mkFormula_bwd C' hB
    exact ⟨E, List.mem_append_right _ hE, heq⟩

private theorem ex1MD_fwd :
    ∀ E ∈ ex1MPlainRaw ++ ex1MBulletRaw ++ ex1DeltaRaw,
      ∃ C' ∈ ex1M ∪ ex1Delta, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro E hE
  rcases List.mem_append.mp hE with hM | hD
  · obtain ⟨C', hC', heq⟩ := ex1M_fwd E hM
    exact ⟨C', Finset.mem_union_left _ hC', heq⟩
  · obtain ⟨C', hC', heq⟩ := mkFormula_fwd E hD
    exact ⟨C', Finset.mem_union_right _ hC', heq⟩

private theorem ex1MD_bwd :
    ∀ C' ∈ ex1M ∪ ex1Delta,
      ∃ E ∈ ex1MPlainRaw ++ ex1MBulletRaw ++ ex1DeltaRaw, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro C' hC'
  rcases Finset.mem_union.mp hC' with hM | hD
  · obtain ⟨E, hE, heq⟩ := ex1M_bwd C' hM
    exact ⟨E, List.mem_append_left _ hE, heq⟩
  · obtain ⟨E, hE, heq⟩ := mkFormula_bwd C' hD
    exact ⟨E, List.mem_append_right _ hE, heq⟩

private theorem ex1F_fwd :
    ∀ E ∈ ex1MPlainRaw ++ ex1MBulletRaw ++ ex1DeltaRaw ++ ex1GammaRaw,
      ∃ C' ∈ ex1F, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro E hE
  rcases List.mem_append.mp hE with hMD | hG
  · obtain ⟨C', hC', heq⟩ := ex1MD_fwd E hMD
    exact ⟨C', Finset.mem_union_left _ hC', heq⟩
  · obtain ⟨C', hC', heq⟩ := mkFormula_fwd E hG
    exact ⟨C', Finset.mem_union_right _ hC', heq⟩

private theorem ex1F_bwd :
    ∀ C' ∈ ex1F,
      ∃ E ∈ ex1MPlainRaw ++ ex1MBulletRaw ++ ex1DeltaRaw ++ ex1GammaRaw, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro C' hC'
  rcases Finset.mem_union.mp hC' with hMD | hG
  · obtain ⟨E, hE, heq⟩ := ex1MD_bwd C' hMD
    exact ⟨E, List.mem_append_left _ hE, heq⟩
  · obtain ⟨E, hE, heq⟩ := mkFormula_bwd C' hG
    exact ⟨E, List.mem_append_right _ hE, heq⟩

/-- **Example 1 (`main.tex:1051`)**: `σ` trivializes `C = [x ū]`. -/
theorem ex1_trivializes_C : ex1Sigma.Trivializes ex1C :=
  Or.inl ⟨p1 .x, mem_mkClause.mpr (by decide), by rfl⟩

/-- **Example 1 (`main.tex:1051-1052`)**:
Every non-highlighted clause of `M` satisfies the SR condition over `M` upon `σ`. -/
theorem ex1_plain_ok_over_M :
    ∀ D ∈ ex1MPlain, SatisfiesSRCond ex1M ex1C ex1Sigma D :=
  forall_satisfiesSRCond_of_raw ex1AllLits 15 [p1 .x, n1 .u] ex1SigmaFn
    ex1M_fwd mkFormula_bwd ex1Sigma_eq_fn (fun _ => mem_mkClause) (by decide)

/-- **Example 1 (`main.tex:1051-1052`)**:
Every highlighted (`•`) clause of `M` fails the SR condition over `M` alone. -/
theorem ex1_bullet_fail_over_M :
    ∀ D ∈ ex1MBullet, ¬ SatisfiesSRCond ex1M ex1C ex1Sigma D := by
  intro D hD
  obtain ⟨dList, hdMem, hDd⟩ := mkFormula_bwd D hD
  have hall : ex1MBulletRaw.all (fun dl =>
      rawRefuteSRCond (ex1MPlainRaw ++ ex1MBulletRaw) ex1AllLits 15
        [p1 .x, n1 .u] ex1SigmaFn dl) = true := by decide
  exact not_satisfiesSRCond_of_rawRefute ex1AllLits 15 [p1 .x, n1 .u] dList ex1SigmaFn
    ex1M_bwd mem_ex1AllLits ex1Sigma_eq_fn (fun _ => mem_mkClause) hDd
    (List.all_eq_true.mp hall dList hdMem)

/-- **Example 1 (`main.tex:1053-1056`)**:
`C` is a WSR clause over `M ∪ Δ` upon `σ` modulo `Δ`. -/
theorem ex1_isWSR_M_union_Delta :
    IsWSR (ex1M ∪ ex1Delta) ex1C ex1Sigma ex1Delta :=
  isWSR_backwards_check (fun hnt _ => (hnt ex1_trivializes_C).elim) <|
    forall_satisfiesSRCond_of_raw ex1AllLits 20 [p1 .x, n1 .u] ex1SigmaFn
      ex1MD_fwd ex1M_bwd ex1Sigma_eq_fn (fun _ => mem_mkClause) (by decide)

/-- **Example 1 (`main.tex:1058-1059`)**:
`C` is NOT an SR clause over `M ∪ Δ` upon `σ`, because `C ∨ [t̄ v y z̄]|_σ` is not RUP over
`M ∪ Δ`. -/
theorem ex1_not_isSR_M_union_Delta :
    ¬ IsSR (ex1M ∪ ex1Delta) ex1C ex1Sigma := by
  intro hsr
  let dList : List (Literal Ex1Var) := [n1 .t, p1 .v, p1 .y, n1 .z]
  let D : Clause Ex1Var := mkClause dList (by decide)
  have hD : D ∈ ex1M ∪ ex1Delta :=
    Finset.mem_union_right _ (mem_mkFormula_of_mem (by decide) (by decide))
  exact not_satisfiesSRCond_of_rawRefute ex1AllLits 20 [p1 .x, n1 .u] dList ex1SigmaFn
    ex1MD_bwd mem_ex1AllLits ex1Sigma_eq_fn (fun _ => mem_mkClause) (fun _ => mem_mkClause)
    (by decide) (hsr.2 D hD)

/-- **Example 1 (`main.tex:1058-1060`)**:
`C` IS an SR clause over the full formula `F = M ∪ Δ ∪ Γ` upon `σ`. -/
theorem ex1_isSR_F : IsSR ex1F ex1C ex1Sigma :=
  ⟨ex1_trivializes_C,
    forall_satisfiesSRCond_of_raw ex1AllLits 20 [p1 .x, n1 .u] ex1SigmaFn
      ex1F_fwd ex1F_bwd ex1Sigma_eq_fn (fun _ => mem_mkClause) (by decide)⟩

/-- **Example 1 (`main.tex:1048, 1055-1056`)**:
`M ∪ Δ` is already unsatisfiable (hence an unsatisfiable core strictly smaller than `F`),
certified by a 4-step WSR refutation starting with `w: C, σ \ Δ` followed by RUP steps
`[c]`, `[a]`, `∅`. -/
theorem ex1_not_satisfiable_M_union_Delta : ¬ (ex1M ∪ ex1Delta).Satisfiable := by
  have hdisj : Disjoint ex1M ex1Delta :=
    disjoint_of_rawDisjoint ex1M_bwd mkFormula_bwd (by decide)
  have hstep1 : (ex1M ∪ ex1Delta).SatEntails (insert ex1C ex1M) := by
    have h := wsr_satEntails ex1_isWSR_M_union_Delta
    have heq : insert ex1C ((ex1M ∪ ex1Delta) \ ex1Delta) = insert ex1C ex1M := by
      rw [Finset.union_sdiff_cancel_right hdisj]
    rwa [heq] at h
  let clC : Clause Ex1Var := Clause.singleton (p1 .c)
  let clA : Clause Ex1Var := Clause.singleton (p1 .a)
  have hMC_cov : ∀ E ∈ [p1 .x, n1 .u] :: (ex1MPlainRaw ++ ex1MBulletRaw),
      ∃ C' ∈ insert ex1C ex1M, ∀ m, m ∈ C' ↔ m ∈ E := by
    intro E hE
    rcases List.mem_cons.mp hE with rfl | htail
    · exact ⟨ex1C, Finset.mem_insert_self _ _, fun _ => mem_mkClause⟩
    · obtain ⟨C', hC', heq⟩ := ex1M_fwd E htail
      exact ⟨C', Finset.mem_insert_of_mem hC', heq⟩
  have hrupC : IsRUP (insert ex1C ex1M) clC :=
    isRUP_of_rawRUPCheck ex1AllLits hMC_cov [p1 .c] (fuel := 15) (by simp [clC]) (by decide)
  have hMCc_cov : ∀ E ∈ [p1 .c] :: [p1 .x, n1 .u] :: (ex1MPlainRaw ++ ex1MBulletRaw),
      ∃ C' ∈ insert clC (insert ex1C ex1M), ∀ m, m ∈ C' ↔ m ∈ E := by
    intro E hE
    rcases List.mem_cons.mp hE with rfl | htail
    · exact ⟨clC, Finset.mem_insert_self _ _, fun _ => by simp [clC]⟩
    · obtain ⟨C', hC', heq⟩ := hMC_cov E htail
      exact ⟨C', Finset.mem_insert_of_mem hC', heq⟩
  have hrupA : IsRUP (insert clC (insert ex1C ex1M)) clA :=
    isRUP_of_rawRUPCheck ex1AllLits hMCc_cov [p1 .a] (fuel := 15) (by simp [clA]) (by decide)
  have hMCca_cov : ∀ E ∈ [p1 .a] :: [p1 .c] :: [p1 .x, n1 .u] :: (ex1MPlainRaw ++ ex1MBulletRaw),
      ∃ C' ∈ insert clA (insert clC (insert ex1C ex1M)), ∀ m, m ∈ C' ↔ m ∈ E := by
    intro E hE
    rcases List.mem_cons.mp hE with rfl | htail
    · exact ⟨clA, Finset.mem_insert_self _ _, fun _ => by simp [clA]⟩
    · obtain ⟨C', hC', heq⟩ := hMCc_cov E htail
      exact ⟨C', Finset.mem_insert_of_mem hC', heq⟩
  have hrupEmpty : IsRUP (insert clA (insert clC (insert ex1C ex1M))) ∅ :=
    isRUP_of_rawRUPCheck ex1AllLits hMCca_cov [] (fuel := 15) (by simp) (by decide)
  intro hsat
  obtain ⟨I, hI⟩ := hstep1 hsat
  have hIc : clC.Sat I := entails_of_isRUP hrupC I hI
  have hI1 : (insert clC (insert ex1C ex1M)).Sat I :=
    (CNFFormula.sat_insert_iff _ _ I).mpr ⟨hIc, hI⟩
  have hIa : clA.Sat I := entails_of_isRUP hrupA I hI1
  have hI2 : (insert clA (insert clC (insert ex1C ex1M))).Sat I :=
    (CNFFormula.sat_insert_iff _ _ I).mpr ⟨hIa, hI1⟩
  exact Clause.not_sat_empty I (entails_of_isRUP hrupEmpty I hI2)

/-- **Example 1 (`main.tex:1048`)**: the full formula `F = M ∪ Δ ∪ Γ` is unsatisfiable. -/
theorem ex1_not_satisfiable_F : ¬ ex1F.Satisfiable :=
  fun ⟨I, hI⟩ => ex1_not_satisfiable_M_union_Delta ⟨I, hI.mono Finset.subset_union_left⟩

/-- **Example 1**: `M` alone is satisfiable (so `Δ` is genuinely needed for unsatisfiability). -/
theorem ex1_satisfiable_M : ex1M.Satisfiable := by
  let I : Ex1Var → Bool := fun
    | .u => true
    | .z => true
    | _ => false
  have hcheck : (ex1MPlainRaw ++ ex1MBulletRaw).all (fun cl =>
      cl.any fun l => Literal.eval I l) = true := by decide
  refine ⟨I, fun D hD => ?_⟩
  obtain ⟨e, he, hDe⟩ := ex1M_bwd D hD
  have hany := List.all_eq_true.mp hcheck e he
  obtain ⟨l, hl, hI⟩ := List.any_eq_true.mp hany
  exact ⟨l, (hDe l).mpr hl, hI⟩

/-! ### Example 2 (`exp:lemmas`, `main.tex:1099-1118`): Interference-Free Interference Lemmas -/

/-- Variables of Example 2 (`main.tex:1099-1118`): `a, b, c, u, v, x, y, z`. -/
inductive Ex2Var where
  | a | b | c | u | v | x | y | z
deriving DecidableEq

private def ex2AllLits : List (Literal Ex2Var) :=
  [(.a, true), (.a, false), (.b, true), (.b, false), (.c, true), (.c, false),
   (.u, true), (.u, false), (.v, true), (.v, false), (.x, true), (.x, false),
   (.y, true), (.y, false), (.z, true), (.z, false)]

private theorem mem_ex2AllLits (l : Literal Ex2Var) : l ∈ ex2AllLits := by
  rcases l with ⟨w, pol⟩; cases w <;> cases pol <;> decide

private abbrev p2 (w : Ex2Var) : Literal Ex2Var := (w, true)
private abbrev n2 (w : Ex2Var) : Literal Ex2Var := (w, false)

private def ex2FRaw : List (List (Literal Ex2Var)) :=
  [ [p2 .a, p2 .b, n2 .x, p2 .y],
    [p2 .a, p2 .b, p2 .x, p2 .y, n2 .z],
    [p2 .a, p2 .b, p2 .x, p2 .z],
    [n2 .a, p2 .u, p2 .v],
    [n2 .c, p2 .u, p2 .v],
    [p2 .a, p2 .c, n2 .b, p2 .y],
    [p2 .a, p2 .c, p2 .b, n2 .y],
    [p2 .c, n2 .b, n2 .y, n2 .z],
    [p2 .c, n2 .b, p2 .x, n2 .y, p2 .z],
    [p2 .c, n2 .b, n2 .x, p2 .z],
    [n2 .u, p2 .v],
    [p2 .u, n2 .v],
    [n2 .u, n2 .v] ]

private def ex2LemmasRaw : List (List (Literal Ex2Var)) :=
  [ [n2 .a, p2 .y, p2 .v], [n2 .a, p2 .y] ]

/-- Formula `F` of Example 2 (`main.tex:1101-1105`). -/
def ex2F : CNFFormula Ex2Var := mkFormula ex2FRaw (by decide)

/-- Target clause `C = [x]` of Example 2 (`main.tex:1106`). -/
def ex2C : Clause Ex2Var := Clause.singleton (p2 .x)

/-- Atomic substitution `σ = {x ↦ ⊤, y ↦ z, z ↦ y}` of Example 2 (`main.tex:1107`). -/
def ex2Sigma : AtomicSubst Ex2Var :=
  AtomicSubst.ofList [(.x, .top), (.y, .lit (p2 .z)), (.z, .lit (p2 .y))]

private def ex2SigmaFn : Literal Ex2Var → Atom Ex2Var
  | (.x, true) => .top | (.x, false) => .bot
  | (.y, pol) => .lit (.z, pol)
  | (.z, pol) => .lit (.y, pol)
  | l => .lit l

private theorem ex2Sigma_eq_fn (l : Literal Ex2Var) : ex2Sigma (.lit l) = ex2SigmaFn l := by
  rcases l with ⟨w, pol⟩; cases w <;> cases pol <;> rfl

/-- First RUP lemma `L₁ = [ā y v]` of Example 2 (`main.tex:1110`). -/
def ex2L1 : Clause Ex2Var := mkClause [n2 .a, p2 .y, p2 .v] (by decide)

/-- Second RUP lemma `L₂ = [ā y]` of Example 2 (`main.tex:1110`). -/
def ex2L2 : Clause Ex2Var := mkClause [n2 .a, p2 .y] (by decide)

/-- Lemma set `L = {L₁, L₂}` of Example 2. -/
def ex2Lemmas : CNFFormula Ex2Var := {ex2L1, ex2L2}

private theorem ex2Lemmas_bwd :
    ∀ C' ∈ ex2Lemmas, ∃ E ∈ ex2LemmasRaw, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro C' hC'
  simp only [ex2Lemmas, Finset.mem_insert, Finset.mem_singleton] at hC'
  rcases hC' with rfl | rfl
  · exact ⟨[n2 .a, p2 .y, p2 .v], List.mem_cons_self, fun _ => mem_mkClause⟩
  · exact ⟨[n2 .a, p2 .y], List.mem_cons_of_mem _ List.mem_cons_self, fun _ => mem_mkClause⟩

private theorem ex2FL_fwd :
    ∀ E ∈ ex2LemmasRaw ++ ex2FRaw, ∃ C' ∈ ex2F ∪ ex2Lemmas, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro E hE
  rcases List.mem_append.mp hE with hL | hF
  · simp only [ex2LemmasRaw, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact ⟨ex2L1, Finset.mem_union_right _ (Finset.mem_insert_self _ _), fun _ => mem_mkClause⟩
    · exact ⟨ex2L2,
        Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        fun _ => mem_mkClause⟩
  · obtain ⟨C', hC', heq⟩ := mkFormula_fwd E hF
    exact ⟨C', Finset.mem_union_left _ hC', heq⟩

private theorem ex2FL_bwd :
    ∀ C' ∈ ex2F ∪ ex2Lemmas, ∃ E ∈ ex2LemmasRaw ++ ex2FRaw, ∀ m, m ∈ C' ↔ m ∈ E := by
  intro C' hC'
  rcases Finset.mem_union.mp hC' with hF | hL
  · obtain ⟨E, hE, heq⟩ := mkFormula_bwd C' hF
    exact ⟨E, List.mem_append_right _ hE, heq⟩
  · obtain ⟨E, hE, heq⟩ := ex2Lemmas_bwd C' hL
    exact ⟨E, List.mem_append_left _ hE, heq⟩

/-- **Example 2 (`main.tex:1106`)**: `C = [x]` is NOT a RUP clause over `F`. -/
theorem ex2_not_isRUP_C : ¬ IsRUP ex2F ex2C := by
  refine not_isRUP_of_rawIsUnitClosed ex2AllLits
    (rawUPClosure ex2FRaw ex2AllLits 15 [p2 .x]) mkFormula_bwd mem_ex2AllLits
    (by decide) ?_ (by decide)
  intro m hm
  have : m = p2 .x := Clause.mem_singleton.mp hm
  subst this; decide

/-- **Example 2 (`main.tex:1107`)**: `σ` trivializes `C = [x]`. -/
theorem ex2_trivializes_C : ex2Sigma.Trivializes ex2C :=
  Or.inl ⟨p2 .x, Clause.mem_singleton.mpr rfl, by rfl⟩

/-- **Example 2 (`main.tex:1108-1109`)**:
`C` is NOT an SR clause over `F` upon `σ`, because
`C ∨ [c b̄ x̄ z]|_σ = [b̄ c x y]` is not a RUP clause over `F`. -/
theorem ex2_not_isSR_F : ¬ IsSR ex2F ex2C ex2Sigma := by
  intro hsr
  let dList : List (Literal Ex2Var) := [p2 .c, n2 .b, n2 .x, p2 .z]
  let D : Clause Ex2Var := mkClause dList (by decide)
  have hD : D ∈ ex2F := mem_mkFormula_of_mem (by decide) (by decide)
  exact not_satisfiesSRCond_of_rawRefute ex2AllLits 15 [p2 .x] dList ex2SigmaFn
    mkFormula_bwd mem_ex2AllLits ex2Sigma_eq_fn (fun m => by simp [ex2C])
    (fun _ => mem_mkClause) (by decide) (hsr.2 D hD)

/-- **Example 2 (`main.tex:1110`)**: `L₁ = [ā y v]` is a RUP clause over `F`. -/
theorem ex2_isRUP_L1 : IsRUP ex2F ex2L1 :=
  isRUP_of_rawRUPCheck ex2AllLits mkFormula_fwd [n2 .a, p2 .y, p2 .v] (fuel := 15)
    (fun _ => mem_mkClause) (by decide)

/-- **Example 2 (`main.tex:1110`)**: `L₂ = [ā y]` is a RUP clause over `F ∪ {L₁}`. -/
theorem ex2_isRUP_L2 : IsRUP (insert ex2L1 ex2F) ex2L2 := by
  have hcov : ∀ E ∈ [n2 .a, p2 .y, p2 .v] :: ex2FRaw,
      ∃ C' ∈ insert ex2L1 ex2F, ∀ m, m ∈ C' ↔ m ∈ E := by
    intro E hE
    rcases List.mem_cons.mp hE with rfl | htail
    · exact ⟨ex2L1, Finset.mem_insert_self _ _, fun _ => mem_mkClause⟩
    · obtain ⟨C', hC', heq⟩ := mkFormula_fwd E htail
      exact ⟨C', Finset.mem_insert_of_mem hC', heq⟩
  exact isRUP_of_rawRUPCheck ex2AllLits hcov [n2 .a, p2 .y] (fuel := 15)
    (fun _ => mem_mkClause) (by decide)

/-- **Example 2 (`main.tex:1113-1114`)**:
`C = [x]` IS a WSR clause over `F ∪ {L₁, L₂}` upon `σ` modulo `{L₁, L₂}`. -/
theorem ex2_isWSR_with_lemmas :
    IsWSR (ex2F ∪ ex2Lemmas) ex2C ex2Sigma ex2Lemmas :=
  isWSR_with_interference_lemmas (fun hnt _ => (hnt ex2_trivializes_C).elim) <|
    forall_satisfiesSRCond_of_raw ex2AllLits 20 [p2 .x] ex2SigmaFn
      ex2FL_fwd mkFormula_bwd ex2Sigma_eq_fn (fun m => by simp [ex2C]) (by decide)

/-- **Example 2 (`main.tex:1113-1114`)**:
Complete 3-step WSR derivation introducing `C = [x]` into `F` using temporary interference
lemmas `L₁`, `L₂` (which are deleted in the third step). -/
theorem ex2_wsrProof_intro_C :
    WSRProof ex2F
      [⟨ex2L1, AtomicSubst.id, ∅⟩, ⟨ex2L2, AtomicSubst.id, ∅⟩, ⟨ex2C, ex2Sigma, ex2Lemmas⟩]
      (insert ex2C ex2F) := by
  refine .cons (isWSR_id_of_isRUP ex2_isRUP_L1 (Finset.empty_subset _)) ?_
  have h1 : (WSRStep.mk ex2L1 AtomicSubst.id ∅).apply ex2F = insert ex2L1 ex2F := by
    simp [WSRStep.apply_mk]
  rw [h1]
  refine .cons (isWSR_id_of_isRUP ex2_isRUP_L2 (Finset.empty_subset _)) ?_
  have h2 : (WSRStep.mk ex2L2 AtomicSubst.id ∅).apply (insert ex2L1 ex2F) = ex2F ∪ ex2Lemmas := by
    simp only [WSRStep.apply_mk, Finset.sdiff_empty, ex2Lemmas]
    ext D
    simp [or_left_comm]
  rw [h2]
  refine .cons ex2_isWSR_with_lemmas ?_
  have hdisj : Disjoint ex2F ex2Lemmas :=
    disjoint_of_rawDisjoint mkFormula_bwd ex2Lemmas_bwd (by decide)
  rw [wsrStep_apply_with_lemmas hdisj]
  exact .nil _

/-- **Example 2 (`main.tex:1115-1116`)**:
`C = [x]` is NOT an SR clause over `F ∪ {L₁, L₂}` upon `σ`, because
`C ∨ L₂|_σ = [ā x z]` is not a RUP clause over `F ∪ {L₁, L₂}`. -/
theorem ex2_not_isSR_with_lemmas :
    ¬ IsSR (ex2F ∪ ex2Lemmas) ex2C ex2Sigma := by
  intro hsr
  have hL2 : ex2L2 ∈ ex2F ∪ ex2Lemmas :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact not_satisfiesSRCond_of_rawRefute ex2AllLits 20 [p2 .x] [n2 .a, p2 .y] ex2SigmaFn
    ex2FL_bwd mem_ex2AllLits ex2Sigma_eq_fn (fun m => by simp [ex2C])
    (fun _ => mem_mkClause) (by decide) (hsr.2 ex2L2 hL2)

end Papers.arxiv_2307_12098
