module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Goldberg, "Verification Of Partial
   Quantifier Elimination", arXiv:2303.14928, https://arxiv.org/abs/2303.14928. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Papers.arxiv_2303_14928.Basic

/-!
# Propositions 1–3 and Boundary-Point Characterization of Clause Redundancy

Formalization of Propositions 1–3, Definitions 10–11, the removability/unremovability remarks,
the invariance of `Y`-unremovable boundary points under conjoining an implied `Y`-formula, and the
Section 5 background theorem on resolution proofs and variable boundary points from Eugene
Goldberg, *"Verification Of Partial Quantifier Elimination"* (`arXiv:2303.14928`).

## Main definitions

* `Papers.arxiv_2303_14928.negClause`: negation `\overline{C}` of a clause as a CNF formula of
  unit clauses (`main.tex:502-505`, `main.tex:620`).
* `Papers.arxiv_2303_14928.IsBoundaryPointOn`, `Papers.arxiv_2303_14928.IsBoundaryPoint`:
  `G`-boundary points of a CNF formula `F` (Definition 10, `def:bnd_pnt`).
* `Papers.arxiv_2303_14928.IsYRemovable`, `Papers.arxiv_2303_14928.IsYUnremovable`:
  `Y`-removable and `Y`-unremovable boundary points (Definition 11, `def:two_kinds_bp`).
* `Papers.arxiv_2303_14928.blockingClause`: the clause over `Y` falsified by a partial
  assignment `q` (`main.tex:545-551`, `main.tex:633-647`).
* `Papers.arxiv_2303_14928.IsVarBoundaryPoint`: boundary point with respect to a single variable
  (Section 5, `main.tex:779-781`).

## Main results

* `Papers.arxiv_2303_14928.implies_of_isPQESolution`: **Proposition 1** (`prop:sol_impl`).
* `Papers.arxiv_2303_14928.isPQESolution_iff`: **Proposition 2** (`prop:main`).
* `Papers.arxiv_2303_14928.implies_iff_forall_not_satisfiable_union_negClause`: SAT-check
  characterization of Proposition 2(a) (`main.tex:502-505`).
* `Papers.arxiv_2303_14928.isRedundant_iff_forall_boundaryPointOn_unremovable` and
  `Papers.arxiv_2303_14928.isRedundant_iff_forall_boundaryPoint_unremovable`: **Proposition 3**
  (`prop:form_red`).
* `Papers.arxiv_2303_14928.exists_clause_eliminating_removable_boundaryPoint` and
  `Papers.arxiv_2303_14928.not_implies_of_unremovable_boundaryPoint`: elimination of
  `Y`-removable boundary points and non-eliminability of `Y`-unremovable ones (`main.tex:543-555`).
* `Papers.arxiv_2303_14928.isUnremovableBoundaryPoint_union_iff`: `F` and `F ∧ H` share the
  exact same `Y`-unremovable `G`-boundary points (`main.tex:672-674`, `main.tex:721-724`).
* `Papers.arxiv_2303_14928.not_empty_mem_of_isProofWithout_of_isVarBoundaryPoint`: every
  resolution refutation of an unsatisfiable formula with a boundary point w.r.t. `x` resolves on
  `x` (Section 5, `main.tex:782-785`).
-/

public section

namespace Papers.arxiv_2303_14928

open Cslib.Logic.PL Cslib.BitString

variable {V : Type*} [DecidableEq V]

/-! ### Proposition 1 and Proposition 2 (`prop:sol_impl`, `prop:main`) -/

/-- **Proposition 1 (`prop:sol_impl`, `main.tex:472-477`, `main.tex:829-845`)**: if `H` is a
solution to the PQE problem `∃ X [F] ≡ H ∧ ∃ X [F \ G]`, then `F` implies `H`. -/
theorem implies_of_isPQESolution {X : Finset V} {F G H : Formula V}
    (hsol : IsPQESolution X F G H) : Implies F H :=
  implies_iff.2 fun σ hF ↦ ((isPQESolution_iff_eval.1 hsol σ).1 (exSat_of_sat hF)).1

/-- Intermediate equivalence from the Appendix proof of Proposition 1 (`main.tex:840-843`): a PQE
solution `H` satisfies `H ∧ ∃ X [F] ≡ ∃ X [F]`. -/
theorem and_ex_equiv_ex_of_isPQESolution {X : Finset V} {F G H : Formula V}
    (hsol : IsPQESolution X F G H) :
    (PEFormula.and (.cnf H) (.ex X F)).Equiv (.ex X F) := by
  rw [PEFormula.equiv_iff_eval]
  intro σ
  have heq := isPQESolution_iff_eval.1 hsol σ
  simp only [PEFormula.eval_and, PEFormula.eval_cnf, PEFormula.eval_ex]
  constructor
  · exact And.right
  · intro hF
    exact ⟨(heq.1 hF).1, hF⟩

/-- **Proposition 2 (`prop:main`, `main.tex:491-500`, `main.tex:849-896`)**: a quantifier-free
formula `H(Y)` (with `formulaVars H` disjoint from `X`) is a solution to the PQE problem of taking
`G` out of `∃ X [F]` if and only if (a) `F` implies `H` and (b) `G` is redundant in `H ∧ ∃ X [F]`.
-/
theorem isPQESolution_iff {X : Finset V} {F G H : Formula V}
    (hH : Disjoint (formulaVars H) X) :
    IsPQESolution X F G H ↔ Implies F H ∧ IsRedundantWith X F G H := by
  constructor
  · intro hsol
    refine ⟨implies_of_isPQESolution hsol, isRedundantWith_iff_eval.2 fun σ ↦ ?_⟩
    have heq := isPQESolution_iff_eval.1 hsol σ
    tauto
  · rintro ⟨himp, hred⟩
    rw [isPQESolution_iff_eval]
    have hred' := isRedundantWith_iff_eval.1 hred
    intro σ
    constructor
    · intro hExF
      obtain ⟨τ, hτ, hFτ⟩ := exSat_iff.1 hExF
      have hHτ : H.Sat τ := himp.apply hFτ
      have hHσ : H.Sat σ := (sat_congr fun v hv ↦ hτ v (Finset.disjoint_left.1 hH hv)).1 hHτ
      exact ⟨hHσ, exSat_of_subset Finset.sdiff_subset (exSat_iff.2 ⟨τ, hτ, hFτ⟩)⟩
    · intro hRHS
      exact ((hred' σ).2 hRHS).2

/-! ### Negation of a clause and SAT reduction for Proposition 2(a) -/

/-- The negation `\overline{C}` of a clause `C`, represented as the CNF formula of unit clauses
`{ {l.negate} | l ∈ C }` (`main.tex:502-505`, `main.tex:620`). -/
@[expose]
def negClause (C : SetClause V) : Formula V :=
  C.image fun l ↦ {l.negate}

/-- An assignment `σ` satisfies `negClause C` iff it falsifies every literal of `C`. -/
theorem sat_negClause_iff (C : SetClause V) (σ : V → Bool) :
    (negClause C).Sat σ ↔ ∀ l ∈ C, σ l.1 = !l.2 := by
  simp only [ClauseSet.Sat, negClause, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Finset.mem_singleton, exists_eq_left]
  refine forall₂_congr fun l _ ↦ ?_
  cases l with | mk v b =>
  simp [Std.Sat.Literal.negate]

/-- A partial assignment `q` satisfies `negClause C` iff it falsifies the clause `C`. -/
theorem formulaSat_negClause_iff (q : PartialAssignment V) (C : SetClause V) :
    FormulaSat q (negClause C) ↔ ClauseFalsified q C := by
  simp only [formulaSat_iff, negClause, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, clauseSat_iff, Finset.mem_singleton, exists_eq_left,
    clauseFalsified_iff]
  refine forall₂_congr fun l _ ↦ ?_
  cases l with | mk v b =>
  simp [literalSat_iff, literalFalsified_iff, Std.Sat.Literal.negate]

/-- The variables of `negClause C` coincide with `clauseVars C`. -/
@[simp]
theorem formulaVars_negClause (C : SetClause V) :
    formulaVars (negClause C) = clauseVars C := by
  ext v
  simp only [mem_formulaVars, negClause, Finset.mem_image, mem_clauseVars]
  constructor
  · rintro ⟨_, ⟨⟨u, a⟩, hmem, rfl⟩, b, hb⟩
    simp only [Finset.mem_singleton, Std.Sat.Literal.negate, Prod.mk.injEq] at hb
    exact ⟨a, hb.1 ▸ hmem⟩
  · rintro ⟨b, hb⟩
    refine ⟨{(v, !b)}, ⟨(v, b), hb, rfl⟩, !b, ?_⟩
    simp

/-- `F` implies a single clause `C` iff `F ∧ \overline{C}` is unsatisfiable (`main.tex:504-505`).
-/
theorem implies_singleton_iff_not_satisfiable_union_negClause (F : Formula V) (C : SetClause V) :
    Implies F {C} ↔ ¬ Satisfiable (F ∪ negClause C) := by
  rw [implies_iff, satisfiable_iff]
  simp only [sat_union_iff, sat_negClause_iff, not_exists, not_and]
  refine forall_congr' fun σ ↦ imp_congr_right fun _ ↦ ?_
  simp only [ClauseSet.Sat, Finset.mem_singleton, forall_eq, not_forall, exists_prop]
  refine exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
  cases σ l.1 <;> cases l.2 <;> simp

/-- SAT-based check for Proposition 2(a) (`main.tex:502-505`, `main.tex:591-594`): `F` implies `H`
iff `F ∧ \overline{C}` is unsatisfiable for every clause `C ∈ H`. -/
theorem implies_iff_forall_not_satisfiable_union_negClause (F H : Formula V) :
    Implies F H ↔ ∀ C ∈ H, ¬ Satisfiable (F ∪ negClause C) := by
  constructor
  · intro himp C hC
    refine (implies_singleton_iff_not_satisfiable_union_negClause F C).1 (implies_iff.2 ?_)
    intro σ hF D hD
    rw [Finset.mem_singleton.1 hD]
    exact himp.apply hF C hC
  · intro hall
    refine implies_iff.2 fun σ hF C hC ↦ ?_
    have hsingle := (implies_singleton_iff_not_satisfiable_union_negClause F C).2 (hall C hC)
    exact hsingle.apply hF C (Finset.mem_singleton_self C)

/-! ### Boundary points, removability, and Proposition 3 (`def:bnd_pnt`, `def:two_kinds_bp`,
`prop:form_red`) -/

/-- A partial assignment `p` is a **`G`-boundary point** of `F` over variable domain `S` if `p` is
a full assignment to `S` that falsifies `G` and satisfies `F \ G` (Definition 10, `def:bnd_pnt`).
-/
def IsBoundaryPointOn (S : Finset V) (F G : Formula V) (p : PartialAssignment V) : Prop :=
  IsFullAssignmentOn S p ∧ FormulaFalsified p G ∧ FormulaSat p (F \ G)

/-- A partial assignment `p` is a **`G`-boundary point** of `F` if `p` is a full assignment to
`formulaVars F` that falsifies `G` and satisfies `F \ G` (Definition 10, `def:bnd_pnt`). -/
def IsBoundaryPoint (F G : Formula V) (p : PartialAssignment V) : Prop :=
  IsBoundaryPointOn (formulaVars F) F G p

/-- A `G`-boundary point `p` of `F(X,Y)` is **`Y`-removable** if the cofactor `F_y` (where `y` is
the restriction of `p` to unquantified variables, i.e., `p.unassign X`) is unsatisfiable
(Definition 11, `def:two_kinds_bp`). -/
def IsYRemovable (X : Finset V) (F : Formula V) (p : PartialAssignment V) : Prop :=
  ¬ Satisfiable (formulaCofactor F (p.unassign X))

/-- A `G`-boundary point `p` of `F(X,Y)` is **`Y`-unremovable** if the cofactor `F_y` (where `y`
is `p.unassign X`) is satisfiable (Definition 11, `def:two_kinds_bp`). -/
def IsYUnremovable (X : Finset V) (F : Formula V) (p : PartialAssignment V) : Prop :=
  Satisfiable (formulaCofactor F (p.unassign X))

/-- Semantic characterization of `IsBoundaryPointOn`. -/
theorem isBoundaryPointOn_iff {S : Finset V} {F G : Formula V} {p : PartialAssignment V} :
    IsBoundaryPointOn S F G p ↔
      IsFullAssignmentOn S p ∧ FormulaFalsified p G ∧ FormulaSat p (F \ G) :=
  Iff.rfl

/-- Semantic characterization of `IsBoundaryPoint`. -/
theorem isBoundaryPoint_iff {F G : Formula V} {p : PartialAssignment V} :
    IsBoundaryPoint F G p ↔ IsBoundaryPointOn (formulaVars F) F G p :=
  Iff.rfl

/-- Semantic characterization of `IsYRemovable`. -/
theorem isYRemovable_iff {X : Finset V} {F : Formula V} {p : PartialAssignment V} :
    IsYRemovable X F p ↔ ¬ Satisfiable (formulaCofactor F (p.unassign X)) :=
  Iff.rfl

/-- Semantic characterization of `IsYUnremovable`. -/
theorem isYUnremovable_iff {X : Finset V} {F : Formula V} {p : PartialAssignment V} :
    IsYUnremovable X F p ↔ Satisfiable (formulaCofactor F (p.unassign X)) :=
  Iff.rfl

/-- `Y`-removability is the negation of `Y`-unremovability. -/
theorem isYRemovable_iff_not_isYUnremovable (X : Finset V) (F : Formula V)
    (p : PartialAssignment V) : IsYRemovable X F p ↔ ¬ IsYUnremovable X F p :=
  Iff.rfl

/-- For any full assignment `p` on a domain `S ⊇ formulaVars F` agreeing with `σ`, `p` is
`Y`-unremovable for `F` iff `σ` satisfies `∃ X [F]`. -/
theorem isYUnremovable_iff_exSat {S X : Finset V} {F : Formula V} (hF : formulaVars F ⊆ S)
    {p : PartialAssignment V} (hp : IsFullAssignmentOn S p) {σ : V → Bool} (hσ : p.Agrees σ) :
    IsYUnremovable X F p ↔ ExSat X F σ := by
  rw [IsYUnremovable, satisfiable_formulaCofactor_iff, exSat_iff]
  constructor
  · rintro ⟨τ, hτ, hFτ⟩
    refine ⟨fun v ↦ if v ∈ X then τ v else σ v, fun v hv ↦ by simp [hv], ?_⟩
    refine (sat_congr fun v hv ↦ ?_).1 hFτ
    by_cases hvX : v ∈ X
    · simp [hvX]
    · simp only [hvX, ↓reduceIte]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hp.isSome_of_mem (hF hv))
      have hqu : p.unassign X v = some b := by simpa [hvX] using hb
      rw [hτ v b hqu, hσ v b hb]
  · rintro ⟨τ, hτ, hFτ⟩
    refine ⟨τ, ?_, hFτ⟩
    intro v b hv
    by_cases hvX : v ∈ X
    · simp [hvX] at hv
    · simp only [PartialAssignment.unassign_of_notMem hvX] at hv
      rw [hτ v hvX, hσ v b hv]

/-- Characterization of `IsBoundaryPointOn` for `restrictAssignment S σ` when `S` covers
`formulaVars F` and `formulaVars G`. -/
theorem isBoundaryPointOn_restrictAssignment_iff {S : Finset V} {F G : Formula V}
    (hF : formulaVars F ⊆ S) (hG : formulaVars G ⊆ S) (σ : V → Bool) :
    IsBoundaryPointOn S F G (restrictAssignment S σ) ↔ ¬ G.Sat σ ∧ (F \ G).Sat σ := by
  have hfull := isFullAssignmentOn_restrictAssignment S σ
  have hag := agrees_restrictAssignment S σ
  have hdomG : ∀ v ∈ formulaVars G, (restrictAssignment S σ v).isSome :=
    fun v hv ↦ hfull.isSome_of_mem (hG hv)
  have hdomFG : ∀ v ∈ formulaVars (F \ G), (restrictAssignment S σ v).isSome :=
    fun v hv ↦ hfull.isSome_of_mem (hF (formulaVars_sdiff_subset F G hv))
  simp only [IsBoundaryPointOn, hfull, true_and,
    formulaFalsified_iff_not_sat hdomG hag, formulaSat_iff_sat hdomFG hag]

/-- For a single clause `C`, `p` is a `{C}`-boundary point of `F` on `S` iff `p` is a full
assignment on `S` satisfying `(F \ {C}) ∪ negClause C` (`main.tex:618-621`). -/
theorem isBoundaryPointOn_singleton_iff {S : Finset V} {F : Formula V} {C : SetClause V}
    {p : PartialAssignment V} :
    IsBoundaryPointOn S F {C} p ↔
      IsFullAssignmentOn S p ∧ FormulaSat p ((F \ {C}) ∪ negClause C) := by
  simp only [IsBoundaryPointOn, formulaFalsified_iff, Finset.mem_singleton, exists_eq_left,
    formulaSat_union_iff, formulaSat_negClause_iff, and_comm]

/-- **Proposition 3 (`prop:form_red`, `main.tex:560-565`, `main.tex:900-931`)**, general domain
form for `F(X,Y)`: for `formulaVars F ⊆ X ∪ Y` and `G ⊆ F`, the clause set `G` is redundant in
`∃ X [F]` iff every `G`-boundary point of `F` on `X ∪ Y` is `Y`-unremovable. -/
theorem isRedundant_iff_forall_boundaryPointOn_unremovable {X Y : Finset V} {F G : Formula V}
    (hF : formulaVars F ⊆ X ∪ Y) (hGF : G ⊆ F) :
    IsRedundant X F G ↔
      ∀ p : PartialAssignment V, IsBoundaryPointOn (X ∪ Y) F G p → IsYUnremovable X F p := by
  have hG : formulaVars G ⊆ X ∪ Y := (formulaVars_subset_of_subset hGF).trans hF
  rw [isRedundant_iff_eval]
  constructor
  · intro hred p hbp
    rcases hbp with ⟨hfull, _, hFG⟩
    let σ : V → Bool := p.fill (fun _ ↦ false)
    have hag : p.Agrees σ := PartialAssignment.agrees_fill p _
    have hdomFG : ∀ v ∈ formulaVars (F \ G), (p v).isSome :=
      fun v hv ↦ hfull.isSome_of_mem (hF (formulaVars_sdiff_subset F G hv))
    have hsatFG : (F \ G).Sat σ := (formulaSat_iff_sat hdomFG hag).1 hFG
    have hExF : ExSat X F σ := (hred σ).2 (exSat_of_sat hsatFG)
    exact (isYUnremovable_iff_exSat hF hfull hag).2 hExF
  · intro hall σ
    constructor
    · exact exSat_of_subset Finset.sdiff_subset
    · intro hExFG
      obtain ⟨τ, hτ, hFGτ⟩ := exSat_iff.1 hExFG
      by_cases hGτ : G.Sat τ
      · refine exSat_iff.2 ⟨τ, hτ, fun C hC ↦ ?_⟩
        by_cases hCG : C ∈ G
        · exact hGτ C hCG
        · exact hFGτ C (Finset.mem_sdiff.2 ⟨hC, hCG⟩)
      · let p := restrictAssignment (X ∪ Y) τ
        have hbp : IsBoundaryPointOn (X ∪ Y) F G p :=
          (isBoundaryPointOn_restrictAssignment_iff hF hG τ).2 ⟨hGτ, hFGτ⟩
        have hunrem : IsYUnremovable X F p := hall p hbp
        have hExτ : ExSat X F τ :=
          (isYUnremovable_iff_exSat hF (isFullAssignmentOn_restrictAssignment (X ∪ Y) τ)
            (agrees_restrictAssignment (X ∪ Y) τ)).1 hunrem
        obtain ⟨τ', hτ', hFτ'⟩ := exSat_iff.1 hExτ
        exact exSat_iff.2 ⟨τ', fun v hvX ↦ (hτ' v hvX).trans (hτ v hvX), hFτ'⟩

/-- **Proposition 3 (`prop:form_red`, `main.tex:560-565`, `main.tex:900-931`)**, canonical
`formulaVars F` form matching Definition 10: for `G ⊆ F`, `G` is redundant in `∃ X [F]` iff every
`G`-boundary point of `F` is `Y`-unremovable. -/
theorem isRedundant_iff_forall_boundaryPoint_unremovable {X : Finset V} {F G : Formula V}
    (hGF : G ⊆ F) :
    IsRedundant X F G ↔
      ∀ p : PartialAssignment V, IsBoundaryPoint F G p → IsYUnremovable X F p := by
  have hF : formulaVars F ⊆ formulaVars F := Finset.Subset.rfl
  have hG : formulaVars G ⊆ formulaVars F := formulaVars_subset_of_subset hGF
  rw [isRedundant_iff_eval]
  constructor
  · intro hred p hbp
    rcases hbp with ⟨hfull, _, hFG⟩
    let σ : V → Bool := p.fill (fun _ ↦ false)
    have hag : p.Agrees σ := PartialAssignment.agrees_fill p _
    have hdomFG : ∀ v ∈ formulaVars (F \ G), (p v).isSome :=
      fun v hv ↦ hfull.isSome_of_mem (formulaVars_sdiff_subset F G hv)
    have hsatFG : (F \ G).Sat σ := (formulaSat_iff_sat hdomFG hag).1 hFG
    exact (isYUnremovable_iff_exSat hF hfull hag).2 ((hred σ).2 (exSat_of_sat hsatFG))
  · intro hall σ
    constructor
    · exact exSat_of_subset Finset.sdiff_subset
    · intro hExFG
      obtain ⟨τ, hτ, hFGτ⟩ := exSat_iff.1 hExFG
      by_cases hGτ : G.Sat τ
      · refine exSat_iff.2 ⟨τ, hτ, fun C hC ↦ ?_⟩
        by_cases hCG : C ∈ G
        · exact hGτ C hCG
        · exact hFGτ C (Finset.mem_sdiff.2 ⟨hC, hCG⟩)
      · let p := restrictAssignment (formulaVars F) τ
        have hbp : IsBoundaryPoint F G p :=
          (isBoundaryPointOn_restrictAssignment_iff hF hG τ).2 ⟨hGτ, hFGτ⟩
        have hExτ : ExSat X F τ :=
          (isYUnremovable_iff_exSat hF (isFullAssignmentOn_restrictAssignment (formulaVars F) τ)
            (agrees_restrictAssignment (formulaVars F) τ)).1 (hall p hbp)
        obtain ⟨τ', hτ', hFτ'⟩ := exSat_iff.1 hExτ
        exact exSat_iff.2 ⟨τ', fun v hvX ↦ (hτ' v hvX).trans (hτ v hvX), hFτ'⟩

/-- Corollary for Proposition 2(b) (`main.tex:567-569`): when `H(Y)` has `formulaVars H ⊆ Y`,
`Disjoint X Y`, `formulaVars F ⊆ X ∪ Y`, `G ⊆ F`, and every clause of `G` is quantified, `G` is
redundant in `H ∧ ∃ X [F]` iff every `G`-boundary point of `F ∧ H` is `Y`-unremovable. -/
theorem isRedundantWith_iff_forall_boundaryPointOn_unremovable
    {X Y : Finset V} {F G H : Formula V}
    (hXY : Disjoint X Y) (hF : formulaVars F ⊆ X ∪ Y) (hH : formulaVars H ⊆ Y)
    (hGF : G ⊆ F) (hGq : ∀ C ∈ G, IsQuantifiedClause X C) :
    IsRedundantWith X F G H ↔
      ∀ p : PartialAssignment V, IsBoundaryPointOn (X ∪ Y) (F ∪ H) G p →
        IsYUnremovable X (F ∪ H) p := by
  have hHX : Disjoint (formulaVars H) X := Finset.disjoint_of_subset_left hH hXY.symm
  have hGH : Disjoint G H := disjoint_of_forall_isQuantifiedClause hGq hHX
  have hFH : formulaVars (F ∪ H) ⊆ X ∪ Y := by
    rw [formulaVars_union]
    exact Finset.union_subset hF (hH.trans Finset.subset_union_right)
  rw [isRedundantWith_iff_isRedundant_union hHX hGH]
  exact isRedundant_iff_forall_boundaryPointOn_unremovable hFH
    (hGF.trans Finset.subset_union_left)

/-! ### Blocking clauses and the meaning of `Y`-removable vs `Y`-unremovable (`main.tex:543-555`)
-/

/-- The **blocking (or plugging) clause** over `Y` falsified by partial assignment `q`: it contains
`(v, !b)` for every `v ∈ Y` with `q v = some b` (`main.tex:547-550`, `main.tex:633-647`). -/
@[expose]
def blockingClause (Y : Finset V) (q : PartialAssignment V) : SetClause V :=
  (assignedVars Y q).image fun v ↦ (v, !(q v).getD false)

/-- Membership characterization of `blockingClause Y q`. -/
theorem mem_blockingClause {Y : Finset V} {q : PartialAssignment V} {l : Literal V} :
    l ∈ blockingClause Y q ↔ l.1 ∈ Y ∧ q l.1 = some !l.2 := by
  simp only [blockingClause, Finset.mem_image, mem_assignedVars]
  constructor
  · rintro ⟨v, ⟨hvY, hqs⟩, rfl⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hqs
    simp [hvY, hb]
  · rintro ⟨hvY, hql⟩
    refine ⟨l.1, ⟨hvY, by simp [hql]⟩, ?_⟩
    cases l with | mk v b =>
    simp [hql]

/-- Every variable of `blockingClause Y q` belongs to `Y`. -/
theorem clauseVars_blockingClause_subset (Y : Finset V) (q : PartialAssignment V) :
    clauseVars (blockingClause Y q) ⊆ Y := by
  intro v hv
  obtain ⟨b, hb⟩ := mem_clauseVars.1 hv
  exact (mem_blockingClause.1 hb).1

/-- `q` falsifies `blockingClause Y q`. -/
theorem clauseFalsified_blockingClause (Y : Finset V) (q : PartialAssignment V) :
    ClauseFalsified q (blockingClause Y q) :=
  fun _ hl ↦ (mem_blockingClause.1 hl).2

/-- A total assignment `σ` satisfies `{blockingClause Y q}` iff `σ` disagrees with `q` on some
assigned variable of `Y`. In particular, when `IsAssignmentOn Y q`, it satisfies the blocking
clause iff `¬ q.Agrees σ`. -/
theorem sat_singleton_blockingClause_iff {Y : Finset V} {q : PartialAssignment V}
    (hq : IsAssignmentOn Y q) (σ : V → Bool) :
    ({blockingClause Y q} : Formula V).Sat σ ↔ ¬ q.Agrees σ := by
  simp only [ClauseSet.Sat, Finset.mem_singleton, forall_eq, mem_blockingClause,
    PartialAssignment.Agrees, not_forall]
  constructor
  · rintro ⟨⟨v, b⟩, ⟨_, hqv⟩, hσv⟩
    exact ⟨v, !b, hqv, by cases b <;> simpa using hσv⟩
  · rintro ⟨v, b, hqv, hne⟩
    refine ⟨(v, !b), ⟨hq.mem_of_isSome (by simp [hqv]), by simpa using hqv⟩, ?_⟩
    cases hσ : σ v <;> cases b <;> simp_all

/-- **Eliminability of `Y`-removable boundary points (`main.tex:543-551`)**: if `p` is a
`Y`-removable `G`-boundary point of `F(X,Y)` (where every clause of `G` is quantified), then
`C = blockingClause Y (p.unassign X)` depends only on `Y`, is falsified by `p.unassign X`, is
implied by `F`, and adding `C` to `F` eliminates `p` as a `G`-boundary point. -/
theorem exists_clause_eliminating_removable_boundaryPoint
    {X Y : Finset V} {F G : Formula V} {p : PartialAssignment V}
    (hXY : Disjoint X Y) (hGq : ∀ C ∈ G, IsQuantifiedClause X C)
    (hbp : IsBoundaryPointOn (X ∪ Y) F G p) (hrem : IsYRemovable X F p) :
    ∃ C : SetClause V,
      clauseVars C ⊆ Y ∧
      ClauseFalsified (p.unassign X) C ∧
      Implies F {C} ∧
      ¬ IsBoundaryPointOn (X ∪ Y) (insert C F) G p := by
  let y := p.unassign X
  let C := blockingClause Y y
  have hyFull : IsFullAssignmentOn Y y := isFullAssignmentOn_unassign hXY hbp.1
  have hyOn : IsAssignmentOn Y y := hyFull.isAssignmentOn
  have hvarsC : clauseVars C ⊆ Y := clauseVars_blockingClause_subset Y y
  have hCfals : ClauseFalsified y C := clauseFalsified_blockingClause Y y
  have hCnotG : C ∉ G := by
    intro hCG
    obtain ⟨l, hl, hlX⟩ := isQuantifiedClause_iff.1 (hGq C hCG)
    have hlY : l.1 ∈ Y := hvarsC (mem_clauseVars.2 ⟨l.2, hl⟩)
    exact Finset.disjoint_left.1 hXY hlX hlY
  refine ⟨C, hvarsC, hCfals, implies_iff.2 ?_, ?_⟩
  · intro σ hFσ
    rw [sat_singleton_blockingClause_iff hyOn σ]
    intro hyσ
    exact hrem ((satisfiable_formulaCofactor_iff F y).2 ⟨σ, hyσ, hFσ⟩)
  · rintro ⟨_, _, hsat⟩
    have hCmem : C ∈ insert C F \ G :=
      Finset.mem_sdiff.2 ⟨Finset.mem_insert_self C F, hCnotG⟩
    have hCsat : ClauseSat p C := hsat C hCmem
    have hCfals_p : ClauseFalsified p C := hCfals.of_extends (unassign_extends_left p X)
    exact not_clauseSat_and_clauseFalsified hCsat hCfals_p

/-- **Non-eliminability of `Y`-unremovable boundary points (`main.tex:551-554`)**: if `p` is a
`Y`-unremovable `G`-boundary point of `F`, then no clause `C(Y)` falsified by `p.unassign X` is
implied by `F`. -/
theorem not_implies_of_unremovable_boundaryPoint {X : Finset V} {F : Formula V}
    {p : PartialAssignment V} (hunrem : IsYUnremovable X F p)
    {C : SetClause V} (hCfals : ClauseFalsified (p.unassign X) C) :
    ¬ Implies F {C} := by
  intro himp
  obtain ⟨τ, hτ, hFτ⟩ := (satisfiable_formulaCofactor_iff F (p.unassign X)).1 hunrem
  obtain ⟨l, hl, hσl⟩ := himp.apply hFτ C (Finset.mem_singleton_self C)
  have hfl : τ l.1 = !l.2 := hτ l.1 (!l.2) (hCfals l hl)
  rw [hσl] at hfl
  cases hl2 : l.2 <;> simp [hl2] at hfl

/-! ### Invariance of `Y`-unremovable boundary points under `F ∧ H` (`main.tex:672-674`,
`main.tex:721-724`) -/

/-- **Invariance of `Y`-unremovable boundary points (`main.tex:672-674`, `main.tex:721-724`)**:
when `F` implies `H(Y)` and every clause of `G` is quantified, `F` and `F ∧ H` have the exact
same `Y`-unremovable `G`-boundary points. -/
theorem isUnremovableBoundaryPoint_union_iff {X Y : Finset V} {F G H : Formula V}
    (hXY : Disjoint X Y) (hH : formulaVars H ⊆ Y)
    (himp : Implies F H) (hGq : ∀ C ∈ G, IsQuantifiedClause X C) (p : PartialAssignment V) :
    (IsBoundaryPointOn (X ∪ Y) (F ∪ H) G p ∧ IsYUnremovable X (F ∪ H) p) ↔
      (IsBoundaryPointOn (X ∪ Y) F G p ∧ IsYUnremovable X F p) := by
  have hHX : Disjoint (formulaVars H) X := Finset.disjoint_of_subset_left hH hXY.symm
  have hGH : Disjoint G H := disjoint_of_forall_isQuantifiedClause hGq hHX
  have hsdiff : (F ∪ H) \ G = (F \ G) ∪ H := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hCF | hCH, hCG⟩
      · exact Or.inl ⟨hCF, hCG⟩
      · exact Or.inr hCH
    · rintro (⟨hCF, hCG⟩ | hCH)
      · exact ⟨Or.inl hCF, hCG⟩
      · exact ⟨Or.inr hCH, fun hCG ↦ Finset.disjoint_left.1 hGH hCG hCH⟩
  constructor
  · rintro ⟨⟨hfull, hGfals, hFHGsat⟩, hunremFH⟩
    rw [hsdiff, formulaSat_union_iff] at hFHGsat
    refine ⟨⟨hfull, hGfals, hFHGsat.1⟩, ?_⟩
    obtain ⟨τ, hτ, hFHτ⟩ := (satisfiable_formulaCofactor_iff (F ∪ H) (p.unassign X)).1 hunremFH
    exact (satisfiable_formulaCofactor_iff F (p.unassign X)).2
      ⟨τ, hτ, (sat_union_iff F H τ).1 hFHτ |>.1⟩
  · rintro ⟨⟨hfull, hGfals, hFGsat⟩, hunremF⟩
    obtain ⟨τ, hτ, hFτ⟩ := (satisfiable_formulaCofactor_iff F (p.unassign X)).1 hunremF
    have hHτ : H.Sat τ := himp.apply hFτ
    have hHsat_p : FormulaSat p H := by
      have hdomH : ∀ v ∈ formulaVars H, (p v).isSome :=
        fun v hv ↦ hfull.isSome_of_mem (Finset.mem_union_right X (hH hv))
      have hag : p.Agrees (p.fill (fun _ ↦ false)) := PartialAssignment.agrees_fill p _
      rw [formulaSat_iff_sat hdomH hag]
      refine (sat_congr fun v hv ↦ ?_).1 hHτ
      have hvY : v ∈ Y := hH hv
      have hvX : v ∉ X := Finset.disjoint_right.1 hXY hvY
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hdomH v hv)
      have hqu : p.unassign X v = some b := by simpa [hvX] using hb
      rw [hτ v b hqu, hag v b hb]
    refine ⟨⟨hfull, hGfals, ?_⟩, ?_⟩
    · rw [hsdiff, formulaSat_union_iff]
      exact ⟨hFGsat, hHsat_p⟩
    · exact (satisfiable_formulaCofactor_iff (F ∪ H) (p.unassign X)).2
        ⟨τ, hτ, (sat_union_iff F H τ).2 ⟨hFτ, hHτ⟩⟩

/-! ### Section 5 background theorem: variable boundary points and resolution proofs
(`main.tex:779-785`) -/

/-- A total assignment `σ` is a **boundary point with respect to a variable `x`** of a CNF formula
`φ` if every clause of `φ` falsified by `σ` contains a literal of `x` (Section 5,
`main.tex:779-781`). -/
def IsVarBoundaryPoint (φ : CNF V) (x : V) (σ : V → Bool) : Prop :=
  ∀ c ∈ φ, c.eval σ = false → ∃ b : Bool, (x, b) ∈ c

omit [DecidableEq V] in
/-- Semantic characterization of `IsVarBoundaryPoint`. -/
theorem isVarBoundaryPoint_iff {φ : CNF V} {x : V} {σ : V → Bool} :
    IsVarBoundaryPoint φ x σ ↔ ∀ c ∈ φ, c.eval σ = false → ∃ b : Bool, (x, b) ∈ c :=
  Iff.rfl

/-- Predicate stating that a resolution proof `ls` from `φ` avoids resolving on variable `x`. -/
inductive IsProofWithout (φ : CNF V) (x : V) : List (Clause V) → Prop
  /-- The empty proof. -/
  | nil : IsProofWithout φ x []
  /-- Adding a clause of `φ`. -/
  | mem {ls : List (Clause V)} {c : Clause V} (h : IsProofWithout φ x ls) (hc : c ∈ φ) :
      IsProofWithout φ x (c :: ls)
  /-- Resolving two earlier clauses on a variable `u ≠ x`. -/
  | resolvent {ls : List (Clause V)} {c₁ c₂ : Clause V} (u : V) (hux : u ≠ x)
      (h : IsProofWithout φ x ls) (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls)
      (hu₁ : (u, true) ∈ c₁) (hu₂ : (u, false) ∈ c₂) :
      IsProofWithout φ x (c₁.resolvent c₂ u :: ls)

/-- Every proof avoiding resolutions on `x` is a valid `Cslib.Logic.PL.CNF.IsProof`. -/
theorem IsProofWithout.isProof {φ : CNF V} {x : V} {ls : List (Clause V)}
    (h : IsProofWithout φ x ls) : φ.IsProof ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem hc
  | resolvent u _ _ h₁ h₂ hu₁ hu₂ ih => exact ih.resolvent u h₁ h₂ hu₁ hu₂

/-- **Section 5 background theorem (`main.tex:782-785`)**: if `φ` has a boundary point `σ` with
respect to variable `x`, then no resolution refutation of `φ` can avoid resolving on `x` (i.e.,
every resolution proof of unsatisfiability of `φ` must contain a resolution step on `x`). -/
theorem not_empty_mem_of_isProofWithout_of_isVarBoundaryPoint {φ : CNF V} {x : V} {σ : V → Bool}
    (hbp : IsVarBoundaryPoint φ x σ) {ls : List (Clause V)} (h : IsProofWithout φ x ls) :
    [] ∉ ls := by
  have hinv : ∀ c ∈ ls, c.eval σ = false → ∃ b : Bool, (x, b) ∈ c := by
    induction h with
    | nil =>
      intro c hc
      exact absurd hc List.not_mem_nil
    | mem _ hc ih =>
      intro d hd hfalse
      rcases List.mem_cons.1 hd with rfl | hd'
      · exact hbp d hc hfalse
      · exact ih d hd' hfalse
    | @resolvent ls c₁ c₂ u hux _ h₁ h₂ _ _ ih =>
      intro d hd hfalse
      rcases List.mem_cons.1 hd with rfl | hd'
      · by_cases hc₁ : c₁.eval σ = true
        · by_cases hc₂ : c₂.eval σ = true
          · exfalso
            have hres := Clause.eval_resolvent u hc₁ hc₂
            rw [hres] at hfalse
            exact Bool.noConfusion hfalse
          · have hc₂f : c₂.eval σ = false := Bool.eq_false_iff.2 hc₂
            obtain ⟨b, hb⟩ := ih c₂ h₂ hc₂f
            refine ⟨b, Clause.mem_resolvent.2 (Or.inr ⟨hb, ?_⟩)⟩
            intro heq
            exact hux (Prod.mk.inj heq).1.symm
        · have hc₁f : c₁.eval σ = false := Bool.eq_false_iff.2 hc₁
          obtain ⟨b, hb⟩ := ih c₁ h₁ hc₁f
          refine ⟨b, Clause.mem_resolvent.2 (Or.inl ⟨hb, ?_⟩)⟩
          intro heq
          exact hux (Prod.mk.inj heq).1.symm
      · exact ih d hd' hfalse
  intro hnil
  obtain ⟨b, hb⟩ := hinv [] hnil (Clause.eval_nil σ)
  exact List.not_mem_nil hb

end Papers.arxiv_2303_14928

end
