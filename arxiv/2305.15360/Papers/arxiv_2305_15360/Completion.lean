module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "On Program Completion,
   with an Application to the Sum and Product Puzzle", arXiv:2305.15360,
   https://arxiv.org/abs/2305.15360. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15360.Semantics
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Natural Completion (`NCOMP`) and Fandinno et al. Completion (`COMP`)

This module formalizes Section 3.1 ("Replacing variables"), Section 3.2 ("Completed definitions",
including arithmetic completed definitions), Section 3.3 ("Natural completion"), and Section 5.1
("Review: Completion according to Fandinno et al.") of Vladimir Lifschitz, *On Program Completion,
with an Application to the Sum and Product Puzzle* (`arXiv:2305.15360`).

## Main definitions

* `Papers.arxiv_2305_15360.IsValidRename`, `canonicalRename`, `renameTerm`, `renameArg`,
  `renameAtom`, `renameComp`, `renameBodyElem`, `renameBody`: variable replacement $f_R$ mapping
  critical variables to pairwise distinct integer variables.
* `Papers.arxiv_2305_15360.completedDef`, `arithCompletedDef`, `ncomp`: completed definitions,
  arithmetic completed definitions, and natural completion $\mathrm{NCOMP}(\Pi)$.
* `Papers.arxiv_2305_15360.valTerm`, `valArg`, `valArgs`, `valInterval`, `tauBBodyElem`,
  `tauBBody`, `fandinnoRuleFormula`, `fandinnoCompletedDef`, `comp`: the Fandinno et al.
  translation $\mathrm{val}$, $\tau^B$, and completion $\mathrm{COMP}(\Pi)$.

## Main results

* `Papers.arxiv_2305_15360.completedDef_entails_arithCompletedDef`: every model of a completed
  definition satisfies the corresponding arithmetic completed definition (Section 3.2).
* `Papers.arxiv_2305_15360.arithCompletedDef_not_entails_completedDef`: the converse fails on
  the paper's running example `even(2 * X) ← X = -10..10` (Section 3.2, formulas (c1) and (arcomp)).
-/

public section

namespace Papers.arxiv_2305_15360

universe u v w

/-! ### Fresh Integer Variables -/

/-- Strict upper bound on indices of a list of integer variables. -/
@[expose]
def freshIntVarIdx (is : List IntVar) : ℕ :=
  is.foldl (fun acc v => max acc (v.idx + 1)) 0

private theorem le_foldl_max_int (acc : ℕ) (is : List IntVar) :
    acc ≤ is.foldl (fun a v => max a (v.idx + 1)) acc := by
  induction is generalizing acc with
  | nil => exact le_refl acc
  | cons v vs ih =>
    exact le_trans (le_max_left acc (v.idx + 1)) (ih (max acc (v.idx + 1)))

private theorem lt_foldl_max_int_of_mem (acc : ℕ) {is : List IntVar} {v : IntVar} (hv : v ∈ is) :
    v.idx < is.foldl (fun a w => max a (w.idx + 1)) acc := by
  induction is generalizing acc with
  | nil => cases hv
  | cons w ws ih =>
    rcases List.mem_cons.mp hv with rfl | hws
    · exact Nat.lt_of_succ_le (le_trans (le_max_right acc (v.idx + 1)) (le_foldl_max_int _ ws))
    · exact ih (max acc (w.idx + 1)) hws

/-- Any integer variable with index at least `freshIntVarIdx is` is absent from `is`. -/
theorem not_mem_of_freshIntVarIdx_le {is : List IntVar} {i : IntVar}
    (hi : freshIntVarIdx is ≤ i.idx) : i ∉ is := by
  intro hmem
  exact Nat.not_lt_of_ge hi (lt_foldl_max_int_of_mem 0 hmem)

@[simp] theorem freshIntVarIdx_nil : freshIntVarIdx [] = 0 := rfl

private theorem foldl_max_int_eq (acc : ℕ) (is : List IntVar) :
    is.foldl (fun a v => max a (v.idx + 1)) acc = max acc (freshIntVarIdx is) := by
  induction is generalizing acc with
  | nil => simp [freshIntVarIdx]
  | cons v vs ih =>
    simp only [freshIntVarIdx, List.foldl_cons, max_eq_right (Nat.zero_le _)]
    rw [ih, ih (v.idx + 1), max_assoc]

@[simp] theorem freshIntVarIdx_cons (v : IntVar) (vs : List IntVar) :
    freshIntVarIdx (v :: vs) = max (v.idx + 1) (freshIntVarIdx vs) := by
  simp only [freshIntVarIdx, List.foldl_cons, max_eq_right (Nat.zero_le _)]
  exact foldl_max_int_eq (v.idx + 1) vs

/-- A canonical list of `n` pairwise distinct integer variables starting at `base`. -/
@[expose]
def intVarBlock (base n : ℕ) : List IntVar :=
  (List.range n).map (fun k => ⟨base + k⟩)

/-- Length of `intVarBlock base n`. -/
@[simp]
theorem length_intVarBlock (base n : ℕ) : (intVarBlock base n).length = n := by
  simp [intVarBlock]

/-- Elements of `intVarBlock base n` are pairwise distinct. -/
theorem nodup_intVarBlock (base n : ℕ) : (intVarBlock base n).Nodup := by
  unfold intVarBlock
  refine List.Nodup.map ?_ List.nodup_range
  intro a b h
  have h' : base + a = base + b := congrArg IntVar.idx h
  omega

/-- Every variable in `intVarBlock (freshIntVarIdx is) n` is absent from `is`. -/
theorem not_mem_of_mem_intVarBlock_fresh {is : List IntVar} {n : ℕ} {i : IntVar}
    (hi : i ∈ intVarBlock (freshIntVarIdx is) n) : i ∉ is := by
  simp only [intVarBlock, List.mem_map, List.mem_range] at hi
  rcases hi with ⟨k, _, rfl⟩
  exact not_mem_of_freshIntVarIdx_le (Nat.le_add_right _ _)

/-! ### Variable Replacement $f_R$ (Section 3.1) -/

/-- A variable renaming `f : GenVar → IntVar` is valid for rule `R` if it maps the critical
variables of `R` to pairwise distinct integer variables. -/
@[expose]
def IsValidRename {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar) : Prop :=
  ∀ x ∈ R.criticalVars, ∀ y ∈ R.criticalVars, f x = f y → x = y

/-- Canonical globally injective renaming sending general variable `⟨k⟩` to integer variable `⟨k⟩`.
-/
@[expose]
def canonicalRename (x : GenVar) : IntVar :=
  ⟨x.idx⟩

/-- `canonicalRename` is globally injective. -/
theorem canonicalRename_injective : Function.Injective canonicalRename := by
  intro x y h
  ext
  exact congrArg IntVar.idx h

/-- `canonicalRename` is valid for every regular rule. -/
theorem isValidRename_canonical {Sym : Type u} (R : RegularRule Sym) :
    IsValidRename R canonicalRename :=
  fun _ _ _ _ h => canonicalRename_injective h

/-- Replace every general variable in a regular term with its integer-variable image under `f`,
yielding an `IntTerm`. Used inside arithmetic operations and interval comparisons where all
occurring variables are critical. -/
@[expose]
def renameIntTerm (f : GenVar → IntVar) : RegularTerm → IntTerm
  | .num n => .num n
  | .var x => .var (f x)
  | .binOp op t₁ t₂ => .binOp op (renameIntTerm f t₁) (renameIntTerm f t₂)

/-- Apply $f_R$ to a regular term given the list `crit` of critical variables. -/
@[expose]
def renameTerm {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar) :
    RegularTerm → GenTerm Sym
  | .num n => .ofInt (.num n)
  | .var x => if x ∈ crit then .ofInt (.var (f x)) else .var x
  | .binOp op t₁ t₂ => .ofInt (.binOp op (renameIntTerm f t₁) (renameIntTerm f t₂))

/-- If every variable of `t` is in `crit`, then `renameTerm crit f t` is an integer term. -/
theorem renameTerm_eq_ofInt {Sym : Type u} {crit : List GenVar} {f : GenVar → IntVar}
    {t : RegularTerm} (ht : ∀ x ∈ t.vars, x ∈ crit) :
    (renameTerm crit f t : GenTerm Sym) = .ofInt (renameIntTerm f t) := by
  cases t with
  | num n => rfl
  | var x =>
    have hx : x ∈ crit := ht x (by simp)
    simp [renameTerm, renameIntTerm, hx]
  | binOp op t₁ t₂ => rfl

/-- Apply $f_R$ to a regular argument (symbolic constant or regular term). -/
@[expose]
def renameArg {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar) :
    RegularArg Sym → GenTerm Sym
  | .sym c => .sym c
  | .term t => renameTerm crit f t

/-- Apply $f_R$ to a regular atom $p(\mathbf{t})$. -/
@[expose]
def renameAtom {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar) (a : RegularAtom Sym) :
    Formula Sym :=
  .atom a.pred (a.args.map (renameArg crit f))

/-- Apply $f_R$ to a regular comparison (Section 3.1). -/
@[expose]
def renameComp {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar) :
    RegularComparison Sym → Formula Sym
  | .cmp op a₁ a₂ => Formula.ofCmpOp op (renameArg crit f a₁) (renameArg crit f a₂)
  | .interval t₁ t₂ t₃ =>
    .conj (.cmp .le (renameTerm crit f t₂) (renameTerm crit f t₁))
      (.cmp .le (renameTerm crit f t₁) (renameTerm crit f t₃))

/-- Apply $f_R$ to a body element (Section 3.1). -/
@[expose]
def renameBodyElem {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar) :
    BodyElem Sym → Formula Sym
  | .posAtom a => renameAtom crit f a
  | .negAtom a => .neg (renameAtom crit f a)
  | .comp c => renameComp crit f c

/-- Apply $f_R$ to a rule body $B_1 \land B_2 \land \cdots$ (Section 3.1). -/
@[expose]
def renameBody {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (body : List (BodyElem Sym)) : Formula Sym :=
  Formula.bigAnd (body.map (renameBodyElem crit f))

/-! ### Free-Variable Characterization of $f_R$ -/

/-- Integer variables of `renameIntTerm f t` are the images of variables of `t`. -/
theorem mem_intVars_renameIntTerm_iff {f : GenVar → IntVar} {t : RegularTerm} {i : IntVar} :
    i ∈ (renameIntTerm f t).intVars ↔ ∃ x ∈ t.vars, f x = i := by
  induction t with
  | num _ => simp [renameIntTerm]
  | var x => simp [renameIntTerm, eq_comm]
  | binOp _ t₁ t₂ ih₁ ih₂ =>
    simp only [renameIntTerm, IntTerm.intVars_binOp, RegularTerm.vars_binOp, List.mem_append,
      ih₁, ih₂]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨x, Or.inl hx, rfl⟩
      · exact ⟨x, Or.inr hx, rfl⟩
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩

/-- General variables occurring in `renameTerm crit f t` are non-critical variables of `t`. -/
theorem mem_genVars_renameTerm {Sym : Type u} {crit : List GenVar} {f : GenVar → IntVar}
    {t : RegularTerm} {x : GenVar}
    (hx : x ∈ (renameTerm (Sym := Sym) crit f t).genVars) :
    x ∈ t.vars ∧ x ∉ crit := by
  cases t with
  | num _ => simp [renameTerm] at hx
  | var y =>
    simp only [renameTerm] at hx
    split at hx
    · simp at hx
    · simp only [GenTerm.genVars_var, List.mem_singleton] at hx
      subst hx
      exact ⟨by simp, by assumption⟩
  | binOp _ _ _ => simp [renameTerm] at hx

/-- Integer variables occurring in `renameTerm crit f t` come from critical variables of `t`
(assuming all arithmetic-scoped variables of `t` lie in `crit`). -/
theorem mem_intVars_renameTerm {Sym : Type u} {crit : List GenVar} {f : GenVar → IntVar}
    {t : RegularTerm} (hcrit : ∀ y ∈ t.arithVars, y ∈ crit) {i : IntVar}
    (hi : i ∈ (renameTerm (Sym := Sym) crit f t).intVars) :
    ∃ x ∈ t.vars, x ∈ crit ∧ f x = i := by
  cases t with
  | num _ => simp [renameTerm] at hi
  | var y =>
    simp only [renameTerm] at hi
    split at hi
    · simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
      exact ⟨y, by simp, by assumption, hi.symm⟩
    · simp at hi
  | binOp op t₁ t₂ =>
    simp only [renameTerm, GenTerm.intVars_ofInt, IntTerm.intVars_binOp, List.mem_append,
      mem_intVars_renameIntTerm_iff] at hi
    rcases hi with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · have hmem : x ∈ (RegularTerm.binOp op t₁ t₂).arithVars := by
        simp [hx]
      exact ⟨x, RegularTerm.mem_vars_of_mem_arithVars hmem, hcrit x hmem, rfl⟩
    · have hmem : x ∈ (RegularTerm.binOp op t₁ t₂).arithVars := by
        simp [hx]
      exact ⟨x, RegularTerm.mem_vars_of_mem_arithVars hmem, hcrit x hmem, rfl⟩

/-- General variables of `renameArg crit f a` are non-critical variables of `a`. -/
theorem mem_genVars_renameArg {Sym : Type u} {crit : List GenVar} {f : GenVar → IntVar}
    {a : RegularArg Sym} {x : GenVar} (hx : x ∈ (renameArg crit f a).genVars) :
    x ∈ a.vars ∧ x ∉ crit := by
  cases a with
  | sym _ => simp [renameArg] at hx
  | term t => exact mem_genVars_renameTerm hx

/-- Integer variables of `renameArg crit f a` come from critical variables of `a`. -/
theorem mem_intVars_renameArg {Sym : Type u} {crit : List GenVar} {f : GenVar → IntVar}
    {a : RegularArg Sym} (hcrit : ∀ y ∈ a.arithVars, y ∈ crit) {i : IntVar}
    (hi : i ∈ (renameArg crit f a).intVars) :
    ∃ x ∈ a.vars, x ∈ crit ∧ f x = i := by
  cases a with
  | sym _ => simp [renameArg] at hi
  | term t => exact mem_intVars_renameTerm hcrit hi

/-- Free general variables of `Formula.ofCmpOp`. -/
theorem freeGenVars_ofCmpOp {Sym : Type u} (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    (Formula.ofCmpOp op t₁ t₂).freeGenVars = t₁.genVars ++ t₂.genVars := by
  cases op <;> rfl

/-- Free integer variables of `Formula.ofCmpOp`. -/
theorem freeIntVars_ofCmpOp {Sym : Type u} (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    (Formula.ofCmpOp op t₁ t₂).freeIntVars = t₁.intVars ++ t₂.intVars := by
  cases op <;> rfl

/-- Free general variables of `bigAnd`. -/
theorem mem_freeGenVars_bigAnd_iff {Sym : Type u} {φs : List (Formula Sym)} {x : GenVar} :
    x ∈ (Formula.bigAnd φs).freeGenVars ↔ ∃ φ ∈ φs, x ∈ φ.freeGenVars := by
  induction φs with
  | nil => simp
  | cons φ φs ih =>
    simp [ih]

/-- Free integer variables of `bigAnd`. -/
theorem mem_freeIntVars_bigAnd_iff {Sym : Type u} {φs : List (Formula Sym)} {i : IntVar} :
    i ∈ (Formula.bigAnd φs).freeIntVars ↔ ∃ φ ∈ φs, i ∈ φ.freeIntVars := by
  induction φs with
  | nil => simp
  | cons φ φs ih =>
    simp [ih]

/-- Free general variables of `tupleEq ts us` come from `ts` or `us`. -/
theorem mem_freeGenVars_tupleEq {Sym : Type u} {ts us : List (GenTerm Sym)} {x : GenVar}
    (hx : x ∈ (Formula.tupleEq ts us).freeGenVars) :
    (∃ t ∈ ts, x ∈ t.genVars) ∨ (∃ u ∈ us, x ∈ u.genVars) := by
  induction ts generalizing us with
  | nil => simp at hx
  | cons t ts ih =>
    cases us with
    | nil => simp at hx
    | cons u us =>
      simp only [Formula.tupleEq_cons_cons, Formula.freeGenVars_conj, Formula.freeGenVars_eq,
        List.mem_append] at hx
      rcases hx with (hxt | hxu) | hrest
      · exact Or.inl ⟨t, List.mem_cons_self, hxt⟩
      · exact Or.inr ⟨u, List.mem_cons_self, hxu⟩
      · rcases ih hrest with ⟨t', ht', hx'⟩ | ⟨u', hu', hx'⟩
        · exact Or.inl ⟨t', List.mem_cons_of_mem _ ht', hx'⟩
        · exact Or.inr ⟨u', List.mem_cons_of_mem _ hu', hx'⟩

/-- No critical variable occurs free in `renameBodyElem crit f b`. -/
theorem mem_freeGenVars_renameBodyElem {Sym : Type u} {crit : List GenVar} {f : GenVar → IntVar}
    {b : BodyElem Sym} {x : GenVar} (hx : x ∈ (renameBodyElem crit f b).freeGenVars) :
    x ∈ b.vars ∧ x ∉ crit := by
  cases b with
  | posAtom a =>
    simp only [renameBodyElem, renameAtom, Formula.freeGenVars_atom, List.mem_flatMap,
      List.mem_map] at hx
    rcases hx with ⟨_, ⟨arg, harg, rfl⟩, hxarg⟩
    rcases mem_genVars_renameArg hxarg with ⟨hv, hnc⟩
    exact ⟨RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hv⟩, hnc⟩
  | negAtom a =>
    simp only [renameBodyElem, renameAtom, Formula.freeGenVars_neg, Formula.freeGenVars_atom,
      List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, ⟨arg, harg, rfl⟩, hxarg⟩
    rcases mem_genVars_renameArg hxarg with ⟨hv, hnc⟩
    exact ⟨RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hv⟩, hnc⟩
  | comp c =>
    cases c with
    | cmp op a₁ a₂ =>
      simp only [renameBodyElem, renameComp, freeGenVars_ofCmpOp, List.mem_append] at hx
      rcases hx with h1 | h2
      · rcases mem_genVars_renameArg h1 with ⟨hv, hnc⟩
        exact ⟨by simp [hv], hnc⟩
      · rcases mem_genVars_renameArg h2 with ⟨hv, hnc⟩
        exact ⟨by simp [hv], hnc⟩
    | interval t₁ t₂ t₃ =>
      simp only [renameBodyElem, renameComp, Formula.freeGenVars_conj, Formula.freeGenVars_cmp,
        List.mem_append] at hx
      rcases hx with (h2 | h1) | (h1 | h3)
      · rcases mem_genVars_renameTerm h2 with ⟨hv, hnc⟩
        exact ⟨by simp [hv], hnc⟩
      · rcases mem_genVars_renameTerm h1 with ⟨hv, hnc⟩
        exact ⟨by simp [hv], hnc⟩
      · rcases mem_genVars_renameTerm h1 with ⟨hv, hnc⟩
        exact ⟨by simp [hv], hnc⟩
      · rcases mem_genVars_renameTerm h3 with ⟨hv, hnc⟩
        exact ⟨by simp [hv], hnc⟩

/-- No critical variable occurs free in `renameBody crit f body`. -/
theorem mem_freeGenVars_renameBody {Sym : Type u} {crit : List GenVar} {f : GenVar → IntVar}
    {body : List (BodyElem Sym)} {x : GenVar} (hx : x ∈ (renameBody crit f body).freeGenVars) :
    (∃ b ∈ body, x ∈ b.vars) ∧ x ∉ crit := by
  simp only [renameBody, mem_freeGenVars_bigAnd_iff, List.mem_map] at hx
  rcases hx with ⟨_, ⟨b, hb, rfl⟩, hxb⟩
  rcases mem_freeGenVars_renameBodyElem hxb with ⟨hv, hnc⟩
  exact ⟨⟨b, hb, hv⟩, hnc⟩

/-- Every free integer variable of `renameBodyElem crit f b` is `f x` for some `x ∈ crit`. -/
theorem mem_freeIntVars_renameBodyElem {Sym : Type u} {crit : List GenVar} {f : GenVar → IntVar}
    {b : BodyElem Sym} (hcrit : ∀ y ∈ b.criticalVars, y ∈ crit) {i : IntVar}
    (hi : i ∈ (renameBodyElem crit f b).freeIntVars) :
    ∃ x ∈ b.vars, x ∈ crit ∧ f x = i := by
  cases b with
  | posAtom a =>
    simp only [renameBodyElem, renameAtom, Formula.freeIntVars_atom, List.mem_flatMap,
      List.mem_map] at hi
    rcases hi with ⟨_, ⟨arg, harg, rfl⟩, hiarg⟩
    have hca : ∀ y ∈ arg.arithVars, y ∈ crit := fun y hy =>
      hcrit y (RegularAtom.mem_arithVars_iff.mpr ⟨arg, harg, hy⟩)
    rcases mem_intVars_renameArg hca hiarg with ⟨x, hxv, hxc, hfx⟩
    exact ⟨x, RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hxv⟩, hxc, hfx⟩
  | negAtom a =>
    simp only [renameBodyElem, renameAtom, Formula.freeIntVars_neg, Formula.freeIntVars_atom,
      List.mem_flatMap, List.mem_map] at hi
    rcases hi with ⟨_, ⟨arg, harg, rfl⟩, hiarg⟩
    have hca : ∀ y ∈ arg.arithVars, y ∈ crit := fun y hy =>
      hcrit y (RegularAtom.mem_arithVars_iff.mpr ⟨arg, harg, hy⟩)
    rcases mem_intVars_renameArg hca hiarg with ⟨x, hxv, hxc, hfx⟩
    exact ⟨x, RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hxv⟩, hxc, hfx⟩
  | comp c =>
    cases c with
    | cmp op a₁ a₂ =>
      simp only [renameBodyElem, renameComp, freeIntVars_ofCmpOp, List.mem_append] at hi
      rcases hi with h1 | h2
      · have hca : ∀ y ∈ a₁.arithVars, y ∈ crit := fun y hy =>
          hcrit y (by simp [hy])
        rcases mem_intVars_renameArg hca h1 with ⟨x, hxv, hxc, hfx⟩
        exact ⟨x, by simp [hxv], hxc, hfx⟩
      · have hca : ∀ y ∈ a₂.arithVars, y ∈ crit := fun y hy =>
          hcrit y (by simp [hy])
        rcases mem_intVars_renameArg hca h2 with ⟨x, hxv, hxc, hfx⟩
        exact ⟨x, by simp [hxv], hxc, hfx⟩
    | interval t₁ t₂ t₃ =>
      simp only [renameBodyElem, renameComp, Formula.freeIntVars_conj, Formula.freeIntVars_cmp,
        List.mem_append] at hi
      have h1 : ∀ y ∈ t₁.arithVars, y ∈ crit := fun y hy =>
        hcrit y (by simp [RegularTerm.mem_vars_of_mem_arithVars hy])
      have h2 : ∀ y ∈ t₂.arithVars, y ∈ crit := fun y hy =>
        hcrit y (by simp [RegularTerm.mem_vars_of_mem_arithVars hy])
      have h3 : ∀ y ∈ t₃.arithVars, y ∈ crit := fun y hy =>
        hcrit y (by simp [RegularTerm.mem_vars_of_mem_arithVars hy])
      rcases hi with (hi2 | hi1) | (hi1 | hi3)
      · rcases mem_intVars_renameTerm h2 hi2 with ⟨x, hxv, hxc, hfx⟩
        exact ⟨x, by simp [hxv], hxc, hfx⟩
      · rcases mem_intVars_renameTerm h1 hi1 with ⟨x, hxv, hxc, hfx⟩
        exact ⟨x, by simp [hxv], hxc, hfx⟩
      · rcases mem_intVars_renameTerm h1 hi1 with ⟨x, hxv, hxc, hfx⟩
        exact ⟨x, by simp [hxv], hxc, hfx⟩
      · rcases mem_intVars_renameTerm h3 hi3 with ⟨x, hxv, hxc, hfx⟩
        exact ⟨x, by simp [hxv], hxc, hfx⟩

/-- Every free integer variable of `renameBody R.criticalVars f R.body` is `f x` for some
critical variable `x` of `R`. -/
theorem mem_freeIntVars_renameBody {Sym : Type u} {R : RegularRule Sym} {f : GenVar → IntVar}
    {i : IntVar} (hi : i ∈ (renameBody R.criticalVars f R.body).freeIntVars) :
    ∃ x ∈ R.criticalVars, f x = i := by
  simp only [renameBody, mem_freeIntVars_bigAnd_iff, List.mem_map] at hi
  rcases hi with ⟨_, ⟨b, hb, rfl⟩, hib⟩
  have hcrit : ∀ y ∈ b.criticalVars, y ∈ R.criticalVars := fun y hy =>
    RegularRule.mem_criticalVars_iff.mpr (Or.inr ⟨b, hb, hy⟩)
  rcases mem_freeIntVars_renameBodyElem hcrit hib with ⟨x, _, hxc, hfx⟩
  exact ⟨x, hxc, hfx⟩

/-! ### Completed Definitions, Arithmetic Completed Definitions, and `NCOMP` (Sections 3.2–3.3) -/

/-- The head predicate symbol of a rule head, or `none` for a constraint. -/
@[expose]
def RuleHead.headPredSym {Sym : Type u} : RuleHead Sym → Option (PredSym Sym)
  | .basic a => some a.predSym
  | .choice a => some a.predSym
  | .constraint => none

/-- The head predicate symbol of a regular rule, or `none` for a constraint. -/
@[expose]
def RegularRule.headPredSym {Sym : Type u} (R : RegularRule Sym) : Option (PredSym Sym) :=
  R.head.headPredSym

/-- The definition of predicate symbol `ps` in program `prog` (Section 3.2): all basic or choice
rules of `prog` whose head predicate symbol is `ps`. -/
noncomputable def RegularProgram.definitionOf {Sym : Type u} (prog : RegularProgram Sym)
    (ps : PredSym Sym) : List (RegularRule Sym) :=
  prog.filter (fun R => @decide (R.headPredSym = some ps) (Classical.propDecidable _))

/-- Membership characterization for `RegularProgram.definitionOf`. -/
@[simp]
theorem RegularProgram.mem_definitionOf_iff {Sym : Type u} {prog : RegularProgram Sym}
    {ps : PredSym Sym} {R : RegularRule Sym} :
    R ∈ prog.definitionOf ps ↔ R ∈ prog ∧ R.headPredSym = some ps := by
  simp [RegularProgram.definitionOf]

/-- Non-critical general variables of a rule `R`. -/
@[expose]
def RegularRule.nonCritVars {Sym : Type u} (R : RegularRule Sym) : List GenVar :=
  R.vars.filter (fun x => !(x ∈ R.criticalVars))

/-- Integer variables assigned to the critical variables of `R` by `f`. -/
@[expose]
def RegularRule.critIntVars {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar) :
    List IntVar :=
  (R.criticalVars.map f).dedup

/-- The rule formula $F_R$ (Section 3.2) instantiated with target argument terms `vs` (general
variables $\mathbf{V}$ for the completed definition, or fresh integer variables $\mathbf{N}$ for
the arithmetic completed definition). -/
@[expose]
def natRuleFormula {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (vs : List (GenTerm Sym)) : Formula Sym :=
  match R.head with
  | .basic a =>
    .conj (renameBody R.criticalVars f R.body)
      (Formula.tupleEq vs (a.args.map (renameArg R.criticalVars f)))
  | .choice a =>
    .conj (.conj (renameBody R.criticalVars f R.body)
        (Formula.tupleEq vs (a.args.map (renameArg R.criticalVars f))))
      (.atom a.pred vs)
  | .constraint => .falsum

/-- Existentially closed rule formula $\exists \mathbf{U}_R\, F_R$ (Section 3.2). -/
@[expose]
def natRuleDisjunct {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (vs : List (GenTerm Sym)) : Formula Sym :=
  Formula.existsGens R.nonCritVars
    (Formula.existsInts (R.critIntVars f) (natRuleFormula R f vs))

/-- Completed definition of predicate symbol `ps` in `prog` parameterized by fresh general variables
`V` and rule renamings `fMap` (Section 3.2, formula (compdef)). -/
noncomputable def completedDefOf {Sym : Type u} (prog : RegularProgram Sym) (ps : PredSym Sym)
    (V : List GenVar) (fMap : RegularRule Sym → GenVar → IntVar) : Formula Sym :=
  Formula.forallGens V
    (.iff (.atom ps.name (V.map GenTerm.var))
      (Formula.bigOr ((prog.definitionOf ps).map fun R =>
        natRuleDisjunct R (fMap R) (V.map GenTerm.var))))

/-- Canonical completed definition of `ps` in `prog` using fresh general variables
`genVarBlock (freshGenVarIdx prog.vars) ps.arity` and `canonicalRename`. -/
noncomputable def completedDef {Sym : Type u} (prog : RegularProgram Sym) (ps : PredSym Sym) :
    Formula Sym :=
  completedDefOf prog ps (genVarBlock (freshGenVarIdx prog.vars) ps.arity)
    (fun _ => canonicalRename)

/-- Arithmetic completed definition of `ps` in `prog` (Section 3.2) parameterized by fresh integer
variables `N` and rule renamings `fMap`. -/
noncomputable def arithCompletedDefOf {Sym : Type u} (prog : RegularProgram Sym) (ps : PredSym Sym)
    (N : List IntVar) (fMap : RegularRule Sym → GenVar → IntVar) : Formula Sym :=
  Formula.forallInts N
    (.iff (.atom ps.name (N.map fun i => GenTerm.ofInt (.var i)))
      (Formula.bigOr ((prog.definitionOf ps).map fun R =>
        natRuleDisjunct R (fMap R) (N.map fun i => GenTerm.ofInt (.var i)))))

/-- All integer variables occurring in `canonicalRename` images of `prog`. -/
@[expose]
def RegularProgram.critIntVars {Sym : Type u} (prog : RegularProgram Sym) : List IntVar :=
  (prog.flatMap fun R => R.critIntVars canonicalRename).dedup

/-- Canonical arithmetic completed definition of `ps` in `prog` (Section 3.2). -/
noncomputable def arithCompletedDef {Sym : Type u} (prog : RegularProgram Sym) (ps : PredSym Sym) :
    Formula Sym :=
  arithCompletedDefOf prog ps
    (intVarBlock (freshIntVarIdx prog.critIntVars) ps.arity)
    (fun _ => canonicalRename)

/-- Natural completion $\mathrm{NCOMP}(\Pi)$ of a regular program (Section 3.3). -/
def ncomp {Sym : Type u} (prog : RegularProgram Sym) : Set (Formula Sym) :=
  {φ | (∃ ps ∈ prog.predSyms, φ = completedDef prog ps) ∨
       (∃ R ∈ prog, R.head = .constraint ∧
         φ = (Formula.neg (renameBody R.criticalVars canonicalRename R.body)).universalClosure)}

/-- Membership characterization for `ncomp`. -/
theorem mem_ncomp_iff {Sym : Type u} {prog : RegularProgram Sym} {φ : Formula Sym} :
    φ ∈ ncomp prog ↔
      (∃ ps ∈ prog.predSyms, φ = completedDef prog ps) ∨
      (∃ R ∈ prog, R.head = .constraint ∧
        φ = (Formula.neg (renameBody R.criticalVars canonicalRename R.body)).universalClosure) :=
  Iff.rfl

/-- Natural completion parameterized by arbitrary valid fresh `VMap` and rule renamings `fMap`. -/
def ncompWith {Sym : Type u} (prog : RegularProgram Sym)
    (VMap : PredSym Sym → List GenVar)
    (fMap : RegularRule Sym → GenVar → IntVar) : Set (Formula Sym) :=
  {φ | (∃ ps ∈ prog.predSyms, φ = completedDefOf prog ps (VMap ps) fMap) ∨
       (∃ R ∈ prog, R.head = .constraint ∧
         φ = (Formula.neg (renameBody R.criticalVars (fMap R) R.body)).universalClosure)}

/-- Membership characterization for `ncompWith`. -/
theorem mem_ncompWith_iff {Sym : Type u} {prog : RegularProgram Sym}
    {VMap : PredSym Sym → List GenVar} {fMap : RegularRule Sym → GenVar → IntVar}
    {φ : Formula Sym} :
    φ ∈ ncompWith prog VMap fMap ↔
      (∃ ps ∈ prog.predSyms, φ = completedDefOf prog ps (VMap ps) fMap) ∨
      (∃ R ∈ prog, R.head = .constraint ∧
        φ = (Formula.neg (renameBody R.criticalVars (fMap R) R.body)).universalClosure) :=
  Iff.rfl

/-- Semantic characterization of `completedDefOf`. -/
theorem satisfies_completedDefOf_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {prog : RegularProgram Sym} {ps : PredSym Sym}
    {V : List GenVar} {fMap : RegularRule Sym → GenVar → IntVar} :
    Satisfies M ρ (completedDefOf prog ps V fMap) ↔
      ∀ vs : List M.Gen, vs.length = V.length →
        (M.pred ps.name ((V.map GenTerm.var).map (evalGenTerm M (ρ.updateGens V vs))) ↔
          ∃ R ∈ prog.definitionOf ps,
            Satisfies M (ρ.updateGens V vs)
              (natRuleDisjunct R (fMap R) (V.map GenTerm.var))) := by
  unfold completedDefOf
  rw [satisfies_forallGens_iff]
  refine forall_congr' fun vs => imp_congr_right fun _ => ?_
  simp only [satisfies_iff, satisfies_atom, satisfies_bigOr_iff, List.mem_map]
  constructor
  · intro h
    refine Iff.trans h ?_
    constructor
    · rintro ⟨_, ⟨R, hR, rfl⟩, hsat⟩; exact ⟨R, hR, hsat⟩
    · rintro ⟨R, hR, hsat⟩; exact ⟨_, ⟨R, hR, rfl⟩, hsat⟩
  · intro h
    refine Iff.trans h ?_
    constructor
    · rintro ⟨R, hR, hsat⟩; exact ⟨_, ⟨R, hR, rfl⟩, hsat⟩
    · rintro ⟨_, ⟨R, hR, rfl⟩, hsat⟩; exact ⟨R, hR, hsat⟩

/-- Semantic characterization of `completedDef`. -/
theorem satisfies_completedDef_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {prog : RegularProgram Sym} {ps : PredSym Sym} :
    Satisfies M ρ (completedDef prog ps) ↔
      Satisfies M ρ (completedDefOf prog ps
        (genVarBlock (freshGenVarIdx prog.vars) ps.arity) (fun _ => canonicalRename)) :=
  Iff.rfl

/-- Semantic characterization of `arithCompletedDefOf`. -/
theorem satisfies_arithCompletedDefOf_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {prog : RegularProgram Sym} {ps : PredSym Sym}
    {N : List IntVar} {fMap : RegularRule Sym → GenVar → IntVar} :
    Satisfies M ρ (arithCompletedDefOf prog ps N fMap) ↔
      ∀ as : List M.IntDom, as.length = N.length →
        (M.pred ps.name
            ((N.map fun i => GenTerm.ofInt (.var i)).map (evalGenTerm M (ρ.updateInts N as))) ↔
          ∃ R ∈ prog.definitionOf ps,
            Satisfies M (ρ.updateInts N as)
              (natRuleDisjunct R (fMap R) (N.map fun i => GenTerm.ofInt (.var i)))) := by
  unfold arithCompletedDefOf
  rw [satisfies_forallInts_iff]
  refine forall_congr' fun as => imp_congr_right fun _ => ?_
  simp only [satisfies_iff, satisfies_atom, satisfies_bigOr_iff, List.mem_map]
  constructor
  · intro h
    refine Iff.trans h ?_
    constructor
    · rintro ⟨_, ⟨R, hR, rfl⟩, hsat⟩; exact ⟨R, hR, hsat⟩
    · rintro ⟨R, hR, hsat⟩; exact ⟨_, ⟨R, hR, rfl⟩, hsat⟩
  · intro h
    refine Iff.trans h ?_
    constructor
    · rintro ⟨R, hR, hsat⟩; exact ⟨_, ⟨R, hR, rfl⟩, hsat⟩
    · rintro ⟨_, ⟨R, hR, rfl⟩, hsat⟩; exact ⟨R, hR, hsat⟩

/-- Semantic characterization of `arithCompletedDef`. -/
theorem satisfies_arithCompletedDef_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {prog : RegularProgram Sym} {ps : PredSym Sym} :
    Satisfies M ρ (arithCompletedDef prog ps) ↔
      Satisfies M ρ (arithCompletedDefOf prog ps
        (intVarBlock (freshIntVarIdx prog.critIntVars) ps.arity) (fun _ => canonicalRename)) :=
  Iff.rfl

/-! ### Entailment of Arithmetic Completed Definitions (Section 3.2) -/

private theorem satisfies_natRuleFormula_swap_target {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {R : RegularRule Sym} {f : GenVar → IntVar}
    {V : List GenVar} {N : List IntVar} {as : List M.IntDom} {ρ : Valuation M}
    (hVnodup : V.Nodup) (hNnodup : N.Nodup)
    (hVlen : as.length = V.length) (hNlen : as.length = N.length)
    (hVfresh : ∀ v ∈ V, v ∉ R.vars)
    (hNfresh : ∀ n ∈ N, n ∉ R.critIntVars f)
    (hheadlen : ∀ a, R.head = .basic a ∨ R.head = .choice a → a.args.length = V.length) :
    Satisfies M (ρ.updateGens V (as.map M.coeInt)) (natRuleFormula R f (V.map GenTerm.var)) ↔
      Satisfies M (ρ.updateInts N as)
        (natRuleFormula R f (N.map fun i => GenTerm.ofInt (.var i))) := by
  have hbody :
      Satisfies M (ρ.updateGens V (as.map M.coeInt)) (renameBody R.criticalVars f R.body) ↔
        Satisfies M (ρ.updateInts N as) (renameBody R.criticalVars f R.body) := by
    refine satisfies_congr ?_ ?_
    · intro x hx
      rcases mem_freeGenVars_renameBody hx with ⟨⟨b, hb, hxb⟩, _⟩
      have hxR : x ∈ R.vars := RegularRule.mem_vars_iff.mpr (Or.inr ⟨b, hb, hxb⟩)
      have hxV : x ∉ V := fun h => hVfresh x h hxR
      rw [Valuation.updateGens_of_not_mem _ _ hxV, Valuation.updateInts_gen]
    · intro i hi
      rcases mem_freeIntVars_renameBody hi with ⟨x, hxc, rfl⟩
      have hiN : f x ∉ N := fun h => hNfresh (f x) h
        (by simp only [RegularRule.critIntVars, List.mem_dedup, List.mem_map]; exact ⟨x, hxc, rfl⟩)
      rw [Valuation.updateGens_int, Valuation.updateInts_of_not_mem _ _ hiN]
  have hVeval :
      (V.map GenTerm.var).map (evalGenTerm M (ρ.updateGens V (as.map M.coeInt))) =
        as.map M.coeInt := by
    rw [List.map_map]
    exact Valuation.map_updateGens_eq ρ hVnodup (by simp [hVlen])
  have hNeval :
      (N.map fun i => GenTerm.ofInt (.var i)).map (evalGenTerm M (ρ.updateInts N as)) =
        as.map M.coeInt := by
    have hcomp :
        (N.map fun i => GenTerm.ofInt (.var i)).map (evalGenTerm M (ρ.updateInts N as)) =
          (N.map (ρ.updateInts N as).int).map M.coeInt := by
      rw [List.map_map, List.map_map]
      rfl
    rw [hcomp, Valuation.map_updateInts_eq ρ hNnodup hNlen]
  have hargsEq : ∀ (a : RegularAtom Sym), (R.head = .basic a ∨ R.head = .choice a) →
      (a.args.map (renameArg R.criticalVars f)).map
          (evalGenTerm M (ρ.updateGens V (as.map M.coeInt))) =
        (a.args.map (renameArg R.criticalVars f)).map (evalGenTerm M (ρ.updateInts N as)) := by
    intro a ha
    refine List.map_congr_left ?_
    intro t ht
    simp only [List.mem_map] at ht
    rcases ht with ⟨arg, harg, rfl⟩
    refine evalGenTerm_congr ?_ ?_
    · intro x hx
      rcases mem_genVars_renameArg hx with ⟨hxarg, _⟩
      have hxR : x ∈ R.vars := by
        refine RegularRule.mem_vars_iff.mpr (Or.inl ?_)
        rcases ha with h | h <;> rw [h] <;>
          exact RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hxarg⟩
      have hxV : x ∉ V := fun h => hVfresh x h hxR
      rw [Valuation.updateGens_of_not_mem _ _ hxV, Valuation.updateInts_gen]
    · intro i hi
      have hcrit : ∀ y ∈ arg.arithVars, y ∈ R.criticalVars := fun y hy => by
        refine RegularRule.mem_criticalVars_iff.mpr (Or.inl ?_)
        rcases ha with h | h <;> rw [h] <;>
          exact RegularAtom.mem_arithVars_iff.mpr ⟨arg, harg, hy⟩
      rcases mem_intVars_renameArg hcrit hi with ⟨x, _, hxc, rfl⟩
      have hiN : f x ∉ N := fun h => hNfresh (f x) h
        (by simp only [RegularRule.critIntVars, List.mem_dedup, List.mem_map]; exact ⟨x, hxc, rfl⟩)
      rw [Valuation.updateGens_int, Valuation.updateInts_of_not_mem _ _ hiN]
  cases hR : R.head with
  | constraint => simp [natRuleFormula, hR]
  | basic a =>
    have hlenV : (V.map (GenTerm.var (Sym := Sym))).length =
        (a.args.map (renameArg R.criticalVars f)).length := by
      simp [hheadlen a (Or.inl hR)]
    have hlenN : (N.map fun i => GenTerm.ofInt (Sym := Sym) (.var i)).length =
        (a.args.map (renameArg R.criticalVars f)).length := by
      have : N.length = V.length := by omega
      simp [this, hheadlen a (Or.inl hR)]
    simp only [natRuleFormula, hR, satisfies_conj]
    rw [satisfies_tupleEq_iff hlenV, satisfies_tupleEq_iff hlenN, hVeval, hNeval,
      hargsEq a (Or.inl hR)]
    exact and_congr hbody Iff.rfl
  | choice a =>
    have hlenV : (V.map (GenTerm.var (Sym := Sym))).length =
        (a.args.map (renameArg R.criticalVars f)).length := by
      simp [hheadlen a (Or.inr hR)]
    have hlenN : (N.map fun i => GenTerm.ofInt (Sym := Sym) (.var i)).length =
        (a.args.map (renameArg R.criticalVars f)).length := by
      have : N.length = V.length := by omega
      simp [this, hheadlen a (Or.inr hR)]
    simp only [natRuleFormula, hR, satisfies_conj, satisfies_atom]
    rw [satisfies_tupleEq_iff hlenV, satisfies_tupleEq_iff hlenN, hVeval, hNeval,
      hargsEq a (Or.inr hR)]
    exact and_congr (and_congr hbody Iff.rfl) Iff.rfl

private theorem Valuation.updateGen_comm_of_ne {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} (ρ : Valuation M)
    {x y : GenVar} (hxy : x ≠ y) (a b : M.Gen) :
    (ρ.updateGen x a).updateGen y b = (ρ.updateGen y b).updateGen x a := by
  ext z
  · by_cases hzx : z = x <;> by_cases hzy : z = y
    · exact absurd (hzx.symm.trans hzy) hxy
    · simp [hzx, hxy]
    · simp [hzy, hxy.symm]
    · simp [hzx, hzy]
  · rfl

private theorem Valuation.updateInt_comm_of_ne {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} (ρ : Valuation M)
    {i j : IntVar} (hij : i ≠ j) (a b : M.IntDom) :
    (ρ.updateInt i a).updateInt j b = (ρ.updateInt j b).updateInt i a := by
  ext k
  · rfl
  · by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · simp [hki, hij]
    · simp [hkj, hij.symm]
    · simp [hki, hkj]

private theorem Valuation.updateGen_updateGens_comm {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} (ρ : Valuation M)
    {x : GenVar} {ys : List GenVar} (a : M.Gen) (bs : List M.Gen) (hx : x ∉ ys) :
    (ρ.updateGen x a).updateGens ys bs = (ρ.updateGens ys bs).updateGen x a := by
  induction ys generalizing ρ bs with
  | nil => cases bs <;> rfl
  | cons y ys ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hxy : x ≠ y := fun h => hx (by simp [h])
      have hx' : x ∉ ys := fun h => hx (by simp [h])
      simp only [Valuation.updateGens_cons]
      rw [Valuation.updateGen_comm_of_ne ρ hxy a b, ih (ρ.updateGen y b) bs hx']

private theorem Valuation.updateInt_updateInts_comm {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} (ρ : Valuation M)
    {i : IntVar} {js : List IntVar} (a : M.IntDom) (bs : List M.IntDom) (hi : i ∉ js) :
    (ρ.updateInt i a).updateInts js bs = (ρ.updateInts js bs).updateInt i a := by
  induction js generalizing ρ bs with
  | nil => cases bs <;> rfl
  | cons j js ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hij : i ≠ j := fun h => hi (by simp [h])
      have hi' : i ∉ js := fun h => hi (by simp [h])
      simp only [Valuation.updateInts_cons]
      rw [Valuation.updateInt_comm_of_ne ρ hij a b, ih (ρ.updateInt j b) bs hi']

/-- Two disjoint `updateGens` calls commute. -/
theorem Valuation.updateGens_comm_of_disjoint {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} (ρ : Valuation M)
    {xs ys : List GenVar} (as bs : List M.Gen)
    (hdisj : ∀ x ∈ xs, x ∉ ys) :
    (ρ.updateGens xs as).updateGens ys bs = (ρ.updateGens ys bs).updateGens xs as := by
  induction xs generalizing ρ as with
  | nil => cases as <;> rfl
  | cons x xs ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      have hxys : x ∉ ys := hdisj x (by simp)
      have hxs : ∀ z ∈ xs, z ∉ ys := fun z hz => hdisj z (by simp [hz])
      simp only [Valuation.updateGens_cons]
      rw [ih (ρ.updateGen x a) as hxs, Valuation.updateGen_updateGens_comm ρ a bs hxys]

/-- Two disjoint `updateInts` calls commute. -/
theorem Valuation.updateInts_comm_of_disjoint {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} (ρ : Valuation M)
    {is js : List IntVar} (as bs : List M.IntDom)
    (hdisj : ∀ i ∈ is, i ∉ js) :
    (ρ.updateInts is as).updateInts js bs = (ρ.updateInts js bs).updateInts is as := by
  induction is generalizing ρ as with
  | nil => cases as <;> rfl
  | cons i is ih =>
    cases as with
    | nil => rfl
    | cons a as =>
      have hijs : i ∉ js := hdisj i (by simp)
      have his : ∀ k ∈ is, k ∉ js := fun k hk => hdisj k (by simp [hk])
      simp only [Valuation.updateInts_cons]
      rw [ih (ρ.updateInt i a) as his, Valuation.updateInt_updateInts_comm ρ a bs hijs]

/-- Section 3.2: the arithmetic completed definition of `ps` in `prog` is entailed by the completed
definition of `ps` in `prog` in every two-sorted interpretation. -/
theorem completedDef_entails_arithCompletedDef {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {prog : RegularProgram Sym} {ps : PredSym Sym}
    (h : SatisfiesAll M (completedDef prog ps)) :
    SatisfiesAll M (arithCompletedDef prog ps) := by
  intro ρ
  unfold arithCompletedDef arithCompletedDefOf
  rw [satisfies_forallInts_iff]
  intro as has
  set V := genVarBlock (freshGenVarIdx prog.vars) ps.arity
  set N := intVarBlock (freshIntVarIdx prog.critIntVars) ps.arity
  have hVlen : V.length = ps.arity := length_genVarBlock _ _
  have hNlen : N.length = ps.arity := length_intVarBlock _ _
  have hVnodup : V.Nodup := nodup_genVarBlock _ _
  have hNnodup : N.Nodup := nodup_intVarBlock _ _
  have hcd := h ρ
  unfold completedDef completedDefOf at hcd
  rw [satisfies_forallGens_iff] at hcd
  have hcd' := hcd (as.map M.coeInt) (by simp [has, hNlen])
  simp only [satisfies_iff, satisfies_atom] at hcd' ⊢
  have hVeval :
      (V.map GenTerm.var).map (evalGenTerm M (ρ.updateGens V (as.map M.coeInt))) =
        as.map M.coeInt := by
    rw [List.map_map]
    exact Valuation.map_updateGens_eq ρ hVnodup (by simp [has, hNlen, hVlen])
  have hNeval :
      (N.map fun i => GenTerm.ofInt (.var i)).map (evalGenTerm M (ρ.updateInts N as)) =
        as.map M.coeInt := by
    have hcomp :
        (N.map fun i => GenTerm.ofInt (.var i)).map (evalGenTerm M (ρ.updateInts N as)) =
          (N.map (ρ.updateInts N as).int).map M.coeInt := by
      rw [List.map_map, List.map_map]
      rfl
    rw [hcomp, Valuation.map_updateInts_eq ρ hNnodup has]
  rw [hVeval] at hcd'
  rw [hNeval]
  refine Iff.trans hcd' ?_
  rw [satisfies_bigOr_iff, satisfies_bigOr_iff]
  simp only [List.mem_map]
  have hswapRule : ∀ R ∈ prog.definitionOf ps,
      Satisfies M (ρ.updateGens V (as.map M.coeInt))
          (natRuleDisjunct R canonicalRename (V.map GenTerm.var)) ↔
        Satisfies M (ρ.updateInts N as)
          (natRuleDisjunct R canonicalRename (N.map fun i => GenTerm.ofInt (.var i))) := by
    intro R hR
    rcases RegularProgram.mem_definitionOf_iff.mp hR with ⟨hRprog, hRhead⟩
    have hVfresh : ∀ v ∈ V, v ∉ R.vars := fun v hv hvR =>
      not_mem_of_mem_genVarBlock_fresh hv (RegularProgram.mem_vars_iff.mpr ⟨R, hRprog, hvR⟩)
    have hNfresh : ∀ n ∈ N, n ∉ R.critIntVars canonicalRename := fun n hn hnR =>
      not_mem_of_mem_intVarBlock_fresh hn (by
        simp only [RegularProgram.critIntVars, List.mem_dedup, List.mem_flatMap]
        exact ⟨R, hRprog, hnR⟩)
    have hVdisj : ∀ v ∈ V, v ∉ R.nonCritVars := fun v hv hvnc =>
      hVfresh v hv (List.mem_filter.mp hvnc).1
    have hheadlen : ∀ a, R.head = .basic a ∨ R.head = .choice a → a.args.length = V.length := by
      intro a ha
      rcases ha with h1 | h1 <;>
        simp only [RegularRule.headPredSym, h1, RuleHead.headPredSym, Option.some.injEq] at hRhead
      · rw [hVlen, ← hRhead]; rfl
      · rw [hVlen, ← hRhead]; rfl
    simp only [natRuleDisjunct, satisfies_existsGens_iff, satisfies_existsInts_iff]
    refine exists_congr fun gs => and_congr Iff.rfl <| exists_congr fun is => and_congr Iff.rfl ?_
    have hcomm1 :
        ((ρ.updateGens V (as.map M.coeInt)).updateGens R.nonCritVars gs).updateInts
            (R.critIntVars canonicalRename) is =
          ((ρ.updateGens R.nonCritVars gs).updateInts (R.critIntVars canonicalRename) is).updateGens
            V (as.map M.coeInt) := by
      rw [Valuation.updateGens_comm_of_disjoint ρ _ _ hVdisj, Valuation.updateGens_updateInts_comm]
    have hcomm2 :
        ((ρ.updateInts N as).updateGens R.nonCritVars gs).updateInts
            (R.critIntVars canonicalRename) is =
          ((ρ.updateGens R.nonCritVars gs).updateInts (R.critIntVars canonicalRename) is).updateInts
            N as := by
      rw [← Valuation.updateGens_updateInts_comm,
        Valuation.updateInts_comm_of_disjoint _ _ _ hNfresh]
    rw [hcomm1, hcomm2]
    exact satisfies_natRuleFormula_swap_target hVnodup hNnodup (by omega) has
      hVfresh hNfresh hheadlen
  constructor
  · rintro ⟨_, ⟨R, hR, rfl⟩, hsat⟩
    exact ⟨_, ⟨R, hR, rfl⟩, (hswapRule R hR).mp hsat⟩
  · rintro ⟨_, ⟨R, hR, rfl⟩, hsat⟩
    exact ⟨_, ⟨R, hR, rfl⟩, (hswapRule R hR).mpr hsat⟩

/-! ### Renaming, Head, and Natural Rule Formula API Lemmas -/

@[simp] theorem canonicalRename_mk (n : ℕ) : canonicalRename ⟨n⟩ = ⟨n⟩ := rfl
@[simp] theorem canonicalRename_idx (x : GenVar) : (canonicalRename x).idx = x.idx := rfl

@[simp] theorem renameIntTerm_num (f : GenVar → IntVar) (n : ℤ) :
    renameIntTerm f (.num n) = .num n := rfl
@[simp] theorem renameIntTerm_var (f : GenVar → IntVar) (x : GenVar) :
    renameIntTerm f (.var x) = .var (f x) := rfl
@[simp] theorem renameIntTerm_binOp (f : GenVar → IntVar) (op : ArithOp) (t₁ t₂ : RegularTerm) :
    renameIntTerm f (.binOp op t₁ t₂) = .binOp op (renameIntTerm f t₁) (renameIntTerm f t₂) := rfl

@[simp] theorem renameTerm_num {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar) (n : ℤ) :
    renameTerm (Sym := Sym) crit f (.num n) = .ofInt (.num n) := rfl
@[simp] theorem renameTerm_var {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (x : GenVar) :
    renameTerm (Sym := Sym) crit f (.var x) =
      if x ∈ crit then .ofInt (.var (f x)) else .var x := rfl
@[simp] theorem renameTerm_binOp {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (op : ArithOp) (t₁ t₂ : RegularTerm) :
    renameTerm (Sym := Sym) crit f (.binOp op t₁ t₂) =
      .ofInt (.binOp op (renameIntTerm f t₁) (renameIntTerm f t₂)) := rfl

@[simp] theorem renameArg_sym {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar) (c : Sym) :
    renameArg crit f (.sym c) = .sym c := rfl
@[simp] theorem renameArg_term {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (t : RegularTerm) :
    renameArg (Sym := Sym) crit f (.term t) = renameTerm crit f t := rfl

@[simp] theorem renameAtom_mk {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (p : Sym) (args : List (RegularArg Sym)) :
    renameAtom crit f ⟨p, args⟩ = .atom p (args.map (renameArg crit f)) := rfl

theorem satisfies_renameAtom_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {crit : List GenVar} {f : GenVar → IntVar} {a : RegularAtom Sym} :
    Satisfies M ρ (renameAtom crit f a) ↔
      M.pred a.pred ((a.args.map (renameArg crit f)).map (evalGenTerm M ρ)) := Iff.rfl

@[simp] theorem renameComp_cmp {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (op : CmpOp) (a₁ a₂ : RegularArg Sym) :
    renameComp crit f (.cmp op a₁ a₂) =
      Formula.ofCmpOp op (renameArg crit f a₁) (renameArg crit f a₂) := rfl

@[simp] theorem renameComp_interval {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (t₁ t₂ t₃ : RegularTerm) :
    renameComp (Sym := Sym) crit f (.interval t₁ t₂ t₃) =
      .conj (.cmp .le (renameTerm crit f t₂) (renameTerm crit f t₁))
        (.cmp .le (renameTerm crit f t₁) (renameTerm crit f t₃)) := rfl

@[simp] theorem renameBodyElem_posAtom {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (a : RegularAtom Sym) :
    renameBodyElem crit f (.posAtom a) = renameAtom crit f a := rfl
@[simp] theorem renameBodyElem_negAtom {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (a : RegularAtom Sym) :
    renameBodyElem crit f (.negAtom a) = .neg (renameAtom crit f a) := rfl
@[simp] theorem renameBodyElem_comp {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (c : RegularComparison Sym) :
    renameBodyElem crit f (.comp c) = renameComp crit f c := rfl

@[simp] theorem renameBody_nil {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar) :
    renameBody (Sym := Sym) crit f [] = .truth := rfl
@[simp] theorem renameBody_cons {Sym : Type u} (crit : List GenVar) (f : GenVar → IntVar)
    (b : BodyElem Sym) (bs : List (BodyElem Sym)) :
    renameBody crit f (b :: bs) = .conj (renameBodyElem crit f b) (renameBody crit f bs) := rfl

theorem satisfies_renameBody_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {crit : List GenVar} {f : GenVar → IntVar} {body : List (BodyElem Sym)} :
    Satisfies M ρ (renameBody crit f body) ↔
      ∀ b ∈ body, Satisfies M ρ (renameBodyElem crit f b) := by
  unfold renameBody
  rw [satisfies_bigAnd_iff]
  simp only [List.mem_map]
  constructor
  · intro h b hb; exact h _ ⟨b, hb, rfl⟩
  · rintro h _ ⟨b, hb, rfl⟩; exact h b hb

@[simp] theorem RuleHead.headPredSym_basic {Sym : Type u} (a : RegularAtom Sym) :
    (RuleHead.basic a).headPredSym = some a.predSym := rfl
@[simp] theorem RuleHead.headPredSym_choice {Sym : Type u} (a : RegularAtom Sym) :
    (RuleHead.choice a).headPredSym = some a.predSym := rfl
@[simp] theorem RuleHead.headPredSym_constraint {Sym : Type u} :
    (RuleHead.constraint (Sym := Sym)).headPredSym = none := rfl

@[simp] theorem RegularRule.headPredSym_mk {Sym : Type u} (h : RuleHead Sym)
    (b : List (BodyElem Sym)) :
    (RegularRule.mk h b).headPredSym = h.headPredSym := rfl

theorem RegularRule.headPredSym_eq_basic {Sym : Type u} {R : RegularRule Sym}
    {a : RegularAtom Sym} (h : R.head = .basic a) :
    R.headPredSym = some a.predSym := by
  simp [RegularRule.headPredSym, h]

theorem RegularRule.headPredSym_eq_choice {Sym : Type u} {R : RegularRule Sym}
    {a : RegularAtom Sym} (h : R.head = .choice a) :
    R.headPredSym = some a.predSym := by
  simp [RegularRule.headPredSym, h]

theorem RegularRule.headPredSym_eq_constraint {Sym : Type u} {R : RegularRule Sym}
    (h : R.head = .constraint) :
    R.headPredSym = none := by
  simp [RegularRule.headPredSym, h]

theorem RegularRule.headPredSym_eq_some_iff {Sym : Type u} {R : RegularRule Sym}
    {ps : PredSym Sym} :
    R.headPredSym = some ps ↔
      ∃ a : RegularAtom Sym, (R.head = .basic a ∨ R.head = .choice a) ∧ a.predSym = ps := by
  cases h : R.head with
  | basic a => simp [RegularRule.headPredSym, h]
  | choice a => simp [RegularRule.headPredSym, h]
  | constraint => simp [RegularRule.headPredSym, h]

@[simp] theorem RegularRule.nonCritVars_mk {Sym : Type u} (h : RuleHead Sym)
    (b : List (BodyElem Sym)) :
    (RegularRule.mk h b).nonCritVars =
      (RegularRule.mk h b).vars.filter (fun x => !(x ∈ (RegularRule.mk h b).criticalVars)) := rfl

theorem RegularRule.mem_nonCritVars_iff {Sym : Type u} {R : RegularRule Sym} {x : GenVar} :
    x ∈ R.nonCritVars ↔ x ∈ R.vars ∧ x ∉ R.criticalVars := by
  simp [RegularRule.nonCritVars]

@[simp] theorem RegularRule.critIntVars_mk {Sym : Type u} (h : RuleHead Sym)
    (b : List (BodyElem Sym)) (f : GenVar → IntVar) :
    (RegularRule.mk h b).critIntVars f = ((RegularRule.mk h b).criticalVars.map f).dedup := rfl

theorem RegularRule.mem_critIntVars_iff {Sym : Type u} {R : RegularRule Sym}
    {f : GenVar → IntVar} {i : IntVar} :
    i ∈ R.critIntVars f ↔ ∃ x ∈ R.criticalVars, f x = i := by
  simp [RegularRule.critIntVars]

@[simp] theorem RegularProgram.critIntVars_nil {Sym : Type u} :
    RegularProgram.critIntVars ([] : RegularProgram Sym) = [] := rfl

@[simp] theorem RegularProgram.critIntVars_cons {Sym : Type u} (R : RegularRule Sym)
    (prog : RegularProgram Sym) :
    RegularProgram.critIntVars (R :: prog) =
      (R.critIntVars canonicalRename ++
        prog.flatMap fun R' => R'.critIntVars canonicalRename).dedup := rfl

theorem RegularProgram.mem_critIntVars_iff {Sym : Type u} {prog : RegularProgram Sym}
    {i : IntVar} :
    i ∈ prog.critIntVars ↔ ∃ R ∈ prog, i ∈ R.critIntVars canonicalRename := by
  simp [RegularProgram.critIntVars]

theorem natRuleFormula_basic {Sym : Type u} {R : RegularRule Sym} {a : RegularAtom Sym}
    (h : R.head = .basic a) (f : GenVar → IntVar) (vs : List (GenTerm Sym)) :
    natRuleFormula R f vs =
      .conj (renameBody R.criticalVars f R.body)
        (Formula.tupleEq vs (a.args.map (renameArg R.criticalVars f))) := by
  simp [natRuleFormula, h]

theorem natRuleFormula_choice {Sym : Type u} {R : RegularRule Sym} {a : RegularAtom Sym}
    (h : R.head = .choice a) (f : GenVar → IntVar) (vs : List (GenTerm Sym)) :
    natRuleFormula R f vs =
      .conj (.conj (renameBody R.criticalVars f R.body)
          (Formula.tupleEq vs (a.args.map (renameArg R.criticalVars f))))
        (.atom a.pred vs) := by
  simp [natRuleFormula, h]

theorem natRuleFormula_constraint {Sym : Type u} {R : RegularRule Sym}
    (h : R.head = .constraint) (f : GenVar → IntVar) (vs : List (GenTerm Sym)) :
    natRuleFormula R f vs = .falsum := by
  simp [natRuleFormula, h]

theorem satisfies_natRuleDisjunct_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {R : RegularRule Sym} {f : GenVar → IntVar} {vs : List (GenTerm Sym)} :
    Satisfies M ρ (natRuleDisjunct R f vs) ↔
      ∃ gs : List M.Gen, gs.length = R.nonCritVars.length ∧
        ∃ is : List M.IntDom, is.length = (R.critIntVars f).length ∧
          Satisfies M ((ρ.updateGens R.nonCritVars gs).updateInts (R.critIntVars f) is)
            (natRuleFormula R f vs) := by
  unfold natRuleDisjunct
  rw [satisfies_existsGens_iff]
  refine exists_congr fun gs => and_congr Iff.rfl ?_
  rw [satisfies_existsInts_iff]

theorem natRuleDisjunct_eq_exists {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (vs : List (GenTerm Sym)) :
    natRuleDisjunct R f vs =
      Formula.existsGens R.nonCritVars
        (Formula.existsInts (R.critIntVars f) (natRuleFormula R f vs)) := rfl

/-! ### Running Example (r1a) and Arithmetic Completion Non-Converse (Section 3.2) -/

/-- The running one-rule program (r1a) from Sections 1, 2.1, and 3.2:
`even(2 * X) ← X = -10 .. 10`. -/
@[expose]
def evenProgram : RegularProgram String :=
  [{ head := .basic ⟨"even", [.term (.binOp .mul (.num 2) (.var ⟨0⟩))]⟩
     body := [.comp (.interval (.var ⟨0⟩) (.num (-10)) (.num 10))] }]

/-- Section 3.2 (lines 317–321): the arithmetic completed definition does not entail the completed
definition. On program (r1a), adding the symbolic-constant atom `even("a")` to the standard extent
satisfies the arithmetic completed definition (arcomp) but violates the completed definition (c1).
-/
theorem arithCompletedDef_not_entails_completedDef :
    ∃ (M : TwoSortedStructure.{0, 0, 0} String),
      SatisfiesAll M (arithCompletedDef evenProgram ⟨"even", 1⟩) ∧
      ¬ SatisfiesAll M (completedDef evenProgram ⟨"even", 1⟩) := by
  let M : TwoSortedStructure.{0, 0, 0} String :=
    { Gen := PrecomputedTerm String
      IntDom := ℤ
      coeInt := PrecomputedTerm.numEmbedding String
      num := id
      sym := .sym
      arith := ArithOp.eval
      pred := fun p args =>
        p = "even" ∧
        ((∃ k : ℤ, -10 ≤ k ∧ k ≤ 10 ∧ args = [.num (2 * k)]) ∨ args = [.sym "a"])
      cmp := fun op a b =>
        match op, a, b with
        | .le, .num m, .num n => m ≤ n
        | .lt, .num m, .num n => m < n
        | .ge, .num m, .num n => m ≥ n
        | .gt, .num m, .num n => m > n
        | .ne, x, y => x ≠ y
        | _, _, _ => False }
  let r : RegularRule String :=
    { head := .basic ⟨"even", [.term (.binOp .mul (.num 2) (.var ⟨0⟩))]⟩
      body := [.comp (.interval (.var ⟨0⟩) (.num (-10)) (.num 10))] }
  have hprog : evenProgram = [r] := rfl
  have hdef : evenProgram.definitionOf ⟨"even", 1⟩ = [r] := by
    simp [evenProgram, r, RegularProgram.definitionOf]
  have hcrit : r.criticalVars = [⟨0⟩] := by
    simp [r, List.dedup, List.pwFilter]
  have hnoncrit : r.nonCritVars = [] := by
    simp [r, hcrit, List.dedup, List.pwFilter]
  have hcritInt : r.critIntVars canonicalRename = [⟨0⟩] := by
    simp [RegularRule.critIntVars, hcrit, List.dedup, List.pwFilter]
  have hprogCritInt : evenProgram.critIntVars = [⟨0⟩] := by
    rw [RegularProgram.critIntVars, hprog]
    simp [hcritInt, List.dedup, List.pwFilter]
  have hprogVars : evenProgram.vars = [⟨0⟩] := by
    simp [evenProgram, List.dedup, List.pwFilter]
  have hNblock : intVarBlock (freshIntVarIdx evenProgram.critIntVars) 1 = [⟨1⟩] := by
    rw [hprogCritInt]
    rfl
  have hVblock : genVarBlock (freshGenVarIdx evenProgram.vars) 1 = [⟨1⟩] := by
    rw [hprogVars]
    rfl
  refine ⟨M, ?_, ?_⟩
  · intro ρ
    unfold arithCompletedDef arithCompletedDefOf
    rw [hNblock, hdef, satisfies_forallInts_iff]
    intro as has
    cases as with
    | nil => simp at has
    | cons n ns =>
      cases ns with
      | cons _ _ => simp at has
      | nil =>
        have hne : (⟨1⟩ : IntVar) ≠ ⟨0⟩ := fun h => by
          have := congrArg IntVar.idx h; dsimp at this; omega
        simp only [List.map_cons, List.map_nil, Formula.bigOr_cons, Formula.bigOr_nil,
          natRuleDisjunct, hnoncrit, hcritInt, Formula.existsGens_nil, Formula.existsInts_cons,
          Formula.existsInts_nil, satisfies_iff, satisfies_atom, satisfies_disj, satisfies_falsum,
          satisfies_existsInt, satisfies_conj, satisfies_cmp, satisfies_eq, satisfies_truth,
          or_false, natRuleFormula, hcrit, renameBody_cons, renameBody_nil, renameBodyElem_comp,
          renameComp_interval, renameTerm_num, renameTerm_var, renameTerm_binOp, renameArg_term,
          renameIntTerm_num, renameIntTerm_var, List.mem_singleton, ↓reduceIte,
          Formula.tupleEq_cons_cons, Formula.tupleEq_nil_left, Valuation.updateInts_cons,
          Valuation.updateInts_nil, Valuation.updateInt_of_ne _ hne, Valuation.updateInt_self,
          canonicalRename_mk, evalGenTerm_ofInt, evalIntTerm_var, evalIntTerm_num,
          evalIntTerm_binOp, r, and_true]
        change ("even" = "even" ∧
            ((∃ k : ℤ, -10 ≤ k ∧ k ≤ 10 ∧ [PrecomputedTerm.num n] = [.num (2 * k)]) ∨
              [PrecomputedTerm.num n] = [.sym "a"])) ↔
          ∃ k : ℤ, (-10 ≤ k ∧ k ≤ 10) ∧ PrecomputedTerm.num n = .num (2 * k)
        constructor
        · rintro ⟨_, ⟨k, hk1, hk2, hargs⟩ | hsym⟩
          · simp only [List.cons.injEq, and_true] at hargs
            exact ⟨k, ⟨hk1, hk2⟩, hargs⟩
          · simp at hsym
        · rintro ⟨k, ⟨hk1, hk2⟩, hmul⟩
          exact ⟨rfl, Or.inl ⟨k, hk1, hk2, congrArg (fun x => [x]) hmul⟩⟩
  · intro hcomp
    let ρ0 : Valuation M := ⟨fun _ => .num 0, fun _ => 0⟩
    have h1 := hcomp ρ0
    unfold completedDef completedDefOf at h1
    rw [hVblock, hdef, satisfies_forallGens_iff] at h1
    have h2 := h1 [.sym "a"] rfl
    simp only [List.map_cons, List.map_nil, Formula.bigOr_cons, Formula.bigOr_nil, natRuleDisjunct,
      hnoncrit, hcritInt, Formula.existsGens_nil, Formula.existsInts_cons, Formula.existsInts_nil,
      satisfies_iff, satisfies_atom, satisfies_disj, satisfies_falsum, satisfies_existsInt,
      satisfies_conj, satisfies_cmp, satisfies_eq, satisfies_truth, or_false, natRuleFormula,
      hcrit, renameBody_cons, renameBody_nil, renameBodyElem_comp, renameComp_interval,
      renameTerm_num, renameTerm_var, renameTerm_binOp, renameArg_term, renameIntTerm_num,
      renameIntTerm_var, List.mem_singleton, ↓reduceIte, Formula.tupleEq_cons_cons,
      Formula.tupleEq_nil_left, Valuation.updateGens_cons, Valuation.updateGens_nil,
      Valuation.updateInt_gen, Valuation.updateGen_self, Valuation.updateInt_self,
      canonicalRename_mk, evalGenTerm_var, evalGenTerm_ofInt, evalIntTerm_var, evalIntTerm_num,
      evalIntTerm_binOp, r, and_true] at h2
    have hsym : M.pred "even" [PrecomputedTerm.sym "a"] := ⟨rfl, Or.inr rfl⟩
    rcases h2.mp hsym with ⟨k, _, hEq⟩
    cases hEq

end Papers.arxiv_2305_15360
