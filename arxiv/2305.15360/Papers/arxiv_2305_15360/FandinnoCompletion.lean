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

public import Papers.arxiv_2305_15360.Completion
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Fandinno et al. Translation (`val`, `τ^B`) and Program Completion (`COMP`)

This module formalizes Section 5.1 ("Review: Completion according to Fandinno et al.") of
Vladimir Lifschitz, *On Program Completion, with an Application to the Sum and Product Puzzle*
(`arXiv:2305.15360`), together with free-variable bounds and semantic characterizations (`ValRel`,
`ValArgRel`, `tauBBody`, `fandinnoRuleFormula`, `comp`).
-/

public section

namespace Papers.arxiv_2305_15360

universe u v w

/-! ### Fandinno et al. Translation (`val`, `τ^B`, `COMP`) (Section 5.1) -/

/-- Recursive formula $\mathrm{val}_t(u)$ for a regular term `t` and target term `u`
(Section 5.1), allocating fresh integer variables starting from index `k`. -/
@[expose]
def valTerm {Sym : Type u} (k : ℕ) : RegularTerm → GenTerm Sym → Formula Sym
  | .num n, u => .eq u (.ofInt (.num n))
  | .var x, u => .eq u (.var x)
  | .binOp op t₁ t₂, u =>
    let i₁ : IntVar := ⟨k⟩
    let i₂ : IntVar := ⟨k + 1⟩
    .existsInt i₁ (.existsInt i₂
      (.conj (.eq u (.ofInt (.binOp op (.var i₁) (.var i₂))))
        (.conj (valTerm (k + 2) t₁ (.ofInt (.var i₁)))
          (valTerm (k + 2) t₂ (.ofInt (.var i₂))))))

/-- Formula $\mathrm{val}_t(u)$ for a regular argument (symbolic constant or regular term). -/
@[expose]
def valArg {Sym : Type u} (k : ℕ) : RegularArg Sym → GenTerm Sym → Formula Sym
  | .sym c, u => .eq u (.sym c)
  | .term t, u => valTerm k t u

/-- Conjunction $\mathrm{val}_{\mathbf{t}}(\mathbf{Z})$ for a tuple of regular arguments and
target terms (Section 5.1). -/
@[expose]
def valArgs {Sym : Type u} (k : ℕ) (ts : List (RegularArg Sym)) (zs : List (GenTerm Sym)) :
    Formula Sym :=
  Formula.bigAnd ((ts.zip zs).map fun p => valArg k p.1 p.2)

/-- Formula $\mathrm{val}_{t_1..t_2}(u)$ for an interval term (Section 5.1):
$\exists I J K\,(\mathrm{val}_{t_1}(I) \land \mathrm{val}_{t_2}(J) \land I \le K \le J \land
u = K)$. -/
@[expose]
def valInterval {Sym : Type u} (t₁ t₂ : RegularTerm) (u : GenTerm Sym) : Formula Sym :=
  let i : IntVar := ⟨0⟩
  let j : IntVar := ⟨1⟩
  let k : IntVar := ⟨2⟩
  .existsInt i (.existsInt j (.existsInt k
    (.conj (valTerm 3 t₁ (.ofInt (.var i)))
      (.conj (valTerm 3 t₂ (.ofInt (.var j)))
        (.conj (.cmp .le (.ofInt (.var i)) (.ofInt (.var k)))
          (.conj (.cmp .le (.ofInt (.var k)) (.ofInt (.var j)))
            (.eq u (.ofInt (.var k)))))))))

/-- Translation $\tau^B$ of a single body element (Section 5.1). -/
@[expose]
def tauBBodyElem {Sym : Type u} : BodyElem Sym → Formula Sym
  | .posAtom a =>
    let zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
    Formula.existsGens zs
      (.conj (valArgs 0 a.args (zs.map GenTerm.var)) (.atom a.pred (zs.map GenTerm.var)))
  | .negAtom a =>
    let zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
    Formula.existsGens zs
      (.conj (valArgs 0 a.args (zs.map GenTerm.var)) (.neg (.atom a.pred (zs.map GenTerm.var))))
  | .comp (.cmp op a₁ a₂) =>
    let base := freshGenVarIdx (a₁.vars ++ a₂.vars)
    let z₁ : GenVar := ⟨base⟩
    let z₂ : GenVar := ⟨base + 1⟩
    .existsGen z₁ (.existsGen z₂
      (.conj (.conj (valArg 0 a₁ (.var z₁)) (valArg 0 a₂ (.var z₂)))
        (Formula.ofCmpOp op (.var z₁) (.var z₂))))
  | .comp (.interval t₁ t₂ t₃) =>
    let base := freshGenVarIdx (t₁.vars ++ t₂.vars ++ t₃.vars)
    let z₁ : GenVar := ⟨base⟩
    let z₂ : GenVar := ⟨base + 1⟩
    .existsGen z₁ (.existsGen z₂
      (.conj (valTerm 0 t₁ (.var z₁))
        (.conj (valInterval t₂ t₃ (.var z₂)) (.eq (.var z₁) (.var z₂)))))

/-- Translation $\tau^B$ of a rule body $B_1 \land B_2 \land \cdots$ (Section 5.1). -/
@[expose]
def tauBBody {Sym : Type u} (body : List (BodyElem Sym)) : Formula Sym :=
  Formula.bigAnd (body.map tauBBodyElem)

/-- Fandinno et al. rule formula $F'_R$ (Section 5.1). -/
@[expose]
def fandinnoRuleFormula {Sym : Type u} (R : RegularRule Sym) (V : List GenVar) : Formula Sym :=
  match R.head with
  | .basic a => .conj (tauBBody R.body) (valArgs 0 a.args (V.map GenTerm.var))
  | .choice a =>
    .conj (.conj (tauBBody R.body) (valArgs 0 a.args (V.map GenTerm.var)))
      (.atom a.pred (V.map GenTerm.var))
  | .constraint => .falsum

/-- Completed definition of `ps` in `prog` in the sense of Fandinno et al. parameterized by fresh
general variables `V` (Section 5.1). -/
noncomputable def fandinnoCompletedDefOf {Sym : Type u} (prog : RegularProgram Sym)
    (ps : PredSym Sym) (V : List GenVar) : Formula Sym :=
  Formula.forallGens V
    (.iff (.atom ps.name (V.map GenTerm.var))
      (Formula.bigOr ((prog.definitionOf ps).map fun R =>
        Formula.existsGens R.vars (fandinnoRuleFormula R V))))

/-- Canonical completed definition of `ps` in `prog` in the sense of Fandinno et al. -/
noncomputable def fandinnoCompletedDef {Sym : Type u} (prog : RegularProgram Sym)
    (ps : PredSym Sym) : Formula Sym :=
  fandinnoCompletedDefOf prog ps (genVarBlock (freshGenVarIdx prog.vars) ps.arity)

/-- Fandinno et al. completion $\mathrm{COMP}(\Pi)$ of a regular program (Section 5.1). -/
def comp {Sym : Type u} (prog : RegularProgram Sym) : Set (Formula Sym) :=
  {φ | (∃ ps ∈ prog.predSyms, φ = fandinnoCompletedDef prog ps) ∨
       (∃ R ∈ prog, R.head = .constraint ∧
         φ = (Formula.neg (tauBBody R.body)).universalClosure)}

/-- Membership characterization for `comp`. -/
theorem mem_comp_iff {Sym : Type u} {prog : RegularProgram Sym} {φ : Formula Sym} :
    φ ∈ comp prog ↔
      (∃ ps ∈ prog.predSyms, φ = fandinnoCompletedDef prog ps) ∨
      (∃ R ∈ prog, R.head = .constraint ∧
        φ = (Formula.neg (tauBBody R.body)).universalClosure) :=
  Iff.rfl

/-- Semantic characterization of `fandinnoCompletedDefOf`. -/
theorem satisfies_fandinnoCompletedDefOf_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {prog : RegularProgram Sym} {ps : PredSym Sym} {V : List GenVar} :
    Satisfies M ρ (fandinnoCompletedDefOf prog ps V) ↔
      ∀ vs : List M.Gen, vs.length = V.length →
        (M.pred ps.name ((V.map GenTerm.var).map (evalGenTerm M (ρ.updateGens V vs))) ↔
          ∃ R ∈ prog.definitionOf ps,
            Satisfies M (ρ.updateGens V vs)
              (Formula.existsGens R.vars (fandinnoRuleFormula R V))) := by
  unfold fandinnoCompletedDefOf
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

/-- Semantic characterization of `fandinnoCompletedDef`. -/
theorem satisfies_fandinnoCompletedDef_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {prog : RegularProgram Sym} {ps : PredSym Sym} :
    Satisfies M ρ (fandinnoCompletedDef prog ps) ↔
      Satisfies M ρ (fandinnoCompletedDefOf prog ps
        (genVarBlock (freshGenVarIdx prog.vars) ps.arity)) :=
  Iff.rfl

/-! ### Free-Variable and Semantic Properties of `val` and `τ^B` -/

/-- Free integer variables of `valTerm k t u` all belong to `u.intVars`, provided every integer
variable of `u` has index `< k`. -/
theorem mem_freeIntVars_valTerm {Sym : Type u} {k : ℕ} {t : RegularTerm} {u : GenTerm Sym}
    (hu : ∀ i ∈ u.intVars, i.idx < k) {j : IntVar} (hj : j ∈ (valTerm k t u).freeIntVars) :
    j ∈ u.intVars := by
  induction t generalizing k u with
  | num _ =>
    simp only [valTerm, Formula.freeIntVars_eq, GenTerm.intVars_ofInt, IntTerm.intVars_num,
      List.append_nil] at hj
    exact hj
  | var _ =>
    simp only [valTerm, Formula.freeIntVars_eq, GenTerm.intVars_var, List.append_nil] at hj
    exact hj
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [valTerm, Formula.freeIntVars_existsInt, Formula.freeIntVars_conj,
      Formula.freeIntVars_eq, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append,
      GenTerm.intVars_ofInt, IntTerm.intVars_binOp, IntTerm.intVars_var, List.mem_singleton] at hj
    rcases hj with ⟨⟨hbody, hne2⟩, hne1⟩
    rcases hbody with (hju | hjeq1 | hjeq2) | (hj1 | hj2)
    · exact hju
    · exact absurd hjeq1 hne1
    · exact absurd hjeq2 hne2
    · have h1 := ih₁ (fun i hi => by
        simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
        subst hi; dsimp; omega) hj1
      simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at h1
      exact absurd h1 hne1
    · have h2 := ih₂ (fun i hi => by
        simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
        subst hi; dsimp; omega) hj2
      simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at h2
      exact absurd h2 hne2

/-- When `u` has no integer variables (for example `u = .var z`), `valTerm k t u` has no free
integer variables. -/
theorem freeIntVars_valTerm_eq_nil {Sym : Type u} {k : ℕ} {t : RegularTerm} {u : GenTerm Sym}
    (hu : u.intVars = []) : (valTerm k t u).freeIntVars = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun j hj => ?_
  have hmem := mem_freeIntVars_valTerm (by simp [hu]) hj
  simp [hu] at hmem

/-- `valArg k a u` has no free integer variables when `u` has no integer variables. -/
theorem freeIntVars_valArg_eq_nil {Sym : Type u} {k : ℕ} {a : RegularArg Sym} {u : GenTerm Sym}
    (hu : u.intVars = []) : (valArg k a u).freeIntVars = [] := by
  cases a with
  | sym _ =>
    simp only [valArg, Formula.freeIntVars_eq, GenTerm.intVars_sym, List.append_nil]
    exact hu
  | term t => exact freeIntVars_valTerm_eq_nil hu

/-- `valArgs k ts (zs.map GenTerm.var)` has no free integer variables. -/
theorem freeIntVars_valArgs_vars {Sym : Type u} (k : ℕ) (ts : List (RegularArg Sym))
    (zs : List GenVar) : (valArgs k ts (zs.map GenTerm.var)).freeIntVars = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun j hj => ?_
  simp only [valArgs, mem_freeIntVars_bigAnd_iff, List.mem_map] at hj
  rcases hj with ⟨_, ⟨⟨a, u⟩, hmem, rfl⟩, hj'⟩
  have hu : u ∈ zs.map GenTerm.var := (List.of_mem_zip hmem).2
  simp only [List.mem_map] at hu
  rcases hu with ⟨z, _, rfl⟩
  have hnil := freeIntVars_valArg_eq_nil (k := k) (a := a) (u := GenTerm.var z) rfl
  rw [hnil] at hj'
  cases hj'

/-- `valInterval t₁ t₂ (.var z)` has no free integer variables. -/
theorem freeIntVars_valInterval_var {Sym : Type u} (t₁ t₂ : RegularTerm) (z : GenVar) :
    (valInterval (Sym := Sym) t₁ t₂ (.var z)).freeIntVars = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun j hj => ?_
  simp only [valInterval, Formula.freeIntVars_existsInt, Formula.freeIntVars_conj,
    Formula.freeIntVars_cmp, Formula.freeIntVars_eq, List.mem_filter, bne_iff_ne, ne_eq,
    List.mem_append, GenTerm.intVars_ofInt, GenTerm.intVars_var, IntTerm.intVars_var,
    List.mem_singleton] at hj
  rcases hj with ⟨⟨⟨hbody, hne2⟩, hne1⟩, hne0⟩
  rcases hbody with hj1 | hj2 | (hj0 | hj2') | (hj2' | hj1') | (h | hj2')
  · have h := mem_freeIntVars_valTerm (fun i hi => by
      simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
      subst hi; decide) hj1
    simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at h
    exact hne0 h
  · have h := mem_freeIntVars_valTerm (fun i hi => by
      simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
      subst hi; decide) hj2
    simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at h
    exact hne1 h
  · exact hne0 hj0
  · exact hne2 hj2'
  · exact hne2 hj2'
  · exact hne1 hj1'
  · cases h
  · exact hne2 hj2'

/-- Free integer variables of `existsGens xs φ` equal those of `φ`. -/
theorem freeIntVars_existsGens {Sym : Type u} (xs : List GenVar) (φ : Formula Sym) :
    (Formula.existsGens xs φ).freeIntVars = φ.freeIntVars := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

/-- `tauBBodyElem b` has no free integer variables. -/
theorem freeIntVars_tauBBodyElem {Sym : Type u} (b : BodyElem Sym) :
    (tauBBodyElem b).freeIntVars = [] := by
  cases b with
  | posAtom a =>
    simp [tauBBodyElem, freeIntVars_existsGens, freeIntVars_valArgs_vars]
  | negAtom a =>
    simp [tauBBodyElem, freeIntVars_existsGens, freeIntVars_valArgs_vars]
  | comp c =>
    cases c with
    | cmp op a₁ a₂ =>
      simp [tauBBodyElem, freeIntVars_valArg_eq_nil (u := .var _) rfl, freeIntVars_ofCmpOp]
    | interval t₁ t₂ t₃ =>
      simp [tauBBodyElem, freeIntVars_valTerm_eq_nil (u := .var _) rfl, freeIntVars_valInterval_var]

/-- `tauBBody body` has no free integer variables. -/
theorem freeIntVars_tauBBody {Sym : Type u} (body : List (BodyElem Sym)) :
    (tauBBody body).freeIntVars = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun j hj => ?_
  simp only [tauBBody, mem_freeIntVars_bigAnd_iff, List.mem_map] at hj
  rcases hj with ⟨_, ⟨b, _, rfl⟩, hb⟩
  rw [freeIntVars_tauBBodyElem] at hb
  cases hb

/-- `fandinnoRuleFormula R V` has no free integer variables. -/
theorem freeIntVars_fandinnoRuleFormula {Sym : Type u} (R : RegularRule Sym) (V : List GenVar) :
    (fandinnoRuleFormula R V).freeIntVars = [] := by
  cases h : R.head with
  | constraint => simp [fandinnoRuleFormula, h]
  | basic a =>
    simp [fandinnoRuleFormula, h, freeIntVars_tauBBody, freeIntVars_valArgs_vars]
  | choice a =>
    simp [fandinnoRuleFormula, h, freeIntVars_tauBBody, freeIntVars_valArgs_vars]

/-- Free general variables of `valTerm k t u` are contained in `u.genVars ++ t.vars`. -/
theorem mem_freeGenVars_valTerm {Sym : Type u} {k : ℕ} {t : RegularTerm} {u : GenTerm Sym}
    {x : GenVar} (hx : x ∈ (valTerm k t u).freeGenVars) :
    x ∈ u.genVars ∨ x ∈ t.vars := by
  induction t generalizing k u with
  | num _ =>
    simp only [valTerm, Formula.freeGenVars_eq, GenTerm.genVars_ofInt, List.append_nil] at hx
    exact Or.inl hx
  | var y =>
    simp only [valTerm, Formula.freeGenVars_eq, GenTerm.genVars_var, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hu | rfl
    · exact Or.inl hu
    · exact Or.inr (by simp)
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [valTerm, Formula.freeGenVars_existsInt, Formula.freeGenVars_conj,
      Formula.freeGenVars_eq, GenTerm.genVars_ofInt, List.mem_append] at hx
    rcases hx with (hu | hnil) | (h1 | h2)
    · exact Or.inl hu
    · cases hnil
    · rcases ih₁ h1 with hnil | ht1
      · cases hnil
      · exact Or.inr (by simp [ht1])
    · rcases ih₂ h2 with hnil | ht2
      · cases hnil
      · exact Or.inr (by simp [ht2])

/-- Semantic evaluation of `valTerm`: `valTerm k t u` holds iff `evalGenTerm M ρ u` matches the
recursive integer-arithmetic evaluation relation `ValRel M ρ t`. -/
@[expose]
def ValRel {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym) (ρ : Valuation M) :
    RegularTerm → M.Gen → Prop
  | .num n, g => g = M.coeInt (M.num n)
  | .var x, g => g = ρ.gen x
  | .binOp op t₁ t₂, g =>
    ∃ a₁ a₂ : M.IntDom,
      g = M.coeInt (M.arith op a₁ a₂) ∧
      ValRel M ρ t₁ (M.coeInt a₁) ∧ ValRel M ρ t₂ (M.coeInt a₂)

/-- `ValRel` depends only on the general-variable assignment `ρ.gen`. -/
theorem valRel_updateInt {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    (ρ : Valuation M) (i : IntVar) (a : M.IntDom) (t : RegularTerm) (g : M.Gen) :
    ValRel M (ρ.updateInt i a) t g ↔ ValRel M ρ t g := by
  induction t generalizing g with
  | num _ => exact Iff.rfl
  | var _ => exact Iff.rfl
  | binOp _ _ _ ih₁ ih₂ =>
    simp only [ValRel, ih₁, ih₂]

/-- Fundamental semantic characterization of `valTerm`: whenever all integer variables of `u` have
index `< k`, `Satisfies M ρ (valTerm k t u) ↔ ValRel M ρ t (evalGenTerm M ρ u)`. -/
theorem satisfies_valTerm_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {k : ℕ} {t : RegularTerm} {u : GenTerm Sym}
    (hu : ∀ i ∈ u.intVars, i.idx < k) :
    Satisfies M ρ (valTerm k t u) ↔ ValRel M ρ t (evalGenTerm M ρ u) := by
  induction t generalizing k u ρ with
  | num n => simp [valTerm, ValRel]
  | var x => simp [valTerm, ValRel]
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [valTerm, satisfies_existsInt, satisfies_conj, satisfies_eq, ValRel]
    refine exists_congr fun a₁ => exists_congr fun a₂ => ?_
    have heval :
        evalGenTerm M ((ρ.updateInt ⟨k⟩ a₁).updateInt ⟨k + 1⟩ a₂) u = evalGenTerm M ρ u := by
      refine evalGenTerm_congr (fun _ _ => rfl) fun i hi => ?_
      have hlt := hu i hi
      have hne1 : i ≠ ⟨k⟩ := fun h => by subst h; dsimp at hlt; omega
      have hne2 : i ≠ ⟨k + 1⟩ := fun h => by subst h; dsimp at hlt; omega
      rw [Valuation.updateInt_of_ne _ hne2, Valuation.updateInt_of_ne _ hne1]
    have hne : (⟨k⟩ : IntVar) ≠ ⟨k + 1⟩ := fun h => by
      have := congrArg IntVar.idx h; dsimp at this; omega
    have hrhs :
        evalGenTerm M ((ρ.updateInt ⟨k⟩ a₁).updateInt ⟨k + 1⟩ a₂)
            (.ofInt (.binOp op (.var ⟨k⟩) (.var ⟨k + 1⟩))) =
          M.coeInt (M.arith op a₁ a₂) := by
      simp
    rw [heval, hrhs]
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · rw [ih₁ (fun i hi => by
        simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
        subst hi; dsimp; omega)]
      simp [Valuation.updateInt_self, valRel_updateInt]
    · rw [ih₂ (fun i hi => by
        simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
        subst hi; dsimp; omega)]
      simp [Valuation.updateInt_self, valRel_updateInt]

/-- Satisfaction of `valTerm k t u` depends on `u` only through `evalGenTerm M ρ u`, and is
independent of the fresh counter `k` (assuming all integer variables of `u` have index `< k`). -/
theorem satisfies_valTerm_congr_target {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {k₁ k₂ : ℕ} {t : RegularTerm} {u₁ u₂ : GenTerm Sym}
    (hu₁ : ∀ i ∈ u₁.intVars, i.idx < k₁) (hu₂ : ∀ i ∈ u₂.intVars, i.idx < k₂)
    (heq : evalGenTerm M ρ u₁ = evalGenTerm M ρ u₂) :
    Satisfies M ρ (valTerm k₁ t u₁) ↔ Satisfies M ρ (valTerm k₂ t u₂) := by
  rw [satisfies_valTerm_iff hu₁, satisfies_valTerm_iff hu₂, heq]

/-- Semantic characterization of `valArg` for target `u` with integer variables `< k`. -/
@[expose]
def ValArgRel {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym) (ρ : Valuation M) :
    RegularArg Sym → M.Gen → Prop
  | .sym c, g => g = M.sym c
  | .term t, g => ValRel M ρ t g

/-- `Satisfies M ρ (valArg k a u) ↔ ValArgRel M ρ a (evalGenTerm M ρ u)`. -/
theorem satisfies_valArg_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {k : ℕ} {a : RegularArg Sym} {u : GenTerm Sym}
    (hu : ∀ i ∈ u.intVars, i.idx < k) :
    Satisfies M ρ (valArg k a u) ↔ ValArgRel M ρ a (evalGenTerm M ρ u) := by
  cases a with
  | sym c => simp [valArg, ValArgRel]
  | term t => exact satisfies_valTerm_iff hu


theorem valRel_congr_int {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ₁ ρ₂ : Valuation M} {t : RegularTerm} {g : M.Gen}
    (hg : ∀ x, ρ₁.gen x = ρ₂.gen x) :
    ValRel M ρ₁ t g ↔ ValRel M ρ₂ t g := by
  induction t generalizing g with
  | num _ => exact Iff.rfl
  | var x => simp [ValRel, hg x]
  | binOp op t₁ t₂ ih₁ ih₂ =>
    simp only [ValRel]
    exact exists_congr fun a => exists_congr fun b =>
      and_congr Iff.rfl (and_congr ih₁ ih₂)

/-! ### Constructor and Semantic Characterization API for `val`, `τ^B`, and `F'_R` -/

@[simp] theorem valTerm_num {Sym : Type u} (k : ℕ) (n : ℤ) (u : GenTerm Sym) :
    valTerm k (.num n) u = .eq u (.ofInt (.num n)) := rfl
@[simp] theorem valTerm_var {Sym : Type u} (k : ℕ) (x : GenVar) (u : GenTerm Sym) :
    valTerm k (.var x) u = .eq u (.var x) := rfl

@[simp] theorem valArg_sym {Sym : Type u} (k : ℕ) (c : Sym) (u : GenTerm Sym) :
    valArg k (.sym c) u = .eq u (.sym c) := rfl
@[simp] theorem valArg_term {Sym : Type u} (k : ℕ) (t : RegularTerm) (u : GenTerm Sym) :
    valArg k (.term t) u = valTerm k t u := rfl

@[simp] theorem valArgs_nil_left {Sym : Type u} (k : ℕ) (zs : List (GenTerm Sym)) :
    valArgs k ([] : List (RegularArg Sym)) zs = .truth := rfl
@[simp] theorem valArgs_nil_right {Sym : Type u} (k : ℕ) (ts : List (RegularArg Sym)) :
    valArgs k ts [] = .truth := by
  cases ts <;> rfl
@[simp] theorem valArgs_cons_cons {Sym : Type u} (k : ℕ) (a : RegularArg Sym)
    (ts : List (RegularArg Sym)) (z : GenTerm Sym) (zs : List (GenTerm Sym)) :
    valArgs k (a :: ts) (z :: zs) = .conj (valArg k a z) (valArgs k ts zs) := rfl

theorem satisfies_valArgs_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {k : ℕ} {ts : List (RegularArg Sym)} {zs : List (GenTerm Sym)} :
    Satisfies M ρ (valArgs k ts zs) ↔
      ∀ p ∈ ts.zip zs, Satisfies M ρ (valArg k p.1 p.2) := by
  unfold valArgs
  rw [satisfies_bigAnd_iff]
  simp only [List.mem_map]
  constructor
  · intro h p hp; exact h _ ⟨p, hp, rfl⟩
  · rintro h _ ⟨p, hp, rfl⟩; exact h p hp

theorem satisfies_valArgs_iff_valArgRel {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {k : ℕ} {ts : List (RegularArg Sym)} {zs : List (GenTerm Sym)}
    (hlen : ts.length = zs.length)
    (hz : ∀ z ∈ zs, ∀ i ∈ z.intVars, i.idx < k) :
    Satisfies M ρ (valArgs k ts zs) ↔
      List.Forall₂ (fun a g => ValArgRel M ρ a g) ts (zs.map (evalGenTerm M ρ)) := by
  induction ts generalizing zs with
  | nil =>
    cases zs with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a ts ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [valArgs_cons_cons, satisfies_conj, List.map_cons, List.forall₂_cons]
      have hz1 : ∀ i ∈ z.intVars, i.idx < k := hz z List.mem_cons_self
      have hzs : ∀ z' ∈ zs, ∀ i ∈ z'.intVars, i.idx < k :=
        fun z' hz' => hz z' (List.mem_cons_of_mem _ hz')
      exact and_congr (satisfies_valArg_iff hz1) (ih hlen hzs)

@[simp] theorem valRel_num {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {n : ℤ} {g : M.Gen} :
    ValRel M ρ (.num n) g ↔ g = M.coeInt (M.num n) := Iff.rfl

@[simp] theorem valRel_var {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {x : GenVar} {g : M.Gen} :
    ValRel M ρ (.var x) g ↔ g = ρ.gen x := Iff.rfl

theorem valRel_binOp_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {op : ArithOp} {t₁ t₂ : RegularTerm} {g : M.Gen} :
    ValRel M ρ (.binOp op t₁ t₂) g ↔
      ∃ a b : M.IntDom, g = M.coeInt (M.arith op a b) ∧
        ValRel M ρ t₁ (M.coeInt a) ∧ ValRel M ρ t₂ (M.coeInt b) := Iff.rfl

@[simp] theorem valArgRel_sym {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {c : Sym} {g : M.Gen} :
    ValArgRel M ρ (.sym c) g ↔ g = M.sym c := Iff.rfl

@[simp] theorem valArgRel_term {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {t : RegularTerm} {g : M.Gen} :
    ValArgRel M ρ (.term t) g ↔ ValRel M ρ t g := Iff.rfl

theorem satisfies_valInterval_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {t₁ t₂ : RegularTerm} {u : GenTerm Sym}
    (hu : ∀ i ∈ u.intVars, 3 ≤ i.idx) :
    Satisfies M ρ (valInterval t₁ t₂ u) ↔
      ∃ a b c : M.IntDom,
        ValRel M ρ t₁ (M.coeInt a) ∧ ValRel M ρ t₂ (M.coeInt b) ∧
        M.cmp .le (M.coeInt a) (M.coeInt c) ∧ M.cmp .le (M.coeInt c) (M.coeInt b) ∧
        evalGenTerm M ρ u = M.coeInt c := by
  unfold valInterval
  simp only [satisfies_existsInt, satisfies_conj, satisfies_cmp, satisfies_eq,
    evalGenTerm_ofInt, evalIntTerm_var]
  have h01 : (⟨0⟩ : IntVar) ≠ ⟨1⟩ := by simp
  have h02 : (⟨0⟩ : IntVar) ≠ ⟨2⟩ := by simp
  have h12 : (⟨1⟩ : IntVar) ≠ ⟨2⟩ := by simp
  refine exists_congr fun a => exists_congr fun b => exists_congr fun c => ?_
  have h1 : Satisfies M (((ρ.updateInt ⟨0⟩ a).updateInt ⟨1⟩ b).updateInt ⟨2⟩ c)
      (valTerm 3 t₁ (.ofInt (.var ⟨0⟩))) ↔ ValRel M ρ t₁ (M.coeInt a) := by
    rw [satisfies_valTerm_iff (by
      intro i hi
      simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
      subst hi; decide)]
    simp only [evalGenTerm_ofInt, evalIntTerm_var, Valuation.updateInt_of_ne _ h02,
      Valuation.updateInt_of_ne _ h01, Valuation.updateInt_self]
    exact valRel_congr_int (fun x => by simp)
  have h2 : Satisfies M (((ρ.updateInt ⟨0⟩ a).updateInt ⟨1⟩ b).updateInt ⟨2⟩ c)
      (valTerm 3 t₂ (.ofInt (.var ⟨1⟩))) ↔ ValRel M ρ t₂ (M.coeInt b) := by
    rw [satisfies_valTerm_iff (by
      intro i hi
      simp only [GenTerm.intVars_ofInt, IntTerm.intVars_var, List.mem_singleton] at hi
      subst hi; decide)]
    simp only [evalGenTerm_ofInt, evalIntTerm_var, Valuation.updateInt_of_ne _ h12,
      Valuation.updateInt_self]
    exact valRel_congr_int (fun x => by simp)
  have huEq : evalGenTerm M (((ρ.updateInt ⟨0⟩ a).updateInt ⟨1⟩ b).updateInt ⟨2⟩ c) u =
      evalGenTerm M ρ u := by
    refine evalGenTerm_congr (fun x _ => by simp) (fun i hi => ?_)
    have hge := hu i hi
    have hi0 : i ≠ ⟨0⟩ := fun h => by subst h; dsimp at hge; omega
    have hi1 : i ≠ ⟨1⟩ := fun h => by subst h; dsimp at hge; omega
    have hi2 : i ≠ ⟨2⟩ := fun h => by subst h; dsimp at hge; omega
    simp [Valuation.updateInt_of_ne _ hi2, Valuation.updateInt_of_ne _ hi1,
      Valuation.updateInt_of_ne _ hi0]
  rw [h1, h2, huEq, Valuation.updateInt_of_ne _ h02, Valuation.updateInt_of_ne _ h01,
    Valuation.updateInt_self, Valuation.updateInt_of_ne _ h12, Valuation.updateInt_self,
    Valuation.updateInt_self]

theorem tauBBodyElem_posAtom_eq {Sym : Type u} (a : RegularAtom Sym) :
    tauBBodyElem (.posAtom a) =
      let zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
      Formula.existsGens zs
        (.conj (valArgs 0 a.args (zs.map GenTerm.var)) (.atom a.pred (zs.map GenTerm.var))) := rfl

theorem tauBBodyElem_negAtom_eq {Sym : Type u} (a : RegularAtom Sym) :
    tauBBodyElem (.negAtom a) =
      let zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
      Formula.existsGens zs
        (.conj (valArgs 0 a.args (zs.map GenTerm.var))
          (.neg (.atom a.pred (zs.map GenTerm.var)))) := rfl

theorem tauBBodyElem_cmp_eq {Sym : Type u} (op : CmpOp) (a₁ a₂ : RegularArg Sym) :
    tauBBodyElem (.comp (.cmp op a₁ a₂)) =
      let base := freshGenVarIdx (a₁.vars ++ a₂.vars)
      .existsGen ⟨base⟩ (.existsGen ⟨base + 1⟩
        (.conj (.conj (valArg 0 a₁ (.var ⟨base⟩)) (valArg 0 a₂ (.var ⟨base + 1⟩)))
          (Formula.ofCmpOp op (.var ⟨base⟩) (.var ⟨base + 1⟩)))) := rfl

theorem tauBBodyElem_interval_eq {Sym : Type u} (t₁ t₂ t₃ : RegularTerm) :
    tauBBodyElem (Sym := Sym) (.comp (.interval t₁ t₂ t₃)) =
      let base := freshGenVarIdx (t₁.vars ++ t₂.vars ++ t₃.vars)
      .existsGen ⟨base⟩ (.existsGen ⟨base + 1⟩
        (.conj (valTerm 0 t₁ (.var ⟨base⟩))
          (.conj (valInterval t₂ t₃ (.var ⟨base + 1⟩)) (.eq (.var ⟨base⟩) (.var ⟨base + 1⟩))))) :=
  rfl

@[simp] theorem tauBBody_nil {Sym : Type u} :
    tauBBody ([] : List (BodyElem Sym)) = .truth := rfl

@[simp] theorem tauBBody_cons {Sym : Type u} (b : BodyElem Sym) (bs : List (BodyElem Sym)) :
    tauBBody (b :: bs) = .conj (tauBBodyElem b) (tauBBody bs) := rfl

theorem satisfies_tauBBody_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {body : List (BodyElem Sym)} :
    Satisfies M ρ (tauBBody body) ↔ ∀ b ∈ body, Satisfies M ρ (tauBBodyElem b) := by
  unfold tauBBody
  rw [satisfies_bigAnd_iff]
  simp only [List.mem_map]
  constructor
  · intro h b hb; exact h _ ⟨b, hb, rfl⟩
  · rintro h _ ⟨b, hb, rfl⟩; exact h b hb

theorem fandinnoRuleFormula_basic {Sym : Type u} {R : RegularRule Sym} {a : RegularAtom Sym}
    (h : R.head = .basic a) (V : List GenVar) :
    fandinnoRuleFormula R V = .conj (tauBBody R.body) (valArgs 0 a.args (V.map GenTerm.var)) := by
  simp [fandinnoRuleFormula, h]

theorem fandinnoRuleFormula_choice {Sym : Type u} {R : RegularRule Sym} {a : RegularAtom Sym}
    (h : R.head = .choice a) (V : List GenVar) :
    fandinnoRuleFormula R V =
      .conj (.conj (tauBBody R.body) (valArgs 0 a.args (V.map GenTerm.var)))
        (.atom a.pred (V.map GenTerm.var)) := by
  simp [fandinnoRuleFormula, h]

theorem fandinnoRuleFormula_constraint {Sym : Type u} {R : RegularRule Sym}
    (h : R.head = .constraint) (V : List GenVar) :
    fandinnoRuleFormula R V = .falsum := by
  simp [fandinnoRuleFormula, h]

theorem mem_freeGenVars_existsGens {Sym : Type u} {xs : List GenVar} {φ : Formula Sym}
    {y : GenVar} (h : y ∈ (Formula.existsGens xs φ).freeGenVars) :
    y ∈ φ.freeGenVars ∧ y ∉ xs := by
  induction xs with
  | nil => exact ⟨h, by simp⟩
  | cons z zs ih =>
    simp only [Formula.existsGens_cons, Formula.freeGenVars_existsGen,
      List.mem_filter, bne_iff_ne, ne_eq] at h
    rcases ih h.1 with ⟨hφ, hzs⟩
    exact ⟨hφ, by simp [h.2, hzs]⟩

theorem mem_freeGenVars_tauBBodyElem {Sym : Type u} {b : BodyElem Sym} {y : GenVar}
    (hy : y ∈ (tauBBodyElem b).freeGenVars) : y ∈ b.vars := by
  cases b with
  | posAtom a =>
    rcases mem_freeGenVars_existsGens hy with ⟨hybody, hynot⟩
    simp only [Formula.freeGenVars_conj, List.mem_append] at hybody
    rcases hybody with hyval | hyat
    · simp only [valArgs, mem_freeGenVars_bigAnd_iff, List.mem_map] at hyval
      rcases hyval with ⟨_, ⟨⟨arg, u⟩, hzip, rfl⟩, hyarg⟩
      have harg : arg ∈ a.args := (List.of_mem_zip hzip).1
      have hu : u ∈ (genVarBlock (freshGenVarIdx a.vars) a.args.length).map GenTerm.var :=
        (List.of_mem_zip hzip).2
      simp only [List.mem_map] at hu
      rcases hu with ⟨z, hz, rfl⟩
      cases arg with
      | sym _ =>
        simp only [valArg, Formula.freeGenVars_eq, GenTerm.genVars_var, GenTerm.genVars_sym,
          List.append_nil, List.mem_singleton] at hyarg
        subst hyarg; exact absurd hz hynot
      | term t =>
        rcases mem_freeGenVars_valTerm hyarg with huz | hyt
        · simp only [GenTerm.genVars_var, List.mem_singleton] at huz
          subst huz; exact absurd hz hynot
        · exact RegularAtom.mem_vars_iff.mpr ⟨.term t, harg, hyt⟩
    · simp only [Formula.freeGenVars_atom, List.mem_flatMap, List.mem_map] at hyat
      rcases hyat with ⟨_, ⟨z, hz, rfl⟩, hyz⟩
      simp only [GenTerm.genVars_var, List.mem_singleton] at hyz
      subst hyz; exact absurd hz hynot
  | negAtom a =>
    rcases mem_freeGenVars_existsGens hy with ⟨hybody, hynot⟩
    simp only [Formula.freeGenVars_conj, List.mem_append] at hybody
    rcases hybody with hyval | hyat
    · simp only [valArgs, mem_freeGenVars_bigAnd_iff, List.mem_map] at hyval
      rcases hyval with ⟨_, ⟨⟨arg, u⟩, hzip, rfl⟩, hyarg⟩
      have harg : arg ∈ a.args := (List.of_mem_zip hzip).1
      have hu : u ∈ (genVarBlock (freshGenVarIdx a.vars) a.args.length).map GenTerm.var :=
        (List.of_mem_zip hzip).2
      simp only [List.mem_map] at hu
      rcases hu with ⟨z, hz, rfl⟩
      cases arg with
      | sym _ =>
        simp only [valArg, Formula.freeGenVars_eq, GenTerm.genVars_var, GenTerm.genVars_sym,
          List.append_nil, List.mem_singleton] at hyarg
        subst hyarg; exact absurd hz hynot
      | term t =>
        rcases mem_freeGenVars_valTerm hyarg with huz | hyt
        · simp only [GenTerm.genVars_var, List.mem_singleton] at huz
          subst huz; exact absurd hz hynot
        · exact RegularAtom.mem_vars_iff.mpr ⟨.term t, harg, hyt⟩
    · simp only [Formula.freeGenVars_neg, Formula.freeGenVars_atom, List.mem_flatMap,
        List.mem_map] at hyat
      rcases hyat with ⟨_, ⟨z, hz, rfl⟩, hyz⟩
      simp only [GenTerm.genVars_var, List.mem_singleton] at hyz
      subst hyz; exact absurd hz hynot
  | comp c =>
    cases c with
    | cmp op a₁ a₂ =>
      simp only [tauBBodyElem, Formula.freeGenVars_existsGen, Formula.freeGenVars_conj,
        List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, freeGenVars_ofCmpOp,
        GenTerm.genVars_var, List.mem_singleton] at hy
      rcases hy with ⟨⟨(hy1 | hy2) | (hyz1 | hyz2), hne2⟩, hne1⟩
      · cases a₁ with
        | sym _ =>
          simp only [valArg, Formula.freeGenVars_eq, GenTerm.genVars_var, GenTerm.genVars_sym,
            List.append_nil, List.mem_singleton] at hy1
          exact absurd hy1 hne1
        | term t =>
          rcases mem_freeGenVars_valTerm hy1 with huz | hyt
          · simp only [GenTerm.genVars_var, List.mem_singleton] at huz
            exact absurd huz hne1
          · simp [hyt]
      · cases a₂ with
        | sym _ =>
          simp only [valArg, Formula.freeGenVars_eq, GenTerm.genVars_var, GenTerm.genVars_sym,
            List.append_nil, List.mem_singleton] at hy2
          exact absurd hy2 hne2
        | term t =>
          rcases mem_freeGenVars_valTerm hy2 with huz | hyt
          · simp only [GenTerm.genVars_var, List.mem_singleton] at huz
            exact absurd huz hne2
          · simp [hyt]
      · exact absurd hyz1 hne1
      · exact absurd hyz2 hne2
    | interval t₁ t₂ t₃ =>
      simp only [tauBBodyElem, valInterval, Formula.freeGenVars_existsGen,
        Formula.freeGenVars_existsInt, Formula.freeGenVars_conj, Formula.freeGenVars_cmp,
        Formula.freeGenVars_eq, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append,
        GenTerm.genVars_var, GenTerm.genVars_ofInt, List.mem_singleton] at hy
      rcases hy with ⟨⟨hy1 | (hyint | (hyz1 | hyz2)), hne2⟩, hne1⟩
      · rcases mem_freeGenVars_valTerm hy1 with huz | hyt
        · simp only [GenTerm.genVars_var, List.mem_singleton] at huz
          exact absurd huz hne1
        · simp [hyt]
      · rcases hyint with hyt2 | hyt3 | hnil | hnil | hyz
        · rcases mem_freeGenVars_valTerm hyt2 with h | hyt
          · cases h
          · simp [hyt]
        · rcases mem_freeGenVars_valTerm hyt3 with h | hyt
          · cases h
          · simp [hyt]
        · simp at hnil
        · simp at hnil
        · simp only [List.not_mem_nil, or_false] at hyz
          exact absurd hyz hne2
      · exact absurd hyz1 hne1
      · exact absurd hyz2 hne2

theorem mem_freeGenVars_tauBBody {Sym : Type u} {body : List (BodyElem Sym)} {y : GenVar}
    (hy : y ∈ (tauBBody body).freeGenVars) : ∃ b ∈ body, y ∈ b.vars := by
  simp only [tauBBody, mem_freeGenVars_bigAnd_iff, List.mem_map] at hy
  rcases hy with ⟨_, ⟨b, hb, rfl⟩, hby⟩
  exact ⟨b, hb, mem_freeGenVars_tauBBodyElem hby⟩

end Papers.arxiv_2305_15360
