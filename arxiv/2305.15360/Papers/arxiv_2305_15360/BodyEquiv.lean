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

public import Papers.arxiv_2305_15360.StableModels
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Term and Body Translation Equivalences: Lemmas 3–9

This module formalizes Lemmas 3–9 of Section 5.2 ("Main Lemma") of Vladimir Lifschitz, *On Program
Completion, with an Application to the Sum and Product Puzzle* (`arXiv:2305.15360`), proved
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2305_15360.lemma3`: equivalence of $\mathrm{val}_{\mathbf{t}}$
  with $\mathbf{Z} = f_R(\mathbf{t})$ under $\mathbf{I} = \mathbf{X}$.
* `Papers.arxiv_2305_15360.lemma4_pos`, `lemma4_neg`: equivalence of $f_R$ and
  $\tau^B$ on positive and negated regular atoms under $\mathbf{I} = \mathbf{X}$.
* `Papers.arxiv_2305_15360.lemma5`, `lemma6`: equivalence of
  $f_R$ and $\tau^B$ on comparisons and interval comparisons under $\mathbf{I} = \mathbf{X}$.
* `Papers.arxiv_2305_15360.lemma7`: equivalence of $f_R(\mathrm{Body})$ and
  $\tau^B(\mathrm{Body})$ under $\mathbf{I} = \mathbf{X}$.
* `Papers.arxiv_2305_15360.lemma8a`, `lemma8b`: sort-forcing implications
  $\tau^B(B_i) \to \exists I\,(I = X)$.
* `Papers.arxiv_2305_15360.lemma9_literal_counterexample`,
  `lemma9_counterexample_herbrand_stableModel`: compiling counterexamples to the literal statement
  of Lemma 9 when a critical variable occurs critically only in the rule head.
* `Papers.arxiv_2305_15360.lemma9_bodyCritical`, `lemma9_constraint`,
  `lemma9_rule_head_body`: sharp repairs of Lemma 9 for body-critical variables (hence all
  constraints) and for basic/choice rules including head $\mathrm{val}_{\mathbf{t}}(\mathbf{V})$.
-/

public section

namespace Papers.arxiv_2305_15360

universe u v w

/-! ### Critical-Variable Equality Formula $\mathbf{I} = \mathbf{X}$ and Helpers -/

/-- The conjunction $\mathbf{I} = \mathbf{X}$ equating `f x` and `x` for every `x ∈ xs`. -/
@[expose]
def critEqFormula {Sym : Type u} (xs : List GenVar) (f : GenVar → IntVar) : Formula Sym :=
  Formula.tupleEq (xs.map fun x => GenTerm.ofInt (.var (f x))) (xs.map GenTerm.var)

/-- Satisfaction characterization of `critEqFormula xs f`. -/
theorem satisfies_critEqFormula_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {xs : List GenVar} {f : GenVar → IntVar} :
    Satisfies M ρ (critEqFormula xs f) ↔ ∀ x ∈ xs, M.coeInt (ρ.int (f x)) = ρ.gen x := by
  unfold critEqFormula
  rw [satisfies_tupleEq_iff (by simp)]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq, evalGenTerm_ofInt, evalIntTerm_var, evalGenTerm_var,
      List.mem_cons]
    rw [ih]
    constructor
    · rintro ⟨hx, hxs⟩ y (rfl | hy)
      · exact hx
      · exact hxs y hy
    · intro h
      exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩

/-- Helper: mapping a `Nodup` list by a function injective on its elements stays `Nodup`. -/
theorem nodup_map_of_injOn {α β : Type*} {xs : List α} {f : α → β} (hnodup : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hx, hxs⟩
    refine List.nodup_cons.mpr ⟨?_, ih hxs fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])⟩
    intro hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hx ((hinj y (by simp [hy]) x (by simp) hfy) ▸ hy)

/-- Interpret a comparison operator `CmpOp` inside an arbitrary two-sorted structure `M`. -/
@[expose]
def CmpOp.evalIn {Sym : Type u} (M : TwoSortedStructure.{u, v, w} Sym) :
    CmpOp → M.Gen → M.Gen → Prop
  | .eq, a, b => a = b
  | .ne, a, b => M.cmp .ne a b
  | .lt, a, b => M.cmp .lt a b
  | .gt, a, b => M.cmp .gt a b
  | .le, a, b => M.cmp .le a b
  | .ge, a, b => M.cmp .ge a b

/-- Satisfaction of `Formula.ofCmpOp` equals `CmpOp.evalIn`. -/
theorem satisfies_ofCmpOp_iff {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    Satisfies M ρ (Formula.ofCmpOp op t₁ t₂) ↔
      op.evalIn M (evalGenTerm M ρ t₁) (evalGenTerm M ρ t₂) := by
  cases op <;> rfl

/-- `ValRel` depends only on the general variables occurring in the regular term. -/
theorem valRel_congr_gen {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ₁ ρ₂ : Valuation M} {t : RegularTerm} (h : ∀ x ∈ t.vars, ρ₁.gen x = ρ₂.gen x) (g : M.Gen) :
    ValRel M ρ₁ t g ↔ ValRel M ρ₂ t g := by
  induction t generalizing g with
  | num _ => exact Iff.rfl
  | var x => simp [h x (by simp)]
  | binOp _ t₁ t₂ ih₁ ih₂ =>
    simp only [valRel_binOp_iff]
    exact exists_congr fun a₁ => exists_congr fun a₂ => and_congr Iff.rfl <|
      and_congr (ih₁ (fun x hx => h x (by simp [hx])) _)
        (ih₂ (fun x hx => h x (by simp [hx])) _)

/-- `ValArgRel` depends only on the general variables occurring in the regular argument. -/
theorem valArgRel_congr_gen {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ₁ ρ₂ : Valuation M} {a : RegularArg Sym} (h : ∀ x ∈ a.vars, ρ₁.gen x = ρ₂.gen x)
    (g : M.Gen) : ValArgRel M ρ₁ a g ↔ ValArgRel M ρ₂ a g := by
  cases a with
  | sym _ => exact Iff.rfl
  | term t => exact valRel_congr_gen h g

/-! ### Core Value-Evaluation Lemma and Lemma 3 -/

/-- Under `∀ x ∈ crit, M.coeInt (ρ.int (f x)) = ρ.gen x`, `ValRel M ρ t g` holds iff
`g = evalGenTerm M ρ (renameTerm crit f t)`, for any regular term `t` whose arithmetic-scoped
variables lie in `crit`. -/
theorem valRel_iff_evalGenTerm_renameTerm {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {crit : List GenVar} {f : GenVar → IntVar}
    (heq : ∀ x ∈ crit, M.coeInt (ρ.int (f x)) = ρ.gen x)
    {t : RegularTerm} (hcrit : ∀ x ∈ t.arithVars, x ∈ crit) (g : M.Gen) :
    ValRel M ρ t g ↔ g = evalGenTerm M ρ (renameTerm crit f t) := by
  induction t generalizing g with
  | num n => simp
  | var x =>
    simp only [valRel_var, renameTerm_var]
    by_cases hx : x ∈ crit
    · simp only [hx, ↓reduceIte, evalGenTerm_ofInt, evalIntTerm_var, heq x hx]
    · simp only [hx, ↓reduceIte, evalGenTerm_var]
  | binOp op t₁ t₂ ih₁ ih₂ =>
    have hc1 : ∀ x ∈ t₁.vars, x ∈ crit := fun x hx =>
      hcrit x (by simp [hx])
    have hc2 : ∀ x ∈ t₂.vars, x ∈ crit := fun x hx =>
      hcrit x (by simp [hx])
    have hca1 : ∀ x ∈ t₁.arithVars, x ∈ crit := fun x hx =>
      hc1 x (RegularTerm.mem_vars_of_mem_arithVars hx)
    have hca2 : ∀ x ∈ t₂.arithVars, x ∈ crit := fun x hx =>
      hc2 x (RegularTerm.mem_vars_of_mem_arithVars hx)
    have hrt1 : renameTerm (Sym := Sym) crit f t₁ = .ofInt (renameIntTerm f t₁) :=
      renameTerm_eq_ofInt hc1
    have hrt2 : renameTerm (Sym := Sym) crit f t₂ = .ofInt (renameIntTerm f t₂) :=
      renameTerm_eq_ofInt hc2
    simp only [valRel_binOp_iff, renameTerm_binOp, evalGenTerm_ofInt, evalIntTerm_binOp]
    constructor
    · rintro ⟨a₁, a₂, rfl, h1, h2⟩
      have ha1 : M.coeInt a₁ = M.coeInt (evalIntTerm M ρ (renameIntTerm f t₁)) := by
        simpa [hrt1] using (ih₁ hca1 (M.coeInt a₁)).mp h1
      have ha2 : M.coeInt a₂ = M.coeInt (evalIntTerm M ρ (renameIntTerm f t₂)) := by
        simpa [hrt2] using (ih₂ hca2 (M.coeInt a₂)).mp h2
      rw [M.coeInt.injective ha1, M.coeInt.injective ha2]
    · intro hg
      refine ⟨evalIntTerm M ρ (renameIntTerm f t₁), evalIntTerm M ρ (renameIntTerm f t₂), hg,
        ?_, ?_⟩
      · exact (ih₁ hca1 _).mpr (by simp [hrt1])
      · exact (ih₂ hca2 _).mpr (by simp [hrt2])

/-- Same characterization for a regular argument `a` (symbolic constant or regular term). -/
theorem valArgRel_iff_evalGenTerm_renameArg {Sym : Type u} {M : TwoSortedStructure.{u, v, w} Sym}
    {ρ : Valuation M} {crit : List GenVar} {f : GenVar → IntVar}
    (heq : ∀ x ∈ crit, M.coeInt (ρ.int (f x)) = ρ.gen x)
    {a : RegularArg Sym} (hcrit : ∀ x ∈ a.arithVars, x ∈ crit) (g : M.Gen) :
    ValArgRel M ρ a g ↔ g = evalGenTerm M ρ (renameArg crit f a) := by
  cases a with
  | sym c => simp
  | term t => exact valRel_iff_evalGenTerm_renameTerm heq hcrit g

/-- Under `∀ x ∈ crit, M.coeInt (ρ.int (f x)) = ρ.gen x`, `valArgs` on variables `zs` matches
equality with `renameArg`. -/
theorem satisfies_valArgs_iff_eq_renameArg {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {ρ : Valuation M} {crit : List GenVar}
    {f : GenVar → IntVar} (heq : ∀ x ∈ crit, M.coeInt (ρ.int (f x)) = ρ.gen x)
    {ts : List (RegularArg Sym)} (hc : ∀ a ∈ ts, ∀ x ∈ a.arithVars, x ∈ crit)
    {zs : List GenVar} (hlen : zs.length = ts.length) :
    Satisfies M ρ (valArgs 0 ts (zs.map GenTerm.var)) ↔
      zs.map ρ.gen = ts.map (fun a => evalGenTerm M ρ (renameArg crit f a)) := by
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
      rw [List.map_cons, valArgs_cons_cons, satisfies_conj, List.map_cons, List.map_cons,
        List.cons.injEq, satisfies_valArg_iff (by simp), evalGenTerm_var,
        valArgRel_iff_evalGenTerm_renameArg heq (hc a (by simp))]
      exact and_congr Iff.rfl (ih (fun b hb => hc b (by simp [hb])) hlen)

/-- **Lemma 3** (`\label{lem3}`, Section 5.2; Lifschitz 2021, Lemma 1(i)):
If $\mathbf{t}$ is a list of symbolic constants and regular terms occurring in $R$, and
$\mathbf{Z}$ is a list of general variables not occurring in $R$, then
$\mathbf{I} = \mathbf{X} \to \forall \mathbf{Z}\,(\mathrm{val}_{\mathbf{t}}(\mathbf{Z})
\leftrightarrow \mathbf{Z} = f_R(\mathbf{t}))$ is logically valid. -/
theorem lemma3 {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (ts : List (RegularArg Sym))
    (htcrit : ∀ a ∈ ts, ∀ x ∈ a.arithVars, x ∈ R.criticalVars)
    (Z : List GenVar) (hZlen : Z.length = ts.length)
    (hZfresh : ∀ z ∈ Z, z ∉ R.vars) :
    IsLogicallyValid.{u, v, w}
      (.imp (critEqFormula R.criticalVars f)
        (Formula.forallGens Z
          (.iff (valArgs 0 ts (Z.map GenTerm.var))
            (Formula.tupleEq (Z.map GenTerm.var) (ts.map (renameArg R.criticalVars f)))))) := by
  intro M ρ
  simp only [Satisfies]
  rw [satisfies_critEqFormula_iff, satisfies_forallGens_iff]
  intro hIX as _
  simp only [Satisfies]
  have hIX' : ∀ x ∈ R.criticalVars,
      M.coeInt ((ρ.updateGens Z as).int (f x)) = (ρ.updateGens Z as).gen x := by
    intro x hx
    have hxR : x ∈ R.vars := RegularRule.mem_vars_of_mem_criticalVars hx
    have hxZ : x ∉ Z := fun h => hZfresh x h hxR
    rw [Valuation.updateGens_int, Valuation.updateGens_of_not_mem _ _ hxZ]
    exact hIX x hx
  have hlen : (Z.map (GenTerm.var (Sym := Sym))).length =
      (ts.map (renameArg R.criticalVars f)).length := by simp [hZlen]
  rw [satisfies_tupleEq_iff hlen, satisfies_valArgs_iff_eq_renameArg hIX' htcrit hZlen,
    List.map_map, List.map_map]
  rfl

/-! ### Lemmas 4, 5, 6, 7 -/

/-- Shared helper for Lemma 4: under `hIX`, `valArgs 0 a.args zs` at `ρ.updateGens zs gs` holds
iff `gs = a.args.map (evalGenTerm M ρ ∘ renameArg R.criticalVars f)`. -/
private theorem satisfies_valArgs_atom_fresh_iff {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {ρ : Valuation M} {R : RegularRule Sym}
    {f : GenVar → IntVar} (hIX : ∀ x ∈ R.criticalVars, M.coeInt (ρ.int (f x)) = ρ.gen x)
    {a : RegularAtom Sym} (hcrit : ∀ x ∈ a.arithVars, x ∈ R.criticalVars)
    {gs : List M.Gen} (hgs : gs.length = (genVarBlock (freshGenVarIdx a.vars) a.args.length).length)
    : Satisfies M (ρ.updateGens (genVarBlock (freshGenVarIdx a.vars) a.args.length) gs)
        (valArgs 0 a.args
          ((genVarBlock (freshGenVarIdx a.vars) a.args.length).map GenTerm.var)) ↔
      gs = a.args.map (fun arg => evalGenTerm M ρ (renameArg R.criticalVars f arg)) := by
  set zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
  have hlen : zs.length = a.args.length := length_genVarBlock _ _
  have hnodup : zs.Nodup := nodup_genVarBlock _ _
  have hfresh : ∀ z ∈ zs, z ∉ a.vars := fun z hz => not_mem_of_mem_genVarBlock_fresh hz
  have hcargs : ∀ arg ∈ a.args, ∀ x ∈ arg.arithVars, x ∈ R.criticalVars := fun arg harg x hx =>
    hcrit x (RegularAtom.mem_arithVars_iff.mpr ⟨arg, harg, hx⟩)
  have hmap : zs.map (ρ.updateGens zs gs).gen = gs := Valuation.map_updateGens_eq ρ hnodup hgs
  have hstep : ∀ (ts : List (RegularArg Sym)) (ws : List GenVar),
      (∀ arg ∈ ts, arg ∈ a.args) → ws.length = ts.length →
      (Satisfies M (ρ.updateGens zs gs) (valArgs 0 ts (ws.map GenTerm.var)) ↔
        ws.map (ρ.updateGens zs gs).gen =
          ts.map (fun arg => evalGenTerm M ρ (renameArg R.criticalVars f arg))) := by
    intro ts ws hts hwlen
    induction ts generalizing ws with
    | nil =>
      cases ws with
      | nil => simp
      | cons _ _ => simp at hwlen
    | cons arg ts ih =>
      cases ws with
      | nil => simp at hwlen
      | cons w ws =>
        simp only [List.length_cons, Nat.succ.injEq] at hwlen
        rw [List.map_cons, valArgs_cons_cons, satisfies_conj, List.map_cons, List.map_cons,
          List.cons.injEq, satisfies_valArg_iff (by simp), evalGenTerm_var]
        have hcongr : ValArgRel M (ρ.updateGens zs gs) arg ((ρ.updateGens zs gs).gen w) ↔
            ValArgRel M ρ arg ((ρ.updateGens zs gs).gen w) :=
          valArgRel_congr_gen (fun x hx => by
            have hxa : x ∈ a.vars := RegularAtom.mem_vars_iff.mpr ⟨arg, hts arg (by simp), hx⟩
            exact Valuation.updateGens_of_not_mem ρ gs (fun h => hfresh x h hxa)) _
        rw [hcongr, valArgRel_iff_evalGenTerm_renameArg hIX (hcargs arg (hts arg (by simp)))]
        exact and_congr Iff.rfl (ih ws (fun b hb => hts b (by simp [hb])) hwlen)
  rw [hstep a.args zs (fun _ h => h) hlen, hmap]

/-- **Lemma 4 (positive atom)** (`\label{lem4}`, Section 5.2; Lifschitz 2021, Lemma 1(iii)):
For any regular atom $p(\mathbf{t})$ occurring in $R$,
$\mathbf{I} = \mathbf{X} \to (f_R(p(\mathbf{t})) \leftrightarrow \tau^B(p(\mathbf{t})))$
is logically valid. -/
theorem lemma4_pos {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (a : RegularAtom Sym) (hcrit : ∀ x ∈ a.arithVars, x ∈ R.criticalVars) :
    IsLogicallyValid.{u, v, w}
      (.imp (critEqFormula R.criticalVars f)
        (.iff (renameAtom R.criticalVars f a) (tauBBodyElem (.posAtom a)))) := by
  intro M ρ
  rw [satisfies_imp, satisfies_critEqFormula_iff, satisfies_iff, satisfies_renameAtom_iff,
    tauBBodyElem_posAtom_eq, satisfies_existsGens_iff]
  intro hIX
  set zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
  have hlen : zs.length = a.args.length := length_genVarBlock _ _
  have hnodup : zs.Nodup := nodup_genVarBlock _ _
  constructor
  · intro hatom
    let gs := a.args.map (fun arg => evalGenTerm M ρ (renameArg R.criticalVars f arg))
    have hgs : gs.length = zs.length := by simp [gs, hlen]
    refine ⟨gs, hgs, ?_⟩
    rw [satisfies_conj, satisfies_atom]
    refine ⟨(satisfies_valArgs_atom_fresh_iff hIX hcrit hgs).mpr rfl, ?_⟩
    have hev : (zs.map GenTerm.var).map (evalGenTerm M (ρ.updateGens zs gs)) = gs := by
      rw [List.map_map]; exact Valuation.map_updateGens_eq ρ hnodup hgs
    rw [hev]
    rw [List.map_map] at hatom
    exact hatom
  · rintro ⟨gs, hgs, hbody⟩
    rw [satisfies_conj, satisfies_atom] at hbody
    rcases hbody with ⟨hval, hatom⟩
    have hEq := (satisfies_valArgs_atom_fresh_iff hIX hcrit hgs).mp hval
    have hev : (zs.map GenTerm.var).map (evalGenTerm M (ρ.updateGens zs gs)) = gs := by
      rw [List.map_map]; exact Valuation.map_updateGens_eq ρ hnodup hgs
    rw [hev, hEq] at hatom
    rw [List.map_map]
    exact hatom

/-- **Lemma 4 (negated atom)** (`\label{lem4}`, Section 5.2; Lifschitz 2021, Lemma 1(iv)):
For any regular atom $p(\mathbf{t})$ occurring in $R$,
$\mathbf{I} = \mathbf{X} \to (f_R(\mathrm{not}\ p(\mathbf{t})) \leftrightarrow
\tau^B(\mathrm{not}\ p(\mathbf{t})))$ is logically valid. -/
theorem lemma4_neg {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (a : RegularAtom Sym) (hcrit : ∀ x ∈ a.arithVars, x ∈ R.criticalVars) :
    IsLogicallyValid.{u, v, w}
      (.imp (critEqFormula R.criticalVars f)
        (.iff (.neg (renameAtom R.criticalVars f a)) (tauBBodyElem (.negAtom a)))) := by
  intro M ρ
  rw [satisfies_imp, satisfies_critEqFormula_iff, satisfies_iff, satisfies_neg,
    satisfies_renameAtom_iff, tauBBodyElem_negAtom_eq, satisfies_existsGens_iff]
  intro hIX
  set zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
  have hlen : zs.length = a.args.length := length_genVarBlock _ _
  have hnodup : zs.Nodup := nodup_genVarBlock _ _
  constructor
  · intro hnot
    let gs := a.args.map (fun arg => evalGenTerm M ρ (renameArg R.criticalVars f arg))
    have hgs : gs.length = zs.length := by simp [gs, hlen]
    refine ⟨gs, hgs, ?_⟩
    rw [satisfies_conj, satisfies_neg, satisfies_atom]
    refine ⟨(satisfies_valArgs_atom_fresh_iff hIX hcrit hgs).mpr rfl, ?_⟩
    have hev : (zs.map GenTerm.var).map (evalGenTerm M (ρ.updateGens zs gs)) = gs := by
      rw [List.map_map]; exact Valuation.map_updateGens_eq ρ hnodup hgs
    rw [hev]
    rw [List.map_map] at hnot
    exact hnot
  · rintro ⟨gs, hgs, hbody⟩
    rw [satisfies_conj, satisfies_neg, satisfies_atom] at hbody
    rcases hbody with ⟨hval, hnot⟩
    have hEq := (satisfies_valArgs_atom_fresh_iff hIX hcrit hgs).mp hval
    have hev : (zs.map GenTerm.var).map (evalGenTerm M (ρ.updateGens zs gs)) = gs := by
      rw [List.map_map]; exact Valuation.map_updateGens_eq ρ hnodup hgs
    rw [hev, hEq] at hnot
    rw [List.map_map]
    exact hnot

/-- **Lemma 5** (`\label{lem5}`, Section 5.2; Lifschitz 2021, Lemma 2):
For any comparison $t_1 \prec t_2$ occurring in $R$,
$\mathbf{I} = \mathbf{X} \to (f_R(t_1 \prec t_2) \leftrightarrow \tau^B(t_1 \prec t_2))$
is logically valid. -/
theorem lemma5 {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (op : CmpOp) (a₁ a₂ : RegularArg Sym)
    (hc1 : ∀ x ∈ a₁.arithVars, x ∈ R.criticalVars)
    (hc2 : ∀ x ∈ a₂.arithVars, x ∈ R.criticalVars) :
    IsLogicallyValid.{u, v, w}
      (.imp (critEqFormula R.criticalVars f)
        (.iff (renameComp R.criticalVars f (.cmp op a₁ a₂))
          (tauBBodyElem (.comp (.cmp op a₁ a₂))))) := by
  intro M ρ
  rw [satisfies_imp, satisfies_critEqFormula_iff, satisfies_iff, renameComp_cmp,
    satisfies_ofCmpOp_iff, tauBBodyElem_cmp_eq, satisfies_existsGen]
  simp only [satisfies_existsGen, satisfies_conj]
  intro hIX
  set base := freshGenVarIdx (a₁.vars ++ a₂.vars)
  have hz1fresh : (⟨base⟩ : GenVar) ∉ a₁.vars ++ a₂.vars :=
    not_mem_of_freshGenVarIdx_le (le_refl _)
  have hz2fresh : (⟨base + 1⟩ : GenVar) ∉ a₁.vars ++ a₂.vars :=
    not_mem_of_freshGenVarIdx_le (Nat.le_succ _)
  have hne : (⟨base⟩ : GenVar) ≠ ⟨base + 1⟩ := fun h => by
    have := congrArg GenVar.idx h; dsimp at this; omega
  have hcongr1 : ∀ g₁ g₂ g : M.Gen,
      ValArgRel M ((ρ.updateGen ⟨base⟩ g₁).updateGen ⟨base + 1⟩ g₂) a₁ g ↔
        ValArgRel M ρ a₁ g := fun g₁ g₂ g => by
    refine valArgRel_congr_gen (fun x hx => ?_) g
    have h1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ List.mem_append_left _ hx)
    have h2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ List.mem_append_left _ hx)
    rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]
  have hcongr2 : ∀ g₁ g₂ g : M.Gen,
      ValArgRel M ((ρ.updateGen ⟨base⟩ g₁).updateGen ⟨base + 1⟩ g₂) a₂ g ↔
        ValArgRel M ρ a₂ g := fun g₁ g₂ g => by
    refine valArgRel_congr_gen (fun x hx => ?_) g
    have h1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ List.mem_append_right _ hx)
    have h2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ List.mem_append_right _ hx)
    rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]
  constructor
  · intro h
    refine ⟨evalGenTerm M ρ (renameArg R.criticalVars f a₁),
      evalGenTerm M ρ (renameArg R.criticalVars f a₂), ⟨?_, ?_⟩, ?_⟩
    · rw [satisfies_valArg_iff (by simp), hcongr1,
        valArgRel_iff_evalGenTerm_renameArg hIX hc1]
      simp
    · rw [satisfies_valArg_iff (by simp), hcongr2,
        valArgRel_iff_evalGenTerm_renameArg hIX hc2]
      simp
    · rw [satisfies_ofCmpOp_iff]
      simpa [Valuation.updateGen_of_ne _ hne] using h
  · rintro ⟨g₁, g₂, ⟨h1, h2⟩, hr⟩
    rw [satisfies_valArg_iff (by simp), hcongr1,
      valArgRel_iff_evalGenTerm_renameArg hIX hc1] at h1
    rw [satisfies_valArg_iff (by simp), hcongr2,
      valArgRel_iff_evalGenTerm_renameArg hIX hc2] at h2
    rw [satisfies_ofCmpOp_iff] at hr
    rw [evalGenTerm_var, Valuation.updateGen_of_ne _ hne, Valuation.updateGen_self] at h1
    rw [evalGenTerm_var, Valuation.updateGen_self] at h2
    simp only [evalGenTerm_var, Valuation.updateGen_of_ne _ hne, Valuation.updateGen_self] at hr
    rw [← h1, ← h2]
    exact hr

/-- **Lemma 6** (`\label{lem6}`, Section 5.2; Lifschitz 2021, Lemma 4):
For any interval comparison $t_1 = t_2\,..\,t_3$ occurring in $R$,
$\mathbf{I} = \mathbf{X} \to (f_R(t_1 = t_2\,..\,t_3) \leftrightarrow
\tau^B(t_1 = t_2\,..\,t_3))$ is logically valid. -/
theorem lemma6 {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (t₁ t₂ t₃ : RegularTerm)
    (hc1 : ∀ x ∈ t₁.vars, x ∈ R.criticalVars)
    (hc2 : ∀ x ∈ t₂.vars, x ∈ R.criticalVars)
    (hc3 : ∀ x ∈ t₃.vars, x ∈ R.criticalVars) :
    IsLogicallyValid.{u, v, w} (Sym := Sym)
      (.imp (critEqFormula R.criticalVars f)
        (.iff (renameComp R.criticalVars f (.interval t₁ t₂ t₃))
          (tauBBodyElem (.comp (.interval t₁ t₂ t₃))))) := by
  intro M ρ
  rw [satisfies_imp, satisfies_critEqFormula_iff, satisfies_iff, renameComp_interval,
    tauBBodyElem_interval_eq]
  simp only [satisfies_conj, satisfies_cmp, satisfies_existsGen, satisfies_eq]
  intro hIX
  have hrt1 : renameTerm (Sym := Sym) R.criticalVars f t₁ = .ofInt (renameIntTerm f t₁) :=
    renameTerm_eq_ofInt hc1
  have hrt2 : renameTerm (Sym := Sym) R.criticalVars f t₂ = .ofInt (renameIntTerm f t₂) :=
    renameTerm_eq_ofInt hc2
  have hrt3 : renameTerm (Sym := Sym) R.criticalVars f t₃ = .ofInt (renameIntTerm f t₃) :=
    renameTerm_eq_ofInt hc3
  have hca1 : ∀ x ∈ t₁.arithVars, x ∈ R.criticalVars := fun x hx =>
    hc1 x (RegularTerm.mem_vars_of_mem_arithVars hx)
  have hca2 : ∀ x ∈ t₂.arithVars, x ∈ R.criticalVars := fun x hx =>
    hc2 x (RegularTerm.mem_vars_of_mem_arithVars hx)
  have hca3 : ∀ x ∈ t₃.arithVars, x ∈ R.criticalVars := fun x hx =>
    hc3 x (RegularTerm.mem_vars_of_mem_arithVars hx)
  set base := freshGenVarIdx (t₁.vars ++ t₂.vars ++ t₃.vars)
  have hz1fresh : (⟨base⟩ : GenVar) ∉ t₁.vars ++ t₂.vars ++ t₃.vars :=
    not_mem_of_freshGenVarIdx_le (le_refl _)
  have hz2fresh : (⟨base + 1⟩ : GenVar) ∉ t₁.vars ++ t₂.vars ++ t₃.vars :=
    not_mem_of_freshGenVarIdx_le (Nat.le_succ _)
  have hne : (⟨base⟩ : GenVar) ≠ ⟨base + 1⟩ := fun h => by
    have := congrArg GenVar.idx h; dsimp at this; omega
  have hcongr1 : ∀ g₁ g₂ g : M.Gen,
      ValRel M ((ρ.updateGen ⟨base⟩ g₁).updateGen ⟨base + 1⟩ g₂) t₁ g ↔ ValRel M ρ t₁ g :=
    fun g₁ g₂ g => valRel_congr_gen (fun x hx => by
      have h1 : x ≠ ⟨base⟩ := fun h =>
        hz1fresh (h ▸ List.mem_append_left _ (List.mem_append_left _ hx))
      have h2 : x ≠ ⟨base + 1⟩ := fun h =>
        hz2fresh (h ▸ List.mem_append_left _ (List.mem_append_left _ hx))
      rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]) g
  have hcongr2 : ∀ g₁ g₂ g : M.Gen,
      ValRel M ((ρ.updateGen ⟨base⟩ g₁).updateGen ⟨base + 1⟩ g₂) t₂ g ↔ ValRel M ρ t₂ g :=
    fun g₁ g₂ g => valRel_congr_gen (fun x hx => by
      have h1 : x ≠ ⟨base⟩ := fun h =>
        hz1fresh (h ▸ List.mem_append_left _ (List.mem_append_right _ hx))
      have h2 : x ≠ ⟨base + 1⟩ := fun h =>
        hz2fresh (h ▸ List.mem_append_left _ (List.mem_append_right _ hx))
      rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]) g
  have hcongr3 : ∀ g₁ g₂ g : M.Gen,
      ValRel M ((ρ.updateGen ⟨base⟩ g₁).updateGen ⟨base + 1⟩ g₂) t₃ g ↔ ValRel M ρ t₃ g :=
    fun g₁ g₂ g => valRel_congr_gen (fun x hx => by
      have h1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ List.mem_append_right _ hx)
      have h2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ List.mem_append_right _ hx)
      rw [Valuation.updateGen_of_ne _ h2, Valuation.updateGen_of_ne _ h1]) g
  rw [hrt1, hrt2, hrt3]
  simp only [evalGenTerm_ofInt]
  set i₁ := evalIntTerm M ρ (renameIntTerm f t₁)
  set i₂ := evalIntTerm M ρ (renameIntTerm f t₂)
  set i₃ := evalIntTerm M ρ (renameIntTerm f t₃)
  constructor
  · rintro ⟨hle1, hle2⟩
    refine ⟨M.coeInt i₁, M.coeInt i₁, ?_, ?_, ?_⟩
    · rw [satisfies_valTerm_iff (by simp), hcongr1,
        valRel_iff_evalGenTerm_renameTerm hIX hca1, hrt1]
      simp [i₁]
    · rw [satisfies_valInterval_iff (by simp)]
      refine ⟨i₂, i₃, i₁, ?_, ?_, hle1, hle2, by simp⟩
      · rw [hcongr2, valRel_iff_evalGenTerm_renameTerm hIX hca2, hrt2]; rfl
      · rw [hcongr3, valRel_iff_evalGenTerm_renameTerm hIX hca3, hrt3]; rfl
    · simp
  · rintro ⟨g₁, g₂, ht1, hint, hg12⟩
    rw [satisfies_valTerm_iff (by simp), hcongr1,
      valRel_iff_evalGenTerm_renameTerm hIX hca1, hrt1] at ht1
    rw [satisfies_valInterval_iff (by simp)] at hint
    rcases hint with ⟨a, b, c, ht2, ht3, hac, hcb, hg2c⟩
    rw [hcongr2, valRel_iff_evalGenTerm_renameTerm hIX hca2, hrt2] at ht2
    rw [hcongr3, valRel_iff_evalGenTerm_renameTerm hIX hca3, hrt3] at ht3
    simp only [evalGenTerm_var, evalGenTerm_ofInt, Valuation.updateGen_of_ne _ hne,
      Valuation.updateGen_self] at ht1 ht2 ht3 hg2c hg12
    have hcEq : M.coeInt c = M.coeInt i₁ := by rw [← hg2c, ← hg12, ht1]
    rw [ht2, hcEq] at hac
    rw [hcEq, ht3] at hcb
    exact ⟨hac, hcb⟩

/-- **Lemma 7** (`\label{lem7}`, Section 5.2):
For any regular rule $R$ with body $\mathrm{Body}$ and any renaming $f_R$, the formula
$\mathbf{I} = \mathbf{X} \to (f_R(\mathrm{Body}) \leftrightarrow \tau^B(\mathrm{Body}))$
is logically valid. -/
theorem lemma7 {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar) :
    IsLogicallyValid.{u, v, w}
      (.imp (critEqFormula R.criticalVars f)
        (.iff (renameBody R.criticalVars f R.body) (tauBBody R.body))) := by
  intro M ρ
  rw [satisfies_imp, satisfies_iff]
  intro hIX
  have hsub : ∀ b ∈ R.body, ∀ x ∈ b.criticalVars, x ∈ R.criticalVars := fun b hb x hx =>
    RegularRule.mem_criticalVars_iff.mpr (Or.inr ⟨b, hb, hx⟩)
  have haux : ∀ (bs : List (BodyElem Sym)),
      (∀ b ∈ bs, ∀ x ∈ b.criticalVars, x ∈ R.criticalVars) →
      (Satisfies M ρ (renameBody R.criticalVars f bs) ↔ Satisfies M ρ (tauBBody bs)) := by
    intro bs hbs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [renameBody_cons, tauBBody_cons, satisfies_conj, satisfies_conj]
      refine and_congr ?_ (ih fun b' hb' => hbs b' (by simp [hb']))
      have hcb := hbs b (by simp)
      cases b with
      | posAtom a => exact lemma4_pos R f a hcb M ρ hIX
      | negAtom a => exact lemma4_neg R f a hcb M ρ hIX
      | comp c =>
        cases c with
        | cmp op a₁ a₂ =>
          have h1 : ∀ x ∈ a₁.arithVars, x ∈ R.criticalVars := fun x hx =>
            hcb x (by simp [hx])
          have h2 : ∀ x ∈ a₂.arithVars, x ∈ R.criticalVars := fun x hx =>
            hcb x (by simp [hx])
          exact lemma5 R f op a₁ a₂ h1 h2 M ρ hIX
        | interval t₁ t₂ t₃ =>
          have h1 : ∀ x ∈ t₁.vars, x ∈ R.criticalVars := fun x hx =>
            hcb x (by simp [hx])
          have h2 : ∀ x ∈ t₂.vars, x ∈ R.criticalVars := fun x hx =>
            hcb x (by simp [hx])
          have h3 : ∀ x ∈ t₃.vars, x ∈ R.criticalVars := fun x hx =>
            hcb x (by simp [hx])
          exact lemma6 R f t₁ t₂ t₃ h1 h2 h3 M ρ hIX
  exact haux R.body hsub

/-! ### Lemma 8 -/

/-- Variables occurring in a body element in the scope of an arithmetic operation. -/
@[expose]
def BodyElem.arithVars {Sym : Type u} : BodyElem Sym → List GenVar
  | .posAtom a => a.arithVars
  | .negAtom a => a.arithVars
  | .comp (.cmp _ a₁ a₂) => a₁.arithVars ++ a₂.arithVars
  | .comp (.interval t₁ t₂ t₃) => t₁.arithVars ++ t₂.arithVars ++ t₃.arithVars

/-- Helper Fact A: if `ValRel M ρ t (M.coeInt a)` holds (integer target) and `x ∈ t.vars`,
then `ρ.gen x` lies in the range of `M.coeInt`. -/
private theorem exists_coeInt_eq_of_valRel_coeInt {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {ρ : Valuation M} {t : RegularTerm}
    {a : M.IntDom} (hval : ValRel M ρ t (M.coeInt a)) {x : GenVar} (hx : x ∈ t.vars) :
    ∃ i : M.IntDom, M.coeInt i = ρ.gen x := by
  induction t generalizing a with
  | num _ => simp at hx
  | var y =>
    simp only [RegularTerm.vars_var, List.mem_singleton] at hx
    subst hx
    exact ⟨a, hval⟩
  | binOp _ t₁ t₂ ih₁ ih₂ =>
    rcases hval with ⟨a₁, a₂, _, h1, h2⟩
    simp only [RegularTerm.vars_binOp, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact ih₁ h1 hx1
    · exact ih₂ h2 hx2

/-- Helper Fact B: if `ValRel M ρ t g` holds and `x` occurs in `t` in the scope of an arithmetic
operation, then `ρ.gen x` lies in the range of `M.coeInt`. -/
private theorem exists_coeInt_eq_of_valRel_arithVars {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {ρ : Valuation M} {t : RegularTerm}
    {g : M.Gen} (hval : ValRel M ρ t g) {x : GenVar} (hx : x ∈ t.arithVars) :
    ∃ i : M.IntDom, M.coeInt i = ρ.gen x := by
  cases t with
  | num _ => simp at hx
  | var _ => simp at hx
  | binOp _ t₁ t₂ =>
    rcases hval with ⟨a₁, a₂, _, h1, h2⟩
    simp only [RegularTerm.arithVars_binOp, List.mem_append] at hx
    rcases hx with hx1 | hx2
    · exact exists_coeInt_eq_of_valRel_coeInt h1 hx1
    · exact exists_coeInt_eq_of_valRel_coeInt h2 hx2

private theorem exists_coeInt_eq_of_valArgRel_arithVars {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {ρ : Valuation M} {a : RegularArg Sym}
    {g : M.Gen} (hval : ValArgRel M ρ a g) {x : GenVar} (hx : x ∈ a.arithVars) :
    ∃ i : M.IntDom, M.coeInt i = ρ.gen x := by
  cases a with
  | sym _ => cases hx
  | term t => exact exists_coeInt_eq_of_valRel_arithVars hval hx

private theorem exists_coeInt_eq_of_valArgs_arithVars {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {ρ : Valuation M}
    {ts : List (RegularArg Sym)} {zs : List GenVar} (hlen : zs.length = ts.length)
    (hval : Satisfies M ρ (valArgs 0 ts (zs.map GenTerm.var)))
    {arg : RegularArg Sym} (harg : arg ∈ ts) {x : GenVar} (hx : x ∈ arg.arithVars) :
    ∃ i : M.IntDom, M.coeInt i = ρ.gen x := by
  induction ts generalizing zs with
  | nil => cases harg
  | cons a ts ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.map_cons, valArgs_cons_cons, satisfies_conj] at hval
      rcases List.mem_cons.mp harg with rfl | hmem
      · rw [satisfies_valArg_iff (by simp)] at hval
        exact exists_coeInt_eq_of_valArgRel_arithVars hval.1 hx
      · exact ih hlen hval.2 hmem

/-- **Lemma 8(b)** (`\label{lem8}`, Section 5.2; Lifschitz 2021, Lemma 9):
If $B_i$ is an interval comparison $t_1 = t_2\,..\,t_3$, then $\tau^B(B_i) \to \exists I\,(I = X)$
is logically valid for every variable $X$ occurring in $B_i$. -/
theorem lemma8b {Sym : Type u} (t₁ t₂ t₃ : RegularTerm) (x : GenVar)
    (hx : x ∈ t₁.vars ++ t₂.vars ++ t₃.vars) (iVar : IntVar) :
    IsLogicallyValid.{u, v, w} (Sym := Sym)
      (.imp (tauBBodyElem (.comp (.interval t₁ t₂ t₃)))
        (.existsInt iVar (.eq (.ofInt (.var iVar)) (.var x)))) := by
  intro M ρ
  rw [satisfies_imp, tauBBodyElem_interval_eq]
  simp only [satisfies_existsGen, satisfies_conj, satisfies_eq, satisfies_existsInt,
    evalGenTerm_ofInt, evalIntTerm_var, evalGenTerm_var, Valuation.updateInt_self,
    Valuation.updateInt_gen]
  rintro ⟨g₁, g₂, ht1, hint, hg12⟩
  set base := freshGenVarIdx (t₁.vars ++ t₂.vars ++ t₃.vars)
  have hz1fresh : (⟨base⟩ : GenVar) ∉ t₁.vars ++ t₂.vars ++ t₃.vars :=
    not_mem_of_freshGenVarIdx_le (le_refl _)
  have hz2fresh : (⟨base + 1⟩ : GenVar) ∉ t₁.vars ++ t₂.vars ++ t₃.vars :=
    not_mem_of_freshGenVarIdx_le (Nat.le_succ _)
  have hne : (⟨base⟩ : GenVar) ≠ ⟨base + 1⟩ := fun h => by
    have := congrArg GenVar.idx h; dsimp at this; omega
  have hx1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ hx)
  have hx2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ hx)
  have hxgen : ∀ u₁ u₂ : M.Gen, ((ρ.updateGen ⟨base⟩ u₁).updateGen ⟨base + 1⟩ u₂).gen x = ρ.gen x
      := fun u₁ u₂ => by
    rw [Valuation.updateGen_of_ne _ hx2, Valuation.updateGen_of_ne _ hx1]
  rw [satisfies_valTerm_iff (by simp)] at ht1
  rw [satisfies_valInterval_iff (by simp)] at hint
  rcases hint with ⟨a, b, c, ht2, ht3, _, _, hg2c⟩
  simp only [evalGenTerm_var, Valuation.updateGen_of_ne _ hne,
    Valuation.updateGen_self] at ht1 hg2c hg12
  simp only [List.mem_append] at hx
  rcases hx with (hxt1 | hxt2) | hxt3
  · rw [hg12, hg2c] at ht1
    rcases exists_coeInt_eq_of_valRel_coeInt ht1 hxt1 with ⟨i, hi⟩
    exact ⟨i, hi.trans (hxgen _ _)⟩
  · rcases exists_coeInt_eq_of_valRel_coeInt ht2 hxt2 with ⟨i, hi⟩
    exact ⟨i, hi.trans (hxgen _ _)⟩
  · rcases exists_coeInt_eq_of_valRel_coeInt ht3 hxt3 with ⟨i, hi⟩
    exact ⟨i, hi.trans (hxgen _ _)⟩

/-- **Lemma 8(a)** (`\label{lem8}`, Section 5.2; Lifschitz 2021, Lemma 7):
For every variable $X$ occurring in a body element $B_i$ in the scope of an arithmetic operation,
the formula $\tau^B(B_i) \to \exists I\,(I = X)$ is logically valid. -/
theorem lemma8a {Sym : Type u} (b : BodyElem Sym) (x : GenVar) (hx : x ∈ b.arithVars)
    (iVar : IntVar) :
    IsLogicallyValid.{u, v, w}
      (.imp (tauBBodyElem b) (.existsInt iVar (.eq (.ofInt (.var iVar)) (.var x)))) := by
  cases b with
  | posAtom a =>
    intro M ρ
    rw [satisfies_imp, tauBBodyElem_posAtom_eq, satisfies_existsGens_iff, satisfies_existsInt]
    simp only [satisfies_conj, satisfies_eq, evalGenTerm_ofInt, evalIntTerm_var, evalGenTerm_var,
      Valuation.updateInt_self, Valuation.updateInt_gen]
    rintro ⟨gs, _, hval, _⟩
    rcases RegularAtom.mem_arithVars_iff.mp hx with ⟨arg, harg, hxarg⟩
    set zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
    have hlen : zs.length = a.args.length := length_genVarBlock _ _
    have hxa : x ∈ a.vars :=
      RegularAtom.mem_vars_iff.mpr ⟨arg, harg, RegularArg.mem_vars_of_mem_arithVars hxarg⟩
    have hxnot : x ∉ zs := fun h => not_mem_of_mem_genVarBlock_fresh h hxa
    rcases exists_coeInt_eq_of_valArgs_arithVars hlen hval harg hxarg with ⟨i, hi⟩
    rw [Valuation.updateGens_of_not_mem _ _ hxnot] at hi
    exact ⟨i, hi⟩
  | negAtom a =>
    intro M ρ
    rw [satisfies_imp, tauBBodyElem_negAtom_eq, satisfies_existsGens_iff, satisfies_existsInt]
    simp only [satisfies_conj, satisfies_eq, evalGenTerm_ofInt, evalIntTerm_var, evalGenTerm_var,
      Valuation.updateInt_self, Valuation.updateInt_gen]
    rintro ⟨gs, _, hval, _⟩
    rcases RegularAtom.mem_arithVars_iff.mp hx with ⟨arg, harg, hxarg⟩
    set zs := genVarBlock (freshGenVarIdx a.vars) a.args.length
    have hlen : zs.length = a.args.length := length_genVarBlock _ _
    have hxa : x ∈ a.vars :=
      RegularAtom.mem_vars_iff.mpr ⟨arg, harg, RegularArg.mem_vars_of_mem_arithVars hxarg⟩
    have hxnot : x ∉ zs := fun h => not_mem_of_mem_genVarBlock_fresh h hxa
    rcases exists_coeInt_eq_of_valArgs_arithVars hlen hval harg hxarg with ⟨i, hi⟩
    rw [Valuation.updateGens_of_not_mem _ _ hxnot] at hi
    exact ⟨i, hi⟩
  | comp c =>
    cases c with
    | cmp op a₁ a₂ =>
      intro M ρ
      rw [satisfies_imp, tauBBodyElem_cmp_eq, satisfies_existsInt]
      simp only [satisfies_existsGen, satisfies_conj, satisfies_eq, evalGenTerm_ofInt,
        evalIntTerm_var, evalGenTerm_var, Valuation.updateInt_self, Valuation.updateInt_gen]
      rintro ⟨g₁, g₂, ⟨h1, h2⟩, _⟩
      set base := freshGenVarIdx (a₁.vars ++ a₂.vars)
      have hz1fresh : (⟨base⟩ : GenVar) ∉ a₁.vars ++ a₂.vars :=
        not_mem_of_freshGenVarIdx_le (le_refl _)
      have hz2fresh : (⟨base + 1⟩ : GenVar) ∉ a₁.vars ++ a₂.vars :=
        not_mem_of_freshGenVarIdx_le (Nat.le_succ _)
      simp only [BodyElem.arithVars, List.mem_append] at hx
      rcases hx with hx1 | hx2
      · have hx1v : x ∈ a₁.vars := RegularArg.mem_vars_of_mem_arithVars hx1
        have hne1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ List.mem_append_left _ hx1v)
        have hne2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ List.mem_append_left _ hx1v)
        rw [satisfies_valArg_iff (by simp)] at h1
        rcases exists_coeInt_eq_of_valArgRel_arithVars h1 hx1 with ⟨i, hi⟩
        rw [Valuation.updateGen_of_ne _ hne2, Valuation.updateGen_of_ne _ hne1] at hi
        exact ⟨i, hi⟩
      · have hx2v : x ∈ a₂.vars := RegularArg.mem_vars_of_mem_arithVars hx2
        have hne1 : x ≠ ⟨base⟩ := fun h => hz1fresh (h ▸ List.mem_append_right _ hx2v)
        have hne2 : x ≠ ⟨base + 1⟩ := fun h => hz2fresh (h ▸ List.mem_append_right _ hx2v)
        rw [satisfies_valArg_iff (by simp)] at h2
        rcases exists_coeInt_eq_of_valArgRel_arithVars h2 hx2 with ⟨i, hi⟩
        rw [Valuation.updateGen_of_ne _ hne2, Valuation.updateGen_of_ne _ hne1] at hi
        exact ⟨i, hi⟩
    | interval t₁ t₂ t₃ =>
      have hx' : x ∈ t₁.vars ++ t₂.vars ++ t₃.vars := by
        simp only [BodyElem.arithVars, List.mem_append] at hx ⊢
        rcases hx with (h1 | h2) | h3
        · exact Or.inl (Or.inl (RegularTerm.mem_vars_of_mem_arithVars h1))
        · exact Or.inl (Or.inr (RegularTerm.mem_vars_of_mem_arithVars h2))
        · exact Or.inr (RegularTerm.mem_vars_of_mem_arithVars h3)
      exact lemma8b t₁ t₂ t₃ x hx' iVar

/-- Combined body-critical consequence of Lemma 8(a) and 8(b): for every variable `x` occurring
critically in a body element `b`, `tauBBodyElem b → ∃ I, I = x` is logically valid. -/
theorem lemma8_critical {Sym : Type u} (b : BodyElem Sym) (x : GenVar) (hx : x ∈ b.criticalVars)
    (iVar : IntVar) :
    IsLogicallyValid.{u, v, w}
      (.imp (tauBBodyElem b) (.existsInt iVar (.eq (.ofInt (.var iVar)) (.var x)))) := by
  cases b with
  | posAtom a => exact lemma8a (.posAtom a) x hx iVar
  | negAtom a => exact lemma8a (.negAtom a) x hx iVar
  | comp c =>
    cases c with
    | cmp op a₁ a₂ => exact lemma8a (.comp (.cmp op a₁ a₂)) x hx iVar
    | interval t₁ t₂ t₃ => exact lemma8b t₁ t₂ t₃ x hx iVar

/-! ### Lemma 9: Counterexamples to Literal Statement & Sharp Repairs -/

/-- The safe, tight regular rule `p(2 * X) ← q(X)` witnessing the discrepancy in literal Lemma
9: variable `X` is critical (occurs inside `2 * X` in the head), yet does not occur
critically in the body `q(X)`. -/
@[expose]
def lemma9CounterexampleRule : RegularRule String :=
  { head := .basic ⟨"p", [.term (.binOp .mul (.num 2) (.var ⟨0⟩))]⟩
    body := [.posAtom ⟨"q", [.term (.var ⟨0⟩)]⟩] }

/-- Standing-hypothesis witness for `lemma9CounterexampleRule`: `X = ⟨0⟩` is its unique critical
variable and `canonicalRename` is a valid renaming. -/
theorem lemma9CounterexampleRule_criticalVars :
    lemma9CounterexampleRule.criticalVars = [⟨0⟩] ∧
      IsValidRename lemma9CounterexampleRule canonicalRename := by
  refine ⟨?_, isValidRename_canonical _⟩
  simp [lemma9CounterexampleRule, List.dedup, List.pwFilter]

/-- **Counterexample to literal Lemma 9** (`\label{lem9}`, `main.tex:786-794`):
For the safe regular rule `p(2 * X) ← q(X)`, variable `X` is critical (it occurs in the scope of
multiplication in the head), yet $\tau^B(\mathrm{Body}) \to \exists I\,(I = X)$ is NOT logically
valid — it fails when `q("a")` holds for a symbolic constant `"a"` not in the integer sort. -/
theorem lemma9_literal_counterexample :
    ∃ (R : RegularRule String) (f : GenVar → IntVar),
      IsValidRename R f ∧
      R.criticalVars ≠ [] ∧
      ¬ IsLogicallyValid.{0, 0, 0}
        (.imp (tauBBody R.body)
          (Formula.existsInts (R.criticalVars.map f) (critEqFormula R.criticalVars f))) := by
  refine ⟨lemma9CounterexampleRule, canonicalRename,
    lemma9CounterexampleRule_criticalVars.2,
    by rw [lemma9CounterexampleRule_criticalVars.1]; simp, ?_⟩
  intro hvalid
  let M : TwoSortedStructure.{0, 0, 0} String :=
    { Gen := PrecomputedTerm String
      IntDom := ℤ
      coeInt := PrecomputedTerm.numEmbedding String
      num := id
      sym := .sym
      arith := ArithOp.eval
      pred := fun p args => p = "q" ∧ args = [.sym "a"]
      cmp := fun _ _ _ => False }
  let ρ : Valuation M := ⟨fun _ => .sym "a", fun _ => 0⟩
  have h := hvalid M ρ
  rw [lemma9CounterexampleRule_criticalVars.1] at h
  have hblock : genVarBlock (freshGenVarIdx (RegularAtom.vars
      (⟨"q", [.term (.var ⟨0⟩)]⟩ : RegularAtom String))) 1 = [⟨1⟩] := rfl
  have hbodySat : Satisfies M ρ (tauBBody lemma9CounterexampleRule.body) := by
    rw [lemma9CounterexampleRule, tauBBody_cons, tauBBody_nil, satisfies_conj, satisfies_truth,
      and_true, tauBBodyElem_posAtom_eq]
    simp only [List.length_cons, List.length_nil, hblock, Formula.existsGens_cons,
      Formula.existsGens_nil, List.map_cons, List.map_nil, valArgs_cons_cons, valArgs_nil_left,
      valArg_term, valTerm_var, satisfies_existsGen, satisfies_conj, satisfies_eq, satisfies_truth,
      satisfies_atom, evalGenTerm_var, and_true]
    have hne : (⟨0⟩ : GenVar) ≠ ⟨1⟩ := fun h => by
      have := congrArg GenVar.idx h; dsimp at this; omega
    refine ⟨.sym "a", ?_, rfl, by simp [Valuation.updateGen_self]⟩
    rw [Valuation.updateGen_self, Valuation.updateGen_of_ne _ hne]
  have hex := h hbodySat
  simp only [List.map_cons, List.map_nil, Formula.existsInts_cons, Formula.existsInts_nil,
    critEqFormula, Formula.tupleEq_cons_cons, Formula.tupleEq_nil_left, satisfies_existsInt,
    satisfies_conj, satisfies_eq, satisfies_truth, canonicalRename_mk, evalGenTerm_ofInt,
    evalIntTerm_var, evalGenTerm_var, Valuation.updateInt_self, Valuation.updateInt_gen,
    and_true] at hex
  rcases hex with ⟨k, hk⟩
  cases hk

/-- Stronger counterexample to literal Lemma 9 inside the Herbrand interpretation $S^\uparrow$ of a
stable model $S = \{q(a)\}$ of the safe, tight regular program `{q(a) ←, p(2 * X) ← q(X)}`. -/
theorem lemma9_counterexample_herbrand_stableModel :
    let _ : LinearOrder (PrecomputedTerm ℕ) := PrecomputedTerm.instLinearOrder
    ∃ (prog : RegularProgram ℕ) (R : RegularRule ℕ) (S : Set (GroundAtom ℕ)),
      IsTight prog ∧
      R ∈ prog ∧
      IsStableModel prog S ∧
      ¬ SatisfiesAll (herbrandStructure S)
        (.imp (tauBBody R.body)
          (Formula.existsInts (R.criticalVars.map canonicalRename)
            (critEqFormula R.criticalVars canonicalRename))) := by
  let _ : LinearOrder (PrecomputedTerm ℕ) := PrecomputedTerm.instLinearOrder
  let _ : IsPrecomputedOrder ℕ := instIsPrecomputedOrder
  let rFact : RegularRule ℕ := { head := .basic ⟨1, [.sym 0]⟩, body := [] }
  let rMain : RegularRule ℕ :=
    { head := .basic ⟨2, [.term (.binOp .mul (.num 2) (.var ⟨0⟩))]⟩
      body := [.posAtom ⟨1, [.term (.var ⟨0⟩)]⟩] }
  let prog : RegularProgram ℕ := [rFact, rMain]
  let S : Set (GroundAtom ℕ) := {⟨1, [.sym 0]⟩}
  have htight : IsTight prog := by
    refine ⟨fun ps hcycle => ?_⟩
    have hedge : ∀ p q, posDepEdge prog p q → p = ⟨2, 1⟩ ∧ q = ⟨1, 1⟩ := by
      rintro p q ⟨R, hR, hhead, a, ha, rfl⟩
      rcases List.mem_cons.mp hR with rfl | hR'
      · cases ha
      · rcases List.mem_cons.mp hR' with rfl | hnil
        · simp only [rMain, RegularRule.headPredSym_mk, RuleHead.headPredSym_basic,
            Option.some.injEq] at hhead
          simp only [rMain, List.mem_singleton, BodyElem.posAtom.injEq] at ha
          subst ha
          exact ⟨hhead.symm, rfl⟩
        · cases hnil
    cases hcycle with
    | single h1 =>
      rcases hedge _ _ h1 with ⟨hp, hq⟩
      have hne : (⟨2, 1⟩ : PredSym ℕ) ≠ ⟨1, 1⟩ := fun h => by
        have := congrArg PredSym.name h; dsimp at this; omega
      exact hne (hp.symm.trans hq)
    | tail htr hstep =>
      rcases hedge _ _ hstep with ⟨hmid, _⟩
      cases htr with
      | single h0 =>
        rcases hedge _ _ h0 with ⟨_, hmid'⟩
        have hne : (⟨2, 1⟩ : PredSym ℕ) ≠ ⟨1, 1⟩ := fun h => by
          have := congrArg PredSym.name h; dsimp at this; omega
        exact hne (hmid.symm.trans hmid')
      | tail _ h0 =>
        rcases hedge _ _ h0 with ⟨_, hmid'⟩
        have hne : (⟨2, 1⟩ : PredSym ℕ) ≠ ⟨1, 1⟩ := fun h => by
          have := congrArg PredSym.name h; dsimp at this; omega
        exact hne (hmid.symm.trans hmid')
  have hSsub : S ⊆ prog.herbrandBase := by
    intro a ha
    simp only [S, Set.mem_singleton_iff] at ha
    subst ha
    exact RegularProgram.mem_herbrandBase_iff.mpr (by simp [prog, rFact])
  have hSsat : (tauProgram prog).Satisfies S := by
    rw [tauProgram_satisfies_iff]
    intro R hR θ
    rw [tauRule_satisfies_iff]
    rcases List.mem_cons.mp hR with rfl | hR'
    · intro _
      simp [rFact, S]
    · rcases List.mem_cons.mp hR' with rfl | hnil
      · intro hbody
        rw [tauBody_cons_satisfies_iff, tauBodyElem_posAtom_satisfies_iff] at hbody
        rcases hbody.1 with ⟨vs, hvs, hmem⟩
        simp only [S, Set.mem_singleton_iff] at hmem
        have hvs' : vs = [.sym 0] := by
          have := congrArg GroundAtom.args hmem
          simpa using this
        subst hvs'
        simp only [evalRegularArgs_cons, evalRegularArgs_nil, evalRegularArg_term,
          evalRegularTerm_var, Option.some.injEq, List.cons.injEq, and_true] at hvs
        simp [rMain, hvs]
      · cases hnil
  have hstable : IsStableModel prog S := by
    refine ⟨hSsub, hSsat, fun X hXS hXred => ?_⟩
    have hXrules := (tauProgram_reduct_satisfies_iff hSsat).mp hXred
    have hfact := hXrules rFact (by simp [prog]) (fun _ => .num 0)
    have hSfact :=
      (tauProgram_satisfies_iff prog S).mp hSsat rFact (by simp [prog]) (fun _ => .num 0)
    rw [tauRule_reduct_satisfies_iff _ rFact hSfact] at hfact
    have hmemX : (⟨1, [.sym 0]⟩ : GroundAtom ℕ) ∈ X := by
      refine hfact [.sym 0] (by simp) ?_
      rw [tauBody_reduct_satisfies_iff]
      exact ⟨tauBody_nil_satisfies _ _, fun _ ha => by cases ha⟩
    exact Set.Subset.antisymm hXS fun a ha => by
      simp only [S, Set.mem_singleton_iff] at ha
      subst ha
      exact hmemX
  refine ⟨prog, rMain, S, htight, by simp [prog], hstable, ?_⟩
  intro hall
  have hcrit : rMain.criticalVars = [⟨0⟩] := by
    simp [rMain, List.dedup, List.pwFilter]
  let ρ : Valuation (herbrandStructure S) := ⟨fun _ => .sym 0, fun _ => (0 : ℤ)⟩
  have h := hall ρ
  rw [hcrit] at h
  have hbodySat : Satisfies (herbrandStructure S) ρ (tauBBody rMain.body) := by
    rw [satisfies_tauBBody_herbrand_iff]
    rw [tauBody_cons_satisfies_iff, tauBodyElem_posAtom_satisfies_iff]
    exact ⟨⟨[.sym 0], by simp,
      by simp [S]⟩, tauBody_nil_satisfies _ _⟩
  have hex := h hbodySat
  simp only [List.map_cons, List.map_nil, Formula.existsInts_cons, Formula.existsInts_nil,
    critEqFormula, Formula.tupleEq_cons_cons, Formula.tupleEq_nil_left, satisfies_existsInt,
    satisfies_conj, satisfies_eq, satisfies_truth, canonicalRename_mk, evalGenTerm_ofInt,
    evalIntTerm_var, evalGenTerm_var, Valuation.updateInt_self, Valuation.updateInt_gen,
    and_true] at hex
  rcases hex with ⟨k, hk⟩
  cases hk

/-- Helper: building a tuple witness for `∃ I, I = X` from pointwise `∀ x ∈ xs, ∃ i, coeInt i = ρ x`
provided `f` is injective on `xs` and `xs.Nodup`. -/
private theorem satisfies_existsInts_critEq_of_forall {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} {ρ : Valuation M} {xs : List GenVar}
    {f : GenVar → IntVar} (hnodup : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (h : ∀ x ∈ xs, ∃ a : M.IntDom, M.coeInt a = ρ.gen x) :
    Satisfies M ρ (Formula.existsInts (xs.map f) (critEqFormula xs f)) := by
  classical
  let pick : GenVar → M.IntDom := fun x =>
    if hx : x ∈ xs then (h x hx).choose else M.num 0
  rw [satisfies_existsInts_iff]
  refine ⟨xs.map pick, by simp, ?_⟩
  rw [satisfies_critEqFormula_iff]
  intro x hx
  rw [Valuation.updateInts_gen]
  have hval : (ρ.updateInts (xs.map f) (xs.map pick)).int (f x) = pick x := by
    have haux : ∀ (ys : List GenVar) (ρ' : Valuation M),
        ys.Nodup → (∀ a ∈ ys, ∀ b ∈ ys, f a = f b → a = b) →
        ∀ z ∈ ys, (ρ'.updateInts (ys.map f) (ys.map pick)).int (f z) = pick z := by
      intro ys ρ' hyn hyinj z hz
      induction ys generalizing ρ' with
      | nil => cases hz
      | cons y ys ihy =>
        rcases List.nodup_cons.mp hyn with ⟨hy, hys⟩
        simp only [List.map_cons, Valuation.updateInts_cons]
        rcases List.mem_cons.mp hz with rfl | hzys
        · have hnot : f z ∉ ys.map f := by
            intro hmem
            simp only [List.mem_map] at hmem
            rcases hmem with ⟨w, hw, hfw⟩
            exact hy ((hyinj w (by simp [hw]) z (by simp) hfw) ▸ hw)
          rw [Valuation.updateInts_of_not_mem _ _ hnot, Valuation.updateInt_self]
        · exact ihy (ρ'.updateInt (f y) (pick y)) hys
            (fun a ha b hb => hyinj a (by simp [ha]) b (by simp [hb])) hzys
    exact haux xs ρ hnodup hinj x hx
  rw [hval]
  simp only [pick, hx, ↓reduceDIte]
  exact (h x hx).choose_spec

/-- **Sharp Repair 9a of Lemma 9** (body-critical variables):
For any regular rule `R`, the formula
$\tau^B(\mathrm{Body}) \to \exists f(\mathbf{X}_{\mathrm{body}})\,(f(\mathbf{X}_{\mathrm{body}}) =
\mathbf{X}_{\mathrm{body}})$ is logically valid for all variables occurring critically in `R.body`.
-/
theorem lemma9_bodyCritical {Sym : Type u} (R : RegularRule Sym) (f : GenVar → IntVar)
    (hinj : IsValidRename R f) :
    IsLogicallyValid.{u, v, w}
      (.imp (tauBBody R.body)
        (Formula.existsInts (R.bodyCriticalVars.map f) (critEqFormula R.bodyCriticalVars f))) := by
  intro M ρ
  rw [satisfies_imp]
  intro hbody
  refine satisfies_existsInts_critEq_of_forall R.nodup_bodyCriticalVars ?_ ?_
  · intro x hx y hy hfx
    exact hinj x (RegularRule.mem_criticalVars_of_mem_bodyCriticalVars hx)
      y (RegularRule.mem_criticalVars_of_mem_bodyCriticalVars hy) hfx
  · intro x hx
    rcases RegularRule.mem_bodyCriticalVars_iff.mp hx with ⟨b, hb, hxb⟩
    have hbSat : Satisfies M ρ (tauBBodyElem b) := satisfies_tauBBody_iff.mp hbody b hb
    have h8 := lemma8_critical b x hxb ⟨0⟩ M ρ hbSat
    simpa [satisfies_existsInt] using h8

/-- **Lemma 9 for constraints** (literal Lemma 9 holds verbatim for every regular constraint):
For any constraint `← Body` (`R.head = .constraint`), every critical variable occurs in `Body`, so
$\tau^B(\mathrm{Body}) \to \exists \mathbf{I}\,(\mathbf{I} = \mathbf{X})$ is logically valid. -/
theorem lemma9_constraint {Sym : Type u} (R : RegularRule Sym) (hR : R.head = .constraint)
    (f : GenVar → IntVar) (hinj : IsValidRename R f) :
    IsLogicallyValid.{u, v, w}
      (.imp (tauBBody R.body)
        (Formula.existsInts (R.criticalVars.map f) (critEqFormula R.criticalVars f))) := by
  rw [RegularRule.criticalVars_eq_bodyCriticalVars_of_constraint hR]
  exact lemma9_bodyCritical R f hinj

/-- **Sharp Repair 9b of Lemma 9** (basic and choice rules with head `p(t)`):
For any basic or choice rule `R` with head atom `a`, any list `V` of `a.args.length` general
variables, and any valid renaming `f`, the formula
$(\tau^B(\mathrm{Body}) \land \mathrm{val}_{\mathbf{t}}(\mathbf{V})) \to
\exists \mathbf{I}\,(\mathbf{I} = \mathbf{X})$ is logically valid for ALL critical variables
$\mathbf{X}$ of $R$ (both head-critical and body-critical). -/
theorem lemma9_rule_head_body {Sym : Type u} (R : RegularRule Sym) (a : RegularAtom Sym)
    (hhead : R.head = .basic a ∨ R.head = .choice a)
    (V : List GenVar) (hVlen : V.length = a.args.length)
    (f : GenVar → IntVar) (hinj : IsValidRename R f) :
    IsLogicallyValid.{u, v, w}
      (.imp (.conj (tauBBody R.body) (valArgs 0 a.args (V.map GenTerm.var)))
        (Formula.existsInts (R.criticalVars.map f) (critEqFormula R.criticalVars f))) := by
  intro M ρ
  rw [satisfies_imp, satisfies_conj]
  rintro ⟨hbody, hval⟩
  refine satisfies_existsInts_critEq_of_forall R.nodup_criticalVars hinj ?_
  intro x hx
  rcases RegularRule.mem_criticalVars_iff.mp hx with hh | ⟨b, hb, hxb⟩
  · have hxa : x ∈ a.arithVars := by
      rcases hhead with h | h <;> rw [h] at hh <;> exact hh
    rcases RegularAtom.mem_arithVars_iff.mp hxa with ⟨arg, harg, hxarg⟩
    exact exists_coeInt_eq_of_valArgs_arithVars hVlen hval harg hxarg
  · have hbSat : Satisfies M ρ (tauBBodyElem b) := satisfies_tauBBody_iff.mp hbody b hb
    have h8 := lemma8_critical b x hxb ⟨0⟩ M ρ hbSat
    simpa [satisfies_existsInt] using h8

end Papers.arxiv_2305_15360
