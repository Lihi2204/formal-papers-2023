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

public import Papers.arxiv_2305_15360.BodyEquiv
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup

/-!
# Lemmas 10–11, Main Lemma, and Theorems 1–2

This module formalizes Lemmas 10–11 and the Main Lemma (Section 5.2), together with Theorems 1–2
(Section 3.4) and the Section 3.3–3.4 example program witness `(r1a), (r2), (r3)`, of Vladimir
Lifschitz, *On Program Completion, with an Application to the Sum and Product Puzzle*
(`arXiv:2305.15360`), proved unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2305_15360.lemma10`: $\exists \mathbf{U}'_R\, F'_R$ is
  logically equivalent to $\exists \mathbf{U}_R\, F_R$.
* `Papers.arxiv_2305_15360.lemma11`: for any regular constraint $\leftarrow
  \mathrm{Body}$, the universal closures of $\neg f_R(\mathrm{Body})$ and
  $\neg \tau^B(\mathrm{Body})$ are logically equivalent.
* `Papers.arxiv_2305_15360.main_lemma`, `main_lemma_with`: $\mathrm{NCOMP}(\Pi)$ is logically
  equivalent to $\mathrm{COMP}(\Pi)$ in classical two-sorted predicate calculus with equality.
* `Papers.arxiv_2305_15360.theorem1`: for any regular program $\Pi$ and stable
  model $S$ of $\Pi$, $S^\uparrow \models \mathrm{NCOMP}(\Pi)$.
* `Papers.arxiv_2305_15360.theorem2`: for any tight regular program $\Pi$ and
  any subset $S$ of its Herbrand base, $S$ is a stable model of $\Pi$ iff
  $S^\uparrow \models \mathrm{NCOMP}(\Pi)$.
* `Papers.arxiv_2305_15360.theorems_nonvacuity_evenFoo`: concrete intended-domain joint
  non-vacuity witness for Theorems 1 and 2 on program `(r1a)+(r2)+(r3)`.
-/

public section

namespace Papers.arxiv_2305_15360

universe u v w

/-! ### Shared Pair-Equality Helper for Lemmas 10 and 11 -/

private theorem critEq_of_updateInts_updateGens {Sym : Type u}
    {M : TwoSortedStructure.{u, v, w} Sym} (ρ : Valuation M)
    {xs : List GenVar} {f : GenVar → IntVar} (hnodupX : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    {as : List M.IntDom} (has : as.length = (xs.map f).length) :
    Satisfies M ((ρ.updateInts (xs.map f) as).updateGens xs (as.map M.coeInt))
      (critEqFormula xs f) := by
  have hnodupI : (xs.map f).Nodup := nodup_map_of_injOn hnodupX hinj
  have haslen : as.length = xs.length := by simpa using has
  rw [satisfies_critEqFormula_iff]
  set ρ' := (ρ.updateInts (xs.map f) as).updateGens xs (as.map M.coeInt)
  have hmapX : xs.map ρ'.gen = as.map M.coeInt :=
    Valuation.map_updateGens_eq _ hnodupX (by simp [haslen])
  have hmapI : (xs.map f).map ρ'.int = as := by
    dsimp only [ρ']
    rw [Valuation.updateGens_int]
    exact Valuation.map_updateInts_eq ρ hnodupI has
  have hpair : ∀ (ys : List GenVar) (bs : List M.IntDom),
      ys.map ρ'.gen = bs.map M.coeInt → (ys.map f).map ρ'.int = bs →
      ∀ y ∈ ys, M.coeInt (ρ'.int (f y)) = ρ'.gen y := by
    intro ys bs h1 h2
    induction ys generalizing bs with
    | nil => intro _ hy; cases hy
    | cons y ys ih =>
      cases bs with
      | nil => simp at h1
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at h1 h2
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hys
        · rw [h2.1, h1.1]
        · exact ih bs h1.2 h2.2 z hys
  exact hpair xs as hmapX hmapI

/-! ### Lemmas 10 and 11 (Section 5.2) -/

/-- Helper: core equivalence $\exists \mathbf{I}\, F_R \leftrightarrow \exists \mathbf{X}\, F'_R$
from the proof of Lemma 10 (lines 805–855). -/
private theorem existsInts_natRuleFormula_iff_existsGens_fandinno {Sym : Type u}
    (R : RegularRule Sym) (a : RegularAtom Sym)
    (hhead : R.head = .basic a ∨ R.head = .choice a)
    (V : List GenVar) (hVlen : V.length = a.args.length)
    (hVfresh : ∀ v ∈ V, v ∉ R.vars)
    (f : GenVar → IntVar) (hinj : IsValidRename R f) :
    LogicallyEquiv.{u, v, w}
      (Formula.existsInts (R.criticalVars.map f) (natRuleFormula R f (V.map GenTerm.var)))
      (Formula.existsGens R.criticalVars (fandinnoRuleFormula R V)) := by
  intro M ρ
  have hnodupX : R.criticalVars.Nodup := List.nodup_dedup _
  have hXdisjV : ∀ x ∈ R.criticalVars, x ∉ V := fun x hx hxV =>
    hVfresh x hxV (RegularRule.mem_vars_of_mem_criticalVars hx)
  have hca : ∀ arg ∈ a.args, ∀ x ∈ arg.arithVars, x ∈ R.criticalVars := fun arg harg x hx => by
    refine RegularRule.mem_criticalVars_iff.mpr (Or.inl ?_)
    rcases hhead with h | h <;> rw [h] <;> exact RegularAtom.mem_arithVars_iff.mpr ⟨arg, harg, hx⟩
  have hnatFreeGen : ∀ x ∈ R.criticalVars,
      x ∉ (natRuleFormula R f (V.map GenTerm.var)).freeGenVars := by
    intro x hx hmem
    have htuple : ∀ y ∈ (Formula.tupleEq (V.map GenTerm.var)
        (a.args.map (renameArg R.criticalVars f))).freeGenVars, y ≠ x := by
      intro y hy hyx
      subst hyx
      rcases mem_freeGenVars_tupleEq hy with ⟨_, hu, hyu⟩ | ⟨_, hw, hyw⟩
      · simp only [List.mem_map] at hu
        rcases hu with ⟨v, hv, rfl⟩
        simp only [GenTerm.genVars_var, List.mem_singleton] at hyu
        subst hyu
        exact hXdisjV y hx hv
      · simp only [List.mem_map] at hw
        rcases hw with ⟨arg, _, rfl⟩
        exact (mem_genVars_renameArg hyw).2 hx
    rcases hhead with h | h
    · rw [natRuleFormula_basic h, Formula.freeGenVars_conj, List.mem_append] at hmem
      rcases hmem with hb | ht
      · exact (mem_freeGenVars_renameBody hb).2 hx
      · exact htuple x ht rfl
    · rw [natRuleFormula_choice h, Formula.freeGenVars_conj, Formula.freeGenVars_conj,
        Formula.freeGenVars_atom, List.mem_append, List.mem_append] at hmem
      rcases hmem with (hb | ht) | hv
      · exact (mem_freeGenVars_renameBody hb).2 hx
      · exact htuple x ht rfl
      · simp only [List.mem_flatMap, List.mem_map] at hv
        rcases hv with ⟨_, ⟨v, hv, rfl⟩, hxv⟩
        simp only [GenTerm.genVars_var, List.mem_singleton] at hxv
        subst hxv
        exact hXdisjV x hx hv
  have hbridge : ∀ (ρ' : Valuation M),
      Satisfies M ρ' (critEqFormula R.criticalVars f) →
      (Satisfies M ρ' (natRuleFormula R f (V.map GenTerm.var)) ↔
        Satisfies M ρ' (fandinnoRuleFormula R V)) := by
    intro ρ' hIX
    have hbody := lemma7 R f M ρ' hIX
    have hIX' := satisfies_critEqFormula_iff.mp hIX
    have hval := satisfies_valArgs_iff_eq_renameArg hIX' hca hVlen
    have hlen : (V.map (GenTerm.var (Sym := Sym))).length =
        (a.args.map (renameArg R.criticalVars f)).length := by simp [hVlen]
    have hteq :
        Satisfies M ρ' (Formula.tupleEq (V.map GenTerm.var)
            (a.args.map (renameArg R.criticalVars f))) ↔
          V.map ρ'.gen = a.args.map (fun arg => evalGenTerm M ρ' (renameArg R.criticalVars f arg))
        := by
      rw [satisfies_tupleEq_iff hlen, List.map_map, List.map_map]
      rfl
    rcases hhead with h | h
    · rw [natRuleFormula_basic h, fandinnoRuleFormula_basic h, satisfies_conj, satisfies_conj]
      exact and_congr hbody (hteq.trans hval.symm)
    · rw [natRuleFormula_choice h, fandinnoRuleFormula_choice h, satisfies_conj, satisfies_conj,
        satisfies_conj, satisfies_conj]
      exact and_congr (and_congr hbody (hteq.trans hval.symm)) Iff.rfl
  rw [satisfies_existsInts_iff, satisfies_existsGens_iff]
  constructor
  · rintro ⟨as, has, hnat⟩
    have haslen : as.length = R.criticalVars.length := by simpa using has
    refine ⟨as.map M.coeInt, by simp [haslen], ?_⟩
    set ρ' := (ρ.updateInts (R.criticalVars.map f) as).updateGens R.criticalVars (as.map M.coeInt)
    have hIX : Satisfies M ρ' (critEqFormula R.criticalVars f) :=
      critEq_of_updateInts_updateGens ρ hnodupX hinj has
    have hnat' : Satisfies M ρ' (natRuleFormula R f (V.map GenTerm.var)) := by
      refine (satisfies_congr ?_ (fun i _ => congrFun (Valuation.updateGens_int _ _ _).symm i)).mp
        hnat
      intro x hx
      have hxnot : x ∉ R.criticalVars := fun hc => hnatFreeGen x hc hx
      exact (Valuation.updateGens_of_not_mem _ _ hxnot).symm
    have hfand' : Satisfies M ρ' (fandinnoRuleFormula R V) := (hbridge ρ' hIX).mp hnat'
    refine (satisfies_congr ?_ ?_).mp hfand'
    · intro x _
      dsimp only [ρ']
      rw [← Valuation.updateGens_updateInts_comm, Valuation.updateInts_gen]
    · intro i hi
      rw [freeIntVars_fandinnoRuleFormula] at hi
      cases hi
  · rintro ⟨gs, _, hfand⟩
    have hbodyVal :
        Satisfies M (ρ.updateGens R.criticalVars gs)
          (.conj (tauBBody R.body) (valArgs 0 a.args (V.map GenTerm.var))) := by
      rcases hhead with h | h
      · rw [fandinnoRuleFormula_basic h] at hfand; exact hfand
      · rw [fandinnoRuleFormula_choice h, satisfies_conj] at hfand; exact hfand.1
    have h9 := lemma9_rule_head_body R a hhead V hVlen f hinj M (ρ.updateGens R.criticalVars gs)
      hbodyVal
    rw [satisfies_existsInts_iff] at h9
    rcases h9 with ⟨as, has, hIX⟩
    refine ⟨as, has, ?_⟩
    set ρ' := (ρ.updateGens R.criticalVars gs).updateInts (R.criticalVars.map f) as
    have hfand' : Satisfies M ρ' (fandinnoRuleFormula R V) := by
      refine (satisfies_congr (fun x _ => congrFun (Valuation.updateInts_gen _ _ _).symm x) ?_).mp
        hfand
      intro i hi
      rw [freeIntVars_fandinnoRuleFormula] at hi
      cases hi
    have hnat' : Satisfies M ρ' (natRuleFormula R f (V.map GenTerm.var)) :=
      (hbridge ρ' hIX).mpr hfand'
    refine (satisfies_congr ?_ ?_).mp hnat'
    · intro x hx
      have hxnot : x ∉ R.criticalVars := fun hc => hnatFreeGen x hc hx
      dsimp only [ρ']
      rw [Valuation.updateInts_gen, Valuation.updateGens_of_not_mem _ _ hxnot,
        Valuation.updateInts_gen]
    · intro i _
      dsimp only [ρ']
      rw [Valuation.updateGens_updateInts_comm, Valuation.updateGens_int]

/-- **Lemma 10** (`\label{lem10}`, Section 5.2):
For any basic or choice rule `R` with head atom `a`, valid renaming `f`, and fresh general
variables `V` (length `a.args.length`, disjoint from `R.vars`), the formula
$\exists \mathbf{U}'_R\, F'_R$ is logically equivalent to $\exists \mathbf{U}_R\, F_R$. -/
theorem lemma10 {Sym : Type u} (R : RegularRule Sym) (a : RegularAtom Sym)
    (hhead : R.head = .basic a ∨ R.head = .choice a)
    (V : List GenVar) (hVlen : V.length = a.args.length)
    (hVfresh : ∀ v ∈ V, v ∉ R.vars)
    (f : GenVar → IntVar) (hinj : IsValidRename R f) :
    LogicallyEquiv.{u, v, w}
      (Formula.existsGens R.vars (fandinnoRuleFormula R V))
      (natRuleDisjunct R f (V.map GenTerm.var)) := by
  intro M ρ
  have hpart : ∀ x : GenVar, x ∈ R.vars ↔ x ∈ R.nonCritVars ++ R.criticalVars := by
    intro x
    rw [List.mem_append, RegularRule.mem_nonCritVars_iff]
    constructor
    · intro hx
      by_cases hc : x ∈ R.criticalVars
      · exact Or.inr hc
      · exact Or.inl ⟨hx, hc⟩
    · rintro (⟨hx, _⟩ | hc)
      · exact hx
      · exact RegularRule.mem_vars_of_mem_criticalVars hc
  rw [satisfies_existsGens_congr_vars hpart, existsGens_append, natRuleDisjunct_eq_exists]
  rw [satisfies_existsGens_iff, satisfies_existsGens_iff]
  refine exists_congr fun gs => and_congr Iff.rfl ?_
  have hdedup : ∀ i : IntVar, i ∈ R.criticalVars.map f ↔ i ∈ R.critIntVars f := fun i => by
    rw [RegularRule.mem_critIntVars_iff, List.mem_map]
  rw [← satisfies_existsInts_congr_vars hdedup]
  exact (existsInts_natRuleFormula_iff_existsGens_fandinno R a hhead V hVlen hVfresh f hinj M
    (ρ.updateGens R.nonCritVars gs)).symm

/-- **Lemma 11** (`\label{lem11}`, Section 5.2):
If $R$ is a regular constraint $\leftarrow \mathrm{Body}$, then the universal closures of
$\neg f_R(\mathrm{Body})$ and $\neg \tau^B(\mathrm{Body})$ are logically equivalent. -/
theorem lemma11 {Sym : Type u} (R : RegularRule Sym) (hR : R.head = .constraint)
    (f : GenVar → IntVar) (hinj : IsValidRename R f) :
    LogicallyEquiv.{u, v, w}
      (Formula.neg (renameBody R.criticalVars f R.body)).universalClosure
      (Formula.neg (tauBBody R.body)).universalClosure := by
  intro M ρ
  rw [satisfies_universalClosure_iff, satisfies_universalClosure_iff]
  have hnodupX : R.criticalVars.Nodup := List.nodup_dedup _
  have hexists : ∀ ρ' : Valuation M,
      Satisfies M ρ' (Formula.existsInts (R.criticalVars.map f)
          (renameBody R.criticalVars f R.body)) ↔
        Satisfies M ρ' (Formula.existsGens R.criticalVars (tauBBody R.body)) := by
    intro ρ'
    rw [satisfies_existsInts_iff, satisfies_existsGens_iff]
    constructor
    · rintro ⟨as, has, hnat⟩
      have haslen : as.length = R.criticalVars.length := by simpa using has
      refine ⟨as.map M.coeInt, by simp [haslen], ?_⟩
      set ρ'' :=
        (ρ'.updateInts (R.criticalVars.map f) as).updateGens R.criticalVars (as.map M.coeInt)
      have hIX : Satisfies M ρ'' (critEqFormula R.criticalVars f) :=
        critEq_of_updateInts_updateGens ρ' hnodupX hinj has
      have hnat' : Satisfies M ρ'' (renameBody R.criticalVars f R.body) := by
        refine (satisfies_congr ?_ (fun i _ => congrFun (Valuation.updateGens_int _ _ _).symm i)).mp
          hnat
        intro x hx
        exact (Valuation.updateGens_of_not_mem _ _ (mem_freeGenVars_renameBody hx).2).symm
      have htau' : Satisfies M ρ'' (tauBBody R.body) := (lemma7 R f M ρ'' hIX).mp hnat'
      refine (satisfies_congr ?_ ?_).mp htau'
      · intro x _
        dsimp only [ρ'']
        rw [← Valuation.updateGens_updateInts_comm, Valuation.updateInts_gen]
      · intro i hi
        rw [freeIntVars_tauBBody] at hi
        cases hi
    · rintro ⟨gs, _, htau⟩
      have h9 := lemma9_constraint R hR f hinj M (ρ'.updateGens R.criticalVars gs) htau
      rw [satisfies_existsInts_iff] at h9
      rcases h9 with ⟨as, has, hIX⟩
      refine ⟨as, has, ?_⟩
      set ρ'' := (ρ'.updateGens R.criticalVars gs).updateInts (R.criticalVars.map f) as
      have htau' : Satisfies M ρ'' (tauBBody R.body) := by
        refine (satisfies_congr (fun x _ => congrFun (Valuation.updateInts_gen _ _ _).symm x) ?_).mp
          htau
        intro i hi
        rw [freeIntVars_tauBBody] at hi
        cases hi
      have hnat' : Satisfies M ρ'' (renameBody R.criticalVars f R.body) :=
        (lemma7 R f M ρ'' hIX).mpr htau'
      refine (satisfies_congr ?_ ?_).mp hnat'
      · intro x hx
        dsimp only [ρ'']
        rw [Valuation.updateInts_gen,
          Valuation.updateGens_of_not_mem _ _ (mem_freeGenVars_renameBody hx).2,
          Valuation.updateInts_gen]
      · intro i _
        dsimp only [ρ'']
        rw [Valuation.updateGens_updateInts_comm, Valuation.updateGens_int]
  constructor
  · intro hall ρ' htau
    have h1 : Satisfies M ρ' (Formula.existsGens R.criticalVars (tauBBody R.body)) := by
      rw [satisfies_existsGens_iff]
      refine ⟨R.criticalVars.map ρ'.gen, by simp, ?_⟩
      refine (satisfies_congr ?_ (fun i _ => congrFun (Valuation.updateGens_int _ _ _).symm i)).mp
        htau
      intro x _
      by_cases hx : x ∈ R.criticalVars
      · exact (Valuation.updateGens_map_apply ρ' ρ'.gen hx).symm
      · exact (Valuation.updateGens_of_not_mem ρ' _ hx).symm
    have h2 := (hexists ρ').mpr h1
    rw [satisfies_existsInts_iff] at h2
    rcases h2 with ⟨as, _, hnat⟩
    exact hall (ρ'.updateInts (R.criticalVars.map f) as) hnat
  · intro hall ρ' hnat
    have h1 : Satisfies M ρ' (Formula.existsInts (R.criticalVars.map f)
        (renameBody R.criticalVars f R.body)) := by
      rw [satisfies_existsInts_iff]
      refine ⟨(R.criticalVars.map f).map ρ'.int, by simp, ?_⟩
      refine (satisfies_congr (fun x _ => congrFun (Valuation.updateInts_gen _ _ _).symm x) ?_).mp
        hnat
      intro i _
      by_cases hi : i ∈ R.criticalVars.map f
      · exact (Valuation.updateInts_map_apply ρ' ρ'.int hi).symm
      · exact (Valuation.updateInts_of_not_mem ρ' _ hi).symm
    have h2 := (hexists ρ').mp h1
    rw [satisfies_existsGens_iff] at h2
    rcases h2 with ⟨gs, _, htau⟩
    exact hall (ρ'.updateGens R.criticalVars gs) htau

/-! ### Main Lemma and Theorems 1–2 (Sections 3.4 & 5.2) -/

/-- **Main Lemma** (Section 5.2, lines 716–720):
For any regular program $\Pi$, $\mathrm{NCOMP}(\Pi)$ is logically equivalent to
$\mathrm{COMP}(\Pi)$ in classical two-sorted predicate calculus with equality. -/
theorem main_lemma {Sym : Type u} (prog : RegularProgram Sym) :
    TheoryEquiv.{u, v, w} (ncomp prog) (comp prog) := by
  intro M
  have hdefEquiv : ∀ ps ∈ prog.predSyms,
      SatisfiesAll M (completedDef prog ps) ↔ SatisfiesAll M (fandinnoCompletedDef prog ps) := by
    intro ps _
    refine forall_congr' fun ρ => ?_
    rw [satisfies_completedDef_iff, satisfies_completedDefOf_iff,
      satisfies_fandinnoCompletedDef_iff, satisfies_fandinnoCompletedDefOf_iff]
    set V := genVarBlock (freshGenVarIdx prog.vars) ps.arity
    have hVlen : V.length = ps.arity := length_genVarBlock _ _
    refine forall_congr' fun vs => imp_congr_right fun _ => ?_
    refine iff_congr Iff.rfl <| exists_congr fun R => and_congr_right fun hR => ?_
    rcases RegularProgram.mem_definitionOf_iff.mp hR with ⟨hRprog, hRhead⟩
    have hVfresh : ∀ v ∈ V, v ∉ R.vars := fun v hv hvR =>
      not_mem_of_mem_genVarBlock_fresh hv (RegularProgram.mem_vars_iff.mpr ⟨R, hRprog, hvR⟩)
    cases hRh : R.head with
    | constraint =>
      rw [RegularRule.headPredSym_eq_constraint hRh] at hRhead; cases hRhead
    | basic a =>
      have halen : V.length = a.args.length := by
        rw [RegularRule.headPredSym_eq_basic hRh, Option.some.injEq] at hRhead
        rw [hVlen, ← hRhead]; rfl
      exact (lemma10 R a (Or.inl hRh) V halen hVfresh canonicalRename
        (isValidRename_canonical R) M (ρ.updateGens V vs)).symm
    | choice a =>
      have halen : V.length = a.args.length := by
        rw [RegularRule.headPredSym_eq_choice hRh, Option.some.injEq] at hRhead
        rw [hVlen, ← hRhead]; rfl
      exact (lemma10 R a (Or.inr hRh) V halen hVfresh canonicalRename
        (isValidRename_canonical R) M (ρ.updateGens V vs)).symm
  constructor
  · intro hncomp φ hφ
    rcases mem_comp_iff.mp hφ with ⟨ps, hps, rfl⟩ | ⟨R, hR, hRh, rfl⟩
    · exact (hdefEquiv ps hps).mp
        (hncomp (completedDef prog ps) (mem_ncomp_iff.mpr (Or.inl ⟨ps, hps, rfl⟩)))
    · intro ρ
      have h1 := hncomp _ (mem_ncomp_iff.mpr (Or.inr ⟨R, hR, hRh, rfl⟩)) ρ
      exact (lemma11 R hRh canonicalRename (isValidRename_canonical R) M ρ).mp h1
  · intro hcomp φ hφ
    rcases mem_ncomp_iff.mp hφ with ⟨ps, hps, rfl⟩ | ⟨R, hR, hRh, rfl⟩
    · exact (hdefEquiv ps hps).mpr
        (hcomp (fandinnoCompletedDef prog ps) (mem_comp_iff.mpr (Or.inl ⟨ps, hps, rfl⟩)))
    · intro ρ
      have h1 := hcomp _ (mem_comp_iff.mpr (Or.inr ⟨R, hR, hRh, rfl⟩)) ρ
      exact (lemma11 R hRh canonicalRename (isValidRename_canonical R) M ρ).mpr h1

/-- Independence of `NCOMP` from the choice of fresh general variables `VMap` and valid rule
renamings `fMap`: any valid `ncompWith prog VMap fMap` is equivalent to `comp prog`. -/
theorem main_lemma_with {Sym : Type u} (prog : RegularProgram Sym)
    (VMap : PredSym Sym → List GenVar)
    (hVlen : ∀ ps ∈ prog.predSyms, (VMap ps).length = ps.arity)
    (hVnodup : ∀ ps ∈ prog.predSyms, (VMap ps).Nodup)
    (hVfresh : ∀ ps ∈ prog.predSyms, ∀ v ∈ VMap ps, v ∉ prog.vars)
    (fMap : RegularRule Sym → GenVar → IntVar)
    (hfValid : ∀ R ∈ prog, IsValidRename R (fMap R)) :
    TheoryEquiv.{u, v, w} (ncompWith prog VMap fMap) (comp prog) := by
  intro M
  have hswapV : ∀ (ps : PredSym Sym) (hps : ps ∈ prog.predSyms),
      SatisfiesAll M (completedDefOf prog ps (VMap ps) fMap) ↔
        SatisfiesAll M (fandinnoCompletedDef prog ps) := by
    intro ps hps
    have hV1len : (VMap ps).length = ps.arity := hVlen ps hps
    have hV1nodup : (VMap ps).Nodup := hVnodup ps hps
    set V2 := genVarBlock (freshGenVarIdx prog.vars) ps.arity
    have hV2len : V2.length = ps.arity := length_genVarBlock _ _
    have hV2nodup : V2.Nodup := nodup_genVarBlock _ _
    have hStep1 : SatisfiesAll M (completedDefOf prog ps (VMap ps) fMap) ↔
        SatisfiesAll M (fandinnoCompletedDefOf prog ps (VMap ps)) := by
      refine forall_congr' fun ρ => ?_
      rw [satisfies_completedDefOf_iff, satisfies_fandinnoCompletedDefOf_iff]
      refine forall_congr' fun vs => imp_congr_right fun _ => ?_
      refine iff_congr Iff.rfl <| exists_congr fun R => and_congr_right fun hR => ?_
      rcases RegularProgram.mem_definitionOf_iff.mp hR with ⟨hRprog, hRhead⟩
      have hVf : ∀ v ∈ VMap ps, v ∉ R.vars := fun v hv hvR =>
        hVfresh ps hps v hv (RegularProgram.mem_vars_iff.mpr ⟨R, hRprog, hvR⟩)
      cases hRh : R.head with
      | constraint =>
        rw [RegularRule.headPredSym_eq_constraint hRh] at hRhead; cases hRhead
      | basic a =>
        have halen : (VMap ps).length = a.args.length := by
          rw [RegularRule.headPredSym_eq_basic hRh, Option.some.injEq] at hRhead
          rw [hV1len, ← hRhead]; rfl
        exact (lemma10 R a (Or.inl hRh) (VMap ps) halen hVf (fMap R) (hfValid R hRprog) M
          (ρ.updateGens (VMap ps) vs)).symm
      | choice a =>
        have halen : (VMap ps).length = a.args.length := by
          rw [RegularRule.headPredSym_eq_choice hRh, Option.some.injEq] at hRhead
          rw [hV1len, ← hRhead]; rfl
        exact (lemma10 R a (Or.inr hRh) (VMap ps) halen hVf (fMap R) (hfValid R hRprog) M
          (ρ.updateGens (VMap ps) vs)).symm
    have hStep2 : SatisfiesAll M (fandinnoCompletedDefOf prog ps (VMap ps)) ↔
        SatisfiesAll M (fandinnoCompletedDef prog ps) := by
      have hvalSwap : ∀ (R : RegularRule Sym) (hR : R ∈ prog.definitionOf ps)
          (ρ : Valuation M) (vs : List M.Gen) (hvs : vs.length = ps.arity),
          Satisfies M (ρ.updateGens (VMap ps) vs)
              (Formula.existsGens R.vars (fandinnoRuleFormula R (VMap ps))) ↔
            Satisfies M (ρ.updateGens V2 vs)
              (Formula.existsGens R.vars (fandinnoRuleFormula R V2)) := by
        intro R hR ρ vs hvs
        rcases RegularProgram.mem_definitionOf_iff.mp hR with ⟨hRprog, hRhead⟩
        have hVf1 : ∀ v ∈ VMap ps, v ∉ R.vars := fun v hv hvR =>
          hVfresh ps hps v hv (RegularProgram.mem_vars_iff.mpr ⟨R, hRprog, hvR⟩)
        have hVf2 : ∀ v ∈ V2, v ∉ R.vars := fun v hv hvR =>
          not_mem_of_mem_genVarBlock_fresh hv (RegularProgram.mem_vars_iff.mpr ⟨R, hRprog, hvR⟩)
        rw [satisfies_existsGens_iff, satisfies_existsGens_iff]
        refine exists_congr fun gs => and_congr Iff.rfl ?_
        set ρ1 := (ρ.updateGens (VMap ps) vs).updateGens R.vars gs
        set ρ2 := (ρ.updateGens V2 vs).updateGens R.vars gs
        have hagreeR : ∀ x ∈ R.vars, ρ1.gen x = ρ2.gen x := fun x hx => by
          dsimp only [ρ1, ρ2]
          rw [Valuation.updateGens_comm_of_disjoint ρ vs gs hVf1,
            Valuation.updateGens_comm_of_disjoint ρ vs gs hVf2]
          have h1 : x ∉ VMap ps := fun h => hVf1 x h hx
          have h2 : x ∉ V2 := fun h => hVf2 x h hx
          rw [Valuation.updateGens_of_not_mem _ _ h1, Valuation.updateGens_of_not_mem _ _ h2]
        have hmap1 : (VMap ps).map ρ1.gen = vs := by
          dsimp only [ρ1]
          rw [Valuation.updateGens_comm_of_disjoint ρ vs gs hVf1]
          exact Valuation.map_updateGens_eq _ hV1nodup (hvs.trans hV1len.symm)
        have hmap2 : V2.map ρ2.gen = vs := by
          dsimp only [ρ2]
          rw [Valuation.updateGens_comm_of_disjoint ρ vs gs hVf2]
          exact Valuation.map_updateGens_eq _ hV2nodup (hvs.trans hV2len.symm)
        have hbodyEq : Satisfies M ρ1 (tauBBody R.body) ↔ Satisfies M ρ2 (tauBBody R.body) := by
          refine satisfies_congr ?_ ?_
          · intro x hx
            rcases mem_freeGenVars_tauBBody hx with ⟨b, hb, hxb⟩
            exact hagreeR x (RegularRule.mem_vars_iff.mpr (Or.inr ⟨b, hb, hxb⟩))
          · intro i hi
            rw [freeIntVars_tauBBody] at hi
            cases hi
        have hvalEq : ∀ (a : RegularAtom Sym), (R.head = .basic a ∨ R.head = .choice a) →
            (Satisfies M ρ1 (valArgs 0 a.args ((VMap ps).map GenTerm.var)) ↔
              Satisfies M ρ2 (valArgs 0 a.args (V2.map GenTerm.var))) := by
          intro a ha
          have hlen1 : (VMap ps).length = a.args.length := by
            rcases ha with h | h
            · rw [RegularRule.headPredSym_eq_basic h, Option.some.injEq] at hRhead
              rw [hV1len, ← hRhead]; rfl
            · rw [RegularRule.headPredSym_eq_choice h, Option.some.injEq] at hRhead
              rw [hV1len, ← hRhead]; rfl
          have hlen2 : V2.length = a.args.length := by rw [hV2len, ← hV1len, hlen1]
          have haux : ∀ (ts : List (RegularArg Sym)) (ws1 ws2 : List GenVar),
              ws1.length = ts.length → ws2.length = ts.length →
              ws1.map ρ1.gen = ws2.map ρ2.gen →
              (∀ arg ∈ ts, ∀ x ∈ arg.vars, ρ1.gen x = ρ2.gen x) →
              (Satisfies M ρ1 (valArgs 0 ts (ws1.map GenTerm.var)) ↔
                Satisfies M ρ2 (valArgs 0 ts (ws2.map GenTerm.var))) := by
            intro ts ws1 ws2 hl1 hl2 hwm hta
            induction ts generalizing ws1 ws2 with
            | nil =>
              cases ws1 with
              | cons _ _ => simp at hl1
              | nil =>
                cases ws2 with
                | cons _ _ => simp at hl2
                | nil => exact Iff.rfl
            | cons arg ts ih =>
              cases ws1 with
              | nil => simp at hl1
              | cons w1 ws1 =>
                cases ws2 with
                | nil => simp at hl2
                | cons w2 ws2 =>
                  simp only [List.length_cons, Nat.succ.injEq] at hl1 hl2
                  simp only [List.map_cons, List.cons.injEq] at hwm
                  rw [List.map_cons, List.map_cons, valArgs_cons_cons, valArgs_cons_cons,
                    satisfies_conj, satisfies_conj, satisfies_valArg_iff (by simp),
                    satisfies_valArg_iff (by simp), evalGenTerm_var, evalGenTerm_var, hwm.1]
                  exact and_congr (valArgRel_congr_gen (hta arg (by simp)) _)
                    (ih ws1 ws2 hl1 hl2 hwm.2 (fun b hb => hta b (by simp [hb])))
          refine haux a.args (VMap ps) V2 hlen1 hlen2 (hmap1.trans hmap2.symm) fun arg harg x hx =>
            hagreeR x ?_
          refine RegularRule.mem_vars_iff.mpr (Or.inl ?_)
          rcases ha with h | h <;> rw [h] <;> exact RegularAtom.mem_vars_iff.mpr ⟨arg, harg, hx⟩
        cases hRh : R.head with
        | constraint =>
          rw [fandinnoRuleFormula_constraint hRh, fandinnoRuleFormula_constraint hRh,
            satisfies_falsum, satisfies_falsum]
        | basic a =>
          rw [fandinnoRuleFormula_basic hRh, fandinnoRuleFormula_basic hRh,
            satisfies_conj, satisfies_conj]
          exact and_congr hbodyEq (hvalEq a (Or.inl hRh))
        | choice a =>
          rw [fandinnoRuleFormula_choice hRh, fandinnoRuleFormula_choice hRh,
            satisfies_conj, satisfies_conj, satisfies_conj, satisfies_conj,
            satisfies_atom, satisfies_atom]
          have hev1 : ((VMap ps).map GenTerm.var).map (evalGenTerm M ρ1) = vs := by
            rw [List.map_map]; exact hmap1
          have hev2 : (V2.map GenTerm.var).map (evalGenTerm M ρ2) = vs := by
            rw [List.map_map]; exact hmap2
          rw [hev1, hev2]
          exact and_congr (and_congr hbodyEq (hvalEq a (Or.inr hRh))) Iff.rfl
      refine forall_congr' fun ρ => ?_
      rw [satisfies_fandinnoCompletedDefOf_iff, satisfies_fandinnoCompletedDef_iff,
        satisfies_fandinnoCompletedDefOf_iff]
      constructor
      · intro h vs hvs
        have h1 := h vs (hvs.trans (hV2len.trans hV1len.symm))
        have hev1 : ((VMap ps).map GenTerm.var).map (evalGenTerm M (ρ.updateGens (VMap ps) vs)) =
            vs := by
          rw [List.map_map]
          exact Valuation.map_updateGens_eq ρ hV1nodup (hvs.trans (hV2len.trans hV1len.symm))
        have hev2 : (V2.map GenTerm.var).map (evalGenTerm M (ρ.updateGens V2 vs)) = vs := by
          rw [List.map_map]
          exact Valuation.map_updateGens_eq ρ hV2nodup hvs
        rw [hev1] at h1
        rw [hev2]
        refine Iff.trans h1 ?_
        exact exists_congr fun R => and_congr_right fun hR => hvalSwap R hR ρ vs (hvs.trans hV2len)
      · intro h vs hvs
        have h1 := h vs (hvs.trans (hV1len.trans hV2len.symm))
        have hev1 : ((VMap ps).map GenTerm.var).map (evalGenTerm M (ρ.updateGens (VMap ps) vs)) =
            vs := by
          rw [List.map_map]
          exact Valuation.map_updateGens_eq ρ hV1nodup hvs
        have hev2 : (V2.map GenTerm.var).map (evalGenTerm M (ρ.updateGens V2 vs)) = vs := by
          rw [List.map_map]
          exact Valuation.map_updateGens_eq ρ hV2nodup (hvs.trans (hV1len.trans hV2len.symm))
        rw [hev2] at h1
        rw [hev1]
        refine Iff.trans h1 ?_
        exact exists_congr fun R => and_congr_right fun hR =>
          (hvalSwap R hR ρ vs (hvs.trans hV1len)).symm
    exact hStep1.trans hStep2
  constructor
  · intro hncomp φ hφ
    rcases mem_comp_iff.mp hφ with ⟨ps, hps, rfl⟩ | ⟨R, hR, hRh, rfl⟩
    · exact (hswapV ps hps).mp
        (hncomp _ (mem_ncompWith_iff.mpr (Or.inl ⟨ps, hps, rfl⟩)))
    · intro ρ
      have h1 := hncomp _ (mem_ncompWith_iff.mpr (Or.inr ⟨R, hR, hRh, rfl⟩)) ρ
      exact (lemma11 R hRh (fMap R) (hfValid R hR) M ρ).mp h1
  · intro hcomp φ hφ
    rcases mem_ncompWith_iff.mp hφ with ⟨ps, hps, rfl⟩ | ⟨R, hR, hRh, rfl⟩
    · exact (hswapV ps hps).mpr
        (hcomp _ (mem_comp_iff.mpr (Or.inl ⟨ps, hps, rfl⟩)))
    · intro ρ
      have h1 := hcomp _ (mem_comp_iff.mpr (Or.inr ⟨R, hR, hRh, rfl⟩)) ρ
      exact (lemma11 R hRh (fMap R) (hfValid R hR) M ρ).mpr h1

/-- **Theorem 1** (`\label{thm1}`, Section 3.4):
For any regular program $\Pi$ and any stable model $S$ of $\Pi$ (a subset of its Herbrand base),
$S^\uparrow$ satisfies $\mathrm{NCOMP}(\Pi)$. -/
theorem theorem1 {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)] [IsPrecomputedOrder Sym]
    (prog : RegularProgram Sym) (S : Set (GroundAtom Sym)) (hstable : IsStableModel prog S) :
    SatisfiesTheory (herbrandStructure S) (ncomp prog) :=
  (main_lemma prog (herbrandStructure S)).mpr (lemma1 prog S hstable)

/-- **Theorem 2** (`\label{thm2}`, Section 3.4):
For any tight regular program $\Pi$ and any subset $S$ of its Herbrand base, $S$ is a stable model
of $\Pi$ iff $S^\uparrow$ satisfies $\mathrm{NCOMP}(\Pi)$. -/
theorem theorem2 {Sym : Type u} [LinearOrder (PrecomputedTerm Sym)] [IsPrecomputedOrder Sym]
    (prog : RegularProgram Sym) (htight : IsTight prog)
    (S : Set (GroundAtom Sym)) (hS : S ⊆ prog.herbrandBase) :
    IsStableModel prog S ↔ SatisfiesTheory (herbrandStructure S) (ncomp prog) :=
  (lemma2 prog htight S hS).trans (main_lemma prog (herbrandStructure S)).symm

/-! ### Non-Vacuity Witness on Section 3.3–3.4 Program (r1a), (r2), (r3) -/

/-- Symbols for the Section 3.3 example program (rules (r1a), (r2), (r3)): `even/1` and `foo/1`. -/
inductive EvenFooSym : Type
  | even
  | foo
  deriving DecidableEq, Repr

/-- Linear order on `EvenFooSym` (`even < foo`) for Herbrand interpretation witnesses. -/
@[instance_reducible]
def EvenFooSym.instLinearOrder : LinearOrder EvenFooSym :=
  LinearOrder.lift' (fun s : EvenFooSym => match s with | .even => (0 : ℕ) | .foo => 1)
    (fun a b h => by cases a <;> cases b <;> simp_all)

/-- The 3-rule example program from Section 3.3 (rules (r1a), (r2), (r3)):
* `even(2 * X) ← X = -10 .. 10` (basic rule with arithmetic and interval),
* `{foo(X)} ← even(X)` (choice rule),
* `← not foo(0)` (constraint with negation). -/
@[expose]
def evenFooProgram : RegularProgram EvenFooSym :=
  [ { head := .basic ⟨.even, [.term (.binOp .mul (.num 2) (.var ⟨0⟩))]⟩
      body := [.comp (.interval (.var ⟨0⟩) (.num (-10)) (.num 10))] },
    { head := .choice ⟨.foo, [.term (.var ⟨0⟩)]⟩
      body := [.posAtom ⟨.even, [.term (.var ⟨0⟩)]⟩] },
    { head := .constraint
      body := [.negAtom ⟨.foo, [.term (.num 0)]⟩] } ]

/-- Section 3.4 (line 403): the example program (r1a)+(r2)+(r3) is tight (its positive dependency
graph has the single edge `foo/1 → even/1`). -/
theorem evenFooProgram_isTight : IsTight evenFooProgram := by
  refine ⟨fun ps hcycle => ?_⟩
  have hedge : ∀ p q, posDepEdge evenFooProgram p q → p = ⟨.foo, 1⟩ ∧ q = ⟨.even, 1⟩ := by
    rintro p q ⟨R, hR, hhead, a, ha, rfl⟩
    rcases List.mem_cons.mp hR with rfl | hR1
    · simp at ha
    · rcases List.mem_cons.mp hR1 with rfl | hR2
      · simp only [RegularRule.headPredSym_mk, RuleHead.headPredSym_choice,
          Option.some.injEq] at hhead
        simp only [List.mem_singleton, BodyElem.posAtom.injEq] at ha
        subst ha
        exact ⟨hhead.symm, rfl⟩
      · rcases List.mem_cons.mp hR2 with rfl | hnil
        · simp at hhead
        · cases hnil
  cases hcycle with
  | single h1 =>
    rcases hedge _ _ h1 with ⟨hp, hq⟩
    have hne : (⟨.foo, 1⟩ : PredSym EvenFooSym) ≠ ⟨.even, 1⟩ := fun h => by
      have := congrArg PredSym.name h; cases this
    exact hne (hp.symm.trans hq)
  | tail htr hstep =>
    rcases hedge _ _ hstep with ⟨hmid, _⟩
    cases htr with
    | single h0 =>
      rcases hedge _ _ h0 with ⟨_, hmid'⟩
      have hne : (⟨.foo, 1⟩ : PredSym EvenFooSym) ≠ ⟨.even, 1⟩ := fun h => by
        have := congrArg PredSym.name h; cases this
      exact hne (hmid.symm.trans hmid')
    | tail _ h0 =>
      rcases hedge _ _ h0 with ⟨_, hmid'⟩
      have hne : (⟨.foo, 1⟩ : PredSym EvenFooSym) ≠ ⟨.even, 1⟩ := fun h => by
        have := congrArg PredSym.name h; cases this
      exact hne (hmid.symm.trans hmid')

/-- Intended-domain joint non-vacuity witness for Theorems 1 and 2 on `evenFooProgram`:
the concrete Herbrand subset `S = {even(2k) | -10 ≤ k ≤ 10} ∪ {foo(0)}` satisfies all hypotheses
of Theorems 1 and 2, is a genuine stable model, and satisfies `NCOMP(evenFooProgram)`. -/
theorem theorems_nonvacuity_evenFoo :
    let _ : LinearOrder EvenFooSym := EvenFooSym.instLinearOrder
    let _ : LinearOrder (PrecomputedTerm EvenFooSym) := PrecomputedTerm.instLinearOrder
    ∃ S : Set (GroundAtom EvenFooSym),
      IsTight evenFooProgram ∧
      S ⊆ evenFooProgram.herbrandBase ∧
      IsStableModel evenFooProgram S ∧
      SatisfiesTheory (herbrandStructure S) (ncomp evenFooProgram) := by
  let _ : LinearOrder EvenFooSym := EvenFooSym.instLinearOrder
  let _ : LinearOrder (PrecomputedTerm EvenFooSym) := PrecomputedTerm.instLinearOrder
  let _ : IsPrecomputedOrder EvenFooSym := instIsPrecomputedOrder
  let S : Set (GroundAtom EvenFooSym) :=
    {a | (a.pred = .even ∧ ∃ k : ℤ, -10 ≤ k ∧ k ≤ 10 ∧ a.args = [.num (2 * k)]) ∨
         a = ⟨.foo, [.num 0]⟩}
  have hSsub : S ⊆ evenFooProgram.herbrandBase := by
    intro a ha
    rcases ha with ⟨hpred, k, _, _, hargs⟩ | rfl
    · rcases a with ⟨p, args⟩
      dsimp at hpred hargs
      subst hpred; subst hargs
      exact RegularProgram.mem_herbrandBase_iff.mpr (by simp [evenFooProgram])
    · exact RegularProgram.mem_herbrandBase_iff.mpr (by simp [evenFooProgram])
  have hSsat : (tauProgram evenFooProgram).Satisfies S := by
    rw [tauProgram_satisfies_iff]
    intro R hR θ
    rw [tauRule_satisfies_iff]
    rcases List.mem_cons.mp hR with rfl | hR1
    · intro hbody
      rw [tauBody_cons_satisfies_iff, tauBodyElem_comp_satisfies_iff] at hbody
      rcases hbody.1 with ⟨k, m, n, hk, hm, hn, hmk, hkn⟩
      simp only [evalRegularTerm_var, evalRegularTerm_num, Option.some.injEq,
        PrecomputedTerm.num.injEq] at hk hm hn
      subst hm; subst hn
      simp only [tauHead_basic, evalRegularArgs_cons, evalRegularArgs_nil, evalRegularArg_term,
        evalRegularTerm_binOp, evalRegularTerm_num, evalRegularTerm_var, hk, ArithOp.eval_mul,
        InfFormula.satisfies_atom]
      exact Or.inl ⟨rfl, k, hmk, hkn, rfl⟩
    · rcases List.mem_cons.mp hR1 with rfl | hR2
      · intro _
        simp only [tauHead_choice, evalRegularArgs_cons, evalRegularArgs_nil, evalRegularArg_term,
          evalRegularTerm_var, InfFormula.satisfies_disj, InfFormula.satisfies_atom,
          InfFormula.satisfies_neg]
        exact em _
      · rcases List.mem_cons.mp hR2 with rfl | hnil
        · intro hbody
          rw [tauBody_cons_satisfies_iff, tauBodyElem_negAtom_satisfies_iff] at hbody
          rcases hbody.1 with ⟨vs, hvs, hnot⟩
          simp only [evalRegularArgs_cons, evalRegularArgs_nil, evalRegularArg_term,
            evalRegularTerm_num, Option.some.injEq] at hvs
          subst hvs
          exact hnot (Or.inr rfl)
        · cases hnil
  have hstable : IsStableModel evenFooProgram S := by
    refine ⟨hSsub, hSsat, fun X hXS hXred => ?_⟩
    have hSrules := (tauProgram_satisfies_iff evenFooProgram S).mp hSsat
    have hXrules := (tauProgram_reduct_satisfies_iff hSsat).mp hXred
    refine Set.Subset.antisymm hXS fun a haS => ?_
    rcases haS with ⟨hpred, k, hk1, hk2, hargs⟩ | rfl
    · have h1 := hXrules (evenFooProgram.get ⟨0, by decide⟩) (List.get_mem _ _) (fun _ => .num k)
      have hS1 := hSrules (evenFooProgram.get ⟨0, by decide⟩) (List.get_mem _ _) (fun _ => .num k)
      rw [tauRule_reduct_satisfies_iff _ _ hS1] at h1
      have hev : evalRegularArgs (fun _ => PrecomputedTerm.num (Sym := EvenFooSym) k)
          [.term (.binOp .mul (.num 2) (.var ⟨0⟩))] = some [.num (2 * k)] := by
        simp
      have hbodyX : ((tauBody (fun _ => PrecomputedTerm.num (Sym := EvenFooSym) k)
          [.comp (.interval (.var ⟨0⟩) (.num (-10)) (.num 10))]).reduct S).Satisfies X := by
        rw [tauBody_reduct_satisfies_iff]
        refine ⟨?_, fun _ h _ _ => by simp at h⟩
        rw [tauBody_cons_satisfies_iff, tauBodyElem_comp_satisfies_iff]
        exact ⟨⟨k, -10, 10, rfl, rfl, rfl, hk1, hk2⟩, tauBody_nil_satisfies _ _⟩
      have hres := h1 [.num (2 * k)] hev hbodyX
      cases a with
      | mk p args =>
        dsimp at hpred hargs
        subst hpred; subst hargs
        exact hres
    · have heven0 : (⟨.even, [.num 0]⟩ : GroundAtom EvenFooSym) ∈ X := by
        have h1 := hXrules (evenFooProgram.get ⟨0, by decide⟩) (List.get_mem _ _) (fun _ => .num 0)
        have hS1 := hSrules (evenFooProgram.get ⟨0, by decide⟩) (List.get_mem _ _) (fun _ => .num 0)
        rw [tauRule_reduct_satisfies_iff _ _ hS1] at h1
        have hev : evalRegularArgs (fun _ => PrecomputedTerm.num (Sym := EvenFooSym) 0)
            [.term (.binOp .mul (.num 2) (.var ⟨0⟩))] = some [.num 0] := by
          simp
        have hbodyX : ((tauBody (fun _ => PrecomputedTerm.num (Sym := EvenFooSym) 0)
            [.comp (.interval (.var ⟨0⟩) (.num (-10)) (.num 10))]).reduct S).Satisfies X := by
          rw [tauBody_reduct_satisfies_iff]
          refine ⟨?_, fun _ h _ _ => by simp at h⟩
          rw [tauBody_cons_satisfies_iff, tauBodyElem_comp_satisfies_iff]
          exact ⟨⟨0, -10, 10, rfl, rfl, rfl, by omega, by omega⟩, tauBody_nil_satisfies _ _⟩
        exact h1 [.num 0] hev hbodyX
      have h2 := hXrules (evenFooProgram.get ⟨1, by decide⟩) (List.get_mem _ _) (fun _ => .num 0)
      have hS2 := hSrules (evenFooProgram.get ⟨1, by decide⟩) (List.get_mem _ _) (fun _ => .num 0)
      rw [tauRule_reduct_satisfies_iff _ _ hS2] at h2
      have hbodyX2 : ((tauBody (fun _ => PrecomputedTerm.num (Sym := EvenFooSym) 0)
          [.posAtom ⟨.even, [.term (.var ⟨0⟩)]⟩]).reduct S).Satisfies X := by
        rw [tauBody_reduct_satisfies_iff]
        refine ⟨?_, fun b hb vs hvs => ?_⟩
        · rw [tauBody_cons_satisfies_iff, tauBodyElem_posAtom_satisfies_iff]
          exact ⟨⟨[.num 0], by simp,
            Or.inl ⟨rfl, 0, by omega, by omega, rfl⟩⟩, tauBody_nil_satisfies _ _⟩
        · simp only [List.mem_singleton, BodyElem.posAtom.injEq] at hb
          subst hb
          simp only [evalRegularArgs_cons, evalRegularArgs_nil, evalRegularArg_term,
            evalRegularTerm_var, Option.some.injEq] at hvs
          subst hvs
          exact heven0
      exact h2 [.num 0] (by simp) (Or.inr rfl)
        hbodyX2
  exact ⟨S, evenFooProgram_isTight, hSsub, hstable, theorem1 evenFooProgram S hstable⟩

end Papers.arxiv_2305_15360
