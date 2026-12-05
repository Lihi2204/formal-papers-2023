module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.FreeConnexSplit
public import Papers.arxiv_2310_04118.RAMBoxCombinators

import Mathlib.Tactic.Linarith

/-!
# Pure-Inequality CQ Semantics and `CDoLin` Enumeration (`lem:ineq-part-in-cdolin`)

This module formalizes exact closed-form evaluation and `O(1)`-preprocessing / `O(1)`-delay
`URAM` enumeration for pure-inequality CQs (`CQ.HasOnlyIneq`, in particular `Qineq` from
`Split(Q)`), corresponding to Lemma `lem:ineq-part-in-cdolin` of Appendix B of `arXiv:2310.04118`:

- `CQ.eval_hasOnlyIneq`: exact evaluation formula
  `⌈Q⌉_db(ν) = if (∀ x ∈ free(Q), ν x ≤ min_{x ≤ c} db(c)) then ∏_y (min_{y ≤ d} db(d) : K) else 0`.
- `lem_ineq_part_in_cdolin`: `CQEvalInCDOLIN ops L Q` for every semiring `K` with
  `ops.allowNatCast = true` (in particular `URAMOps.standard K`).
- `lem_ineq_part_in_cdolin_bool`: `CQEvalInCDOLIN ops L Q` for `BoolSemiring` under any
  `URAMOps BoolSemiring` (even without `natCast`).
- `ineq_part_no_natCast_impossibility`: compiling impossibility witness over `K = ℕ` with
  `URAMOps.noNatCast ℕ` on `H() ← ∃ y. y ≤ c` via `uram_noNatCast_growth_bound`.
-/

namespace Papers.arxiv_2310_04118

public section

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]
  {Voc : Vocab arity C}

omit [DecidableEq R] [DecidableEq C] in
private theorem mem_foldr_vars' {l : List (CQAtom arity C)} {v : Var} :
    v ∈ l.foldr (fun a s => a.vars ∪ s) ∅ ↔ ∃ a ∈ l, v ∈ a.vars := by
  induction l with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- List of constant symbols constraining variable `x` in `Q`: all `c` with `x ≤ c ∈ Q.atoms`. -/
@[expose] public def CQ.ineqConstsOf (Q : CQ arity C Voc) (x : Var) : List (ConstSym C) :=
  Q.atoms.filterMap fun a => match a with | .le y c => if y = x then some c else none | _ => none

/-- Minimum of a nonempty list of `ℕ+` values (defaulting to `1` on `[]`). -/
@[expose] public def pnatListMin : List ℕ+ → ℕ+
  | [] => 1
  | [a] => a
  | a :: b :: rest => min a (pnatListMin (b :: rest))

public theorem le_pnatListMin_iff {l : List ℕ+} (hne : l ≠ []) (d : ℕ+) :
    d ≤ pnatListMin l ↔ ∀ a ∈ l, d ≤ a := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [pnatListMin]
    | cons b bs =>
      simp only [pnatListMin, le_min_iff, ih (List.cons_ne_nil b bs), List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩ x (rfl | hx)
        · exact h1
        · exact h2 x hx
      · intro h
        exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

/-- Tightest upper bound `min { db(c) | (x ≤ c) ∈ Q.atoms }` for variable `x`. -/
@[expose] public noncomputable def CQ.ineqVarMin (Q : CQ arity C Voc) (db : Database K Voc)
    (x : Var) : ℕ+ :=
  pnatListMin ((Q.ineqConstsOf x).map fun c =>
    if hc : c ∈ Voc.consts then db.constVal c hc else 1)

/-- Active bound variables of `Q` (distinct, in deterministic order). -/
@[expose] public def CQ.activeBoundVars (Q : CQ arity C Voc) : List Var :=
  (Q.boundVars.filter fun y => y ∈ Q.bodyVars).dedup

/-- Constant scalar weight `∏_{y ∈ activeBoundVars Q} (Q.ineqVarMin db y : K)` of a
pure-inequality CQ `Q` on `db`. -/
@[expose] public noncomputable def CQ.ineqWeight (Q : CQ arity C Voc) (db : Database K Voc) : K :=
  (Q.activeBoundVars.map fun y => ((Q.ineqVarMin db y).val : K)).prod

public theorem CQ.ineqVarMin_eq (Q : CQ arity C Voc) (db : Database K Voc) (x : Var) :
    Q.ineqVarMin db x = pnatListMin ((Q.ineqConstsOf x).map fun c =>
      if hc : c ∈ Voc.consts then db.constVal c hc else 1) := rfl
public theorem CQ.ineqWeight_eq (Q : CQ arity C Voc) (db : Database K Voc) :
    Q.ineqWeight db = (Q.activeBoundVars.map fun y => ((Q.ineqVarMin db y).val : K)).prod := rfl

/-- Exact closed-form evaluation of any pure-inequality CQ `Q` on `db`. -/
public theorem CQ.eval_hasOnlyIneq (Q : CQ arity C Voc) (honly : Q.HasOnlyIneq)
    (db : Database K Voc) (ν : Var → ℕ+) :
    Q.bodyFormula.eval db ν =
      if ∀ x ∈ Q.freeVars, ν x ≤ Q.ineqVarMin db x then Q.ineqWeight db else 0 := by
  classical
  have hconsts_ne : ∀ x ∈ Q.bodyVars, Q.ineqConstsOf x ≠ [] := by
    intro x hx
    rcases mem_foldr_vars'.mp hx with ⟨a, ha, hxa⟩
    cases a with
    | rel _ _ =>
      have := honly _ ha; simp [CQAtom.isRel_eq] at this
    | le y c =>
      have hxy : x = y := Finset.mem_singleton.mp hxa
      subst hxy
      intro hnil
      have hmem : c ∈ Q.ineqConstsOf x := List.mem_filterMap.mpr ⟨.le x c, ha, by simp⟩
      rw [hnil] at hmem; cases hmem
  have hle_min_iff : ∀ x ∈ Q.bodyVars, ∀ d : ℕ+,
      d ≤ Q.ineqVarMin db x ↔
        ∀ c (hc : c ∈ Voc.consts), CQAtom.le x c ∈ Q.atoms → d ≤ db.constVal c hc := by
    intro x hx d
    have hne : ((Q.ineqConstsOf x).map fun c =>
        if hc : c ∈ Voc.consts then db.constVal c hc else 1) ≠ [] := by
      simp [hconsts_ne x hx]
    rw [CQ.ineqVarMin, le_pnatListMin_iff hne]
    constructor
    · intro h c hc hmem
      have hc_in : c ∈ Q.ineqConstsOf x := List.mem_filterMap.mpr ⟨.le x c, hmem, by simp⟩
      have := h _ (List.mem_map.mpr ⟨c, hc_in, rfl⟩)
      simpa [hc] using this
    · intro h a ha
      rcases List.mem_map.mp ha with ⟨c, hc_in, rfl⟩
      rcases List.mem_filterMap.mp hc_in with ⟨at_, hat, hsome⟩
      cases at_ with
      | rel _ _ => simp at hsome
      | le y c' =>
        by_cases hyx : y = x
        · subst hyx
          have hceq : c' = c := by simpa using hsome
          subst hceq
          have hc : c' ∈ Voc.consts := Q.atoms_overVoc _ hat
          simpa [hc] using h c' hc hat
        · simp [hyx] at hsome
  have hatoms : ∀ μ : Var → ℕ+,
      (CQ.atomsFormula Q.atoms).eval db μ =
        if ∀ x ∈ Q.bodyVars, μ x ≤ Q.ineqVarMin db x then 1 else 0 := by
    intro μ
    rw [CQ.eval_atomsFormula_eq_prod db Q.atoms_nonempty]
    split_ifs with hall
    · refine List.prod_eq_one fun k hk => ?_
      rcases List.mem_map.mp hk with ⟨a, ha, rfl⟩
      cases a with
      | rel _ _ => have := honly _ ha; simp [CQAtom.isRel_eq] at this
      | le x c =>
        have hc : c ∈ Voc.consts := Q.atoms_overVoc _ ha
        have hx : x ∈ Q.bodyVars :=
          mem_foldr_vars'.mpr ⟨.le x c, ha, Finset.mem_singleton_self x⟩
        have hle := (hle_min_iff x hx (μ x)).mp (hall x hx) c hc ha
        simp [CQAtom.eval_eq, hc, hle]
    · push Not at hall
      rcases hall with ⟨x, hx, hgt⟩
      have hnot_all : ¬ ∀ c (hc : c ∈ Voc.consts), CQAtom.le x c ∈ Q.atoms →
          μ x ≤ db.constVal c hc := fun h => not_le_of_gt hgt ((hle_min_iff x hx (μ x)).mpr h)
      push Not at hnot_all
      rcases hnot_all with ⟨c, hc, hmem, hgt_c⟩
      refine List.prod_eq_zero (List.mem_map.mpr ⟨.le x c, hmem, ?_⟩)
      simp only [CQAtom.eval_eq, hc, ↓reduceDIte]
      have hnot : ¬ (μ x ≤ db.constVal c hc) := not_le_of_gt hgt_c
      simp only [hnot, ↓reduceIte]
  have hmin_le_max : ∀ y ∈ Q.bodyVars, (Q.ineqVarMin db y).val ≤ (db.maxVal : ℕ) := by
    intro y hy
    rcases List.exists_mem_of_ne_nil _ (hconsts_ne y hy) with ⟨c, hc_in⟩
    rcases List.mem_filterMap.mp hc_in with ⟨at_, hat, hsome⟩
    cases at_ with
    | rel _ _ => simp at hsome
    | le z c' =>
      by_cases hzy : z = y
      · subst hzy
        have hceq : c' = c := by simpa using hsome
        subst hceq
        have hc : c' ∈ Voc.consts := Q.atoms_overVoc _ hat
        exact le_trans ((hle_min_iff z hy _).mp le_rfl c' hc hat) (db.constVal_le_maxVal c' hc)
      · simp [hzy] at hsome
  have hpeel : ∀ (l : List Var), l.Nodup → (∀ y ∈ l, y ∈ Q.bodyVars) → ∀ μ,
      (FOFormula.exList l (CQ.atomsFormula Q.atoms)).eval db μ =
        if ∀ x ∈ Q.bodyVars \ l.toFinset, μ x ≤ Q.ineqVarMin db x then
          (l.map fun y => ((Q.ineqVarMin db y).val : K)).prod
        else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ _ μ
      simpa using hatoms μ
    | cons y rest ih =>
      intro hnd hsub μ
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      have hy_body : y ∈ Q.bodyVars := hsub y List.mem_cons_self
      have hrest_sub : ∀ z ∈ rest, z ∈ Q.bodyVars :=
        fun z hz => hsub z (List.mem_cons_of_mem y hz)
      have hy_fv : y ∈ (FOFormula.exList rest (CQ.atomsFormula Q.atoms)).freeVars := by
        rw [FOFormula.exList_freeVars, CQ.atomsFormula_freeVars Q.atoms_nonempty]
        exact Finset.mem_sdiff.mpr ⟨hy_body, by simpa [List.mem_toFinset] using hnot⟩
      have hsafe := FOFormula.exList_isSafe (ys := rest) (CQ.atomsFormula_isConj Q.atoms).isSafe
      simp only [FOFormula.exList_cons]
      rw [FOFormula.eval_ex_eq_sum db hsafe hy_fv]
      have hsum_eq : (∑ d : Fin db.maxVal,
          (FOFormula.exList rest (CQ.atomsFormula Q.atoms)).eval db
            (Function.update μ y ⟨d.val + 1, Nat.succ_pos _⟩)) =
          ∑ d : Fin db.maxVal,
            if ∀ x ∈ Q.bodyVars \ rest.toFinset,
              Function.update μ y (Nat.succPNat d.val) x ≤ Q.ineqVarMin db x then
              (rest.map fun z => ((Q.ineqVarMin db z).val : K)).prod
            else 0 :=
        Finset.sum_congr rfl fun d _ => ih hnd' hrest_sub (Function.update μ y (Nat.succPNat d.val))
      rw [hsum_eq]
      split_ifs with hcond
      · rw [List.map_cons, List.prod_cons]
        have hterm : ∀ d : Fin db.maxVal,
            (if ∀ x ∈ Q.bodyVars \ rest.toFinset,
                Function.update μ y (Nat.succPNat d.val) x ≤ Q.ineqVarMin db x then
              (rest.map fun z => ((Q.ineqVarMin db z).val : K)).prod
            else 0) =
            if d.val + 1 ≤ (Q.ineqVarMin db y).val then
              (rest.map fun z => ((Q.ineqVarMin db z).val : K)).prod
            else 0 := by
          intro d
          by_cases hd : d.val + 1 ≤ (Q.ineqVarMin db y).val
          · simp only [hd, ↓reduceIte]
            split_ifs with hall'
            · rfl
            · exfalso; apply hall'
              intro x hx
              by_cases hxy : x = y
              · subst hxy; rw [Function.update_self]; exact hd
              · rw [Function.update_of_ne hxy]
                refine hcond x (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, ?_⟩)
                simp only [List.toFinset_cons, Finset.mem_insert, not_or]
                exact ⟨hxy, (Finset.mem_sdiff.mp hx).2⟩
          · simp only [hd, ↓reduceIte]
            split_ifs with hall'
            · exfalso
              have h1 := hall' y (Finset.mem_sdiff.mpr
                ⟨hy_body, by simpa [List.mem_toFinset] using hnot⟩)
              simp only [Function.update_self] at h1
              exact hd h1
            · rfl
        simp_rw [hterm]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : (Finset.univ.filter fun d : Fin db.maxVal =>
            d.val + 1 ≤ (Q.ineqVarMin db y).val).card = (Q.ineqVarMin db y).val := by
          have hle := hmin_le_max y hy_body
          let f : Fin (Q.ineqVarMin db y).val → Fin db.maxVal :=
            fun k => ⟨k.val, lt_of_lt_of_le k.isLt hle⟩
          have heq : (Finset.univ.filter fun d : Fin db.maxVal =>
              d.val + 1 ≤ (Q.ineqVarMin db y).val) = Finset.univ.image f := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro h; exact ⟨⟨d.val, by omega⟩, rfl⟩
            · rintro ⟨k, rfl⟩; dsimp [f]; omega
          have hinj : Function.Injective f := fun a b h =>
            Fin.ext (by simpa [f] using congrArg (fun x : Fin db.maxVal => x.val) h)
          rw [heq, Finset.card_image_of_injective Finset.univ hinj,
            Finset.card_univ, Fintype.card_fin]
        rw [hcard]
      · refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs with hall'
        · exfalso; apply hcond
          intro x hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxb, hxnot⟩
          simp only [List.toFinset_cons, Finset.mem_insert, not_or] at hxnot
          have h1 := hall' x (Finset.mem_sdiff.mpr ⟨hxb, hxnot.2⟩)
          rwa [Function.update_of_ne hxnot.1] at h1
        · rfl
  have hact_eq : (Q.boundVars.filter fun y => y ∈ (CQ.atomsFormula Q.atoms).freeVars).toFinset =
      Q.activeBoundVars.toFinset := by
    rw [CQ.atomsFormula_freeVars Q.atoms_nonempty]
    ext y
    simp only [CQ.activeBoundVars, CQ.bodyVars_eq, List.toFinset_dedup, List.mem_toFinset,
      List.mem_filter]
    exact Iff.rfl
  have hfree_eq : Q.bodyVars \ Q.activeBoundVars.toFinset = Q.freeVars := by
    rw [CQ.freeVars_eq, Q.headVars_eq_free]
    ext v
    simp only [CQ.activeBoundVars, CQ.bodyVars_eq, List.toFinset_dedup, Finset.mem_sdiff,
      List.mem_toFinset, List.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ⟨h3, decide_eq_true h1⟩⟩,
      fun ⟨h1, h2⟩ => ⟨h1, fun ⟨h3, _⟩ => h2 h3⟩⟩
  rw [CQ.bodyFormula_eq,
      FOFormula.eval_exList_filter_freeVars db Q.boundVars _ ν,
      FOFormula.eval_exList_congr_toFinset db (CQ.atomsFormula_isConj Q.atoms).isSafe hact_eq ν,
      hpeel Q.activeBoundVars (List.nodup_dedup _) (fun y hy => by
        rw [CQ.activeBoundVars, List.mem_dedup, List.mem_filter] at hy
        exact of_decide_eq_true hy.2)
        ν,
      hfree_eq]
  rfl

/-! ## `URAM` Preprocessing for `CQ.ineqVarMin` and `CQ.ineqWeight` -/

/-- `URAM` program computing `min_{c ∈ cs} db(c)` into register `dst`, using scratch `s0, s1`,
reading constant values from bank `1` at `L.consts.idxOf c`. Writes ZERO memory. -/
@[expose] public def computeConstMinProg (L : VocLayout Voc) (dst s0 s1 : ℕ) :
    List (ConstSym C) → URAMStmt
  | [] => .instr (.nConst dst 1)
  | [c] =>
    URAMStmt.seqList [
      .instr (.nConst s0 (L.consts.idxOf c)),
      .instr (.nLoad dst 1 s0)
    ]
  | c :: rest =>
    URAMStmt.seqList [
      computeConstMinProg L dst s0 s1 rest,
      .instr (.nConst s0 (L.consts.idxOf c)),
      .instr (.nLoad s1 1 s0),
      .instr (.nBin .le s0 s1 dst),
      .ifnz s0 (.instr (.nCopy dst s1)) .skip
    ]

public theorem computeConstMinProg_valid (ops : URAMOps K) (L : VocLayout Voc)
    (dst s0 s1 : ℕ) (cs : List (ConstSym C)) :
    (computeConstMinProg L dst s0 s1 cs).Valid ops := by
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    cases rest with
    | nil => exact ⟨trivial, trivial⟩
    | cons _ _ => exact ⟨ih, trivial, trivial, trivial, trivial, trivial⟩

public theorem computeConstMinProg_exec (ops : URAMOps K) (L : VocLayout Voc)
    {dst s0 s1 : ℕ} (hds0 : dst ≠ s0) (hds1 : dst ≠ s1) (hs01 : s0 ≠ s1)
    {db : Database K Voc} {σ : URAMState K}
    (hconsts : ∀ ci : Fin L.consts.length,
      σ.nMem 1 ci.val = (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val)
    (cs : List (ConstSym C)) (hcs : ∀ c ∈ cs, c ∈ Voc.consts) :
    ∃ σ' t,
      URAMExec ops (computeConstMinProg L dst s0 s1 cs) σ σ' t ∧
      t ≤ 6 * cs.length + 2 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧ σ'.kReg = σ.kReg ∧
      σ'.nReg dst = (pnatListMin (cs.map fun c =>
        if hc : c ∈ Voc.consts then db.constVal c hc else 1)).val ∧
      ∀ r, r ≠ dst → r ≠ s0 → r ≠ s1 → σ'.nReg r = σ.nReg r := by
  classical
  have hload_const : ∀ (c : ConstSym C) (hc : c ∈ Voc.consts),
      σ.nMem 1 (L.consts.idxOf c) = (db.constVal c hc).val := by
    intro c hc
    have hmem : c ∈ L.consts := (L.consts_mem c).mpr hc
    have hlt : L.consts.idxOf c < L.consts.length := List.idxOf_lt_length_iff.mpr hmem
    have hget : L.consts[L.consts.idxOf c]'hlt = c := List.getElem_idxOf hlt
    have h1 := hconsts ⟨L.consts.idxOf c, hlt⟩
    simpa [hget] using h1
  induction cs with
  | nil =>
    let σ' := (URAMInstr.nConst dst 1).step ops σ
    refine ⟨σ', 1, .instr _ _, by omega, rfl, rfl, rfl,
      by simp [σ', URAMInstr.step_eq, URAMState.setNReg_eq, pnatListMin],
      fun r h1 _ _ => by simp [σ', URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne h1]⟩
  | cons c rest ih =>
    cases rest with
    | nil =>
      have hc : c ∈ Voc.consts := hcs c List.mem_cons_self
      let σ₁ := (URAMInstr.nConst s0 (L.consts.idxOf c)).step ops σ
      let σ₂ := (URAMInstr.nLoad dst 1 s0).step ops σ₁
      refine ⟨σ₂, 2, .seq (.instr _ _) (.instr _ _), by simp, rfl, rfl, rfl, ?_, ?_⟩
      · simp [σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hload_const c hc, pnatListMin, hc]
      · intro r h1 h2 _
        simp [σ₂, σ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne h1,
          Function.update_of_ne h2]
    | cons c₂ rs =>
      rcases ih (fun x hx => hcs x (List.mem_cons_of_mem c hx)) with
        ⟨σ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hdst₁, hfr₁⟩
      have hc : c ∈ Voc.consts := hcs c List.mem_cons_self
      let σ₂ := (URAMInstr.nConst s0 (L.consts.idxOf c)).step ops σ₁
      let σ₃ := (URAMInstr.nLoad s1 1 s0).step ops σ₂
      let σ₄ := (URAMInstr.nBin .le s0 s1 dst).step ops σ₃
      have hdst₄ : σ₄.nReg dst = σ₁.nReg dst := by
        simp [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hds0,
          Function.update_of_ne hds1]
      have hs1₄ : σ₄.nReg s1 = (db.constVal c hc).val := by
        simp [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hs01.symm,
          hnm₁, hload_const c hc]
      have hs0₄ : σ₄.nReg s0 =
          if (db.constVal c hc).val ≤ σ₁.nReg dst then 1 else 0 := by
        have h3_s1 : σ₃.nReg s1 = (db.constVal c hc).val := by
          simp [σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, hnm₁, hload_const c hc]
        have h3_dst : σ₃.nReg dst = σ₁.nReg dst := by
          simp [σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hds0,
            Function.update_of_ne hds1]
        simp [σ₄, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq, h3_s1, h3_dst]
      have hfr₄ : ∀ r, r ≠ dst → r ≠ s0 → r ≠ s1 → σ₄.nReg r = σ.nReg r := fun r h1 h2 h3 => by
        simp [σ₄, σ₃, σ₂, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne h2,
          Function.update_of_ne h3, hfr₁ r h1 h2 h3]
      by_cases hle : (db.constVal c hc).val ≤ σ₁.nReg dst
      · have hs0_ne : σ₄.nReg s0 ≠ 0 := by simp [hs0₄, hle]
        let σ₅ := (URAMInstr.nCopy dst s1).step ops σ₄
        refine ⟨σ₅, t₁ + (1 + (1 + (1 + (1 + 1)))),
          .seq hex₁ (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.ifnz_true hs0_ne (.instr _ _))))),
          by simp only [List.length_cons] at ht₁ ⊢; omega, hnm₁, hkm₁, hkr₁, ?_, ?_⟩
        · simp only [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self, hs1₄]
          rw [hdst₁] at hle
          have hle' : db.constVal c hc ≤ pnatListMin ((c₂ :: rs).map fun c' =>
              if hc' : c' ∈ Voc.consts then db.constVal c' hc' else 1) := hle
          have hstep : pnatListMin ((c :: c₂ :: rs).map fun c' =>
              if hc' : c' ∈ Voc.consts then db.constVal c' hc' else 1) =
              min (db.constVal c hc) (pnatListMin ((c₂ :: rs).map fun c' =>
                if hc' : c' ∈ Voc.consts then db.constVal c' hc' else 1)) := by
            simp only [List.map_cons, pnatListMin, hc, ↓reduceDIte]
          rw [hstep, min_eq_left hle']
        · intro r h1 h2 h3
          simp [σ₅, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne h1,
            hfr₄ r h1 h2 h3]
      · have hs0_0 : σ₄.nReg s0 = 0 := by simp [hs0₄, hle]
        refine ⟨σ₄, t₁ + (1 + (1 + (1 + (0 + 1)))),
          .seq hex₁ (.seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _)
            (.ifnz_false hs0_0 (.skip _))))),
          by simp only [List.length_cons] at ht₁ ⊢; omega, hnm₁, hkm₁, hkr₁, ?_, hfr₄⟩
        rw [hdst₄, hdst₁]
        rw [hdst₁] at hle
        have hle' : pnatListMin ((c₂ :: rs).map fun c' =>
            if hc' : c' ∈ Voc.consts then db.constVal c' hc' else 1) ≤ db.constVal c hc :=
          le_of_not_ge hle
        have hstep : pnatListMin ((c :: c₂ :: rs).map fun c' =>
            if hc' : c' ∈ Voc.consts then db.constVal c' hc' else 1) =
            min (db.constVal c hc) (pnatListMin ((c₂ :: rs).map fun c' =>
              if hc' : c' ∈ Voc.consts then db.constVal c' hc' else 1)) := by
          simp only [List.map_cons, pnatListMin, hc, ↓reduceDIte]
        rw [hstep, min_eq_right hle']

/-- `URAM` program computing `Q.ineqWeight db` into `kReg kDst`, using `nReg s0, s1, s2` and
`kReg kTmp`, writing ZERO memory. When `useNatCast = false` (used for `BoolSemiring`), sets
`kReg kDst := 1` without invoking `kNatCast`. -/
@[expose] public def computeIneqWeightProg (L : VocLayout Voc) (Q : CQ arity C Voc)
    (useNatCast : Bool) (kDst kTmp s0 s1 s2 : ℕ) : URAMStmt :=
  if useNatCast then
    .seq (.instr (.kOne kDst))
      (URAMStmt.seqList (Q.activeBoundVars.map fun y =>
        URAMStmt.seqList [
          computeConstMinProg L s0 s1 s2 (Q.ineqConstsOf y),
          .instr (.kNatCast kTmp s0),
          .instr (.kMul kDst kDst kTmp)
        ]))
  else
    .instr (.kOne kDst)

public theorem computeIneqWeightProg_valid (ops : URAMOps K) (L : VocLayout Voc)
    (Q : CQ arity C Voc) (useNatCast : Bool) (hnc : useNatCast = true → ops.allowNatCast = true)
    (kDst kTmp s0 s1 s2 : ℕ) :
    (computeIneqWeightProg L Q useNatCast kDst kTmp s0 s1 s2).Valid ops := by
  unfold computeIneqWeightProg
  split_ifs with h
  · refine ⟨trivial, URAMStmt.seqList_valid ops fun s hs => ?_⟩
    rcases List.mem_map.mp hs with ⟨y, _, rfl⟩
    exact ⟨computeConstMinProg_valid ops L _ _ _ _, hnc h, trivial⟩
  · trivial

public theorem computeIneqWeightProg_exec (ops : URAMOps K) (hnc : ops.allowNatCast = true)
    (L : VocLayout Voc) (Q : CQ arity C Voc) (kDst kTmp s0 s1 s2 : ℕ)
    (hkne : kDst ≠ kTmp) (hs01 : s0 ≠ s1) (hs02 : s0 ≠ s2) (hs12 : s1 ≠ s2)
    {db : Database K Voc} {σ : URAMState K}
    (hconsts : ∀ ci : Fin L.consts.length,
      σ.nMem 1 ci.val = (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) :
    ∃ σ' t,
      URAMExec ops (computeIneqWeightProg L Q true kDst kTmp s0 s1 s2) σ σ' t ∧
      t ≤ Q.activeBoundVars.length * (6 * Q.atoms.length + 5) + 2 ∧
      σ'.nMem = σ.nMem ∧ σ'.kMem = σ.kMem ∧
      σ'.kReg kDst = Q.ineqWeight db := by
  have _ := hnc
  have hcs_over : ∀ y (c : ConstSym C), c ∈ Q.ineqConstsOf y → c ∈ Voc.consts := by
    intro y c hc
    rcases List.mem_filterMap.mp hc with ⟨a, ha, hsome⟩
    cases a with
    | rel _ _ => simp at hsome
    | le z c' =>
      by_cases hzy : z = y
      · subst hzy
        have : c' = c := by simpa using hsome
        subst this; exact Q.atoms_overVoc _ ha
      · simp [hzy] at hsome
  have hcs_len : ∀ y, (Q.ineqConstsOf y).length ≤ Q.atoms.length :=
    fun y => List.length_filterMap_le _ _
  have hloop : ∀ (ys : List Var) (τ : URAMState K) (acc : K),
      τ.nMem = σ.nMem → τ.kMem = σ.kMem → τ.kReg kDst = acc →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (ys.map fun y =>
          URAMStmt.seqList [
            computeConstMinProg L s0 s1 s2 (Q.ineqConstsOf y),
            .instr (.kNatCast kTmp s0),
            .instr (.kMul kDst kDst kTmp)
          ])) τ τ' t ∧
        t ≤ ys.length * (6 * Q.atoms.length + 5) ∧
        τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem ∧
        τ'.kReg kDst = acc * (ys.map fun y => ((Q.ineqVarMin db y).val : K)).prod := by
    intro ys
    induction ys with
    | nil =>
      intro τ acc hnm hkm hacc
      exact ⟨τ, 0, .skip τ, by simp, hnm, hkm, by simp [hacc]⟩
    | cons y rest ih =>
      intro τ acc hnm hkm hacc
      have hconsts_τ : ∀ ci : Fin L.consts.length,
          τ.nMem 1 ci.val =
            (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val := by
        rw [hnm]; exact hconsts
      rcases computeConstMinProg_exec ops L hs01 hs02 hs12 hconsts_τ
          (Q.ineqConstsOf y) (hcs_over y) with
        ⟨τ₁, t₁, hex₁, ht₁, hnm₁, hkm₁, hkr₁, hs0₁, _⟩
      let τ₂ := (URAMInstr.kNatCast kTmp s0).step ops τ₁
      let τ₃ := (URAMInstr.kMul kDst kDst kTmp).step ops τ₂
      have hex_one : URAMExec ops (URAMStmt.seqList [
          computeConstMinProg L s0 s1 s2 (Q.ineqConstsOf y),
          .instr (.kNatCast kTmp s0),
          .instr (.kMul kDst kDst kTmp)
        ]) τ τ₃ (t₁ + (1 + 1)) :=
        .seq hex₁ (.seq (.instr _ _) (.instr _ _))
      have hdst₃ : τ₃.kReg kDst = acc * ((Q.ineqVarMin db y).val : K) := by
        simp [τ₃, τ₂, URAMInstr.step_eq, URAMState.setKReg_eq, hkr₁, hacc,
          Function.update_of_ne hkne, hs0₁, CQ.ineqVarMin]
      have hlen_y := hcs_len y
      cases rest with
      | nil =>
        refine ⟨τ₃, t₁ + (1 + 1), hex_one, by simp only [List.length_singleton, one_mul]; omega,
          hnm₁.trans hnm, hkm₁.trans hkm, ?_⟩
        simpa [mul_one] using hdst₃
      | cons y₂ rs =>
        rcases ih τ₃ (acc * ((Q.ineqVarMin db y).val : K))
            (hnm₁.trans hnm) (hkm₁.trans hkm) hdst₃ with
          ⟨τ', t₂, hex₂, ht₂, hnm', hkm', hdst'⟩
        refine ⟨τ', (t₁ + (1 + 1)) + t₂, ?_, ?_, hnm', hkm', ?_⟩
        · change URAMExec ops (.seq (URAMStmt.seqList _) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex_one hex₂
        · simp only [List.length_cons] at ht₂ ⊢; nlinarith
        · rw [hdst', mul_assoc]; rfl
  let σ₁ := (URAMInstr.kOne kDst).step ops σ
  rcases hloop Q.activeBoundVars σ₁ 1 rfl rfl (by simp [σ₁, URAMInstr.step_eq,
    URAMState.setKReg_eq]) with
    ⟨σ', t', hex', ht', hnm', hkm', hdst'⟩
  refine ⟨σ', 1 + t', ?_, by omega, hnm', hkm', by simpa [CQ.ineqWeight] using hdst'⟩
  simp only [computeIneqWeightProg, ↓reduceIte]
  exact .seq (.instr _ _) hex'

public theorem CQ.ineqWeight_bool (Q : CQ arity C Voc) (db : Database BoolSemiring Voc) :
    Q.ineqWeight db = 1 := by
  unfold CQ.ineqWeight
  refine List.prod_eq_one fun k hk => ?_
  rcases List.mem_map.mp hk with ⟨y, _, rfl⟩
  have hpos : 0 < (Q.ineqVarMin db y).val := (Q.ineqVarMin db y).pos
  cases hn : (Q.ineqVarMin db y).val with
  | zero => omega
  | succ m =>
    have hcast : ∀ n : ℕ, ((n + 1 : ℕ) : BoolSemiring) = 1 := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, ih]; rfl
    exact hcast m

/-- Trivial 1-element inner iterator (`a₁ = 0`) for `ProdBoxLayout 0 p outAr`. -/
@[expose] public def unitEnumNext : URAMStmt :=
  .ifnz 0 (.instr (.nConst 1 1))
    (URAMStmt.seqList [.instr (.nConst 0 1), .instr (.nConst 1 0), .instr (.kOne 0)])

public theorem unitEnumNext_valid (ops : URAMOps K) : unitEnumNext.Valid ops :=
  ⟨trivial, trivial, trivial, trivial⟩

public theorem unitEnumTrace (ops : URAMOps K) {τ : URAMState K} (h0 : τ.nReg 0 = 0) :
    EnumTrace ops unitEnumNext 1 Fin.elim0 0 5 τ [(Fin.elim0, (1 : K))] := by
  let τ₁ := (URAMInstr.nConst 0 1).step ops τ
  let τ₂ := (URAMInstr.nConst 1 0).step ops τ₁
  let τ₃ := (URAMInstr.kOne 0).step ops τ₂
  have hex₁ : URAMExec ops unitEnumNext τ τ₃ ((1 + (1 + 1)) + 1) :=
    .ifnz_false h0 (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
  have hnot : τ₃.nReg 1 = 0 := by
    simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq]
  have h1 : τ₃.nReg 0 ≠ 0 := by
    simp [τ₃, τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, URAMState.setKReg_eq]
  have hstop : EnumTrace ops unitEnumNext 1 Fin.elim0 0 5 τ₃ [] :=
    .stop (.ifnz_true h1 (.instr _ _)) (by omega)
      (by simp [URAMInstr.step_eq, URAMState.setNReg_eq])
  have hemit := EnumTrace.emit hex₁ (by omega) hnot (fun j => j.elim0) hstop
  have hfn : (fun j : Fin 0 => (⟨τ₃.nReg (Fin.elim0 j), j.elim0⟩ : ℕ+)) = Fin.elim0 :=
    funext fun j => j.elim0
  have hkw : τ₃.kReg 0 = 1 := by simp [τ₃, URAMInstr.step_eq, URAMState.setKReg_eq]
  rw [hfn, hkw] at hemit
  exact hemit

private theorem lem_ineq_part_in_cdolin_aux (ops : URAMOps K) (L : VocLayout Voc)
    (Q : CQ arity C Voc) (honly : Q.HasOnlyIneq) (useNatCast : Bool)
    (hnc : useNatCast = true → ops.allowNatCast = true)
    (hbool : useNatCast = false → ∀ db : Database K Voc, Q.ineqWeight db = 1) :
    CQEvalInCDOLIN ops L Q := by
  classical
  let outAr := arity Q.head
  let fvs : List Var := ((List.finRange outAr).map Q.headVars).dedup
  let p := fvs.length
  have hfvs_mem : ∀ x, x ∈ fvs ↔ x ∈ Q.freeVars := by
    intro x
    simp only [fvs, List.mem_dedup, List.mem_map, List.mem_finRange, true_and, CQ.freeVars_eq,
      Finset.mem_image, Finset.mem_univ]
  let posOf : Fin outAr → Fin p := fun j =>
    ⟨fvs.idxOf (Q.headVars j),
      List.idxOf_lt_length_iff.mpr ((hfvs_mem _).mpr
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))⟩
  have hpos_spec : ∀ j : Fin outAr, fvs[posOf j] = Q.headVars j := fun j => List.getElem_idxOf _
  let B_box := 10 + L.rels.length
  let shiftB := B_box + 1
  let PL : ProdBoxLayout 0 p outAr := { mergePos := fun j => .inr (posOf j), B_box := B_box }
  let fillBounds : URAMStmt :=
    URAMStmt.seqList ((List.finRange p).map fun i =>
      URAMStmt.seqList [
        computeConstMinProg L 0 1 2 (Q.ineqConstsOf fvs[i]),
        .instr (.nConst 1 i.val),
        .instr (.nStore B_box 1 0)
      ])
  let fillWeight : URAMStmt :=
    URAMStmt.seqList [
      computeIneqWeightProg L Q useNatCast 0 1 0 1 2,
      .instr (.nConst 0 0),
      .instr (.kStore B_box 0 0)
    ]
  let preproc : URAMStmt :=
    URAMStmt.seqList [
      fillBounds,
      fillWeight,
      .instr (.nConst (0 + PL.shiftR) 0),
      PL.initProg unitEnumNext 1 Fin.elim0 0 shiftB
    ]
  let next : URAMStmt := PL.nextProg unitEnumNext 1 Fin.elim0 0 shiftB
  have hpre_valid : preproc.Valid ops := by
    refine ⟨URAMStmt.seqList_valid ops fun s hs => ?_,
      ⟨computeIneqWeightProg_valid ops L Q useNatCast hnc _ _ _ _ _, trivial, trivial⟩,
      trivial, PL.initProg_valid ops (unitEnumNext_valid ops) _ _ _ _⟩
    rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
    exact ⟨computeConstMinProg_valid ops L _ _ _ _, trivial, trivial⟩
  have hnext_valid : next.Valid ops := PL.nextProg_valid ops (unitEnumNext_valid ops) _ _ _ _
  let A : URAMEnumAlg ops outAr :=
    { preproc := preproc, next := next, preproc_valid := hpre_valid, next_valid := hnext_valid,
      doneReg := PL.doneReg, outRegs := PL.outReg, outKReg := PL.outKReg }
  let C_p := p * (6 * Q.atoms.length + 5) +
      Q.activeBoundVars.length * (6 * Q.atoms.length + 5) + p + 25
  let C_d := outAr + 10 * p + 20
  refine ⟨A, C_p, C_d, fun db σ_in henc => ?_⟩
  rcases henc with ⟨_, _, _, hconsts, _⟩
  have hcs_over : ∀ x (c : ConstSym C), c ∈ Q.ineqConstsOf x → c ∈ Voc.consts := by
    intro x c hc
    rcases List.mem_filterMap.mp hc with ⟨a, ha, hsome⟩
    cases a with
    | rel _ _ => simp at hsome
    | le z c' =>
      by_cases hzx : z = x
      · subst hzx; have : c' = c := by simpa using hsome
        subst this; exact Q.atoms_overVoc _ ha
      · simp [hzx] at hsome
  have hcs_len : ∀ x, (Q.ineqConstsOf x).length ≤ Q.atoms.length :=
    fun x => List.length_filterMap_le _ _
  let b : Fin p → ℕ+ := fun i => Q.ineqVarMin db fvs[i]
  have hfillB : ∀ (is : List (Fin p)), is.Nodup → ∀ (τ : URAMState K),
      (∀ ci : Fin L.consts.length,
        τ.nMem 1 ci.val =
          (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) →
      ∃ τ' t,
        URAMExec ops (URAMStmt.seqList (is.map fun i =>
          URAMStmt.seqList [
            computeConstMinProg L 0 1 2 (Q.ineqConstsOf fvs[i]),
            .instr (.nConst 1 i.val),
            .instr (.nStore B_box 1 0)
          ])) τ τ' t ∧
        t ≤ is.length * (6 * Q.atoms.length + 5) ∧
        (∀ ci : Fin L.consts.length,
          τ'.nMem 1 ci.val =
            (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val) ∧
        (∀ i ∈ is, τ'.nMem B_box i.val = (b i).val) ∧
        (∀ a, (∀ i ∈ is, a ≠ i.val) → τ'.nMem B_box a = τ.nMem B_box a) := by
    intro is
    induction is with
    | nil =>
      intro _ τ hct
      refine ⟨τ, 0, .skip τ, by simp, hct, ?_, fun _ _ => rfl⟩
      intro _ h; cases h
    | cons i rest ih =>
      intro hnd τ hct
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      rcases computeConstMinProg_exec ops L (dst := 0) (s0 := 1) (s1 := 2)
          (by omega) (by omega) (by omega) hct (Q.ineqConstsOf fvs[i]) (hcs_over fvs[i]) with
        ⟨τ₁, t₁, hex₁, ht₁, hnm₁, _, _, hdst₁, _⟩
      let τ₂ := (URAMInstr.nConst 1 i.val).step ops τ₁
      let τ₃ := (URAMInstr.nStore B_box 1 0).step ops τ₂
      have hex_one : URAMExec ops (URAMStmt.seqList [
          computeConstMinProg L 0 1 2 (Q.ineqConstsOf fvs[i]),
          .instr (.nConst 1 i.val),
          .instr (.nStore B_box 1 0)
        ]) τ τ₃ (t₁ + (1 + 1)) :=
        .seq hex₁ (.seq (.instr _ _) (.instr _ _))
      have hB_ne1 : B_box ≠ 1 := by omega
      have hct₃ : ∀ ci : Fin L.consts.length,
          τ₃.nMem 1 ci.val =
            (db.constVal L.consts[ci] ((L.consts_mem _).mp (List.getElem_mem _))).val := by
        intro ci
        simp [τ₃, τ₂, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          Function.update_of_ne hB_ne1.symm, hnm₁, hct ci]
      have hBi : τ₃.nMem B_box i.val = (b i).val := by
        simp [τ₃, τ₂, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq, hdst₁, b,
          CQ.ineqVarMin]
      have hBother : ∀ a, a ≠ i.val → τ₃.nMem B_box a = τ.nMem B_box a := fun a ha => by
        simp [τ₃, τ₂, URAMInstr.step_eq, URAMState.setNMem_eq, URAMState.setNReg_eq,
          Function.update_of_ne ha, hnm₁]
      have hlen_i := hcs_len fvs[i]
      cases rest with
      | nil =>
        refine ⟨τ₃, t₁ + (1 + 1), hex_one, by simp only [List.length_singleton, one_mul]; omega,
          hct₃, ?_, ?_⟩
        · intro j hj; simp only [List.mem_singleton] at hj; subst hj; exact hBi
        · intro a ha; exact hBother a (ha i List.mem_cons_self)
      | cons i₂ rs =>
        rcases ih hnd' τ₃ hct₃ with ⟨τ', t₂, hex₂, ht₂, hct', hmem', hfr'⟩
        refine ⟨τ', (t₁ + (1 + 1)) + t₂, ?_, ?_, hct', ?_, ?_⟩
        · change URAMExec ops (.seq (URAMStmt.seqList _) (URAMStmt.seqList _)) τ τ' _
          exact .seq hex_one hex₂
        · simp only [List.length_cons] at ht₂ ⊢; nlinarith
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hjr
          · rw [hfr' j.val (fun j' hj' h => hnot (Fin.ext h ▸ hj'))]; exact hBi
          · exact hmem' j hjr
        · intro a ha
          rw [hfr' a (fun j' hj' => ha j' (List.mem_cons_of_mem i hj'))]
          exact hBother a (ha i List.mem_cons_self)
  rcases hfillB (List.finRange p) (List.nodup_finRange p) σ_in hconsts with
    ⟨σ₁, t_b, hex_b, ht_b, hconsts₁, hb₁, _⟩
  rw [List.length_finRange] at ht_b
  have hfillW : ∃ σ₂ t_w,
      URAMExec ops fillWeight σ₁ σ₂ t_w ∧
      t_w ≤ Q.activeBoundVars.length * (6 * Q.atoms.length + 5) + 4 ∧
      (∀ i : Fin p, σ₂.nMem B_box i.val = (b i).val) ∧
      σ₂.kMem B_box 0 = Q.ineqWeight db := by
    cases useNatCast with
    | true =>
      rcases computeIneqWeightProg_exec ops (hnc rfl) L Q 0 1 0 1 2
          (by omega) (by omega) (by omega) (by omega) hconsts₁ with
        ⟨σ_w, t_w, hex_w, ht_w, hnm_w, _, hkw⟩
      let σ_w1 := (URAMInstr.nConst 0 0).step ops σ_w
      let σ_w2 := (URAMInstr.kStore B_box 0 0).step ops σ_w1
      refine ⟨σ_w2, t_w + (1 + 1), .seq hex_w (.seq (.instr _ _) (.instr _ _)), by omega,
        fun i => by
          change σ_w.nMem B_box i.val = (b i).val; rw [hnm_w]; exact hb₁ i (List.mem_finRange i),
        by simp [σ_w2, σ_w1, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setNReg_eq, hkw]⟩
    | false =>
      let σ_w := (URAMInstr.kOne 0).step ops σ₁
      let σ_w1 := (URAMInstr.nConst 0 0).step ops σ_w
      let σ_w2 := (URAMInstr.kStore B_box 0 0).step ops σ_w1
      refine ⟨σ_w2, 1 + (1 + 1), ?_, by omega,
        fun i => by change σ₁.nMem B_box i.val = (b i).val; exact hb₁ i (List.mem_finRange i),
        by simp [σ_w2, σ_w1, σ_w, URAMInstr.step_eq, URAMState.setKMem_eq, URAMState.setKReg_eq,
          URAMState.setNReg_eq, hbool rfl db]⟩
      simp only [fillWeight, computeIneqWeightProg, Bool.false_eq_true, ↓reduceIte]
      exact .seq (.instr _ _) (.seq (.instr _ _) (.instr _ _))
  rcases hfillW with ⟨σ₂, t_w, hex_w, ht_w, hb₂, hw₂⟩
  let σ₃ := (URAMInstr.nConst (0 + PL.shiftR) 0).step ops σ₂
  let τ₀ : URAMState K :=
    { nReg := fun r => σ₃.nReg (r + PL.shiftR)
      kReg := fun r => σ₃.kReg (r + PL.shiftR)
      nMem := fun bk a => σ₃.nMem (bk + shiftB) a
      kMem := fun bk a => σ₃.kMem (bk + shiftB) a }
  have hσ₃_eq : σ₃ = σ₂.spliceShift PL.shiftR shiftB τ₀ := by
    ext r
    · simp only [URAMState.spliceShift_eq, τ₀, σ₃, URAMInstr.step_eq, URAMState.setNReg_eq]
      split_ifs with hr
      · rw [Function.update_of_ne (by omega)]
      · congr 1; omega
    · simp only [URAMState.spliceShift_eq, τ₀, σ₃, URAMInstr.step_eq, URAMState.setNReg_eq]
      split_ifs with hr
      · rfl
      · congr 1; omega
    · simp only [URAMState.spliceShift_eq, τ₀, σ₃, URAMInstr.step_eq, URAMState.setNReg_eq]
      split_ifs with hb
      · rfl
      · congr 1; omega
    · simp only [URAMState.spliceShift_eq, τ₀, σ₃, URAMInstr.step_eq, URAMState.setNReg_eq]
      split_ifs with hb
      · rfl
      · congr 1; omega
  have hτ₀_0 : τ₀.nReg 0 = 0 := by simp [τ₀, σ₃, URAMInstr.step_eq, URAMState.setNReg_eq]
  have hB_lt : PL.B_box < shiftB := by simp [PL, shiftB]
  rcases PL.prodBox_spec ops hB_lt (unitEnumTrace ops hτ₀_0) hb₂ hw₂ with
    ⟨σ_init, t_init, hex_init, ht_init, htr⟩
  let outs : List ((Fin outAr → ℕ+) × K) :=
    if Q.ineqWeight db = 0 then []
    else [(Fin.elim0, (1 : K))].flatMap fun p₁ =>
      (boxList b).map fun t₂ => (PL.mergeTuple p₁.1 t₂, p₁.2 * Q.ineqWeight db)
  refine ⟨σ_init, t_b + (t_w + (1 + t_init)), outs,
    .seq hex_b (.seq hex_w (.seq (.instr _ _) (by rw [show URAMInstr.step ops
      (URAMInstr.nConst (0 + PL.shiftR) 0) σ₂ = σ₃ from rfl, hσ₃_eq]; exact hex_init))),
    ?_, ?_, ?_, ?_⟩
  · have hcp : t_b + (t_w + (1 + t_init)) ≤ C_p := by unfold C_p; omega
    exact le_trans hcp (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · exact htr.mono (by
      have hcd : 5 + outAr + 0 + 10 * p + 12 ≤ C_d := by unfold C_d; omega
      exact le_trans hcd (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  · dsimp only [outs]
    split_ifs with hw0
    · exact List.nodup_nil
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine List.Nodup.map (fun t₁ t₂ heq => ?_) (boxList_nodup b)
      have h1 := congrArg Prod.fst heq
      funext i
      have hi_mem : fvs[i] ∈ Q.freeVars := (hfvs_mem _).mp (List.getElem_mem i.isLt)
      rcases Finset.mem_image.mp hi_mem with ⟨j, _, hj⟩
      have hpos_j : posOf j = i := by
        apply Fin.ext
        have hget : fvs[posOf j] = fvs[i] := by rw [hpos_spec j, hj]
        exact (List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp hget
      have := congrFun h1 j
      simpa [ProdBoxLayout.mergeTuple_apply, PL, hpos_j] using this
  · rintro ⟨d, v⟩
    change (d, v) ∈ outs ↔ Q.toFOQuery.evalHead db d = v ∧ v ≠ 0
    have heh := Q.toFOQuery.evalHead_apply db d
    rw [heh]
    change (d, v) ∈ outs ↔
      (if TupleMatchesVars d Q.headVars then
        Q.bodyFormula.eval db (valuationOfTuple Q.headVars d) else 0) = v ∧ v ≠ 0
    rw [Q.eval_hasOnlyIneq honly db]
    by_cases hw0 : Q.ineqWeight db = 0
    · simp only [outs, hw0, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
      intro heval hv
      split_ifs at heval <;> exact hv heval.symm
    · simp only [outs, hw0, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_map, Prod.mk.injEq, one_mul]
      constructor
      · rintro ⟨t₂, ht₂, rfl, rfl⟩
        refine ⟨?_, hw0⟩
        have hm : TupleMatchesVars (PL.mergeTuple Fin.elim0 t₂) Q.headVars := by
          intro j₁ j₂ hjeq
          simp only [ProdBoxLayout.mergeTuple_apply, PL, posOf, hjeq]
        have hle : ∀ x ∈ Q.freeVars,
            valuationOfTuple Q.headVars (PL.mergeTuple Fin.elim0 t₂) x ≤ Q.ineqVarMin db x := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          rw [valuationOfTuple_apply hm j]
          have hle' : t₂ (posOf j) ≤ Q.ineqVarMin db (Q.headVars j) := by
            have h0 := (mem_boxList_iff b t₂).mp ht₂ (posOf j)
            dsimp only [b] at h0
            rwa [hpos_spec j] at h0
          simpa [ProdBoxLayout.mergeTuple_apply, PL] using hle'
        split_ifs with h1
        · rfl
        · exact absurd hm h1
      · rintro ⟨heval, hv⟩
        split_ifs at heval with hm hle
        · subst heval
          let t₂ : Fin p → ℕ+ := fun i => valuationOfTuple Q.headVars d fvs[i]
          refine ⟨t₂, (mem_boxList_iff b t₂).mpr fun i => ?_, ?_, rfl⟩
          · exact hle fvs[i] ((hfvs_mem _).mp (List.getElem_mem i.isLt))
          · funext j
            simp only [ProdBoxLayout.mergeTuple_apply, PL, t₂, hpos_spec j]
            exact valuationOfTuple_apply hm j
        · exact absurd heval.symm hv
        · exact absurd heval.symm hv

/-- **Lemma (`lem:ineq-part-in-cdolin`)**: Every pure-inequality CQ `Q` (in particular `Qineq`
from `Split(Q)`) is in `CDoLin` over any commutative semiring `K` with `ops.allowNatCast = true`
(in particular `URAMOps.standard K`). -/
public theorem lem_ineq_part_in_cdolin (ops : URAMOps K) (hnc : ops.allowNatCast = true)
    (L : VocLayout Voc) (Q : CQ arity C Voc) (honly : Q.HasOnlyIneq) :
    CQEvalInCDOLIN ops L Q :=
  lem_ineq_part_in_cdolin_aux ops L Q honly true (fun _ => hnc) (fun h => nomatch h)

/-- Over `BoolSemiring`, `lem:ineq-part-in-cdolin` holds under ANY `URAMOps BoolSemiring`, even
without `kNatCast`. -/
public theorem lem_ineq_part_in_cdolin_bool (ops : URAMOps BoolSemiring)
    (L : VocLayout Voc) (Q : CQ arity C Voc) (honly : Q.HasOnlyIneq) :
    CQEvalInCDOLIN ops L Q :=
  lem_ineq_part_in_cdolin_aux ops L Q honly false (fun h => nomatch h)
    (fun _ db => Q.ineqWeight_bool db)

/-- **Compiling Impossibility Witness without `kNatCast`**:
Over `K = ℕ` with `URAMOps.noNatCast ℕ`, `H() ← ∃ y. y ≤ c` is NOT in
`CQEvalInCDOLIN (URAMOps.noNatCast ℕ) L Q`. -/
public theorem ineq_part_no_natCast_impossibility :
    ∃ (R C : Type) (arity : R → ℕ) (_ : DecidableEq R) (_ : DecidableEq C)
      (Voc : Vocab arity C) (L : VocLayout Voc) (Q : CQ arity C Voc),
      Q.HasOnlyIneq ∧ ¬ CQEvalInCDOLIN (URAMOps.noNatCast ℕ) L Q := by
  let arity : Unit → ℕ := fun _ => 0
  let Voc : Vocab arity Unit :=
    { rels := ∅, consts := {.one, .sym ()}, one_mem := by simp }
  let L : VocLayout Voc :=
    { rels := [], rels_nodup := List.nodup_nil, rels_mem := by intro r; simp [Voc]
      consts := [.one, .sym ()], consts_nodup := by simp
      consts_mem := by intro c; cases c <;> simp [Voc] }
  let Q : CQ arity Unit Voc :=
    { head := (), head_not_mem := by simp [Voc], headVars := Fin.elim0
      boundVars := [0], atoms := [.le 0 (.sym ())], atoms_nonempty := by simp
      atoms_overVoc := by
        intro a ha; simp only [List.mem_singleton] at ha; subst ha; simp [CQAtom.OverVoc_eq, Voc]
      headVars_eq_free := by ext v; simp [arity, CQAtom.vars_eq] }
  refine ⟨Unit, Unit, arity, inferInstance, inferInstance, Voc, L, Q, ?_, ?_⟩
  · intro a ha; simp only [Q, List.mem_singleton] at ha; subst ha; rfl
  · rintro ⟨A, C_p, C_d, hA⟩
    let T := C_p * 3 + C_d * 2
    let M : ℕ+ := ⟨2 ^ (2 ^ T) + 1, Nat.succ_pos _⟩
    let db : Database ℕ Voc :=
      { constVal := fun c _ => match c with | .one => 1 | .sym () => M
        constVal_one := rfl
        relVal := fun _ hr => False.elim (by simp [Voc] at hr) }
    have hsize : db.size = 2 := by simp [Database.size_eq, Voc]
    let σ_clean : URAMState ℕ :=
      { nReg := fun _ => 0, kReg := fun _ => 0
        nMem := fun b a => if b = 1 then (if a = 0 then 1 else if a = 1 then M.val else 0) else 0
        kMem := fun _ _ => 0 }
    have hclean : (Database.sparseEncoding L).Encodes db σ_clean := by
      refine ⟨fun _ => rfl, fun _ => rfl, fun b hb a => ?_, fun ci => ?_, fun ri => ri.elim0⟩
      · simp [σ_clean, show b ≠ 1 by omega]
      · fin_cases ci <;> simp [σ_clean, L, db]
    rcases hA db σ_clean hclean with ⟨σ₀, t_p, outs, hex_p, ht_p, htr, _, hmem⟩
    have hmem_M : (Fin.elim0, M.val) ∈ Q.ansEnum db := by
      refine ⟨?_, M.pos.ne'⟩
      change Q.toFOQuery.evalHead db Fin.elim0 = M.val
      rw [Q.toFOQuery.evalHead_apply db Fin.elim0]
      change (if TupleMatchesVars Fin.elim0 Q.headVars then
        Q.bodyFormula.eval db (valuationOfTuple Q.headVars Fin.elim0) else 0) = M.val
      split_ifs with hm
      · rw [Q.eval_hasOnlyIneq (by
          intro a ha; simp only [Q, List.mem_singleton] at ha; subst ha; rfl) db]
        split_ifs with hle
        · simp [CQ.ineqWeight, CQ.activeBoundVars, CQ.bodyVars_eq, CQ.ineqVarMin, CQ.ineqConstsOf,
            CQAtom.vars_eq, Q, Voc, pnatListMin, db]
        · exfalso; apply hle; intro x hx; simp [CQ.freeVars_eq, Q] at hx
      · exfalso; apply hm; intro i; exact i.elim0
    have h_in_outs : (Fin.elim0, M.val) ∈ outs := (hmem _).mpr hmem_M
    cases htr with
    | stop _ _ _ => cases h_in_outs
    | @emit _ σ₁ t_1 rest hex_1 ht_1 _ _ _ =>
      have hcomb : URAMExec (URAMOps.noNatCast ℕ) (.seq A.preproc A.next) σ_clean σ₁ (t_p + t_1) :=
        .seq hex_p hex_1
      have hval : (URAMStmt.seq A.preproc A.next).Valid (URAMOps.noNatCast ℕ) :=
        ⟨A.preproc_valid, A.next_valid⟩
      have hkb : KBounded σ_clean 2 := ⟨fun _ => by simp [σ_clean], fun _ _ => by simp [σ_clean]⟩
      have hbound := uram_noNatCast_growth_bound hval hcomb (M := 2) (by omega) hkb
      have h1 : σ₁.kReg A.outKReg ≤ 2 ^ (2 ^ (t_p + t_1)) := hbound.1 A.outKReg
      have hfirst : (Fin.elim0, σ₁.kReg A.outKReg) ∈ Q.ansEnum db := by
        have hfn : (fun j : Fin 0 => (⟨σ₁.nReg (A.outRegs j), j.elim0⟩ : ℕ+)) = Fin.elim0 :=
          funext fun j => j.elim0
        have hmem_head : (Fin.elim0, σ₁.kReg A.outKReg) ∈
            ((fun j : Fin 0 => (⟨σ₁.nReg (A.outRegs j), j.elim0⟩ : ℕ+)),
              σ₁.kReg A.outKReg) :: rest := by
          rw [← hfn]
          exact List.mem_cons_self
        exact (hmem _).mp hmem_head
      have heq_val : σ₁.kReg A.outKReg = M.val := hfirst.1.symm.trans hmem_M.1
      have htp_le : t_p ≤ C_p * 3 := by simpa [Database.sparseEncoding_size, hsize] using ht_p
      have ht1_le : t_1 ≤ C_d * 2 := by simpa [Database.sparseEncoding_size, hsize] using ht_1
      have hpow_le : 2 ^ (2 ^ (t_p + t_1)) ≤ 2 ^ (2 ^ T) :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (by unfold T; omega))
      rw [heq_val] at h1
      dsimp [M] at h1
      omega

end

end Papers.arxiv_2310_04118
