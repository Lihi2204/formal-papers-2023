module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Danvy, "A Deforestation of Reducts:
   Refocusing", arXiv:2302.10455, https://arxiv.org/abs/2302.10455. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10455.Syntax

/-!
# Context-Based Structural Operational Semantics

This module formalizes Section 7 of Olivier Danvy,
*"A Deforestation of Reducts: Refocusing"* (`arXiv:2302.10455`,
`main.tex`,
`sec:SOS-with-one-undelimited-continuation-and-one-context-and-one-discontinuity`).

## Main definitions

* `Papers.arxiv_2302_10455.ControlFrame`, `Context`: defunctionalized recomposing frames and
  list-represented contexts (Section 7.1).
* `Papers.arxiv_2302_10455.recomposeIO`, `recomposeOI`: inside-out (tail-recursive) and
  outside-in (structural recursive) recomposition (Sections 7.1–7.2).
* `Papers.arxiv_2302_10455.ValueOrDecompositionOI`, `decomposeOI`: direct recursive outside-in
  decomposition (`main.tex:1414-1430`).
* `Papers.arxiv_2302_10455.ValueOrDecompositionCK`, `decomposeTermCK`, `decomposeCK`:
  decomposition with one delimited continuation and one inside-out context (Section 7.3).
* `Papers.arxiv_2302_10455.Corr`: inductive correspondence relation connecting a decomposing
  continuation to its recomposing context (Section 7.3).
* `Papers.arxiv_2302_10455.reduceCK`, `iterateCKRB`, `normalizeCKRB`, `iterateCKRF`,
  `normalizeCKRF`: one-step reduction, reduction-based normalization, and reduction-free
  normalization (Sections 7.4–7.6).

## Main results

* `Papers.arxiv_2302_10455.recomposeIO_eq_recomposeOI_reverse`: Bird–Wadler / Burge–Landin
  duality relating inside-out and outside-in recomposition.
* `Papers.arxiv_2302_10455.decomposeCK_eq_decomp_iff_decomposeOI`: tail-recursive inside-out
  and recursive outside-in decomposition produce the same potential redex and reversed contexts.
* `Papers.arxiv_2302_10455.thereAndBackCK_value`, `thereAndBackCK_decomp`: `recomposeIO` is
  a left inverse of `decomposeCK`.
* `Papers.arxiv_2302_10455.Corr.unique`, `decomposeCK_yields_corr`: every decomposition
  produced by `decomposeCK` satisfies `Corr`, and `Corr` is functional.
* `Papers.arxiv_2302_10455.reduceD_eq_reduceCK`, `normalizeD_eq_normalizeCKRB`: equivalence
  with direct-style reduction and normalization.
-/

public section

namespace Papers.arxiv_2302_10455

/-! ### Section 7.1 & 7.2: Inside-Out and Outside-In Contexts -/

/-- A single evaluation-context frame for leftmost-innermost reduction
(`CONTROL_FRAME`, `main.tex:1377`). -/
inductive ControlFrame : Type
  /-- Hole in the left operand of an operation: `[·] op t₂`. -/
  | oprLeft : Operator → Term → ControlFrame
  /-- Hole in the right operand of an operation whose left operand is already a value:
  `(termOfValue v₁) op [·]`. -/
  | oprRight : Value → Operator → ControlFrame
  deriving DecidableEq, Repr

/-- Reduction contexts represented as lists of control frames (`CONTEXT`, `main.tex:1379`). -/
abbrev Context : Type := List ControlFrame

/-- Inside-out (tail-recursive) recomposition (`RECOMPOSE_IO`, `main.tex:1385`). -/
def recomposeIO : Context → Term → Term
  | [], t => t
  | .oprLeft op t₂ :: ctx, t₁ => recomposeIO ctx (.opr t₁ op t₂)
  | .oprRight v₁ op :: ctx, t₂ => recomposeIO ctx (.opr (termOfValue v₁) op t₂)

/-- Outside-in (structurally recursive) recomposition (`RECOMPOSE_OI`, `main.tex:1402`). -/
def recomposeOI : Context → Term → Term
  | [], t => t
  | .oprLeft op t₂ :: ctx, t => .opr (recomposeOI ctx t) op t₂
  | .oprRight v₁ op :: ctx, t => .opr (termOfValue v₁) op (recomposeOI ctx t)

@[simp]
theorem recomposeIO_nil (t : Term) : recomposeIO [] t = t := by rfl

@[simp]
theorem recomposeIO_oprLeft (op : Operator) (t₂ : Term) (ctx : Context) (t₁ : Term) :
    recomposeIO (.oprLeft op t₂ :: ctx) t₁ = recomposeIO ctx (.opr t₁ op t₂) := by rfl

@[simp]
theorem recomposeIO_oprRight (v₁ : Value) (op : Operator) (ctx : Context) (t₂ : Term) :
    recomposeIO (.oprRight v₁ op :: ctx) t₂ =
      recomposeIO ctx (.opr (termOfValue v₁) op t₂) := by rfl

@[simp]
theorem recomposeOI_nil (t : Term) : recomposeOI [] t = t := by rfl

@[simp]
theorem recomposeOI_oprLeft (op : Operator) (t₂ : Term) (ctx : Context) (t : Term) :
    recomposeOI (.oprLeft op t₂ :: ctx) t = .opr (recomposeOI ctx t) op t₂ := by rfl

@[simp]
theorem recomposeOI_oprRight (v₁ : Value) (op : Operator) (ctx : Context) (t : Term) :
    recomposeOI (.oprRight v₁ op :: ctx) t = .opr (termOfValue v₁) op (recomposeOI ctx t) := by rfl

/-- Composition law for inside-out recomposition over context concatenation. -/
theorem recomposeIO_append (C₁ C₂ : Context) (t : Term) :
    recomposeIO (C₁ ++ C₂) t = recomposeIO C₂ (recomposeIO C₁ t) := by
  induction C₁ generalizing t with
  | nil => rfl
  | cons cf C₁ ih =>
    cases cf with
    | oprLeft op t₂ =>
      simp only [List.cons_append, recomposeIO_oprLeft, ih]
    | oprRight v₁ op =>
      simp only [List.cons_append, recomposeIO_oprRight, ih]

/-- Composition law for outside-in recomposition over context concatenation. -/
theorem recomposeOI_append (C₁ C₂ : Context) (t : Term) :
    recomposeOI (C₁ ++ C₂) t = recomposeOI C₁ (recomposeOI C₂ t) := by
  induction C₁ with
  | nil => rfl
  | cons cf C₁ ih =>
    cases cf with
    | oprLeft op t₂ =>
      simp only [List.cons_append, recomposeOI_oprLeft, ih]
    | oprRight v₁ op =>
      simp only [List.cons_append, recomposeOI_oprRight, ih]

/-- Inside-out and outside-in recomposition coincide up to context reversal
(`ABOUT_RECOMPOSING_IO_AND_RECOMPOSING_OI`, `main.tex:1408`). -/
theorem recomposeIO_eq_recomposeOI_reverse (C_io : Context) (t : Term) :
    recomposeIO C_io t = recomposeOI C_io.reverse t := by
  induction C_io generalizing t with
  | nil => rfl
  | cons cf C_io ih =>
    cases cf with
    | oprLeft op t₂ =>
      simp only [recomposeIO_oprLeft, List.reverse_cons, recomposeOI_append,
        recomposeOI_oprLeft, recomposeOI_nil, ih]
    | oprRight v₁ op =>
      simp only [recomposeIO_oprRight, List.reverse_cons, recomposeOI_append,
        recomposeOI_oprRight, recomposeOI_nil, ih]

/-- Outside-in recomposition equals inside-out recomposition of the reversed context. -/
theorem recomposeOI_eq_recomposeIO_reverse (C_oi : Context) (t : Term) :
    recomposeOI C_oi t = recomposeIO C_oi.reverse t := by
  rw [recomposeIO_eq_recomposeOI_reverse, List.reverse_reverse]

/-! ### Section 7.3: Decomposition with One Continuation and One Context -/

/-- Outcome of decomposition with one delimited decomposing continuation and one inside-out
context (`VALUE_OR_DECOMPOSITION_KC`, `main.tex:1439`). -/
inductive ValueOrDecompositionCK : Type
  /-- The term is a value. -/
  | value : Value → ValueOrDecompositionCK
  /-- The term decomposes into a potential redex, a decomposing continuation, and an inside-out
  recomposing context. -/
  | decomp :
      PotentialRedex → (Value → ValueOrDecompositionCK) → Context → ValueOrDecompositionCK

/-- Decomposition helper with decomposing continuation `kd` and inside-out context `ctx`
(`DECOMPOSE_TERM_KC`, `main.tex:1444`). -/
def decomposeTermCK (t : Term) (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    ValueOrDecompositionCK :=
  match t with
  | .lit n => kd (.val n)
  | .opr t₁ op t₂ =>
    decomposeTermCK t₁
      (fun v₁ ↦
        decomposeTermCK t₂
          (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx)
          (.oprRight v₁ op :: ctx))
      (.oprLeft op t₂ :: ctx)

/-- Top-level decomposition into a value or a potential redex with continuation and context
(`DECOMPOSE_KC`, `main.tex:1446`). -/
def decomposeCK (t : Term) : ValueOrDecompositionCK :=
  decomposeTermCK t .value []

@[simp]
theorem decomposeTermCK_lit (n : Nat) (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    decomposeTermCK (.lit n) kd ctx = kd (.val n) := by rfl

/-- Unfolding equation for `decomposeTermCK` on an operation term. -/
theorem decomposeTermCK_opr (t₁ : Term) (op : Operator) (t₂ : Term)
    (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    decomposeTermCK (.opr t₁ op t₂) kd ctx =
      decomposeTermCK t₁
        (fun v₁ ↦
          decomposeTermCK t₂
            (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx)
            (.oprRight v₁ op :: ctx))
        (.oprLeft op t₂ :: ctx) := by rfl

/-- Characterization of `decomposeCK` as `decomposeTermCK` with initial continuation and empty
context. -/
theorem decomposeCK_eq (t : Term) : decomposeCK t = decomposeTermCK t .value [] := by rfl

private theorem thereAndBackCK_aux (t : Term) (kd : Value → ValueOrDecompositionCK)
    (ctx : Context)
    (hval : ∀ v v', kd v = .value v' → recomposeIO ctx (termOfValue v) = termOfValue v')
    (hdec : ∀ v pr kd' ctx',
      kd v = .decomp pr kd' ctx' →
        recomposeIO ctx' (termOfPotentialRedex pr) = recomposeIO ctx (termOfValue v)) :
    (∀ v', decomposeTermCK t kd ctx = .value v' → recomposeIO ctx t = termOfValue v') ∧
    (∀ pr kd' ctx',
      decomposeTermCK t kd ctx = .decomp pr kd' ctx' →
        recomposeIO ctx' (termOfPotentialRedex pr) = recomposeIO ctx t) := by
  induction t generalizing kd ctx with
  | lit n =>
    constructor
    · intro v' h
      simpa only [termOfValue_val] using hval (.val n) v' h
    · intro pr kd' ctx' h
      simpa only [termOfValue_val] using hdec (.val n) pr kd' ctx' h
  | opr t₁ op t₂ ih₁ ih₂ =>
    refine ih₁ _ _ ?_ ?_
    · intro v₁ v' hv₁
      have h₂ := ih₂
        (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx)
        (.oprRight v₁ op :: ctx)
        (fun _ _ h ↦ nomatch h)
        (fun v₂ pr kd' ctx' h ↦ by
          cases h
          simp only [termOfPotentialRedex_opr, recomposeIO_oprRight])
      simpa only [recomposeIO_oprLeft, recomposeIO_oprRight] using h₂.1 v' hv₁
    · intro v₁ pr kd' ctx' hv₁
      have h₂ := ih₂
        (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx)
        (.oprRight v₁ op :: ctx)
        (fun _ _ h ↦ nomatch h)
        (fun v₂ pr kd' ctx' h ↦ by
          cases h
          simp only [termOfPotentialRedex_opr, recomposeIO_oprRight])
      simpa only [recomposeIO_oprLeft, recomposeIO_oprRight] using h₂.2 pr kd' ctx' hv₁

/-- If `decomposeCK t` yields a value `v`, then `termOfValue v = t`
(`THERE_AND_BACK_KC`, value case, `main.tex:1457`). -/
theorem thereAndBackCK_value {t : Term} {v : Value} (h : decomposeCK t = .value v) :
    termOfValue v = t := by
  have haux := thereAndBackCK_aux t .value []
    (fun v₁ v' hv ↦ by cases hv; rfl)
    (fun _ _ _ _ hv ↦ nomatch hv)
  simpa only [recomposeIO_nil] using (haux.1 v h).symm

/-- Inside-out recomposition is a left inverse of `decomposeCK`
(`THERE_AND_BACK_KC`, decomposition case, `main.tex:1457`). -/
theorem thereAndBackCK_decomp {t : Term} {pr : PotentialRedex}
    {kd : Value → ValueOrDecompositionCK} {ctx : Context}
    (h : decomposeCK t = .decomp pr kd ctx) :
    recomposeIO ctx (termOfPotentialRedex pr) = t := by
  have haux := thereAndBackCK_aux t .value []
    (fun v₁ v' hv ↦ by cases hv; rfl)
    (fun _ _ _ _ hv ↦ nomatch hv)
  simpa only [recomposeIO_nil] using haux.2 pr kd ctx h

/-- Inductive correspondence relation between a decomposing continuation and its recomposing
inside-out context (`CORR`, `main.tex:1462`). -/
inductive Corr : (Value → ValueOrDecompositionCK) → Context → Prop
  /-- The initial continuation `ValueOrDecompositionCK.value` corresponds to the empty context. -/
  | nil : Corr .value []
  /-- Pushing a left-operand frame `oprLeft op t₂` wraps `kd` in the right-operand continuation. -/
  | oprLeft {kd : Value → ValueOrDecompositionCK} {ctx : Context} (op : Operator) (t₂ : Term) :
      Corr kd ctx →
      Corr
        (fun v₁ ↦
          decomposeTermCK t₂
            (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx)
            (.oprRight v₁ op :: ctx))
        (.oprLeft op t₂ :: ctx)
  /-- Pushing a right-operand frame `oprRight v₁ op` wraps `kd` in the redex-formation
  continuation. -/
  | oprRight {kd : Value → ValueOrDecompositionCK} {ctx : Context} (v₁ : Value) (op : Operator) :
      Corr kd ctx →
      Corr (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx) (.oprRight v₁ op :: ctx)

/-- `Corr` is functional: a context uniquely determines its corresponding decomposing
continuation. -/
theorem Corr.unique {kd₁ kd₂ : Value → ValueOrDecompositionCK} {ctx : Context}
    (h₁ : Corr kd₁ ctx) (h₂ : Corr kd₂ ctx) : kd₁ = kd₂ := by
  induction h₁ generalizing kd₂ with
  | nil =>
    cases h₂
    rfl
  | oprLeft op t₂ _ ih =>
    cases h₂ with
    | oprLeft _ _ h₂' =>
      have heq := ih h₂'
      subst heq
      rfl
  | oprRight v₁ op _ ih =>
    cases h₂ with
    | oprRight _ _ h₂' =>
      have heq := ih h₂'
      subst heq
      rfl

/-- `Corr` is total: every context has a corresponding decomposing continuation. -/
theorem Corr.exists (ctx : Context) : ∃ kd : Value → ValueOrDecompositionCK, Corr kd ctx := by
  induction ctx with
  | nil => exact ⟨.value, .nil⟩
  | cons cf ctx ih =>
    rcases ih with ⟨kd, hkd⟩
    cases cf with
    | oprLeft op t₂ => exact ⟨_, .oprLeft op t₂ hkd⟩
    | oprRight v₁ op => exact ⟨_, .oprRight v₁ op hkd⟩

private theorem decomposeTermCK_yields_corr (t : Term) (kd : Value → ValueOrDecompositionCK)
    (ctx : Context) (hcorr : Corr kd ctx)
    (hkd : ∀ v pr kd' ctx', kd v = .decomp pr kd' ctx' → Corr kd' ctx') :
    ∀ pr kd' ctx', decomposeTermCK t kd ctx = .decomp pr kd' ctx' → Corr kd' ctx' := by
  induction t generalizing kd ctx with
  | lit n =>
    intro pr kd' ctx' h
    exact hkd (.val n) pr kd' ctx' h
  | opr t₁ op t₂ ih₁ ih₂ =>
    refine ih₁ _ (.oprLeft op t₂ :: ctx) (.oprLeft op t₂ hcorr) ?_
    intro v₁ pr kd' ctx' hv₁
    refine ih₂ _ (.oprRight v₁ op :: ctx) (.oprRight v₁ op hcorr) ?_ pr kd' ctx' hv₁
    intro v₂ pr' kd'' ctx'' hv₂
    cases hv₂
    exact hcorr

/-- If `decomposeCK t` yields a decomposition `(pr, kd, ctx)`, then `kd` and `ctx` are related
by `Corr` (`DECOMPOSE_KC_YIELDS_CORR`, `main.tex:1467`). -/
theorem decomposeCK_yields_corr {t : Term} {pr : PotentialRedex}
    {kd : Value → ValueOrDecompositionCK} {ctx : Context}
    (h : decomposeCK t = .decomp pr kd ctx) : Corr kd ctx :=
  decomposeTermCK_yields_corr t .value [] .nil (fun _ _ _ _ hv ↦ nomatch hv) pr kd ctx h

/-! ### Section 7.2 (Accompanying `.v`): Recursive Outside-In Decomposition -/

/-- Outcome of direct recursive outside-in decomposition (`main.tex:1414-1430`). -/
inductive ValueOrDecompositionOI : Type
  /-- The term is a value. -/
  | value : Value → ValueOrDecompositionOI
  /-- The term decomposes into a potential redex and its outside-in context. -/
  | decomp : PotentialRedex → Context → ValueOrDecompositionOI
  deriving DecidableEq, Repr

/-- Structurally recursive outside-in decomposition (`main.tex:1414-1430`). -/
def decomposeOI : Term → ValueOrDecompositionOI
  | .lit n => .value (.val n)
  | .opr t₁ op t₂ =>
    match decomposeOI t₁ with
    | .decomp pr ctx => .decomp pr (.oprLeft op t₂ :: ctx)
    | .value v₁ =>
      match decomposeOI t₂ with
      | .decomp pr ctx => .decomp pr (.oprRight v₁ op :: ctx)
      | .value v₂ => .decomp (.opr v₁ op v₂) []

private theorem decomposeTermCK_of_decomposeOI (t : Term) (kd : Value → ValueOrDecompositionCK)
    (ctx : Context) :
    match decomposeOI t with
    | .value v => decomposeTermCK t kd ctx = kd v
    | .decomp pr C_oi =>
      ∃ kd', decomposeTermCK t kd ctx = .decomp pr kd' (C_oi.reverse ++ ctx) := by
  induction t generalizing kd ctx with
  | lit n =>
    simp only [decomposeOI, decomposeTermCK_lit]
  | opr t₁ op t₂ ih₁ ih₂ =>
    rw [decomposeOI, decomposeTermCK_opr]
    have h₁ := ih₁
      (fun v₁ ↦
        decomposeTermCK t₂
          (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx)
          (.oprRight v₁ op :: ctx))
      (.oprLeft op t₂ :: ctx)
    cases hoi₁ : decomposeOI t₁ with
    | decomp pr C₁ =>
      simp only [hoi₁] at h₁
      rcases h₁ with ⟨kd', hkd'⟩
      refine ⟨kd', ?_⟩
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hkd'
    | value v₁ =>
      simp only [hoi₁] at h₁
      rw [h₁]
      have h₂ := ih₂
        (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd ctx)
        (.oprRight v₁ op :: ctx)
      cases hoi₂ : decomposeOI t₂ with
      | decomp pr C₂ =>
        simp only [hoi₂] at h₂
        rcases h₂ with ⟨kd', hkd'⟩
        refine ⟨kd', ?_⟩
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hkd'
      | value v₂ =>
        simp only [hoi₂] at h₂
        exact ⟨kd, by simpa only [List.reverse_nil, List.nil_append] using h₂⟩

/-- Tail-recursive `decomposeCK` yields a value iff recursive `decomposeOI` yields the same value
(`main.tex:1414-1430`). -/
theorem decomposeCK_eq_value_iff_decomposeOI (t : Term) (v : Value) :
    decomposeCK t = .value v ↔ decomposeOI t = .value v := by
  have h := decomposeTermCK_of_decomposeOI t .value []
  rw [decomposeCK_eq]
  cases hoi : decomposeOI t with
  | value v' =>
    simp only [hoi] at h
    rw [h]
    simp only [ValueOrDecompositionCK.value.injEq, ValueOrDecompositionOI.value.injEq]
  | decomp pr C_oi =>
    simp only [hoi] at h
    rcases h with ⟨kd', hkd'⟩
    rw [hkd']
    constructor
    · intro h'
      cases h'
    · intro h'
      cases h'

/-- Tail-recursive inside-out `decomposeCK` and recursive outside-in `decomposeOI` produce the
same potential redex and mutually reversed contexts (`main.tex:1428-1429`). -/
theorem decomposeCK_eq_decomp_iff_decomposeOI (t : Term) (pr : PotentialRedex) (C_io : Context) :
    (∃ kd, decomposeCK t = .decomp pr kd C_io) ↔ decomposeOI t = .decomp pr C_io.reverse := by
  have h := decomposeTermCK_of_decomposeOI t .value []
  rw [decomposeCK_eq]
  cases hoi : decomposeOI t with
  | value v =>
    simp only [hoi] at h
    rw [h]
    constructor
    · rintro ⟨kd, hkd⟩
      cases hkd
    · intro h'
      cases h'
  | decomp pr' C_oi =>
    simp only [hoi] at h
    rcases h with ⟨kd', hkd'⟩
    simp only [List.append_nil] at hkd'
    rw [hkd']
    constructor
    · rintro ⟨kd, hkd⟩
      cases hkd
      rw [List.reverse_reverse]
    · intro h'
      cases h'
      exact ⟨kd', by rw [List.reverse_reverse]⟩

/-! ### Section 7.4: One-Step Reduction with Continuation and Context -/

/-- One-step reduction via `decomposeCK` and `recomposeIO` (`REDUCE_KC`, `main.tex:1500`). -/
def reduceCK (t : Term) : ValueOrTermOrStuck :=
  match decomposeCK t with
  | .value v => .value v
  | .decomp pr _kd ctx =>
    match contract pr with
    | .contractum t' => .term (recomposeIO ctx t')
    | .error s => .stuck s

/-- Unfolding equation for `reduceCK` in terms of `decomposeCK` and `recomposeIO`. -/
theorem reduceCK_eq (t : Term) :
    reduceCK t =
      match decomposeCK t with
      | .value v => .value v
      | .decomp pr _kd ctx =>
        match contract pr with
        | .contractum t' => .term (recomposeIO ctx t')
        | .error s => .stuck s := by rfl

/-- First lemma relating `reduceD` and `decomposeTermCK`: value case (`main.tex:1502-1510`). -/
theorem reduceD_eq_value_decomposeTermCK {t : Term} {v : Value} (h : reduceD t = .value v)
    (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    decomposeTermCK t kd ctx = kd v := by
  have ht : t = termOfValue v := eq_termOfValue_of_reduceD_eq_value h
  rw [ht]
  cases v
  simp only [termOfValue_val, decomposeTermCK_lit]

/-- Second lemma relating `reduceD` and `decomposeTermCK`: term case (`main.tex:1502-1510`). -/
theorem reduceD_eq_term_decomposeTermCK {t t' : Term} (h : reduceD t = .term t')
    (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    ∃ pr kd' ctx' c,
      decomposeTermCK t kd ctx = .decomp pr kd' ctx' ∧
      contract pr = .contractum c ∧
      recomposeIO ctx' c = recomposeIO ctx t' := by
  induction t generalizing t' kd ctx with
  | lit n =>
    simp only [reduceD_lit] at h
    cases h
  | opr t₁ op t₂ ih₁ ih₂ =>
    rw [reduceD_opr] at h
    rw [decomposeTermCK_opr]
    cases h₁ : reduceD t₁ with
    | stuck s => simp only [h₁] at h; cases h
    | term t₁' =>
      simp only [h₁] at h
      cases h
      exact ih₁ h₁ _ (.oprLeft op t₂ :: ctx)
    | value v₁ =>
      simp only [h₁] at h
      rw [reduceD_eq_value_decomposeTermCK h₁]
      cases h₂ : reduceD t₂ with
      | stuck s => simp only [h₂] at h; cases h
      | term t₂' =>
        simp only [h₂] at h
        cases h
        exact ih₂ h₂ _ (.oprRight v₁ op :: ctx)
      | value v₂ =>
        simp only [h₂] at h
        rw [reduceD_eq_value_decomposeTermCK h₂]
        cases hc : contract (.opr v₁ op v₂) with
        | error s => simp only [hc] at h; cases h
        | contractum c =>
          simp only [hc] at h
          cases h
          exact ⟨.opr v₁ op v₂, kd, ctx, t', rfl, hc, rfl⟩

/-- Third lemma relating `reduceD` and `decomposeTermCK`: stuck case (`main.tex:1502-1510`). -/
theorem reduceD_eq_stuck_decomposeTermCK {t : Term} {s : String} (h : reduceD t = .stuck s)
    (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    ∃ pr kd' ctx',
      decomposeTermCK t kd ctx = .decomp pr kd' ctx' ∧
      contract pr = .error s := by
  induction t generalizing kd ctx with
  | lit n =>
    simp only [reduceD_lit] at h
    cases h
  | opr t₁ op t₂ ih₁ ih₂ =>
    rw [reduceD_opr] at h
    rw [decomposeTermCK_opr]
    cases h₁ : reduceD t₁ with
    | stuck s₁ =>
      simp only [h₁] at h
      cases h
      exact ih₁ h₁ _ (.oprLeft op t₂ :: ctx)
    | term t₁' => simp only [h₁] at h; cases h
    | value v₁ =>
      simp only [h₁] at h
      rw [reduceD_eq_value_decomposeTermCK h₁]
      cases h₂ : reduceD t₂ with
      | stuck s₂ =>
        simp only [h₂] at h
        cases h
        exact ih₂ h₂ _ (.oprRight v₁ op :: ctx)
      | term t₂' => simp only [h₂] at h; cases h
      | value v₂ =>
        simp only [h₂] at h
        rw [reduceD_eq_value_decomposeTermCK h₂]
        cases hc : contract (.opr v₁ op v₂) with
        | contractum c => simp only [hc] at h; cases h
        | error s' =>
          simp only [hc] at h
          cases h
          exact ⟨.opr v₁ op v₂, kd, ctx, rfl, hc⟩

/-- Equivalence of direct-style `reduceD` and context-based `reduceCK`
(`REDUCE_D_AND_REDUCE_KC_ARE_EQUIVALENT`, `main.tex:1517`). -/
theorem reduceD_eq_reduceCK (t : Term) : reduceD t = reduceCK t := by
  rw [reduceCK, decomposeCK_eq]
  cases hr : reduceD t with
  | value v =>
    rw [reduceD_eq_value_decomposeTermCK hr]
  | term t' =>
    rcases reduceD_eq_term_decomposeTermCK hr .value [] with ⟨pr, kd', ctx', c, hdec, hc, hrec⟩
    simp only [hdec, hc, hrec, recomposeIO_nil]
  | stuck s =>
    rcases reduceD_eq_stuck_decomposeTermCK hr .value [] with ⟨pr, kd', ctx', hdec, hc⟩
    simp only [hdec, hc]

/-! ### Section 7.5 & 7.6: Reduction-Based and Reduction-Free Normalization -/

/-- Reduction-based iteration on continuation-context decompositions
(`ITERATE_KC_RB`, `main.tex:1530`). -/
def iterateCKRB : Nat → ValueOrDecompositionCK → Option Result
  | 0, _ => none
  | _ + 1, .value v => some (.value v)
  | fuel + 1, .decomp pr _kd ctx =>
    match contract pr with
    | .contractum t' => iterateCKRB fuel (decomposeCK (recomposeIO ctx t'))
    | .error s => some (.error s)

/-- Reduction-based normalization with one continuation and one context
(`NORMALIZE_KC_RB`, `main.tex:1532`). -/
def normalizeCKRB (fuel : Nat) (t : Term) : Option Result :=
  iterateCKRB fuel (decomposeCK t)

@[simp]
theorem iterateCKRB_zero (vd : ValueOrDecompositionCK) : iterateCKRB 0 vd = none := by rfl

@[simp]
theorem iterateCKRB_succ_value (fuel : Nat) (v : Value) :
    iterateCKRB (fuel + 1) (.value v) = some (.value v) := by rfl

/-- Unfolding equation for `iterateCKRB` on a decomposition with positive fuel. -/
theorem iterateCKRB_succ_decomp (fuel : Nat) (pr : PotentialRedex)
    (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    iterateCKRB (fuel + 1) (.decomp pr kd ctx) =
      match contract pr with
      | .contractum t' => iterateCKRB fuel (decomposeCK (recomposeIO ctx t'))
      | .error s => some (.error s) := by rfl

/-- Characterization of `normalizeCKRB` in terms of `iterateCKRB` and `decomposeCK`. -/
theorem normalizeCKRB_eq (fuel : Nat) (t : Term) :
    normalizeCKRB fuel t = iterateCKRB fuel (decomposeCK t) := by rfl

/-- Equivalence of `normalizeD` and `normalizeCKRB`
(`NORMALIZE_D_AND_NORMALIZE_KC_RB_ARE_EQUIVALENT`, `main.tex:1537`). -/
theorem normalizeD_eq_normalizeCKRB (fuel : Nat) (t : Term) :
    normalizeD fuel t = normalizeCKRB fuel t := by
  induction fuel generalizing t with
  | zero => simp only [normalizeD_zero, normalizeCKRB_eq, iterateCKRB_zero]
  | succ fuel ih =>
    rw [normalizeD_succ, normalizeCKRB_eq]
    cases hr : reduceD t with
    | value v =>
      rw [decomposeCK_eq, reduceD_eq_value_decomposeTermCK hr]
      rfl
    | stuck s =>
      rcases reduceD_eq_stuck_decomposeTermCK hr .value [] with ⟨pr, kd', ctx', hdec, hc⟩
      simp only [decomposeCK_eq, hdec, iterateCKRB_succ_decomp, hc]
    | term t' =>
      rcases reduceD_eq_term_decomposeTermCK hr .value [] with ⟨pr, kd', ctx', c, hdec, hc, hrec⟩
      simp only [recomposeIO_nil] at hrec
      simp only [decomposeCK_eq, hdec, iterateCKRB_succ_decomp, hc, hrec]
      exact ih t'

/-- Reduction-free iteration on continuation-context decompositions
(`ITERATE_KC_RF`, `main.tex:1553`). -/
def iterateCKRF : Nat → ValueOrDecompositionCK → Option Result
  | 0, _ => none
  | _ + 1, .value v => some (.value v)
  | fuel + 1, .decomp pr kd ctx =>
    match contract pr with
    | .contractum t' => iterateCKRF fuel (decomposeTermCK t' kd ctx)
    | .error s => some (.error s)

/-- Reduction-free normalization with one continuation and one context
(`NORMALIZE_KC_RF`, `main.tex:1555`). -/
def normalizeCKRF (fuel : Nat) (t : Term) : Option Result :=
  iterateCKRF fuel (decomposeCK t)

@[simp]
theorem iterateCKRF_zero (vd : ValueOrDecompositionCK) : iterateCKRF 0 vd = none := by rfl

@[simp]
theorem iterateCKRF_succ_value (fuel : Nat) (v : Value) :
    iterateCKRF (fuel + 1) (.value v) = some (.value v) := by rfl

/-- Unfolding equation for `iterateCKRF` on a decomposition with positive fuel. -/
theorem iterateCKRF_succ_decomp (fuel : Nat) (pr : PotentialRedex)
    (kd : Value → ValueOrDecompositionCK) (ctx : Context) :
    iterateCKRF (fuel + 1) (.decomp pr kd ctx) =
      match contract pr with
      | .contractum t' => iterateCKRF fuel (decomposeTermCK t' kd ctx)
      | .error s => some (.error s) := by rfl

/-- Characterization of `normalizeCKRF` in terms of `iterateCKRF` and `decomposeCK`. -/
theorem normalizeCKRF_eq (fuel : Nat) (t : Term) :
    normalizeCKRF fuel t = iterateCKRF fuel (decomposeCK t) := by rfl

end Papers.arxiv_2302_10455
