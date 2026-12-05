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
# Continuation-Based Structural Operational Semantics

This module formalizes Sections 3, 4, and 5 of Olivier Danvy,
*"A Deforestation of Reducts: Refocusing"* (`arXiv:2302.10455`,
`main.tex`, `sec:SOS-with-one-undelimited-continuation`,
`sec:SOS-with-one-undelimited-continuation-and-one-discontinuity`, and
`sec:SOS-with-two-continuations-and-one-discontinuity`).

## Main definitions

* `Papers.arxiv_2302_10455.reduce3C'`, `reduce3C`: one-step reduction with one undelimited
  (polymorphic-codomain) continuation (Section 3).
* `Papers.arxiv_2302_10455.ValueOrTerm`, `reduce2C'`, `reduce2C`: one-step reduction with one
  delimited continuation and one discontinuity for stuck terms (Section 4).
* `Papers.arxiv_2302_10455.ValueOrDecompositionCC`, `decomposeTermCC`, `decomposeCC`,
  `reduceCC`, `normalizeCC`, `iterateCCRB`, `normalizeCCRB`, `iterateCCRF`, `normalizeCCRF`:
  decomposition, one-step reduction, reduction-based normalization, and reduction-free
  normalization with two delimited continuations and one discontinuity (Section 5).

## Main results

* `Papers.arxiv_2302_10455.reduceD_eq_reduce3C`: equivalence of `reduceD` and `reduce3C`.
* `Papers.arxiv_2302_10455.reduceD_eq_reduce2C`: equivalence of `reduceD` and `reduce2C`.
* `Papers.arxiv_2302_10455.thereAndBackCC_value`, `thereAndBackCC_decomp`: left-inverse
  property of the recomposing continuation (`THERE_AND_BACK_KK`).
* `Papers.arxiv_2302_10455.reduceD_eq_value_decomposeTermCC`,
  `reduceD_eq_term_decomposeTermCC`, `reduceD_eq_stuck_decomposeTermCC`: three lemmas relating
  `reduceD` and `decomposeTermCC`.
* `Papers.arxiv_2302_10455.reduceD_eq_reduceCC`, `normalizeD_eq_normalizeCC`,
  `normalizeD_eq_normalizeCCRB`: equivalence of direct-style and two-continuation semantics.
-/

public section

namespace Papers.arxiv_2302_10455

universe u

/-! ### Section 3: One Undelimited Continuation -/

/-- One-step reduction with one undelimited continuation (`REDUCE3_CP`, `main.tex:924`). -/
def reduce3C' {α : Type u} (t : Term) (k3 : ValueOrTermOrStuck → α) : α :=
  match t with
  | .lit n => k3 (.value (.val n))
  | .opr t₁ op t₂ =>
    reduce3C' t₁ fun
      | .stuck s => k3 (.stuck s)
      | .term t₁' => k3 (.term (.opr t₁' op t₂))
      | .value v₁ =>
        reduce3C' t₂ fun
          | .stuck s => k3 (.stuck s)
          | .term t₂' => k3 (.term (.opr (termOfValue v₁) op t₂'))
          | .value v₂ =>
            match contract (.opr v₁ op v₂) with
            | .contractum t' => k3 (.term t')
            | .error s => k3 (.stuck s)

/-- Top-level one-step reduction in undelimited CPS (`REDUCE3_C`, `main.tex:926`). -/
def reduce3C (t : Term) : ValueOrTermOrStuck :=
  reduce3C' t id

/-- CPS specification of `reduce3C'` relative to `reduceD`. -/
theorem reduce3C'_spec {α : Type u} (t : Term) (k3 : ValueOrTermOrStuck → α) :
    reduce3C' t k3 = k3 (reduceD t) := by
  induction t generalizing α with
  | lit n => simp only [reduce3C', reduceD_lit]
  | opr t₁ op t₂ ih₁ ih₂ =>
    simp only [reduce3C', ih₁, reduceD_opr]
    cases reduceD t₁ with
    | stuck s => rfl
    | term t₁' => rfl
    | value v₁ =>
      simp only [ih₂]
      cases reduceD t₂ with
      | stuck s => rfl
      | term t₂' => rfl
      | value v₂ =>
        dsimp only
        cases contract (.opr v₁ op v₂) with
        | contractum t' => rfl
        | error s => rfl

/-- Equivalence of direct-style `reduceD` and undelimited-CPS `reduce3C`
(`REDUCE_D_AND_REDUCE3_C_ARE_EQUIVALENT`, `main.tex:936`). -/
theorem reduceD_eq_reduce3C (t : Term) : reduceD t = reduce3C t :=
  (reduce3C'_spec t id).symm

/-! ### Section 4: One Delimited Continuation and One Discontinuity -/

/-- Non-stuck intermediate outcome passed to the delimited continuation
(`VALUE_OR_TERM`, `main.tex:1049`). -/
inductive ValueOrTerm : Type
  /-- A value. -/
  | value : Value → ValueOrTerm
  /-- A reduced term. -/
  | term : Term → ValueOrTerm
  deriving DecidableEq, Repr

/-- Embed a `ValueOrTerm` into `ValueOrTermOrStuck`. -/
def ValueOrTerm.toValueOrTermOrStuck : ValueOrTerm → ValueOrTermOrStuck
  | .value v => .value v
  | .term t => .term t

@[simp]
theorem ValueOrTerm.toValueOrTermOrStuck_value (v : Value) :
    (ValueOrTerm.value v).toValueOrTermOrStuck = .value v := by rfl

@[simp]
theorem ValueOrTerm.toValueOrTermOrStuck_term (t : Term) :
    (ValueOrTerm.term t).toValueOrTermOrStuck = .term t := by rfl

/-- One-step reduction with one delimited continuation and one discontinuity for stuck terms
(`REDUCE2_CP`, `main.tex:1052`). -/
def reduce2C' (t : Term) (k2 : ValueOrTerm → ValueOrTermOrStuck) : ValueOrTermOrStuck :=
  match t with
  | .lit n => k2 (.value (.val n))
  | .opr t₁ op t₂ =>
    reduce2C' t₁ fun
      | .term t₁' => k2 (.term (.opr t₁' op t₂))
      | .value v₁ =>
        reduce2C' t₂ fun
          | .term t₂' => k2 (.term (.opr (termOfValue v₁) op t₂'))
          | .value v₂ =>
            match contract (.opr v₁ op v₂) with
            | .contractum t' => k2 (.term t')
            | .error s => .stuck s

/-- Top-level one-step reduction in delimited CPS with a discontinuity
(`REDUCE2_C`, `main.tex:1054`). -/
def reduce2C (t : Term) : ValueOrTermOrStuck :=
  reduce2C' t ValueOrTerm.toValueOrTermOrStuck

/-- Delimited-CPS specification of `reduce2C'` relative to `reduceD`. -/
theorem reduce2C'_spec (t : Term) (k2 : ValueOrTerm → ValueOrTermOrStuck) :
    reduce2C' t k2 =
      match reduceD t with
      | .value v => k2 (.value v)
      | .term t' => k2 (.term t')
      | .stuck s => .stuck s := by
  induction t generalizing k2 with
  | lit n => simp only [reduce2C', reduceD_lit]
  | opr t₁ op t₂ ih₁ ih₂ =>
    simp only [reduce2C', ih₁, reduceD_opr]
    cases reduceD t₁ with
    | stuck s => rfl
    | term t₁' => rfl
    | value v₁ =>
      simp only [ih₂]
      cases reduceD t₂ with
      | stuck s => rfl
      | term t₂' => rfl
      | value v₂ =>
        dsimp only
        cases contract (.opr v₁ op v₂) with
        | contractum t' => rfl
        | error s => rfl

/-- Equivalence of direct-style `reduceD` and delimited-CPS `reduce2C`
(`REDUCE_D_AND_REDUCE2_C_ARE_EQUIVALENT`, `main.tex:1072`). -/
theorem reduceD_eq_reduce2C (t : Term) : reduceD t = reduce2C t := by
  rw [reduce2C, reduce2C'_spec]
  cases reduceD t <;> rfl

/-! ### Section 5: Two Delimited Continuations and One Discontinuity -/

/-- Outcome of decomposition with two delimited continuations
(`VALUE_OR_DECOMPOSITION_KK`, `main.tex:1103`). -/
inductive ValueOrDecompositionCC : Type
  /-- The term is a value. -/
  | value : Value → ValueOrDecompositionCC
  /-- The term decomposes into a potential redex, a decomposing continuation, and a
  recomposing continuation. -/
  | decomp :
      PotentialRedex → (Value → ValueOrDecompositionCC) → (Term → Term) →
        ValueOrDecompositionCC

/-- Decomposition helper with decomposing continuation `kd` and recomposing continuation `kr`
(`DECOMPOSE_TERM_KK`, `main.tex:1118`). -/
def decomposeTermCC (t : Term) (kd : Value → ValueOrDecompositionCC) (kr : Term → Term) :
    ValueOrDecompositionCC :=
  match t with
  | .lit n => kd (.val n)
  | .opr t₁ op t₂ =>
    decomposeTermCC t₁
      (fun v₁ ↦
        decomposeTermCC t₂
          (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd kr)
          (fun t₂' ↦ kr (.opr (termOfValue v₁) op t₂')))
      (fun t₁' ↦ kr (.opr t₁' op t₂))

/-- Top-level decomposition into a value or a potential redex with two continuations
(`DECOMPOSE_KK`, `main.tex:1120`). -/
def decomposeCC (t : Term) : ValueOrDecompositionCC :=
  decomposeTermCC t .value id

@[simp]
theorem decomposeTermCC_lit (n : Nat) (kd : Value → ValueOrDecompositionCC) (kr : Term → Term) :
    decomposeTermCC (.lit n) kd kr = kd (.val n) := by rfl

/-- Unfolding equation for `decomposeTermCC` on an operation term. -/
theorem decomposeTermCC_opr (t₁ : Term) (op : Operator) (t₂ : Term)
    (kd : Value → ValueOrDecompositionCC) (kr : Term → Term) :
    decomposeTermCC (.opr t₁ op t₂) kd kr =
      decomposeTermCC t₁
        (fun v₁ ↦
          decomposeTermCC t₂
            (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd kr)
            (fun t₂' ↦ kr (.opr (termOfValue v₁) op t₂')))
        (fun t₁' ↦ kr (.opr t₁' op t₂)) := by rfl

/-- Characterization of `decomposeCC` as `decomposeTermCC` with initial continuations. -/
theorem decomposeCC_eq (t : Term) : decomposeCC t = decomposeTermCC t .value id := by rfl

private theorem thereAndBackCC_aux (t : Term) (kd : Value → ValueOrDecompositionCC)
    (kr : Term → Term)
    (hval : ∀ v v', kd v = .value v' → kr (termOfValue v) = termOfValue v')
    (hdec : ∀ v pr kd' kr',
      kd v = .decomp pr kd' kr' → kr' (termOfPotentialRedex pr) = kr (termOfValue v)) :
    (∀ v', decomposeTermCC t kd kr = .value v' → kr t = termOfValue v') ∧
    (∀ pr kd' kr',
      decomposeTermCC t kd kr = .decomp pr kd' kr' → kr' (termOfPotentialRedex pr) = kr t) := by
  induction t generalizing kd kr with
  | lit n =>
    constructor
    · intro v' h
      simpa only [termOfValue_val] using hval (.val n) v' h
    · intro pr kd' kr' h
      simpa only [termOfValue_val] using hdec (.val n) pr kd' kr' h
  | opr t₁ op t₂ ih₁ ih₂ =>
    refine ih₁ _ _ ?_ ?_
    · intro v₁ v' hv₁
      have h₂ := ih₂
        (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd kr)
        (fun t₂' ↦ kr (.opr (termOfValue v₁) op t₂'))
        (fun _ _ h ↦ nomatch h)
        (fun v₂ pr kd' kr' h ↦ by cases h; simp only [termOfPotentialRedex_opr])
      exact h₂.1 v' hv₁
    · intro v₁ pr kd' kr' hv₁
      have h₂ := ih₂
        (fun v₂ ↦ .decomp (.opr v₁ op v₂) kd kr)
        (fun t₂' ↦ kr (.opr (termOfValue v₁) op t₂'))
        (fun _ _ h ↦ nomatch h)
        (fun v₂ pr kd' kr' h ↦ by cases h; simp only [termOfPotentialRedex_opr])
      exact h₂.2 pr kd' kr' hv₁

/-- If `decomposeCC t` yields a value `v`, then `termOfValue v = t`
(`THERE_AND_BACK_KK`, value case, `main.tex:1134`). -/
theorem thereAndBackCC_value {t : Term} {v : Value} (h : decomposeCC t = .value v) :
    termOfValue v = t := by
  have haux := thereAndBackCC_aux t .value id
    (fun v₁ v' hv ↦ by cases hv; rfl)
    (fun _ _ _ _ hv ↦ nomatch hv)
  exact (haux.1 v h).symm

/-- The recomposing continuation is a left inverse of `decomposeCC`
(`THERE_AND_BACK_KK`, decomposition case, `main.tex:1134`). -/
theorem thereAndBackCC_decomp {t : Term} {pr : PotentialRedex}
    {kd : Value → ValueOrDecompositionCC} {kr : Term → Term}
    (h : decomposeCC t = .decomp pr kd kr) :
    kr (termOfPotentialRedex pr) = t := by
  have haux := thereAndBackCC_aux t .value id
    (fun v₁ v' hv ↦ by cases hv; rfl)
    (fun _ _ _ _ hv ↦ nomatch hv)
  exact haux.2 pr kd kr h

/-- One-step reduction via two-continuation decomposition (`REDUCE_KK`, `main.tex:1144`). -/
def reduceCC (t : Term) : ValueOrTermOrStuck :=
  match decomposeCC t with
  | .value v => .value v
  | .decomp pr _kd kr =>
    match contract pr with
    | .contractum t' => .term (kr t')
    | .error s => .stuck s

/-- First lemma relating `reduceD` and `decomposeTermCC`: value case
(`ABOUT_REDUCE_D_AND_DECOMPOSE_TERM_KK_VALUE`, `main.tex:1163`). -/
theorem reduceD_eq_value_decomposeTermCC {t : Term} {v : Value} (h : reduceD t = .value v)
    (kd : Value → ValueOrDecompositionCC) (kr : Term → Term) :
    decomposeTermCC t kd kr = kd v := by
  have ht : t = termOfValue v := eq_termOfValue_of_reduceD_eq_value h
  rw [ht]
  cases v
  simp only [termOfValue_val, decomposeTermCC_lit]

/-- Second lemma relating `reduceD` and `decomposeTermCC`: term case
(`ABOUT_REDUCE_D_AND_DECOMPOSE_TERM_KK_TERM`, `main.tex:1176`). -/
theorem reduceD_eq_term_decomposeTermCC {t t' : Term} (h : reduceD t = .term t')
    (kd : Value → ValueOrDecompositionCC) (kr : Term → Term) :
    ∃ pr kd' kr' c,
      decomposeTermCC t kd kr = .decomp pr kd' kr' ∧
      contract pr = .contractum c ∧
      kr' c = kr t' := by
  induction t generalizing t' kd kr with
  | lit n =>
    simp only [reduceD_lit] at h
    cases h
  | opr t₁ op t₂ ih₁ ih₂ =>
    rw [reduceD_opr] at h
    rw [decomposeTermCC_opr]
    cases h₁ : reduceD t₁ with
    | stuck s => simp only [h₁] at h; cases h
    | term t₁' =>
      simp only [h₁] at h
      cases h
      exact ih₁ h₁ _ _
    | value v₁ =>
      simp only [h₁] at h
      rw [reduceD_eq_value_decomposeTermCC h₁]
      cases h₂ : reduceD t₂ with
      | stuck s => simp only [h₂] at h; cases h
      | term t₂' =>
        simp only [h₂] at h
        cases h
        exact ih₂ h₂ _ _
      | value v₂ =>
        simp only [h₂] at h
        rw [reduceD_eq_value_decomposeTermCC h₂]
        cases hc : contract (.opr v₁ op v₂) with
        | error s => simp only [hc] at h; cases h
        | contractum c =>
          simp only [hc] at h
          cases h
          exact ⟨.opr v₁ op v₂, kd, kr, t', rfl, hc, rfl⟩

/-- Third lemma relating `reduceD` and `decomposeTermCC`: stuck case
(`ABOUT_REDUCE_D_AND_DECOMPOSE_TERM_KK_STUCK`, `main.tex:1185`). -/
theorem reduceD_eq_stuck_decomposeTermCC {t : Term} {s : String} (h : reduceD t = .stuck s)
    (kd : Value → ValueOrDecompositionCC) (kr : Term → Term) :
    ∃ pr kd' kr',
      decomposeTermCC t kd kr = .decomp pr kd' kr' ∧
      contract pr = .error s := by
  induction t generalizing kd kr with
  | lit n =>
    simp only [reduceD_lit] at h
    cases h
  | opr t₁ op t₂ ih₁ ih₂ =>
    rw [reduceD_opr] at h
    rw [decomposeTermCC_opr]
    cases h₁ : reduceD t₁ with
    | stuck s₁ =>
      simp only [h₁] at h
      cases h
      exact ih₁ h₁ _ _
    | term t₁' => simp only [h₁] at h; cases h
    | value v₁ =>
      simp only [h₁] at h
      rw [reduceD_eq_value_decomposeTermCC h₁]
      cases h₂ : reduceD t₂ with
      | stuck s₂ =>
        simp only [h₂] at h
        cases h
        exact ih₂ h₂ _ _
      | term t₂' => simp only [h₂] at h; cases h
      | value v₂ =>
        simp only [h₂] at h
        rw [reduceD_eq_value_decomposeTermCC h₂]
        cases hc : contract (.opr v₁ op v₂) with
        | contractum c => simp only [hc] at h; cases h
        | error s' =>
          simp only [hc] at h
          cases h
          exact ⟨.opr v₁ op v₂, kd, kr, rfl, hc⟩

/-- Equivalence of direct-style `reduceD` and two-continuation `reduceCC`
(`REDUCE_D_AND_REDUCE_KK_ARE_EQUIVALENT`, `main.tex:1194`). -/
theorem reduceD_eq_reduceCC (t : Term) : reduceD t = reduceCC t := by
  rw [reduceCC, decomposeCC]
  cases hr : reduceD t with
  | value v =>
    rw [reduceD_eq_value_decomposeTermCC hr]
  | term t' =>
    rcases reduceD_eq_term_decomposeTermCC hr .value id with ⟨pr, kd', kr', c, hdec, hc, hkr⟩
    simp only [hdec, hc, hkr]
    rfl
  | stuck s =>
    rcases reduceD_eq_stuck_decomposeTermCC hr .value id with ⟨pr, kd', kr', hdec, hc⟩
    simp only [hdec, hc]

/-- Normalization by iterating `reduceCC` (`NORMALIZE_KK`, `main.tex:1196`). -/
def normalizeCC : Nat → Term → Option Result
  | 0, _ => none
  | fuel + 1, t =>
    match reduceCC t with
    | .value v => some (.value v)
    | .term t' => normalizeCC fuel t'
    | .stuck s => some (.error s)

/-- Equivalence of `normalizeD` and `normalizeCC`
(`NORMALIZE_D_AND_NORMALIZE_KK_ARE_EQUIVALENT`, `main.tex:1198`). -/
theorem normalizeD_eq_normalizeCC (fuel : Nat) (t : Term) :
    normalizeD fuel t = normalizeCC fuel t := by
  induction fuel generalizing t with
  | zero => simp only [normalizeD_zero, normalizeCC]
  | succ fuel ih =>
    simp only [normalizeD_succ, normalizeCC, ← reduceD_eq_reduceCC]
    cases reduceD t with
    | value v => rfl
    | stuck s => rfl
    | term t' => exact ih t'

/-- Reduction-based iteration on two-continuation decompositions
(`ITERATE_KK_RB`, `main.tex:1212`). -/
def iterateCCRB : Nat → ValueOrDecompositionCC → Option Result
  | 0, _ => none
  | _ + 1, .value v => some (.value v)
  | fuel + 1, .decomp pr _kd kr =>
    match contract pr with
    | .contractum t' => iterateCCRB fuel (decomposeCC (kr t'))
    | .error s => some (.error s)

/-- Streamlined reduction-based normalization with two continuations
(`NORMALIZE_KK_RB`, `main.tex:1214`). -/
def normalizeCCRB (fuel : Nat) (t : Term) : Option Result :=
  iterateCCRB fuel (decomposeCC t)

@[simp]
theorem iterateCCRB_zero (vd : ValueOrDecompositionCC) : iterateCCRB 0 vd = none := by rfl

@[simp]
theorem iterateCCRB_succ_value (fuel : Nat) (v : Value) :
    iterateCCRB (fuel + 1) (.value v) = some (.value v) := by rfl

/-- Unfolding equation for `iterateCCRB` on a decomposition with positive fuel. -/
theorem iterateCCRB_succ_decomp (fuel : Nat) (pr : PotentialRedex)
    (kd : Value → ValueOrDecompositionCC) (kr : Term → Term) :
    iterateCCRB (fuel + 1) (.decomp pr kd kr) =
      match contract pr with
      | .contractum t' => iterateCCRB fuel (decomposeCC (kr t'))
      | .error s => some (.error s) := by rfl

/-- Characterization of `normalizeCCRB` in terms of `iterateCCRB` and `decomposeCC`. -/
theorem normalizeCCRB_eq (fuel : Nat) (t : Term) :
    normalizeCCRB fuel t = iterateCCRB fuel (decomposeCC t) := by rfl

/-- Equivalence of `normalizeD` and `normalizeCCRB`
(`NORMALIZE_D_AND_NORMALIZE_KK_RB_ARE_EQUIVALENT`, `main.tex:1228`). -/
theorem normalizeD_eq_normalizeCCRB (fuel : Nat) (t : Term) :
    normalizeD fuel t = normalizeCCRB fuel t := by
  induction fuel generalizing t with
  | zero => simp only [normalizeD_zero, normalizeCCRB_eq, iterateCCRB_zero]
  | succ fuel ih =>
    rw [normalizeD_succ, normalizeCCRB_eq]
    cases hr : reduceD t with
    | value v =>
      rw [decomposeCC, reduceD_eq_value_decomposeTermCC hr]
      rfl
    | stuck s =>
      rcases reduceD_eq_stuck_decomposeTermCC hr .value id with ⟨pr, kd', kr', hdec, hc⟩
      simp only [decomposeCC, hdec, iterateCCRB_succ_decomp, hc]
    | term t' =>
      rcases reduceD_eq_term_decomposeTermCC hr .value id with ⟨pr, kd', kr', c, hdec, hc, hkr⟩
      have hkr' : kr' c = t' := hkr
      simp only [decomposeCC, hdec, iterateCCRB_succ_decomp, hc, hkr']
      exact ih t'

/-- Reduction-free iteration on two-continuation decompositions
(`ITERATE_KK_RF`, `main.tex:1242`). -/
def iterateCCRF : Nat → ValueOrDecompositionCC → Option Result
  | 0, _ => none
  | _ + 1, .value v => some (.value v)
  | fuel + 1, .decomp pr kd kr =>
    match contract pr with
    | .contractum t' => iterateCCRF fuel (decomposeTermCC t' kd kr)
    | .error s => some (.error s)

/-- Reduction-free normalization with two continuations (`NORMALIZE_KK_RF`, `main.tex:1244`). -/
def normalizeCCRF (fuel : Nat) (t : Term) : Option Result :=
  iterateCCRF fuel (decomposeCC t)

@[simp]
theorem iterateCCRF_zero (vd : ValueOrDecompositionCC) : iterateCCRF 0 vd = none := by rfl

@[simp]
theorem iterateCCRF_succ_value (fuel : Nat) (v : Value) :
    iterateCCRF (fuel + 1) (.value v) = some (.value v) := by rfl

/-- Unfolding equation for `iterateCCRF` on a decomposition with positive fuel. -/
theorem iterateCCRF_succ_decomp (fuel : Nat) (pr : PotentialRedex)
    (kd : Value → ValueOrDecompositionCC) (kr : Term → Term) :
    iterateCCRF (fuel + 1) (.decomp pr kd kr) =
      match contract pr with
      | .contractum t' => iterateCCRF fuel (decomposeTermCC t' kd kr)
      | .error s => some (.error s) := by rfl

/-- Characterization of `normalizeCCRF` in terms of `iterateCCRF` and `decomposeCC`. -/
theorem normalizeCCRF_eq (fuel : Nat) (t : Term) :
    normalizeCCRF fuel t = iterateCCRF fuel (decomposeCC t) := by rfl

end Papers.arxiv_2302_10455
