module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Ruess, Natarajan Shankar,
   "Evidential Transactions with Cyberlogic", arXiv:2304.00060,
   https://arxiv.org/abs/2304.00060. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00060.Protocols
public import CslibFrontier.Crypto.Computational.Encryption.Functional

/-!
# Chapter 6 Privacy of Policies: Proof Checking, Functional Encryption, and MIFE

This module formalizes Chapter 6 of Harald Ruess and Natarajan Shankar, *Evidential Transactions
with Cyberlogic* (`arXiv:2304.00060`, `main.tex:955-1030`), building directly on `CslibFrontier`'s
`Cslib.Crypto.FE` and `Cslib.ProbComp`:

1. **Computable Proof-Term Verification (`main.tex:570-571, 690-692, 965`)**:
   - Explicit natural-deduction proof trees `ProofTerm sig ctx` and a computable `Bool`-valued
     proof checker `checkProof` (`true` = `ok`, `false` = `nok`), with soundness into Cyberlogic
     `Deriv` (`checkProof_sound`) and linear-size structural recursion (`proofTermSize`).
2. **HMO Policy Proof Checker (`main.tex:966-975`)**:
   - Concrete evidence checker `checkHMO` matching the `cases φ of HMO ▷ isHospital(x)` clause
     of `main.tex:968-975`, with soundness (`checkHMO_sound`) and completeness
     (`checkHMO_complete`).
3. **Functional Encryption Private Proof Checking (`main.tex:983-1002`)**:
   - Instantiates `Cslib.Crypto.FE.Functionality` with `proofCheckFunctionality`, proving
     correctness (`fe_proof_check_correct`, `main.tex:994`), soundness (`fe_proof_check_sound`),
     Attack Game 15.9 admissibility (`fe_proof_check_admissible_iff`), and cleartext scheme
     correctness/robustness (`fe_proof_check_cleartext_correct`, `fe_proof_check_cleartext_robust`).
4. **Incremental Policy Maintenance via Tamper-Proof Hash Log (`main.tex:1003-1010`)**:
   - Append-only `PolicyLog` mapping `Hash(Γ) ↦ key_Γ` with backward-compatibility theorem
     `policyLog_update_preserves_old_certs`.
5. **Two-Input Multi-Input Functional Encryption (`MIFE2`, `main.tex:1017-1029`)**:
   - Two-input FE over `Cslib.ProbComp` for uncurried `check(Γ, (c, φ))` with correctness
     (`mife_proof_check_correct`), soundness (`mife_proof_check_sound`), policy-agreement
     admissibility (`mife_policy_privacy_admissible_iff`), and cleartext witness
     (`mife_cleartext_correct`).

## Main definitions

- `ProofTerm`, `proofTermSize`, `checkProof`, `HMOBody`, `checkHMO`.
- `proofCheckFunctionality`, `PolicyLog`, `HashedCert`, `MIFE2`, `MIFE2.Correct`,
  `uncurriedProofCheck`, `MIFE2.cleartext`, `MIFE2.policyAdmissible`.

## Main results

- `checkProof_sound`, `checkHMO_sound`, `checkHMO_complete`.
- `fe_proof_check_correct`, `fe_proof_check_sound`, `fe_proof_check_admissible_iff`,
  `fe_proof_check_cleartext_correct`, `fe_proof_check_cleartext_robust`.
- `policyLog_update_preserves_old_certs`.
- `mife_proof_check_correct`, `mife_proof_check_sound`, `mife_cleartext_correct`,
  `mife_policy_privacy_admissible_iff`.
-/

public section

namespace Papers.arxiv_2304_00060

/-! ### Explicit Cyberlogic Proof Terms and Computable Checker (`main.tex:570-571, 965`) -/

/-- Explicit checkable natural-deduction proof trees for Cyberlogic (`main.tex:568, 965`). -/
inductive ProofTerm (sig : Signature.{0}) : List sig.SortId → Type where
  /-- Assumption lookup by 0-based index in `Γ`. -/
  | var {ctx : List sig.SortId} (idx : ℕ) : ProofTerm sig ctx
  /-- Truth introduction `⊤`. -/
  | topI {ctx : List sig.SortId} : ProofTerm sig ctx
  /-- Falsity elimination `⊥ ⇒ φ`. -/
  | botE {ctx : List sig.SortId} (p : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Conjunction introduction. -/
  | andI {ctx : List sig.SortId} (p₁ p₂ : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Left conjunction elimination (annotated with the dropped right conjunct `ψ`). -/
  | andE1 {ctx : List sig.SortId} (ψ : Formula sig ctx) (p : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Right conjunction elimination (annotated with the dropped left conjunct `φ`). -/
  | andE2 {ctx : List sig.SortId} (φ : Formula sig ctx) (p : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Left disjunction introduction. -/
  | orI1 {ctx : List sig.SortId} (p : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Right disjunction introduction. -/
  | orI2 {ctx : List sig.SortId} (p : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Disjunction elimination with branch formulas `φ, ψ`. -/
  | orE {ctx : List sig.SortId} (φ ψ : Formula sig ctx)
      (p p₁ p₂ : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Implication introduction (adds antecedent at head of `Γ`). -/
  | impI {ctx : List sig.SortId} (p : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Implication elimination (modus ponens with antecedent `φ`). -/
  | impE {ctx : List sig.SortId} (φ : Formula sig ctx)
      (pf pa : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Attestation introduction `k ▷ φ` from `φ`. -/
  | attestI {ctx : List sig.SortId} (p : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Lax monadic bind: from `k ▷ φ` and `φ ⊢ k ▷ ψ`, conclude `k ▷ ψ`. -/
  | attestBind {ctx : List sig.SortId} (k : PrincipalTerm sig ctx) (φ : Formula sig ctx)
      (p₁ p₂ : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Universal introduction (`∀ x : s, φ`). -/
  | allI {ctx : List sig.SortId} {s : sig.SortId} (p : ProofTerm sig (s :: ctx)) :
      ProofTerm sig ctx
  /-- Universal elimination (instantiate `∀ x : s, φ` with `t`). -/
  | allE {ctx : List sig.SortId} (s : sig.SortId) (φ : Formula sig (s :: ctx))
      (t : Term sig ctx s) (p : ProofTerm sig ctx) : ProofTerm sig ctx
  /-- Existential introduction (`∃ x : s, φ` with witness `t`). -/
  | exI {ctx : List sig.SortId} {s : sig.SortId} (t : Term sig ctx s) (p : ProofTerm sig ctx) :
      ProofTerm sig ctx
  /-- Existential elimination. -/
  | exE {ctx : List sig.SortId} (s : sig.SortId) (φ : Formula sig (s :: ctx))
      (p₁ : ProofTerm sig ctx) (p₂ : ProofTerm sig (s :: ctx)) : ProofTerm sig ctx

/-- Structural node count of a `ProofTerm` (`main.tex:692, 958`). -/
@[expose]
def proofTermSize {sig : Signature.{0}} {ctx : List sig.SortId} : ProofTerm sig ctx → ℕ
  | .var _ | .topI => 1
  | .botE p | .andE1 _ p | .andE2 _ p | .orI1 p | .orI2 p | .impI p | .attestI p
    | .allI p | .allE _ _ _ p | .exI _ p => 1 + proofTermSize p
  | .andI p₁ p₂ | .impE _ p₁ p₂ | .attestBind _ _ p₁ p₂ | .exE _ _ p₁ p₂ =>
      1 + proofTermSize p₁ + proofTermSize p₂
  | .orE _ _ p p₁ p₂ => 1 + proofTermSize p + proofTermSize p₁ + proofTermSize p₂

/-- Computable `Bool`-valued Cyberlogic proof checker `check_Γ(e, φ)` (`main.tex:965`), returning
`true` (`ok`) if `e` checks as a proof of `φ` under policy context `Γ`, and `false` (`nok`)
otherwise. Parameterized by a boolean formula equality predicate `eqF`. -/
@[expose]
def checkProof {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId] :
    {ctx : List sig.SortId} → List (Formula sig ctx) → ProofTerm sig ctx →
    Formula sig ctx → Bool
  | _, Γ, .var idx, φ =>
      match Γ[idx]? with
      | some ψ => eqF ψ φ
      | none => false
  | _, _, .topI, .top => true
  | _, _, .topI, _ => false
  | _, Γ, .botE p, _ => checkProof eqF Γ p .bot
  | _, Γ, .andI p₁ p₂, .and φ ψ => checkProof eqF Γ p₁ φ && checkProof eqF Γ p₂ ψ
  | _, _, .andI _ _, _ => false
  | _, Γ, .andE1 ψ p, φ => checkProof eqF Γ p (.and φ ψ)
  | _, Γ, .andE2 φ p, ψ => checkProof eqF Γ p (.and φ ψ)
  | _, Γ, .orI1 p, .or φ _ => checkProof eqF Γ p φ
  | _, _, .orI1 _, _ => false
  | _, Γ, .orI2 p, .or _ ψ => checkProof eqF Γ p ψ
  | _, _, .orI2 _, _ => false
  | _, Γ, .orE φ ψ p p₁ p₂, χ =>
      checkProof eqF Γ p (.or φ ψ) &&
        checkProof eqF (φ :: Γ) p₁ χ &&
        checkProof eqF (ψ :: Γ) p₂ χ
  | _, Γ, .impI p, .imp φ ψ => checkProof eqF (φ :: Γ) p ψ
  | _, _, .impI _, _ => false
  | _, Γ, .impE φ pf pa, ψ => checkProof eqF Γ pf (.imp φ ψ) && checkProof eqF Γ pa φ
  | _, Γ, .attestI p, .attest _ φ => checkProof eqF Γ p φ
  | _, _, .attestI _, _ => false
  | _, Γ, .attestBind k φ p₁ p₂, .attest k' ψ =>
      eqF (.attest k φ) (.attest k' φ) &&
        checkProof eqF Γ p₁ (.attest k φ) &&
        checkProof eqF (φ :: Γ) p₂ (.attest k ψ)
  | _, _, .attestBind _ _ _ _, _ => false
  | _, Γ, .allI (s := s) p, .all s' φ =>
      if h : s = s' then
        checkProof eqF (Γ.map (Formula.shift s)) p (h ▸ φ)
      else false
  | _, _, .allI _, _ => false
  | _, Γ, .allE s φ t p, ψ =>
      eqF (Formula.subst0 φ t) ψ && checkProof eqF Γ p (.all s φ)
  | _, Γ, .exI (s := s) t p, .ex s' φ =>
      if h : s = s' then
        checkProof eqF Γ p (Formula.subst0 (h ▸ φ) t)
      else false
  | _, _, .exI _ _, _ => false
  | _, Γ, .exE s φ p₁ p₂, χ =>
      checkProof eqF Γ p₁ (.ex s φ) &&
        checkProof eqF (φ :: Γ.map (Formula.shift s)) p₂ (Formula.shift s χ)

/-- Checking an assumption lookup `.var idx` against `Γ` compares `Γ[idx]?` with `φ`. -/
@[simp]
theorem checkProof_var_cons_zero {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    {ctx : List sig.SortId} (ψ : Formula sig ctx) (Γ : List (Formula sig ctx))
    (φ : Formula sig ctx) :
    checkProof eqF (ψ :: Γ) (.var 0) φ = eqF ψ φ := rfl

/-- Checking an attestation introduction `.attestI p` reduces to checking `p` against `φ`. -/
@[simp]
theorem checkProof_attestI {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    {ctx : List sig.SortId} (Γ : List (Formula sig ctx))
    (p : ProofTerm sig ctx) (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    checkProof eqF Γ (.attestI p) (.attest k φ) = checkProof eqF Γ p φ := rfl

/-- Soundness of `checkProof` into Cyberlogic `Deriv` (`main.tex:965`): whenever `eqF` faithfully
decides formula equality and `checkProof eqF Γ p φ = true`, the sequent `Γ ⊢ φ` is derivable. -/
theorem checkProof_sound {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (heqF : ∀ {ctx : List sig.SortId} (φ ψ : Formula sig ctx), eqF φ ψ = true ↔ φ = ψ)
    {ctx : List sig.SortId} (Γ : List (Formula sig ctx))
    (p : ProofTerm sig ctx) (φ : Formula sig ctx)
    (hcheck : checkProof eqF Γ p φ = true) :
    Deriv sig Γ φ := by
  induction p with
  | var idx =>
    simp only [checkProof] at hcheck
    cases hget : Γ[idx]? with
    | none => simp [hget] at hcheck
    | some ψ =>
      simp only [hget] at hcheck
      have hψφ : ψ = φ := (heqF ψ φ).mp hcheck
      subst hψφ
      exact Deriv.id ψ (List.mem_of_getElem? hget)
  | topI =>
    cases φ with
    | top => exact Deriv.topR
    | _ => simp [checkProof] at hcheck
  | botE p ih =>
    exact Deriv.cut_same (ih Γ .bot hcheck) (Deriv.botL List.mem_cons_self)
  | andI p₁ p₂ ih₁ ih₂ =>
    cases φ with
    | and φ₁ φ₂ =>
      simp only [checkProof, Bool.and_eq_true] at hcheck
      exact Deriv.andR (ih₁ Γ φ₁ hcheck.1) (ih₂ Γ φ₂ hcheck.2)
    | _ => simp [checkProof] at hcheck
  | andE1 ψ p ih =>
    exact Deriv.andE1 (ih Γ (.and φ ψ) hcheck)
  | andE2 ψ p ih =>
    exact Deriv.andE2 (ih Γ (.and ψ φ) hcheck)
  | orI1 p ih =>
    cases φ with
    | or φ₁ _ => exact Deriv.orR1 (ih Γ φ₁ hcheck)
    | _ => simp [checkProof] at hcheck
  | orI2 p ih =>
    cases φ with
    | or _ φ₂ => exact Deriv.orR2 (ih Γ φ₂ hcheck)
    | _ => simp [checkProof] at hcheck
  | orE ψ₁ ψ₂ p p₁ p₂ ih ih₁ ih₂ =>
    simp only [checkProof, Bool.and_eq_true] at hcheck
    refine Deriv.cut_same (ih Γ (.or ψ₁ ψ₂) hcheck.1.1) (Deriv.orL List.mem_cons_self ?_ ?_)
    · exact (ih₁ (ψ₁ :: Γ) φ hcheck.1.2).weaken (fun _ h ↦ by
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
    · exact (ih₂ (ψ₂ :: Γ) φ hcheck.2).weaken (fun _ h ↦ by
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
  | impI p ih =>
    cases φ with
    | imp φ₁ φ₂ => exact Deriv.impR (ih (φ₁ :: Γ) φ₂ hcheck)
    | _ => simp [checkProof] at hcheck
  | impE ψ pf pa ihf iha =>
    simp only [checkProof, Bool.and_eq_true] at hcheck
    exact Deriv.mp (ihf Γ (.imp ψ φ) hcheck.1) (iha Γ ψ hcheck.2)
  | attestI p ih =>
    cases φ with
    | attest _ ψ => exact Deriv.attestR (ih Γ ψ hcheck)
    | _ => simp [checkProof] at hcheck
  | attestBind k ψ p₁ p₂ ih₁ ih₂ =>
    cases φ with
    | attest k' ψ' =>
      simp only [checkProof, Bool.and_eq_true] at hcheck
      have hk : k = k' := (Formula.attest.inj ((heqF _ _).mp hcheck.1.1)).1
      subst hk
      refine Deriv.cut_same (ih₁ Γ (.attest k ψ) hcheck.1.2)
        (Deriv.attestL List.mem_cons_self ?_)
      exact (ih₂ (ψ :: Γ) (.attest k ψ') hcheck.2).weaken (fun _ h ↦ by
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
    | _ => simp [checkProof] at hcheck
  | @allI _ s p ih =>
    cases φ with
    | all s' ψ =>
      simp only [checkProof] at hcheck
      split_ifs at hcheck with hs
      subst hs
      exact Deriv.allR (ih (Γ.map (Formula.shift s)) ψ hcheck)
    | _ => simp [checkProof] at hcheck
  | allE s ψ t p ih =>
    simp only [checkProof, Bool.and_eq_true] at hcheck
    have hsub : Formula.subst0 ψ t = φ := (heqF _ _).mp hcheck.1
    rw [← hsub]
    exact Deriv.allE t (ih Γ (.all s ψ) hcheck.2)
  | @exI _ s t p ih =>
    cases φ with
    | ex s' ψ =>
      simp only [checkProof] at hcheck
      split_ifs at hcheck with hs
      subst hs
      exact Deriv.exR t (ih Γ (Formula.subst0 ψ t) hcheck)
    | _ => simp [checkProof] at hcheck
  | exE s ψ p₁ p₂ ih₁ ih₂ =>
    simp only [checkProof, Bool.and_eq_true] at hcheck
    refine Deriv.cut_same (ih₁ Γ (.ex s ψ) hcheck.1) (Deriv.exL List.mem_cons_self ?_)
    exact (ih₂ (ψ :: Γ.map (Formula.shift s)) (Formula.shift s φ) hcheck.2).weaken (fun _ h ↦ by
      rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))

/-- Shift assumption indices `≥ n` in a `ProofTerm` by `+1` to accommodate an inserted hypothesis
at position `n` in `Γ`. -/
@[expose]
def ProofTerm.weakenAt {sig : Signature.{0}} {ctx : List sig.SortId} (n : ℕ) :
    ProofTerm sig ctx → ProofTerm sig ctx
  | .var i => .var (if i < n then i else i + 1)
  | .topI => .topI
  | .botE p => .botE (p.weakenAt n)
  | .andI p₁ p₂ => .andI (p₁.weakenAt n) (p₂.weakenAt n)
  | .andE1 ψ p => .andE1 ψ (p.weakenAt n)
  | .andE2 φ p => .andE2 φ (p.weakenAt n)
  | .orI1 p => .orI1 (p.weakenAt n)
  | .orI2 p => .orI2 (p.weakenAt n)
  | .orE φ ψ p p₁ p₂ => .orE φ ψ (p.weakenAt n) (p₁.weakenAt (n + 1)) (p₂.weakenAt (n + 1))
  | .impI p => .impI (p.weakenAt (n + 1))
  | .impE φ pf pa => .impE φ (pf.weakenAt n) (pa.weakenAt n)
  | .attestI p => .attestI (p.weakenAt n)
  | .attestBind k φ p₁ p₂ => .attestBind k φ (p₁.weakenAt n) (p₂.weakenAt (n + 1))
  | .allI p => .allI (p.weakenAt n)
  | .allE s φ t p => .allE s φ t (p.weakenAt n)
  | .exI t p => .exI t (p.weakenAt n)
  | .exE s φ p₁ p₂ => .exE s φ (p₁.weakenAt n) (p₂.weakenAt (n + 1))

/-- Weakening invariance of `checkProof`: inserting an extra assumption `χ` after prefix `Γ₁`
preserves the checker verdict on `p.weakenAt Γ₁.length`. -/
theorem checkProof_weakenAt {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    {ctx : List sig.SortId} (p : ProofTerm sig ctx) :
    ∀ (Γ₁ Γ₂ : List (Formula sig ctx)) (χ φ : Formula sig ctx),
      checkProof eqF (Γ₁ ++ χ :: Γ₂) (p.weakenAt Γ₁.length) φ =
        checkProof eqF (Γ₁ ++ Γ₂) p φ := by
  induction p with
  | var i =>
    intro Γ₁ Γ₂ χ φ
    simp only [ProofTerm.weakenAt, checkProof]
    by_cases h : i < Γ₁.length
    · simp only [h, ite_true, List.getElem?_append_left h]
    · simp only [h, ite_false]
      have hge : Γ₁.length ≤ i := Nat.le_of_not_lt h
      have hge1 : Γ₁.length ≤ i + 1 := Nat.le_succ_of_le hge
      rw [List.getElem?_append_right hge1, List.getElem?_append_right hge]
      have hsub : i + 1 - Γ₁.length = (i - Γ₁.length) + 1 := by omega
      rw [hsub]
      rfl
  | topI => intro _ _ _ φ; cases φ <;> rfl
  | botE p ih => intro Γ₁ Γ₂ χ _; exact ih Γ₁ Γ₂ χ .bot
  | andI p₁ p₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ χ φ; cases φ <;> simp [ProofTerm.weakenAt, checkProof, ih₁, ih₂]
  | andE1 ψ p ih => intro Γ₁ Γ₂ χ φ; exact ih Γ₁ Γ₂ χ (.and φ ψ)
  | andE2 ψ p ih => intro Γ₁ Γ₂ χ φ; exact ih Γ₁ Γ₂ χ (.and ψ φ)
  | orI1 p ih => intro Γ₁ Γ₂ χ φ; cases φ <;> simp [ProofTerm.weakenAt, checkProof, ih]
  | orI2 p ih => intro Γ₁ Γ₂ χ φ; cases φ <;> simp [ProofTerm.weakenAt, checkProof, ih]
  | orE ψ₁ ψ₂ p p₁ p₂ ih ih₁ ih₂ =>
    intro Γ₁ Γ₂ χ φ
    simp only [ProofTerm.weakenAt, checkProof]
    have h₁ := ih₁ (ψ₁ :: Γ₁) Γ₂ χ φ
    have h₂ := ih₂ (ψ₂ :: Γ₁) Γ₂ χ φ
    simp only [List.length_cons, List.cons_append] at h₁ h₂
    rw [ih Γ₁ Γ₂ χ (.or ψ₁ ψ₂), h₁, h₂]
  | impI p ih =>
    intro Γ₁ Γ₂ χ φ
    cases φ with
    | imp a b => exact ih (a :: Γ₁) Γ₂ χ b
    | _ => rfl
  | impE ψ pf pa ihf iha =>
    intro Γ₁ Γ₂ χ φ
    simp only [ProofTerm.weakenAt, checkProof, ihf, iha]
  | attestI p ih => intro Γ₁ Γ₂ χ φ; cases φ <;> simp [ProofTerm.weakenAt, checkProof, ih]
  | attestBind k ψ p₁ p₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ χ φ
    cases φ with
    | attest k' ψ' =>
      simp only [ProofTerm.weakenAt, checkProof]
      have h₂ := ih₂ (ψ :: Γ₁) Γ₂ χ (.attest k ψ')
      simp only [List.length_cons, List.cons_append] at h₂
      rw [ih₁ Γ₁ Γ₂ χ (.attest k ψ), h₂]
    | _ => rfl
  | @allI _ s p ih =>
    intro Γ₁ Γ₂ χ φ
    cases φ with
    | all s' ψ =>
      simp only [ProofTerm.weakenAt, checkProof]
      split_ifs with hs
      · have hlen : (Γ₁.map (Formula.shift s)).length = Γ₁.length := List.length_map ..
        rw [List.map_append, List.map_cons, List.map_append, ← hlen]
        exact ih (Γ₁.map (Formula.shift s)) (Γ₂.map (Formula.shift s))
          (Formula.shift s χ) (hs ▸ ψ)
      · rfl
    | _ => rfl
  | allE s ψ t p ih =>
    intro Γ₁ Γ₂ χ φ
    simp only [ProofTerm.weakenAt, checkProof, ih]
  | exI t p ih =>
    intro Γ₁ Γ₂ χ φ
    cases φ with
    | ex s' ψ =>
      simp only [ProofTerm.weakenAt, checkProof]
      split_ifs with hs
      · exact ih Γ₁ Γ₂ χ (Formula.subst0 (hs ▸ ψ) t)
      · rfl
    | _ => rfl
  | exE s ψ p₁ p₂ ih₁ ih₂ =>
    intro Γ₁ Γ₂ χ φ
    simp only [ProofTerm.weakenAt, checkProof]
    rw [ih₁ Γ₁ Γ₂ χ (.ex s ψ)]
    have hlen : (ψ :: Γ₁.map (Formula.shift s)).length = Γ₁.length + 1 := by simp
    rw [List.map_append, List.map_cons, List.map_append]
    simpa only [List.cons_append, hlen] using
      congrArg (checkProof eqF (Γ₁ ++ Γ₂) p₁ (.ex s ψ) && ·)
        (ih₂ (ψ :: Γ₁.map (Formula.shift s)) (Γ₂.map (Formula.shift s))
          (Formula.shift s χ) (Formula.shift s φ))

/-- Completeness witness for proof-term checking of delegation (`delegate_sound`): given proof
terms for `DL[k → l] φ` and `l ▷ φ`, there is an explicit `ProofTerm` of `k ▷ φ` accepted by
`checkProof`. -/
theorem checkProof_delegate_sound {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (heqF : ∀ {ctx : List sig.SortId} (φ ψ : Formula sig ctx), eqF φ ψ = true ↔ φ = ψ)
    {ctx : List sig.SortId} (Γ : List (Formula sig ctx))
    (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx)
    (pDel pL : ProofTerm sig ctx)
    (hDel : checkProof eqF Γ pDel (delegate k l φ) = true)
    (hL : checkProof eqF Γ pL (.attest l φ) = true) :
    ∃ p : ProofTerm sig ctx, checkProof eqF Γ p (.attest k φ) = true := by
  refine ⟨.attestBind k (authority l φ) pDel
    (.attestI (.impE (.attest l φ) (.var 0) (pL.weakenAt 0))), ?_⟩
  have hLw : checkProof eqF (authority l φ :: Γ) (pL.weakenAt 0) (.attest l φ) = true := by
    simpa using (checkProof_weakenAt eqF pL [] Γ (authority l φ) (.attest l φ)).trans hL
  simp only [checkProof, List.getElem?_cons_zero, Bool.and_eq_true, heqF, true_and]
  exact ⟨hDel, rfl, hLw⟩

/-! ### Chapter 6 HMO Proof Checker (`main.tex:966-975`) -/

/-- Decrypted payload of an HMO hospital-certification evidence term (`main.tex:971-973`):
`hmo₁(K, x, branch, d)` where `K ∈ {A, B, C}`, `x` is the certified hospital, `branch` selects
which disjunct of `K = A ∨ K = B ∨ K = C` applies, and `d` is the sub-certificate from `K`. -/
structure HMOBody (SubCert : Type) : Type where
  /-- Constituent hospital principal `K` (`A`, `B`, or `C`). -/
  issuer : HospitalPrincipal
  /-- Target hospital `x` being certified as a hospital. -/
  target : HospitalPrincipal
  /-- Sub-certificate `d` evidencing `K ▷ isHospital(x)`. -/
  subCert : SubCert

/-- Explicit HMO evidence checker `check_{Γ(HMO)}(e, φ)` (`main.tex:968-975`): verifies that
`φ = HMO ▷ isHospital(x)`, decrypts `e` under `Pub(HMO)` to obtain `hmo₁(K, x, d)` with
`K ∈ {A, B, C}`, and delegates checking `d` for `K ▷ isHospital(x)` to `checkSub K`. -/
@[expose]
def checkHMO {Cert PK SK : Type}
    (crypto : KeyPairCrypto HospitalPrincipal (HMOBody Cert) Cert PK SK)
    (checkSub : HospitalPrincipal → Cert → HospitalPrincipal → Bool)
    (e : Cert) (target : HospitalPrincipal) : Bool :=
  match crypto.decr (crypto.pub .hmo) e with
  | some body =>
      decide (body.target = target) &&
        (decide (body.issuer = .hospA) ||
          decide (body.issuer = .hospB) ||
          decide (body.issuer = .hospC)) &&
        checkSub body.issuer body.subCert target
  | none => false

/-- Soundness of `checkHMO` into Cyberlogic `Deriv` (`main.tex:968-975`): if `Γ` contains `hmo₁`
plus hospital equality reflexivity and each constituent checker `checkSub K` is sound, then
`checkHMO crypto checkSub e x = true` entails `Γ ⊢ HMO ▷ isHospital(x)`. -/
theorem checkHMO_sound {Cert PK SK : Type}
    (crypto : KeyPairCrypto HospitalPrincipal (HMOBody Cert) Cert PK SK)
    (checkSub : HospitalPrincipal → Cert → HospitalPrincipal → Bool)
    {Γ : List (Sentence hospitalSig)}
    (hhmo : Deriv hospitalSig Γ hospHMO1)
    (hrefl : ∀ p : HospitalPrincipal,
      Deriv hospitalSig Γ (eqHospF (hospTerm p) (hospTerm p)))
    (hsubSound : ∀ K d x, checkSub K d x = true →
      Deriv hospitalSig Γ (.attest (hospTerm K) (isHospitalF (hospTerm x))))
    (e : Cert) (x : HospitalPrincipal)
    (hok : checkHMO crypto checkSub e x = true) :
    Deriv hospitalSig Γ (.attest (hospTerm .hmo) (isHospitalF (hospTerm x))) := by
  unfold checkHMO at hok
  cases hdec : crypto.decr (crypto.pub .hmo) e with
  | none => simp [hdec] at hok
  | some body =>
    simp only [hdec, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨htgt, hmem⟩, hsub⟩
    subst htgt
    have hKmem : Deriv hospitalSig Γ
        (.or (eqHospF (hospTerm body.issuer) (hospTerm .hospA))
          (.or (eqHospF (hospTerm body.issuer) (hospTerm .hospB))
               (eqHospF (hospTerm body.issuer) (hospTerm .hospC)))) := by
      rcases hmem with (hA | hB) | hC
      · rw [hA]; exact Deriv.orR1 (hrefl .hospA)
      · rw [hB]; exact Deriv.orR2 (Deriv.orR1 (hrefl .hospB))
      · rw [hC]; exact Deriv.orR2 (Deriv.orR2 (hrefl .hospC))
    exact hmo_derives_isHospital (hospTerm body.issuer) (hospTerm body.target)
      hhmo hKmem (hsubSound body.issuer body.subCert body.target hsub)

/-- Completeness of `checkHMO` on honestly signed HMO certificates (`main.tex:968-975`). -/
theorem checkHMO_complete {Cert PK SK : Type}
    (crypto : KeyPairCrypto HospitalPrincipal (HMOBody Cert) Cert PK SK)
    (checkSub : HospitalPrincipal → Cert → HospitalPrincipal → Bool)
    (K x : HospitalPrincipal) (d : Cert)
    (hK : K = .hospA ∨ K = .hospB ∨ K = .hospC)
    (hsub : checkSub K d x = true) :
    checkHMO crypto checkSub
      (crypto.encr (crypto.prv .hmo) ⟨K, x, d⟩) x = true := by
  simp only [checkHMO, crypto.decr_encr, decide_true, Bool.true_and, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨?_, hsub⟩
  rcases hK with rfl | rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl

/-- Rejection of unauthorized issuers by `checkHMO`: any HMO certificate signed for an issuer
`K ∉ {A, B, C}` fails verification (`main.tex:968-975`). -/
theorem checkHMO_reject_unauthorized {Cert PK SK : Type}
    (crypto : KeyPairCrypto HospitalPrincipal (HMOBody Cert) Cert PK SK)
    (checkSub : HospitalPrincipal → Cert → HospitalPrincipal → Bool)
    (K x : HospitalPrincipal) (d : Cert)
    (hA : K ≠ .hospA) (hB : K ≠ .hospB) (hC : K ≠ .hospC) :
    checkHMO crypto checkSub
      (crypto.encr (crypto.prv .hmo) ⟨K, x, d⟩) x = false := by
  simp [checkHMO, crypto.decr_encr, hA, hB, hC]

/-! ### Functional Encryption Private Proof Checking on `Cslib.Crypto.FE` (`main.tex:983-1002`) -/

/-- Functional encryption functionality (`Cslib.Crypto.FE.Functionality`) for Cyberlogic private
proof checking (`main.tex:988-998`): function identifier `some Γ` evaluates `checkProof eqF Γ c φ`
on message `(c, φ)`, while the null identifier `none` leaks nothing (`none`). -/
@[expose]
def proofCheckFunctionality {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId] :
    Cslib.Crypto.FE.Functionality (Option (List (Sentence sig)))
      (ProofTerm sig [] × Sentence sig) Bool where
  eval fn msg := match fn with
    | some Γ => some (checkProof eqF Γ msg.1 msg.2)
    | none => none
  null := none

/-- Evaluation of `proofCheckFunctionality` on a policy `some Γ`. -/
@[simp]
theorem proofCheckFunctionality_eval_some {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (Γ : List (Sentence sig)) (msg : ProofTerm sig [] × Sentence sig) :
    (proofCheckFunctionality eqF).eval (some Γ) msg = some (checkProof eqF Γ msg.1 msg.2) := rfl

/-- Functional-encryption proof-checking equation (`main.tex:994`):
`check_Γ(c, φ) = Decr(Prv(check_Γ), Encr(Pub(check_Γ), (c, φ)))` for every correct
`Cslib.Crypto.FE` scheme `E` over `proofCheckFunctionality eqF`. -/
theorem fe_proof_check_correct {sig : Signature.{0}} {MPK MSK SK C : Type}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (E : Cslib.Crypto.FE MPK MSK (Option (List (Sentence sig))) SK
      (ProofTerm sig [] × Sentence sig) C Bool)
    (hCorr : E.Correct (proofCheckFunctionality eqF))
    {keys : MPK × MSK} (hkeys : keys ∈ (Cslib.ProbComp.eval E.setup).support)
    (Γ : List (Sentence sig)) (c : ProofTerm sig []) (φ : Sentence sig)
    {sk : SK} (hsk : sk ∈ (Cslib.ProbComp.eval (E.keyGen keys.2 (some Γ))).support)
    {ct : C} (hct : ct ∈ (Cslib.ProbComp.eval (E.encrypt keys.1 (c, φ))).support) :
    E.decrypt sk ct = some (checkProof eqF Γ c φ) :=
  hCorr keys hkeys (some Γ) (c, φ) (checkProof eqF Γ c φ) rfl sk hsk ct hct

/-- End-to-end soundness of functional-encryption proof checking (`main.tex:994-1001`): if a
correct FE scheme decrypts an honest ciphertext of `(c, φ)` under an honest key for policy `Γ` to
`some true`, then `Γ ⊢ φ` holds in Cyberlogic. -/
theorem fe_proof_check_sound {sig : Signature.{0}} {MPK MSK SK C : Type}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (heqF : ∀ {ctx : List sig.SortId} (φ ψ : Formula sig ctx), eqF φ ψ = true ↔ φ = ψ)
    (E : Cslib.Crypto.FE MPK MSK (Option (List (Sentence sig))) SK
      (ProofTerm sig [] × Sentence sig) C Bool)
    (hCorr : E.Correct (proofCheckFunctionality eqF))
    {keys : MPK × MSK} (hkeys : keys ∈ (Cslib.ProbComp.eval E.setup).support)
    (Γ : List (Sentence sig)) (c : ProofTerm sig []) (φ : Sentence sig)
    {sk : SK} (hsk : sk ∈ (Cslib.ProbComp.eval (E.keyGen keys.2 (some Γ))).support)
    {ct : C} (hct : ct ∈ (Cslib.ProbComp.eval (E.encrypt keys.1 (c, φ))).support)
    (hok : E.decrypt sk ct = some true) :
    Deriv sig Γ φ := by
  have hcheck : checkProof eqF Γ c φ = true :=
    Option.some.inj ((fe_proof_check_correct eqF E hCorr hkeys Γ c φ hsk hct).symm.trans hok)
  exact checkProof_sound eqF heqF Γ c φ hcheck

/-- Constructive correctness witness on `Cslib.Crypto.FE.cleartext` for
`proofCheckFunctionality`. -/
theorem fe_proof_check_cleartext_correct {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId] :
    (Cslib.Crypto.FE.cleartext (proofCheckFunctionality eqF)).Correct
      (proofCheckFunctionality eqF) :=
  Cslib.Crypto.FE.cleartext_correct (proofCheckFunctionality eqF)

/-- Constructive robustness witness on `Cslib.Crypto.FE.cleartext` for
`proofCheckFunctionality`. -/
theorem fe_proof_check_cleartext_robust {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId] :
    (Cslib.Crypto.FE.cleartext (proofCheckFunctionality eqF)).Robust
      (proofCheckFunctionality eqF) :=
  Cslib.Crypto.FE.cleartext_robust (proofCheckFunctionality eqF)

/-- Attack Game 15.9 admissibility characterization for `proofCheckFunctionality`: two challenge
pairs `(c₀, φ₀)` and `(c₁, φ₁)` are admissible against queried policy keys `queried` iff every
queried policy `Γ` yields the same proof-check verdict on both pairs. -/
theorem fe_proof_check_admissible_iff {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (queried : List (Option (List (Sentence sig))))
    (pair : Cslib.Crypto.MessagePair (ProofTerm sig [] × Sentence sig)) :
    (proofCheckFunctionality eqF).admissible queried pair = true ↔
      ∀ Γ : List (Sentence sig), some Γ ∈ queried →
        checkProof eqF Γ pair.msg₀.1 pair.msg₀.2 = checkProof eqF Γ pair.msg₁.1 pair.msg₁.2 := by
  simp only [Cslib.Crypto.FE.Functionality.admissible, proofCheckFunctionality, List.all_cons,
    Bool.and_eq_true, List.all_eq_true, decide_true, true_and]
  constructor
  · intro h Γ hmem
    exact Option.some.inj (of_decide_eq_true (h (some Γ) hmem))
  · intro h f hf
    cases f with
    | none => rfl
    | some Γ => exact decide_eq_true (congrArg some (h Γ hf))

/-! ### Incremental Policy Maintenance and Tamper-Proof Hash Log (`main.tex:1003-1010`) -/

/-- A certificate tagged with the hash `policyHash = H(Γ)` of the policy under which it was
generated (`main.tex:1004`). -/
@[ext]
structure HashedCert (Hash Cert : Type) : Type where
  /-- Hash `H(Γ)` identifying the policy version. -/
  policyHash : Hash
  /-- Underlying certificate / ciphertext `c`. -/
  cert : Cert

/-- Append-only tamper-proof lookup table `H(Γ) ↦ key_Γ` for incremental policy maintenance
(`main.tex:1004-1010`). -/
@[ext]
structure PolicyLog (Hash Key : Type) : Type where
  /-- Log entries in chronological order. -/
  entries : List (Hash × Key)

namespace PolicyLog

/-- Look up the functional key associated with policy hash `h`. -/
@[expose]
def lookup {Hash Key : Type} [DecidableEq Hash] (log : PolicyLog Hash Key) (h : Hash) :
    Option Key :=
  (log.entries.find? (fun e ↦ e.1 == h)).map Prod.snd

/-- Append a new policy version `(h, k)` to the end of the tamper-proof log. -/
@[expose]
def append {Hash Key : Type} (log : PolicyLog Hash Key) (h : Hash) (k : Key) :
    PolicyLog Hash Key :=
  ⟨log.entries ++ [(h, k)]⟩

/-- Backward compatibility of incremental policy updates (`main.tex:1009-1010`): appending a new
policy `(h_new, k_new)` to `log` preserves lookup of every previously logged hash `h_old`, so
certificates issued under outdated policies remain verifiable. -/
theorem update_preserves_lookup {Hash Key : Type} [DecidableEq Hash]
    (log : PolicyLog Hash Key) (h_old h_new : Hash) (k_old k_new : Key)
    (hlook : log.lookup h_old = some k_old) :
    (log.append h_new k_new).lookup h_old = some k_old := by
  simp only [lookup, append] at hlook ⊢
  cases hfind : log.entries.find? (fun e ↦ e.1 == h_old) with
  | none => simp [hfind] at hlook
  | some e =>
    simp only [hfind, Option.map_some, Option.some.injEq] at hlook
    rw [List.find?_append, hfind]
    simp [hlook]

/-- End-to-end backward compatibility for certificate verification (`main.tex:1009-1010`): any
`HashedCert` verified against `log` remains verified after any policy update `log.append h k`. -/
theorem policyLog_update_preserves_old_certs {Hash Key Cert Output : Type} [DecidableEq Hash]
    (verify : Key → Cert → Option Output)
    (log : PolicyLog Hash Key) (hc : HashedCert Hash Cert) (out : Output)
    (h_new : Hash) (k_new : Key)
    (hver : (log.lookup hc.policyHash).bind (fun k ↦ verify k hc.cert) = some out) :
    ((log.append h_new k_new).lookup hc.policyHash).bind (fun k ↦ verify k hc.cert) = some out := by
  cases hlook : log.lookup hc.policyHash with
  | none => simp [hlook] at hver
  | some k_old =>
    rw [update_preserves_lookup log hc.policyHash h_new k_old k_new hlook]
    simpa [hlook] using hver

end PolicyLog

/-! ### Multi-Input Functional Encryption `MIFE2` (`main.tex:1017-1029`) -/

/-- Two-input multi-input functional encryption scheme (`main.tex:1017-1029`, Gordon et al. 2013,
Goldwasser et al. 2014) built on `Cslib.ProbComp`: a token `TK_f` for a binary function `f`
combined with separate encryptions `Enc(x₁)` and `Enc(x₂)` evaluates `f(x₁, x₂)` without revealing
`x₁` or `x₂`. -/
structure MIFE2 (MPK MSK Fn TK M₁ M₂ C₁ C₂ Y : Type) : Type where
  /-- Setup algorithm generating `(mpk, msk)`. -/
  setup : Cslib.ProbComp (MPK × MSK)
  /-- Token generation `TK_f` for binary function identifier `f`. -/
  keyGen : MSK → Fn → Cslib.ProbComp TK
  /-- Encryption of slot-1 input (e.g., secret policy `Γ`). -/
  encrypt₁ : MPK → M₁ → Cslib.ProbComp C₁
  /-- Encryption of slot-2 input (e.g., certificate/claim pair `(c, φ)`). -/
  encrypt₂ : MPK → M₂ → Cslib.ProbComp C₂
  /-- Deterministic joint evaluation `Dec(TK_f, c₁, c₂)`. -/
  decrypt : TK → C₁ → C₂ → Option Y

namespace MIFE2

/-- Correctness of a `MIFE2` scheme for a binary functionality `F : Fn → M₁ → M₂ → Option Y`. -/
@[expose]
def Correct {MPK MSK Fn TK M₁ M₂ C₁ C₂ Y : Type}
    (E : MIFE2 MPK MSK Fn TK M₁ M₂ C₁ C₂ Y) (F : Fn → M₁ → M₂ → Option Y) : Prop :=
  ∀ keys ∈ (Cslib.ProbComp.eval E.setup).support, ∀ f m₁ m₂ y, F f m₁ m₂ = some y →
    ∀ tk ∈ (Cslib.ProbComp.eval (E.keyGen keys.2 f)).support,
      ∀ c₁ ∈ (Cslib.ProbComp.eval (E.encrypt₁ keys.1 m₁)).support,
        ∀ c₂ ∈ (Cslib.ProbComp.eval (E.encrypt₂ keys.1 m₂)).support,
          E.decrypt tk c₁ c₂ = some y

/-- Policy-privacy admissibility for slot-1 challenge policies `m₁₀, m₁₁` against a list of
slot-2 queries `queries` and function identifier `f`: the two policies agree on every queried
slot-2 input (`main.tex:1020, 1028-1029`). -/
@[expose]
def policyAdmissible {Fn M₁ M₂ Y : Type} [DecidableEq Y]
    (F : Fn → M₁ → M₂ → Option Y) (f : Fn) (queries : List M₂) (m₁₀ m₁₁ : M₁) : Bool :=
  queries.all fun m₂ ↦ decide (F f m₁₀ m₂ = F f m₁₁ m₂)

/-- Cleartext two-input MIFE witness over `Cslib.ProbComp` (analogous to
`Cslib.Crypto.FE.cleartext`). -/
@[expose]
def cleartext {Fn M₁ M₂ Y : Type} (F : Fn → M₁ → M₂ → Option Y) :
    MIFE2 Unit Unit Fn Fn M₁ M₂ M₁ M₂ Y where
  setup := pure ((), ())
  keyGen _ f := pure f
  encrypt₁ _ m₁ := pure m₁
  encrypt₂ _ m₂ := pure m₂
  decrypt f c₁ c₂ := F f c₁ c₂

/-- Setup of `MIFE2.cleartext F` deterministically yields `((), ())`. -/
@[simp]
theorem cleartext_setup {Fn M₁ M₂ Y : Type} (F : Fn → M₁ → M₂ → Option Y) :
    (MIFE2.cleartext F).setup = pure ((), ()) := rfl

/-- Token generation of `MIFE2.cleartext F` deterministically returns `f`. -/
@[simp]
theorem cleartext_keyGen {Fn M₁ M₂ Y : Type} (F : Fn → M₁ → M₂ → Option Y) (msk : Unit) (f : Fn) :
    (MIFE2.cleartext F).keyGen msk f = pure f := rfl

/-- Slot-1 encryption of `MIFE2.cleartext F` deterministically returns `m₁`. -/
@[simp]
theorem cleartext_encrypt₁ {Fn M₁ M₂ Y : Type} (F : Fn → M₁ → M₂ → Option Y)
    (mpk : Unit) (m₁ : M₁) :
    (MIFE2.cleartext F).encrypt₁ mpk m₁ = pure m₁ := rfl

/-- Slot-2 encryption of `MIFE2.cleartext F` deterministically returns `m₂`. -/
@[simp]
theorem cleartext_encrypt₂ {Fn M₁ M₂ Y : Type} (F : Fn → M₁ → M₂ → Option Y)
    (mpk : Unit) (m₂ : M₂) :
    (MIFE2.cleartext F).encrypt₂ mpk m₂ = pure m₂ := rfl

/-- Decryption of `MIFE2.cleartext F` evaluates `F f c₁ c₂`. -/
@[simp]
theorem cleartext_decrypt {Fn M₁ M₂ Y : Type} (F : Fn → M₁ → M₂ → Option Y)
    (f : Fn) (c₁ : M₁) (c₂ : M₂) :
    (MIFE2.cleartext F).decrypt f c₁ c₂ = F f c₁ c₂ := rfl

/-- `MIFE2.cleartext F` is correct for every binary functionality `F`. -/
theorem cleartext_correct {Fn M₁ M₂ Y : Type} (F : Fn → M₁ → M₂ → Option Y) :
    (MIFE2.cleartext F).Correct F := by
  intro keys _ f m₁ m₂ y hy tk htk c₁ hc₁ c₂ hc₂
  simp only [cleartext, Cslib.ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at htk hc₁ hc₂
  exact htk ▸ hc₁ ▸ hc₂ ▸ hy

end MIFE2

/-- Uncurried binary proof-checking functionality `check(Γ, (c, φ))` (`main.tex:1021`): takes a
single public function identifier `()` (`Unit`), secret policy `Γ` in slot 1, and certificate/claim
`(c, φ)` in slot 2. -/
@[expose]
def uncurriedProofCheck {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId] :
    Unit → List (Sentence sig) → (ProofTerm sig [] × Sentence sig) → Option Bool :=
  fun _ Γ msg ↦ some (checkProof eqF Γ msg.1 msg.2)

/-- Correctness of MIFE private proof checking (`main.tex:1021-1029`): with a single public token
`tk` for `check` and a single encrypted policy `ct_Γ` for `Γ`, evaluating `decrypt tk ct_Γ ct_m` on
any separately encrypted claim `(c, φ)` yields `some (checkProof eqF Γ c φ)`. -/
theorem mife_proof_check_correct {sig : Signature.{0}}
    {MPK MSK TK C₁ C₂ : Type}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (E : MIFE2 MPK MSK Unit TK (List (Sentence sig)) (ProofTerm sig [] × Sentence sig) C₁ C₂ Bool)
    (hCorr : E.Correct (uncurriedProofCheck eqF))
    {keys : MPK × MSK} (hkeys : keys ∈ (Cslib.ProbComp.eval E.setup).support)
    {tk : TK} (htk : tk ∈ (Cslib.ProbComp.eval (E.keyGen keys.2 ())).support)
    (Γ : List (Sentence sig))
    {ctΓ : C₁} (hctΓ : ctΓ ∈ (Cslib.ProbComp.eval (E.encrypt₁ keys.1 Γ)).support)
    (c : ProofTerm sig []) (φ : Sentence sig)
    {ctm : C₂} (hctm : ctm ∈ (Cslib.ProbComp.eval (E.encrypt₂ keys.1 (c, φ))).support) :
    E.decrypt tk ctΓ ctm = some (checkProof eqF Γ c φ) :=
  hCorr keys hkeys () Γ (c, φ) (checkProof eqF Γ c φ) rfl tk htk ctΓ hctΓ ctm hctm

/-- End-to-end Cyberlogic soundness of MIFE proof checking (`main.tex:1021-1029`): whenever `E` is
correct for `uncurriedProofCheck eqF` and `E.decrypt tk ctΓ ctm = some true`, `Γ ⊢ φ` holds. -/
theorem mife_proof_check_sound {sig : Signature.{0}}
    {MPK MSK TK C₁ C₂ : Type}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (heqF : ∀ {ctx : List sig.SortId} (φ ψ : Formula sig ctx), eqF φ ψ = true ↔ φ = ψ)
    (E : MIFE2 MPK MSK Unit TK (List (Sentence sig)) (ProofTerm sig [] × Sentence sig) C₁ C₂ Bool)
    (hCorr : E.Correct (uncurriedProofCheck eqF))
    {keys : MPK × MSK} (hkeys : keys ∈ (Cslib.ProbComp.eval E.setup).support)
    {tk : TK} (htk : tk ∈ (Cslib.ProbComp.eval (E.keyGen keys.2 ())).support)
    (Γ : List (Sentence sig))
    {ctΓ : C₁} (hctΓ : ctΓ ∈ (Cslib.ProbComp.eval (E.encrypt₁ keys.1 Γ)).support)
    (c : ProofTerm sig []) (φ : Sentence sig)
    {ctm : C₂} (hctm : ctm ∈ (Cslib.ProbComp.eval (E.encrypt₂ keys.1 (c, φ))).support)
    (hok : E.decrypt tk ctΓ ctm = some true) :
    Deriv sig Γ φ := by
  have hcheck : checkProof eqF Γ c φ = true :=
    Option.some.inj ((mife_proof_check_correct eqF E hCorr hkeys htk Γ hctΓ c φ hctm).symm.trans
      hok)
  exact checkProof_sound eqF heqF Γ c φ hcheck

/-- Policy-privacy admissibility characterization for MIFE proof checking (`main.tex:1028-1029`):
two secret policies `Γ₀, Γ₁` are admissible against queries `qs` iff they return identical
proof-checking verdicts on every `(c, φ) ∈ qs`. -/
theorem mife_policy_privacy_admissible_iff {sig : Signature.{0}}
    (eqF : ∀ {ctx : List sig.SortId}, Formula sig ctx → Formula sig ctx → Bool)
    [DecidableEq sig.SortId]
    (qs : List (ProofTerm sig [] × Sentence sig))
    (Γ₀ Γ₁ : List (Sentence sig)) :
    MIFE2.policyAdmissible (uncurriedProofCheck eqF) () qs Γ₀ Γ₁ = true ↔
      ∀ q ∈ qs, checkProof eqF Γ₀ q.1 q.2 = checkProof eqF Γ₁ q.1 q.2 := by
  simp only [MIFE2.policyAdmissible, uncurriedProofCheck, List.all_eq_true, decide_eq_true_eq,
    Option.some.injEq]

end Papers.arxiv_2304_00060
