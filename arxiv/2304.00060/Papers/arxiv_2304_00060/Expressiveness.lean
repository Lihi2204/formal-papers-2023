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

public import Papers.arxiv_2304_00060.NonDerivability
public import Papers.arxiv_2304_00060.Realizability
import Mathlib.Tactic.FinCases

/-!
# Chapter 4 Expressiveness: Delegation, Timed Attestation, Revocation, and Nonces

This module formalizes Sections 4.1–4.4 of Harald Ruess and Natarajan Shankar, *Evidential
Transactions with Cyberlogic* (`arXiv:2304.00060`, `main.tex:705-830`), demonstrating how
authorization, direct/indirect/iterated delegation, timed attestation, temporal and Allen interval
operators, certificate revocation, and nonce freshness are encoded inside core Cyberlogic.

## Main definitions

- `authority`, `delegate`, `indirectDelegate`, `iteratedDelegate` (§4.1, `main.tex:714-737`).
- `TimedConfig`, `past`, `future`, `curr`, `attestAfter`, `attestBeforeTime`, `attestAtTime`,
  `eventuallyAttest`, `globallyAttestInterval`, `TimeInterval`, `allenBefore`, `allenAfter`,
  `allenDuring`, `allenOverlaps` (§4.2, `main.tex:742-792`).
- `freshAuthority`, `revocableDelegate` (§4.3, `main.tex:795-812`).
- `NonceConfig`, `nonceAttest`, `nonceUniqueness` (§4.4, `main.tex:813-830`).

## Main results

- `authority_sound`, `delegate_sound`, `delegate_authority`, `delegate_trans`,
  `delegate_iff_indirectDelegate`, `iteratedDelegate_chain_sound`,
  `not_derivable_delegate_symm`, `not_derivable_delegate_implies_authority`.
- `past_disjoint_future`, `curr_disjoint_future`, `curr_disjoint_past`, `curr_unique`,
  `past_mono_left`, `future_mono_right`, `attestBeforeTime_of_trustedTimeSource`,
  `allenBefore_iff_allenAfter_swap`, `allenBefore_trans`, `allenDuring_trans`,
  `globallyAttestInterval_of_during`.
- `revocableDelegate_sound`, `not_derivable_revocableDelegate_without_notRevoked`,
  `not_derivable_revocableDelegate_without_lt`.
- `nonce_distinct_of_time_ne`, `nonce_time_eq_of_eq_sem`.
-/

public section

namespace Papers.arxiv_2304_00060

universe u

/-! ### Section 4.1: Authorization and Delegation (`main.tex:708-740`) -/

/-- Authority of principal `k` over formula `φ` (`main.tex:714`): `(k ▷ φ) ⇒ φ`. -/
@[expose]
def authority {sig : Signature.{u}} {ctx : List sig.SortId}
    (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) : Formula sig ctx :=
  .imp (.attest k φ) φ

/-- Direct delegation of authority over `φ` from `k` to `l` (`main.tex:725-728`):
`DL[k → l] φ := k ▷ ((l ▷ φ) ⇒ φ)`. -/
@[expose]
def delegate {sig : Signature.{u}} {ctx : List sig.SortId}
    (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx) : Formula sig ctx :=
  .attest k (authority l φ)

/-- Indirect delegation from `k` to `l` over `φ` (`main.tex:735`):
`k ▷ (∀ M : Principal, (M ▷ φ) ⇒ (l ▷ ((M ▷ φ) ⇒ φ)) ⇒ φ)`. -/
@[expose]
def indirectDelegate {sig : Signature.{u}} {ctx : List sig.SortId}
    (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx) : Formula sig ctx :=
  .attest k (.all sig.principalSort
    (.imp (.attest (.var .zero) (Formula.shift sig.principalSort φ))
      (.imp (delegate (Term.shift sig.principalSort l) (.var .zero)
              (Formula.shift sig.principalSort φ))
            (Formula.shift sig.principalSort φ))))

/-- Finite-depth iterated indirect delegation (`main.tex:737`): depth `0` is direct delegation
`DL[k → l] φ`, and depth `n + 1` wraps depth `n` inside a universal principal quantifier. -/
@[expose]
def iteratedDelegate {sig : Signature.{u}} :
    ℕ → {ctx : List sig.SortId} → PrincipalTerm sig ctx → PrincipalTerm sig ctx →
    Formula sig ctx → Formula sig ctx
  | 0, _, k, l, φ => delegate k l φ
  | n + 1, _, k, l, φ =>
      .attest k (.all sig.principalSort
        (.imp (.attest (.var .zero) (Formula.shift sig.principalSort φ))
          (.imp (iteratedDelegate n (Term.shift sig.principalSort l) (.var .zero)
                  (Formula.shift sig.principalSort φ))
                (Formula.shift sig.principalSort φ))))

/-- Authority elimination (`main.tex:714`): if `k` has authority over `φ` and `k ▷ φ`, then `φ`. -/
theorem authority_sound {sig : Signature.{u}} {ctx : List sig.SortId}
    {Γ : List (Formula sig ctx)} {k : PrincipalTerm sig ctx} {φ : Formula sig ctx}
    (hauth : Deriv sig Γ (authority k φ)) (hatt : Deriv sig Γ (.attest k φ)) :
    Deriv sig Γ φ :=
  Deriv.mp hauth hatt

/-- Direct delegation soundness (`main.tex:725-728`): from `DL[k → l] φ` and `l ▷ φ`, derive
`k ▷ φ`. -/
theorem delegate_sound {sig : Signature.{u}} {ctx : List sig.SortId}
    {Γ : List (Formula sig ctx)} {k l : PrincipalTerm sig ctx} {φ : Formula sig ctx}
    (hdel : Deriv sig Γ (delegate k l φ)) (hl : Deriv sig Γ (.attest l φ)) :
    Deriv sig Γ (.attest k φ) := by
  refine Deriv.cut_same hdel (Deriv.attestL List.mem_cons_self ?_)
  refine Deriv.impL List.mem_cons_self ?_ (Deriv.attestR (Deriv.id φ List.mem_cons_self))
  exact hl.weaken (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))

/-- Top-level certification authority soundness (`main.tex:718-722`): if `ca` has authority over
`authority l φ`, delegates `φ` to `l`, and `l ▷ φ`, then `φ` holds unconditionally. -/
theorem delegate_authority {sig : Signature.{u}} {ctx : List sig.SortId}
    {Γ : List (Formula sig ctx)} {ca l : PrincipalTerm sig ctx} {φ : Formula sig ctx}
    (hca : Deriv sig Γ (authority ca (authority l φ)))
    (hdel : Deriv sig Γ (delegate ca l φ))
    (hl : Deriv sig Γ (.attest l φ)) :
    Deriv sig Γ φ :=
  authority_sound (authority_sound hca hdel) hl

/-- Direct delegation is transitive in core Cyberlogic (`main.tex:732-740`): from `DL[k → l] φ` and
`DL[l → m] φ`, derive `DL[k → m] φ`. -/
theorem delegate_trans {sig : Signature.{u}} {ctx : List sig.SortId}
    {Γ : List (Formula sig ctx)} {k l m : PrincipalTerm sig ctx} {φ : Formula sig ctx}
    (hkl : Deriv sig Γ (delegate k l φ)) (hlm : Deriv sig Γ (delegate l m φ)) :
    Deriv sig Γ (delegate k m φ) := by
  refine Deriv.cut_same hkl (Deriv.attestL List.mem_cons_self ?_)
  refine Deriv.attestR (Deriv.impR ?_)
  refine Deriv.impL (List.mem_cons_of_mem _ List.mem_cons_self) ?_
    (Deriv.id φ List.mem_cons_self)
  refine delegate_sound
    (hlm.weaken (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ h))))
    (Deriv.id (.attest m φ) List.mem_cons_self)

/-- Helper: substituting a principal term `m` into the body of `indirectDelegate` yields the
expected instance `(m ▷ φ) ⇒ (DL[l → m] φ) ⇒ φ`. -/
private lemma subst0_indirectDelegate_body {sig : Signature.{u}} {ctx : List sig.SortId}
    (l m : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Formula.subst0
      (.imp (.attest (.var .zero) (Formula.shift sig.principalSort φ))
        (.imp (delegate (Term.shift sig.principalSort l) (.var .zero)
                (Formula.shift sig.principalSort φ))
              (Formula.shift sig.principalSort φ))) m =
    .imp (.attest m φ) (.imp (delegate l m φ) φ) := by
  have hφ : Formula.subst (Subst.single m) (Formula.shift sig.principalSort φ) = φ :=
    Formula.subst0_shift φ m
  have hl : Term.subst (Subst.single m) (Term.shift sig.principalSort l) = l :=
    Term.subst0_shift l m
  change Formula.subst (Subst.single m) _ = _
  simp only [delegate, authority, Formula.subst_imp, Formula.subst_attest, hφ, hl]
  rfl

/-- Indirect delegation soundness (`main.tex:735`): from `indirectDelegate k l φ`, `DL[l → m] φ`,
and `m ▷ φ`, derive `k ▷ φ`. -/
theorem indirectDelegate_sound {sig : Signature.{u}} {ctx : List sig.SortId}
    {Γ : List (Formula sig ctx)} {k l m : PrincipalTerm sig ctx} {φ : Formula sig ctx}
    (hind : Deriv sig Γ (indirectDelegate k l φ))
    (hlm : Deriv sig Γ (delegate l m φ))
    (hm : Deriv sig Γ (.attest m φ)) :
    Deriv sig Γ (.attest k φ) := by
  refine Deriv.cut_same hind (Deriv.attestL List.mem_cons_self ?_)
  refine Deriv.attestR ?_
  have hall := Deriv.allE m (Deriv.id _ (List.mem_cons_self (a := Formula.all sig.principalSort
    (.imp (.attest (.var .zero) (Formula.shift sig.principalSort φ))
      (.imp (delegate (Term.shift sig.principalSort l) (.var .zero)
              (Formula.shift sig.principalSort φ))
            (Formula.shift sig.principalSort φ)))) (l := indirectDelegate k l φ :: Γ)))
  rw [subst0_indirectDelegate_body l m φ] at hall
  have h1 := Deriv.mp hall (hm.weaken (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  exact Deriv.mp h1 (hlm.weaken (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))

/-- Direct delegation implies indirect delegation (`main.tex:735`). -/
theorem delegate_imp_indirectDelegate {sig : Signature.{u}} {ctx : List sig.SortId}
    (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Deriv sig ([] : List (Formula sig ctx))
      (.imp (delegate k l φ) (indirectDelegate k l φ)) := by
  refine Deriv.impR (Deriv.attestL List.mem_cons_self ?_)
  refine Deriv.attestR (Deriv.allR (Deriv.impR (Deriv.impR ?_)))
  have hshift :
      Formula.shift sig.principalSort (authority l φ) ∈
        delegate (Term.shift sig.principalSort l) (.var .zero)
          (Formula.shift sig.principalSort φ) ::
        Formula.attest (.var .zero) (Formula.shift sig.principalSort φ) ::
        List.map (Formula.shift sig.principalSort) [authority l φ, delegate k l φ] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine Deriv.impL hshift ?_ (Deriv.id _ List.mem_cons_self)
  exact delegate_sound (Deriv.id _ List.mem_cons_self)
    (Deriv.id _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Indirect delegation implies direct delegation (`main.tex:735`) by instantiating `M := l` and
using `(l ▷ φ) ⊢ l ▷ ((l ▷ φ) ⇒ φ)`. -/
theorem indirectDelegate_imp_delegate {sig : Signature.{u}} {ctx : List sig.SortId}
    (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Deriv sig ([] : List (Formula sig ctx))
      (.imp (indirectDelegate k l φ) (delegate k l φ)) := by
  refine Deriv.impR (Deriv.attestL List.mem_cons_self ?_)
  refine Deriv.attestR (Deriv.impR ?_)
  let body := Formula.all sig.principalSort
    (.imp (.attest (.var .zero) (Formula.shift sig.principalSort φ))
      (.imp (delegate (Term.shift sig.principalSort l) (.var .zero)
              (Formula.shift sig.principalSort φ))
            (Formula.shift sig.principalSort φ)))
  have hall := Deriv.allE l (Deriv.id body
    (List.mem_cons_of_mem (.attest l φ) (List.mem_cons_self (l := [indirectDelegate k l φ]))))
  rw [subst0_indirectDelegate_body l l φ] at hall
  have hll : Deriv sig [Formula.attest l φ, body, indirectDelegate k l φ] (delegate l l φ) :=
    Deriv.attestL List.mem_cons_self
      (Deriv.attestR (Deriv.impR (Deriv.id φ (List.mem_cons_of_mem _ List.mem_cons_self))))
  exact Deriv.mp (Deriv.mp hall (Deriv.id _ List.mem_cons_self)) hll

/-- Direct and indirect delegation are logically equivalent in core Cyberlogic. -/
theorem delegate_iff_indirectDelegate {sig : Signature.{u}} {ctx : List sig.SortId}
    (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Deriv sig ([] : List (Formula sig ctx))
      (Formula.iff (delegate k l φ) (indirectDelegate k l φ)) :=
  Deriv.andR (delegate_imp_indirectDelegate k l φ) (indirectDelegate_imp_delegate k l φ)

/-- Simultaneous substitution distributes over direct delegation `delegate`. -/
@[simp]
theorem delegate_subst {sig : Signature.{u}} {ctx ctx' : List sig.SortId}
    (σ : Subst sig ctx ctx') (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Formula.subst σ (delegate k l φ) =
      delegate (Term.subst σ k) (Term.subst σ l) (Formula.subst σ φ) := rfl

/-- Lifting a substitution commutes with term shifting. -/
private lemma term_subst_lift_shift {sig : Signature.{u}} (s : sig.SortId)
    {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx') {t : sig.SortId}
    (e : Term sig ctx t) :
    Term.subst (Subst.lift s σ) (Term.shift s e) = Term.shift s (Term.subst σ e) := by
  change Term.subst (Subst.lift s σ) (Term.rename (Renaming.shift s) e) =
    Term.rename (Renaming.shift s) (Term.subst σ e)
  rw [← Term.subst_ofRenaming, Term.subst_comp, ← Term.subst_ofRenaming, Term.subst_comp]
  congr 1; ext _ v
  simp only [Subst.comp_toFun, Subst.ofRenaming_toFun, Renaming.shift_toFun,
    Subst.lift_toFun_succ, Term.subst_var, Term.subst_ofRenaming]
  rfl

/-- Substitution commutes with `iteratedDelegate n`. -/
private lemma subst_iteratedDelegate {sig : Signature.{u}} (n : ℕ)
    {ctx ctx' : List sig.SortId} (σ : Subst sig ctx ctx')
    (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Formula.subst σ (iteratedDelegate n k l φ) =
      iteratedDelegate n (Term.subst σ k) (Term.subst σ l) (Formula.subst σ φ) := by
  induction n generalizing ctx ctx' with
  | zero => rfl
  | succ n ih =>
    simp only [iteratedDelegate, Formula.subst_attest, Formula.subst_all, Formula.subst_imp,
      Formula.subst_lift_shift sig.principalSort σ φ,
      term_subst_lift_shift sig.principalSort σ l, ih]
    rfl

/-- Every finite depth `n` of iterated indirect delegation is logically equivalent to direct
delegation `delegate k l φ` (`main.tex:737`). -/
theorem iteratedDelegate_iff_delegate {sig : Signature.{u}} (n : ℕ) {ctx : List sig.SortId}
    (k l : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Deriv sig ([] : List (Formula sig ctx))
      (Formula.iff (iteratedDelegate n k l φ) (delegate k l φ)) := by
  induction n generalizing ctx with
  | zero =>
    exact Deriv.andR (Deriv.impR (Deriv.id _ List.mem_cons_self))
      (Deriv.impR (Deriv.id _ List.mem_cons_self))
  | succ n ih =>
    refine Deriv.andR ?_ ?_
    · refine Deriv.impR (Deriv.attestL List.mem_cons_self ?_)
      refine Deriv.attestR (Deriv.impR ?_)
      let body := Formula.all sig.principalSort
        (.imp (.attest (.var .zero) (Formula.shift sig.principalSort φ))
          (.imp (iteratedDelegate n (Term.shift sig.principalSort l) (.var .zero)
                  (Formula.shift sig.principalSort φ))
                (Formula.shift sig.principalSort φ)))
      have hall := Deriv.allE l (Deriv.id body
        (List.mem_cons_of_mem (.attest l φ)
          (List.mem_cons_self (l := [iteratedDelegate (n + 1) k l φ]))))
      have hsub : Formula.subst0
          (.imp (.attest (.var .zero) (Formula.shift sig.principalSort φ))
            (.imp (iteratedDelegate n (Term.shift sig.principalSort l) (.var .zero)
                    (Formula.shift sig.principalSort φ))
                  (Formula.shift sig.principalSort φ))) l =
          .imp (.attest l φ) (.imp (iteratedDelegate n l l φ) φ) := by
        have hφ : Formula.subst (Subst.single l) (Formula.shift sig.principalSort φ) = φ :=
          Formula.subst0_shift φ l
        have hl : Term.subst (Subst.single l) (Term.shift sig.principalSort l) = l :=
          Term.subst0_shift l l
        change Formula.subst (Subst.single l) _ = _
        simp only [Formula.subst_imp, Formula.subst_attest, subst_iteratedDelegate, hφ, hl]
        rfl
      rw [hsub] at hall
      have hll : Deriv sig [Formula.attest l φ, body, iteratedDelegate (n + 1) k l φ]
          (delegate l l φ) :=
        Deriv.attestL List.mem_cons_self
          (Deriv.attestR (Deriv.impR (Deriv.id φ (List.mem_cons_of_mem _ List.mem_cons_self))))
      have hllIter : Deriv sig [Formula.attest l φ, body, iteratedDelegate (n + 1) k l φ]
          (iteratedDelegate n l l φ) :=
        Deriv.mp ((Deriv.andE2 (ih l l φ)).weaken (fun _ h ↦ absurd h List.not_mem_nil)) hll
      exact Deriv.mp (Deriv.mp hall (Deriv.id _ List.mem_cons_self)) hllIter
    · refine Deriv.impR (Deriv.attestL List.mem_cons_self ?_)
      refine Deriv.attestR (Deriv.allR (Deriv.impR (Deriv.impR ?_)))
      have hshift :
          Formula.shift sig.principalSort (authority l φ) ∈
            iteratedDelegate n (Term.shift sig.principalSort l) (.var .zero)
              (Formula.shift sig.principalSort φ) ::
            Formula.attest (.var .zero) (Formula.shift sig.principalSort φ) ::
            List.map (Formula.shift sig.principalSort) [authority l φ, delegate k l φ] :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine Deriv.impL hshift ?_ (Deriv.id _ List.mem_cons_self)
      refine delegate_sound
        (Deriv.mp ((Deriv.andE1 (ih (Term.shift sig.principalSort l) (.var .zero)
          (Formula.shift sig.principalSort φ))).weaken (fun _ h ↦ absurd h List.not_mem_nil))
          (Deriv.id _ List.mem_cons_self))
        (Deriv.id _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Soundness of an arbitrary-length delegation chain (`main.tex:732-737`): given principals
`K 0, K 1, …, K (n + 1)` where each step `i` holds `iteratedDelegate (depths i) (K i) (K (i+1)) φ`
and the leaf principal `K (n + 1)` attests `φ`, the root principal `K 0` derives `K 0 ▷ φ`. -/
theorem iteratedDelegate_chain_sound {sig : Signature.{u}} {ctx : List sig.SortId}
    {Γ : List (Formula sig ctx)} {φ : Formula sig ctx} :
    ∀ (n : ℕ) (K : Fin (n + 1) → PrincipalTerm sig ctx) (depths : Fin n → ℕ),
      (∀ i : Fin n, Deriv sig Γ (iteratedDelegate (depths i) (K i.castSucc) (K i.succ) φ)) →
      Deriv sig Γ (.attest (K (Fin.last n)) φ) →
      Deriv sig Γ (.attest (K 0) φ)
  | 0, _, _, _, hlast => hlast
  | n + 1, K, depths, hchain, hlast => by
    have htail : Deriv sig Γ (.attest (K (Fin.succ 0)) φ) :=
      iteratedDelegate_chain_sound n (fun j ↦ K j.succ) (fun j ↦ depths j.succ)
        (fun j ↦ hchain j.succ) hlast
    have hdel0 : Deriv sig Γ (delegate (K 0) (K (Fin.succ 0)) φ) :=
      Deriv.mp ((Deriv.andE1 (iteratedDelegate_iff_delegate (depths 0) (K 0)
        (K (Fin.succ 0)) φ)).weaken (fun _ h ↦ absurd h List.not_mem_nil)) (hchain 0)
    exact delegate_sound hdel0 htail

/-- Helper single-world Kripke model over `testSig P` with all propositions false and custom
`attestWorlds`. -/
private def mkUnitTestModel {P : Type} (attest : P → Set Unit) :
    KripkeModel.{0, 0} (testSig P) where
  World := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  Dom
    | .principal => P
    | .elem => Unit
  ExistsAt _ _ _ := True
  existsAt_mono _ _ := trivial
  constInterp {s} c := match s, c with | .principal, k => k | .elem, _ => ()
  const_existsAt _ {_} _ := trivial
  funcInterp f := nomatch f
  func_existsAt _ {_ _ _} f _ _ := nomatch f
  relInterp _ {_ _} _ _ := False
  rel_mono _ _ _ h := h
  attestWorlds := attest
  knowRel _ _ _ := True
  knowRel_of_le _ := trivial
  knowRel_trans _ _ := trivial
  knowRel_anti _ h := h
  existsAt_of_knowRel _ _ := trivial

/-- Delegation does not grant unconditional authority (`main.tex:718-722`): without `authority K`,
`DL[K → L] p ⊬ (L ▷ p) ⇒ p`. -/
theorem not_derivable_delegate_implies_authority {P : Type} (K L : P) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (delegate (testPrincipal K) (testPrincipal L) testP)
              (authority (testPrincipal L) testP)) := by
  intro hd
  let M := mkUnitTestModel (P := P) (fun _ ↦ ∅)
  have hval := M.soundness hd () M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  exact hval () trivial (fun _ _ hv ↦ False.elim hv) () trivial (fun _ _ hv ↦ False.elim hv)

/-- Direct delegation is not symmetric (`main.tex:725`): for distinct principals `K ≠ L`,
`DL[K → L] p ⊬ DL[L → K] p`. -/
theorem not_derivable_delegate_symm {P : Type} {K L : P} (hne : K ≠ L) :
    ¬ Deriv (testSig P) ([] : List (Sentence (testSig P)))
        (.imp (delegate (testPrincipal K) (testPrincipal L) testP)
              (delegate (testPrincipal L) (testPrincipal K) testP)) := by
  classical
  intro hd
  let M := mkUnitTestModel (P := P) (fun p ↦ if p = L then Set.univ else ∅)
  have hEval : ∀ k : P, M.evalTerm M.envNil (testPrincipal k) = k := fun _ ↦ rfl
  have hval := M.soundness hd () M.envNil (fun v ↦ nomatch v) (fun _ h ↦ absurd h List.not_mem_nil)
  have hlhs : M.Sat () M.envNil (delegate (testPrincipal K) (testPrincipal L) testP) := by
    intro _ _ hv
    rw [hEval] at hv
    simp only [M, mkUnitTestModel, hne, ite_false] at hv
    exact False.elim hv
  have hL : () ∈ M.attestWorlds (M.evalTerm M.envNil (testPrincipal L)) := by
    rw [hEval]; simp only [M, mkUnitTestModel, ite_true]; trivial
  exact hval () trivial hlhs () trivial hL () trivial (fun _ _ hv ↦ by
    rw [hEval] at hv
    simp only [M, mkUnitTestModel, hne, ite_false] at hv
    exact False.elim hv)

/-! ### Section 4.2: Timed Attestation, Temporal & Allen Operators (`main.tex:742-793`) -/

/-- Signature symbols for timed attestation (`main.tex:745-792`): a `Time` sort, a trusted time
source `T`, unary `time(t)`, and binary order/equality predicates `<`, `≤`, `=`. -/
@[ext]
structure TimedConfig (sig : Signature.{u}) : Type u where
  /-- Sort of time instants (`Time`). -/
  timeSort : sig.SortId
  /-- Trusted time source principal `T`. -/
  timeSource : sig.Const sig.principalSort
  /-- Unary predicate `time(t)` certifying that time `t` has elapsed. -/
  timeRel : sig.Rel 1 (fun _ ↦ timeSort)
  /-- Strict linear order `<` on `Time`. -/
  ltRel : sig.Rel 2 (fun _ ↦ timeSort)
  /-- Non-strict linear order `≤` on `Time`. -/
  leRel : sig.Rel 2 (fun _ ↦ timeSort)
  /-- Equality `=` on `Time`. -/
  eqTimeRel : sig.Rel 2 (fun _ ↦ timeSort)

namespace TimedConfig

/-- Trusted time source term `T` in any context `ctx`. -/
@[expose]
def sourceTerm {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId} :
    PrincipalTerm sig ctx :=
  .const cfg.timeSource

/-- Atomic predicate `time(t)`. -/
@[expose]
def timeAtom {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (t : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .rel cfg.timeRel (fun _ ↦ t)

/-- Atomic strict inequality `s < t`. -/
@[expose]
def ltAtom {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (s t : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .rel cfg.ltRel (Fin.cons s (fun _ ↦ t))

/-- Atomic non-strict inequality `s ≤ t`. -/
@[expose]
def leAtom {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (s t : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .rel cfg.leRel (Fin.cons s (fun _ ↦ t))

/-- Atomic time equality `s = t`. -/
@[expose]
def eqAtom {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (s t : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .rel cfg.eqTimeRel (Fin.cons s (fun _ ↦ t))

/-- `past(t) := (∃ s : Time), s > t ∧ T ▷ time(s)` (`main.tex:755`). -/
@[expose]
def past {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (t : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .ex cfg.timeSort (.and (cfg.ltAtom (Term.shift cfg.timeSort t) (.var .zero))
    (.attest cfg.sourceTerm (cfg.timeAtom (.var .zero))))

/-- `future(t) := (∀ s : Time), s ≥ t ⇒ ¬(T ▷ time(s))` (`main.tex:756`). -/
@[expose]
def future {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (t : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .all cfg.timeSort (.imp (cfg.leAtom (Term.shift cfg.timeSort t) (.var .zero))
    (Formula.neg (.attest cfg.sourceTerm (cfg.timeAtom (.var .zero)))))

/-- `curr(t) := (T ▷ time(t)) ∧ (∀ s : Time), (T ▷ time(s)) ⇒ s ≤ t` (`main.tex:757`). -/
@[expose]
def curr {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (t : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .and (.attest cfg.sourceTerm (cfg.timeAtom t))
    (.all cfg.timeSort (.imp (.attest cfg.sourceTerm (cfg.timeAtom (.var .zero)))
      (cfg.leAtom (.var .zero) (Term.shift cfg.timeSort t))))

/-- Attestation after time `t` (`main.tex:760`): `k ▷_{> t} φ := (k ▷ φ) ∧ (T ▷ time(t))`. -/
@[expose]
def attestAfter {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (k : PrincipalTerm sig ctx) (t : Term sig ctx cfg.timeSort)
    (φ : Formula sig ctx) : Formula sig ctx :=
  .and (.attest k φ) (.attest cfg.sourceTerm (cfg.timeAtom t))

/-- Temporal eventuality operator (`main.tex:785`): `◇(k ▷ φ)(t) := k ▷_{> t} φ`. -/
@[expose]
def eventuallyAttest {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (k : PrincipalTerm sig ctx) (t : Term sig ctx cfg.timeSort)
    (φ : Formula sig ctx) : Formula sig ctx :=
  cfg.attestAfter k t φ

/-- Attestation prior to (or at) time `t` for a time-indexed formula `ψ(s)` (`main.tex:765-775`):
`∃ s : Time, s ≤ t ∧ k ▷ ψ(s)`. -/
@[expose]
def attestBeforeTime {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (k : PrincipalTerm sig ctx) (t : Term sig ctx cfg.timeSort)
    (ψ : Formula sig (cfg.timeSort :: ctx)) : Formula sig ctx :=
  .ex cfg.timeSort (.and (cfg.leAtom (.var .zero) (Term.shift cfg.timeSort t))
    (.attest (Term.shift cfg.timeSort k) ψ))

/-- Attestation at exact time `t` for a time-indexed formula `ψ(s)` (`main.tex:825`):
`k ▷ ψ(t)`. -/
@[expose]
def attestAtTime {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (k : PrincipalTerm sig ctx) (t : Term sig ctx cfg.timeSort)
    (ψ : Formula sig (cfg.timeSort :: ctx)) : Formula sig ctx :=
  .attest k (Formula.subst0 ψ t)

/-- Interval global temporal operator (`main.tex:791`): `G_{[t₁, t₂]}(k ▷ ψ)` expresses that
`k` attests `ψ(s)` at every instant `s` in `[t₁, t₂]`. -/
@[expose]
def globallyAttestInterval {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (t₁ t₂ : Term sig ctx cfg.timeSort) (k : PrincipalTerm sig ctx)
    (ψ : Formula sig (cfg.timeSort :: ctx)) : Formula sig ctx :=
  .all cfg.timeSort
    (.imp (.and (cfg.leAtom (Term.shift cfg.timeSort t₁) (.var .zero))
                (cfg.leAtom (.var .zero) (Term.shift cfg.timeSort t₂)))
          (.attest (Term.shift cfg.timeSort k) ψ))

/-- Syntactic Allen interval `Before([s₁, e₁], [s₂, e₂])` (`main.tex:792`): `e₁ < s₂`. -/
@[expose]
def allenBeforeFormula {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (s₁ e₁ s₂ e₂ : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .and (cfg.ltAtom s₁ e₁) (.and (cfg.ltAtom s₂ e₂) (cfg.ltAtom e₁ s₂))

/-- Syntactic Allen interval `After([s₁, e₁], [s₂, e₂])` (`main.tex:792`): `e₂ < s₁`. -/
@[expose]
def allenAfterFormula {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (s₁ e₁ s₂ e₂ : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  cfg.allenBeforeFormula s₂ e₂ s₁ e₁

/-- Syntactic Allen interval `During([s₁, e₁], [s₂, e₂])` (`main.tex:792`):
`s₂ < s₁ ∧ e₁ < e₂`. -/
@[expose]
def allenDuringFormula {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (s₁ e₁ s₂ e₂ : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .and (cfg.ltAtom s₁ e₁) (.and (cfg.ltAtom s₂ s₁) (cfg.ltAtom e₁ e₂))

/-- Syntactic Allen interval `Overlaps([s₁, e₁], [s₂, e₂])` (`main.tex:792`):
`s₁ < s₂ ∧ s₂ < e₁ ∧ e₁ < e₂`. -/
@[expose]
def allenOverlapsFormula {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (s₁ e₁ s₂ e₂ : Term sig ctx cfg.timeSort) : Formula sig ctx :=
  .and (cfg.ltAtom s₁ s₂) (.and (cfg.ltAtom s₂ e₁) (cfg.ltAtom e₁ e₂))

end TimedConfig

/-- Trusted time source inference rule (`main.tex:773-775`): if `T` has authority over
`k ▷ ψ(s)` for all `s`, then `T ▷_{< t} (k ▷ ψ)` implies `k ▷_{< t} ψ`. -/
theorem attestBeforeTime_of_trustedTimeSource {sig : Signature.{u}} (cfg : TimedConfig sig)
    {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    (k : PrincipalTerm sig ctx) (t : Term sig ctx cfg.timeSort)
    (ψ : Formula sig (cfg.timeSort :: ctx))
    (htrust : Deriv sig Γ (.all cfg.timeSort
      (authority cfg.sourceTerm (.attest (Term.shift cfg.timeSort k) ψ))))
    (hbefore : Deriv sig Γ (cfg.attestBeforeTime cfg.sourceTerm t
      (.attest (Term.shift cfg.timeSort k) ψ))) :
    Deriv sig Γ (cfg.attestBeforeTime k t ψ) := by
  refine Deriv.cut_same hbefore (Deriv.exL List.mem_cons_self ?_)
  refine Deriv.andL List.mem_cons_self ?_
  have hsubAuth := Formula.subst0_rename_lift_shift
    (authority cfg.sourceTerm (.attest (Term.shift cfg.timeSort k) ψ))
  have hinst0 := Deriv.allE (.var .zero) (htrust.shift cfg.timeSort)
  rw [hsubAuth] at hinst0
  have hinst := hinst0.weaken
    (Δ := cfg.leAtom (.var .zero) (Term.shift cfg.timeSort t) ::
      .attest (Term.shift cfg.timeSort cfg.sourceTerm) (.attest (Term.shift cfg.timeSort k) ψ) ::
      (.and (cfg.leAtom (.var .zero) (Term.shift cfg.timeSort t))
        (.attest (Term.shift cfg.timeSort cfg.sourceTerm)
          (.attest (Term.shift cfg.timeSort k) ψ))) ::
      List.map (Formula.shift cfg.timeSort)
        (cfg.attestBeforeTime cfg.sourceTerm t (.attest (Term.shift cfg.timeSort k) ψ) :: Γ))
    (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
  have hk := authority_sound hinst (Deriv.id _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hsub := Formula.subst0_rename_lift_shift
    (.and (cfg.leAtom (.var .zero) (Term.shift cfg.timeSort t))
      (.attest (Term.shift cfg.timeSort k) ψ))
  refine Deriv.exR (.var .zero) ?_
  rw [hsub]
  exact Deriv.andR (Deriv.id _ List.mem_cons_self) hk

/-- Kripke model interpreting a `TimedConfig` faithfully over an infinite totally ordered time
domain `T` (`main.tex:745-746`). -/
structure TimedKripkeModel {sig : Signature.{u}} (cfg : TimedConfig sig)
    (T : Type u) [LinearOrder T] [Infinite T] extends KripkeModel.{u, u} sig where
  /-- The domain of `timeSort` is `T`. -/
  dom_time : Dom cfg.timeSort = T
  /-- Every time instant exists at every world (constant time domain). -/
  time_existsAt : ∀ w (d : Dom cfg.timeSort), ExistsAt w cfg.timeSort d
  /-- `<` is interpreted as the linear order `<` on `T`. -/
  lt_interp : ∀ w (ds : Fin 2 → Dom cfg.timeSort),
    relInterp w cfg.ltRel ds ↔ cast dom_time (ds 0) < cast dom_time (ds 1)
  /-- `≤` is interpreted as the linear order `≤` on `T`. -/
  le_interp : ∀ w (ds : Fin 2 → Dom cfg.timeSort),
    relInterp w cfg.leRel ds ↔ cast dom_time (ds 0) ≤ cast dom_time (ds 1)
  /-- `=` on `Time` is interpreted as equality `=` on `T`. -/
  eqTime_interp : ∀ w (ds : Fin 2 → Dom cfg.timeSort),
    relInterp w cfg.eqTimeRel ds ↔ cast dom_time (ds 0) = cast dom_time (ds 1)

namespace TimedKripkeModel

/-- Helper: shifting a term by `timeSort` leaves its evaluation unchanged under `envCons`. -/
private lemma evalTerm_shift_time {sig : Signature.{u}} {cfg : TimedConfig sig}
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg T) {ctx : List sig.SortId} (ρ : M.Env ctx)
    (s : M.Dom cfg.timeSort) (t : Term sig ctx cfg.timeSort) :
    M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort t) = M.evalTerm ρ t := by
  have h := M.evalTerm_rename (M.envCons s ρ) (Renaming.shift cfg.timeSort) t
  have hcomp : M.envCompRenaming (M.envCons s ρ) (Renaming.shift cfg.timeSort) = ρ := rfl
  rwa [hcomp] at h

/-- Semantic `past(t)` and `future(t)` are mutually exclusive (`main.tex:755-756`). -/
theorem past_disjoint_future {sig : Signature.{u}} {cfg : TimedConfig sig}
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg T) {ctx : List sig.SortId} (w : M.World)
    (ρ : M.Env ctx) (t : Term sig ctx cfg.timeSort)
    (hpast : M.Sat w ρ (cfg.past t)) (hfut : M.Sat w ρ (cfg.future t)) : False := by
  rcases hpast with ⟨s, hs, hlt, htime⟩
  have hltT : cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort t)) <
      cast M.dom_time s := (M.lt_interp w _).mp hlt
  have hle : M.Sat w (M.envCons s ρ)
      (cfg.leAtom (Term.shift cfg.timeSort t) (Term.var Var.zero)) :=
    (M.le_interp w _).mpr (le_of_lt hltT)
  exact hfut w (M.le_refl w) s hs w (M.le_refl w) hle w (M.le_refl w) htime

/-- Semantic `curr(t)` and `future(t)` are mutually exclusive (`main.tex:756-757`). -/
theorem curr_disjoint_future {sig : Signature.{u}} {cfg : TimedConfig sig}
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg T) {ctx : List sig.SortId} (w : M.World)
    (ρ : M.Env ctx) (t : Term sig ctx cfg.timeSort)
    (hcurr : M.Sat w ρ (cfg.curr t)) (hfut : M.Sat w ρ (cfg.future t)) : False := by
  rcases hcurr with ⟨htime, _⟩
  let dt := M.evalTerm ρ t
  have hdt : M.ExistsAt w cfg.timeSort dt := M.time_existsAt w dt
  have hle : M.Sat w (M.envCons dt ρ)
      (cfg.leAtom (Term.shift cfg.timeSort t) (Term.var Var.zero)) := by
    refine (M.le_interp w _).mpr ?_
    change cast M.dom_time (M.evalTerm (M.envCons dt ρ) (Term.shift cfg.timeSort t)) ≤
      cast M.dom_time dt
    rw [M.evalTerm_shift_time]
  exact hfut w (M.le_refl w) dt hdt w (M.le_refl w) hle w (M.le_refl w) htime

/-- Semantic `curr(t)` and `past(t)` are mutually exclusive (`main.tex:755, 757`). -/
theorem curr_disjoint_past {sig : Signature.{u}} {cfg : TimedConfig sig}
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg T) {ctx : List sig.SortId} (w : M.World)
    (ρ : M.Env ctx) (t : Term sig ctx cfg.timeSort)
    (hcurr : M.Sat w ρ (cfg.curr t)) (hpast : M.Sat w ρ (cfg.past t)) : False := by
  rcases hcurr with ⟨_, hmax⟩
  rcases hpast with ⟨s, hs, hlt, htime⟩
  have hltT : cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort t)) <
      cast M.dom_time s := (M.lt_interp w _).mp hlt
  have hle := hmax w (M.le_refl w) s hs w (M.le_refl w) htime
  have hleT : cast M.dom_time s ≤
      cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort t)) :=
    (M.le_interp w _).mp hle
  exact not_lt_of_ge hleT hltT

/-- Uniqueness of the current time (`main.tex:757`): if `curr(t₁)` and `curr(t₂)` both hold at
world `w`, then `t₁` and `t₂` denote the same time instant. -/
theorem curr_unique {sig : Signature.{u}} {cfg : TimedConfig sig}
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg T) {ctx : List sig.SortId} (w : M.World)
    (ρ : M.Env ctx) (t₁ t₂ : Term sig ctx cfg.timeSort)
    (h₁ : M.Sat w ρ (cfg.curr t₁)) (h₂ : M.Sat w ρ (cfg.curr t₂)) :
    cast M.dom_time (M.evalTerm ρ t₁) = cast M.dom_time (M.evalTerm ρ t₂) := by
  rcases h₁ with ⟨ht₁, hmax₁⟩
  rcases h₂ with ⟨ht₂, hmax₂⟩
  have h12 : cast M.dom_time (M.evalTerm ρ t₁) ≤ cast M.dom_time (M.evalTerm ρ t₂) := by
    have h := (M.le_interp w _).mp
      (hmax₂ w (M.le_refl w) (M.evalTerm ρ t₁) (M.time_existsAt w _) w (M.le_refl w) ht₁)
    change cast M.dom_time (M.evalTerm ρ t₁) ≤
      cast M.dom_time (M.evalTerm (M.envCons (M.evalTerm ρ t₁) ρ) (Term.shift cfg.timeSort t₂)) at h
    rwa [M.evalTerm_shift_time] at h
  have h21 : cast M.dom_time (M.evalTerm ρ t₂) ≤ cast M.dom_time (M.evalTerm ρ t₁) := by
    have h := (M.le_interp w _).mp
      (hmax₁ w (M.le_refl w) (M.evalTerm ρ t₂) (M.time_existsAt w _) w (M.le_refl w) ht₂)
    change cast M.dom_time (M.evalTerm ρ t₂) ≤
      cast M.dom_time (M.evalTerm (M.envCons (M.evalTerm ρ t₂) ρ) (Term.shift cfg.timeSort t₁)) at h
    rwa [M.evalTerm_shift_time] at h
  exact le_antisymm h12 h21

/-- Antitonicity of `past` (`main.tex:755`): if `t₁ ≤ t₂` and `past(t₂)`, then `past(t₁)`. -/
theorem past_mono_left {sig : Signature.{u}} {cfg : TimedConfig sig}
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg T) {ctx : List sig.SortId} (w : M.World)
    (ρ : M.Env ctx) (t₁ t₂ : Term sig ctx cfg.timeSort)
    (hle : cast M.dom_time (M.evalTerm ρ t₁) ≤ cast M.dom_time (M.evalTerm ρ t₂))
    (hpast : M.Sat w ρ (cfg.past t₂)) : M.Sat w ρ (cfg.past t₁) := by
  rcases hpast with ⟨s, hs, hlt, htime⟩
  have hlt₂ : cast M.dom_time (M.evalTerm ρ t₂) < cast M.dom_time s := by
    have h := (M.lt_interp w _).mp hlt
    change cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort t₂)) <
      cast M.dom_time s at h
    rwa [M.evalTerm_shift_time] at h
  refine ⟨s, hs, ?_, htime⟩
  refine (M.lt_interp w _).mpr ?_
  change cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort t₁)) <
    cast M.dom_time s
  rw [M.evalTerm_shift_time]
  exact lt_of_le_of_lt hle hlt₂

/-- Monotonicity of `future` (`main.tex:756`): if `t₁ ≤ t₂` and `future(t₁)`, then `future(t₂)`. -/
theorem future_mono_right {sig : Signature.{u}} {cfg : TimedConfig sig}
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg T) {ctx : List sig.SortId} (w : M.World)
    (ρ : M.Env ctx) (t₁ t₂ : Term sig ctx cfg.timeSort)
    (hle : cast M.dom_time (M.evalTerm ρ t₁) ≤ cast M.dom_time (M.evalTerm ρ t₂))
    (hfut : M.Sat w ρ (cfg.future t₁)) : M.Sat w ρ (cfg.future t₂) := by
  intro v hwv s hs u hvu hle2
  have hle2T : cast M.dom_time (M.evalTerm ρ t₂) ≤ cast M.dom_time s := by
    have h := (M.le_interp u _).mp hle2
    change cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort t₂)) ≤
      cast M.dom_time s at h
    rwa [M.evalTerm_shift_time] at h
  have hle1 : M.Sat u (M.envCons s ρ)
      (cfg.leAtom (Term.shift cfg.timeSort t₁) (Term.var Var.zero)) := by
    refine (M.le_interp u _).mpr ?_
    change cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort t₁)) ≤
      cast M.dom_time s
    rw [M.evalTerm_shift_time]
    exact le_trans hle hle2T
  exact hfut v hwv s hs u hvu hle1

/-- Interval monotonicity of `G_{[t₁, t₂]}(k ▷ ψ)` (`main.tex:791-792`): if `[s₁, e₁]` lies during
`[s₂, e₂]` (`s₂ < s₁ ∧ e₁ < e₂`), then `G_{[s₂, e₂]}(k ▷ ψ)` implies `G_{[s₁, e₁]}(k ▷ ψ)`. -/
theorem globallyAttestInterval_of_during {sig : Signature.{u}} {cfg : TimedConfig sig}
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg T) {ctx : List sig.SortId} (w : M.World)
    (ρ : M.Env ctx) (s₁ e₁ s₂ e₂ : Term sig ctx cfg.timeSort)
    (k : PrincipalTerm sig ctx) (ψ : Formula sig (cfg.timeSort :: ctx))
    (hdur : M.Sat w ρ (cfg.allenDuringFormula s₁ e₁ s₂ e₂))
    (hglob : M.Sat w ρ (cfg.globallyAttestInterval s₂ e₂ k ψ)) :
    M.Sat w ρ (cfg.globallyAttestInterval s₁ e₁ k ψ) := by
  rcases hdur with ⟨_, hs21, he12⟩
  have hs21T : cast M.dom_time (M.evalTerm ρ s₂) < cast M.dom_time (M.evalTerm ρ s₁) :=
    (M.lt_interp w _).mp hs21
  have he12T : cast M.dom_time (M.evalTerm ρ e₁) < cast M.dom_time (M.evalTerm ρ e₂) :=
    (M.lt_interp w _).mp he12
  intro v hwv s hs u hvu ⟨hlo, hhi⟩
  have hloT : cast M.dom_time (M.evalTerm ρ s₁) ≤ cast M.dom_time s := by
    have h := (M.le_interp u _).mp hlo
    change cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort s₁)) ≤
      cast M.dom_time s at h
    rwa [M.evalTerm_shift_time] at h
  have hhiT : cast M.dom_time s ≤ cast M.dom_time (M.evalTerm ρ e₁) := by
    have h := (M.le_interp u _).mp hhi
    change cast M.dom_time s ≤
      cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort e₁)) at h
    rwa [M.evalTerm_shift_time] at h
  refine hglob v hwv s hs u hvu ⟨?_, ?_⟩
  · refine (M.le_interp u _).mpr ?_
    change cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort s₂)) ≤
      cast M.dom_time s
    rw [M.evalTerm_shift_time]
    exact le_trans (le_of_lt hs21T) hloT
  · refine (M.le_interp u _).mpr ?_
    change cast M.dom_time s ≤
      cast M.dom_time (M.evalTerm (M.envCons s ρ) (Term.shift cfg.timeSort e₂))
    rw [M.evalTerm_shift_time]
    exact le_trans hhiT (le_of_lt he12T)

end TimedKripkeModel

/-- Strict non-empty time interval `[start, finish]` over a linear order `T` for Allen's interval
algebra (`main.tex:792`, Allen 1989). -/
@[ext]
structure TimeInterval (T : Type u) [LinearOrder T] : Type u where
  /-- Left endpoint of the interval. -/
  start : T
  /-- Right endpoint of the interval. -/
  finish : T
  /-- Strict non-degeneracy `start < finish`. -/
  start_lt_finish : start < finish

/-- Allen's `Before(I, J)` relation (`main.tex:792`): `I.finish < J.start`. -/
@[expose]
def allenBefore {T : Type u} [LinearOrder T] (I J : TimeInterval T) : Prop :=
  I.finish < J.start

/-- Allen's `After(I, J)` relation (`main.tex:792`): `J.finish < I.start`. -/
@[expose]
def allenAfter {T : Type u} [LinearOrder T] (I J : TimeInterval T) : Prop :=
  J.finish < I.start

/-- Allen's `During(I, J)` relation (`main.tex:792`): `J.start < I.start ∧ I.finish < J.finish`. -/
@[expose]
def allenDuring {T : Type u} [LinearOrder T] (I J : TimeInterval T) : Prop :=
  J.start < I.start ∧ I.finish < J.finish

/-- Allen's `Overlaps(I, J)` relation (`main.tex:792`):
`I.start < J.start ∧ J.start < I.finish ∧ I.finish < J.finish`. -/
@[expose]
def allenOverlaps {T : Type u} [LinearOrder T] (I J : TimeInterval T) : Prop :=
  I.start < J.start ∧ J.start < I.finish ∧ I.finish < J.finish

/-- `Before` and `After` are converses (`main.tex:792`). -/
theorem allenBefore_iff_allenAfter_swap {T : Type u} [LinearOrder T] (I J : TimeInterval T) :
    allenBefore I J ↔ allenAfter J I :=
  Iff.rfl

/-- `Before` is transitive. -/
theorem allenBefore_trans {T : Type u} [LinearOrder T] {I J K : TimeInterval T}
    (h1 : allenBefore I J) (h2 : allenBefore J K) : allenBefore I K :=
  lt_trans h1 (lt_trans J.start_lt_finish h2)

/-- `During` is transitive. -/
theorem allenDuring_trans {T : Type u} [LinearOrder T] {I J K : TimeInterval T}
    (h1 : allenDuring I J) (h2 : allenDuring J K) : allenDuring I K :=
  ⟨lt_trans h2.1 h1.1, lt_trans h1.2 h2.2⟩

/-- `Before` and `Overlaps` are mutually exclusive. -/
theorem allenBefore_disjoint_overlaps {T : Type u} [LinearOrder T] {I J : TimeInterval T}
    (h1 : allenBefore I J) (h2 : allenOverlaps I J) : False :=
  lt_asymm h1 h2.2.1

/-- `Before` and `During` are mutually exclusive. -/
theorem allenBefore_disjoint_during {T : Type u} [LinearOrder T] {I J : TimeInterval T}
    (h1 : allenBefore I J) (h2 : allenDuring I J) : False :=
  lt_asymm (lt_trans I.start_lt_finish h1) h2.1

/-- Realizability characterization of `attestAfter` (`main.tex:762`): a certificate pair `(c₁, c₂)`
realizes `k ▷_{> t} φ` iff `c₁` certifies `k ▷ φ` and `c₂` certifies `T ▷ time(t)`. -/
theorem attestAfter_realizes_iff {Principal Msg Cert PK SK : Type}
    (crypto : KeyPairCrypto Principal Msg Cert PK SK)
    (k T : Principal) (φ timeMsg : Msg) (c₁ c₂ : Cert) :
    (crypto.CertRealizes c₁ k φ ∧ crypto.CertRealizes c₂ T timeMsg) ↔
      (crypto.decr (crypto.pub k) c₁ = some φ ∧
        crypto.decr (crypto.pub T) c₂ = some timeMsg) :=
  Iff.rfl

/-- Realizability characterization of `attestBefore` (`main.tex:767`): a certificate `c` realizes
`T ▷_{< t} φ` iff `Decr(Pub(T), c) = some (φ, t)`. -/
theorem attestBefore_realizes_iff {Principal Msg TimeT Cert PK SK : Type}
    (crypto : KeyPairCrypto Principal (Msg × TimeT) Cert PK SK)
    (T : Principal) (φ : Msg) (t : TimeT) (c : Cert) :
    crypto.CertRealizes c T (φ, t) ↔ crypto.decr (crypto.pub T) c = some (φ, t) :=
  Iff.rfl

/-! ### Section 4.3: Revocation of Authority (`main.tex:795-812`) -/

/-- Freshness of a certification authority's delegation prior to time `t` (`main.tex:800`):
`T ▷_{< t} (CA ▷ ((K ▷ φ) ⇒ φ))`. -/
@[expose]
def freshAuthority {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (t : Term sig ctx cfg.timeSort) (ca k : PrincipalTerm sig ctx)
    (φ : Formula sig ctx) : Formula sig ctx :=
  cfg.attestBeforeTime cfg.sourceTerm t
    (delegate (Term.shift cfg.timeSort ca) (Term.shift cfg.timeSort k)
      (Formula.shift cfg.timeSort φ))

/-- Revocable delegation of authority from `k` to `l` (`main.tex:806`):
`k ▷ ((l ▷ (φ(s) ∧ k ▷ (notRevoked(l, t) ∧ s < t))) ⇒ φ(s))`. -/
@[expose]
def revocableDelegate {sig : Signature.{u}} (cfg : TimedConfig sig) {ctx : List sig.SortId}
    (k l : PrincipalTerm sig ctx) (s t : Term sig ctx cfg.timeSort)
    (notRevoked φ : Formula sig ctx) : Formula sig ctx :=
  .attest k (.imp
    (.attest l (.and φ (.attest k (.and notRevoked (cfg.ltAtom s t)))))
    φ)

/-- Soundness of revocable delegation (`main.tex:806-808`): from `revocableDelegate cfg k l s t
notRevoked φ`, `l ▷ φ`, `k ▷ notRevoked`, and `s < t`, derive `k ▷ φ` in core Cyberlogic. -/
theorem revocableDelegate_sound {sig : Signature.{u}} (cfg : TimedConfig sig)
    {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {k l : PrincipalTerm sig ctx} {s t : Term sig ctx cfg.timeSort}
    {notRevoked φ : Formula sig ctx}
    (hrev : Deriv sig Γ (revocableDelegate cfg k l s t notRevoked φ))
    (hl : Deriv sig Γ (.attest l φ))
    (hnr : Deriv sig Γ (.attest k notRevoked))
    (hlt : Deriv sig Γ (cfg.ltAtom s t)) :
    Deriv sig Γ (.attest k φ) := by
  refine Deriv.cut_same hrev (Deriv.attestL List.mem_cons_self ?_)
  refine Deriv.impL List.mem_cons_self ?_ (Deriv.attestR (Deriv.id φ List.mem_cons_self))
  refine Deriv.cut_same
    (hl.weaken (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    (Deriv.attestL List.mem_cons_self ?_)
  refine Deriv.attestR (Deriv.andR (Deriv.id φ List.mem_cons_self) ?_)
  refine Deriv.cut_same
    (hnr.weaken (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
    (Deriv.attestL List.mem_cons_self ?_)
  refine Deriv.attestR (Deriv.andR (Deriv.id notRevoked List.mem_cons_self) ?_)
  exact hlt.weaken (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))))

/-- Sorts for the revocation sharpness signature (`principal` and `time`). -/
inductive RevSort : Type where
  /-- Principal sort. -/
  | principal : RevSort
  /-- Time sort. -/
  | time : RevSort
  deriving DecidableEq

/-- Relations for the revocation sharpness signature. -/
inductive RevRel : (n : ℕ) → (Fin n → RevSort) → Type where
  /-- Nullary claim `φ`. -/
  | claim : RevRel 0 Fin.elim0
  /-- Nullary non-revocation predicate `notRevoked`. -/
  | notRevoked : RevRel 0 Fin.elim0
  /-- Unary `time(t)`. -/
  | time : RevRel 1 (fun _ ↦ RevSort.time)
  /-- Binary `<` on `time`. -/
  | lt : RevRel 2 (fun _ ↦ RevSort.time)
  /-- Binary `≤` on `time`. -/
  | le : RevRel 2 (fun _ ↦ RevSort.time)
  /-- Binary `=` on `time`. -/
  | eqTime : RevRel 2 (fun _ ↦ RevSort.time)

/-- Signature for revocation sharpness countermodels. -/
@[expose]
def revSig (P : Type) : Signature.{0} where
  SortId := RevSort
  principalSort := RevSort.principal
  Const
    | .principal => P
    | .time => ℕ
  Func _ _ _ := PEmpty
  Rel := RevRel

/-- Canonical `TimedConfig` for `revSig P` with time source `T`. -/
@[expose]
def revTimedConfig {P : Type} (T : P) : TimedConfig (revSig P) where
  timeSort := RevSort.time
  timeSource := T
  timeRel := RevRel.time
  ltRel := RevRel.lt
  leRel := RevRel.le
  eqTimeRel := RevRel.eqTime

/-- Sharpness of revocation (`main.tex:806-808`): for distinct principals `K ≠ L`, omitting
`K ▷ notRevoked` prevents deriving `K ▷ claim` even when `revocableDelegate`, `L ▷ claim`, and
`s < t` all hold. -/
theorem not_derivable_revocableDelegate_without_notRevoked {P : Type} {T K L : P}
    (hne : K ≠ L) (s t : ℕ) :
    ¬ Deriv (revSig P) (ctx := [])
        [revocableDelegate (revTimedConfig T) (.const K) (.const L) (.const s) (.const t)
          (.rel RevRel.notRevoked (fun i ↦ Fin.elim0 i))
          (.rel RevRel.claim (fun i ↦ Fin.elim0 i)),
         .attest (.const L) (.rel RevRel.claim (fun i ↦ Fin.elim0 i)),
         (revTimedConfig T).ltAtom (.const s) (.const t)]
        (.attest (.const K) (.rel RevRel.claim (fun i ↦ Fin.elim0 i))) := by
  classical
  intro hd
  let M : KripkeModel.{0, 0} (revSig P) := {
    World := Fin 2
    le := fun w v ↦ w ≤ v
    le_refl := fun _ ↦ le_rfl
    le_trans := fun h1 h2 ↦ le_trans h1 h2
    Dom := fun r ↦ match r with | .principal => P | .time => ℕ
    ExistsAt := fun _ _ _ ↦ True
    existsAt_mono := fun _ _ ↦ trivial
    constInterp := fun {r} c ↦ match r, c with | .principal, p => p | .time, n => n
    const_existsAt := fun _ {_} _ ↦ trivial
    funcInterp := fun f ↦ nomatch f
    func_existsAt := fun _ {_ _ _} f _ _ ↦ nomatch f
    relInterp := fun w {_ _} rel _ ↦ match rel with
      | .claim => w = 1
      | .notRevoked => False
      | .time => True
      | .lt => True
      | .le => True
      | .eqTime => True
    rel_mono := by
      intro w v _ _ rel _ hwv hr
      cases rel with
      | claim => exact le_antisymm (Fin.le_last v) (hr ▸ hwv)
      | _ => exact hr
    attestWorlds := fun p ↦ if p = K then Set.univ else {1}
    knowRel := fun _ _ _ ↦ True
    knowRel_of_le := fun _ ↦ trivial
    knowRel_trans := fun _ _ ↦ trivial
    knowRel_anti := fun _ h ↦ h
    existsAt_of_knowRel := fun _ _ ↦ trivial
  }
  have hEvalK : M.evalTerm M.envNil (.const (s := (revSig P).principalSort) K) = K := rfl
  have hEvalL : M.evalTerm M.envNil (.const (s := (revSig P).principalSort) L) = L := rfl
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (by
    intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · intro v _ _ u _ hinner
      fin_cases u
      · have h1L : (1 : Fin 2) ∈ M.attestWorlds
            (M.evalTerm M.envNil (.const (s := (revSig P).principalSort) L)) := by
          rw [hEvalL]; change (1 : Fin 2) ∈ (if L = K then Set.univ else {1})
          simp [hne.symm]
        have h1K : (1 : Fin 2) ∈ M.attestWorlds
            (M.evalTerm M.envNil (.const (s := (revSig P).principalSort) K)) := by
          rw [hEvalK]; change (1 : Fin 2) ∈ (if K = K then Set.univ else {1}); simp
        have h01 : (0 : Fin 2) ≤ 1 := by decide
        exact False.elim ((hinner 1 h01 h1L).2 1 le_rfl h1K).1
      · rfl
    · intro v _ hv
      rw [hEvalL] at hv
      change v ∈ (if L = K then Set.univ else {1}) at hv
      change v = 1
      simpa [hne.symm] using hv
    · trivial)
  have h0K : (0 : Fin 2) ∈ M.attestWorlds
      (M.evalTerm M.envNil (.const (s := (revSig P).principalSort) K)) := by
    rw [hEvalK]; change (0 : Fin 2) ∈ (if K = K then Set.univ else {1}); simp
  exact (by decide : (0 : Fin 2) ≠ 1) (hval 0 le_rfl h0K)

/-- Sharpness of timestamp expiry (`main.tex:806-808`): for distinct principals `K ≠ L`, omitting
`s < t` prevents deriving `K ▷ claim` even when `revocableDelegate`, `L ▷ claim`, and
`K ▷ notRevoked` all hold. -/
theorem not_derivable_revocableDelegate_without_lt {P : Type} {T K L : P}
    (hne : K ≠ L) (s t : ℕ) :
    ¬ Deriv (revSig P) (ctx := [])
        [revocableDelegate (revTimedConfig T) (.const K) (.const L) (.const s) (.const t)
          (.rel RevRel.notRevoked (fun i ↦ Fin.elim0 i))
          (.rel RevRel.claim (fun i ↦ Fin.elim0 i)),
         .attest (.const L) (.rel RevRel.claim (fun i ↦ Fin.elim0 i)),
         .attest (.const K) (.rel RevRel.notRevoked (fun i ↦ Fin.elim0 i))]
        (.attest (.const K) (.rel RevRel.claim (fun i ↦ Fin.elim0 i))) := by
  classical
  intro hd
  let M : KripkeModel.{0, 0} (revSig P) := {
    World := Fin 2
    le := fun w v ↦ w ≤ v
    le_refl := fun _ ↦ le_rfl
    le_trans := fun h1 h2 ↦ le_trans h1 h2
    Dom := fun r ↦ match r with | .principal => P | .time => ℕ
    ExistsAt := fun _ _ _ ↦ True
    existsAt_mono := fun _ _ ↦ trivial
    constInterp := fun {r} c ↦ match r, c with | .principal, p => p | .time, n => n
    const_existsAt := fun _ {_} _ ↦ trivial
    funcInterp := fun f ↦ nomatch f
    func_existsAt := fun _ {_ _ _} f _ _ ↦ nomatch f
    relInterp := fun w {_ _} rel _ ↦ match rel with
      | .claim => w = 1
      | .notRevoked => True
      | .time => True
      | .lt => False
      | .le => True
      | .eqTime => True
    rel_mono := by
      intro w v _ _ rel _ hwv hr
      cases rel with
      | claim => exact le_antisymm (Fin.le_last v) (hr ▸ hwv)
      | _ => exact hr
    attestWorlds := fun p ↦ if p = K then Set.univ else {1}
    knowRel := fun _ _ _ ↦ True
    knowRel_of_le := fun _ ↦ trivial
    knowRel_trans := fun _ _ ↦ trivial
    knowRel_anti := fun _ h ↦ h
    existsAt_of_knowRel := fun _ _ ↦ trivial
  }
  have hEvalK : M.evalTerm M.envNil (.const (s := (revSig P).principalSort) K) = K := rfl
  have hEvalL : M.evalTerm M.envNil (.const (s := (revSig P).principalSort) L) = L := rfl
  have hval := M.soundness hd 0 M.envNil (fun v ↦ nomatch v) (by
    intro ψ hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
    rcases hψ with rfl | rfl | rfl
    · intro v _ _ u _ hinner
      fin_cases u
      · have h1L : (1 : Fin 2) ∈ M.attestWorlds
            (M.evalTerm M.envNil (.const (s := (revSig P).principalSort) L)) := by
          rw [hEvalL]; change (1 : Fin 2) ∈ (if L = K then Set.univ else {1})
          simp [hne.symm]
        have h1K : (1 : Fin 2) ∈ M.attestWorlds
            (M.evalTerm M.envNil (.const (s := (revSig P).principalSort) K)) := by
          rw [hEvalK]; change (1 : Fin 2) ∈ (if K = K then Set.univ else {1}); simp
        have h01 : (0 : Fin 2) ≤ 1 := by decide
        exact False.elim ((hinner 1 h01 h1L).2 1 le_rfl h1K).2
      · rfl
    · intro v _ hv
      rw [hEvalL] at hv
      change v ∈ (if L = K then Set.univ else {1}) at hv
      change v = 1
      simpa [hne.symm] using hv
    · intro _ _ _; trivial)
  have h0K : (0 : Fin 2) ∈ M.attestWorlds
      (M.evalTerm M.envNil (.const (s := (revSig P).principalSort) K)) := by
    rw [hEvalK]; change (0 : Fin 2) ∈ (if K = K then Set.univ else {1}); simp
  exact (by decide : (0 : Fin 2) ≠ 1) (hval 0 le_rfl h0K)

/-! ### Section 4.4: Nonces (`main.tex:813-830`) -/

/-- Signature symbols for nonce generation and freshness (`main.tex:815-825`). -/
@[ext]
structure NonceConfig (sig : Signature.{u}) : Type u where
  /-- Underlying timed attestation configuration. -/
  timed : TimedConfig sig
  /-- Sort of nonces (`Nonce`). -/
  nonceSort : sig.SortId
  /-- Trusted nonce-generating principal `N`. -/
  nonceAuthority : sig.Const sig.principalSort
  /-- Unary predicate `nonce(n)`. -/
  nonceRel : sig.Rel 1 (fun _ ↦ nonceSort)
  /-- Binary timestamped nonce predicate `nonceAt(n, t)` representing `nonce(n)` at time `t`. -/
  nonceAtRel : sig.Rel 2 (Fin.cons nonceSort (fun _ ↦ timed.timeSort))
  /-- Equality `=` on `Nonce`. -/
  eqNonceRel : sig.Rel 2 (fun _ ↦ nonceSort)

namespace NonceConfig

/-- Trusted nonce authority principal term `N`. -/
@[expose]
def authorityTerm {sig : Signature.{u}} (cfg : NonceConfig sig) {ctx : List sig.SortId} :
    PrincipalTerm sig ctx :=
  .const cfg.nonceAuthority

/-- Nonce generation attestation `N ▷ nonce(n)` (`main.tex:817`). -/
@[expose]
def nonceAttest {sig : Signature.{u}} (cfg : NonceConfig sig) {ctx : List sig.SortId}
    (n : Term sig ctx cfg.nonceSort) : Formula sig ctx :=
  .attest cfg.authorityTerm (.rel cfg.nonceRel (fun _ ↦ n))

/-- Timestamped nonce attestation `N ▷_{= t} nonce(n)` (`main.tex:821-825`). -/
@[expose]
def nonceAttestAt {sig : Signature.{u}} (cfg : NonceConfig sig) {ctx : List sig.SortId}
    (n : Term sig ctx cfg.nonceSort) (t : Term sig ctx cfg.timed.timeSort) : Formula sig ctx :=
  .attest cfg.authorityTerm (.rel cfg.nonceAtRel (Fin.cons n (fun _ ↦ t)))

/-- Atomic equality `n = m` on nonces. -/
@[expose]
def eqNonceAtom {sig : Signature.{u}} (cfg : NonceConfig sig) {ctx : List sig.SortId}
    (n m : Term sig ctx cfg.nonceSort) : Formula sig ctx :=
  .rel cfg.eqNonceRel (Fin.cons n (fun _ ↦ m))

/-- Nonce uniqueness axiom (`main.tex:819-823`):
`∀ n m : Nonce, ∀ s t : Time, s ≠ t ∧ (N ▷_{= s} nonce(n)) ∧ (N ▷_{= t} nonce(m)) ⇒ n ≠ m`. -/
@[expose]
def nonceUniqueness {sig : Signature.{u}} (cfg : NonceConfig sig) : Sentence sig :=
  .all cfg.nonceSort (.all cfg.nonceSort (.all cfg.timed.timeSort (.all cfg.timed.timeSort
    (.imp
      (.and (Formula.neg (cfg.timed.eqAtom (.var (.succ .zero)) (.var .zero)))
        (.and (cfg.nonceAttestAt (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
              (cfg.nonceAttestAt (.var (.succ (.succ .zero))) (.var .zero))))
      (Formula.neg (cfg.eqNonceAtom
        (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero)))))))))

end NonceConfig

/-- Nonce distinctness from distinct timestamps (`main.tex:819-823`): from `nonceUniqueness`,
`s ≠ t`, `N ▷_{= s} nonce(n)`, and `N ▷_{= t} nonce(m)`, derive `n ≠ m` in Cyberlogic. -/
theorem nonce_distinct_of_time_ne {sig : Signature.{u}} (cfg : NonceConfig sig)
    {Γ : List (Sentence sig)}
    (n m : Term sig [] cfg.nonceSort) (s t : Term sig [] cfg.timed.timeSort)
    (huniq : Deriv sig Γ cfg.nonceUniqueness)
    (hne : Deriv sig Γ (Formula.neg (cfg.timed.eqAtom s t)))
    (hn : Deriv sig Γ (cfg.nonceAttestAt n s))
    (hm : Deriv sig Γ (cfg.nonceAttestAt m t)) :
    Deriv sig Γ (Formula.neg (cfg.eqNonceAtom n m)) := by
  let body : Formula sig [cfg.timed.timeSort, cfg.timed.timeSort, cfg.nonceSort, cfg.nonceSort] :=
    .imp
      (.and (Formula.neg (cfg.timed.eqAtom (.var (.succ .zero)) (.var .zero)))
        (.and (cfg.nonceAttestAt (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero)))
              (cfg.nonceAttestAt (.var (.succ (.succ .zero))) (.var .zero))))
      (Formula.neg (cfg.eqNonceAtom
        (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ .zero)))))
  let σ₁ := Subst.lift cfg.timed.timeSort (Subst.lift cfg.timed.timeSort
    (Subst.lift cfg.nonceSort (Subst.single n)))
  let σ₂ := Subst.lift cfg.timed.timeSort (Subst.lift cfg.timed.timeSort (Subst.single m))
  let σ₃ := Subst.lift cfg.timed.timeSort (Subst.single s)
  let σ₄ := Subst.single t
  have h1 : Deriv sig Γ (.all cfg.nonceSort (.all cfg.timed.timeSort (.all cfg.timed.timeSort
      (Formula.subst σ₁ body)))) := Deriv.allE n huniq
  have h2 : Deriv sig Γ (.all cfg.timed.timeSort (.all cfg.timed.timeSort
      (Formula.subst σ₂ (Formula.subst σ₁ body)))) := Deriv.allE m h1
  have h3 : Deriv sig Γ (.all cfg.timed.timeSort
      (Formula.subst σ₃ (Formula.subst σ₂ (Formula.subst σ₁ body)))) := Deriv.allE s h2
  have h4 : Deriv sig Γ
      (Formula.subst σ₄ (Formula.subst σ₃ (Formula.subst σ₂ (Formula.subst σ₁ body)))) :=
    Deriv.allE t h3
  rw [Formula.subst_comp, Formula.subst_comp, Formula.subst_comp] at h4
  let σ := ((σ₄.comp σ₃).comp σ₂).comp σ₁
  have hShNil : ∀ {r r' : sig.SortId} (e : Term sig [] r) (x : Term sig [] r'),
      Term.subst (Subst.single x) (Term.shift r' e) = e := fun e x ↦ Term.subst0_shift e x
  have hv0 : σ.toFun Var.zero = t := rfl
  have hv1 : σ.toFun (.succ .zero) = s := by
    change Term.subst (Subst.single t) (Term.shift cfg.timed.timeSort s) = s
    exact hShNil s t
  have hv2 : σ.toFun (.succ (.succ .zero)) = m := by
    change Term.subst ((σ₄.comp σ₃).comp σ₂) (σ₁.toFun (.succ (.succ .zero))) = m
    rw [← Term.subst_comp, ← Term.subst_comp]
    change Term.subst (Subst.single t)
      (Term.subst (Subst.lift cfg.timed.timeSort (Subst.single s))
        (Term.shift cfg.timed.timeSort (Term.shift cfg.timed.timeSort m))) = m
    rw [term_subst_lift_shift, hShNil, hShNil]
  have hv3 : σ.toFun (.succ (.succ (.succ .zero))) = n := by
    change Term.subst ((σ₄.comp σ₃).comp σ₂) (σ₁.toFun (.succ (.succ (.succ .zero)))) = n
    rw [← Term.subst_comp, ← Term.subst_comp]
    change Term.subst (Subst.single t)
      (Term.subst (Subst.lift cfg.timed.timeSort (Subst.single s))
        (Term.subst (Subst.lift cfg.timed.timeSort (Subst.lift cfg.timed.timeSort (Subst.single m)))
          (Term.shift cfg.timed.timeSort (Term.shift cfg.timed.timeSort
            (Term.shift cfg.nonceSort n))))) = n
    rw [term_subst_lift_shift, term_subst_lift_shift, hShNil, term_subst_lift_shift, hShNil, hShNil]
  have hclean : Formula.subst σ body =
      .imp (.and (Formula.neg (cfg.timed.eqAtom s t))
        (.and (cfg.nonceAttestAt n s) (cfg.nonceAttestAt m t)))
        (Formula.neg (cfg.eqNonceAtom n m)) := by
    simp only [body, Formula.subst_imp, Formula.subst_and, Formula.subst_neg,
      Formula.subst_attest, Formula.subst_rel, TimedConfig.eqAtom,
      NonceConfig.nonceAttestAt, NonceConfig.eqNonceAtom, NonceConfig.authorityTerm,
      Term.subst_const]
    congr 1
    · congr 1
      · congr 1; congr 1; funext i; fin_cases i
        · exact hv1
        · exact hv0
      · congr 1
        · congr 1; congr 1; funext i; fin_cases i
          · exact hv3
          · exact hv1
        · congr 1; congr 1; funext i; fin_cases i
          · exact hv2
          · exact hv0
    · congr 1; congr 1; funext i; fin_cases i
      · exact hv3
      · exact hv2
  rw [show ((σ₄.comp σ₃).comp σ₂).comp σ₁ = σ from rfl, hclean] at h4
  exact Deriv.mp h4 (Deriv.andR hne (Deriv.andR hn hm))

/-- Semantic contrapositive of nonce uniqueness (`main.tex:819-823`): in any timed Kripke model
interpreting `eqNonceRel` as equality and satisfying `nonceUniqueness`, equal nonces attested at
times `s` and `t` must have equal timestamps `s = t`. -/
theorem nonce_time_eq_of_eq_sem {sig : Signature.{u}} (cfg : NonceConfig sig)
    {T : Type u} [LinearOrder T] [Infinite T]
    (M : TimedKripkeModel cfg.timed T)
    (heqN : ∀ w (ds : Fin 2 → M.Dom cfg.nonceSort),
      M.relInterp w cfg.eqNonceRel ds ↔ ds 0 = ds 1)
    (w : M.World)
    (huniq : M.Sat w M.envNil cfg.nonceUniqueness)
    (n m : Term sig [] cfg.nonceSort) (s t : Term sig [] cfg.timed.timeSort)
    (hnEx : M.ExistsAt w cfg.nonceSort (M.evalTerm M.envNil n))
    (hmEx : M.ExistsAt w cfg.nonceSort (M.evalTerm M.envNil m))
    (hn : M.Sat w M.envNil (cfg.nonceAttestAt n s))
    (hm : M.Sat w M.envNil (cfg.nonceAttestAt m t))
    (hnm : M.evalTerm M.envNil n = M.evalTerm M.envNil m) :
    cast M.dom_time (M.evalTerm M.envNil s) = cast M.dom_time (M.evalTerm M.envNil t) := by
  classical
  by_contra hst
  let ρ := M.envCons (M.evalTerm M.envNil t) (M.envCons (M.evalTerm M.envNil s)
    (M.envCons (M.evalTerm M.envNil m) (M.envCons (M.evalTerm M.envNil n) M.envNil)))
  have hstep :=
    huniq w (M.le_refl w) (M.evalTerm M.envNil n) hnEx
      w (M.le_refl w) (M.evalTerm M.envNil m) hmEx
      w (M.le_refl w) (M.evalTerm M.envNil s) (M.time_existsAt w _)
      w (M.le_refl w) (M.evalTerm M.envNil t) (M.time_existsAt w _)
      w (M.le_refl w)
  have hne : M.Sat w ρ (Formula.neg (cfg.timed.eqAtom (.var (.succ .zero)) (.var .zero))) := by
    intro v _ heq
    exact hst ((M.eqTime_interp v _).mp heq)
  have hn' : M.Sat w ρ
      (cfg.nonceAttestAt (.var (.succ (.succ (.succ .zero)))) (.var (.succ .zero))) := by
    intro v hwv hv
    have h := hn v hwv hv
    rw [KripkeModel.sat_rel] at h ⊢
    convert h using 1
    funext i; fin_cases i <;> rfl
  have hm' : M.Sat w ρ
      (cfg.nonceAttestAt (.var (.succ (.succ .zero))) (.var .zero)) := by
    intro v hwv hv
    have h := hm v hwv hv
    rw [KripkeModel.sat_rel] at h ⊢
    convert h using 1
    funext i; fin_cases i <;> rfl
  exact hstep ⟨hne, hn', hm'⟩ w (M.le_refl w) ((heqN w _).mpr hnm)

end Papers.arxiv_2304_00060
