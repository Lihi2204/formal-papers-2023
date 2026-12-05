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

public import Cslib.Foundations.Logic.InferenceSystem.Basic
public import Papers.arxiv_2304_00060.Syntax
import Mathlib.Tactic.Linarith

/-!
# Gentzen Sequent Calculus and Cut Elimination for Cyberlogic

This module formalizes the intuitionistic Gentzen-style sequent calculus for multi-sorted
first-order Cyberlogic with attestation (`k ▷ φ`) and multi-principal knowledge (`KB_Q(φ)`),
proves full cut elimination, integrates with `Cslib.Logic.InferenceSystem`, and derives all
valid attestation and knowledge laws from Chapter 2 of Harald Ruess and Natarajan Shankar,
*Evidential Transactions with Cyberlogic* (`arXiv:2304.00060`, `main.tex:426-549`).

## Main definitions

- `Papers.arxiv_2304_00060.DerivN`: height-bounded cut-free Gentzen sequent calculus for
  Cyberlogic (`main.tex:485-499`).
- `Papers.arxiv_2304_00060.Deriv`: cut-free derivability `Γ ⊢ φ`.
- `Papers.arxiv_2304_00060.DerivWithCut`: Gentzen sequent calculus with an explicit cut rule.
- `Papers.arxiv_2304_00060.CyberlogicSequentSystem`,
  `Papers.arxiv_2304_00060.CyberlogicFormulaSystem`: `Cslib.Logic.InferenceSystem` and
  `IsIntuitionistic` instances for Cyberlogic.

## Main results

- `Deriv.cut`, `Deriv.cut_elimination`: full cut admissibility and cut elimination
  (`main.tex:486`).
- `Deriv.consistency`, `Deriv.disjunction_property`, `Deriv.existence_property`: metatheoretic
  consequences of cut-free provability.
- `attest_unit`, `attest_bind`, `attest_absorb`: lax logic axioms and idempotence of attestation
  (`main.tex:429-439`).
- `attest_and_iff`, `attest_or_imp`, `attest_imp_imp`, `attest_all_imp`, `ex_attest_imp`:
  distributivity of attestation over connectives and quantifiers (`main.tex:489-493`).
- `know_elim`, `know_singleton_imp_attest`, `know_know_imp_union`: derivable laws of the
  multi-principal knowledge modality (`main.tex:532-534`).
-/

public section

namespace Papers.arxiv_2304_00060

universe u

/-- Height-bounded cut-free Gentzen sequent calculus `G3cl` for multi-sorted first-order Cyberlogic
with lax attestation (`attestR`/`attestL`) and multi-principal knowledge (`knowR`/`knowL`,
`main.tex:426-439, 485-499, 526-535`). Contraction and weakening are absorbed into the left rules
so that arbitrary list-subset weakening is height-preserving. -/
inductive DerivN (sig : Signature.{u}) :
    ℕ → ∀ {ctx : List sig.SortId}, List (Formula sig ctx) → Formula sig ctx → Prop where
  /-- Atomic identity axiom. -/
  | ax {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {m : ℕ}
      {args : Fin m → sig.SortId} (r : sig.Rel m args)
      (ts : ∀ i : Fin m, Term sig ctx (args i)) :
      Formula.rel r ts ∈ Γ → DerivN sig n Γ (.rel r ts)
  /-- Right introduction for truth `⊤`. -/
  | topR {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} :
      DerivN sig n Γ .top
  /-- Left elimination for falsum `⊥` (ex falso quodlibet). -/
  | botL {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx} :
      Formula.bot ∈ Γ → DerivN sig n Γ φ
  /-- Right introduction for conjunction `∧`. -/
  | andR {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx} :
      DerivN sig n Γ φ → DerivN sig n Γ ψ → DerivN sig (n + 1) Γ (.and φ ψ)
  /-- Left elimination for conjunction `∧`. -/
  | andL {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx} :
      Formula.and φ ψ ∈ Γ → DerivN sig n (φ :: ψ :: Γ) χ → DerivN sig (n + 1) Γ χ
  /-- First right introduction for disjunction `∨`. -/
  | orR1 {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx} :
      DerivN sig n Γ φ → DerivN sig (n + 1) Γ (.or φ ψ)
  /-- Second right introduction for disjunction `∨`. -/
  | orR2 {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx} :
      DerivN sig n Γ ψ → DerivN sig (n + 1) Γ (.or φ ψ)
  /-- Left elimination for disjunction `∨`. -/
  | orL {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx} :
      Formula.or φ ψ ∈ Γ → DerivN sig n (φ :: Γ) χ → DerivN sig n (ψ :: Γ) χ →
      DerivN sig (n + 1) Γ χ
  /-- Right introduction for implication `⇒`. -/
  | impR {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx} :
      DerivN sig n (φ :: Γ) ψ → DerivN sig (n + 1) Γ (.imp φ ψ)
  /-- Left elimination for implication `⇒` (G3i contraction-absorbing form). -/
  | impL {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx} :
      Formula.imp φ ψ ∈ Γ → DerivN sig n Γ φ → DerivN sig n (ψ :: Γ) χ →
      DerivN sig (n + 1) Γ χ
  /-- Right introduction for universal quantification `∀`. -/
  | allR {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
      {φ : Formula sig (s :: ctx)} :
      DerivN sig n (Γ.map (Formula.shift s)) φ → DerivN sig (n + 1) Γ (.all s φ)
  /-- Left instantiation for universal quantification `∀`. -/
  | allL {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
      {φ : Formula sig (s :: ctx)} {χ : Formula sig ctx} (t : Term sig ctx s) :
      Formula.all s φ ∈ Γ → DerivN sig n (Formula.subst0 φ t :: Γ) χ → DerivN sig (n + 1) Γ χ
  /-- Right witness introduction for existential quantification `∃`. -/
  | exR {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
      {φ : Formula sig (s :: ctx)} (t : Term sig ctx s) :
      DerivN sig n Γ (Formula.subst0 φ t) → DerivN sig (n + 1) Γ (.ex s φ)
  /-- Left elimination for existential quantification `∃`. -/
  | exL {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
      {φ : Formula sig (s :: ctx)} {χ : Formula sig ctx} :
      Formula.ex s φ ∈ Γ →
      DerivN sig n (φ :: Γ.map (Formula.shift s)) (Formula.shift s χ) →
      DerivN sig (n + 1) Γ χ
  /-- Right introduction (unit) for the lax attestation modality `k ▷ φ`. -/
  | attestR {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
      {k : PrincipalTerm sig ctx} {φ : Formula sig ctx} :
      DerivN sig n Γ φ → DerivN sig (n + 1) Γ (.attest k φ)
  /-- Left elimination (lax bind) for the attestation modality `k ▷ φ`. -/
  | attestL {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
      {k : PrincipalTerm sig ctx} {φ ψ : Formula sig ctx} :
      Formula.attest k φ ∈ Γ → DerivN sig n (φ :: Γ) (.attest k ψ) →
      DerivN sig (n + 1) Γ (.attest k ψ)
  /-- Right introduction for multi-principal knowledge `KB_Q(φ)`: `φ` must follow from assumptions
  in `Γ` that are already known to subsets `Q' ⊆ Q`. -/
  | knowR {n : ℕ} {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
      {Q : Set (PrincipalTerm sig ctx)} {φ : Formula sig ctx} :
      (∀ ψ ∈ Δ, ψ ∈ Γ ∧ ∃ Q' χ, ψ = .know Q' χ ∧ Q' ⊆ Q) →
      DerivN sig n Δ φ → DerivN sig (n + 1) Γ (.know Q φ)
  /-- Left elimination (truth / counit) for multi-principal knowledge `KB_Q(φ)`. -/
  | knowL {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
      {Q : Set (PrincipalTerm sig ctx)} {φ χ : Formula sig ctx} :
      Formula.know Q φ ∈ Γ → DerivN sig n (φ :: Γ) χ → DerivN sig (n + 1) Γ χ

/-- Cut-free derivability `Γ ⊢ φ` in Cyberlogic. -/
def Deriv (sig : Signature.{u}) {ctx : List sig.SortId}
    (Γ : List (Formula sig ctx)) (φ : Formula sig ctx) : Prop :=
  ∃ n, DerivN sig n Γ φ

/-- Gentzen sequent calculus for Cyberlogic extended with an explicit `cut` rule. -/
inductive DerivWithCut (sig : Signature.{u}) :
    ∀ {ctx : List sig.SortId}, List (Formula sig ctx) → Formula sig ctx → Prop where
  | ax {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {m : ℕ}
      {args : Fin m → sig.SortId} (r : sig.Rel m args)
      (ts : ∀ i : Fin m, Term sig ctx (args i)) :
      Formula.rel r ts ∈ Γ → DerivWithCut sig Γ (.rel r ts)
  | topR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} :
      DerivWithCut sig Γ .top
  | botL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx} :
      Formula.bot ∈ Γ → DerivWithCut sig Γ φ
  | andR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx} :
      DerivWithCut sig Γ φ → DerivWithCut sig Γ ψ → DerivWithCut sig Γ (.and φ ψ)
  | andL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx} :
      Formula.and φ ψ ∈ Γ → DerivWithCut sig (φ :: ψ :: Γ) χ → DerivWithCut sig Γ χ
  | orR1 {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx} :
      DerivWithCut sig Γ φ → DerivWithCut sig Γ (.or φ ψ)
  | orR2 {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx} :
      DerivWithCut sig Γ ψ → DerivWithCut sig Γ (.or φ ψ)
  | orL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx} :
      Formula.or φ ψ ∈ Γ → DerivWithCut sig (φ :: Γ) χ → DerivWithCut sig (ψ :: Γ) χ →
      DerivWithCut sig Γ χ
  | impR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx} :
      DerivWithCut sig (φ :: Γ) ψ → DerivWithCut sig Γ (.imp φ ψ)
  | impL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx} :
      Formula.imp φ ψ ∈ Γ → DerivWithCut sig Γ φ → DerivWithCut sig (ψ :: Γ) χ →
      DerivWithCut sig Γ χ
  | allR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
      {φ : Formula sig (s :: ctx)} :
      DerivWithCut sig (Γ.map (Formula.shift s)) φ → DerivWithCut sig Γ (.all s φ)
  | allL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
      {φ : Formula sig (s :: ctx)} {χ : Formula sig ctx} (t : Term sig ctx s) :
      Formula.all s φ ∈ Γ → DerivWithCut sig (Formula.subst0 φ t :: Γ) χ → DerivWithCut sig Γ χ
  | exR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
      {φ : Formula sig (s :: ctx)} (t : Term sig ctx s) :
      DerivWithCut sig Γ (Formula.subst0 φ t) → DerivWithCut sig Γ (.ex s φ)
  | exL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
      {φ : Formula sig (s :: ctx)} {χ : Formula sig ctx} :
      Formula.ex s φ ∈ Γ →
      DerivWithCut sig (φ :: Γ.map (Formula.shift s)) (Formula.shift s χ) →
      DerivWithCut sig Γ χ
  | attestR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
      {k : PrincipalTerm sig ctx} {φ : Formula sig ctx} :
      DerivWithCut sig Γ φ → DerivWithCut sig Γ (.attest k φ)
  | attestL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
      {k : PrincipalTerm sig ctx} {φ ψ : Formula sig ctx} :
      Formula.attest k φ ∈ Γ → DerivWithCut sig (φ :: Γ) (.attest k ψ) →
      DerivWithCut sig Γ (.attest k ψ)
  | knowR {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
      {Q : Set (PrincipalTerm sig ctx)} {φ : Formula sig ctx} :
      (∀ ψ ∈ Δ, ψ ∈ Γ ∧ ∃ Q' χ, ψ = .know Q' χ ∧ Q' ⊆ Q) →
      DerivWithCut sig Δ φ → DerivWithCut sig Γ (.know Q φ)
  | knowL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
      {Q : Set (PrincipalTerm sig ctx)} {φ χ : Formula sig ctx} :
      Formula.know Q φ ∈ Γ → DerivWithCut sig (φ :: Γ) χ → DerivWithCut sig Γ χ
  /-- Explicit Gentzen cut rule. -/
  | cut {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)} {φ χ : Formula sig ctx} :
      DerivWithCut sig Γ φ → DerivWithCut sig (φ :: Δ) χ → DerivWithCut sig (Γ ++ Δ) χ

private theorem subst0_rename_lift_shift {sig : Signature.{u}} {ctx : List sig.SortId}
    (s : sig.SortId) (φ : Formula sig (s :: ctx)) :
    Formula.subst0 (Formula.rename (Renaming.lift s (Renaming.shift s)) φ) (.var .zero) = φ :=
  Formula.subst0_rename_lift_shift φ

namespace DerivN

variable {sig : Signature.{u}}

/-- Derivability height is monotone: a proof of height at most `n` has height at most `m` for
any `n ≤ m`. -/
theorem mono {n m : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (hnm : n ≤ m) (d : DerivN sig n Γ φ) : DerivN sig m Γ φ := by
  induction d generalizing m with
  | ax r ts h => exact .ax r ts h
  | topR => exact .topR
  | botL h => exact .botL h
  | andR _ _ ih₁ ih₂ =>
    cases m with
    | zero => omega
    | succ m => exact .andR (ih₁ (by omega)) (ih₂ (by omega))
  | andL h _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .andL h (ih (by omega))
  | orR1 _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .orR1 (ih (by omega))
  | orR2 _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .orR2 (ih (by omega))
  | orL h _ _ ih₁ ih₂ =>
    cases m with
    | zero => omega
    | succ m => exact .orL h (ih₁ (by omega)) (ih₂ (by omega))
  | impR _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .impR (ih (by omega))
  | impL h _ _ ih₁ ih₂ =>
    cases m with
    | zero => omega
    | succ m => exact .impL h (ih₁ (by omega)) (ih₂ (by omega))
  | allR _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .allR (ih (by omega))
  | allL t h _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .allL t h (ih (by omega))
  | exR t _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .exR t (ih (by omega))
  | exL h _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .exL h (ih (by omega))
  | attestR _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .attestR (ih (by omega))
  | attestL h _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .attestL h (ih (by omega))
  | knowR hΔ _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .knowR hΔ (ih (by omega))
  | knowL h _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .knowL h (ih (by omega))

private theorem subset_cons {α : Type*} {a : α} {Γ Δ : List α} (h : ∀ x ∈ Γ, x ∈ Δ) :
    ∀ x ∈ a :: Γ, x ∈ a :: Δ := fun _ hx ↦
  (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ List.mem_cons_self)
    (fun hx ↦ List.mem_cons_of_mem _ (h _ hx))

/-- Height-preserving structural weakening (which simultaneously absorbs exchange and contraction
because contexts are checked by membership `x ∈ Γ`). -/
theorem weaken {n : ℕ} {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (d : DerivN sig n Γ φ) (hsub : ∀ x ∈ Γ, x ∈ Δ) : DerivN sig n Δ φ := by
  induction d with
  | ax r ts h => exact .ax r ts (hsub _ h)
  | topR => exact .topR
  | botL h => exact .botL (hsub _ h)
  | andR _ _ ih₁ ih₂ => exact .andR (ih₁ hsub) (ih₂ hsub)
  | andL h _ ih => exact .andL (hsub _ h) (ih (subset_cons (subset_cons hsub)))
  | orR1 _ ih => exact .orR1 (ih hsub)
  | orR2 _ ih => exact .orR2 (ih hsub)
  | orL h _ _ ih₁ ih₂ => exact .orL (hsub _ h) (ih₁ (subset_cons hsub)) (ih₂ (subset_cons hsub))
  | impR _ ih => exact .impR (ih (subset_cons hsub))
  | impL h _ _ ih₁ ih₂ => exact .impL (hsub _ h) (ih₁ hsub) (ih₂ (subset_cons hsub))
  | allR _ ih =>
    refine .allR (ih fun _ hx ↦ ?_)
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact List.mem_map_of_mem (hsub _ hy)
  | allL t h _ ih => exact .allL t (hsub _ h) (ih (subset_cons hsub))
  | exR t _ ih => exact .exR t (ih hsub)
  | exL h _ ih =>
    refine .exL (hsub _ h) (ih (subset_cons fun _ hx ↦ ?_))
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact List.mem_map_of_mem (hsub _ hy)
  | attestR _ ih => exact .attestR (ih hsub)
  | attestL h _ ih => exact .attestL (hsub _ h) (ih (subset_cons hsub))
  | knowR hΔ d _ => exact .knowR (fun ψ hψ ↦ ⟨hsub _ (hΔ ψ hψ).1, (hΔ ψ hψ).2⟩) d
  | knowL h _ ih => exact .knowL (hsub _ h) (ih (subset_cons hsub))

/-- Height-preserving simultaneous term substitution for cut-free derivations. -/
theorem subst {n : ℕ} {ctx ctx' : List sig.SortId} {Γ : List (Formula sig ctx)}
    {φ : Formula sig ctx} (σ : Subst sig ctx ctx') (d : DerivN sig n Γ φ) :
    DerivN sig n (Γ.map (Formula.subst σ)) (Formula.subst σ φ) := by
  induction d generalizing ctx' with
  | ax r ts h => exact .ax r (fun i ↦ Term.subst σ (ts i)) (List.mem_map_of_mem h)
  | topR => exact .topR
  | botL h => exact .botL (List.mem_map_of_mem h)
  | andR _ _ ih₁ ih₂ => exact .andR (ih₁ σ) (ih₂ σ)
  | andL h _ ih => exact .andL (List.mem_map_of_mem h) (ih σ)
  | orR1 _ ih => exact .orR1 (ih σ)
  | orR2 _ ih => exact .orR2 (ih σ)
  | orL h _ _ ih₁ ih₂ => exact .orL (List.mem_map_of_mem h) (ih₁ σ) (ih₂ σ)
  | impR _ ih => exact .impR (ih σ)
  | impL h _ _ ih₁ ih₂ => exact .impL (List.mem_map_of_mem h) (ih₁ σ) (ih₂ σ)
  | @allR _ _ Γ₀ s _ _ ih =>
    have hmap :
        (Γ₀.map (Formula.shift s)).map (Formula.subst (Subst.lift s σ)) =
          (Γ₀.map (Formula.subst σ)).map (Formula.shift s) := by
      rw [List.map_map, List.map_map]
      congr 1
      funext ψ
      exact Formula.subst_lift_shift s σ ψ
    exact .allR (hmap ▸ ih (Subst.lift s σ))
  | allL t h _ ih =>
    refine .allL (Term.subst σ t) (List.mem_map_of_mem h) ?_
    have hd := ih σ
    simp only [List.map_cons, Formula.subst_subst0] at hd
    exact hd
  | exR t _ ih =>
    have hd := ih σ
    rw [Formula.subst_subst0] at hd
    exact .exR (Term.subst σ t) hd
  | @exL _ _ Γ₀ s _ _ h _ ih =>
    have hmap :
        (Γ₀.map (Formula.shift s)).map (Formula.subst (Subst.lift s σ)) =
          (Γ₀.map (Formula.subst σ)).map (Formula.shift s) := by
      rw [List.map_map, List.map_map]
      congr 1
      funext ψ
      exact Formula.subst_lift_shift s σ ψ
    have hd := ih (Subst.lift s σ)
    simp only [List.map_cons, Formula.subst_lift_shift] at hd
    rw [hmap] at hd
    exact .exL (List.mem_map_of_mem h) hd
  | attestR _ ih => exact .attestR (ih σ)
  | attestL h _ ih => exact .attestL (List.mem_map_of_mem h) (ih σ)
  | @knowR _ _ _ Δ₀ _ _ hΔ _ ih =>
    refine .knowR (Δ := Δ₀.map (Formula.subst σ)) (fun ψ' hψ' ↦ ?_) (ih σ)
    rcases List.mem_map.mp hψ' with ⟨ψ, hψ, rfl⟩
    rcases hΔ ψ hψ with ⟨hΓ, Q', χ, rfl, hsub⟩
    exact ⟨List.mem_map_of_mem hΓ, Term.subst σ '' Q', Formula.subst σ χ, rfl,
      Set.image_mono hsub⟩
  | knowL h _ ih => exact .knowL (List.mem_map_of_mem h) (ih σ)

/-- Height-preserving variable shifting across a binder of sort `s`. -/
theorem shift {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {φ : Formula sig ctx} (s : sig.SortId) (d : DerivN sig n Γ φ) :
    DerivN sig n (Γ.map (Formula.shift s)) (Formula.shift s φ) := by
  have h := d.subst (Subst.ofRenaming (Renaming.shift s))
  have hmap : Γ.map (Formula.subst (Subst.ofRenaming (Renaming.shift s))) =
      Γ.map (Formula.shift s) :=
    List.map_congr_left (fun ψ _ ↦ Formula.subst_ofRenaming (Renaming.shift s) ψ)
  rw [hmap, Formula.subst_ofRenaming] at h
  exact h

end DerivN

namespace Deriv

variable {sig : Signature.{u}}

/-- Extract a height-bounded derivation from `Deriv`. -/
theorem toDerivN {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (d : Deriv sig Γ φ) : ∃ n, DerivN sig n Γ φ := d

/-- Structural weakening for cut-free derivability. -/
theorem weaken {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (d : Deriv sig Γ φ) (hsub : ∀ x ∈ Γ, x ∈ Δ) : Deriv sig Δ φ :=
  let ⟨n, hn⟩ := d; ⟨n, hn.weaken hsub⟩

/-- Simultaneous substitution for cut-free derivability. -/
theorem subst {ctx ctx' : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (σ : Subst sig ctx ctx') (d : Deriv sig Γ φ) :
    Deriv sig (Γ.map (Formula.subst σ)) (Formula.subst σ φ) :=
  let ⟨n, hn⟩ := d; ⟨n, hn.subst σ⟩

/-- Variable shifting for cut-free derivability. -/
theorem shift {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (s : sig.SortId) (d : Deriv sig Γ φ) :
    Deriv sig (Γ.map (Formula.shift s)) (Formula.shift s φ) :=
  let ⟨n, hn⟩ := d; ⟨n, hn.shift s⟩

/-- Atomic identity rule lifted to `Deriv`. -/
theorem ax {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {m : ℕ}
    {args : Fin m → sig.SortId} (r : sig.Rel m args)
    (ts : ∀ i : Fin m, Term sig ctx (args i)) (h : Formula.rel r ts ∈ Γ) :
    Deriv sig Γ (.rel r ts) :=
  ⟨0, .ax r ts h⟩

/-- Right introduction for `⊤` lifted to `Deriv`. -/
theorem topR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} : Deriv sig Γ .top :=
  ⟨0, .topR⟩

/-- Left elimination for `⊥` lifted to `Deriv`. -/
theorem botL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (h : Formula.bot ∈ Γ) : Deriv sig Γ φ :=
  ⟨0, .botL h⟩

/-- Right introduction for `∧` lifted to `Deriv`. -/
theorem andR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx}
    (d₁ : Deriv sig Γ φ) (d₂ : Deriv sig Γ ψ) : Deriv sig Γ (.and φ ψ) :=
  let ⟨n₁, h₁⟩ := d₁
  let ⟨n₂, h₂⟩ := d₂
  ⟨max n₁ n₂ + 1, .andR (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

/-- Left elimination for `∧` lifted to `Deriv`. -/
theorem andL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx}
    (h : Formula.and φ ψ ∈ Γ) (d : Deriv sig (φ :: ψ :: Γ) χ) : Deriv sig Γ χ :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .andL h hn⟩

/-- First right introduction for `∨` lifted to `Deriv`. -/
theorem orR1 {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx}
    (d : Deriv sig Γ φ) : Deriv sig Γ (.or φ ψ) :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .orR1 hn⟩

/-- Second right introduction for `∨` lifted to `Deriv`. -/
theorem orR2 {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx}
    (d : Deriv sig Γ ψ) : Deriv sig Γ (.or φ ψ) :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .orR2 hn⟩

/-- Left elimination for `∨` lifted to `Deriv`. -/
theorem orL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx}
    (h : Formula.or φ ψ ∈ Γ) (d₁ : Deriv sig (φ :: Γ) χ) (d₂ : Deriv sig (ψ :: Γ) χ) :
    Deriv sig Γ χ :=
  let ⟨n₁, h₁⟩ := d₁
  let ⟨n₂, h₂⟩ := d₂
  ⟨max n₁ n₂ + 1, .orL h (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

/-- Right introduction for `⇒` lifted to `Deriv`. -/
theorem impR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx}
    (d : Deriv sig (φ :: Γ) ψ) : Deriv sig Γ (.imp φ ψ) :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .impR hn⟩

/-- Left elimination for `⇒` lifted to `Deriv`. -/
theorem impL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ χ : Formula sig ctx}
    (h : Formula.imp φ ψ ∈ Γ) (d₁ : Deriv sig Γ φ) (d₂ : Deriv sig (ψ :: Γ) χ) :
    Deriv sig Γ χ :=
  let ⟨n₁, h₁⟩ := d₁
  let ⟨n₂, h₂⟩ := d₂
  ⟨max n₁ n₂ + 1, .impL h (h₁.mono (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

/-- Right introduction for `∀` lifted to `Deriv`. -/
theorem allR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
    {φ : Formula sig (s :: ctx)} (d : Deriv sig (Γ.map (Formula.shift s)) φ) :
    Deriv sig Γ (.all s φ) :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .allR hn⟩

/-- Left instantiation for `∀` lifted to `Deriv`. -/
theorem allL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
    {φ : Formula sig (s :: ctx)} {χ : Formula sig ctx} (t : Term sig ctx s)
    (h : Formula.all s φ ∈ Γ) (d : Deriv sig (Formula.subst0 φ t :: Γ) χ) : Deriv sig Γ χ :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .allL t h hn⟩

/-- Right introduction for `∃` lifted to `Deriv`. -/
theorem exR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
    {φ : Formula sig (s :: ctx)} (t : Term sig ctx s) (d : Deriv sig Γ (Formula.subst0 φ t)) :
    Deriv sig Γ (.ex s φ) :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .exR t hn⟩

/-- Left elimination for `∃` lifted to `Deriv`. -/
theorem exL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
    {φ : Formula sig (s :: ctx)} {χ : Formula sig ctx} (h : Formula.ex s φ ∈ Γ)
    (d : Deriv sig (φ :: Γ.map (Formula.shift s)) (Formula.shift s χ)) : Deriv sig Γ χ :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .exL h hn⟩

/-- Right introduction for attestation `k ▷ φ` lifted to `Deriv`. -/
theorem attestR {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {k : PrincipalTerm sig ctx} {φ : Formula sig ctx} (d : Deriv sig Γ φ) :
    Deriv sig Γ (.attest k φ) :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .attestR hn⟩

/-- Left elimination for attestation `k ▷ φ` lifted to `Deriv`. -/
theorem attestL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {k : PrincipalTerm sig ctx} {φ ψ : Formula sig ctx} (h : Formula.attest k φ ∈ Γ)
    (d : Deriv sig (φ :: Γ) (.attest k ψ)) : Deriv sig Γ (.attest k ψ) :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .attestL h hn⟩

/-- Right introduction for knowledge `KB_Q(φ)` lifted to `Deriv`. -/
theorem knowR {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
    {Q : Set (PrincipalTerm sig ctx)} {φ : Formula sig ctx}
    (hΔ : ∀ ψ ∈ Δ, ψ ∈ Γ ∧ ∃ Q' χ, ψ = .know Q' χ ∧ Q' ⊆ Q) (d : Deriv sig Δ φ) :
    Deriv sig Γ (.know Q φ) :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .knowR hΔ hn⟩

/-- Left elimination for knowledge `KB_Q(φ)` lifted to `Deriv`. -/
theorem knowL {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {Q : Set (PrincipalTerm sig ctx)} {φ χ : Formula sig ctx} (h : Formula.know Q φ ∈ Γ)
    (d : Deriv sig (φ :: Γ) χ) : Deriv sig Γ χ :=
  let ⟨n, hn⟩ := d; ⟨n + 1, .knowL h hn⟩

/-- General identity axiom: every formula `φ` is derivable from any context containing `φ`. -/
theorem id {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} (φ : Formula sig ctx)
    (h : φ ∈ Γ) : Deriv sig Γ φ := by
  induction φ with
  | top => exact topR
  | bot => exact botL h
  | rel r ts => exact ax r ts h
  | attest _ _ ih => exact attestL h (attestR (ih List.mem_cons_self))
  | know Q φ ih =>
    refine knowR (Δ := [.know Q φ]) (fun ψ hψ ↦ ?_)
      (knowL List.mem_cons_self (ih List.mem_cons_self))
    simp only [List.mem_singleton] at hψ
    exact ⟨hψ ▸ h, Q, φ, hψ, Set.Subset.rfl⟩
  | and _ _ ih₁ ih₂ =>
    exact andL h (andR (ih₁ List.mem_cons_self) (ih₂ (List.mem_cons_of_mem _ List.mem_cons_self)))
  | or _ _ ih₁ ih₂ =>
    exact orL h (orR1 (ih₁ List.mem_cons_self)) (orR2 (ih₂ List.mem_cons_self))
  | imp _ _ ih₁ ih₂ =>
    exact impR (impL (List.mem_cons_of_mem _ h) (ih₁ List.mem_cons_self) (ih₂ List.mem_cons_self))
  | all s φ ih =>
    refine allR (allL (.var .zero) (List.mem_map_of_mem h) ?_)
    have hsub := subst0_rename_lift_shift s φ
    simpa only [Formula.shift_all, hsub] using ih List.mem_cons_self
  | ex s φ ih =>
    refine exL h (exR (.var .zero) ?_)
    have hsub := subst0_rename_lift_shift s φ
    simpa only [Formula.shift_ex, hsub] using ih List.mem_cons_self

private theorem mem_append_cons_of_mem_cons {α : Type*} {a b : α} {Γ Δ : List α}
    (h : a ∈ b :: Δ) : a = b ∨ a ∈ Γ ++ Δ :=
  (List.mem_cons.mp h).elim (fun hEq ↦ Or.inl hEq) (fun hΔ ↦ Or.inr (List.mem_append_right Γ hΔ))

private theorem weaken_cons_append {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
    {x C : Formula sig ctx} (d : Deriv sig (Γ ++ x :: Δ) C) : Deriv sig (x :: (Γ ++ Δ)) C :=
  d.weaken (fun _ hy ↦ by
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_cons_of_mem _ (List.mem_append_left Δ hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right Γ hy))

private theorem weaken_cons2_append {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
    {x y C : Formula sig ctx} (d : Deriv sig (Γ ++ x :: y :: Δ) C) :
    Deriv sig (x :: y :: (Γ ++ Δ)) C :=
  d.weaken (fun _ hz ↦ by
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left Δ hz))
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right Γ hz)))

private theorem weaken_swap1 {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {a b C : Formula sig ctx} (d : DerivN sig n (a :: b :: Γ) C) :
    DerivN sig n (b :: a :: Γ) C :=
  d.weaken (fun _ hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

private theorem weaken_swap2 {n : ℕ} {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {a b c C : Formula sig ctx} (d : DerivN sig n (a :: b :: c :: Γ) C) :
    DerivN sig n (c :: a :: b :: Γ) C :=
  d.weaken (fun _ hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))

private theorem weaken_append_idem {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
    {C : Formula sig ctx} (d : Deriv sig (Γ ++ (Γ ++ Δ)) C) : Deriv sig (Γ ++ Δ) C :=
  d.weaken (fun _ hx ↦ (List.mem_append.mp hx).elim (List.mem_append_left Δ) _root_.id)

private theorem weaken_ex_shift {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
    {s : sig.SortId} {φ C : Formula sig (s :: ctx)}
    (d : Deriv sig ((φ :: Γ.map (Formula.shift s)) ++ Δ.map (Formula.shift s)) C) :
    Deriv sig (φ :: (Γ ++ Δ).map (Formula.shift s)) C :=
  d.weaken (fun _ hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left Δ hy))
    · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right Γ hy)))

private theorem weaken_ex_shift_right {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
    {s : sig.SortId} {φ C : Formula sig (s :: ctx)}
    (d : Deriv sig (Γ.map (Formula.shift s) ++ φ :: Δ.map (Formula.shift s)) C) :
    Deriv sig (φ :: (Γ ++ Δ).map (Formula.shift s)) C :=
  d.weaken (fun _ hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left Δ hy))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right Γ hy)))

private theorem cut_admissible_aux :
    ∀ (sz : ℕ) (m : ℕ) {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)}
      {A C : Formula sig ctx} {n₁ n₂ : ℕ},
      A.size ≤ sz → n₁ + n₂ ≤ m →
      DerivN sig n₁ Γ A → DerivN sig n₂ (A :: Δ) C → Deriv sig (Γ ++ Δ) C := by
  intro sz
  induction sz using Nat.strong_induction_on with
  | ind sz ihSz =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihM =>
      intro ctx Γ Δ A C n₁ n₂ hsz hm d₁ d₂
      have cutSame : ∀ {ctx' : List sig.SortId} {Γ' Δ' : List (Formula sig ctx')}
          {A' C' : Formula sig ctx'} {k₁ k₂ : ℕ},
          A'.size ≤ sz → k₁ + k₂ < m →
          DerivN sig k₁ Γ' A' → DerivN sig k₂ (A' :: Δ') C' → Deriv sig (Γ' ++ Δ') C' :=
        fun {_ _ _ _ _ k₁ k₂} hA' hk hd₁ hd₂ ↦ ihM (k₁ + k₂) hk hA' le_rfl hd₁ hd₂
      have cutSmaller : ∀ {ctx' : List sig.SortId} {Γ' Δ' : List (Formula sig ctx')}
          {B C' : Formula sig ctx'},
          B.size < sz → Deriv sig Γ' B → Deriv sig (B :: Δ') C' → Deriv sig (Γ' ++ Δ') C' := by
        intro ctx' Γ' Δ' B C' hB ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        exact ihSz B.size hB (k₁ + k₂) le_rfl le_rfl hk₁ hk₂
      have permL : ∀ {n₁' : ℕ}, n₁' < n₁ →
          ∀ {Γ' : List (Formula sig ctx)}, DerivN sig n₁' Γ' A → Deriv sig (Γ' ++ Δ) C :=
        fun hn₁' _ d₁' ↦ cutSame hsz (by omega) d₁' d₂
      have permExL : ∀ {n₁' : ℕ} {s : sig.SortId} {φ : Formula sig (s :: ctx)},
          n₁' < n₁ → Formula.ex s φ ∈ Γ →
          DerivN sig n₁' (φ :: Γ.map (Formula.shift s)) (Formula.shift s A) →
          Deriv sig (Γ ++ Δ) C :=
        fun hn₁' h d₁' ↦
          exL (List.mem_append_left Δ h)
            (weaken_ex_shift (cutSame (by simpa using hsz) (by omega) d₁' (d₂.shift _)))
      cases d₂ with
      | ax r ts hmem =>
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · exact hEq ▸ ⟨n₁, d₁.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
        · exact ax r ts hΔ
      | topR => exact topR
      | botL hmem =>
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · subst hEq
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t h d₁' => exact allL t (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · exact botL hΔ
      | andR d₂a d₂b =>
        exact andR (cutSame hsz (by omega) d₁ d₂a) (cutSame hsz (by omega) d₁ d₂b)
      | andL hmem d₂' =>
        have h₂ : Deriv sig (_ :: _ :: (Γ ++ Δ)) C :=
          weaken_cons2_append (cutSame hsz (by omega) d₁ (weaken_swap2 d₂'))
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · subst hEq
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | andR d₁a d₁b =>
            have hc₁ := cutSmaller (by simp only [Formula.size_and] at hsz; omega) ⟨_, d₁a⟩ h₂
            have hc₂ := cutSmaller (by simp only [Formula.size_and] at hsz; omega)
              ⟨_, d₁b⟩ (weaken_cons_append hc₁)
            exact weaken_append_idem (weaken_append_idem hc₂)
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t h d₁' => exact allL t (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · exact andL hΔ h₂
      | orR1 d₂' => exact orR1 (cutSame hsz (by omega) d₁ d₂')
      | orR2 d₂' => exact orR2 (cutSame hsz (by omega) d₁ d₂')
      | orL hmem d₂a d₂b =>
        have h₂a : Deriv sig (_ :: (Γ ++ Δ)) C :=
          weaken_cons_append (cutSame hsz (by omega) d₁ (weaken_swap1 d₂a))
        have h₂b : Deriv sig (_ :: (Γ ++ Δ)) C :=
          weaken_cons_append (cutSame hsz (by omega) d₁ (weaken_swap1 d₂b))
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · subst hEq
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | orR1 d₁' =>
            exact weaken_append_idem
              (cutSmaller (by simp only [Formula.size_or] at hsz; omega) ⟨_, d₁'⟩ h₂a)
          | orR2 d₁' =>
            exact weaken_append_idem
              (cutSmaller (by simp only [Formula.size_or] at hsz; omega) ⟨_, d₁'⟩ h₂b)
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t h d₁' => exact allL t (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · exact orL hΔ h₂a h₂b
      | impR d₂' =>
        exact impR (weaken_cons_append (cutSame hsz (by omega) d₁ (weaken_swap1 d₂')))
      | impL hmem d₂a d₂b =>
        have h₂a : Deriv sig (Γ ++ Δ) _ := cutSame hsz (by omega) d₁ d₂a
        have h₂b : Deriv sig (_ :: (Γ ++ Δ)) C :=
          weaken_cons_append (cutSame hsz (by omega) d₁ (weaken_swap1 d₂b))
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · subst hEq
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | impR d₁' =>
            have hc₁ := cutSmaller (by simp only [Formula.size_imp] at hsz; omega) h₂a ⟨_, d₁'⟩
            have hc₂ := cutSmaller (by simp only [Formula.size_imp] at hsz; omega) hc₁ h₂b
            exact hc₂.weaken (fun _ hx ↦ by
              rcases List.mem_append.mp hx with hx | hx
              · exact (List.mem_append.mp hx).elim _root_.id (List.mem_append_left Δ)
              · exact hx)
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t h d₁' => exact allL t (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · exact impL hΔ h₂a h₂b
      | allR d₂' =>
        have hcut := cutSame (by simpa using hsz) (by omega) (d₁.shift _) d₂'
        exact allR (by simpa only [List.map_append] using hcut)
      | @allL _ _ _ s φ _ t hmem d₂' =>
        have h₂ : Deriv sig (Formula.subst0 φ t :: (Γ ++ Δ)) C :=
          weaken_cons_append (cutSame hsz (by omega) d₁ (weaken_swap1 d₂'))
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · subst hEq
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | allR d₁' =>
            have hinst : Deriv sig Γ (Formula.subst0 φ t) := by
              have hs := d₁'.subst (Subst.single t)
              have hmap : (Γ.map (Formula.shift s)).map (Formula.subst (Subst.single t)) = Γ := by
                rw [List.map_map]
                have hfn : Formula.subst (Subst.single t) ∘ Formula.shift s = _root_.id :=
                  funext fun x ↦ Formula.subst0_shift x t
                rw [hfn, List.map_id]
              exact ⟨_, hmap ▸ hs⟩
            exact weaken_append_idem
              (cutSmaller (by simp only [Formula.size_subst0, Formula.size_all] at hsz ⊢; omega)
                hinst h₂)
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t' h d₁' =>
            exact allL t' (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · exact allL t hΔ h₂
      | exR t d₂' => exact exR t (cutSame hsz (by omega) d₁ d₂')
      | @exL _ _ _ s φ _ hmem d₂' =>
        have h₂ : Deriv sig (φ :: (Γ ++ Δ).map (Formula.shift s)) (Formula.shift s C) :=
          weaken_ex_shift_right (cutSame (by simpa using hsz) (by omega) (d₁.shift s)
            (weaken_swap1 d₂'))
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · subst hEq
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | exR t d₁' =>
            have h₂i : Deriv sig (Formula.subst0 φ t :: (Γ ++ Δ)) C := by
              have hs := h₂.subst (Subst.single t)
              have hmap : ((Γ ++ Δ).map (Formula.shift s)).map (Formula.subst (Subst.single t)) =
                  Γ ++ Δ := by
                rw [List.map_map]
                have hfn : Formula.subst (Subst.single t) ∘ Formula.shift s = _root_.id :=
                  funext fun x ↦ Formula.subst0_shift x t
                rw [hfn, List.map_id]
              rw [List.map_cons, hmap] at hs
              exact (Formula.subst0_shift C t) ▸ hs
            exact weaken_append_idem
              (cutSmaller (by simp only [Formula.size_subst0, Formula.size_ex] at hsz ⊢; omega)
                ⟨_, d₁'⟩ h₂i)
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t h d₁' => exact allL t (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · exact exL hΔ h₂
      | attestR d₂' => exact attestR (cutSame hsz (by omega) d₁ d₂')
      | attestL hmem d₂' =>
        have h₂ : Deriv sig (_ :: (Γ ++ Δ)) (.attest _ _) :=
          weaken_cons_append (cutSame hsz (by omega) d₁ (weaken_swap1 d₂'))
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · subst hEq
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | attestR d₁' =>
            exact weaken_append_idem
              (cutSmaller (by simp only [Formula.size_attest] at hsz; omega) ⟨_, d₁'⟩ h₂)
          | attestL h d₁' =>
            exact attestL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t h d₁' => exact allL t (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · exact attestL hΔ h₂
      | @knowR n₂' _ _ Δ₂ Q' D hΔ₂ d₂' =>
        classical
        by_cases hA : A ∈ Δ₂
        · rcases (hΔ₂ A hA).2 with ⟨Q, B, rfl, hQQ'⟩
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | @knowR n₁' _ _ Δ₁ _ _ hΔ₁ d₁' =>
            have hd₁f : DerivN sig (n₁' + 1) Δ₁ (.know Q B) :=
              .knowR (fun ψ hψ ↦ ⟨hψ, (hΔ₁ ψ hψ).2⟩) d₁'
            let Δ₂' := Δ₂.filter (fun ψ ↦ decide (ψ ≠ .know Q B))
            have hd₂w : DerivN sig n₂' (.know Q B :: Δ₂') D :=
              d₂'.weaken (fun ψ hψ ↦ by
                by_cases hEq : ψ = .know Q B
                · exact hEq ▸ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hψ, decide_eq_true hEq⟩))
            have hcut : Deriv sig (Δ₁ ++ Δ₂') D := cutSame hsz (by omega) hd₁f hd₂w
            refine knowR (Δ := Δ₁ ++ Δ₂') (fun ψ hψ ↦ ?_) hcut
            rcases List.mem_append.mp hψ with h₁ | h₂
            · rcases hΔ₁ ψ h₁ with ⟨hΓ, Q'', χ, rfl, hsub⟩
              exact ⟨List.mem_append_left Δ hΓ, Q'', χ, rfl, Set.Subset.trans hsub hQQ'⟩
            · rcases List.mem_filter.mp h₂ with ⟨hΔ₂mem, hne⟩
              have hne' : ψ ≠ .know Q B := of_decide_eq_true hne
              rcases hΔ₂ ψ hΔ₂mem with ⟨hAD, hQ''⟩
              rcases List.mem_cons.mp hAD with hEq | hΔmem
              · exact absurd hEq hne'
              · exact ⟨List.mem_append_right Γ hΔmem, hQ''⟩
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t h d₁' => exact allL t (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · refine knowR (Δ := Δ₂) (fun ψ hψ ↦ ?_) ⟨_, d₂'⟩
          rcases hΔ₂ ψ hψ with ⟨hAD, hQ''⟩
          rcases List.mem_cons.mp hAD with rfl | hΔmem
          · exact absurd hψ hA
          · exact ⟨List.mem_append_right Γ hΔmem, hQ''⟩
      | knowL hmem d₂' =>
        have h₂ : Deriv sig (_ :: (Γ ++ Δ)) C :=
          weaken_cons_append (cutSame hsz (by omega) d₁ (weaken_swap1 d₂'))
        rcases mem_append_cons_of_mem_cons (Γ := Γ) hmem with hEq | hΔ
        · subst hEq
          cases d₁ with
          | botL h => exact botL (List.mem_append_left Δ h)
          | knowR hΔ₁ d₁' =>
            have hd₁w : Deriv sig Γ _ := ⟨_, d₁'.weaken (fun ψ hψ ↦ (hΔ₁ ψ hψ).1)⟩
            exact weaken_append_idem
              (cutSmaller (by simp only [Formula.size_know] at hsz; omega) hd₁w h₂)
          | andL h d₁' => exact andL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | orL h d₁a d₁b =>
            exact orL (List.mem_append_left Δ h)
              (permL (Nat.lt_succ_self _) d₁a) (permL (Nat.lt_succ_self _) d₁b)
          | impL h d₁a d₁b =>
            exact impL (List.mem_append_left Δ h)
              ⟨_, d₁a.weaken (fun _ hx ↦ List.mem_append_left Δ hx)⟩
              (permL (Nat.lt_succ_self _) d₁b)
          | allL t h d₁' => exact allL t (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
          | exL h d₁' => exact permExL (Nat.lt_succ_self _) h d₁'
          | knowL h d₁' => exact knowL (List.mem_append_left Δ h) (permL (Nat.lt_succ_self _) d₁')
        · exact knowL hΔ h₂

/-- Admissibility of the Gentzen cut rule in cut-free Cyberlogic (`main.tex:486`). -/
theorem cut {ctx : List sig.SortId} {Γ Δ : List (Formula sig ctx)} {φ χ : Formula sig ctx}
    (d₁ : Deriv sig Γ φ) (d₂ : Deriv sig (φ :: Δ) χ) : Deriv sig (Γ ++ Δ) χ :=
  let ⟨n₁, h₁⟩ := d₁
  let ⟨n₂, h₂⟩ := d₂
  cut_admissible_aux φ.size (n₁ + n₂) le_rfl le_rfl h₁ h₂

/-- Same-context cut rule derived from `Deriv.cut` and weakening. -/
theorem cut_same {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ χ : Formula sig ctx}
    (d₁ : Deriv sig Γ φ) (d₂ : Deriv sig (φ :: Γ) χ) : Deriv sig Γ χ :=
  (cut d₁ d₂).weaken (fun _ hx ↦ (List.mem_append.mp hx).elim _root_.id _root_.id)

/-- Modus ponens derived from `Deriv.cut` and `impL`. -/
theorem mp {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx}
    (d₁ : Deriv sig Γ (.imp φ ψ)) (d₂ : Deriv sig Γ φ) : Deriv sig Γ ψ :=
  cut_same d₁ (impL List.mem_cons_self (d₂.weaken (fun _ h ↦ List.mem_cons_of_mem _ h))
    (Deriv.id ψ List.mem_cons_self))

/-- Conjunction projection (left) derived via cut. -/
theorem andE1 {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx}
    (d : Deriv sig Γ (.and φ ψ)) : Deriv sig Γ φ :=
  cut_same d (andL List.mem_cons_self (Deriv.id φ List.mem_cons_self))

/-- Conjunction projection (right) derived via cut. -/
theorem andE2 {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ ψ : Formula sig ctx}
    (d : Deriv sig Γ (.and φ ψ)) : Deriv sig Γ ψ :=
  cut_same d (andL List.mem_cons_self (Deriv.id ψ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Universal instantiation derived via cut. -/
theorem allE {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {s : sig.SortId}
    {φ : Formula sig (s :: ctx)} (t : Term sig ctx s) (d : Deriv sig Γ (.all s φ)) :
    Deriv sig Γ (Formula.subst0 φ t) :=
  cut_same d (allL t List.mem_cons_self (Deriv.id _ List.mem_cons_self))

/-- Cut elimination for the Gentzen sequent calculus of Cyberlogic (`main.tex:486`): every
derivation using the `cut` rule can be transformed into a cut-free derivation. -/
theorem cut_elimination {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (d : DerivWithCut sig Γ φ) : Deriv sig Γ φ := by
  induction d with
  | ax r ts h => exact ax r ts h
  | topR => exact topR
  | botL h => exact botL h
  | andR _ _ ih₁ ih₂ => exact andR ih₁ ih₂
  | andL h _ ih => exact andL h ih
  | orR1 _ ih => exact orR1 ih
  | orR2 _ ih => exact orR2 ih
  | orL h _ _ ih₁ ih₂ => exact orL h ih₁ ih₂
  | impR _ ih => exact impR ih
  | impL h _ _ ih₁ ih₂ => exact impL h ih₁ ih₂
  | allR _ ih => exact allR ih
  | allL t h _ ih => exact allL t h ih
  | exR t _ ih => exact exR t ih
  | exL h _ ih => exact exL h ih
  | attestR _ ih => exact attestR ih
  | attestL h _ ih => exact attestL h ih
  | knowR hΔ _ ih => exact knowR hΔ ih
  | knowL h _ ih => exact knowL h ih
  | cut _ _ ih₁ ih₂ => exact cut ih₁ ih₂

/-- Every cut-free derivation embeds into the sequent calculus with cut. -/
theorem toDerivWithCut {ctx : List sig.SortId} {Γ : List (Formula sig ctx)} {φ : Formula sig ctx}
    (d : Deriv sig Γ φ) : DerivWithCut sig Γ φ := by
  rcases d with ⟨n, hn⟩
  induction hn with
  | ax r ts h => exact .ax r ts h
  | topR => exact .topR
  | botL h => exact .botL h
  | andR _ _ ih₁ ih₂ => exact .andR ih₁ ih₂
  | andL h _ ih => exact .andL h ih
  | orR1 _ ih => exact .orR1 ih
  | orR2 _ ih => exact .orR2 ih
  | orL h _ _ ih₁ ih₂ => exact .orL h ih₁ ih₂
  | impR _ ih => exact .impR ih
  | impL h _ _ ih₁ ih₂ => exact .impL h ih₁ ih₂
  | allR _ ih => exact .allR ih
  | allL t h _ ih => exact .allL t h ih
  | exR t _ ih => exact .exR t ih
  | exL h _ ih => exact .exL h ih
  | attestR _ ih => exact .attestR ih
  | attestL h _ ih => exact .attestL h ih
  | knowR hΔ _ ih => exact .knowR hΔ ih
  | knowL h _ ih => exact .knowL h ih

/-- Equivalence of derivability with and without the cut rule (`main.tex:486`). -/
theorem derivWithCut_iff_deriv {ctx : List sig.SortId} {Γ : List (Formula sig ctx)}
    {φ : Formula sig ctx} :
    DerivWithCut sig Γ φ ↔ Deriv sig Γ φ :=
  ⟨cut_elimination, toDerivWithCut⟩

/-! ### Metatheoretic Consequences of Cut Elimination -/

/-- Logical consistency of Cyberlogic: `⊥` is not derivable in the empty context. -/
theorem consistency {ctx : List sig.SortId} : ¬ Deriv sig (ctx := ctx) [] .bot := by
  rintro ⟨_, hn⟩
  cases hn with
  | botL h | andL h _ | orL h _ _ | impL h _ _ | allL _ h _ | exL h _ | knowL h _ =>
    exact List.not_mem_nil h

/-- Constructive disjunction property of Cyberlogic: a closed proof of `φ ∨ ψ` yields a proof of
`φ` or a proof of `ψ`. -/
theorem disjunction_property {ctx : List sig.SortId} {φ ψ : Formula sig ctx}
    (d : Deriv sig [] (.or φ ψ)) : Deriv sig [] φ ∨ Deriv sig [] ψ := by
  rcases d with ⟨_, hn⟩
  cases hn with
  | orR1 h => exact Or.inl ⟨_, h⟩
  | orR2 h => exact Or.inr ⟨_, h⟩
  | botL h | andL h _ | orL h _ _ | impL h _ _ | allL _ h _ | exL h _ | knowL h _ =>
    exact absurd h List.not_mem_nil

/-- Constructive existence property of Cyberlogic: a proof of `(∃ x : s) φ` in the empty context
yields an explicit witness term `t` of sort `s`. -/
theorem existence_property {ctx : List sig.SortId} {s : sig.SortId}
    {φ : Formula sig (s :: ctx)} (d : Deriv sig [] (.ex s φ)) :
    ∃ t : Term sig ctx s, Deriv sig [] (Formula.subst0 φ t) := by
  rcases d with ⟨_, hn⟩
  cases hn with
  | exR t h => exact ⟨t, _, h⟩
  | botL h | andL h _ | orL h _ _ | impL h _ _ | allL _ h _ | exL h _ | knowL h _ =>
    exact absurd h List.not_mem_nil

end Deriv

/-! ### Integration with `Cslib.Logic.InferenceSystem` -/

/-- Tag type for the Cyberlogic sequent inference system over signature `sig`. -/
structure CyberlogicSequentSystem (sig : Signature.{u}) (ctx : List sig.SortId) : Type where

/-- Tag type for the Cyberlogic empty-context theorem inference system over signature `sig`. -/
structure CyberlogicFormulaSystem (sig : Signature.{u}) (ctx : List sig.SortId) : Type where

/-- A Cyberlogic sequent `Γ ⊢ φ`. -/
abbrev Sequent (sig : Signature.{u}) (ctx : List sig.SortId) : Type u :=
  List (Formula sig ctx) × Formula sig ctx

instance instInferenceSystemSequent {sig : Signature.{u}} {ctx : List sig.SortId} :
    Cslib.Logic.InferenceSystem (CyberlogicSequentSystem sig ctx) (Sequent sig ctx) where
  derivation s := PLift (Deriv sig s.1 s.2)

instance instInferenceSystemFormula {sig : Signature.{u}} {ctx : List sig.SortId} :
    Cslib.Logic.InferenceSystem (CyberlogicFormulaSystem sig ctx) (Formula sig ctx) where
  derivation φ := PLift (Deriv sig [] φ)

/-- Cyberlogic is an intuitionistic inference system in the sense of `Cslib.Logic`
(`Cslib.Logic.InferenceSystem.IsIntuitionistic`). -/
instance instIsIntuitionisticFormula {sig : Signature.{u}} {ctx : List sig.SortId} :
    Cslib.Logic.InferenceSystem.IsIntuitionistic
      (CyberlogicFormulaSystem sig ctx) (Formula sig ctx) where
  derivationBotImp _ := ⟨Deriv.impR (Deriv.botL List.mem_cons_self)⟩

/-- `Cslib.Logic.InferenceSystem.DerivableIn` on `CyberlogicFormulaSystem` agrees with empty-context
`Deriv`. -/
theorem derivableIn_formula_iff {sig : Signature.{u}} {ctx : List sig.SortId}
    (φ : Formula sig ctx) :
    Cslib.Logic.InferenceSystem.DerivableIn (CyberlogicFormulaSystem sig ctx) φ ↔
      Deriv sig [] φ :=
  ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩

/-! ### Chapter 2 Attestation Laws (`main.tex:429-439, 488-493`) -/

section AttestationLaws

variable {sig : Signature.{u}} {ctx : List sig.SortId}

/-- Unit (lax return) law for attestation (`main.tex:429`): `⊢ φ ⇒ (k ▷ φ)`. -/
theorem attest_unit (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Deriv sig [] (.imp φ (.attest k φ)) :=
  Deriv.impR (Deriv.attestR (Deriv.id φ List.mem_cons_self))

/-- Bind (lax modality) law for attestation (`main.tex:431-432`):
`⊢ (φ ⇒ k ▷ ψ) ⇒ ((k ▷ φ) ⇒ (k ▷ ψ))`. -/
theorem attest_bind (k : PrincipalTerm sig ctx) (φ ψ : Formula sig ctx) :
    Deriv sig [] (.imp (.imp φ (.attest k ψ)) (.imp (.attest k φ) (.attest k ψ))) :=
  Deriv.impR (Deriv.impR (Deriv.attestL List.mem_cons_self
    (Deriv.impL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (Deriv.id φ List.mem_cons_self)
      (Deriv.id (.attest k ψ) List.mem_cons_self))))

/-- Functoriality (monotonicity) of attestation: `⊢ (φ ⇒ ψ) ⇒ ((k ▷ φ) ⇒ (k ▷ ψ))`. -/
theorem attest_map (k : PrincipalTerm sig ctx) (φ ψ : Formula sig ctx) :
    Deriv sig [] (.imp (.imp φ ψ) (.imp (.attest k φ) (.attest k ψ))) :=
  Deriv.impR (Deriv.impR (Deriv.attestL List.mem_cons_self
    (Deriv.impL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (Deriv.id φ List.mem_cons_self)
      (Deriv.attestR (Deriv.id ψ List.mem_cons_self)))))

/-- Absorption (idempotence) of attestation (`main.tex:439`): `⊢ (k ▷ (k ▷ φ)) ⇔ (k ▷ φ)`. -/
theorem attest_absorb (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Deriv sig [] (Formula.iff (.attest k (.attest k φ)) (.attest k φ)) :=
  Deriv.andR
    (Deriv.impR (Deriv.attestL List.mem_cons_self (Deriv.id (.attest k φ) List.mem_cons_self)))
    (Deriv.impR (Deriv.attestR (Deriv.id (.attest k φ) List.mem_cons_self)))

/-- Conjunction distributivity of attestation (`main.tex:489`):
`⊢ (k ▷ (φ ∧ ψ)) ⇔ ((k ▷ φ) ∧ (k ▷ ψ))`. -/
theorem attest_and_iff (k : PrincipalTerm sig ctx) (φ ψ : Formula sig ctx) :
    Deriv sig [] (Formula.iff (.attest k (.and φ ψ)) (.and (.attest k φ) (.attest k ψ))) := by
  refine Deriv.andR ?_ ?_
  · refine Deriv.impR (Deriv.andR ?_ ?_)
    · exact Deriv.attestL List.mem_cons_self
        (Deriv.andL List.mem_cons_self (Deriv.attestR (Deriv.id φ List.mem_cons_self)))
    · exact Deriv.attestL List.mem_cons_self
        (Deriv.andL List.mem_cons_self
          (Deriv.attestR (Deriv.id ψ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · refine Deriv.impR (Deriv.andL List.mem_cons_self ?_)
    refine Deriv.attestL List.mem_cons_self ?_
    refine Deriv.attestL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_
    exact Deriv.attestR (Deriv.andR (Deriv.id φ (List.mem_cons_of_mem _ List.mem_cons_self))
      (Deriv.id ψ List.mem_cons_self))

/-- Disjunction distributivity of attestation (`main.tex:490`):
`⊢ ((k ▷ φ) ∨ (k ▷ ψ)) ⇒ (k ▷ (φ ∨ ψ))`. -/
theorem attest_or_imp (k : PrincipalTerm sig ctx) (φ ψ : Formula sig ctx) :
    Deriv sig [] (.imp (.or (.attest k φ) (.attest k ψ)) (.attest k (.or φ ψ))) :=
  Deriv.impR (Deriv.orL List.mem_cons_self
    (Deriv.attestL List.mem_cons_self (Deriv.attestR (Deriv.orR1 (Deriv.id φ List.mem_cons_self))))
    (Deriv.attestL List.mem_cons_self (Deriv.attestR (Deriv.orR2 (Deriv.id ψ List.mem_cons_self)))))

/-- Implication distributivity (K-axiom) of attestation (`main.tex:491`):
`⊢ (k ▷ (φ ⇒ ψ)) ⇒ ((k ▷ φ) ⇒ (k ▷ ψ))`. -/
theorem attest_imp_imp (k : PrincipalTerm sig ctx) (φ ψ : Formula sig ctx) :
    Deriv sig [] (.imp (.attest k (.imp φ ψ)) (.imp (.attest k φ) (.attest k ψ))) :=
  Deriv.impR (Deriv.impR
    (Deriv.attestL List.mem_cons_self
      (Deriv.attestL (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (Deriv.impL List.mem_cons_self
          (Deriv.id φ (List.mem_cons_of_mem _ List.mem_cons_self))
          (Deriv.attestR (Deriv.id ψ List.mem_cons_self))))))

/-- Universal quantifier distributivity (forward direction, `main.tex:492-493`):
`⊢ (k ▷ (∀ x : s) φ) ⇒ ((∀ x : s) (k ▷ φ))`. (See `Semantics.lean` and `README.md`
`## Formalization Notes` for the countermodels to the converse directions.) -/
theorem attest_all_imp (k : PrincipalTerm sig ctx) (s : sig.SortId)
    (φ : Formula sig (s :: ctx)) :
    Deriv sig [] (.imp (.attest k (.all s φ)) (.all s (.attest (Term.shift s k) φ))) := by
  refine Deriv.impR (Deriv.allR ?_)
  have hmem : Formula.attest (Term.shift s k)
      (.all s (Formula.rename (Renaming.lift s (Renaming.shift s)) φ)) ∈
      List.map (Formula.shift s) [.attest k (.all s φ)] := by
    simp only [List.map_cons, List.map_nil, Formula.shift_attest, Formula.shift_all,
      List.mem_singleton]
  refine Deriv.attestL hmem (Deriv.allL (.var .zero) List.mem_cons_self ?_)
  rw [subst0_rename_lift_shift s φ]
  exact Deriv.attestR (Deriv.id φ List.mem_cons_self)

/-- Existential quantifier distributivity (backward direction, `main.tex:492-493`):
`⊢ ((∃ x : s) (k ▷ φ)) ⇒ (k ▷ (∃ x : s) φ)`. (See `Semantics.lean` and `README.md`
`## Formalization Notes` for the countermodel to the converse.) -/
theorem ex_attest_imp (k : PrincipalTerm sig ctx) (s : sig.SortId)
    (φ : Formula sig (s :: ctx)) :
    Deriv sig [] (.imp (.ex s (.attest (Term.shift s k) φ)) (.attest k (.ex s φ))) := by
  refine Deriv.impR (Deriv.exL List.mem_cons_self ?_)
  have hshift : Formula.shift s (.attest k (.ex s φ)) =
      .attest (Term.shift s k) (.ex s (Formula.rename (Renaming.lift s (Renaming.shift s)) φ)) :=
    rfl
  rw [hshift]
  refine Deriv.attestL List.mem_cons_self (Deriv.attestR (Deriv.exR (.var .zero) ?_))
  rw [subst0_rename_lift_shift s φ]
  exact Deriv.id φ List.mem_cons_self

end AttestationLaws

/-! ### Chapter 2 Knowledge Modality Laws (`main.tex:503-535`) -/

section KnowledgeLaws

variable {sig : Signature.{u}} {ctx : List sig.SortId}

/-- Truth (counit / T-axiom) of joint knowledge (`main.tex:532`): `⊢ KB_Q(φ) ⇒ φ`. -/
theorem know_elim (Q : Set (PrincipalTerm sig ctx)) (φ : Formula sig ctx) :
    Deriv sig [] (.imp (.know Q φ) φ) :=
  Deriv.impR (Deriv.knowL List.mem_cons_self (Deriv.id φ List.mem_cons_self))

/-- Knowledge implies attestation (`main.tex:533`): `⊢ KB_{k}(φ) ⇒ (k ▷ φ)`. -/
theorem know_singleton_imp_attest (k : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Deriv sig [] (.imp (.know {k} φ) (.attest k φ)) :=
  Deriv.impR (Deriv.knowL List.mem_cons_self (Deriv.attestR (Deriv.id φ List.mem_cons_self)))

/-- Monotonicity of joint knowledge in the principal set: if `Q₁ ⊆ Q₂`, then
`⊢ KB_{Q₁}(φ) ⇒ KB_{Q₂}(φ)`. -/
theorem know_mono {Q₁ Q₂ : Set (PrincipalTerm sig ctx)} (hsub : Q₁ ⊆ Q₂) (φ : Formula sig ctx) :
    Deriv sig [] (.imp (.know Q₁ φ) (.know Q₂ φ)) := by
  refine Deriv.impR (Deriv.knowR (Δ := [.know Q₁ φ]) (fun ψ hψ ↦ ?_)
    (Deriv.knowL List.mem_cons_self (Deriv.id φ List.mem_cons_self)))
  simp only [List.mem_singleton] at hψ
  exact ⟨hψ ▸ List.mem_cons_self, Q₁, φ, hψ, hsub⟩

/-- Positive introspection (4-axiom) of joint knowledge: `⊢ KB_Q(φ) ⇒ KB_Q(KB_Q(φ))`. -/
theorem know_idem (Q : Set (PrincipalTerm sig ctx)) (φ : Formula sig ctx) :
    Deriv sig [] (.imp (.know Q φ) (.know Q (.know Q φ))) := by
  refine Deriv.impR (Deriv.knowR (Δ := [.know Q φ]) (fun ψ hψ ↦ ?_)
    (Deriv.id (.know Q φ) List.mem_cons_self))
  simp only [List.mem_singleton] at hψ
  exact ⟨hψ ▸ List.mem_cons_self, Q, φ, hψ, Set.Subset.rfl⟩

/-- Nesting of joint knowledge merges into union (`main.tex:534`):
`⊢ KB_{Q₁}(KB_{Q₂}(φ)) ⇒ KB_{Q₁ ∪ Q₂}(φ)`. -/
theorem know_know_imp_union (Q₁ Q₂ : Set (PrincipalTerm sig ctx)) (φ : Formula sig ctx) :
    Deriv sig [] (.imp (.know Q₁ (.know Q₂ φ)) (.know (Q₁ ∪ Q₂) φ)) := by
  refine Deriv.impR (Deriv.knowR (Δ := [.know Q₁ (.know Q₂ φ)]) (fun ψ hψ ↦ ?_) ?_)
  · simp only [List.mem_singleton] at hψ
    exact ⟨hψ ▸ List.mem_cons_self, Q₁, .know Q₂ φ, hψ, Set.subset_union_left⟩
  · exact Deriv.knowL List.mem_cons_self
      (Deriv.knowL List.mem_cons_self (Deriv.id φ List.mem_cons_self))

/-- Commutativity of nested knowledge holds whenever `Q₁ ⊆ Q₂` (complementing `main.tex:542`). -/
theorem know_comm_of_subset {Q₁ Q₂ : Set (PrincipalTerm sig ctx)} (hsub : Q₁ ⊆ Q₂)
    (φ : Formula sig ctx) :
    Deriv sig [] (.imp (.know Q₁ (.know Q₂ φ)) (.know Q₂ (.know Q₁ φ))) := by
  refine Deriv.impR (Deriv.knowR (Δ := [.know Q₁ (.know Q₂ φ)]) (fun ψ hψ ↦ ?_) ?_)
  · simp only [List.mem_singleton] at hψ
    exact ⟨hψ ▸ List.mem_cons_self, Q₁, .know Q₂ φ, hψ, hsub⟩
  · refine Deriv.knowR (Δ := [.know Q₁ (.know Q₂ φ)]) (fun ψ hψ ↦ ?_) ?_
    · simp only [List.mem_singleton] at hψ
      exact ⟨hψ ▸ List.mem_cons_self, Q₁, .know Q₂ φ, hψ, Set.Subset.rfl⟩
    · exact Deriv.knowL List.mem_cons_self
        (Deriv.knowL List.mem_cons_self (Deriv.id φ List.mem_cons_self))

/-- Commutativity of nested knowledge also holds whenever `Q₂ ⊆ Q₁`
(complementing `main.tex:542`). -/
theorem know_comm_of_superset {Q₁ Q₂ : Set (PrincipalTerm sig ctx)} (hsub : Q₂ ⊆ Q₁)
    (φ : Formula sig ctx) :
    Deriv sig [] (.imp (.know Q₁ (.know Q₂ φ)) (.know Q₂ (.know Q₁ φ))) := by
  refine Deriv.impR (Deriv.knowL List.mem_cons_self ?_)
  refine Deriv.knowR (Δ := [.know Q₂ φ]) (fun ψ hψ ↦ ?_) ?_
  · simp only [List.mem_singleton] at hψ
    exact ⟨hψ ▸ List.mem_cons_self, Q₂, φ, hψ, Set.Subset.rfl⟩
  · refine Deriv.knowR (Δ := [.know Q₂ φ]) (fun ψ hψ ↦ ?_) ?_
    · simp only [List.mem_singleton] at hψ
      exact ⟨hψ ▸ List.mem_cons_self, Q₂, φ, hψ, hsub⟩
    · exact Deriv.knowL List.mem_cons_self (Deriv.id φ List.mem_cons_self)

/-- Two-principal local-knowledge attestation policy (`main.tex:503-507`):
`KB_{k₁}(k₁ ▷ φ) ∧ KB_{k₂}(k₂ ▷ φ) ⇒ (k ▷ φ)` fires once both principals know their own
attestations. -/
theorem two_principal_knowledge_policy (k k₁ k₂ : PrincipalTerm sig ctx) (φ : Formula sig ctx) :
    Deriv sig
      [ .imp (.and (.know {k₁} (.attest k₁ φ)) (.know {k₂} (.attest k₂ φ))) (.attest k φ)
      , .know {k₁} (.attest k₁ φ)
      , .know {k₂} (.attest k₂ φ) ]
      (.attest k φ) := by
  refine Deriv.impL List.mem_cons_self ?_ (Deriv.id (.attest k φ) List.mem_cons_self)
  exact Deriv.andR
    (Deriv.id _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (Deriv.id _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Trusted-source critical/non-critical policy (`main.tex:513-519`):
`KB_{k, kT}(k ▷ critical) ∧ KB_{k, kT, kU}(k ▷ nonCritical) ⇒ (k ▷ KB_∅(allOk))`. -/
theorem trusted_critical_policy (k kT kU : PrincipalTerm sig ctx)
    (critical nonCritical allOk : Formula sig ctx) :
    Deriv sig
      [ .imp (.and (.know {k, kT} (.attest k critical))
                   (.know {k, kT, kU} (.attest k nonCritical)))
             (.attest k (.know ∅ allOk))
      , .know {k, kT} (.attest k critical)
      , .know {k, kT, kU} (.attest k nonCritical) ]
      (.attest k (.know ∅ allOk)) := by
  refine Deriv.impL List.mem_cons_self ?_ (Deriv.id _ List.mem_cons_self)
  exact Deriv.andR
    (Deriv.id _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (Deriv.id _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

end KnowledgeLaws

end Papers.arxiv_2304_00060
