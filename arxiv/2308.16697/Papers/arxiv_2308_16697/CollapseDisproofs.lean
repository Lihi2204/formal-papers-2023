module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Pacheco, "Game semantics for the
   constructive $\mu$-calculus", arXiv:2308.16697v1, https://arxiv.org/abs/2308.16697v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16697.Models
public import Mathlib.Order.Sum.Order

import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Two-Step and Modal Collapse over $\mathsf{IS5}$

This module formalizes all Section 4 counterexamples and disproofs showing that neither the
unrestricted two-step modal collapse nor the unrestricted collapse of constructive $\mu$-calculus
to modal logic holds over $\mathsf{IS5}$-models.

## Main declarations

- `oneWorldIS5Model`, `disproof_twoStep_literal_top_bot_swap`: refutation of the literal
  $\top$/$\bot$-swapped two-step identity on a 1-world $\mathsf{IS5}$-model.
- `grid2x2IS5Model`, `disproof_twoStep_mu_negImp`, `fin4ImpDiaIS5Model`,
  `disproof_twoStep_mu_varPosNonNegCtx`: un-swapped 3-step $\mu$-collapse failures for
  $(\Diamond X \to P) \to P$ (single positive occurrence) and $P \to \Diamond X$ (single positive
  occurrence avoiding negative contexts).
- `grid2x3IS5Model`, `disproof_twoStep_nu_imp`: un-swapped 3-step $\nu$-collapse failure for
  $(\Box(X \to P_0) \lor P_1) \to P_2$ with a single positive occurrence.
- `fin3S5Model`, `disproof_twoStep_s5_multiOcc`: un-swapped 3-step $\mu$-collapse failure on a
  classical $\mathsf{S5}$-model with multiple positive occurrences.
- `triChainIS5Model`, `triangleIS5Model`, `phiPos`, `phiPos_syntax`,
  `triangleIS5Model_posTwoBox_iter`, `disproof_twoStep_posModal`, `disproof_unbounded_posModal`:
  un-swapped failure of two-step and $k$-step $\mu$-stabilization for a pure positive
  ($\to,\neg$-free) single-occurrence formula $\Box(P_0 \lor (P_1 \land \Box(P_2 \lor X)))$.
- `chainLadderIS5Model`, `phiNegImp`, `phiNegImp_props`, `not_isModal_global_collapse_is5`,
  `not_isModal_collapse_is5`: non-collapsibility of the closed guarded single-occurrence formula
  $\mu X.\Diamond(P \to X)$ to any closed modal formula over $\mathsf{IS5}$-models.
- `phiPosMu`, `phiPosMu_props`, `not_isModal_global_collapse_is5_posModal`,
  `not_isModal_collapse_is5_posModal`: non-collapsibility of the closed guarded pure-positive
  single-occurrence formula $\mu X.\Box(P_0 \lor (P_1 \land \Box(P_2 \lor X)))$ to any closed
  modal formula over $\mathsf{IS5}$-models.

## Source correspondence

- `mu-game-semantics.tex` (`\label{sec::collapse}`, L808–888):
  - Counterexamples to Lemma 11 (`\label{lem::intuitionistic-eta_x-varphi_equiv_varphi2}`,
    L812–819): `disproof_twoStep_literal_top_bot_swap`, `disproof_twoStep_mu_negImp`,
    `disproof_twoStep_mu_varPosNonNegCtx`, `disproof_twoStep_nu_imp`,
    `disproof_twoStep_s5_multiOcc`, `disproof_twoStep_posModal`, `disproof_unbounded_posModal`.
  - Counterexamples to Theorem 12 (`\label{thm::the_collapse}`, L871–874):
    `not_isModal_collapse_is5`, `not_isModal_collapse_is5_posModal`.

## Formalization Notes

- Lemma 11 (`\label{lem::intuitionistic-eta_x-varphi_equiv_varphi2}`, L812–819) swaps $\top$ and
  $\bot$ in its displayed claim (`disproof_twoStep_literal_top_bot_swap`), and even with $\top/\bot$
  corrected, two-step collapse fails without additional path restrictions: for $\nu$ when
  `Formula.VarPosNonNegCtx` fails (`disproof_twoStep_nu_imp`), and for $\mu$ even under
  `Formula.SingleVarOcc` and `Formula.VarPosNonNegCtx` (`disproof_twoStep_mu_varPosNonNegCtx`) or
  pure-positive `Formula.IsPosModalOnly` syntax (`disproof_twoStep_posModal`,
  `disproof_unbounded_posModal`), as well as with multiple occurrences in classical $\mathsf{S5}$
  (`disproof_twoStep_s5_multiOcc`).
- Theorem 12 (`\label{thm::the_collapse}`, L871–874) is false over $\mathsf{IS5}$-models: closed,
  well-formed, guarded, single-occurrence formulas (even pure-positive `IsPosModal` ones) need
  not be equivalent to any closed modal formula (`not_isModal_collapse_is5`,
  `not_isModal_collapse_is5_posModal`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16697

universe u v w

/-! ### Private Iteration, Lex-Sum, and Bisimulation Helpers -/

private lemma iterate_le_lfp {W : Type w} {F : Set W → Set W} (hF : Monotone F) (n : ℕ) :
    Nat.iterate F n ∅ ⊆ Order.lfp F := by
  induction n with
  | zero => exact Set.empty_subset _
  | succ _ ih => rw [Function.iterate_succ_apply']; exact (hF ih).trans (Order.apply_lfp hF).le

private lemma gfp_le_iterate {W : Type w} {F : Set W → Set W} (hF : Monotone F) (n : ℕ) :
    Order.gfp F ⊆ Nat.iterate F n Set.univ := by
  induction n with
  | zero => exact Set.subset_univ _
  | succ _ ih =>
      rw [Function.iterate_succ_apply']; exact (Order.apply_gfp hF).symm.le.trans (hF ih)

private lemma subst_twoStep_bot {P : Type u} {V : Type v} (M : IS5Model.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) {x : V} {φ : Formula P V} (hm : φ.IsModal) :
    (Formula.subst x (Formula.subst x .bot φ) φ).truthSet M.toCKModel env =
      Nat.iterate (fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)) 2 ∅ := by
  have hb : φ.boundVars = ∅ := hm.boundVars_eq_empty
  rw [Formula.truthSet_subst M.toCKModel env (by rw [hb]; exact Finset.disjoint_empty_left _),
    Formula.truthSet_subst M.toCKModel env (by rw [hb]; exact Finset.disjoint_empty_left _),
    Formula.truthSet_bot, M.fallible_eq_empty]; rfl

private lemma subst_twoStep_top {P : Type u} {V : Type v} (M : IS5Model.{u, w} P) [DecidableEq V]
    (env : V → Set M.W) {x : V} {φ : Formula P V} (hm : φ.IsModal) :
    (Formula.subst x (Formula.subst x .top φ) φ).truthSet M.toCKModel env =
      Nat.iterate (fun A ↦ φ.truthSet M.toCKModel (Function.update env x A)) 2 Set.univ := by
  have hb : φ.boundVars = ∅ := hm.boundVars_eq_empty
  rw [Formula.truthSet_subst M.toCKModel env (by rw [hb]; exact Finset.disjoint_empty_left _),
    Formula.truthSet_subst M.toCKModel env (by rw [hb]; exact Finset.disjoint_empty_left _),
    Formula.truthSet_top]; rfl

private lemma sumLex_cases {α β : Type*} (x : α ⊕ₗ β) :
    (∃ a, x = Sum.inlₗ a) ∨ (∃ b, x = Sum.inrₗ b) := by
  cases h : ofLex x with
  | inl a => exact Or.inl ⟨a, by rw [← toLex_ofLex x, h]⟩
  | inr b => exact Or.inr ⟨b, by rw [← toLex_ofLex x, h]⟩

private lemma truthSet_isModal_sim {P : Type u} {V : Type v} [DecidableEq V]
    (M₁ M₂ : IS5Model.{u, 0} P) (R : ℕ → M₁.W → M₂.W → Prop)
    (hval : ∀ K p w₁ w₂, R K w₁ w₂ → (w₁ ∈ M₁.val p ↔ w₂ ∈ M₂.val p))
    (hle₁ : ∀ K w₁ w₂ v₁, R (K + 1) w₁ w₂ → M₁.le w₁ v₁ → ∃ v₂, M₂.le w₂ v₂ ∧ R K v₁ v₂)
    (hle₂ : ∀ K w₁ w₂ v₂, R (K + 1) w₁ w₂ → M₂.le w₂ v₂ → ∃ v₁, M₁.le w₁ v₁ ∧ R K v₁ v₂)
    (hrel₁ : ∀ K w₁ w₂ u₁, R K w₁ w₂ → (w₁, u₁) ∈ M₁.rel → ∃ u₂, (w₂, u₂) ∈ M₂.rel ∧ R K u₁ u₂)
    (hrel₂ : ∀ K w₁ w₂ u₂, R K w₁ w₂ → (w₂, u₂) ∈ M₂.rel → ∃ u₁, (w₁, u₁) ∈ M₁.rel ∧ R K u₁ u₂)
    (env₁ : V → Set M₁.W) (env₂ : V → Set M₂.W) {χ : Formula P V} (hm : χ.IsModal)
    (hc : χ.IsClosed) : ∀ K w₁ w₂, χ.size ≤ K → R K w₁ w₂ →
      (w₁ ∈ χ.truthSet M₁.toCKModel env₁ ↔ w₂ ∈ χ.truthSet M₂.toCKModel env₂) := by
  induction χ with
  | prop p => intro K w₁ w₂ _ hR; exact hval K p w₁ w₂ hR
  | var x => have h := (Formula.isClosed_iff_forall_not_mem (.var x)).1 hc x; simp at h
  | bot =>
      intro K _ _ _ _; simp [Formula.truthSet_bot, M₁.fallible_eq_empty, M₂.fallible_eq_empty]
  | top => intro K _ _ _ _; simp [Formula.truthSet_top]
  | neg α ih =>
      have hαc : α.IsClosed := by simpa [Formula.isClosed_iff] using hc
      rintro K w₁ w₂ hsz hR
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 :=
        ⟨K - 1, by have := α.size_pos; change α.size + 1 ≤ K at hsz; omega⟩
      have hsz' : α.size ≤ k := by change α.size + 1 ≤ k + 1 at hsz; omega
      exact ⟨fun h₁ v₂ hle hv₂ ↦ let ⟨v₁, hv₁, hRv⟩ := hle₂ k w₁ w₂ v₂ hR hle
          h₁ v₁ hv₁ ((ih hm hαc k v₁ v₂ hsz' hRv).2 hv₂),
        fun h₂ v₁ hle hv₁ ↦ let ⟨v₂, hv₂, hRv⟩ := hle₁ k w₁ w₂ v₁ hR hle
          h₂ v₂ hv₂ ((ih hm hαc k v₁ v₂ hsz' hRv).1 hv₁)⟩
  | and α β ih₁ ih₂ =>
      have hc' : α.IsClosed ∧ β.IsClosed := by
        simpa [Formula.isClosed_iff, Finset.union_eq_empty] using hc
      intro K w₁ w₂ hsz hR; simp only [Formula.truthSet_and, Set.mem_inter_iff]
      exact and_congr
        (ih₁ hm.1 hc'.1 K w₁ w₂ (by change α.size + β.size + 1 ≤ K at hsz; omega) hR)
        (ih₂ hm.2 hc'.2 K w₁ w₂ (by change α.size + β.size + 1 ≤ K at hsz; omega) hR)
  | or α β ih₁ ih₂ =>
      have hc' : α.IsClosed ∧ β.IsClosed := by
        simpa [Formula.isClosed_iff, Finset.union_eq_empty] using hc
      intro K w₁ w₂ hsz hR; simp only [Formula.truthSet_or, Set.mem_union]
      exact or_congr
        (ih₁ hm.1 hc'.1 K w₁ w₂ (by change α.size + β.size + 1 ≤ K at hsz; omega) hR)
        (ih₂ hm.2 hc'.2 K w₁ w₂ (by change α.size + β.size + 1 ≤ K at hsz; omega) hR)
  | imp α β ih₁ ih₂ =>
      have hc' : α.IsClosed ∧ β.IsClosed := by
        simpa [Formula.isClosed_iff, Finset.union_eq_empty] using hc
      rintro K w₁ w₂ hsz hR
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 :=
        ⟨K - 1, by have := α.size_pos; change α.size + β.size + 1 ≤ K at hsz; omega⟩
      have h1 : α.size ≤ k := by change α.size + β.size + 1 ≤ k + 1 at hsz; omega
      have h2 : β.size ≤ k := by change α.size + β.size + 1 ≤ k + 1 at hsz; omega
      exact ⟨fun h₁ v₂ hle hv₂ ↦ let ⟨v₁, hv₁, hRv⟩ := hle₂ k w₁ w₂ v₂ hR hle
          (ih₂ hm.2 hc'.2 k v₁ v₂ h2 hRv).1 (h₁ v₁ hv₁ ((ih₁ hm.1 hc'.1 k v₁ v₂ h1 hRv).2 hv₂)),
        fun h₂ v₁ hle hv₁ ↦ let ⟨v₂, hv₂, hRv⟩ := hle₁ k w₁ w₂ v₁ hR hle
          (ih₂ hm.2 hc'.2 k v₁ v₂ h2 hRv).2 (h₂ v₂ hv₂ ((ih₁ hm.1 hc'.1 k v₁ v₂ h1 hRv).1 hv₁))⟩
  | box α ih | dia α ih =>
      have hαc : α.IsClosed := by simpa [Formula.isClosed_iff] using hc
      rintro K w₁ w₂ hsz hR
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 :=
        ⟨K - 1, by have := α.size_pos; change α.size + 1 ≤ K at hsz; omega⟩
      have hsz' : α.size ≤ k := by change α.size + 1 ≤ k + 1 at hsz; omega
      first
      | exact ⟨fun h₁ v₂ u₂ hle hr₂ ↦ let ⟨v₁, hv₁, hRv⟩ := hle₂ k w₁ w₂ v₂ hR hle
            let ⟨u₁, hu₁, hRu⟩ := hrel₂ k v₁ v₂ u₂ hRv hr₂
            (ih hm hαc k u₁ u₂ hsz' hRu).1 (h₁ v₁ u₁ hv₁ hu₁),
          fun h₂ v₁ u₁ hle hr₁ ↦ let ⟨v₂, hv₂, hRv⟩ := hle₁ k w₁ w₂ v₁ hR hle
            let ⟨u₂, hu₂, hRu⟩ := hrel₁ k v₁ v₂ u₁ hRv hr₁
            (ih hm hαc k u₁ u₂ hsz' hRu).2 (h₂ v₂ u₂ hv₂ hu₂)⟩
      | exact ⟨fun h₁ v₂ hle ↦ let ⟨v₁, hv₁, hRv⟩ := hle₂ k w₁ w₂ v₂ hR hle
            let ⟨u₁, hu₁, hα₁⟩ := h₁ v₁ hv₁
            let ⟨u₂, hu₂, hRu⟩ := hrel₁ k v₁ v₂ u₁ hRv hu₁
            ⟨u₂, hu₂, (ih hm hαc k u₁ u₂ hsz' hRu).1 hα₁⟩,
          fun h₂ v₁ hle ↦ let ⟨v₂, hv₂, hRv⟩ := hle₁ k w₁ w₂ v₁ hR hle
            let ⟨u₂, hu₂, hα₂⟩ := h₂ v₂ hv₂
            let ⟨u₁, hu₁, hRu⟩ := hrel₂ k v₁ v₂ u₂ hRv hu₂
            ⟨u₁, hu₁, (ih hm hαc k u₁ u₂ hsz' hRu).2 hα₂⟩⟩
  | mu _ _ | nu _ _ => cases hm

/-! ### Part 1: Disproofs of Two-Step Modal Collapse -/

/-- A one-world $\mathsf{IS5}$-model used to refute the literal $\top$/$\bot$-swapped two-step
identity. -/
def oneWorldIS5Model : IS5Model.{0, 0} Unit where
  W := Unit; fallible := ∅; le _ _ := True; le_refl _ := trivial; le_trans _ _ := trivial
  rel := Set.univ; val _ := ∅; val_mono {_ _ _} _ h := h.elim
  fallible_subset_val _ := Set.empty_subset _
  fallible_closed_le {_ _} _ h := h.elim; fallible_closed_rel {_ _} _ h := h.elim
  fallible_eq_empty := rfl; rel_refl _ := trivial; rel_symm {_ _} h := h
  rel_trans {_ _ _} _ h := h; isForwardConfluent {_} v _ _ _ := ⟨v, trivial, trivial⟩
  isBackwardConfluent w {_ _} _ _ := ⟨w, trivial, trivial⟩

/-- On `oneWorldIS5Model`, the modal variable `φ := .var ()` satisfies every syntactic two-step
collapse hypothesis yet refutes both literal $\top$/$\bot$-swapped two-step equations. -/
theorem disproof_twoStep_literal_top_bot_swap (env : Unit → Set oneWorldIS5Model.W) :
    let φ : Formula Unit Unit := .var ()
    φ.IsModal ∧ φ.IsPosModal ∧ φ.SingleVarOcc () ∧ φ.VarPosNonNegCtx () ∧
      φ.OneModPathPos () ∧ φ.DiaPathPos () ∧ OccursPos () φ ∧
      (Formula.mu () φ).truthSet oneWorldIS5Model.toCKModel env ≠
        (Formula.subst () (Formula.subst () .top φ) φ).truthSet oneWorldIS5Model.toCKModel env ∧
      (Formula.nu () φ).truthSet oneWorldIS5Model.toCKModel env ≠
        (Formula.subst () (Formula.subst () .bot φ) φ).truthSet
          oneWorldIS5Model.toCKModel env := by
  intro φ; refine ⟨trivial, trivial, by simp [φ], trivial, trivial, trivial, by simp [φ], ?_, ?_⟩
  · have hlfp : (Formula.mu () φ).truthSet oneWorldIS5Model.toCKModel env = ∅ :=
      le_antisymm (Formula.truthSet_mu_le oneWorldIS5Model.toCKModel env (fun _ h ↦ h))
        (Set.empty_subset _)
    have htop : (Formula.subst () (Formula.subst () .top φ) φ).truthSet
        oneWorldIS5Model.toCKModel env = Set.univ := by simp [φ]
    rw [hlfp, htop]; intro heq; exact (heq ▸ Set.mem_univ ()).elim
  · have hgfp : (Formula.nu () φ).truthSet oneWorldIS5Model.toCKModel env = Set.univ :=
      le_antisymm (Set.subset_univ _)
        (Formula.truthSet_le_nu oneWorldIS5Model.toCKModel env (fun _ h ↦ h))
    have hbot : (Formula.subst () (Formula.subst () .bot φ) φ).truthSet
        oneWorldIS5Model.toCKModel env = ∅ := by simp [φ, oneWorldIS5Model.fallible_eq_empty]
    rw [hgfp, hbot]; intro heq; exact (heq ▸ Set.mem_univ ()).elim

/-- A four-world $2 \times 2$ $\mathsf{IS5}$-model witnessing 3-step $\mu$-failure for
$(\Diamond X \to P) \to P$. -/
def grid2x2IS5Model : IS5Model.{0, 0} Unit where
  W := Fin 2 × Fin 2; fallible := ∅; le w v := w.1 ≤ v.1 ∧ w.2 = v.2
  le_refl _ := ⟨le_rfl, rfl⟩; le_trans h₁ h₂ := ⟨le_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩
  rel := {p | p.1.1 = p.2.1}; val _ := {(1, 0)}
  val_mono := by
    intro _ w v ⟨hle, heq⟩ hw; simp only [Set.mem_singleton_iff] at hw ⊢
    rcases hw with rfl; exact Prod.ext (le_antisymm (Fin.le_last _) hle) heq.symm
  fallible_subset_val _ := Set.empty_subset _; fallible_closed_le {_ _} _ h := h.elim
  fallible_closed_rel {_ _} _ h := h.elim; fallible_eq_empty := rfl
  rel_refl _ := rfl; rel_symm {_ _} h := h.symm; rel_trans {_ _ _} h₁ h₂ := h₁.trans h₂
  isForwardConfluent _ v w' hwv hww' := ⟨(w'.1, v.2), ⟨hwv ▸ hww'.1, rfl⟩, rfl⟩
  isBackwardConfluent w _ v' hwv hvv' := ⟨(v'.1, w.2), ⟨hwv.symm ▸ hvv'.1, rfl⟩, rfl⟩

/-- On `grid2x2IS5Model`, the modal formula $\varphi := (\Diamond X \to P) \to P$ has a single
positive free occurrence of $X$ (without `VarPosNonNegCtx`), yet its un-swapped two-step
approximation is `{(0, 1), (1, 0), (1, 1)}` while its three-step approximation and $\mu$-fixed
point equal `Set.univ`. -/
theorem disproof_twoStep_mu_negImp (env : Unit → Set grid2x2IS5Model.W) :
    let φ : Formula Unit Unit := ((Formula.dia (.var ())).imp (.prop ())).imp (.prop ())
    let F : Set grid2x2IS5Model.W → Set grid2x2IS5Model.W :=
      fun A ↦ φ.truthSet grid2x2IS5Model.toCKModel (Function.update env () A)
    φ.IsModal ∧ φ.SingleVarOcc () ∧ OccursPos () φ ∧ ¬ φ.VarPosNonNegCtx () ∧
      Nat.iterate F 2 ∅ = {((0, 1) : Fin 2 × Fin 2), (1, 0), (1, 1)} ∧
      Nat.iterate F 3 ∅ = Set.univ ∧
      ((0, 0) : Fin 2 × Fin 2) ∈ (Formula.mu () φ).truthSet grid2x2IS5Model.toCKModel env ∧
      ((0, 0) : Fin 2 × Fin 2) ∉
        (Formula.subst () (Formula.subst () .bot φ) φ).truthSet
          grid2x2IS5Model.toCKModel env := by
  intro φ F
  have hdia : ∀ (A : Set (Fin 2 × Fin 2)) (v : Fin 2 × Fin 2),
      (∀ v' : Fin 2 × Fin 2, v.1 ≤ v'.1 ∧ v.2 = v'.2 →
        ∃ u : Fin 2 × Fin 2, v'.1 = u.1 ∧ u ∈ A) ↔
      (v.1 = 0 → (0, 0) ∈ A ∨ (0, 1) ∈ A) ∧ ((1, 0) ∈ A ∨ (1, 1) ∈ A) := by
    intro A v; constructor
    · intro h; refine ⟨fun hv0 ↦ ?_, ?_⟩
      · obtain ⟨⟨u1, u2⟩, hu1, hu⟩ := h v ⟨le_rfl, rfl⟩
        have hu10 : u1 = 0 := hu1.symm.trans hv0; subst hu10
        by_cases hu20 : u2 = 0
        · subst hu20; exact Or.inl hu
        · have hu21 : u2 = 1 :=
            Fin.ext (by have := u2.isLt; have : u2.val ≠ 0 := fun h ↦ hu20 (Fin.ext h); omega)
          subst hu21; exact Or.inr hu
      · obtain ⟨⟨u1, u2⟩, hu1, hu⟩ := h (1, v.2) ⟨Fin.le_last _, rfl⟩
        have hu11 : u1 = 1 := hu1.symm; subst hu11
        by_cases hu20 : u2 = 0
        · subst hu20; exact Or.inl hu
        · have hu21 : u2 = 1 :=
            Fin.ext (by have := u2.isLt; have : u2.val ≠ 0 := fun h ↦ hu20 (Fin.ext h); omega)
          subst hu21; exact Or.inr hu
    · intro ⟨h0, h1⟩ ⟨v1, v2⟩ ⟨hv1, _⟩
      by_cases hv10 : v1 = 0
      · subst hv10; have hw0 : v.1 = 0 := Fin.ext (Nat.le_zero.1 hv1)
        rcases h0 hw0 with h | h <;> [exact ⟨(0, 0), rfl, h⟩; exact ⟨(0, 1), rfl, h⟩]
      · have hv11 : v1 = 1 :=
          Fin.ext (by have := v1.isLt; have : v1.val ≠ 0 := fun h ↦ hv10 (Fin.ext h); omega)
        subst hv11; rcases h1 with h | h <;> [exact ⟨(1, 0), rfl, h⟩; exact ⟨(1, 1), rfl, h⟩]
  have himp : ∀ (A : Set (Fin 2 × Fin 2)) (v : Fin 2 × Fin 2),
      (∀ v₁ : Fin 2 × Fin 2, v.1 ≤ v₁.1 ∧ v.2 = v₁.2 →
        ((v₁.1 = 0 → (0, 0) ∈ A ∨ (0, 1) ∈ A) ∧ ((1, 0) ∈ A ∨ (1, 1) ∈ A)) → v₁ = (1, 0)) ↔
      (v.1 = 0 → ((0, 0) ∈ A ∨ (0, 1) ∈ A) ∧ ((1, 0) ∈ A ∨ (1, 1) ∈ A) → v = (1, 0)) ∧
        (((1, 0) ∈ A ∨ (1, 1) ∈ A) → v.2 = 0) := by
    intro A v; constructor
    · intro h; refine ⟨fun _ hd ↦ h v ⟨le_rfl, rfl⟩ ⟨fun _ ↦ hd.1, hd.2⟩, fun h1 ↦ ?_⟩
      exact congrArg Prod.snd
        (h (1, v.2) ⟨Fin.le_last _, rfl⟩ ⟨fun h0 ↦ absurd h0 (by decide : (1 : Fin 2) ≠ 0), h1⟩)
    · intro ⟨h0, h1⟩ ⟨a, b⟩ ⟨ha, hb⟩ hd
      by_cases ha0 : a = 0
      · subst ha0; have hv_eq : v = (0, b) := Prod.ext (Fin.ext (Nat.le_zero.1 ha)) hb
        rw [← hv_eq]; exact h0 (Fin.ext (Nat.le_zero.1 ha)) ⟨hd.1 rfl, hd.2⟩
      · have ha1 : a = 1 :=
          Fin.ext (by have := a.isLt; have : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h); omega)
        subst ha1; exact Prod.ext rfl (hb.symm.trans (h1 hd.2))
  have hstep : ∀ A : Set (Fin 2 × Fin 2), ∀ w : Fin 2 × Fin 2,
      w ∈ φ.truthSet grid2x2IS5Model.toCKModel (Function.update env () A) ↔
        ∀ v : Fin 2 × Fin 2, w.1 ≤ v.1 ∧ w.2 = v.2 →
          ((v.1 = 0 → ((0, 0) ∈ A ∨ (0, 1) ∈ A) ∧ ((1, 0) ∈ A ∨ (1, 1) ∈ A) → v = (1, 0)) ∧
            (((1, 0) ∈ A ∨ (1, 1) ∈ A) → v.2 = 0)) → v = (1, 0) := by
    intro A w
    have hupd : Function.update env () (A : Set grid2x2IS5Model.W) () =
        (A : Set grid2x2IS5Model.W) := Function.update_self () _ env
    simp only [φ, Formula.truthSet_imp, Formula.truthSet_dia, Formula.truthSet_prop,
      Formula.truthSet_var]
    rw [hupd]
    change (∀ v : Fin 2 × Fin 2, w.1 ≤ v.1 ∧ w.2 = v.2 →
      (∀ v₁ : Fin 2 × Fin 2, v.1 ≤ v₁.1 ∧ v.2 = v₁.2 →
        (∀ v₂ : Fin 2 × Fin 2, v₁.1 ≤ v₂.1 ∧ v₁.2 = v₂.2 →
          ∃ u : Fin 2 × Fin 2, v₂.1 = u.1 ∧ u ∈ A) → v₁ = (1, 0)) → v = (1, 0)) ↔ _
    simp_rw [hdia, himp]
  have h1 : F ∅ = {((1, 0) : Fin 2 × Fin 2)} := by
    ext (w : Fin 2 × Fin 2); refine (hstep ∅ w).trans ?_; rcases w with ⟨a, b⟩
    change _ ↔ (a, b) = (1, 0); revert a b
    simp only [Prod.forall, Fin.forall_fin_two, Prod.mk.injEq, Fin.ext_iff, Fin.le_def,
      Fin.val_zero, Fin.val_one, Set.mem_empty_iff_false]; simp +arith
  have h2 : F (F ∅) = {((0, 1) : Fin 2 × Fin 2), (1, 0), (1, 1)} := by
    rw [h1]; ext (w : Fin 2 × Fin 2)
    refine (hstep {((1, 0) : Fin 2 × Fin 2)} w).trans ?_; rcases w with ⟨a, b⟩
    change _ ↔ (a, b) = (0, 1) ∨ (a, b) = (1, 0) ∨ (a, b) = (1, 1); revert a b
    simp only [Prod.forall, Fin.forall_fin_two, Prod.mk.injEq, Fin.ext_iff, Fin.le_def,
      Fin.val_zero, Fin.val_one, Set.mem_singleton_iff]; simp +arith
  have h3 : F (F (F ∅)) = Set.univ := by
    rw [h2]; ext (w : Fin 2 × Fin 2)
    refine (hstep {((0, 1) : Fin 2 × Fin 2), (1, 0), (1, 1)} w).trans ?_
    rcases w with ⟨a, b⟩; change _ ↔ True; revert a b
    simp only [Prod.forall, Fin.forall_fin_two, Prod.mk.injEq, Fin.ext_iff, Fin.le_def,
      Fin.val_zero, Fin.val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; simp +arith
  have hpos : OccursPos () φ := by simp [φ]
  have hmono : Monotone F :=
    Formula.truthSet_monotone_of_occursPos grid2x2IS5Model.toCKModel env hpos
  refine ⟨by simp [φ], by simp [φ], hpos, by simp [φ], h2, h3, ?_, ?_⟩
  · exact iterate_le_lfp hmono 3
      (by change ((0, 0) : Fin 2 × Fin 2) ∈ F (F (F ∅)); rw [h3]; trivial)
  · rw [subst_twoStep_bot grid2x2IS5Model env (by simp [φ])]
    rw [show Nat.iterate F 2 ∅ = F (F ∅) from rfl, h2]
    change ((0, 0) : Fin 2 × Fin 2) ∉ ({((0, 1) : Fin 2 × Fin 2), (1, 0), (1, 1)} : Set _); simp

/-- A four-world $\mathsf{IS5}$-model witnessing 3-step $\mu$-failure for $P \to \Diamond X$,
satisfying both `SingleVarOcc` and `VarPosNonNegCtx`. -/
def fin4ImpDiaIS5Model : IS5Model.{0, 0} Unit where
  W := Fin 4; fallible := ∅; le w v := w = v ∨ ((w = 0 ∨ w = 1) ∧ v = 2); le_refl _ := Or.inl rfl
  le_trans := by
    intro w v u hwv hvu; rcases hwv with rfl | ⟨hw, rfl⟩
    · exact hvu
    · rcases hvu with rfl | ⟨hv, rfl⟩
      · exact Or.inr ⟨hw, rfl⟩
      · exfalso; rcases hv with h | h <;> exact absurd h (by decide)
  rel := {p | (p.1.val ≤ 1 ↔ p.2.val ≤ 1)}; val _ := {0, 2}
  val_mono := by rintro _ w v (rfl | ⟨_, rfl⟩) hw <;> [exact hw; exact Or.inr rfl]
  fallible_subset_val _ := Set.empty_subset _; fallible_closed_le {_ _} _ h := h.elim
  fallible_closed_rel {_ _} _ h := h.elim; fallible_eq_empty := rfl
  rel_refl _ := Iff.rfl; rel_symm {_ _} h := h.symm; rel_trans {_ _ _} h₁ h₂ := h₁.trans h₂
  isForwardConfluent := by
    intro w v _ hwv hww'; rcases hww' with rfl | ⟨hw, rfl⟩
    · exact ⟨v, Or.inl rfl, hwv⟩
    · have hv01 : v = 0 ∨ v = 1 := by
        have hw1 : w.val ≤ 1 := by rcases hw with rfl | rfl <;> decide
        have hv1 : v.val ≤ 1 := hwv.1 hw1; fin_cases v <;> simp_all
      exact ⟨2, Or.inr ⟨hv01, rfl⟩, by simp⟩
  isBackwardConfluent := by
    intro w v _ hwv hvv'; rcases hvv' with rfl | ⟨hv, rfl⟩
    · exact ⟨w, Or.inl rfl, hwv⟩
    · have hw01 : w = 0 ∨ w = 1 := by
        have hv1 : v.val ≤ 1 := by rcases hv with rfl | rfl <;> decide
        have hw1 : w.val ≤ 1 := hwv.2 hv1; fin_cases w <;> simp_all
      exact ⟨2, Or.inr ⟨hw01, rfl⟩, by simp⟩

/-- On `fin4ImpDiaIS5Model`, the modal formula $\varphi := P \to \Diamond X$ satisfies `IsModal`,
`SingleVarOcc ()`, `VarPosNonNegCtx ()`, and `OccursPos ()`, yet takes 3 steps to stabilize. -/
theorem disproof_twoStep_mu_varPosNonNegCtx (env : Unit → Set fin4ImpDiaIS5Model.W) :
    let φ : Formula Unit Unit := (Formula.prop ()).imp (.dia (.var ()))
    let F : Set fin4ImpDiaIS5Model.W → Set fin4ImpDiaIS5Model.W :=
      fun A ↦ φ.truthSet fin4ImpDiaIS5Model.toCKModel (Function.update env () A)
    φ.IsModal ∧ φ.SingleVarOcc () ∧ φ.VarPosNonNegCtx () ∧ OccursPos () φ ∧
      Nat.iterate F 2 ∅ = ({1, 2, 3} : Set (Fin 4)) ∧
      Nat.iterate F 3 ∅ = Set.univ ∧
      (0 : Fin 4) ∈ (Formula.mu () φ).truthSet fin4ImpDiaIS5Model.toCKModel env ∧
      (0 : Fin 4) ∉
        (Formula.subst () (Formula.subst () .bot φ) φ).truthSet
          fin4ImpDiaIS5Model.toCKModel env := by
  intro φ F
  have hdia : ∀ (A : Set (Fin 4)) (v : Fin 4),
      (∀ v' : Fin 4, (v = v' ∨ (v = 0 ∨ v = 1) ∧ v' = 2) →
        ∃ u : Fin 4, (v'.val ≤ 1 ↔ u.val ≤ 1) ∧ u ∈ A) ↔
      ((0 ∈ A ∨ 1 ∈ A) ∨ v = 2 ∨ v = 3) ∧ (2 ∈ A ∨ 3 ∈ A) := by
    intro A v; constructor
    · intro h; refine ⟨?_, ?_⟩
      · fin_cases v
        · obtain ⟨u, _, _⟩ := h 0 (Or.inl rfl); fin_cases u <;> simp_all
        · obtain ⟨u, _, _⟩ := h 1 (Or.inl rfl); fin_cases u <;> simp_all
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hv' : ∃ v' : Fin 4, (v = v' ∨ (v = 0 ∨ v = 1) ∧ v' = 2) ∧ ¬ (v'.val ≤ 1) := by
          fin_cases v <;> [exact ⟨2, Or.inr ⟨Or.inl rfl, rfl⟩, by decide⟩;
            exact ⟨2, Or.inr ⟨Or.inr rfl, rfl⟩, by decide⟩;
            exact ⟨2, Or.inl rfl, by decide⟩; exact ⟨3, Or.inl rfl, by decide⟩]
        rcases hv' with ⟨v', hv', _⟩; obtain ⟨u, _, _⟩ := h v' hv'; fin_cases u <;> simp_all
    · intro ⟨hl, hr⟩ v' hv'
      have h01 : v'.val ≤ 1 → 0 ∈ A ∨ 1 ∈ A := fun hv1 ↦ by
        rcases hl with h | rfl | rfl; · exact h
        all_goals (rcases hv' with rfl | ⟨h', rfl⟩; all_goals exact absurd hv1 (by decide))
      fin_cases v'
      · rcases h01 (by decide) with h | h <;> exact ⟨_, by decide, h⟩
      · rcases h01 (by decide) with h | h <;> exact ⟨_, by decide, h⟩
      · rcases hr with h | h <;> exact ⟨_, by decide, h⟩
      · rcases hr with h | h <;> exact ⟨_, by decide, h⟩
  have hstep : ∀ A : Set (Fin 4), ∀ w : Fin 4,
      w ∈ φ.truthSet fin4ImpDiaIS5Model.toCKModel (Function.update env () A) ↔
        ∀ v : Fin 4, (w = v ∨ ((w = 0 ∨ w = 1) ∧ v = 2)) → (v = 0 ∨ v = 2) →
          ((0 ∈ A ∨ 1 ∈ A) ∨ v = 2 ∨ v = 3) ∧ (2 ∈ A ∨ 3 ∈ A) := by
    intro A w
    have hupd : Function.update env () (A : Set fin4ImpDiaIS5Model.W) () =
        (A : Set fin4ImpDiaIS5Model.W) := Function.update_self () _ env
    simp only [φ, Formula.truthSet_imp, Formula.truthSet_dia, Formula.truthSet_prop,
      Formula.truthSet_var]
    rw [hupd]
    change (∀ v : Fin 4, (w = v ∨ (w = 0 ∨ w = 1) ∧ v = 2) → (v = 0 ∨ v = 2) →
      ∀ v' : Fin 4, (v = v' ∨ (v = 0 ∨ v = 1) ∧ v' = 2) →
        ∃ u : Fin 4, (v'.val ≤ 1 ↔ u.val ≤ 1) ∧ u ∈ A) ↔ _
    simp_rw [hdia]
  have h3v : (3 : Fin 4).val = 3 := rfl
  have h1 : F ∅ = ({3} : Set (Fin 4)) := by
    ext (w : Fin 4); refine (hstep ∅ w).trans ?_; change _ ↔ w = 3; revert w
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.val_succ, h3v, Set.mem_empty_iff_false]; simp +arith
  have h2 : F (F ∅) = ({1, 2, 3} : Set (Fin 4)) := by
    rw [h1]; ext (w : Fin 4); refine (hstep ({3} : Set (Fin 4)) w).trans ?_
    change _ ↔ w = 1 ∨ w = 2 ∨ w = 3; revert w
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.val_succ, h3v, Set.mem_singleton_iff]; simp +arith
  have h3 : F (F (F ∅)) = Set.univ := by
    rw [h2]; ext (w : Fin 4); refine (hstep ({1, 2, 3} : Set (Fin 4)) w).trans ?_; change _ ↔ True
    revert w
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.ext_iff, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.val_succ, h3v, Set.mem_insert_iff, Set.mem_singleton_iff]; simp +arith
  have hpos : OccursPos () φ := by simp [φ]
  have hmono : Monotone F :=
    Formula.truthSet_monotone_of_occursPos fin4ImpDiaIS5Model.toCKModel env hpos
  refine ⟨by simp [φ], by simp [φ], by simp [φ], hpos, h2, h3, ?_, ?_⟩
  · exact iterate_le_lfp hmono 3 (by change (0 : Fin 4) ∈ F (F (F ∅)); rw [h3]; trivial)
  · rw [subst_twoStep_bot fin4ImpDiaIS5Model env (by simp [φ])]
    rw [show Nat.iterate F 2 ∅ = F (F ∅) from rfl, h2]
    change (0 : Fin 4) ∉ ({1, 2, 3} : Set (Fin 4)); simp

/-- A six-world $2 \times 3$ $\mathsf{IS5}$-model witnessing 3-step $\nu$-failure for
$(\Box(X \to P_0) \lor P_1) \to P_2$. -/
def grid2x3IS5Model : IS5Model.{0, 0} (Fin 3) where
  W := Fin 2 × Fin 3; fallible := ∅; le w v := w.1 ≤ v.1 ∧ w.2 = v.2
  le_refl _ := ⟨le_rfl, rfl⟩; le_trans h₁ h₂ := ⟨le_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩
  rel := {p | p.1.1 = p.2.1}
  val i := match i with
    | 0 => {(0, 1), (1, 0), (1, 1)} | 1 => {(0, 2), (1, 2)} | 2 => {(1, 1)}
  val_mono := by
    intro i ⟨wa, wb⟩ ⟨va, vb⟩ ⟨hle, heq⟩ hw
    fin_cases i <;> fin_cases wa <;> fin_cases wb <;> fin_cases va <;> fin_cases vb <;> simp_all
  fallible_subset_val _ := Set.empty_subset _; fallible_closed_le {_ _} _ h := h.elim
  fallible_closed_rel {_ _} _ h := h.elim; fallible_eq_empty := rfl
  rel_refl _ := rfl; rel_symm {_ _} h := h.symm; rel_trans {_ _ _} h₁ h₂ := h₁.trans h₂
  isForwardConfluent _ v w' hwv hww' := ⟨(w'.1, v.2), ⟨hwv ▸ hww'.1, rfl⟩, rfl⟩
  isBackwardConfluent w _ v' hwv hvv' := ⟨(v'.1, w.2), ⟨hwv.symm ▸ hvv'.1, rfl⟩, rfl⟩

/-- On `grid2x3IS5Model`, the modal formula $\varphi := (\Box(X \to P_0) \lor P_1) \to P_2$ has a
single positive free occurrence of $X$ (without `VarPosNonNegCtx`), yet its un-swapped $\nu$
approximants are `univ ↦ {(0,0),(0,1),(1,0),(1,1)} ↦ {(0,1),(1,1)} ↦ {(1,1)}`, so `(0, 1)`
separates the two-step approximation from $\nu X.\varphi$. -/
theorem disproof_twoStep_nu_imp (env : Unit → Set grid2x3IS5Model.W) :
    let φ : Formula (Fin 3) Unit :=
      ((Formula.box ((Formula.var ()).imp (Formula.prop 0))).or (Formula.prop 1)).imp
        (Formula.prop 2)
    let F : Set grid2x3IS5Model.W → Set grid2x3IS5Model.W :=
      fun A ↦ φ.truthSet grid2x3IS5Model.toCKModel (Function.update env () A)
    φ.IsModal ∧ φ.SingleVarOcc () ∧ OccursPos () φ ∧ ¬ φ.VarPosNonNegCtx () ∧
      Nat.iterate F 1 Set.univ = {((0, 0) : Fin 2 × Fin 3), (0, 1), (1, 0), (1, 1)} ∧
      Nat.iterate F 2 Set.univ = {((0, 1) : Fin 2 × Fin 3), (1, 1)} ∧
      Nat.iterate F 3 Set.univ = {((1, 1) : Fin 2 × Fin 3)} ∧
      ((0, 1) : Fin 2 × Fin 3) ∈
        (Formula.subst () (Formula.subst () .top φ) φ).truthSet
          grid2x3IS5Model.toCKModel env ∧
      ((0, 1) : Fin 2 × Fin 3) ∉ (Formula.nu () φ).truthSet grid2x3IS5Model.toCKModel env := by
  intro φ F
  have hcomp : ∀ w u : Fin 2 × Fin 3, grid2x3IS5Model.compRel w u ↔ w.1 ≤ u.1 := fun w u ↦
    ⟨fun ⟨_, ⟨hle, _⟩, hrel⟩ ↦ le_trans hle (by rw [hrel]), fun hle ↦ ⟨(u.1, w.2), ⟨hle, rfl⟩, rfl⟩⟩
  have hbox : ∀ (A : Set (Fin 2 × Fin 3)) (v : Fin 2 × Fin 3),
      (∀ u : Fin 2 × Fin 3, v.1 ≤ u.1 →
        ∀ u' : Fin 2 × Fin 3, u.1 ≤ u'.1 ∧ u.2 = u'.2 → u' ∈ A →
          u' ∈ ({((0, 1) : Fin 2 × Fin 3), (1, 0), (1, 1)} : Set (Fin 2 × Fin 3))) ↔
      (v.1 = 0 → (0, 0) ∉ A ∧ (0, 2) ∉ A) ∧ (1, 2) ∉ A := by
    intro A v; constructor
    · intro h; refine ⟨fun hv0 ↦ ⟨fun h00 ↦ ?_, fun h02 ↦ ?_⟩, fun h12 ↦ ?_⟩
      · have := h (0, 0) (by rw [hv0]) (0, 0) ⟨le_rfl, rfl⟩ h00; simp at this
      · have := h (0, 2) (by rw [hv0]) (0, 2) ⟨le_rfl, rfl⟩ h02; simp at this
      · have := h (1, 2) (Fin.le_last _) (1, 2) ⟨le_rfl, rfl⟩ h12; simp at this
    · intro ⟨h0, h1⟩ ⟨_, _⟩ hvu ⟨a, b⟩ ⟨hua, _⟩ haA; fin_cases a <;> fin_cases b
      · exact absurd haA (h0 (le_antisymm (le_trans hvu hua) (Fin.zero_le _))).1
      · exact Or.inl rfl
      · exact absurd haA (h0 (le_antisymm (le_trans hvu hua) (Fin.zero_le _))).2
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd haA h1
  have hstep : ∀ A : Set (Fin 2 × Fin 3), ∀ w : Fin 2 × Fin 3,
      w ∈ φ.truthSet grid2x3IS5Model.toCKModel (Function.update env () A) ↔
        ∀ v : Fin 2 × Fin 3, w.1 ≤ v.1 ∧ w.2 = v.2 →
          (((v.1 = 0 → (0, 0) ∉ A ∧ (0, 2) ∉ A) ∧ (1, 2) ∉ A) ∨
            v ∈ ({((0, 2) : Fin 2 × Fin 3), (1, 2)} : Set (Fin 2 × Fin 3))) → v = (1, 1) := by
    intro A w
    simp only [φ, Formula.truthSet_imp, Formula.truthSet_or, Formula.truthSet_prop, Set.mem_union]
    refine forall_congr' fun v ↦ imp_congr Iff.rfl (imp_congr (or_congr ?_ Iff.rfl) ?_)
    · rw [IS5Model.truthSet_box_iff_forall_compRel]
      have hupd := Function.update_self () (A : Set grid2x3IS5Model.W) env
      change (∀ u : Fin 2 × Fin 3, grid2x3IS5Model.compRel v u →
        ∀ u' : Fin 2 × Fin 3, u.1 ≤ u'.1 ∧ u.2 = u'.2 →
          u' ∈ Function.update env () (A : Set grid2x3IS5Model.W) () →
            u' ∈ ({((0, 1) : Fin 2 × Fin 3), (1, 0), (1, 1)} : Set (Fin 2 × Fin 3))) ↔ _
      simp_rw [hcomp v, hupd]; exact hbox A v
    · exact Set.mem_singleton_iff
  have h1 : F Set.univ = {((0, 0) : Fin 2 × Fin 3), (0, 1), (1, 0), (1, 1)} := by
    ext (w : Fin 2 × Fin 3); refine (hstep Set.univ w).trans ?_; rcases w with ⟨a, b⟩
    change (∀ v : Fin 2 × Fin 3, _ →
      (((v.1 = 0 → (0, 0) ∉ Set.univ ∧ (0, 2) ∉ Set.univ) ∧ (1, 2) ∉ Set.univ) ∨ _) → _) ↔
      (a, b) = (0, 0) ∨ (a, b) = (0, 1) ∨ (a, b) = (1, 0) ∨ (a, b) = (1, 1); revert a b
    simp only [Prod.forall, Fin.forall_fin_succ, Fin.forall_fin_zero, Prod.mk.injEq, Fin.ext_iff,
      Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Set.mem_univ,
      Set.mem_insert_iff, Set.mem_singleton_iff]; simp +arith
  have h2 : F (F Set.univ) = {((0, 1) : Fin 2 × Fin 3), (1, 1)} := by
    rw [h1]; ext (w : Fin 2 × Fin 3)
    refine (hstep {((0, 0) : Fin 2 × Fin 3), (0, 1), (1, 0), (1, 1)} w).trans ?_
    rcases w with ⟨a, b⟩; change _ ↔ (a, b) = (0, 1) ∨ (a, b) = (1, 1); revert a b
    simp only [Prod.forall, Fin.forall_fin_succ, Fin.forall_fin_zero, Prod.mk.injEq, Fin.ext_iff,
      Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Set.mem_insert_iff,
      Set.mem_singleton_iff]; simp +arith
  have h3 : F (F (F Set.univ)) = {((1, 1) : Fin 2 × Fin 3)} := by
    rw [h2]; ext (w : Fin 2 × Fin 3)
    refine (hstep {((0, 1) : Fin 2 × Fin 3), (1, 1)} w).trans ?_
    rcases w with ⟨a, b⟩; change _ ↔ (a, b) = (1, 1); revert a b
    simp only [Prod.forall, Fin.forall_fin_succ, Fin.forall_fin_zero, Prod.mk.injEq, Fin.ext_iff,
      Fin.le_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ, Set.mem_insert_iff,
      Set.mem_singleton_iff]; simp +arith
  have hpos : OccursPos () φ := by simp [φ]
  have hmono : Monotone F :=
    Formula.truthSet_monotone_of_occursPos grid2x3IS5Model.toCKModel env hpos
  refine ⟨by simp [φ], by simp [φ], hpos, by simp [φ], h1, h2, h3, ?_, ?_⟩
  · rw [subst_twoStep_top grid2x3IS5Model env (by simp [φ]),
      show Nat.iterate F 2 Set.univ = F (F Set.univ) from rfl, h2]; exact Or.inl rfl
  · intro hmem; have hmem3 := gfp_le_iterate hmono 3 hmem
    rw [show Nat.iterate F 3 Set.univ = F (F (F Set.univ)) from rfl, h3] at hmem3
    change ((0, 1) : Fin 2 × Fin 3) ∈ ({((1, 1) : Fin 2 × Fin 3)} : Set _) at hmem3
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem3; exact absurd hmem3 (by decide)

/-- A three-world classical $\mathsf{S5}$-model (`le := Eq`, `rel := Set.univ`). -/
def fin3S5Model : IS5Model.{0, 0} (Fin 3) where
  W := Fin 3; fallible := ∅; le := Eq; le_refl _ := rfl; le_trans h₁ h₂ := h₁.trans h₂
  rel := Set.univ; val i := {i}; val_mono := by rintro _ _ _ rfl h; exact h
  fallible_subset_val _ := Set.empty_subset _; fallible_closed_le {_ _} _ h := h.elim
  fallible_closed_rel {_ _} _ h := h.elim; fallible_eq_empty := rfl
  rel_refl _ := trivial; rel_symm {_ _} h := h; rel_trans {_ _ _} _ h := h
  isForwardConfluent _ v _ _ _ := ⟨v, rfl, trivial⟩
  isBackwardConfluent w _ _ _ _ := ⟨w, rfl, trivial⟩

/-- On `fin3S5Model`, the pure positive formula
$(P_0 \land \Diamond(P_1 \land X)) \lor (P_1 \land \Diamond(P_2 \land X)) \lor P_2$ satisfies
`IsPosModalOnly` and `OccursPos ()`, yet takes 3 steps to stabilize (`0 ∈ μ` while
`0 ∉ φ(φ(⊥))`). -/
theorem disproof_twoStep_s5_multiOcc (env : Unit → Set fin3S5Model.W) :
    let φ : Formula (Fin 3) Unit :=
      ((Formula.prop 0).and (Formula.dia ((Formula.prop 1).and (Formula.var ())))).or
        (((Formula.prop 1).and (Formula.dia ((Formula.prop 2).and (Formula.var ())))).or
          (Formula.prop 2))
    let F : Set fin3S5Model.W → Set fin3S5Model.W :=
      fun A ↦ φ.truthSet fin3S5Model.toCKModel (Function.update env () A)
    φ.IsPosModalOnly ∧ OccursPos () φ ∧ ¬ φ.SingleVarOcc () ∧
      Nat.iterate F 1 ∅ = ({2} : Set (Fin 3)) ∧
      Nat.iterate F 2 ∅ = ({1, 2} : Set (Fin 3)) ∧
      Nat.iterate F 3 ∅ = Set.univ ∧
      (0 : Fin 3) ∈ (Formula.mu () φ).truthSet fin3S5Model.toCKModel env ∧
      (0 : Fin 3) ∉
        (Formula.subst () (Formula.subst () .bot φ) φ).truthSet fin3S5Model.toCKModel env := by
  intro φ F
  have hstep : ∀ A : Set (Fin 3), ∀ w : Fin 3,
      w ∈ φ.truthSet fin3S5Model.toCKModel (Function.update env () A) ↔
        (w = 0 ∧ (1 : Fin 3) ∈ A) ∨ (w = 1 ∧ (2 : Fin 3) ∈ A) ∨ w = 2 := by
    intro A w; have hupd := Function.update_self () (A : Set fin3S5Model.W) env
    simp only [φ, Formula.truthSet_or, Formula.truthSet_and, Formula.truthSet_prop,
      Formula.truthSet_dia, Formula.truthSet_var, fin3S5Model]
    change w ∈ ({0} : Set (Fin 3)) ∩ {w : Fin 3 | ∀ v : Fin 3, w = v →
        ∃ u : Fin 3, (w, u) ∈ (Set.univ : Set (Fin 3 × Fin 3)) ∧
          u ∈ ({1} : Set (Fin 3)) ∩ Function.update env () (A : Set fin3S5Model.W) ()} ∪
      (({1} : Set (Fin 3)) ∩ {w : Fin 3 | ∀ v : Fin 3, w = v →
        ∃ u : Fin 3, (w, u) ∈ (Set.univ : Set (Fin 3 × Fin 3)) ∧
          u ∈ ({2} : Set (Fin 3)) ∩ Function.update env () (A : Set fin3S5Model.W) ()} ∪
        ({2} : Set (Fin 3))) ↔ _
    simp [hupd]; tauto
  have h1 : F ∅ = ({2} : Set (Fin 3)) := by
    ext (w : Fin 3); refine (hstep ∅ w).trans ?_; change _ ↔ w = 2; fin_cases w <;> simp
  have h2 : F (F ∅) = ({1, 2} : Set (Fin 3)) := by
    rw [h1]; ext (w : Fin 3); refine (hstep ({2} : Set (Fin 3)) w).trans ?_
    change _ ↔ w = 1 ∨ w = 2; fin_cases w <;> simp
  have h3 : F (F (F ∅)) = Set.univ := by
    rw [h2]; ext (w : Fin 3); refine (hstep ({1, 2} : Set (Fin 3)) w).trans ?_; change _ ↔ True
    fin_cases w <;> simp
  have hpos : OccursPos () φ := by simp [φ]
  have hmono : Monotone F :=
    Formula.truthSet_monotone_of_occursPos fin3S5Model.toCKModel env hpos
  refine ⟨by simp [φ], hpos, by simp [φ], h1, h2, h3, ?_, ?_⟩
  · exact iterate_le_lfp hmono 3 (by change (0 : Fin 3) ∈ F (F (F ∅)); rw [h3]; trivial)
  · rw [subst_twoStep_bot fin3S5Model env (by simp [φ]),
      show Nat.iterate F 2 ∅ = F (F ∅) from rfl, h2]
    change (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3)); simp

/-! ### Triangular Chain Models and Unbounded Pure-Positive Depth -/

/-- Carrier of upper-triangular pairs `{ p : I × I // p.2 ≤ p.1 }` over a linear order `I`. -/
abbrev TriWorld (I : Type w) [LinearOrder I] : Type w := { p : I × I // p.2 ≤ p.1 }

/-- Triangular chain $\mathsf{IS5}$-model parameterized by a linear order `I` and a parity tag
`isEven : I → Bool`, with worlds `TriWorld I`, upward persistence in the first coordinate,
equivalence on first-coordinate slices, and diagonal parity valuations. -/
def triChainIS5Model (I : Type w) [LinearOrder I] (isEven : I → Bool) :
    IS5Model.{0, w} (Fin 3) where
  W := TriWorld I; fallible := ∅; le w v := w.1.2 = v.1.2 ∧ w.1.1 ≤ v.1.1
  le_refl _ := ⟨rfl, le_rfl⟩; le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, le_trans h₁.2 h₂.2⟩
  rel := { p | p.1.1.1 = p.2.1.1 }
  val i := match i with
    | 0 => { w | ¬ (isEven w.1.1 = true ∧ w.1.2 = w.1.1) }
    | 1 => { w | isEven w.1.2 = true }
    | 2 => { w | ¬ (isEven w.1.1 = false ∧ w.1.2 = w.1.1) }
  val_mono := by
    intro i ⟨⟨t, b⟩, hbt⟩ ⟨⟨t', _⟩, _⟩ ⟨heq, hle⟩ hw; dsimp only at heq hle hbt; fin_cases i
    · simp only [Set.mem_ofPred_eq, not_and] at hw ⊢; intro hmod hdiag
      have htt' : t = t' := le_antisymm hle (by rw [← hdiag, ← heq]; exact hbt)
      exact hw (htt' ▸ hmod) (heq.trans (hdiag.trans htt'.symm))
    · simp only [Set.mem_ofPred_eq] at hw ⊢; exact heq ▸ hw
    · simp only [Set.mem_ofPred_eq, not_and] at hw ⊢; intro hmod hdiag
      have htt' : t = t' := le_antisymm hle (by rw [← hdiag, ← heq]; exact hbt)
      exact hw (htt' ▸ hmod) (heq.trans (hdiag.trans htt'.symm))
  fallible_subset_val _ := Set.empty_subset _; fallible_closed_le {_ _} _ h := h.elim
  fallible_closed_rel {_ _} _ h := h.elim; fallible_eq_empty := rfl
  rel_refl _ := rfl; rel_symm {_ _} h := h.symm; rel_trans {_ _ _} h₁ h₂ := h₁.trans h₂
  isForwardConfluent _ v w' hwv hle :=
    ⟨⟨(w'.1.1, v.1.2), le_trans v.2 (le_trans (by rw [hwv]) hle.2)⟩, ⟨rfl, hwv ▸ hle.2⟩, rfl⟩
  isBackwardConfluent w _ v' hwv hle :=
    ⟨⟨(v'.1.1, w.1.2), le_trans w.2 (le_trans (by rw [← hwv]) hle.2)⟩, ⟨rfl, hwv.symm ▸ hle.2⟩, rfl⟩

/-- Finite triangular $\mathsf{IS5}$-model of height `H`, obtained as `triChainIS5Model` over
`Fin H` with parity `decide (i.val % 2 = 0)`. -/
def triangleIS5Model (H : ℕ) : IS5Model.{0, 0} (Fin 3) :=
  triChainIS5Model (Fin H) (fun i ↦ decide (i.val % 2 = 0))

/-- Pure positive ($\to,\neg$-free) modal template $\Box(P_0 \lor (P_1 \land \Box(P_2 \lor X)))$
whose $\mu$-closure fails $k$-step stabilization on `triangleIS5Model (2 * k + 2)`. -/
def phiPos : Formula (Fin 3) Unit :=
  Formula.box
    ((Formula.prop 0).or ((Formula.prop 1).and (Formula.box ((Formula.prop 2).or (.var ())))))

/-- Syntactic properties of `phiPos`: pure positive modal with a single positive occurrence of
`()`, avoiding negative contexts, yet violating `OneModPathPos` and `DiaPathPos`. -/
theorem phiPos_syntax :
    phiPos.IsModal ∧ phiPos.IsPosModal ∧ phiPos.IsPosModalOnly ∧
      phiPos.SingleVarOcc () ∧ phiPos.VarPosNonNegCtx () ∧ OccursPos () phiPos ∧
      ¬ phiPos.OneModPathPos () ∧ ¬ phiPos.DiaPathPos () := by
  simp [phiPos]

private lemma triChainIS5Model_compRel_iff {I : Type w} [LinearOrder I] (isEven : I → Bool)
    (w u : TriWorld I) : (triChainIS5Model I isEven).compRel w u ↔ w.1.1 ≤ u.1.1 :=
  ⟨fun ⟨_, ⟨_, hle⟩, hrel⟩ ↦ le_trans hle (by rw [hrel]),
    fun hle ↦ ⟨⟨(u.1.1, w.1.2), le_trans w.2 hle⟩, ⟨rfl, hle⟩, rfl⟩⟩

private lemma mem_triChain_step {I : Type w} [LinearOrder I] (isEven : I → Bool)
    (env : Unit → Set (TriWorld I)) (A : Set (TriWorld I)) (w : TriWorld I) :
    w ∈ phiPos.truthSet (triChainIS5Model I isEven).toCKModel (Function.update env () A) ↔
      ∀ u : TriWorld I, w.1.1 ≤ u.1.1 →
        (¬ (isEven u.1.1 = true ∧ u.1.2 = u.1.1)) ∨
        (isEven u.1.2 = true ∧
          ∀ v : TriWorld I, u.1.1 ≤ v.1.1 →
            (¬ (isEven v.1.1 = false ∧ v.1.2 = v.1.1)) ∨ v ∈ A) := by
  have hb := IS5Model.truthSet_box_iff_forall_compRel (triChainIS5Model I isEven)
    (Function.update env () A)
    ((Formula.prop 0).or ((Formula.prop 1).and (Formula.box ((Formula.prop 2).or (.var ()))))) w
  refine hb.trans (forall_congr' fun u ↦ imp_congr (triChainIS5Model_compRel_iff isEven w u) ?_)
  simp only [Formula.truthSet_or, Formula.truthSet_and, Formula.truthSet_prop, Set.mem_union,
    Set.mem_inter_iff]
  rw [IS5Model.truthSet_box_iff_forall_compRel]
  exact or_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun v ↦
    imp_congr (triChainIS5Model_compRel_iff isEven u v) Iff.rfl))

private def triSlice (H m : ℕ) : Set (TriWorld (Fin H)) := { w | m ≤ w.1.1.val }

private lemma triSlice_step {H m : ℕ} (hm : m ≤ H) (env : Unit → Set (triangleIS5Model H).W) :
    phiPos.truthSet (triangleIS5Model H).toCKModel (Function.update env () (triSlice H m)) =
      triSlice H (if (if m % 2 = 0 then m else m - 1) = 0 then 0
        else (if m % 2 = 0 then m else m - 1) - 1) := by
  let m' : ℕ := if m % 2 = 0 then m else m - 1
  have hm'_even : m' % 2 = 0 := by dsimp [m']; split_ifs <;> omega
  have hm'_le : m' ≤ H := by dsimp [m']; split_ifs <;> omega
  have hm'_le_m : m' ≤ m := by dsimp [m']; split_ifs <;> omega
  have hinner : ∀ u : TriWorld (Fin H),
      (∀ v : TriWorld (Fin H), u.1.1 ≤ v.1.1 →
        (¬ (decide (v.1.1.val % 2 = 0) = false ∧ v.1.2 = v.1.1)) ∨ v ∈ triSlice H m) ↔
      m' ≤ u.1.1.val := by
    intro u; constructor
    · intro h; by_contra hlt; have hu_lt : u.1.1.val < m' := not_le.1 hlt
      rcases eq_or_ne m' 0 with hm'0 | hm'0
      · omega
      · let v : TriWorld (Fin H) := ⟨(⟨m' - 1, by omega⟩, ⟨m' - 1, by omega⟩), le_rfl⟩
        rcases h v (Fin.mk_le_mk.2 (Nat.le_pred_of_lt hu_lt)) with hv2 | hvs
        · exact hv2 ⟨by simp only [v, decide_eq_false_iff_not]; omega, rfl⟩
        · change m ≤ m' - 1 at hvs; omega
    · intro _ v huv; by_cases hvm : m ≤ v.1.1.val
      · exact Or.inr hvm
      · left; intro ⟨hmod, _⟩
        have hveq : v.1.1.val = m' := by
          have := Fin.le_def.1 huv; dsimp [m'] at *; split_ifs at * <;> omega
        simp only [hveq, decide_eq_false_iff_not] at hmod; exact hmod hm'_even
  ext (w : TriWorld (Fin H))
  refine (mem_triChain_step (fun i : Fin H ↦ decide (i.val % 2 = 0)) env (triSlice H m) w).trans ?_
  have hbody : ∀ u : TriWorld (Fin H),
      ((¬ (decide (u.1.1.val % 2 = 0) = true ∧ u.1.2 = u.1.1)) ∨
        (decide (u.1.2.val % 2 = 0) = true ∧
          ∀ v : TriWorld (Fin H), u.1.1 ≤ v.1.1 →
            (¬ (decide (v.1.1.val % 2 = 0) = false ∧ v.1.2 = v.1.1)) ∨ v ∈ triSlice H m)) ↔
      ((¬ (decide (u.1.1.val % 2 = 0) = true ∧ u.1.2 = u.1.1)) ∨
        (decide (u.1.2.val % 2 = 0) = true ∧ m' ≤ u.1.1.val)) :=
    fun u ↦ or_congr Iff.rfl (and_congr Iff.rfl (hinner u))
  simp_rw [hbody]
  change (∀ u : TriWorld (Fin H), w.1.1 ≤ u.1.1 →
    (¬ (decide (u.1.1.val % 2 = 0) = true ∧ u.1.2 = u.1.1)) ∨
      (decide (u.1.2.val % 2 = 0) = true ∧ m' ≤ u.1.1.val)) ↔
    (if m' = 0 then 0 else m' - 1) ≤ w.1.1.val
  constructor
  · intro h; split_ifs with hm'0
    · exact Nat.zero_le _
    · by_contra hlt; have hw_lt : w.1.1.val < m' - 1 := not_le.1 hlt
      let u : TriWorld (Fin H) := ⟨(⟨m' - 2, by omega⟩, ⟨m' - 2, by omega⟩), le_rfl⟩
      rcases h u (Fin.mk_le_mk.2 (Nat.le_pred_of_lt hw_lt)) with hu0 | ⟨_, hle⟩
      · exact hu0 ⟨by simp only [u, decide_eq_true_eq]; omega, rfl⟩
      · exact absurd hle (by dsimp [u]; omega)
  · intro hle u hwu; by_cases hu0 : ¬ (decide (u.1.1.val % 2 = 0) = true ∧ u.1.2 = u.1.1)
    · exact Or.inl hu0
    · right; rw [not_not] at hu0; refine ⟨by rw [hu0.2]; exact hu0.1, ?_⟩
      split_ifs at hle with hm'0
      · omega
      · have := le_trans hle hwu; have hmod : u.1.1.val % 2 = 0 := by simpa using hu0.1
        omega

/-- Exact level-by-level iteration formula for `phiPos` on `triangleIS5Model (2 * k + 2)`:
for `1 ≤ n ≤ k + 1`, the `n`-th approximant is `{ w | 2 * k + 2 - (2 * n - 1) ≤ w.1.1.val }`,
and the `(k + 2)`-nd approximant equals `Set.univ`. -/
theorem triangleIS5Model_posTwoBox_iter (k : ℕ) (hk : 1 ≤ k)
    (env : Unit → Set (triangleIS5Model (2 * k + 2)).W) :
    let F : Set (triangleIS5Model (2 * k + 2)).W → Set (triangleIS5Model (2 * k + 2)).W :=
      fun A ↦ phiPos.truthSet (triangleIS5Model (2 * k + 2)).toCKModel (Function.update env () A)
    (∀ n, 1 ≤ n → n ≤ k + 1 →
      Nat.iterate F n ∅ = { w : TriWorld (Fin (2 * k + 2)) |
        2 * k + 2 - (2 * n - 1) ≤ w.1.1.val }) ∧
      Nat.iterate F (k + 2) ∅ = Set.univ := by
  intro F
  have hmain : ∀ n, 1 ≤ n → n ≤ k + 1 →
      Nat.iterate F n ∅ = triSlice (2 * k + 2) (2 * k + 2 - (2 * n - 1)) := by
    intro n hn1 hnle; induction n with
    | zero => omega
    | succ m ih =>
        rw [Function.iterate_succ_apply']; rcases eq_or_lt_of_le hn1 with hm0 | hm1
        · have hm0' : m = 0 := by omega
          subst hm0'
          have h0 : (∅ : Set (triangleIS5Model (2 * k + 2)).W) =
              triSlice (2 * k + 2) (2 * k + 2) := by
            ext (w : TriWorld (Fin (2 * k + 2))); change False ↔ 2 * k + 2 ≤ w.1.1.val
            exact ⟨False.elim, not_le.2 w.1.1.isLt⟩
          have hstep : F (triSlice (2 * k + 2) (2 * k + 2)) = _ := triSlice_step le_rfl env
          change F ∅ = _; rw [h0, hstep]; congr 1; simp [show (2 * k + 2) % 2 = 0 by omega]
        · rw [ih (by omega) (by omega)]
          have hstep : F (triSlice (2 * k + 2) (2 * k + 2 - (2 * m - 1))) = _ :=
            triSlice_step (H := 2 * k + 2) (m := 2 * k + 2 - (2 * m - 1)) (by omega) env
          change F (triSlice (2 * k + 2) (2 * k + 2 - (2 * m - 1))) = _; rw [hstep]; congr 1
          have hodd : (2 * k + 2 - (2 * m - 1)) % 2 = 1 := by omega
          have hne0 : (2 * k + 2 - (2 * m - 1)) - 1 ≠ 0 := by omega
          simp only [hodd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, hne0]; omega
  refine ⟨fun n hn1 hnle ↦ hmain n hn1 hnle, ?_⟩
  rw [Function.iterate_succ_apply', hmain (k + 1) (by omega) le_rfl,
    show 2 * k + 2 - (2 * (k + 1) - 1) = 1 by omega]
  have hstep : F (triSlice (2 * k + 2) 1) = _ :=
    triSlice_step (H := 2 * k + 2) (m := 1) (by omega) env
  change F (triSlice (2 * k + 2) 1) = Set.univ; rw [hstep]; ext (w : TriWorld (Fin (2 * k + 2)))
  change (if (if 1 % 2 = 0 then 1 else 1 - 1) = 0 then 0 else _) ≤ w.1.1.val ↔ True; simp

/-- On `triangleIS5Model 4` (10 worlds, $k = 1$), the pure positive single-occurrence formula
$\mu X.\phi_{\mathrm{pos}}$ violates two-step collapse at world `(0, 0)`. -/
theorem disproof_twoStep_posModal (env : Unit → Set (triangleIS5Model 4).W) :
    let w₀ : TriWorld (Fin 4) := ⟨(0, 0), le_rfl⟩
    w₀ ∈ (Formula.mu () phiPos).truthSet (triangleIS5Model 4).toCKModel env ∧
    w₀ ∉ (Formula.subst () (Formula.subst () .bot phiPos) phiPos).truthSet
      (triangleIS5Model 4).toCKModel env := by
  intro w₀; have hiter := triangleIS5Model_posTwoBox_iter 1 le_rfl env
  have hmono : Monotone
      (fun A ↦ phiPos.truthSet (triangleIS5Model 4).toCKModel (Function.update env () A)) :=
    Formula.truthSet_monotone_of_occursPos (triangleIS5Model 4).toCKModel env
      phiPos_syntax.2.2.2.2.2.1
  refine ⟨iterate_le_lfp hmono 3 (by rw [hiter.2]; trivial), ?_⟩
  rw [subst_twoStep_bot (triangleIS5Model 4) env phiPos_syntax.1, hiter.1 2 (by decide) (by decide)]
  change ¬ (1 ≤ 0); omega

/-- For every $k \ge 1$, the $k$-th (and $(k+1)$-st) approximant of `phiPos` on
`triangleIS5Model (2 * k + 2)` fails to capture world `(0, 0)` of $\mu X.\phi_{\mathrm{pos}}$,
showing unbounded iteration depth for a single pure-positive modal template. -/
theorem disproof_unbounded_posModal (k : ℕ) (hk : 1 ≤ k)
    (env : Unit → Set (triangleIS5Model (2 * k + 2)).W) :
    let M := triangleIS5Model (2 * k + 2)
    let F : Set M.W → Set M.W := fun A ↦ phiPos.truthSet M.toCKModel (Function.update env () A)
    let w₀ : TriWorld (Fin (2 * k + 2)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩
    w₀ ∈ (Formula.mu () phiPos).truthSet M.toCKModel env ∧
      w₀ ∉ Nat.iterate F k ∅ ∧ w₀ ∉ Nat.iterate F (k + 1) ∅ := by
  intro M F w₀; have hiter := triangleIS5Model_posTwoBox_iter k hk env
  have hmono : Monotone F :=
    Formula.truthSet_monotone_of_occursPos M.toCKModel env phiPos_syntax.2.2.2.2.2.1
  refine ⟨iterate_le_lfp hmono (k + 2) (by rw [hiter.2]; trivial), ?_, ?_⟩
  · rw [hiter.1 k hk (by omega)]; change ¬ (2 * k + 2 - (2 * k - 1) ≤ 0); omega
  · rw [hiter.1 (k + 1) (by omega) le_rfl]; change ¬ (2 * k + 2 - (2 * (k + 1) - 1) ≤ 0); omega

/-! ### Part 2, Disproof 1: Non-Collapsibility of $\mu X.\Diamond(P \to X)$ -/

/-- Chain-ladder $\mathsf{IS5}$-model over any linear order `I`, with worlds `I × Bool`, upward
order `(i, b) ⪯ (j, b')` forcing strict increase `i < j` when jumping from `false` to `true`,
equivalence on `I`-fibers, and `val ()` true on the `true` rail. -/
def chainLadderIS5Model (I : Type w) [LinearOrder I] : IS5Model.{0, w} Unit where
  W := I × Bool; fallible := ∅
  le w v := (w.2 = v.2 ∧ w.1 ≤ v.1) ∨ (w.2 = false ∧ v.2 = true ∧ w.1 < v.1)
  le_refl _ := Or.inl ⟨rfl, le_rfl⟩
  le_trans := by
    intro w v u hwv hvu
    rcases hwv with ⟨h1, hl1⟩ | ⟨h1, h2, hl1⟩
    · rcases hvu with ⟨h3, hl2⟩ | ⟨h3, h4, hl2⟩
      · exact Or.inl ⟨h1.trans h3, le_trans hl1 hl2⟩
      · exact Or.inr ⟨h1.trans h3, h4, lt_of_le_of_lt hl1 hl2⟩
    · rcases hvu with ⟨h3, hl2⟩ | ⟨h3, _, _⟩
      · exact Or.inr ⟨h1, h3.symm.trans h2, lt_of_lt_of_le hl1 hl2⟩
      · exact absurd (h2.symm.trans h3) (by decide)
  rel := { p | p.1.1 = p.2.1 }; val _ := { w | w.2 = true }
  val_mono := by
    intro _ _ _ hle hw
    rcases hle with ⟨heq, _⟩ | ⟨_, ht, _⟩ <;> [exact heq.symm.trans hw; exact ht]
  fallible_subset_val _ := Set.empty_subset _; fallible_closed_le {_ _} _ h := h.elim
  fallible_closed_rel {_ _} _ h := h.elim; fallible_eq_empty := rfl
  rel_refl _ := rfl; rel_symm {_ _} h := h.symm; rel_trans {_ _ _} h₁ h₂ := h₁.trans h₂
  isForwardConfluent _ v w' hwv hle := by
    rcases hle with ⟨_, hwi⟩ | ⟨_, _, hwi⟩
    · exact ⟨(w'.1, v.2), Or.inl ⟨rfl, hwv ▸ hwi⟩, rfl⟩
    · refine ⟨(w'.1, true), ?_, rfl⟩; cases hv2 : v.2
      · exact Or.inr ⟨hv2, rfl, hwv ▸ hwi⟩
      · exact Or.inl ⟨hv2, le_of_lt (hwv ▸ hwi)⟩
  isBackwardConfluent w _ v' hwv hle := by
    rcases hle with ⟨_, hvi⟩ | ⟨_, _, hvi⟩
    · exact ⟨(v'.1, w.2), Or.inl ⟨rfl, hwv.symm ▸ hvi⟩, rfl⟩
    · refine ⟨(v'.1, true), ?_, rfl⟩; cases hw2 : w.2
      · exact Or.inr ⟨hw2, rfl, hwv.symm ▸ hvi⟩
      · exact Or.inl ⟨hw2, le_of_lt (hwv.symm ▸ hvi)⟩

/-- Closed guarded single-occurrence formula $\mu X.\Diamond(P \to X)$. -/
def phiNegImp : Formula Unit Unit := Formula.mu () (Formula.dia ((Formula.prop ()).imp (.var ())))

/-- `phiNegImp` is closed, well-formed, guarded, and satisfies `HasSingleBoundOcc`. -/
theorem phiNegImp_props :
    phiNegImp.IsClosed ∧ phiNegImp.IsWf ∧ phiNegImp.IsGuarded ∧ phiNegImp.HasSingleBoundOcc := by
  simp [phiNegImp, Formula.isClosed_iff, Formula.hasSingleBoundOcc_iff,
    Formula.uniqueBinders_iff]

private abbrev DownChain : Type := { n : ℤ // n ≤ 0 }

private lemma chainLadder_le_iff {I : Type w} [LinearOrder I] (w v : I × Bool) :
    (chainLadderIS5Model I).le w v ↔
      (w.2 = v.2 ∧ w.1 ≤ v.1) ∨ (w.2 = false ∧ v.2 = true ∧ w.1 < v.1) := Iff.rfl

private lemma chainLadder_truthSet_downChain (env : Unit → Set (chainLadderIS5Model DownChain).W) :
    phiNegImp.truthSet (chainLadderIS5Model DownChain).toCKModel env = Set.univ := by
  let L : Set (DownChain × Bool) := phiNegImp.truthSet (chainLadderIS5Model DownChain).toCKModel env
  have hunfold : ∀ w : DownChain × Bool, w ∈ L ↔
      ∀ v : DownChain × Bool, (chainLadderIS5Model DownChain).le w v →
        ∃ u : DownChain × Bool, v.1 = u.1 ∧
          ∀ u' : DownChain × Bool, (chainLadderIS5Model DownChain).le u u' →
            u'.2 = true → u' ∈ L := by
    have heq : L = (Formula.dia ((Formula.prop ()).imp (.var ()))).truthSet
        (chainLadderIS5Model DownChain).toCKModel (Function.update env () L) := by
      change phiNegImp.truthSet (chainLadderIS5Model DownChain).toCKModel env = _
      exact Formula.truthSet_mu_unfold (chainLadderIS5Model DownChain).toCKModel env (by simp)
    intro w; conv_lhs => rw [heq]
    simp only [Formula.truthSet_dia, Formula.truthSet_imp, Formula.truthSet_prop,
      Formula.truthSet_var, Set.mem_ofPred_eq]
    constructor
    · intro h v hv; obtain ⟨u, hu1, hu2⟩ := h v hv
      exact ⟨u, hu1, fun u' hu' hb ↦ by
        have := hu2 u' hu' hb; rw [Function.update_self] at this; exact this⟩
    · intro h v hv; obtain ⟨u, hu1, hu2⟩ := h v hv
      exact ⟨u, hu1, fun u' hu' hb ↦ by rw [Function.update_self]; exact hu2 u' hu' hb⟩
  have hind : ∀ n : ℕ, ∀ (i : DownChain) (b : Bool), (-i.1).natAbs ≤ n → (i, b) ∈ L := by
    intro n; induction n with
    | zero =>
        intro ⟨i, hi⟩ b hn; dsimp only at hn; rw [hunfold]
        intro ⟨⟨i', hi'⟩, b'⟩ hle; rw [chainLadder_le_iff] at hle; dsimp only at hle
        have hi0 : i' = 0 := by
          rcases hle with ⟨_, h⟩ | ⟨_, _, h⟩ <;> [have := Subtype.mk_le_mk.1 h;
            have := Subtype.mk_lt_mk.1 h] <;> omega
        refine ⟨(⟨i', hi'⟩, false), rfl, fun ⟨⟨j, hj⟩, c⟩ hle' hc ↦ ?_⟩
        exfalso; rw [chainLadder_le_iff] at hle'; dsimp only at hle' hc; subst hc
        rcases hle' with ⟨hft, _⟩ | ⟨_, _, hlt⟩
        · exact absurd hft (by decide)
        · have := Subtype.mk_lt_mk.1 hlt; omega
    | succ n ih =>
        intro ⟨i, hi⟩ b hn; dsimp only at hn; rw [hunfold]
        intro ⟨⟨i', hi'⟩, b'⟩ hle; rw [chainLadder_le_iff] at hle; dsimp only at hle
        refine ⟨(⟨i', hi'⟩, false), rfl, fun ⟨⟨j, hj⟩, c⟩ hle' hc ↦ ?_⟩
        rw [chainLadder_le_iff] at hle'; dsimp only at hle' hc; subst hc
        rcases hle' with ⟨hft, _⟩ | ⟨_, _, hlt⟩
        · exact absurd hft (by decide)
        · have := Subtype.mk_lt_mk.1 hlt; have hii' : i ≤ i' := by
            rcases hle with ⟨_, h⟩ | ⟨_, _, h⟩ <;> [exact Subtype.mk_le_mk.1 h;
              exact le_of_lt (Subtype.mk_lt_mk.1 h)]
          exact ih ⟨j, hj⟩ true (by dsimp; omega)
  ext (w : DownChain × Bool); exact ⟨fun _ ↦ trivial, fun _ ↦ hind (-w.1.1).natAbs w.1 w.2 le_rfl⟩

private lemma chainLadder_notMem_sumChain
    (env : Unit → Set (chainLadderIS5Model (ℕ ⊕ₗ DownChain)).W) :
    ((Sum.inlₗ 0, false) : (ℕ ⊕ₗ DownChain) × Bool) ∉
      phiNegImp.truthSet (chainLadderIS5Model (ℕ ⊕ₗ DownChain)).toCKModel env := by
  let M := chainLadderIS5Model (ℕ ⊕ₗ DownChain)
  let Y : Set ((ℕ ⊕ₗ DownChain) × Bool) := { w | ∃ m : DownChain, w.1 = Sum.inrₗ m }
  have hpre : (Formula.dia ((Formula.prop ()).imp (.var ()))).truthSet
      M.toCKModel (Function.update env () Y) ⊆ Y := by
    intro ⟨x, b⟩ hx
    rcases sumLex_cases x with ⟨n, rfl⟩ | ⟨m, rfl⟩
    · exfalso
      obtain ⟨(u : (ℕ ⊕ₗ DownChain) × Bool), hrel, hu⟩ := hx (Sum.inlₗ n, b) (Or.inl ⟨rfl, le_rfl⟩)
      have hlt : u.1 < Sum.inlₗ (n + 1) := by
        rw [← show Sum.inlₗ n = u.1 from hrel]; exact Sum.Lex.inl_lt_inl_iff.2 (Nat.lt_succ_self n)
      have hub : (chainLadderIS5Model (ℕ ⊕ₗ DownChain)).le u (Sum.inlₗ (n + 1), true) := by
        rw [chainLadder_le_iff]
        cases hu2 : u.2 <;> [exact Or.inr ⟨rfl, rfl, hlt⟩; exact Or.inl ⟨rfl, le_of_lt hlt⟩]
      obtain ⟨m, hm⟩ := hu (Sum.inlₗ (n + 1), true) hub rfl; cases congrArg ofLex hm
    · exact ⟨m, rfl⟩
  intro hmem; obtain ⟨m, hm⟩ := Formula.truthSet_mu_le M.toCKModel env hpre hmem
  cases congrArg ofLex hm

private def tailMatch1 (N : ℕ) (w₁ : DownChain × Bool) (w₂ : (ℕ ⊕ₗ DownChain) × Bool) : Prop :=
  w₁.2 = w₂.2 ∧
  ((-(N : ℤ) ≤ w₁.1.1 ∧ w₂.1 = Sum.inrₗ w₁.1) ∨
   (w₁.1.1 < -(N : ℤ) ∧ w₂.1 < Sum.inrₗ ⟨-(N : ℤ), by omega⟩))

private lemma tailMatch1_le1 {K : ℕ} {w₁ v₁ : DownChain × Bool} {w₂ : (ℕ ⊕ₗ DownChain) × Bool}
    (hR : tailMatch1 (K + 1) w₁ w₂) (hle : (chainLadderIS5Model DownChain).le w₁ v₁) :
    ∃ v₂, (chainLadderIS5Model (ℕ ⊕ₗ DownChain)).le w₂ v₂ ∧ tailMatch1 K v₁ v₂ := by
  rcases w₁ with ⟨⟨i₁, hi₁⟩, b₁⟩; rcases v₁ with ⟨⟨j₁, hj₁⟩, b₁'⟩
  dsimp only [tailMatch1] at hR; rw [chainLadder_le_iff] at hle; dsimp only at hle
  have hwi : i₁ ≤ j₁ := by
    rcases hle with ⟨_, h⟩ | ⟨_, _, h⟩ <;> [exact Subtype.mk_le_mk.1 h;
      exact le_of_lt (Subtype.mk_lt_mk.1 h)]
  by_cases htail : -(K : ℤ) ≤ j₁
  · refine ⟨(Sum.inrₗ ⟨j₁, hj₁⟩, b₁'), ?_, ⟨rfl, Or.inl ⟨htail, rfl⟩⟩⟩
    rw [chainLadder_le_iff, ← hR.1]
    rcases hR.2 with ⟨_, hw2⟩ | ⟨_, hw2lt⟩
    · rw [hw2]; rcases hle with ⟨heq, hle'⟩ | ⟨hb1, hb2, hlt'⟩ <;>
        [exact Or.inl ⟨heq, Sum.Lex.inr_le_inr_iff.2 hle'⟩;
         exact Or.inr ⟨hb1, hb2, Sum.Lex.inr_lt_inr_iff.2 hlt'⟩]
    · have hlt2 : w₂.1 < Sum.inrₗ ⟨j₁, hj₁⟩ := lt_of_lt_of_le hw2lt
        (Sum.Lex.inr_le_inr_iff.2 (Subtype.mk_le_mk.2 (by dsimp; omega)))
      rcases hle with ⟨heq, _⟩ | ⟨hb1, hb2, _⟩ <;>
        [exact Or.inl ⟨heq, le_of_lt hlt2⟩; exact Or.inr ⟨hb1, hb2, hlt2⟩]
  · by_cases heq_i : i₁ = j₁
    · subst heq_i
      have hbw : b₁ = b₁' := by
        rcases hle with ⟨heq, _⟩ | ⟨_, _, hlt'⟩ <;> [exact heq; exact absurd hlt' (lt_irrefl _)]
      subst hbw; refine ⟨w₂, (chainLadderIS5Model (ℕ ⊕ₗ DownChain)).le_refl w₂,
        ⟨hR.1, Or.inr ⟨by dsimp; omega, ?_⟩⟩⟩
      rcases hR.2 with ⟨_, hw2⟩ | ⟨_, hw2lt⟩
      · rw [hw2]; exact Sum.Lex.inr_lt_inr_iff.2 (Subtype.mk_lt_mk.2 (by omega))
      · exact lt_of_lt_of_le hw2lt (Sum.Lex.inr_le_inr_iff.2 (Subtype.mk_le_mk.2 (by dsimp; omega)))
    · have hdeep : i₁ < -(K + 1 : ℤ) := by omega
      have hw2lt : w₂.1 < Sum.inrₗ ⟨-(K + 1 : ℤ), by omega⟩ := by
        rcases hR.2 with ⟨_, _⟩ | ⟨_, hw2lt⟩ <;> [omega; exact hw2lt]
      have hnext : ∃ j₂, w₂.1 < j₂ ∧ j₂ < Sum.inrₗ ⟨-(K : ℤ), by omega⟩ := by
        rcases sumLex_cases w₂.1 with ⟨n, hn⟩ | ⟨m, hm⟩
        · rw [hn]; exact ⟨Sum.inlₗ (n + 1), Sum.Lex.inl_lt_inl_iff.2 (Nat.lt_succ_self n),
            Sum.Lex.inl_lt_inr _ _⟩
        · rw [hm] at hw2lt ⊢; rw [Sum.Lex.inr_lt_inr_iff, Subtype.mk_lt_mk] at hw2lt
          exact ⟨Sum.inrₗ ⟨m.1 + 1, by omega⟩,
            Sum.Lex.inr_lt_inr_iff.2 (Subtype.mk_lt_mk.2 (by omega)),
            Sum.Lex.inr_lt_inr_iff.2 (Subtype.mk_lt_mk.2 (by omega))⟩
      obtain ⟨j₂, hj₂_gt, hj₂_lt⟩ := hnext
      refine ⟨(j₂, b₁'), ?_, ⟨rfl, Or.inr ⟨by dsimp; omega, hj₂_lt⟩⟩⟩
      rw [chainLadder_le_iff, ← hR.1]
      rcases hle with ⟨heq, _⟩ | ⟨hb1, hb2, _⟩ <;>
        [exact Or.inl ⟨heq, le_of_lt hj₂_gt⟩; exact Or.inr ⟨hb1, hb2, hj₂_gt⟩]

private lemma tailMatch1_le2 {K : ℕ} {w₁ : DownChain × Bool} {w₂ v₂ : (ℕ ⊕ₗ DownChain) × Bool}
    (hR : tailMatch1 (K + 1) w₁ w₂) (hle : (chainLadderIS5Model (ℕ ⊕ₗ DownChain)).le w₂ v₂) :
    ∃ v₁, (chainLadderIS5Model DownChain).le w₁ v₁ ∧ tailMatch1 K v₁ v₂ := by
  rcases w₁ with ⟨⟨i₁, hi₁⟩, b₁⟩; dsimp only [tailMatch1] at hR; rw [chainLadder_le_iff] at hle
  have hwv2 : w₂.1 ≤ v₂.1 := by rcases hle with ⟨_, h⟩ | ⟨_, _, h⟩ <;> [exact h; exact le_of_lt h]
  by_cases htail : Sum.inrₗ ⟨-(K : ℤ), by omega⟩ ≤ v₂.1
  · rcases sumLex_cases v₂.1 with ⟨n, hn⟩ | ⟨m, hm⟩
    · exfalso; rw [hn] at htail; exact Sum.Lex.not_inr_le_inl htail
    · rw [hm, Sum.Lex.inr_le_inr_iff, Subtype.mk_le_mk] at htail
      refine ⟨(m, v₂.2), ?_, ⟨rfl, Or.inl ⟨htail, hm⟩⟩⟩; rw [chainLadder_le_iff, hR.1]
      rcases hR.2 with ⟨_, hw2⟩ | ⟨_, _⟩
      · rw [hw2, hm] at hle; rcases hle with ⟨heq, hle'⟩ | ⟨hb1, hb2, hlt'⟩ <;>
          [exact Or.inl ⟨heq, Sum.Lex.inr_le_inr_iff.1 hle'⟩;
           exact Or.inr ⟨hb1, hb2, Sum.Lex.inr_lt_inr_iff.1 hlt'⟩]
      · have hlt1 : (⟨i₁, hi₁⟩ : DownChain) < m := Subtype.mk_lt_mk.2 (by dsimp at *; omega)
        rcases hle with ⟨heq, _⟩ | ⟨hb1, hb2, _⟩ <;>
          [exact Or.inl ⟨heq, le_of_lt hlt1⟩; exact Or.inr ⟨hb1, hb2, hlt1⟩]
  · have hv2lt : v₂.1 < Sum.inrₗ ⟨-(K : ℤ), by omega⟩ := lt_of_not_ge htail
    by_cases heq_i : w₂.1 = v₂.1
    · have hbw : w₂.2 = v₂.2 := by
        rcases hle with ⟨heq, _⟩ | ⟨_, _, hlt'⟩ <;>
          [exact heq; (exfalso; rw [heq_i] at hlt'; exact lt_irrefl _ hlt')]
      refine ⟨(⟨i₁, hi₁⟩, b₁), (chainLadderIS5Model DownChain).le_refl _,
        ⟨hR.1.trans hbw, Or.inr ⟨?_, heq_i ▸ hv2lt⟩⟩⟩
      rcases hR.2 with ⟨_, hw2⟩ | ⟨hw1lt, _⟩
      · rw [← heq_i, hw2, Sum.Lex.inr_lt_inr_iff, Subtype.mk_lt_mk] at hv2lt; exact hv2lt
      · dsimp; omega
    · have hwv_lt : w₂.1 < v₂.1 := lt_of_le_of_ne hwv2 heq_i
      have hw1lt : i₁ < -(K + 1 : ℤ) := by
        rcases hR.2 with ⟨_, hw2⟩ | ⟨hw1lt, _⟩
        · exfalso; rw [hw2] at hwv_lt
          rcases sumLex_cases v₂.1 with ⟨n, hn⟩ | ⟨m, hm⟩
          · rw [hn] at hwv_lt; exact Sum.Lex.not_inr_lt_inl hwv_lt
          · rw [hm] at hwv_lt hv2lt; rw [Sum.Lex.inr_lt_inr_iff, Subtype.mk_lt_mk] at hwv_lt hv2lt
            omega
        · exact hw1lt
      let j₁ : DownChain := ⟨i₁ + 1, by omega⟩
      have hj₁_gt : (⟨i₁, hi₁⟩ : DownChain) < j₁ := Subtype.mk_lt_mk.2 (by omega)
      refine ⟨(j₁, v₂.2), ?_, ⟨rfl, Or.inr ⟨by dsimp [j₁]; omega, hv2lt⟩⟩⟩
      rw [chainLadder_le_iff, hR.1]
      rcases hle with ⟨heq, _⟩ | ⟨hb1, hb2, _⟩ <;>
        [exact Or.inl ⟨heq, le_of_lt hj₁_gt⟩; exact Or.inr ⟨hb1, hb2, hj₁_gt⟩]

private lemma chainLadder_modal_univ_imp (ψ : Formula Unit Unit) (hm : ψ.IsModal) (hc : ψ.IsClosed)
    (env₁ : Unit → Set (chainLadderIS5Model DownChain).W)
    (env₂ : Unit → Set (chainLadderIS5Model (ℕ ⊕ₗ DownChain)).W)
    (huniv : ψ.truthSet (chainLadderIS5Model DownChain).toCKModel env₁ = Set.univ) :
    ψ.truthSet (chainLadderIS5Model (ℕ ⊕ₗ DownChain)).toCKModel env₂ = Set.univ := by
  ext (w₂ : (ℕ ⊕ₗ DownChain) × Bool); refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let N := ψ.size
  obtain ⟨w₁, hR⟩ : ∃ w₁ : DownChain × Bool, tailMatch1 N w₁ w₂ := by
    by_cases htail : Sum.inrₗ ⟨-(N : ℤ), by omega⟩ ≤ w₂.1
    · rcases sumLex_cases w₂.1 with ⟨n, hn⟩ | ⟨m, hm'⟩
      · exfalso; rw [hn] at htail; exact Sum.Lex.not_inr_le_inl htail
      · rw [hm', Sum.Lex.inr_le_inr_iff, Subtype.mk_le_mk] at htail
        exact ⟨(m, w₂.2), rfl, Or.inl ⟨htail, hm'⟩⟩
    · refine ⟨(⟨-(N + 1 : ℤ), by omega⟩, w₂.2), rfl, Or.inr ⟨by dsimp; omega, lt_of_not_ge htail⟩⟩
  exact (truthSet_isModal_sim (chainLadderIS5Model DownChain)
    (chainLadderIS5Model (ℕ ⊕ₗ DownChain)) tailMatch1
    (fun _ _ (w₁' : DownChain × Bool) (w₂' : (ℕ ⊕ₗ DownChain) × Bool) hR ↦ by
      change w₁'.2 = true ↔ w₂'.2 = true; rw [hR.1])
    (fun _ _ _ _ hR hle ↦ tailMatch1_le1 hR hle) (fun _ _ _ _ hR hle ↦ tailMatch1_le2 hR hle)
    (fun _ _ (w₂' : (ℕ ⊕ₗ DownChain) × Bool) (u₁ : DownChain × Bool) hR hu₁ ↦ by
      dsimp only [chainLadderIS5Model, Set.mem_ofPred_eq] at hu₁ ⊢
      exact ⟨(w₂'.1, u₁.2), rfl, rfl, by rw [← hu₁]; exact hR.2⟩)
    (fun _ (w₁' : DownChain × Bool) _ (u₂ : (ℕ ⊕ₗ DownChain) × Bool) hR hu₂ ↦ by
      dsimp only [chainLadderIS5Model, Set.mem_ofPred_eq] at hu₂ ⊢
      exact ⟨(w₁'.1, u₂.2), rfl, rfl, by rw [← hu₂]; exact hR.2⟩)
    env₁ env₂ hm hc N w₁ w₂ le_rfl hR).1 (huniv ▸ Set.mem_univ w₁)

/-- Global validity disproof for `phiNegImp`: no closed modal formula agrees in global validity
with $\mu X.\Diamond(P \to X)$ across all $\mathsf{IS5}$-models. -/
theorem not_isModal_global_collapse_is5 :
    ¬ ∃ ψ : Formula Unit Unit, ψ.IsModal ∧ ψ.IsClosed ∧
      ∀ (M : IS5Model.{0, 0} Unit),
        ψ.truthSet M.toCKModel (fun _ ↦ ∅) = Set.univ ↔
          phiNegImp.truthSet M.toCKModel (fun _ ↦ ∅) = Set.univ := by
  rintro ⟨ψ, hm, hc, heq⟩
  have h2 := chainLadder_modal_univ_imp ψ hm hc (fun _ ↦ ∅) (fun _ ↦ ∅)
    ((heq (chainLadderIS5Model DownChain)).2 (chainLadder_truthSet_downChain (fun _ ↦ ∅)))
  exact chainLadder_notMem_sumChain (fun _ ↦ ∅)
    (((heq (chainLadderIS5Model (ℕ ⊕ₗ DownChain))).1 h2) ▸ Set.mem_univ _)

/-- Pointwise disproof of modal collapse over $\mathsf{IS5}$-models: no closed modal formula is
semantically equivalent to `phiNegImp` ($\mu X.\Diamond(P \to X)$) over all
$\mathsf{IS5}$-models. -/
theorem not_isModal_collapse_is5 :
    ¬ ∃ ψ : Formula Unit Unit, ψ.IsModal ∧ ψ.IsClosed ∧
      ∀ (M : IS5Model.{0, 0} Unit) (w : M.W),
        w ∈ ψ.truthSet M.toCKModel (fun _ ↦ ∅) ↔
          w ∈ phiNegImp.truthSet M.toCKModel (fun _ ↦ ∅) := by
  rintro ⟨ψ, hm, hc, hiff⟩; refine not_isModal_global_collapse_is5 ⟨ψ, hm, hc, fun M ↦ ?_⟩
  simp only [Set.eq_univ_iff_forall]; exact forall_congr' (hiff M)

/-! ### Part 2, Disproof 2: Non-Collapsibility of Pure Positive $\mu X.\phi_{\mathrm{pos}}$ -/

/-- Closed, well-formed, guarded, pure-positive single-occurrence formula
$\mu X.\Box(P_0 \lor (P_1 \land \Box(P_2 \lor X)))$. -/
def phiPosMu : Formula (Fin 3) Unit := Formula.mu () phiPos

/-- `phiPosMu` is closed, well-formed, guarded, `IsPosModal`, and satisfies `HasSingleBoundOcc`. -/
theorem phiPosMu_props :
    phiPosMu.IsClosed ∧ phiPosMu.IsWf ∧ phiPosMu.IsGuarded ∧
      phiPosMu.IsPosModal ∧ phiPosMu.HasSingleBoundOcc := by
  simp [phiPosMu, phiPos, Formula.isClosed_iff, Formula.hasSingleBoundOcc_iff,
    Formula.uniqueBinders_iff]

private def isEvenDown (n : DownChain) : Bool := decide (n.1.natAbs % 2 = 1)

private def isEvenTriChain2 (x : ℤ ⊕ₗ DownChain) : Bool :=
  match ofLex x with | Sum.inl n => decide (n % 2 = 0) | Sum.inr m => isEvenDown m

private lemma triChain_le_iff {I : Type w} [LinearOrder I] (isEven : I → Bool) (w v : TriWorld I) :
    (triChainIS5Model I isEven).le w v ↔ w.1.2 = v.1.2 ∧ w.1.1 ≤ v.1.1 := Iff.rfl

private lemma triChain_truthSet_downChain
    (env : Unit → Set (triChainIS5Model DownChain isEvenDown).W) :
    phiPosMu.truthSet (triChainIS5Model DownChain isEvenDown).toCKModel env = Set.univ := by
  let L : Set (TriWorld DownChain) :=
    phiPosMu.truthSet (triChainIS5Model DownChain isEvenDown).toCKModel env
  have hunfold : L = phiPos.truthSet (triChainIS5Model DownChain isEvenDown).toCKModel
      (Function.update env () L) := by
    change phiPosMu.truthSet (triChainIS5Model DownChain isEvenDown).toCKModel env = _
    exact Formula.truthSet_mu_unfold (triChainIS5Model DownChain isEvenDown).toCKModel env
      phiPos_syntax.2.2.2.2.2.1
  have hind : ∀ n : ℕ, ∀ (w : TriWorld DownChain), (-w.1.1.1).natAbs ≤ n → w ∈ L := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro ⟨⟨t, b⟩, hbt⟩ hn; dsimp only at hn; rw [hunfold]
        refine (mem_triChain_step isEvenDown env L ⟨(t, b), hbt⟩).2 fun ⟨⟨t', b'⟩, hb't'⟩ htt' ↦ ?_
        by_cases hgt : t < t'
        · have hmem : (⟨(t', b'), hb't'⟩ : TriWorld DownChain) ∈ L :=
            ih (-t'.1).natAbs (by have := t.2; have := t'.2; have := Subtype.mk_lt_mk.1 hgt; omega)
              ⟨(t', b'), hb't'⟩ le_rfl
          rw [hunfold] at hmem
          exact (mem_triChain_step isEvenDown env L ⟨(t', b'), hb't'⟩).1 hmem
            ⟨(t', b'), hb't'⟩ le_rfl
        · have hteq : t' = t := le_antisymm (not_lt.1 hgt) htt'
          by_cases hev : isEvenDown t = false
          · left; intro ⟨h, _⟩; dsimp only at h; rw [hteq] at h
            exact absurd (hev.symm.trans h) (by decide)
          · have hevt : isEvenDown t = true := Bool.eq_true_of_not_eq_false hev
            by_cases hdiag : b' = t
            · right; refine ⟨by dsimp only; rw [hdiag]; exact hevt, ?_⟩
              intro ⟨⟨t'', b''⟩, hb''t''⟩ ht''; dsimp only at ht''; rw [hteq] at ht''
              by_cases hgt'' : t < t''
              · right; exact ih (-t''.1).natAbs
                  (by have := t.2; have := t''.2; have := Subtype.mk_lt_mk.1 hgt''; omega)
                  ⟨(t'', b''), hb''t''⟩ le_rfl
              · have heq'' : t'' = t := le_antisymm (not_lt.1 hgt'') ht''
                left; intro ⟨h, _⟩; dsimp only at h; rw [heq''] at h
                exact absurd (hevt.symm.trans h) (by decide)
            · left; intro ⟨_, hd⟩; dsimp only at hd; exact hdiag (hd.trans hteq)
  ext (w : TriWorld DownChain); exact ⟨fun _ ↦ trivial, fun _ ↦ hind (-w.1.1.1).natAbs w le_rfl⟩

private lemma triChain_notMem_sumChain
    (env : Unit → Set (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).W) :
    (⟨(Sum.inlₗ 0, Sum.inlₗ 0), le_rfl⟩ : TriWorld (ℤ ⊕ₗ DownChain)) ∉
      phiPosMu.truthSet (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).toCKModel env := by
  let Y : Set (TriWorld (ℤ ⊕ₗ DownChain)) := { w | ∃ m : DownChain, w.1.1 = Sum.inrₗ m }
  have hpre : phiPos.truthSet (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).toCKModel
      (Function.update env () Y) ⊆ Y := by
    intro ⟨⟨t, b⟩, hbt⟩ ht
    rcases sumLex_cases t with ⟨n, rfl⟩ | ⟨m, rfl⟩
    · exfalso; have ht' := (mem_triChain_step isEvenTriChain2 env Y ⟨(Sum.inlₗ n, b), hbt⟩).1 ht
      let k : ℤ := if n % 2 = 0 then n else n + 1
      have hk_even : isEvenTriChain2 (Sum.inlₗ k) = true := by
        simp only [isEvenTriChain2, ofLex_toLex, decide_eq_true_eq]; dsimp [k]; split_ifs <;> omega
      have hk1_odd : isEvenTriChain2 (Sum.inlₗ (k + 1)) = false := by
        simp only [isEvenTriChain2, ofLex_toLex, decide_eq_false_iff_not]
        dsimp [k]; split_ifs <;> omega
      rcases ht' ⟨(Sum.inlₗ k, Sum.inlₗ k), le_rfl⟩
          (Sum.Lex.inl_le_inl_iff.2 (by dsimp [k]; split_ifs <;> omega)) with hp0 | ⟨_, hbox⟩
      · exact hp0 ⟨hk_even, rfl⟩
      · rcases hbox ⟨(Sum.inlₗ (k + 1), Sum.inlₗ (k + 1)), le_rfl⟩
          (Sum.Lex.inl_le_inl_iff.2 (by omega)) with hp2 | ⟨m, hm⟩
        · exact hp2 ⟨hk1_odd, rfl⟩
        · cases congrArg ofLex hm
    · exact ⟨m, rfl⟩
  intro hmem; obtain ⟨m, hm⟩ := Formula.truthSet_mu_le
    (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).toCKModel env hpre hmem
  cases congrArg ofLex hm

private lemma isEvenDown_flip (x : ℤ) (hx : x ≤ 0) :
    isEvenDown ⟨x - 1, by omega⟩ ≠ isEvenDown ⟨x, hx⟩ := by
  simp only [isEvenDown, ne_eq, decide_eq_decide]; omega

private lemma exists_lt_isEvenDown (ub : ℤ) (hub : ub ≤ 0) (b : Bool) :
    ∃ x : DownChain, x.1 < ub ∧ isEvenDown x = b := by
  by_cases h1 : isEvenDown ⟨ub - 1, by omega⟩ = b
  · exact ⟨⟨ub - 1, by omega⟩, by dsimp; omega, h1⟩
  · refine ⟨⟨ub - 2, by omega⟩, by dsimp; omega, ?_⟩; have := isEvenDown_flip (ub - 1) (by omega)
    cases b <;> cases h : isEvenDown ⟨ub - 1, by omega⟩ <;> simp_all [isEvenDown] <;> omega

private lemma exists_between_isEvenDown (lo hi : ℤ) (hlo : lo + 2 < hi) (hhi : hi ≤ 0)
    (b : Bool) : ∃ x : DownChain, lo < x.1 ∧ x.1 < hi ∧ isEvenDown x = b := by
  by_cases h1 : isEvenDown ⟨hi - 1, by omega⟩ = b
  · exact ⟨⟨hi - 1, by omega⟩, by dsimp; omega, by dsimp; omega, h1⟩
  · refine ⟨⟨hi - 2, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
    have := isEvenDown_flip (hi - 1) (by omega)
    cases b <;> cases h : isEvenDown ⟨hi - 1, by omega⟩ <;> simp_all [isEvenDown] <;> omega

private lemma exists_lt_isEven_inl (ub : ℤ) (b : Bool) :
    ∃ x : ℤ, x < ub ∧ decide (x % 2 = 0) = b := by
  by_cases h1 : decide ((ub - 1) % 2 = 0) = b
  · exact ⟨ub - 1, by omega, h1⟩
  · refine ⟨ub - 2, by omega, ?_⟩
    cases b <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_not] at h1 ⊢ <;> omega

private lemma exists_gt_isEven_inl (lo : ℤ) (b : Bool) :
    ∃ x : ℤ, lo < x ∧ decide (x % 2 = 0) = b := by
  by_cases h1 : decide ((lo + 1) % 2 = 0) = b
  · exact ⟨lo + 1, by omega, h1⟩
  · refine ⟨lo + 2, by omega, ?_⟩
    cases b <;> simp only [decide_eq_false_iff_not, decide_eq_true_eq, not_not] at h1 ⊢ <;> omega

private def coordMatch2 (M : ℕ) (x₁ : DownChain) (x₂ : ℤ ⊕ₗ DownChain) : Prop :=
  (-(M : ℤ) ≤ x₁.1 ∧ x₂ = Sum.inrₗ x₁) ∨
  (x₁.1 < -(M : ℤ) ∧ x₂ < Sum.inrₗ ⟨-(M : ℤ), by omega⟩ ∧ isEvenDown x₁ = isEvenTriChain2 x₂)

private lemma coordMatch2_isEven {M : ℕ} {x₁ : DownChain} {x₂ : ℤ ⊕ₗ DownChain}
    (h : coordMatch2 M x₁ x₂) : isEvenDown x₁ = isEvenTriChain2 x₂ := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, hev⟩ <;> [rfl; exact hev]

private lemma coordMatch2_anti {M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) {x₁ : DownChain}
    {x₂ : ℤ ⊕ₗ DownChain} (h : coordMatch2 M₂ x₁ x₂) : coordMatch2 M₁ x₁ x₂ := by
  rcases h with ⟨hge, rfl⟩ | ⟨hlt1, hlt2, hev⟩
  · by_cases hge' : -(M₁ : ℤ) ≤ x₁.1
    · exact Or.inl ⟨hge', rfl⟩
    · exact Or.inr ⟨by omega, Sum.Lex.inr_lt_inr_iff.2 (Subtype.mk_lt_mk.2 (by omega)), rfl⟩
  · exact Or.inr ⟨by omega, lt_of_lt_of_le hlt2
      (Sum.Lex.inr_le_inr_iff.2 (Subtype.mk_le_mk.2 (by omega))), hev⟩

private def triMatch (K : ℕ) (w₁ : TriWorld DownChain) (w₂ : TriWorld (ℤ ⊕ₗ DownChain)) : Prop :=
  coordMatch2 (2 * K) w₁.1.1 w₂.1.1 ∧ coordMatch2 (2 * K) w₁.1.2 w₂.1.2 ∧
    (w₁.1.2 = w₁.1.1 ↔ w₂.1.2 = w₂.1.1)

private lemma triMatch_down {K : ℕ} {w₁ : TriWorld DownChain} {w₂ : TriWorld (ℤ ⊕ₗ DownChain)}
    (h : triMatch (K + 1) w₁ w₂) : triMatch K w₁ w₂ :=
  ⟨coordMatch2_anti (by omega) h.1, coordMatch2_anti (by omega) h.2.1, h.2.2⟩

private lemma triMatch_rel1 {K : ℕ} {w₁ u₁ : TriWorld DownChain} {w₂ : TriWorld (ℤ ⊕ₗ DownChain)}
    (hR : triMatch K w₁ w₂) (hrel : w₁.1.1 = u₁.1.1) :
    ∃ u₂ : TriWorld (ℤ ⊕ₗ DownChain), w₂.1.1 = u₂.1.1 ∧ triMatch K u₁ u₂ := by
  rcases w₁ with ⟨⟨⟨tw₁, htw₁⟩, _⟩, _⟩; rcases u₁ with ⟨⟨⟨tu₁, htu₁⟩, ⟨bu₁, hbu₁⟩⟩, hub₁⟩
  dsimp only at hrel; have htw_eq : tw₁ = tu₁ := congrArg Subtype.val hrel; subst htw_eq
  dsimp only [triMatch, coordMatch2] at hR
  by_cases hdiag : (⟨bu₁, hbu₁⟩ : DownChain) = ⟨tw₁, htw₁⟩
  · exact ⟨⟨(w₂.1.1, w₂.1.1), le_rfl⟩, rfl, hR.1,
      by change coordMatch2 (2 * K) ⟨bu₁, hbu₁⟩ w₂.1.1; rw [hdiag]; exact hR.1, by simp [hdiag]⟩
  · have hle_b1 : bu₁ ≤ tw₁ := Subtype.mk_le_mk.1 hub₁
    by_cases htail : -(2 * K : ℤ) ≤ bu₁
    · have hw2_eq : w₂.1.1 = Sum.inrₗ ⟨tw₁, htw₁⟩ := by
        rcases hR.1 with ⟨_, hw2⟩ | ⟨_, _⟩ <;> [exact hw2; (exfalso; dsimp at *; omega)]
      have hb2_le : Sum.inrₗ ⟨bu₁, hbu₁⟩ ≤ w₂.1.1 := by
        rw [hw2_eq]; exact Sum.Lex.inr_le_inr_iff.2 hub₁
      have hb2_ne : Sum.inrₗ ⟨bu₁, hbu₁⟩ ≠ w₂.1.1 := by
        rw [hw2_eq]; intro heq; exact hdiag (Sum.inr_injective (congrArg ofLex heq))
      exact ⟨⟨(w₂.1.1, Sum.inrₗ ⟨bu₁, hbu₁⟩), hb2_le⟩, rfl,
        hR.1, Or.inl ⟨htail, rfl⟩, ⟨fun h ↦ absurd h hdiag, fun h ↦ absurd h hb2_ne⟩⟩
    · have hb2_ex : ∃ b₂ < w₂.1.1, b₂ < Sum.inrₗ ⟨-(2 * K : ℤ), by omega⟩ ∧
          isEvenTriChain2 b₂ = isEvenDown ⟨bu₁, hbu₁⟩ := by
        rcases sumLex_cases w₂.1.1 with ⟨n, hn⟩ | ⟨_, hm⟩
        · obtain ⟨b, hb_lt, hb_ev⟩ := exists_lt_isEven_inl n (isEvenDown ⟨bu₁, hbu₁⟩)
          exact ⟨Sum.inlₗ b, by rw [hn]; exact Sum.Lex.inl_lt_inl_iff.2 hb_lt,
            Sum.Lex.inl_lt_inr _ _, hb_ev⟩
        · obtain ⟨b, _, hb_ev⟩ := exists_lt_isEven_inl 0 (isEvenDown ⟨bu₁, hbu₁⟩)
          exact ⟨Sum.inlₗ b, by rw [hm]; exact Sum.Lex.inl_lt_inr _ _,
            Sum.Lex.inl_lt_inr _ _, hb_ev⟩
      obtain ⟨b₂, hb2_lt, hb2_deep, hb2_ev⟩ := hb2_ex
      exact ⟨⟨(w₂.1.1, b₂), le_of_lt hb2_lt⟩, rfl, hR.1,
        Or.inr ⟨by dsimp; omega, hb2_deep, hb2_ev.symm⟩,
        ⟨fun h ↦ absurd h hdiag, fun h ↦ absurd h (ne_of_lt hb2_lt)⟩⟩

private lemma triMatch_rel2 {K : ℕ} {w₁ : TriWorld DownChain} {w₂ u₂ : TriWorld (ℤ ⊕ₗ DownChain)}
    (hR : triMatch K w₁ w₂) (hrel : w₂.1.1 = u₂.1.1) :
    ∃ u₁ : TriWorld DownChain, w₁.1.1 = u₁.1.1 ∧ triMatch K u₁ u₂ := by
  by_cases hdiag : u₂.1.2 = u₂.1.1
  · exact ⟨⟨(w₁.1.1, w₁.1.1), le_rfl⟩, rfl, by simpa [hrel] using hR.1,
      by simpa [hrel, hdiag] using hR.1, by simp [hdiag]⟩
  · have hlt_b2 : u₂.1.2 < u₂.1.1 := lt_of_le_of_ne u₂.2 hdiag
    by_cases htail : Sum.inrₗ ⟨-(2 * K : ℤ), by omega⟩ ≤ u₂.1.2
    · rcases sumLex_cases u₂.1.2 with ⟨n, hn⟩ | ⟨b₁, hu2b⟩
      · exfalso; rw [hn] at htail; exact Sum.Lex.not_inr_le_inl htail
      · rw [hu2b, Sum.Lex.inr_le_inr_iff, Subtype.mk_le_mk] at htail
        have hw2_tail : Sum.inrₗ ⟨-(2 * K : ℤ), by omega⟩ < w₂.1.1 := by
          rw [hu2b] at hlt_b2
          exact lt_of_le_of_lt (Sum.Lex.inr_le_inr_iff.2 (Subtype.mk_le_mk.2 htail)) (hrel ▸ hlt_b2)
        have hw2_eq : w₂.1.1 = Sum.inrₗ w₁.1.1 := by
          rcases hR.1 with ⟨_, hw2⟩ | ⟨_, hw2lt, _⟩
          · exact hw2
          · exact absurd hw2lt (not_lt.2 (le_of_lt hw2_tail))
        have hb1_lt : b₁ < w₁.1.1 := by
          rw [← hrel, hw2_eq, hu2b, Sum.Lex.inr_lt_inr_iff] at hlt_b2; exact hlt_b2
        exact ⟨⟨(w₁.1.1, b₁), le_of_lt hb1_lt⟩, rfl, by simpa [hrel] using hR.1,
          Or.inl ⟨htail, hu2b⟩, ⟨fun h ↦ absurd h (ne_of_lt hb1_lt), fun h ↦ absurd h hdiag⟩⟩
    · have hu2_lt : u₂.1.2 < Sum.inrₗ ⟨-(2 * K : ℤ), by omega⟩ := lt_of_not_ge htail
      let ub : ℤ := min w₁.1.1.1 (-(2 * K : ℤ))
      obtain ⟨b₁, hb1_lt, hb1_ev⟩ :=
        exists_lt_isEvenDown ub (by dsimp [ub]; omega) (isEvenTriChain2 u₂.1.2)
      have hb1_lt_w1 : b₁ < w₁.1.1 := Subtype.mk_lt_mk.2 (lt_of_lt_of_le hb1_lt (min_le_left _ _))
      exact ⟨⟨(w₁.1.1, b₁), le_of_lt hb1_lt_w1⟩, rfl, by simpa [hrel] using hR.1,
        Or.inr ⟨lt_of_lt_of_le hb1_lt (min_le_right _ _), hu2_lt, hb1_ev⟩,
        ⟨fun h ↦ absurd h (ne_of_lt hb1_lt_w1), fun h ↦ absurd h hdiag⟩⟩

private lemma triMatch_le1 {K : ℕ} {w₁ v₁ : TriWorld DownChain}
    {w₂ : TriWorld (ℤ ⊕ₗ DownChain)} (hR : triMatch (K + 1) w₁ w₂)
    (hle : (triChainIS5Model DownChain isEvenDown).le w₁ v₁) :
    ∃ v₂ : TriWorld (ℤ ⊕ₗ DownChain),
      (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).le w₂ v₂ ∧ triMatch K v₁ v₂ := by
  rcases w₁ with ⟨⟨⟨t₁, ht₁⟩, b₁⟩, hbt₁⟩; rcases v₁ with ⟨⟨⟨t₁', ht₁'⟩, b₁'⟩, hbt₁'⟩
  dsimp only [triMatch, coordMatch2] at hR; rw [triChain_le_iff] at hle; dsimp only at hle
  rcases hle with ⟨rfl, ht1⟩
  by_cases heq_t : t₁ = t₁'
  · subst heq_t; exact ⟨w₂, ⟨rfl, le_rfl⟩, triMatch_down hR⟩
  · have hlt_t1 : (⟨t₁, ht₁⟩ : DownChain) < ⟨t₁', ht₁'⟩ :=
      lt_of_le_of_ne ht1 (fun h ↦ heq_t (congrArg Subtype.val h))
    have hdiag1 : b₁ ≠ ⟨t₁', ht₁'⟩ := ne_of_lt (lt_of_le_of_lt hbt₁ hlt_t1)
    by_cases htail : -(2 * K : ℤ) ≤ t₁'
    · have ht2_gt : w₂.1.1 < Sum.inrₗ ⟨t₁', ht₁'⟩ := by
        rcases hR.1 with ⟨_, hw2⟩ | ⟨_, hw2lt, _⟩
        · rw [hw2]; exact Sum.Lex.inr_lt_inr_iff.2 hlt_t1
        · exact lt_of_lt_of_le hw2lt
            (Sum.Lex.inr_le_inr_iff.2 (Subtype.mk_le_mk.2 (by dsimp; omega)))
      have hb2_ne : w₂.1.2 ≠ Sum.inrₗ ⟨t₁', ht₁'⟩ := ne_of_lt (lt_of_le_of_lt w₂.2 ht2_gt)
      exact ⟨⟨(Sum.inrₗ ⟨t₁', ht₁'⟩, w₂.1.2), le_of_lt (lt_of_le_of_lt w₂.2 ht2_gt)⟩,
        ⟨rfl, le_of_lt ht2_gt⟩, Or.inl ⟨htail, rfl⟩, coordMatch2_anti (by omega) hR.2.1,
        ⟨fun h ↦ absurd h hdiag1, fun h ↦ absurd h hb2_ne⟩⟩
    · have ht2_ex : ∃ t₂, w₂.1.1 < t₂ ∧ t₂ < Sum.inrₗ ⟨-(2 * K : ℤ), by omega⟩ ∧
          isEvenTriChain2 t₂ = isEvenDown ⟨t₁', ht₁'⟩ := by
        rcases hR.1 with ⟨_, hw2_eq⟩ | ⟨_, hw2_lt, _⟩
        · exact ⟨Sum.inrₗ ⟨t₁', ht₁'⟩, by rw [hw2_eq]; exact Sum.Lex.inr_lt_inr_iff.2 hlt_t1,
            Sum.Lex.inr_lt_inr_iff.2 (Subtype.mk_lt_mk.2 (by omega)), rfl⟩
        · rcases sumLex_cases w₂.1.1 with ⟨n, hn⟩ | ⟨m, hm⟩
          · obtain ⟨t₂, ht2_gt, ht2_ev⟩ := exists_gt_isEven_inl n (isEvenDown ⟨t₁', ht₁'⟩)
            exact ⟨Sum.inlₗ t₂, by rw [hn]; exact Sum.Lex.inl_lt_inl_iff.2 ht2_gt,
              Sum.Lex.inl_lt_inr _ _, ht2_ev⟩
          · rw [hm] at hw2_lt ⊢; rw [Sum.Lex.inr_lt_inr_iff, Subtype.mk_lt_mk] at hw2_lt
            obtain ⟨t₂, ht2_gt, ht2_lt, ht2_ev⟩ := exists_between_isEvenDown m.1
              (-(2 * K : ℤ)) (by dsimp at hw2_lt; omega) (by omega) (isEvenDown ⟨t₁', ht₁'⟩)
            exact ⟨Sum.inrₗ t₂, Sum.Lex.inr_lt_inr_iff.2 ht2_gt,
              Sum.Lex.inr_lt_inr_iff.2 ht2_lt, ht2_ev⟩
      obtain ⟨t₂, ht2_gt, ht2_deep, ht2_ev⟩ := ht2_ex
      have hb2_lt : w₂.1.2 < t₂ := lt_of_le_of_lt w₂.2 ht2_gt
      exact ⟨⟨(t₂, w₂.1.2), le_of_lt hb2_lt⟩, ⟨rfl, le_of_lt ht2_gt⟩,
        Or.inr ⟨by dsimp; omega, ht2_deep, ht2_ev.symm⟩, coordMatch2_anti (by omega) hR.2.1,
        ⟨fun h ↦ absurd h hdiag1, fun h ↦ absurd h (ne_of_lt hb2_lt)⟩⟩

private lemma triMatch_le2 {K : ℕ} {w₁ : TriWorld DownChain} {w₂ v₂ : TriWorld (ℤ ⊕ₗ DownChain)}
    (hR : triMatch (K + 1) w₁ w₂)
    (hle : (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).le w₂ v₂) :
    ∃ v₁ : TriWorld DownChain,
      (triChainIS5Model DownChain isEvenDown).le w₁ v₁ ∧ triMatch K v₁ v₂ := by
  rcases w₁ with ⟨⟨⟨t₁, ht₁⟩, b₁⟩, hbt₁⟩
  dsimp only [triMatch, coordMatch2] at hR; rw [triChain_le_iff] at hle; have ⟨hb2, ht2⟩ := hle
  by_cases heq_t : w₂.1.1 = v₂.1.1
  · have hv2_eq : v₂ = w₂ := Subtype.ext (Prod.ext heq_t.symm hb2.symm)
    subst hv2_eq; exact ⟨⟨(⟨t₁, ht₁⟩, b₁), hbt₁⟩, ⟨rfl, le_rfl⟩, triMatch_down hR⟩
  · have hlt_t2 : w₂.1.1 < v₂.1.1 := lt_of_le_of_ne ht2 heq_t
    have hdiag2 : v₂.1.2 ≠ v₂.1.1 := by rw [← hb2]; exact ne_of_lt (lt_of_le_of_lt w₂.2 hlt_t2)
    by_cases htail : Sum.inrₗ ⟨-(2 * K : ℤ), by omega⟩ ≤ v₂.1.1
    · rcases sumLex_cases v₂.1.1 with ⟨n, hn⟩ | ⟨t₁', hv2t⟩
      · exfalso; rw [hn] at htail; exact Sum.Lex.not_inr_le_inl htail
      · rw [hv2t, Sum.Lex.inr_le_inr_iff, Subtype.mk_le_mk] at htail
        have ht1_gt : (⟨t₁, ht₁⟩ : DownChain) < t₁' := by
          rcases hR.1 with ⟨_, hw2⟩ | ⟨hw1_lt, _⟩
          · rw [hw2, hv2t, Sum.Lex.inr_lt_inr_iff] at hlt_t2; exact hlt_t2
          · exact Subtype.mk_lt_mk.2 (by dsimp at hw1_lt htail ⊢; omega)
        have hb1_lt : b₁ < t₁' := lt_of_le_of_lt hbt₁ ht1_gt
        exact ⟨⟨(t₁', b₁), le_of_lt hb1_lt⟩, ⟨rfl, le_of_lt ht1_gt⟩,
          Or.inl ⟨htail, hv2t⟩, coordMatch2_anti (by omega) (hb2 ▸ hR.2.1),
          ⟨fun h ↦ absurd h (ne_of_lt hb1_lt), fun h ↦ absurd h hdiag2⟩⟩
    · have hv2_lt : v₂.1.1 < Sum.inrₗ ⟨-(2 * K : ℤ), by omega⟩ := lt_of_not_ge htail
      have ht1_ex : ∃ t₁', (⟨t₁, ht₁⟩ : DownChain) < t₁' ∧ t₁'.1 < -(2 * K : ℤ) ∧
          isEvenDown t₁' = isEvenTriChain2 v₂.1.1 := by
        rcases hR.1 with ⟨_, hw2_eq⟩ | ⟨hw1_lt, _⟩
        · rcases sumLex_cases v₂.1.1 with ⟨n, hn⟩ | ⟨t₁', hv2t⟩
          · exfalso; rw [hw2_eq, hn] at hlt_t2; exact Sum.Lex.not_inr_lt_inl hlt_t2
          · rw [hw2_eq, hv2t, Sum.Lex.inr_lt_inr_iff] at hlt_t2
            rw [hv2t, Sum.Lex.inr_lt_inr_iff, Subtype.mk_lt_mk] at hv2_lt
            exact ⟨t₁', hlt_t2, hv2_lt, by rw [hv2t]; rfl⟩
        · exact exists_between_isEvenDown t₁ (-(2 * K : ℤ))
            (by dsimp at hw1_lt; omega) (by omega) (isEvenTriChain2 v₂.1.1)
      obtain ⟨t₁', ht1_gt, ht1_deep, ht1_ev⟩ := ht1_ex
      have hb1_lt : b₁ < t₁' := lt_of_le_of_lt hbt₁ ht1_gt
      exact ⟨⟨(t₁', b₁), le_of_lt hb1_lt⟩, ⟨rfl, le_of_lt ht1_gt⟩,
        Or.inr ⟨ht1_deep, hv2_lt, ht1_ev⟩, coordMatch2_anti (by omega) (hb2 ▸ hR.2.1),
        ⟨fun h ↦ absurd h (ne_of_lt hb1_lt), fun h ↦ absurd h hdiag2⟩⟩

private lemma exists_triMatch (K : ℕ) (w₂ : TriWorld (ℤ ⊕ₗ DownChain)) :
    ∃ w₁ : TriWorld DownChain, triMatch K w₁ w₂ := by
  let M := 2 * K
  by_cases ht_tail : Sum.inrₗ ⟨-(M : ℤ), by omega⟩ ≤ w₂.1.1
  · rcases sumLex_cases w₂.1.1 with ⟨n, hn⟩ | ⟨t₁, hw2t'⟩
    · exfalso; rw [hn] at ht_tail; exact Sum.Lex.not_inr_le_inl ht_tail
    · have ht_tail0 := ht_tail; rw [hw2t', Sum.Lex.inr_le_inr_iff, Subtype.mk_le_mk] at ht_tail
      by_cases hb_tail : Sum.inrₗ ⟨-(M : ℤ), by omega⟩ ≤ w₂.1.2
      · rcases sumLex_cases w₂.1.2 with ⟨n, hn⟩ | ⟨b₁, hw2b'⟩
        · exfalso; rw [hn] at hb_tail; exact Sum.Lex.not_inr_le_inl hb_tail
        · rw [hw2b', Sum.Lex.inr_le_inr_iff, Subtype.mk_le_mk] at hb_tail
          have hb1t1 : b₁ ≤ t₁ := by
            have := w₂.2; rw [hw2t', hw2b', Sum.Lex.inr_le_inr_iff] at this; exact this
          refine ⟨⟨(t₁, b₁), hb1t1⟩, Or.inl ⟨ht_tail, hw2t'⟩, Or.inl ⟨hb_tail, hw2b'⟩, ?_⟩
          dsimp only; rw [hw2t', hw2b']
          exact ⟨fun h ↦ congrArg Sum.inrₗ h, fun h ↦ Sum.inr_injective (congrArg ofLex h)⟩
      · have hb2_lt : w₂.1.2 < Sum.inrₗ ⟨-(M : ℤ), by omega⟩ := lt_of_not_ge hb_tail
        have hdiag2 : w₂.1.2 ≠ w₂.1.1 := ne_of_lt (lt_of_lt_of_le hb2_lt ht_tail0)
        obtain ⟨b₁, hb1_lt, hb1_ev⟩ :=
          exists_lt_isEvenDown (-(M : ℤ)) (by omega) (isEvenTriChain2 w₂.1.2)
        have hb1t1 : b₁ < t₁ := Subtype.mk_lt_mk.2 (by omega)
        exact ⟨⟨(t₁, b₁), le_of_lt hb1t1⟩, Or.inl ⟨ht_tail, hw2t'⟩,
          Or.inr ⟨hb1_lt, hb2_lt, hb1_ev⟩,
          ⟨fun h ↦ absurd h (ne_of_lt hb1t1), fun h ↦ absurd h hdiag2⟩⟩
  · have ht2_lt : w₂.1.1 < Sum.inrₗ ⟨-(M : ℤ), by omega⟩ := lt_of_not_ge ht_tail
    obtain ⟨t₁, ht1_lt, ht1_ev⟩ :=
      exists_lt_isEvenDown (-(M : ℤ)) (by omega) (isEvenTriChain2 w₂.1.1)
    by_cases hdiag : w₂.1.2 = w₂.1.1
    · exact ⟨⟨(t₁, t₁), le_rfl⟩, Or.inr ⟨ht1_lt, ht2_lt, ht1_ev⟩,
        hdiag ▸ Or.inr ⟨ht1_lt, ht2_lt, ht1_ev⟩, by simp [hdiag]⟩
    · have hb2_lt : w₂.1.2 < Sum.inrₗ ⟨-(M : ℤ), by omega⟩ := lt_of_le_of_lt w₂.2 ht2_lt
      obtain ⟨b₁, hb1_lt, hb1_ev⟩ := exists_lt_isEvenDown t₁.1 t₁.2 (isEvenTriChain2 w₂.1.2)
      have hb1t1 : b₁ < t₁ := Subtype.mk_lt_mk.2 hb1_lt
      exact ⟨⟨(t₁, b₁), le_of_lt hb1t1⟩, Or.inr ⟨ht1_lt, ht2_lt, ht1_ev⟩,
        Or.inr ⟨by change b₁.1 < -(M : ℤ); omega, hb2_lt, hb1_ev⟩,
        ⟨fun h ↦ absurd h (ne_of_lt hb1t1), fun h ↦ absurd h hdiag⟩⟩

private lemma triChain_modal_univ_imp (ψ : Formula (Fin 3) Unit) (hm : ψ.IsModal) (hc : ψ.IsClosed)
    (env₁ : Unit → Set (triChainIS5Model DownChain isEvenDown).W)
    (env₂ : Unit → Set (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).W)
    (huniv : ψ.truthSet (triChainIS5Model DownChain isEvenDown).toCKModel env₁ = Set.univ) :
    ψ.truthSet (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).toCKModel env₂ = Set.univ := by
  ext (w₂ : TriWorld (ℤ ⊕ₗ DownChain)); refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨w₁, hR⟩ := exists_triMatch ψ.size w₂
  have hval : ∀ K p (w₁ : TriWorld DownChain) (w₂ : TriWorld (ℤ ⊕ₗ DownChain)),
      triMatch K w₁ w₂ → (w₁ ∈ (triChainIS5Model DownChain isEvenDown).val p ↔
        w₂ ∈ (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2).val p) := by
    intro K p w₁ w₂ hR'; fin_cases p
    · change (¬ (isEvenDown w₁.1.1 = true ∧ w₁.1.2 = w₁.1.1)) ↔
        (¬ (isEvenTriChain2 w₂.1.1 = true ∧ w₂.1.2 = w₂.1.1))
      rw [coordMatch2_isEven hR'.1, hR'.2.2]
    · change (isEvenDown w₁.1.2 = true) ↔ (isEvenTriChain2 w₂.1.2 = true)
      rw [coordMatch2_isEven hR'.2.1]
    · change (¬ (isEvenDown w₁.1.1 = false ∧ w₁.1.2 = w₁.1.1)) ↔
        (¬ (isEvenTriChain2 w₂.1.1 = false ∧ w₂.1.2 = w₂.1.1))
      rw [coordMatch2_isEven hR'.1, hR'.2.2]
  exact (truthSet_isModal_sim (triChainIS5Model DownChain isEvenDown)
    (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2) triMatch hval
    (fun _ _ _ _ hR' hle ↦ triMatch_le1 hR' hle) (fun _ _ _ _ hR' hle ↦ triMatch_le2 hR' hle)
    (fun _ _ _ _ hR' hu₁ ↦ by
      dsimp only [triChainIS5Model, Set.mem_ofPred_eq] at hu₁; exact triMatch_rel1 hR' hu₁)
    (fun _ _ _ _ hR' hu₂ ↦ by
      dsimp only [triChainIS5Model, Set.mem_ofPred_eq] at hu₂; exact triMatch_rel2 hR' hu₂)
    env₁ env₂ hm hc ψ.size w₁ w₂ le_rfl hR).1 (huniv ▸ Set.mem_univ w₁)

/-- Global validity disproof for `phiPosMu`: no closed modal formula (even using $\to$ and
$\neg$) agrees in global validity with the pure-positive fixed-point formula `phiPosMu` across
all $\mathsf{IS5}$-models. -/
theorem not_isModal_global_collapse_is5_posModal :
    ¬ ∃ ψ : Formula (Fin 3) Unit, ψ.IsModal ∧ ψ.IsClosed ∧
      ∀ (M : IS5Model.{0, 0} (Fin 3)),
        ψ.truthSet M.toCKModel (fun _ ↦ ∅) = Set.univ ↔
          phiPosMu.truthSet M.toCKModel (fun _ ↦ ∅) = Set.univ := by
  rintro ⟨ψ, hm, hc, heq⟩
  have h2 := triChain_modal_univ_imp ψ hm hc (fun _ ↦ ∅) (fun _ ↦ ∅)
    ((heq (triChainIS5Model DownChain isEvenDown)).2 (triChain_truthSet_downChain (fun _ ↦ ∅)))
  exact triChain_notMem_sumChain (fun _ ↦ ∅)
    (((heq (triChainIS5Model (ℤ ⊕ₗ DownChain) isEvenTriChain2)).1 h2) ▸ Set.mem_univ _)

/-- Pointwise disproof of modal collapse over $\mathsf{IS5}$-models for pure-positive syntax: no
closed modal formula (even using $\to$ and $\neg$) is semantically equivalent to `phiPosMu`
($\mu X.\Box(P_0 \lor (P_1 \land \Box(P_2 \lor X)))$) over all $\mathsf{IS5}$-models. -/
theorem not_isModal_collapse_is5_posModal :
    ¬ ∃ ψ : Formula (Fin 3) Unit, ψ.IsModal ∧ ψ.IsClosed ∧
      ∀ (M : IS5Model.{0, 0} (Fin 3)) (w : M.W),
        w ∈ ψ.truthSet M.toCKModel (fun _ ↦ ∅) ↔
          w ∈ phiPosMu.truthSet M.toCKModel (fun _ ↦ ∅) := by
  rintro ⟨ψ, hm, hc, hiff⟩; refine not_isModal_global_collapse_is5_posModal ⟨ψ, hm, hc, fun M ↦ ?_⟩
  simp only [Set.eq_univ_iff_forall]; exact forall_congr' (hiff M)

end Papers.arxiv_2308_16697
