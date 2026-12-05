module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Adelhütte, Frauke Liers, "Gamma
   counterparts for robust nonlinear combinatorial and discrete optimization",
   arXiv:2304.01688 (v1), https://arxiv.org/abs/2304.01688v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01688.MotivatingModels
public import Papers.arxiv_2304_01688.ObjectiveReformulation

import Mathlib.Tactic.FinCases
import TauCeti.Data.EReal.Operations

/-!
# $\Gamma$-Counterparts for Quadratic Assignment Problems

Four-index threshold reformulation `Papers.arxiv_2304_01688.qapReformTwo` and symmetry-reduction
definitions and statement discrepancy analysis for `\label{ex:QAP_genau}` in Section 4 of
`arXiv:2304.01688v1` (`Non_Linear_Objective_Functions_OR.tex`, lines 1725--1780).

## Main declarations

- `Papers.arxiv_2304_01688.qapReformTwoSubObj`,
  `Papers.arxiv_2304_01688.qapReformTwo`, `Papers.arxiv_2304_01688.qapSymmReduced`.
- `Papers.arxiv_2304_01688.gammaCounterpart_qap_eq_qapReformTwo`,
  `Papers.arxiv_2304_01688.sInf_gammaCounterpart_qap_eq_qapReformTwo`,
  `Papers.arxiv_2304_01688.card_qapSymmIdx`,
  `Papers.arxiv_2304_01688.erratum_qap_symm_card_ne`,
  `Papers.arxiv_2304_01688.erratum_qap_symm_nonzero_diag_counterexample`.

## Formalization Notes

- `\label{ex:QAP_genau}` (`Non_Linear_Objective_Functions_OR.tex`, lines 1771--1780 in
  `arXiv:2304.01688v1`): the symmetry-reduced index count is $1 + (n(n-1)/2)^2$ rather than
  $(n^4 - n^3)/2 + 1$ for every $n \ge 2$ (`erratum_qap_symm_card_ne`), and restricting to
  $k_1 < k_2 \land k_3 < k_4$ fails when both $\Delta c$ and $d$ have nonzero diagonal entries
  (`erratum_qap_symm_nonzero_diag_counterexample`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private helpers -/

section Helpers

private lemma coe_iInf_finite_ereal {κ : Type*} [Finite κ] [Nonempty κ] (g : κ → ℝ) :
    ((⨅ k : κ, g k : ℝ) : EReal) = ⨅ k : κ, (g k : EReal) := by
  let _ := Fintype.ofFinite κ
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hle : ∀ k : κ, g k₀ ≤ g k := fun k ↦ hk₀ ▸ Finset.inf'_le g (Finset.mem_univ k)
  have hleast : IsLeast (Set.range g) (g k₀) := ⟨⟨k₀, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  rw [show (⨅ k : κ, g k) = sInf (Set.range g) from rfl, hleast.csInf_eq]
  exact le_antisymm (le_iInf fun k ↦ EReal.coe_le_coe_iff.mpr (hle k)) (iInf_le _ k₀)

private lemma coe_sInf_eq_biInf_ereal {α : Type*} {X : Set α} (hX : X.Nonempty)
    {f : α → ℝ} (hbdd : BddBelow (f '' X)) :
    ((sInf (f '' X) : ℝ) : EReal) = ⨅ x ∈ X, (f x : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨M, hM⟩ := hbdd
  have hne_top : (⨅ x ∈ X, (f x : EReal)) ≠ ⊤ :=
    (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top (f x₀))).ne
  have hne_bot : (⨅ x ∈ X, (f x : EReal)) ≠ ⊥ := fun hbot ↦ EReal.coe_ne_bot M (le_bot_iff.mp
    (hbot ▸ le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hM ⟨x, hx, rfl⟩)))
  have hreal := EReal.coe_toReal hne_top hne_bot
  refine le_antisymm
    (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le ⟨M, hM⟩ ⟨x, hx, rfl⟩)) ?_
  rw [← hreal, EReal.coe_le_coe_iff]
  refine le_csInf (Set.Nonempty.image f ⟨x₀, hx₀⟩) ?_
  rintro _ ⟨x, hx, rfl⟩; rw [← EReal.coe_le_coe_iff, hreal]; exact iInf₂_le x hx

private lemma finite_matrix_of_forall_isBinary {I J : Type*} [Finite I] [Finite J]
    {X : Set (Matrix I J ℝ)} (hX : ∀ x ∈ X, ∀ i j, Optimization.IsBinary (x i j)) :
    X.Finite := by
  have h01 : ({(0 : ℝ), 1} : Set ℝ).Finite := (Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)
  have hfun : {y : I × J → ℝ | ∀ p, Optimization.IsBinary (y p)}.Finite :=
    (Set.Finite.pi fun _ : I × J ↦ h01).subset fun y hy p _ ↦ by
      rcases (Optimization.isBinary_iff (y p)).mp (hy p) with h0 | h1 <;>
        [exact Or.inl h0; exact Or.inr h1]
  have hinj : Function.Injective (fun (x : Matrix I J ℝ) (p : I × J) ↦ x p.1 p.2) :=
    fun _ _ hxy ↦ Matrix.ext fun i j ↦ congrFun hxy (i, j)
  exact (hfun.preimage hinj.injOn).subset fun x hx p ↦ hX x hx p.1 p.2

private lemma isBinary_mul {a b : ℝ} (ha : Optimization.IsBinary a)
    (hb : Optimization.IsBinary b) : Optimization.IsBinary (a * b) := by
  rcases (Optimization.isBinary_iff a).mp ha with rfl | rfl
  · simp
  · simpa using hb

private lemma discreteBudgetMax_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Γ : ℕ) (w : β → ℝ) :
    Optimization.discreteBudgetMax Γ (fun a ↦ w (e a)) = Optimization.discreteBudgetMax Γ w := by
  classical
  refine le_antisymm
    (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ by
      simpa using Optimization.sum_le_discreteBudgetMax (Γ := Γ) (w := w)
        ((Finset.card_map _).symm ▸ hS : (S.map e.toEmbedding).card ≤ Γ))
    (Optimization.discreteBudgetMax_le_iff.mpr fun T hT ↦ ?_)
  have hsum : ∑ a ∈ T.map e.symm.toEmbedding, w (e a) = ∑ b ∈ T, w b := by
    rw [Finset.sum_map]; simp
  rw [← hsum]; exact Optimization.sum_le_discreteBudgetMax ((Finset.card_map _).symm ▸ hT)

private lemma discreteBudgetMax_prod_eq_of_supp {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : ι × κ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hsupp : ∀ i p₁ p₂, w (i, p₁) ≠ 0 → w (i, p₂) ≠ 0 → p₁ = p₂) (Γ : ℕ) :
    Optimization.discreteBudgetMax Γ (fun i : ι ↦ ∑ j : κ, w (i, j)) =
      Optimization.discreteBudgetMax Γ w := by
  classical
  refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_)
    (Optimization.discreteBudgetMax_le_iff.mpr fun T hT ↦ ?_)
  · let T : Finset (ι × κ) := Finset.univ.filter fun p : ι × κ ↦ p.1 ∈ S ∧ w p ≠ 0
    have hT_card : T.card ≤ Γ := by
      refine (Finset.card_le_card_of_injOn Prod.fst
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) ?_).trans hS
      rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hfst; dsimp at hfst; subst hfst
      exact Prod.ext rfl (hsupp i₁ j₁ j₂ (Finset.mem_filter.mp hp₁).2.2
        (Finset.mem_filter.mp hp₂).2.2)
    have hsum_eq : (∑ i ∈ S, ∑ j : κ, w (i, j)) = ∑ p ∈ T, w p := by
      have hS_filter : S = Finset.univ.filter (· ∈ S) := by ext i; simp
      calc (∑ i ∈ S, ∑ j : κ, w (i, j))
          = ∑ i : ι, if i ∈ S then ∑ j : κ, w (i, j) else 0 := by
              nth_rw 1 [hS_filter]; rw [Finset.sum_filter]
        _ = ∑ i : ι, ∑ j : κ, if i ∈ S then w (i, j) else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        _ = ∑ i : ι, ∑ j : κ, if i ∈ S ∧ w (i, j) ≠ 0 then w (i, j) else 0 :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                by_cases h0 : w (i, j) = 0 <;> simp [h0]
        _ = ∑ p : ι × κ, if p.1 ∈ S ∧ w p ≠ 0 then w p else 0 := by rw [Fintype.sum_prod_type]
        _ = ∑ p ∈ T, w p := by rw [← Finset.sum_filter]
    rw [hsum_eq]; exact Optimization.sum_le_discreteBudgetMax hT_card
  · let S : Finset ι := T.image Prod.fst
    have hsub : T ⊆ S ×ˢ (Finset.univ : Finset κ) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
    calc ∑ p ∈ T, w p
        ≤ ∑ p ∈ S ×ˢ (Finset.univ : Finset κ), w p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hw p
      _ = ∑ i ∈ S, ∑ j : κ, w (i, j) := Finset.sum_product S Finset.univ w
      _ ≤ Optimization.discreteBudgetMax Γ (fun i : ι ↦ ∑ j : κ, w (i, j)) :=
            Optimization.sum_le_discreteBudgetMax (Finset.card_image_le.trans hT)

private lemma discreteBudgetMax_one_eq_max {ι : Type*} [Fintype ι] {w : ι → ℝ} {i₀ : ι}
    (hmax : ∀ i : ι, w i ≤ w i₀) (hnonneg : 0 ≤ w i₀) :
    Optimization.discreteBudgetMax 1 w = w i₀ := by
  refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_)
    (by simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := w) (S := {i₀}) (by simp))
  rw [Finset.card_le_one] at hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using hnonneg
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ hS b hb a ha⟩,
      Finset.sum_singleton]; exact hmax a

private lemma permAssignMatrix_ne_zero_iff {n : Type*} [DecidableEq n]
    (σ : Equiv.Perm n) (i j : n) : permAssignMatrix σ i j ≠ 0 ↔ σ i = j := by
  rw [permAssignMatrix_apply]; split_ifs with h <;> simp [h]

end Helpers

/-! ### Section 2: Quadratic assignment under flow interval uncertainty -/

section QAPReformulations

/-- Inner subproblem objective $F_{k_1, k_2, k_3, k_4}(x)$ for `\label{Prob:QAP_Reform_Two}`. -/
def qapReformTwoSubObj {n : Type*} [Fintype n] (cBar Δc d : Matrix n n ℝ)
    (k : Option (n × n × n × n)) (x : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
    (cBar i j * d r s +
      max 0 (Δc i j * d r s - Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2))) *
      x i r * x j s

lemma qapReformTwoSubObj_def {n : Type*} [Fintype n] (cBar Δc d : Matrix n n ℝ)
    (k : Option (n × n × n × n)) :
    qapReformTwoSubObj cBar Δc d k = fun x ↦
      ∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
        (cBar i j * d r s +
          max 0 (Δc i j * d r s - Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2))) *
          x i r * x j s := rfl

@[simp, grind =]
lemma qapReformTwoSubObj_apply {n : Type*} [Fintype n] (cBar Δc d : Matrix n n ℝ)
    (k : Option (n × n × n × n)) (x : Matrix n n ℝ) :
    qapReformTwoSubObj cBar Δc d k x =
      ∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
        (cBar i j * d r s +
          max 0 (Δc i j * d r s - Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2))) *
          x i r * x j s := rfl

/-- Full threshold reformulation `\label{Prob:QAP_Reform_Two}` over `Option (n × n × n × n)`. -/
noncomputable def qapReformTwo {n : Type*} [Fintype n] (cBar Δc d : Matrix n n ℝ) (Γ : ℕ) :
    EReal :=
  ⨅ k : Option (n × n × n × n),
    ((Γ : EReal) * ((Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) : ℝ) : EReal) +
      ⨅ x ∈ {x : Matrix n n ℝ | IsPermAssignMatrix x},
        ((qapReformTwoSubObj cBar Δc d k x : ℝ) : EReal))

lemma qapReformTwo_def {n : Type*} [Fintype n] (cBar Δc d : Matrix n n ℝ) :
    qapReformTwo cBar Δc d = fun (Γ : ℕ) ↦
      ⨅ k : Option (n × n × n × n),
        ((Γ : EReal) *
          ((Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) : ℝ) : EReal) +
          ⨅ x ∈ {x : Matrix n n ℝ | IsPermAssignMatrix x},
            ((qapReformTwoSubObj cBar Δc d k x : ℝ) : EReal)) := rfl

@[grind =]
lemma qapReformTwo_apply {n : Type*} [Fintype n] (cBar Δc d : Matrix n n ℝ) (Γ : ℕ) :
    qapReformTwo cBar Δc d Γ =
      ⨅ k : Option (n × n × n × n),
        ((Γ : EReal) *
          ((Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) : ℝ) : EReal) +
          ⨅ x ∈ {x : Matrix n n ℝ | IsPermAssignMatrix x},
            ((qapReformTwoSubObj cBar Δc d k x : ℝ) : EReal)) := rfl

/-- Symmetry-reduced QAP threshold counterpart over
`Option {k : Fin n × Fin n × Fin n × Fin n // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2}`. -/
noncomputable def qapSymmReduced {n : ℕ} (cBar Δc d : Matrix (Fin n) (Fin n) ℝ) (Γ : ℕ) :
    EReal :=
  ⨅ k : Option {k : Fin n × Fin n × Fin n × Fin n // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2},
    ((Γ : EReal) *
      ((Option.elim k 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) : ℝ) : EReal) +
      ⨅ x ∈ {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x},
        ((qapReformTwoSubObj cBar Δc d (Option.map Subtype.val k) x : ℝ) : EReal))

lemma qapSymmReduced_def {n : ℕ} (cBar Δc d : Matrix (Fin n) (Fin n) ℝ) :
    qapSymmReduced cBar Δc d = fun (Γ : ℕ) ↦
      ⨅ k : Option {k : Fin n × Fin n × Fin n × Fin n // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2},
        ((Γ : EReal) *
          ((Option.elim k 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) : ℝ) : EReal) +
          ⨅ x ∈ {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x},
            ((qapReformTwoSubObj cBar Δc d (Option.map Subtype.val k) x : ℝ) : EReal)) := rfl

@[grind =]
lemma qapSymmReduced_apply {n : ℕ} (cBar Δc d : Matrix (Fin n) (Fin n) ℝ) (Γ : ℕ) :
    qapSymmReduced cBar Δc d Γ =
      ⨅ k : Option {k : Fin n × Fin n × Fin n × Fin n // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2},
        ((Γ : EReal) *
          ((Option.elim k 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) : ℝ) : EReal) +
          ⨅ x ∈ {x : Matrix (Fin n) (Fin n) ℝ | IsPermAssignMatrix x},
            ((qapReformTwoSubObj cBar Δc d (Option.map Subtype.val k) x : ℝ) : EReal)) := rfl

lemma discreteBudgetMax_qap_eq_four {n : Type*} [Fintype n]
    {Δc d : Matrix n n ℝ} (hΔc : ∀ i j, 0 ≤ Δc i j) (hd : ∀ r s, 0 ≤ d r s)
    {x : Matrix n n ℝ} (hx : IsPermAssignMatrix x) (Γ : ℕ) :
    Optimization.discreteBudgetMax Γ
      (fun p : n × n ↦ ∑ r : n, ∑ s : n, Δc p.1 p.2 * d r s * x p.1 r * x p.2 s) =
      Optimization.discreteBudgetMax Γ
        (fun t : n × n × n × n ↦
          (Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) * (x t.1 t.2.2.1 * x t.2.1 t.2.2.2)) := by
  classical
  obtain ⟨σ, rfl⟩ := isPermAssignMatrix_iff_exists_permAssignMatrix.mp hx
  let w : (n × n) × (n × n) → ℝ := fun pq ↦
    Δc pq.1.1 pq.1.2 * d pq.2.1 pq.2.2 *
      (permAssignMatrix σ pq.1.1 pq.2.1 * permAssignMatrix σ pq.1.2 pq.2.2)
  have hw_nonneg : ∀ pq : (n × n) × (n × n), 0 ≤ w pq := fun ⟨⟨i, j⟩, ⟨r, s⟩⟩ ↦
    mul_nonneg (mul_nonneg (hΔc i j) (hd r s))
      (mul_nonneg ((isPermAssignMatrix_permAssignMatrix σ).nonneg i r)
        ((isPermAssignMatrix_permAssignMatrix σ).nonneg j s))
  have hsupp : ∀ (p : n × n) (q₁ q₂ : n × n),
      w (p, q₁) ≠ 0 → w (p, q₂) ≠ 0 → q₁ = q₂ := fun ⟨i, j⟩ ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ h1 h2 ↦ by
    have hne1 : permAssignMatrix σ i r₁ ≠ 0 ∧ permAssignMatrix σ j s₁ ≠ 0 :=
      ⟨fun h0 ↦ h1 (mul_eq_zero_of_right _ (mul_eq_zero_of_left h0 _)),
       fun h0 ↦ h1 (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h0))⟩
    have hne2 : permAssignMatrix σ i r₂ ≠ 0 ∧ permAssignMatrix σ j s₂ ≠ 0 :=
      ⟨fun h0 ↦ h2 (mul_eq_zero_of_right _ (mul_eq_zero_of_left h0 _)),
       fun h0 ↦ h2 (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ h0))⟩
    rw [permAssignMatrix_ne_zero_iff, permAssignMatrix_ne_zero_iff] at hne1 hne2
    exact Prod.ext (hne1.1.symm.trans hne2.1) (hne1.2.symm.trans hne2.2)
  have hfun : (fun p : n × n ↦ ∑ r : n, ∑ s : n,
      Δc p.1 p.2 * d r s * permAssignMatrix σ p.1 r * permAssignMatrix σ p.2 s) =
      fun p : n × n ↦ ∑ q : n × n, w (p, q) := by
    ext p; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by dsimp [w]; ring
  rw [hfun, discreteBudgetMax_prod_eq_of_supp hw_nonneg hsupp Γ]
  let e : (n × n × n × n) ≃ ((n × n) × (n × n)) :=
    { toFun := fun t ↦ ((t.1, t.2.1), (t.2.2.1, t.2.2.2))
      invFun := fun pq ↦ (pq.1.1, pq.1.2, pq.2.1, pq.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (discreteBudgetMax_comp_equiv e Γ w).symm

private lemma qapReformTwo_eq_discreteBudgetMax_inf {n : Type*} [Fintype n]
    (cBar : Matrix n n ℝ) {Δc d : Matrix n n ℝ} (hΔc : ∀ i j, 0 ≤ Δc i j)
    (hd : ∀ r s, 0 ≤ d r s) (Γ : ℕ) :
    ⨅ x ∈ {x : Matrix n n ℝ | IsPermAssignMatrix x},
      (((∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n, cBar i j * d r s * x i r * x j s) +
        Optimization.discreteBudgetMax Γ
          (fun p : n × n ↦ ∑ r : n, ∑ s : n, Δc p.1 p.2 * d r s * x p.1 r * x p.2 s) : ℝ) :
        EReal) =
      qapReformTwo cBar Δc d Γ := by
  let X : Set (Matrix n n ℝ) := {x : Matrix n n ℝ | IsPermAssignMatrix x}
  let f₀ : Matrix n n ℝ → ℝ := fun x ↦
    ∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n, cBar i j * d r s * x i r * x j s
  let w : n × n × n × n → ℝ := fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2
  let l : Matrix n n ℝ → n × n × n × n → ℝ := fun x t ↦ x t.1 t.2.2.1 * x t.2.1 t.2.2.2
  have hw : ∀ t, 0 ≤ w t := fun t ↦ mul_nonneg (hΔc t.1 t.2.1) (hd t.2.2.1 t.2.2.2)
  have hl : ∀ x ∈ X, ∀ t, Optimization.IsBinary (l x t) := fun x hx t ↦ by
    rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff] at hx
    exact isBinary_mul (hx.1 t.1 t.2.2.1) (hx.1 t.2.1 t.2.2.2)
  have hrew : (⨅ x ∈ X, (((∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n,
      cBar i j * d r s * x i r * x j s) +
      Optimization.discreteBudgetMax Γ (fun p : n × n ↦ ∑ r : n, ∑ s : n,
        Δc p.1 p.2 * d r s * x p.1 r * x p.2 s) : ℝ) : EReal)) =
      ⨅ x ∈ X, ((f₀ x + Optimization.discreteBudgetMax Γ (fun t ↦ w t * l x t) : ℝ) : EReal) :=
    iInf_congr fun x ↦ iInf_congr fun hx ↦ congrArg Real.toEReal
      (congrArg (f₀ x + ·) (discreteBudgetMax_qap_eq_four hΔc hd hx Γ))
  rw [hrew, Optimization.iInf_add_discreteBudgetMax_eq_iInf X f₀ hw l hl Γ, qapReformTwo_apply]
  refine iInf_congr fun k ↦ congrArg (_ + ·)
    (iInf_congr fun x ↦ iInf_congr fun _ ↦ congrArg Real.toEReal ?_)
  rw [qapReformTwoSubObj_apply]; simp only [Fintype.sum_prod_type]
  dsimp [f₀, w, l]; simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- **QAP four-index threshold reformulation `\label{Prob:QAP_Reform_Two}`**. -/
theorem gammaCounterpart_qap_eq_qapReformTwo {n : Type*} [Fintype n] (cBar : Matrix n n ℝ)
    {Δc d : Matrix n n ℝ} (hΔc : ∀ i j, 0 ≤ Δc i j) (hd : ∀ r s, 0 ≤ d r s) (Γ : ℕ) :
    gammaCounterpart {x : Matrix n n ℝ | IsPermAssignMatrix x}
      (fun (p : n × n) (x : Matrix n n ℝ) u ↦ u * ∑ r : n, ∑ s : n, d r s * x p.1 r * x p.2 s)
      (fun (p : n × n) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
      (fun (p : n × n) ↦ cBar p.1 p.2) Γ =
      qapReformTwo cBar Δc d Γ :=
  (gammaCounterpart_qap_interval_eq cBar hΔc hd Γ).trans
    (qapReformTwo_eq_discreteBudgetMax_inf cBar hΔc hd Γ)

/-- Real-valued `sInf` version of `gammaCounterpart_qap_eq_qapReformTwo`. -/
theorem sInf_gammaCounterpart_qap_eq_qapReformTwo {n : Type*} [Fintype n] (cBar : Matrix n n ℝ)
    {Δc d : Matrix n n ℝ} (hΔc : ∀ i j, 0 ≤ Δc i j) (hd : ∀ r s, 0 ≤ d r s) (Γ : ℕ) :
    sInf ((fun x : Matrix n n ℝ ↦
      (∑ i : n, ∑ j : n, ∑ r : n, ∑ s : n, cBar i j * d r s * x i r * x j s) +
        Optimization.discreteBudgetMax Γ
          (fun p : n × n ↦ ∑ r : n, ∑ s : n, Δc p.1 p.2 * d r s * x p.1 r * x p.2 s)) ''
        {x : Matrix n n ℝ | IsPermAssignMatrix x}) =
      ⨅ k : Option (n × n × n × n),
        ((Γ : ℝ) * Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) +
          sInf ((fun x : Matrix n n ℝ ↦ qapReformTwoSubObj cBar Δc d k x) ''
            {x : Matrix n n ℝ | IsPermAssignMatrix x})) := by
  classical
  let X : Set (Matrix n n ℝ) := {x : Matrix n n ℝ | IsPermAssignMatrix x}
  have hXne : X.Nonempty :=
    ⟨permAssignMatrix (1 : Equiv.Perm n), isPermAssignMatrix_permAssignMatrix 1⟩
  have hfin : X.Finite := finite_matrix_of_forall_isBinary fun x hx i j ↦ by
    rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff] at hx; exact hx.1 i j
  have hE := qapReformTwo_eq_discreteBudgetMax_inf cBar hΔc hd Γ
  rw [← coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow, qapReformTwo_apply] at hE
  have hR : (⨅ k : Option (n × n × n × n),
      ((Γ : EReal) * ((Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) : ℝ) : EReal) +
        ⨅ x ∈ X, ((qapReformTwoSubObj cBar Δc d k x : ℝ) : EReal))) =
      ((⨅ k : Option (n × n × n × n),
        ((Γ : ℝ) * Option.elim k 0 (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) +
          sInf ((fun x : Matrix n n ℝ ↦ qapReformTwoSubObj cBar Δc d k x) '' X)) : ℝ) : EReal) := by
    rw [coe_iInf_finite_ereal]
    exact iInf_congr fun k ↦ by
      rw [← coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow, ← EReal.coe_natCast,
        ← EReal.coe_mul, ← EReal.coe_add]
  rw [hR, EReal.coe_eq_coe_iff] at hE
  exact hE

/-- Exact cardinality of
`{k : Fin n × Fin n × Fin n × Fin n // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2}`. -/
theorem card_qapSymmIdx (n : ℕ) :
    Fintype.card {k : Fin n × Fin n × Fin n × Fin n // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2} =
      (n * (n - 1) / 2) ^ 2 := by
  let P := {p : Fin n × Fin n // p.1 < p.2}
  have eProd : {k : Fin n × Fin n × Fin n × Fin n // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2} ≃ P × P :=
    { toFun := fun k ↦ (⟨(k.1.1, k.1.2.1), k.2.1⟩, ⟨(k.1.2.2.1, k.1.2.2.2), k.2.2⟩)
      invFun := fun pq ↦ ⟨(pq.1.1.1, pq.1.1.2, pq.2.1.1, pq.2.1.2), pq.1.2, pq.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have eSig : P ≃ Σ j : Fin n, Fin j.val :=
    { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
      invFun := fun s ↦ ⟨(⟨s.2.val, s.2.isLt.trans s.1.isLt⟩, s.1), s.2.isLt⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext (Fin.ext rfl) rfl)
      right_inv := fun _ ↦ Sigma.ext rfl (heq_of_eq (Fin.ext rfl)) }
  have hP : Fintype.card P = n * (n - 1) / 2 := by
    rw [Fintype.card_congr eSig, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), Finset.sum_range_id]
  rw [Fintype.card_congr eProd, Fintype.card_prod, hP, sq]

/-- **Cardinality discrepancy in `\label{ex:QAP_genau}` (line 1775)**: for every `n ≥ 2`,
`1 + (n * (n - 1) / 2) ^ 2 ≠ (n ^ 4 - n ^ 3) / 2 + 1`. -/
theorem erratum_qap_symm_card_ne {n : ℕ} (hn : 2 ≤ n) :
    1 + (n * (n - 1) / 2) ^ 2 ≠ (n ^ 4 - n ^ 3) / 2 + 1 := by
  have heven1 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  have hdiv1 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' heven1
  have hle4 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hle1 : 1 ≤ n := by omega
  have heven2 : 2 ∣ n ^ 4 - n ^ 3 := by
    obtain ⟨k, hk⟩ := Nat.even_mul_pred_self n
    zify [hle4]
    have hcast : (n : ℤ) * ((n : ℤ) - 1) = (k : ℤ) + (k : ℤ) := by
      have hNat : ((n * (n - 1) : ℕ) : ℤ) = (k : ℤ) + (k : ℤ) := by exact_mod_cast hk
      rwa [show ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) by zify [hle1]] at hNat
    refine ⟨(n : ℤ) ^ 2 * k, ?_⟩
    calc (n : ℤ) ^ 4 - (n : ℤ) ^ 3 = (n : ℤ) ^ 2 * ((n : ℤ) * ((n : ℤ) - 1)) := by ring
      _ = 2 * ((n : ℤ) ^ 2 * k) := by rw [hcast]; ring
  have hdiv2 : 2 * ((n ^ 4 - n ^ 3) / 2) = n ^ 4 - n ^ 3 := Nat.mul_div_cancel' heven2
  intro heq
  have hlt : 4 * (n * (n - 1) / 2) ^ 2 < 4 * ((n ^ 4 - n ^ 3) / 2) := by
    have h4a : 4 * (n * (n - 1) / 2) ^ 2 = (n * (n - 1)) ^ 2 := by
      calc 4 * (n * (n - 1) / 2) ^ 2 = (2 * (n * (n - 1) / 2)) ^ 2 := by ring
        _ = (n * (n - 1)) ^ 2 := by rw [hdiv1]
    have h4b : 4 * ((n ^ 4 - n ^ 3) / 2) = 2 * (n ^ 4 - n ^ 3) := by omega
    rw [h4a, h4b]; zify [hle4, hle1]
    have hn2 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℤ) - 1), mul_nonneg (by positivity : (0 : ℤ) ≤ n ^ 2)
      (by nlinarith : (0 : ℤ) ≤ (n : ℤ) ^ 2 - 1)]
  omega

/-- **Nonzero-diagonal counterexample for QAP symmetry reduction**: at
`n = 2`, `Γ = 1`, `cBar = 0`, `Δc = 1`, `d = 1`, true `gammaCounterpart = 1` whereas
`qapSymmReduced = 2 ≠ 1` (and index count is `2 ≠ 5`). -/
theorem erratum_qap_symm_nonzero_diag_counterexample :
    let cBar : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Δc : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Matrix (Fin 2) (Fin 2) ℝ := 1
    Δcᵀ = Δc ∧ dᵀ = d ∧ (∀ i j, 0 ≤ Δc i j) ∧ (∀ r s, 0 ≤ d r s) ∧
      gammaCounterpart {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x}
        (fun (p : Fin 2 × Fin 2) (x : Matrix (Fin 2) (Fin 2) ℝ) u ↦
          u * ∑ r : Fin 2, ∑ s : Fin 2, d r s * x p.1 r * x p.2 s)
        (fun (p : Fin 2 × Fin 2) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
        (fun (p : Fin 2 × Fin 2) ↦ cBar p.1 p.2) 1 = 1 ∧
      qapSymmReduced cBar Δc d 1 = 2 ∧
      (1 + Fintype.card {k : Fin 2 × Fin 2 × Fin 2 × Fin 2 // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2} =
        2 ∧ (2 ^ 4 - 2 ^ 3) / 2 + 1 = 5) ∧
      qapSymmReduced cBar Δc d 1 ≠
        gammaCounterpart {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x}
          (fun (p : Fin 2 × Fin 2) (x : Matrix (Fin 2) (Fin 2) ℝ) u ↦
            u * ∑ r : Fin 2, ∑ s : Fin 2, d r s * x p.1 r * x p.2 s)
          (fun (p : Fin 2 × Fin 2) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
          (fun (p : Fin 2 × Fin 2) ↦ cBar p.1 p.2) 1 := by
  intro cBar Δc d
  have hΔc : ∀ i j : Fin 2, 0 ≤ Δc i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Δc]
  have hd : ∀ r s : Fin 2, 0 ≤ d r s := fun r s ↦ by fin_cases r <;> fin_cases s <;> simp [d]
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hσ2_cases : ∀ σ : Equiv.Perm (Fin 2),
      (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := fun σ ↦ by
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    rcases hfin2 (σ 0) with h0 | h0 <;> rcases hfin2 (σ 1) with h1 | h1 <;> simp_all
  have hperm_val : ∀ x ∈ {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x},
      (∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2, cBar i j * d r s * x i r * x j s) =
        0 ∧ Optimization.discreteBudgetMax 1 (fun p : Fin 2 × Fin 2 ↦
          ∑ r : Fin 2, ∑ s : Fin 2, Δc p.1 p.2 * d r s * x p.1 r * x p.2 s) = 1 := by
    intro x hx
    rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff_exists_permAssignMatrix] at hx
    obtain ⟨σ, rfl⟩ := hx
    refine ⟨by simp [cBar], ?_⟩
    have hpt : ∀ p : Fin 2 × Fin 2,
        (∑ r : Fin 2, ∑ s : Fin 2, Δc p.1 p.2 * d r s * permAssignMatrix σ p.1 r *
          permAssignMatrix σ p.2 s) = if p.1 = p.2 then 1 else 0 := fun ⟨i, j⟩ ↦ by
      rcases hσ2_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> fin_cases i <;> fin_cases j <;>
        simp [permAssignMatrix_apply, h0, h1, Δc, d, Matrix.one_apply]
    simp_rw [hpt]
    have h00 : (if ((0 : Fin 2), (0 : Fin 2)).1 = ((0 : Fin 2), (0 : Fin 2)).2
        then (1 : ℝ) else 0) = 1 := by simp
    exact (discreteBudgetMax_one_eq_max
      (w := fun p : Fin 2 × Fin 2 ↦ if p.1 = p.2 then (1 : ℝ) else 0)
      (i₀ := ((0 : Fin 2), (0 : Fin 2)))
      (fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> norm_num)
      (by norm_num)).trans h00
  have h1 : (1 : EReal) = ((1 : ℝ) : EReal) := rfl
  have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  have hgamma : gammaCounterpart {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x}
      (fun (p : Fin 2 × Fin 2) (x : Matrix (Fin 2) (Fin 2) ℝ) u ↦
        u * ∑ r : Fin 2, ∑ s : Fin 2, d r s * x p.1 r * x p.2 s)
      (fun (p : Fin 2 × Fin 2) ↦ Set.Icc (cBar p.1 p.2) (cBar p.1 p.2 + Δc p.1 p.2))
      (fun (p : Fin 2 × Fin 2) ↦ cBar p.1 p.2) 1 = 1 := by
    rw [gammaCounterpart_qap_interval_eq cBar hΔc hd 1]
    refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ ?_)
    · have hx0 := isPermAssignMatrix_permAssignMatrix (1 : Equiv.Perm (Fin 2))
      obtain ⟨hnom, hdev⟩ := hperm_val _ hx0
      exact (iInf₂_le _ hx0).trans (by rw [hnom, hdev, zero_add]; rfl)
    · obtain ⟨hnom, hdev⟩ := hperm_val x hx; rw [hnom, hdev, zero_add]; rfl
  have hsymm : qapSymmReduced cBar Δc d 1 = 2 := by
    rw [qapSymmReduced_apply]
    have hx_two : ∀ x ∈ {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x},
        qapReformTwoSubObj cBar Δc d none x = 2 := by
      intro x hx
      rw [Set.mem_ofPred_eq, isPermAssignMatrix_iff_exists_permAssignMatrix] at hx
      obtain ⟨σ, rfl⟩ := hx; rw [qapReformTwoSubObj_apply]
      have hsub : (∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
          (cBar i j * d r s + max 0 (Δc i j * d r s - Option.elim none 0
            (fun t : Fin 2 × Fin 2 × Fin 2 × Fin 2 ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2))) *
            permAssignMatrix σ i r * permAssignMatrix σ j s) =
          ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
            Δc i j * d r s * permAssignMatrix σ i r * permAssignMatrix σ j s :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by
            simp [cBar, max_eq_right (mul_nonneg (hΔc i j) (hd r s))]
      rw [hsub, sum_koopmansBeckmann_permAssignMatrix_eq Δc d σ,
        QuadraticAssignment.koopmansBeckmannCost_eq_sum]
      rcases hσ2_cases σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [Δc, d, h0, h1] <;> norm_num
    refine le_antisymm ?_ (le_iInf fun k ↦ ?_)
    · have hx0 := isPermAssignMatrix_permAssignMatrix (1 : Equiv.Perm (Fin 2))
      have hx0_le : (⨅ x ∈ {x : Matrix (Fin 2) (Fin 2) ℝ | IsPermAssignMatrix x},
          ((qapReformTwoSubObj cBar Δc d (Option.map Subtype.val
            (none : Option {k : Fin 2 × Fin 2 × Fin 2 × Fin 2 // k.1 < k.2.1 ∧ k.2.2.1 < k.2.2.2}))
            x : ℝ) : EReal)) ≤ 2 := by
        refine (iInf₂_le _ hx0).trans ?_
        change ((qapReformTwoSubObj cBar Δc d none (permAssignMatrix 1) : ℝ) : EReal) ≤ 2
        rw [hx_two _ hx0]; rfl
      exact (iInf_le _ none).trans ((add_le_add_right hx0_le _).trans (by simp [h2]))
    · have helim : Option.elim k 0 (fun t ↦ Δc t.1.1 t.1.2.1 * d t.1.2.2.1 t.1.2.2.2) = 0 := by
        cases k with | none => rfl | some t => simp [Δc, t.2.1.ne]
      have helim' : Option.elim (Option.map Subtype.val k) 0
          (fun t ↦ Δc t.1 t.2.1 * d t.2.2.1 t.2.2.2) = 0 := by
        cases k with | none => rfl | some t => simp [Δc, t.2.1.ne]
      rw [helim, EReal.coe_zero, mul_zero, zero_add]
      refine le_iInf₂ fun x hx ↦ ?_
      have hsub_eq : qapReformTwoSubObj cBar Δc d (Option.map Subtype.val k) x =
          qapReformTwoSubObj cBar Δc d none x := by
        rw [qapReformTwoSubObj_apply, qapReformTwoSubObj_apply]; simp_rw [helim', Option.elim_none]
      rw [hsub_eq, hx_two x hx]; rfl
  refine ⟨Matrix.transpose_one, Matrix.transpose_one, hΔc, hd, hgamma, hsymm, ?_, ?_⟩
  · rw [card_qapSymmIdx 2]; decide
  · rw [hsymm, hgamma, h2, h1, EReal.coe_ne_coe_iff]; norm_num

end QAPReformulations

end Papers.arxiv_2304_01688
