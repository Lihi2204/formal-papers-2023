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
import Papers.arxiv_2304_01688.AssignmentOracle
import TauCeti.Data.EReal.Operations

/-!
# $\Gamma$-Counterparts for Generalized Single-Machine Scheduling Assignment

Formalization of the single-machine scheduling assignment $\Gamma$-counterpart reformulations from
Section 4 of
`arXiv:2304.01688v1` (`Non_Linear_Objective_Functions_OR.tex`, lines 1692--1721).

## Main declarations

- `Papers.arxiv_2304_01688.schedulingGeneralCounterpart`,
  `Papers.arxiv_2304_01688.schedulingGeneralCompiledCounterpart`,
  `Papers.arxiv_2304_01688.schedulingGeneralDivFreeCounterpart`,
  `Papers.arxiv_2304_01688.schedulingGeneralRepairedCounterpart`.
- `Papers.arxiv_2304_01688.schedulingGeneralCounterpart_eq_divFree`,
  `Papers.arxiv_2304_01688.sInf_schedulingGeneral_eq_divFree`,
  `Papers.arxiv_2304_01688.schedulingGeneralCounterpart_eq_repaired`,
  `Papers.arxiv_2304_01688.sInf_schedulingGeneral_eq_repaired`,
  `Papers.arxiv_2304_01688.erratum_schedulingGeneral_swap_counterexample`.

## Formalization Notes

- `\label{Ex:SchedulingGeneral}` (`Non_Linear_Objective_Functions_OR.tex`, line 1703 in
  `arXiv:2304.01688v1`): the compiled counterpart prints $\Gamma q_k \Delta u_l$ with swapped
  indices relative to $\Gamma \Delta u_k q_l$ (`erratum_schedulingGeneral_swap_counterexample`).
  Both the division-free reformulation under $0 \le q_j$
  (`schedulingGeneralCounterpart_eq_divFree`) and the positive-divisor reformulation under
  $0 < q_j$ (`schedulingGeneralCounterpart_eq_repaired`) are exact for $0 \le \Delta u_i$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private helpers -/

section Helpers

private lemma coe_min_ereal (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (EReal.coe_le_coe_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (EReal.coe_le_coe_iff.mpr h)]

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

private lemma coe_add_biInf_ereal {α : Type*} (c : ℝ) (X : Set α) (f : α → EReal) :
    (c : EReal) + ⨅ x ∈ X, f x = ⨅ x ∈ X, ((c : EReal) + f x) := by
  have h1 : ∀ g : α → EReal, (c : EReal) + ⨅ x, g x = ⨅ x, ((c : EReal) + g x) := fun g ↦ by
    simpa [sub_eq_add_neg, EReal.coe_neg, add_comm] using (EReal.iInf_sub_coe g (-c)).symm
  have h2 : ∀ (P : Prop) (g : P → EReal), (c : EReal) + ⨅ h, g h = ⨅ h, ((c : EReal) + g h) :=
    fun P g ↦ by
      simpa [sub_eq_add_neg, EReal.coe_neg, add_comm] using (EReal.iInf_sub_coe g (-c)).symm
  rw [h1]; exact iInf_congr fun x ↦ h2 (x ∈ X) _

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

end Helpers

/-! ### Section 1: Single-machine scheduling assignment counterpart -/

section SchedulingGeneral

/-- $\Gamma$-counterpart of `\label{Prob:NomScheduling}`. -/
noncomputable def schedulingGeneralCounterpart {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) (Γ : ℕ) : EReal :=
  gammaCounterpart X (fun i (x : Matrix I J ℝ) u ↦ u * ∑ j : J, q j * x i j)
    (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ

lemma schedulingGeneralCounterpart_def {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) :
    schedulingGeneralCounterpart X uBar Δu q = fun (Γ : ℕ) ↦
      gammaCounterpart X (fun i (x : Matrix I J ℝ) u ↦ u * ∑ j : J, q j * x i j)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ := rfl

@[grind =]
lemma schedulingGeneralCounterpart_apply {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) (Γ : ℕ) :
    schedulingGeneralCounterpart X uBar Δu q Γ =
      gammaCounterpart X (fun i (x : Matrix I J ℝ) u ↦ u * ∑ j : J, q j * x i j)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ := rfl

/-- Compiled reformulation from `\label{Ex:SchedulingGeneral}` (line 1703), with swapped
$\Gamma q_k \Delta u_l$ and division $\Delta u_k q_l / q_j$. -/
noncomputable def schedulingGeneralCompiledCounterpart {ι : Type*} [Fintype ι]
    (X : Set (Matrix ι ι ℝ)) (uBar Δu q : ι → ℝ) (Γ : ℕ) : EReal :=
  min
    (⨅ p : ι × ι, ((Γ : EReal) * ((q p.1 * Δu p.2 : ℝ) : EReal) +
      ⨅ x ∈ X, ((∑ i : ι, ∑ j : ι,
        (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j : ℝ) : EReal)))
    (⨅ x ∈ X, ((∑ i : ι, ∑ j : ι, (uBar i + Δu i) * q j * x i j : ℝ) : EReal))

lemma schedulingGeneralCompiledCounterpart_def {ι : Type*} [Fintype ι]
    (X : Set (Matrix ι ι ℝ)) (uBar Δu q : ι → ℝ) :
    schedulingGeneralCompiledCounterpart X uBar Δu q = fun (Γ : ℕ) ↦
      min
        (⨅ p : ι × ι, ((Γ : EReal) * ((q p.1 * Δu p.2 : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : ι, ∑ j : ι,
            (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j : ℝ) : EReal)))
        (⨅ x ∈ X, ((∑ i : ι, ∑ j : ι, (uBar i + Δu i) * q j * x i j : ℝ) : EReal)) := rfl

@[grind =]
lemma schedulingGeneralCompiledCounterpart_apply {ι : Type*} [Fintype ι]
    (X : Set (Matrix ι ι ℝ)) (uBar Δu q : ι → ℝ) (Γ : ℕ) :
    schedulingGeneralCompiledCounterpart X uBar Δu q Γ =
      min
        (⨅ p : ι × ι, ((Γ : EReal) * ((q p.1 * Δu p.2 : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : ι, ∑ j : ι,
            (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j : ℝ) : EReal)))
        (⨅ x ∈ X, ((∑ i : ι, ∑ j : ι, (uBar i + Δu i) * q j * x i j : ℝ) : EReal)) := rfl

/-- Repaired division-free counterpart over `Option (I × J)` for `\label{Ex:SchedulingGeneral}`. -/
noncomputable def schedulingGeneralDivFreeCounterpart {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) (Γ : ℕ) : EReal :=
  ⨅ p : Option (I × J),
    ((Γ : EReal) * ((Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2) : ℝ) : EReal) +
      ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
        (uBar i * q j + max 0 (Δu i * q j - Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2))) *
          x i j : ℝ) : EReal))

lemma schedulingGeneralDivFreeCounterpart_def {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) :
    schedulingGeneralDivFreeCounterpart X uBar Δu q = fun (Γ : ℕ) ↦
      ⨅ p : Option (I × J),
        ((Γ : EReal) * ((Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2) : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
            (uBar i * q j + max 0 (Δu i * q j - Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2))) *
              x i j : ℝ) : EReal)) := rfl

@[grind =]
lemma schedulingGeneralDivFreeCounterpart_apply {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) (Γ : ℕ) :
    schedulingGeneralDivFreeCounterpart X uBar Δu q Γ =
      ⨅ p : Option (I × J),
        ((Γ : EReal) * ((Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2) : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
            (uBar i * q j + max 0 (Δu i * q j - Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2))) *
              x i j : ℝ) : EReal)) := rfl

/-- Repaired positive-divisor counterpart for `\label{Ex:SchedulingGeneral}`. -/
noncomputable def schedulingGeneralRepairedCounterpart {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) (Γ : ℕ) : EReal :=
  min
    (⨅ p : I × J, ((Γ : EReal) * ((Δu p.1 * q p.2 : ℝ) : EReal) +
      ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
        (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j : ℝ) : EReal)))
    (⨅ x ∈ X, ((∑ i : I, ∑ j : J, (uBar i + Δu i) * q j * x i j : ℝ) : EReal))

lemma schedulingGeneralRepairedCounterpart_def {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) :
    schedulingGeneralRepairedCounterpart X uBar Δu q = fun (Γ : ℕ) ↦
      min
        (⨅ p : I × J, ((Γ : EReal) * ((Δu p.1 * q p.2 : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
            (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j : ℝ) : EReal)))
        (⨅ x ∈ X, ((∑ i : I, ∑ j : J, (uBar i + Δu i) * q j * x i j : ℝ) : EReal)) := rfl

@[grind =]
lemma schedulingGeneralRepairedCounterpart_apply {I J : Type*} [Fintype I] [Fintype J]
    (X : Set (Matrix I J ℝ)) (uBar Δu : I → ℝ) (q : J → ℝ) (Γ : ℕ) :
    schedulingGeneralRepairedCounterpart X uBar Δu q Γ =
      min
        (⨅ p : I × J, ((Γ : EReal) * ((Δu p.1 * q p.2 : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
            (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j : ℝ) : EReal)))
        (⨅ x ∈ X, ((∑ i : I, ∑ j : J, (uBar i + Δu i) * q j * x i j : ℝ) : EReal)) := rfl

/-- **Repaired division-free equivalence for `\label{Ex:SchedulingGeneral}`**. -/
theorem schedulingGeneralCounterpart_eq_divFree {I J : Type*} [Fintype I] [Fintype J]
    {X : Set (Matrix I J ℝ)}
    (hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : J, x i j = 1)
    (uBar : I → ℝ) {Δu : I → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {q : J → ℝ} (hq : ∀ j, 0 ≤ q j) (Γ : ℕ) :
    schedulingGeneralCounterpart X uBar Δu q Γ =
      schedulingGeneralDivFreeCounterpart X uBar Δu q Γ := by
  classical
  let B : Matrix I (I × J) ℝ := blockRowDiagMatrix (fun _ ↦ q)
  have hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0 :=
    fun i r s hir ↦ blockRowDiagMatrix_eq_zero_of_ne (fun _ ↦ q) s hir
  have hB_diag : ∀ i j, B i (i, j) = q j := fun i j ↦ blockRowDiagMatrix_diag (fun _ ↦ q) i j
  have hmul : ∀ (x : Matrix I J ℝ) (i : I),
      (B *ᵥ fun p : I × J ↦ x p.1 p.2) i = ∑ j : J, q j * x i j := fun x i ↦ by
    change (∑ p : I × J, B i p * x p.1 p.2) = ∑ j : J, q j * x i j
    rw [Fintype.sum_prod_type]
    have hrow : (∑ r : I, ∑ s : J, B i (r, s) * x r s) =
        ∑ r : I, if r = i then ∑ s : J, q s * x i s else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by
        by_cases hri : r = i
        · subst hri; simp only [↓reduceIte]
          exact Finset.sum_congr rfl fun s _ ↦ by rw [hB_diag r s]
        · simp only [hri, ↓reduceIte]
          exact Finset.sum_eq_zero fun s _ ↦ by rw [hB_off i r s (Ne.symm hri), zero_mul]
    rw [hrow, Finset.sum_ite_eq']; simp
  have hassign := gammaCounterpart_assignmentMatrix_eq_threshold hX hB_off
    (fun i j ↦ (hB_diag i j).symm ▸ hq j) uBar hΔu Γ
  rw [schedulingGeneralCounterpart_apply]
  have hcongr_lhs : gammaCounterpart X (fun i (x : Matrix I J ℝ) u ↦ u * ∑ j : J, q j * x i j)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      gammaCounterpart X (fun i (x : Matrix I J ℝ) u ↦ u * (B *ᵥ fun p : I × J ↦ x p.1 p.2) i)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ :=
    congrArg (fun fn ↦ gammaCounterpart X fn _ _ _) (by ext i x u; rw [hmul x i])
  rw [hcongr_lhs, hassign, schedulingGeneralDivFreeCounterpart_apply]
  refine iInf_congr fun k ↦ ?_
  have helim : Option.elim k 0 (fun p : I × J ↦ Δu p.1 * B p.1 p) =
      Option.elim k 0 (fun p : I × J ↦ Δu p.1 * q p.2) := by
    cases k with | none => rfl | some p => exact congrArg (Δu p.1 * ·) (hB_diag p.1 p.2)
  rw [helim]
  refine congrArg (_ + ·) (iInf_congr fun x ↦ iInf_congr fun _ ↦ congrArg Real.toEReal ?_)
  have hnom : (∑ i : I, uBar i * (B *ᵥ fun p : I × J ↦ x p.1 p.2) i) =
      ∑ i : I, ∑ j : J, uBar i * q j * x i j := Finset.sum_congr rfl fun i _ ↦ by
    rw [hmul x i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hnom, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only; rw [hB_diag i j]; ring

private lemma schedulingGeneral_gamma_eq_biInf_discreteBudgetMax {I J : Type*} [Fintype I]
    [Fintype J] {X : Set (Matrix I J ℝ)}
    (hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : J, x i j = 1)
    (uBar : I → ℝ) {Δu : I → ℝ} (hΔu : ∀ i, 0 ≤ Δu i) {q : J → ℝ} (hq : ∀ j, 0 ≤ q j) (Γ : ℕ) :
    schedulingGeneralCounterpart X uBar Δu q Γ =
      ⨅ x ∈ X, (((∑ i : I, uBar i * ∑ j : J, q j * x i j) +
        Optimization.discreteBudgetMax Γ (fun i : I ↦ Δu i * ∑ j : J, q j * x i j) : ℝ) :
        EReal) := by
  rw [schedulingGeneralCounterpart_apply]
  let B : I → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.mul ℝ ℝ
  let l : I → Matrix I J ℝ → ℝ := fun i x ↦ ∑ j : J, q j * x i j
  have hl_nonneg : ∀ x ∈ X, ∀ i : I, 0 ≤ l i x := fun x hx i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq j) ((hX x hx).1 i j).nonneg
  have hatt : ∀ x ∈ X, ∀ i : I,
      IsGreatest ((fun u : ℝ ↦ B i u (l i x)) '' Set.Icc (uBar i) (uBar i + Δu i))
        (B i (uBar i + Δu i) (l i x)) := fun x hx i ↦
    ⟨⟨uBar i + Δu i, ⟨le_add_of_nonneg_right (hΔu i), le_rfl⟩, rfl⟩,
      fun _ ⟨_, hu, hEq⟩ ↦ hEq ▸ mul_le_mul_of_nonneg_right hu.2 (hl_nonneg x hx i)⟩
  have hlin := gammaCounterpart_linear_attained_eq B l
    (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar hatt Γ
  dsimp only [B, l, LinearMap.mul_apply'] at hlin
  simp_rw [add_sub_cancel_left] at hlin
  exact hlin

/-- Real-valued `sInf` equivalence for `schedulingGeneralDivFreeCounterpart`. -/
theorem sInf_schedulingGeneral_eq_divFree {I J : Type*} [Fintype I] [Fintype J]
    {X : Set (Matrix I J ℝ)} (hXne : X.Nonempty)
    (hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : J, x i j = 1)
    (uBar : I → ℝ) {Δu : I → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {q : J → ℝ} (hq : ∀ j, 0 ≤ q j) (Γ : ℕ) :
    sInf ((fun x : Matrix I J ℝ ↦
      (∑ i : I, uBar i * ∑ j : J, q j * x i j) +
        Optimization.discreteBudgetMax Γ (fun i : I ↦ Δu i * ∑ j : J, q j * x i j)) '' X) =
      ⨅ p : Option (I × J),
        ((Γ : ℝ) * Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2) +
          sInf ((fun x : Matrix I J ℝ ↦ ∑ i : I, ∑ j : J,
            (uBar i * q j + max 0 (Δu i * q j - Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2))) *
              x i j) '' X)) := by
  have hfin : X.Finite := finite_matrix_of_forall_isBinary fun x hx i j ↦ (hX x hx).1 i j
  have hE := (schedulingGeneral_gamma_eq_biInf_discreteBudgetMax hX uBar hΔu hq Γ).symm.trans
    (schedulingGeneralCounterpart_eq_divFree hX uBar hΔu hq Γ)
  rw [← coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow,
    schedulingGeneralDivFreeCounterpart_apply] at hE
  have hR : (⨅ p : Option (I × J),
      ((Γ : EReal) * ((Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2) : ℝ) : EReal) +
        ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
          (uBar i * q j + max 0 (Δu i * q j - Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2))) *
            x i j : ℝ) : EReal))) =
      ((⨅ p : Option (I × J),
        ((Γ : ℝ) * Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2) +
          sInf ((fun x : Matrix I J ℝ ↦ ∑ i : I, ∑ j : J,
            (uBar i * q j + max 0 (Δu i * q j - Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2))) *
              x i j) '' X)) : ℝ) : EReal) := by
    rw [coe_iInf_finite_ereal]
    exact iInf_congr fun p ↦ by
      rw [← coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow, ← EReal.coe_natCast,
        ← EReal.coe_mul, ← EReal.coe_add]
  rw [hR, EReal.coe_eq_coe_iff] at hE
  exact hE

/-- **Repaired positive-divisor equivalence for `\label{Ex:SchedulingGeneral}`**. -/
theorem schedulingGeneralCounterpart_eq_repaired {I J : Type*} [Fintype I] [Fintype J]
    {X : Set (Matrix I J ℝ)}
    (hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : J, x i j = 1)
    (uBar : I → ℝ) {Δu : I → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {q : J → ℝ} (hq : ∀ j, 0 < q j) (Γ : ℕ) :
    schedulingGeneralCounterpart X uBar Δu q Γ =
      schedulingGeneralRepairedCounterpart X uBar Δu q Γ := by
  rw [schedulingGeneralCounterpart_eq_divFree hX uBar hΔu (fun j ↦ (hq j).le) Γ,
    schedulingGeneralDivFreeCounterpart_apply, schedulingGeneralRepairedCounterpart_apply]
  have hsplit : (⨅ p : Option (I × J),
      ((Γ : EReal) * ((Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2) : ℝ) : EReal) +
        ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
          (uBar i * q j + max 0 (Δu i * q j - Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2))) *
            x i j : ℝ) : EReal))) =
      min
        (⨅ p : I × J, ((Γ : EReal) * ((Δu p.1 * q p.2 : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
            (uBar i * q j + max 0 (Δu i * q j - Δu p.1 * q p.2)) * x i j : ℝ) : EReal)))
        (⨅ x ∈ X, ((∑ i : I, ∑ j : J,
          (uBar i * q j + max 0 (Δu i * q j - 0)) * x i j : ℝ) : EReal)) := by
    refine le_antisymm (le_min (le_iInf fun p ↦ iInf_le _ (some p)) ?_) (le_iInf fun p ↦ ?_)
    · simpa using iInf_le (fun p : Option (I × J) ↦
        (Γ : EReal) * ((Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2) : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
            (uBar i * q j + max 0 (Δu i * q j - Option.elim p 0 (fun kl ↦ Δu kl.1 * q kl.2))) *
              x i j : ℝ) : EReal)) none
    · cases p with
      | none => exact (min_le_right _ _).trans (by simp)
      | some kl => exact (min_le_left _ _).trans (iInf_le _ kl)
  rw [hsplit]
  refine congrArg₂ min ?_ ?_
  · refine iInf_congr fun p ↦ congrArg (_ + ·)
      (iInf_congr fun x ↦ iInf_congr fun _ ↦ congrArg Real.toEReal ?_)
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hqj : q j ≠ 0 := (hq j).ne'
    have hfactor : Δu i * q j - Δu p.1 * q p.2 = (Δu i - Δu p.1 * q p.2 / q j) * q j := by
      field_simp [hqj]
    rw [hfactor, ← zero_mul (q j), ← max_mul_of_nonneg _ _ (hq j).le, zero_mul]
    ring
  · refine iInf_congr fun x ↦ iInf_congr fun _ ↦ congrArg Real.toEReal ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_zero, max_eq_right (mul_nonneg (hΔu i) (hq j).le)]; ring

/-- Real-valued `sInf` equivalence for `schedulingGeneralRepairedCounterpart`. -/
theorem sInf_schedulingGeneral_eq_repaired {I J : Type*} [Fintype I] [Fintype J]
    {X : Set (Matrix I J ℝ)} (hXne : X.Nonempty)
    (hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : J, x i j = 1)
    (uBar : I → ℝ) {Δu : I → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {q : J → ℝ} (hq : ∀ j, 0 < q j) (Γ : ℕ) :
    sInf ((fun x : Matrix I J ℝ ↦
      (∑ i : I, uBar i * ∑ j : J, q j * x i j) +
        Optimization.discreteBudgetMax Γ (fun i : I ↦ Δu i * ∑ j : J, q j * x i j)) '' X) =
      min
        (⨅ p : I × J, ((Γ : ℝ) * (Δu p.1 * q p.2) +
          sInf ((fun x : Matrix I J ℝ ↦ ∑ i : I, ∑ j : J,
            (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j) '' X)))
        (sInf ((fun x : Matrix I J ℝ ↦
          ∑ i : I, ∑ j : J, (uBar i + Δu i) * q j * x i j) '' X)) := by
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI; have ⟨x₀, hx₀⟩ := hXne
    have hJ : Nonempty J := by
      by_contra hJe; rw [not_nonempty_iff] at hJe
      have h1 := (hX x₀ hx₀).2 i₀; simp at h1
    have hIJ : Nonempty (I × J) := ⟨⟨i₀, Classical.arbitrary J⟩⟩
    have hfin : X.Finite := finite_matrix_of_forall_isBinary fun x hx i j ↦ (hX x hx).1 i j
    have hE := (schedulingGeneral_gamma_eq_biInf_discreteBudgetMax hX uBar hΔu
      (fun j ↦ (hq j).le) Γ).symm.trans (schedulingGeneralCounterpart_eq_repaired hX uBar hΔu hq Γ)
    rw [← coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow,
      schedulingGeneralRepairedCounterpart_apply] at hE
    have hR : min
        (⨅ p : I × J, ((Γ : EReal) * ((Δu p.1 * q p.2 : ℝ) : EReal) +
          ⨅ x ∈ X, ((∑ i : I, ∑ j : J,
            (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j : ℝ) : EReal)))
        (⨅ x ∈ X, ((∑ i : I, ∑ j : J, (uBar i + Δu i) * q j * x i j : ℝ) : EReal)) =
        ((min
          (⨅ p : I × J, ((Γ : ℝ) * (Δu p.1 * q p.2) +
            sInf ((fun x : Matrix I J ℝ ↦ ∑ i : I, ∑ j : J,
              (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j) '' X)))
          (sInf ((fun x : Matrix I J ℝ ↦
            ∑ i : I, ∑ j : J, (uBar i + Δu i) * q j * x i j) '' X)) : ℝ) : EReal) := by
      rw [coe_min_ereal, coe_iInf_finite_ereal,
        coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow]
      refine congrArg (min · _) (iInf_congr fun p ↦ ?_)
      rw [← coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow, ← EReal.coe_natCast,
        ← EReal.coe_mul, ← EReal.coe_add]
    rw [hR, EReal.coe_eq_coe_iff] at hE
    exact hE
  · rw [not_nonempty_iff] at hI
    have hIsEmpty : IsEmpty (I × J) := ⟨fun p ↦ IsEmpty.false p.1⟩
    have ⟨x₀, hx₀⟩ := hXne
    have hdisc0 : ∀ x : Matrix I J ℝ,
        Optimization.discreteBudgetMax Γ (fun i : I ↦ Δu i * ∑ j : J, q j * x i j) = 0 :=
      fun _ ↦ le_antisymm
        (Optimization.discreteBudgetMax_le_iff.mpr fun S _ ↦ by
          simp [Finset.eq_empty_of_isEmpty S])
        (Optimization.discreteBudgetMax_nonneg Γ _)
    have himg1 : ((fun x : Matrix I J ℝ ↦
        (∑ i : I, uBar i * ∑ j : J, q j * x i j) +
          Optimization.discreteBudgetMax Γ (fun i : I ↦ Δu i * ∑ j : J, q j * x i j)) '' X) =
        {0} := by
      ext y; constructor
      · rintro ⟨x, _, rfl⟩; simp [hdisc0 x]
      · rintro rfl; exact ⟨x₀, hx₀, by simp [hdisc0 x₀]⟩
    have himg2 : ((fun x : Matrix I J ℝ ↦
        ∑ i : I, ∑ j : J, (uBar i + Δu i) * q j * x i j) '' X) = {0} := by
      ext y; constructor
      · rintro ⟨x, _, rfl⟩; simp
      · rintro rfl; exact ⟨x₀, hx₀, by simp⟩
    have hinf_empty : (⨅ p : I × J, ((Γ : ℝ) * (Δu p.1 * q p.2) +
        sInf ((fun x : Matrix I J ℝ ↦ ∑ i : I, ∑ j : J,
          (uBar i + max 0 (Δu i - Δu p.1 * q p.2 / q j)) * q j * x i j) '' X))) = 0 := by
      simp [iInf, Set.range_eq_empty]
    rw [himg1, himg2, hinf_empty, csInf_singleton, min_self]

/-- **Compiled index-swap counterexample for `\label{Ex:SchedulingGeneral}`**: on `Fin 2`, `Γ = 1`,
true `schedulingGeneralCounterpart = 6`, compiled `schedulingGeneralCompiledCounterpart = 5 < 6`. -/
theorem erratum_schedulingGeneral_swap_counterexample :
    let x₁ : Matrix (Fin 2) (Fin 2) ℝ := permAssignMatrix (1 : Equiv.Perm (Fin 2))
    let x₂ : Matrix (Fin 2) (Fin 2) ℝ := permAssignMatrix (Equiv.swap 0 1)
    let X : Set (Matrix (Fin 2) (Fin 2) ℝ) := {x₁, x₂}
    let uBar : Fin 2 → ℝ := ![1, 1]
    let Δu : Fin 2 → ℝ := ![3, 1]
    let q : Fin 2 → ℝ := ![2, 1]
    (∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : Fin 2, x i j = 1) ∧
      (∀ i, 0 ≤ Δu i) ∧ (∀ j, 0 < q j) ∧
      schedulingGeneralCounterpart X uBar Δu q 1 = 6 ∧
      schedulingGeneralDivFreeCounterpart X uBar Δu q 1 = 6 ∧
      schedulingGeneralRepairedCounterpart X uBar Δu q 1 = 6 ∧
      (((1 : ℕ) : EReal) * ((q 0 * Δu 1 : ℝ) : EReal) + ⨅ x ∈ X, ((∑ i : Fin 2, ∑ j : Fin 2,
        (uBar i + max 0 (Δu i - Δu 0 * q 1 / q j)) * q j * x i j : ℝ) : EReal)) = 5 ∧
      schedulingGeneralCompiledCounterpart X uBar Δu q 1 = 5 ∧
      schedulingGeneralCompiledCounterpart X uBar Δu q 1 <
        schedulingGeneralCounterpart X uBar Δu q 1 := by
  intro x₁ x₂ X uBar Δu q
  have hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : Fin 2, x i j = 1 := by
    rintro x (rfl | rfl)
    · have h1 := isPermAssignMatrix_permAssignMatrix (1 : Equiv.Perm (Fin 2))
      rw [isPermAssignMatrix_iff] at h1; exact ⟨h1.1, h1.2.2⟩
    · have h2 := isPermAssignMatrix_permAssignMatrix (Equiv.swap (0 : Fin 2) 1)
      rw [isPermAssignMatrix_iff] at h2; exact ⟨h2.1, h2.2.2⟩
  have hΔu : ∀ i : Fin 2, 0 ≤ Δu i := fun i ↦ by fin_cases i <;> norm_num [Δu]
  have hq : ∀ j : Fin 2, 0 < q j := fun j ↦ by fin_cases j <;> norm_num [q]
  have h5 : (5 : EReal) = ((5 : ℝ) : EReal) := rfl
  have h6 : (6 : EReal) = ((6 : ℝ) : EReal) := rfl
  have hdiv : schedulingGeneralDivFreeCounterpart X uBar Δu q 1 = 6 := by
    rw [schedulingGeneralDivFreeCounterpart_apply]
    refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
    · have hx2 : (∑ i : Fin 2, ∑ j : Fin 2,
          (uBar i * q j + max 0 (Δu i * q j - Δu 0 * q 1)) * x₂ i j) = 3 := by
        simp only [Fin.sum_univ_two, x₂, permAssignMatrix_apply]; norm_num [uBar, Δu, q]
      refine (iInf_le _ (some (0, 1))).trans (le_trans (add_le_add_right ((iInf₂_le x₂
        (Set.mem_insert_of_mem _ rfl)).trans (EReal.coe_le_coe_iff.mpr hx2.le)) _) ?_)
      rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_add, h6, EReal.coe_le_coe_iff]
      norm_num [Δu, q]
    · have hx_ge : ∀ c : ℝ, 0 ≤ c → (6 : EReal) ≤ (((1 : ℕ) : EReal) * (c : EReal) +
          ⨅ x ∈ X, ((∑ i : Fin 2, ∑ j : Fin 2,
            (uBar i * q j + max 0 (Δu i * q j - c)) * x i j : ℝ) : EReal)) := fun c _ ↦ by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, coe_add_biInf_ereal]
        refine le_iInf₂ fun x hx ↦ ?_
        rw [← EReal.coe_add, h6, EReal.coe_le_coe_iff]
        rcases hx with rfl | rfl <;>
          (simp only [Fin.sum_univ_two, x₁, x₂, permAssignMatrix_apply]; norm_num [uBar, Δu, q])
        · linarith [le_max_right 0 (6 - c), le_max_left 0 (1 - c)]
        · linarith [le_max_right 0 (3 - c), le_max_left 0 (2 - c)]
      cases p with
      | none => simpa using hx_ge 0 le_rfl
      | some kl => exact hx_ge (Δu kl.1 * q kl.2) (mul_nonneg (hΔu kl.1) (hq kl.2).le)
  have hgamma : schedulingGeneralCounterpart X uBar Δu q 1 = 6 :=
    (schedulingGeneralCounterpart_eq_divFree hX uBar hΔu (fun j ↦ (hq j).le) 1).trans hdiv
  have hrep : schedulingGeneralRepairedCounterpart X uBar Δu q 1 = 6 :=
    (schedulingGeneralCounterpart_eq_repaired hX uBar hΔu hq 1).symm.trans hgamma
  have h01 : (((1 : ℕ) : EReal) * ((q 0 * Δu 1 : ℝ) : EReal) + ⨅ x ∈ X, ((∑ i : Fin 2, ∑ j : Fin 2,
      (uBar i + max 0 (Δu i - Δu 0 * q 1 / q j)) * q j * x i j : ℝ) : EReal)) = 5 := by
    have hx2v : (∑ i : Fin 2, ∑ j : Fin 2,
        (uBar i + max 0 (Δu i - Δu 0 * q 1 / q j)) * q j * x₂ i j) = 3 := by
      simp only [Fin.sum_univ_two, x₂, permAssignMatrix_apply]; norm_num [uBar, Δu, q]
    refine le_antisymm ?_ ?_
    · refine le_trans (add_le_add_right ((iInf₂_le x₂ (Set.mem_insert_of_mem _ rfl)).trans
        (EReal.coe_le_coe_iff.mpr hx2v.le)) _) ?_
      rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_add, h5, EReal.coe_le_coe_iff]
      norm_num [q, Δu]
    · rw [← EReal.coe_natCast, ← EReal.coe_mul, coe_add_biInf_ereal]
      refine le_iInf₂ fun x hx ↦ ?_
      rw [← EReal.coe_add, h5, EReal.coe_le_coe_iff]
      rcases hx with rfl | rfl <;>
        (simp only [Fin.sum_univ_two, x₁, x₂, permAssignMatrix_apply]; norm_num [uBar, Δu, q])
  have hcomp : schedulingGeneralCompiledCounterpart X uBar Δu q 1 = 5 := by
    rw [schedulingGeneralCompiledCounterpart_apply]
    refine le_antisymm ((min_le_left _ _).trans ((iInf_le _ (0, 1)).trans h01.le)) ?_
    refine le_min (le_iInf fun ⟨k, l⟩ ↦ ?_) ?_
    · rw [← EReal.coe_natCast, ← EReal.coe_mul, coe_add_biInf_ereal]
      refine le_iInf₂ fun x hx ↦ ?_
      rw [← EReal.coe_add, h5, EReal.coe_le_coe_iff]
      rcases hx with rfl | rfl <;> fin_cases k <;> fin_cases l <;>
        (simp only [Fin.sum_univ_two, x₁, x₂, permAssignMatrix_apply]; norm_num [uBar, Δu, q])
    · refine le_iInf₂ fun x hx ↦ ?_
      rw [h5, EReal.coe_le_coe_iff]
      rcases hx with rfl | rfl <;>
        (simp only [Fin.sum_univ_two, x₁, x₂, permAssignMatrix_apply]; norm_num [uBar, Δu, q])
  refine ⟨hX, hΔu, hq, hgamma, hdiv, hrep, h01, hcomp, ?_⟩
  rw [hcomp, hgamma]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)

end SchedulingGeneral

end Papers.arxiv_2304_01688
