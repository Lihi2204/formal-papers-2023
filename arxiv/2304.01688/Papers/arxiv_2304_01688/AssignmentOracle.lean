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

/-!
# $\Gamma$-Counterparts for Row-Block-Diagonal Assignment Structures

Row-block-diagonal assignment decoupling and threshold oracle reductions for
`Papers.arxiv_2304_01688.gammaCounterpart`:

1. **Row-block-diagonal assignment decoupling**: `blockRowDiagMatrix`,
   `discreteBudgetMax_blockRow_eq`, `gammaCounterpart_blockRowDiag_eq`,
   `gammaCounterpart_blockRowDiag_eq_of_existsUnique`, and
   `sInf_gammaCounterpart_blockRowDiag_eq_of_existsUnique`.
2. **Assignment LP threshold counterpart**: `gammaCounterpart_assignmentMatrix_eq_threshold`,
   `sInf_gammaCounterpart_assignmentMatrix_eq_threshold`, and the `Fin 2 × Fin 2` witnesses
   `fin2_assignmentMatrix_gammaCounterpart_witness` and
   `fin2_assignmentMatrix_sInf_gammaCounterpart_witness`.

## Source correspondence

Corresponds to `arXiv:2304.01688v1`, `Non_Linear_Objective_Functions_OR.tex`:
`\label{Theo:CorrDoNotCare}`, and
`\label{Prob:nom_LP_under_unc:ASSIGN}` (lines 1227--1504).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2304_01688

open PaperLib

/-! ### Private helpers -/

section Helpers

private lemma gammaCounterpart_interval_mul_eq_discreteBudgetMax {ι α : Type*} [Fintype ι]
    {X : Set α} (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {l : α → ι → ℝ} (hl : ∀ x ∈ X, ∀ i, 0 ≤ l x i) (Γ : ℕ) :
    gammaCounterpart X (fun i x u ↦ u * l x i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      ⨅ x ∈ X, (((∑ i : ι, uBar i * l x i) +
        Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * l x i) : ℝ) : EReal) := by
  let B : ι → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.mul ℝ ℝ
  have hatt : ∀ x ∈ X, ∀ i : ι,
      IsGreatest ((fun u : ℝ ↦ B i u (l x i)) '' Set.Icc (uBar i) (uBar i + Δu i))
        (B i (uBar i + Δu i) (l x i)) := fun x hx i ↦ by
    refine ⟨⟨uBar i + Δu i, ⟨le_add_of_nonneg_right (hΔu i), le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_right hu.2 (hl x hx i)
  have hlin := gammaCounterpart_linear_attained_eq B (fun i x ↦ l x i)
    (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar hatt Γ
  dsimp only [B, LinearMap.mul_apply'] at hlin
  simp_rw [add_sub_cancel_left] at hlin
  exact hlin

private lemma discreteBudgetMax_one_eq_of_max {ι : Type*} [Fintype ι] {w : ι → ℝ} {i₀ : ι}
    (hmax : ∀ i : ι, w i ≤ w i₀) (hnonneg : 0 ≤ w i₀) :
    Optimization.discreteBudgetMax 1 w = w i₀ := by
  refine le_antisymm (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_)
    (by simpa using Optimization.sum_le_discreteBudgetMax (Γ := 1) (w := w) (S := {i₀}) (by simp))
  rw [Finset.card_le_one] at hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using hnonneg
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ hS b hb a ha⟩,
      Finset.sum_singleton]
    exact hmax a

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

/-! ### Section 1: Row-block-diagonal assignment decoupling -/

section BlockRowDiag

/-- Row-block-diagonal matrix `B : Matrix ι (ι × κ) ℝ` constructed from row blocks
`b : ι → κ → ℝ`, with entry `b i j` at `(i, (i, j))` and `0` whenever `i ≠ r` at `(i, (r, s))`. -/
def blockRowDiagMatrix {ι κ : Type*} [DecidableEq ι] (b : ι → κ → ℝ) : Matrix ι (ι × κ) ℝ :=
  Matrix.of fun i p ↦ if i = p.1 then b i p.2 else 0

lemma blockRowDiagMatrix_def {ι κ : Type*} [DecidableEq ι] (b : ι → κ → ℝ) :
    blockRowDiagMatrix b = Matrix.of fun i p ↦ if i = p.1 then b i p.2 else 0 := rfl

@[simp, grind =]
lemma blockRowDiagMatrix_apply {ι κ : Type*} [DecidableEq ι] (b : ι → κ → ℝ) (i : ι) (p : ι × κ) :
    blockRowDiagMatrix b i p = if i = p.1 then b i p.2 else 0 := rfl

/-- Off-block entries of `blockRowDiagMatrix b` vanish whenever `i ≠ r`. -/
theorem blockRowDiagMatrix_eq_zero_of_ne {ι κ : Type*} [DecidableEq ι] (b : ι → κ → ℝ)
    {i r : ι} (s : κ) (hne : i ≠ r) : blockRowDiagMatrix b i (r, s) = 0 := by simp [hne]

/-- Diagonal-block entries of `blockRowDiagMatrix b` recover `b i j`. -/
theorem blockRowDiagMatrix_diag {ι κ : Type*} [DecidableEq ι] (b : ι → κ → ℝ) (i : ι) (j : κ) :
    blockRowDiagMatrix b i (i, j) = b i j := by simp

private lemma mulVec_eq_sum_row {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (v : ι × κ → ℝ) (i : ι) :
    (B *ᵥ v) i = ∑ j : κ, B i (i, j) * v (i, j) := by
  classical
  change (∑ p : ι × κ, B i p * v p) = _
  rw [Fintype.sum_prod_type]
  have hsum : (∑ r : ι, ∑ s : κ, B i (r, s) * v (r, s)) =
      ∑ r : ι, if r = i then ∑ s : κ, B i (i, s) * v (i, s) else 0 :=
    Finset.sum_congr rfl fun r _ ↦ by
      by_cases hri : r = i
      · subst hri; simp
      · have hir : i ≠ r := Ne.symm hri
        simp only [hri, ↓reduceIte]
        exact Finset.sum_eq_zero fun s _ ↦ by simp [hB_off i r s hir]
  rw [hsum]
  simp

private lemma discreteBudgetMax_sum_prod_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : ι × κ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hsupp : ∀ i j₁ j₂, w (i, j₁) ≠ 0 → w (i, j₂) ≠ 0 → j₁ = j₂) (Γ : ℕ) :
    Optimization.discreteBudgetMax Γ (fun i : ι ↦ ∑ j : κ, w (i, j)) =
      Optimization.discreteBudgetMax Γ w := by
  classical
  refine le_antisymm
    (Optimization.discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_)
    (Optimization.discreteBudgetMax_le_iff.mpr fun T hT ↦ ?_)
  · let T : Finset (ι × κ) := Finset.univ.filter fun p : ι × κ ↦ p.1 ∈ S ∧ w p ≠ 0
    have hT_card : T.card ≤ Γ := by
      refine (Finset.card_le_card_of_injOn Prod.fst
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) ?_).trans hS
      intro p₁ hp₁ p₂ hp₂ hfst
      rcases p₁ with ⟨i₁, j₁⟩
      rcases p₂ with ⟨i₂, j₂⟩
      dsimp at hfst
      subst hfst
      exact Prod.ext rfl (hsupp i₁ j₁ j₂ (Finset.mem_filter.mp hp₁).2.2
        (Finset.mem_filter.mp hp₂).2.2)
    have hS_filter : S = Finset.univ.filter (· ∈ S) := by ext i; simp
    have hsum_eq : (∑ i ∈ S, ∑ j : κ, w (i, j)) = ∑ p ∈ T, w p := by
      calc (∑ i ∈ S, ∑ j : κ, w (i, j))
          = ∑ i : ι, if i ∈ S then ∑ j : κ, w (i, j) else 0 := by
              nth_rw 1 [hS_filter]; rw [Finset.sum_filter]
        _ = ∑ i : ι, ∑ j : κ, if i ∈ S then w (i, j) else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
        _ = ∑ i : ι, ∑ j : κ, if i ∈ S ∧ w (i, j) ≠ 0 then w (i, j) else 0 :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                by_cases h0 : w (i, j) = 0 <;> simp [h0]
        _ = ∑ p : ι × κ, if p.1 ∈ S ∧ w p ≠ 0 then w p else 0 := by
              rw [Fintype.sum_prod_type]
        _ = ∑ p ∈ T, w p := by rw [← Finset.sum_filter]
    rw [hsum_eq]
    exact Optimization.sum_le_discreteBudgetMax hT_card
  · let S : Finset ι := T.image Prod.fst
    have hS_card : S.card ≤ Γ := Finset.card_image_le.trans hT
    have hsub : T ⊆ S ×ˢ (Finset.univ : Finset κ) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_univ p.2⟩
    calc ∑ p ∈ T, w p
        ≤ ∑ p ∈ S ×ˢ (Finset.univ : Finset κ), w p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hw p
      _ = ∑ i ∈ S, ∑ j : κ, w (i, j) := Finset.sum_product S Finset.univ w
      _ ≤ Optimization.discreteBudgetMax Γ (fun i : ι ↦ ∑ j : κ, w (i, j)) :=
            Optimization.sum_le_discreteBudgetMax hS_card

/-- **Row-block-diagonal `discreteBudgetMax` decoupling**: for a row-block-diagonal nonnegative
matrix `B : Matrix ι (ι × κ) ℝ`, nonnegative perturbations `Δu`, and nonnegative vector
`v : ι × κ → ℝ` having at most one nonzero entry in each row block `i`, budgeted maximization of
`i ↦ Δu i * (B *ᵥ v) i` over `ι` coincides with budgeted maximization of
`p ↦ Δu p.1 * B p.1 p * v p` over `ι × κ`. -/
theorem discreteBudgetMax_blockRow_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (hB_nonneg : ∀ i j, 0 ≤ B i (i, j)) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {v : ι × κ → ℝ} (hv_nonneg : ∀ p, 0 ≤ v p)
    (hv_supp : ∀ i j₁ j₂, v (i, j₁) ≠ 0 → v (i, j₂) ≠ 0 → j₁ = j₂) (Γ : ℕ) :
    Optimization.discreteBudgetMax Γ (fun i : ι ↦ Δu i * (B *ᵥ v) i) =
      Optimization.discreteBudgetMax Γ (fun p : ι × κ ↦ Δu p.1 * B p.1 p * v p) := by
  let w : ι × κ → ℝ := fun p ↦ Δu p.1 * B p.1 p * v p
  have hw_nonneg : ∀ p : ι × κ, 0 ≤ w p := fun ⟨i, j⟩ ↦
    mul_nonneg (mul_nonneg (hΔu i) (hB_nonneg i j)) (hv_nonneg (i, j))
  have hw_supp : ∀ i j₁ j₂, w (i, j₁) ≠ 0 → w (i, j₂) ≠ 0 → j₁ = j₂ :=
    fun i j₁ j₂ h1 h2 ↦ hv_supp i j₁ j₂
      (fun hv0 ↦ h1 (by simp [w, hv0])) (fun hv0 ↦ h2 (by simp [w, hv0]))
  have hrow : (fun i : ι ↦ Δu i * (B *ᵥ v) i) = fun i : ι ↦ ∑ j : κ, w (i, j) := by
    ext i
    rw [mulVec_eq_sum_row hB_off v i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
  rw [hrow]
  exact discreteBudgetMax_sum_prod_eq hw_nonneg hw_supp Γ

private lemma blockRow_mulVec_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (hB_nonneg : ∀ i j, 0 ≤ B i (i, j)) {v : ι × κ → ℝ} (hv : ∀ p, 0 ≤ v p) (i : ι) :
    0 ≤ (B *ᵥ v) i := by
  rw [mulVec_eq_sum_row hB_off v i]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nonneg i j) (hv (i, j))

private lemma blockRow_interval_eq {ι κ : Type*} (uBar Δu : ι → ℝ) (B : Matrix ι (ι × κ) ℝ) :
    (fun p : ι × κ ↦ Set.Icc (uBar p.1 * B p.1 p) ((uBar p.1 + Δu p.1) * B p.1 p)) =
      fun p : ι × κ ↦ Set.Icc (uBar p.1 * B p.1 p) (uBar p.1 * B p.1 p + Δu p.1 * B p.1 p) := by
  ext p y
  rw [add_mul]

private lemma sum_blockRow_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (uBar : ι → ℝ) (v : ι × κ → ℝ) :
    (∑ i : ι, uBar i * (B *ᵥ v) i) = ∑ p : ι × κ, (uBar p.1 * B p.1 p) * v p := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_eq_sum_row hB_off v i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Row-block-diagonal $\Gamma$-counterpart decoupling**: when `B : Matrix ι (ι × κ) ℝ` is
row-block-diagonal (`B i (r, s) = 0` for `i ≠ r`) with nonnegative diagonal-block entries,
`0 ≤ Δu i`, and `g : α → ι × κ → ℝ` is nonnegative on `X` with at most one nonzero coordinate in
each row block `(i, ·)`, the $\Gamma$-counterpart of `uᵀ B g(x)` under interval uncertainty
`u_i ∈ [uBar i, uBar i + Δu i]` equals the $\Gamma$-counterpart of `yᵀ g(x)` under decoupled
interval uncertainty `y_(i,j) ∈ [uBar i * B i (i,j), (uBar i + Δu i) * B i (i,j)]`. -/
theorem gammaCounterpart_blockRowDiag_eq {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {X : Set α} {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (hB_nonneg : ∀ i j, 0 ≤ B i (i, j)) (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {g : α → ι × κ → ℝ} (hg_nonneg : ∀ x ∈ X, ∀ p, 0 ≤ g x p)
    (hg_supp : ∀ x ∈ X, ∀ i j₁ j₂, g x (i, j₁) ≠ 0 → g x (i, j₂) ≠ 0 → j₁ = j₂) (Γ : ℕ) :
    gammaCounterpart X (fun i x u ↦ u * (B *ᵥ g x) i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      gammaCounterpart X (fun p x y ↦ y * g x p)
        (fun p ↦ Set.Icc (uBar p.1 * B p.1 p) ((uBar p.1 + Δu p.1) * B p.1 p))
        (fun p ↦ uBar p.1 * B p.1 p) Γ := by
  have hLHS := gammaCounterpart_interval_mul_eq_discreteBudgetMax uBar hΔu
    (fun x hx i ↦ blockRow_mulVec_nonneg hB_off hB_nonneg (hg_nonneg x hx) i) Γ
  have hΔy : ∀ p : ι × κ, 0 ≤ Δu p.1 * B p.1 p :=
    fun ⟨i, j⟩ ↦ mul_nonneg (hΔu i) (hB_nonneg i j)
  rw [hLHS, blockRow_interval_eq, gammaCounterpart_interval_mul_eq_discreteBudgetMax
    (fun p ↦ uBar p.1 * B p.1 p) hΔy hg_nonneg Γ]
  refine iInf_congr fun x ↦ iInf_congr fun hx ↦ ?_
  rw [sum_blockRow_mulVec hB_off uBar (g x),
    discreteBudgetMax_blockRow_eq hB_off hB_nonneg hΔu (hg_nonneg x hx) (hg_supp x hx) Γ]

/-- Unique-row-support specialization of `gammaCounterpart_blockRowDiag_eq` under
`∀ x ∈ X, ∀ i, ∃! j, g x (i, j) ≠ 0`. -/
theorem gammaCounterpart_blockRowDiag_eq_of_existsUnique {ι κ α : Type*} [Fintype ι] [Fintype κ]
    {X : Set α} {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (hB_nonneg : ∀ i j, 0 ≤ B i (i, j)) (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {g : α → ι × κ → ℝ} (hg_nonneg : ∀ x ∈ X, ∀ p, 0 ≤ g x p)
    (hg_uniq : ∀ x ∈ X, ∀ i, ∃! j, g x (i, j) ≠ 0) (Γ : ℕ) :
    gammaCounterpart X (fun i x u ↦ u * (B *ᵥ g x) i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      gammaCounterpart X (fun p x y ↦ y * g x p)
        (fun p ↦ Set.Icc (uBar p.1 * B p.1 p) ((uBar p.1 + Δu p.1) * B p.1 p))
        (fun p ↦ uBar p.1 * B p.1 p) Γ :=
  gammaCounterpart_blockRowDiag_eq hB_off hB_nonneg uBar hΔu hg_nonneg
    (fun x hx i _ _ hj₁ hj₂ ↦ (hg_uniq x hx i).unique hj₁ hj₂) Γ

/-- Real-valued `sInf` corollary of `gammaCounterpart_blockRowDiag_eq_of_existsUnique` on a
nonempty feasible set `X` with lower-bounded robust objective. -/
theorem sInf_gammaCounterpart_blockRowDiag_eq_of_existsUnique {ι κ α : Type*}
    [Fintype ι] [Fintype κ] {X : Set α} (hX : X.Nonempty)
    {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (hB_nonneg : ∀ i j, 0 ≤ B i (i, j)) (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    {g : α → ι × κ → ℝ} (hg_nonneg : ∀ x ∈ X, ∀ p, 0 ≤ g x p)
    (hg_uniq : ∀ x ∈ X, ∀ i, ∃! j, g x (i, j) ≠ 0) (Γ : ℕ)
    (hBdd : BddBelow ((fun x ↦ (∑ i : ι, uBar i * (B *ᵥ g x) i) +
      Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * (B *ᵥ g x) i)) '' X)) :
    sInf ((fun x ↦ (∑ i : ι, uBar i * (B *ᵥ g x) i) +
      Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * (B *ᵥ g x) i)) '' X) =
      sInf ((fun x ↦ (∑ p : ι × κ, uBar p.1 * B p.1 p * g x p) +
        Optimization.discreteBudgetMax Γ (fun p : ι × κ ↦ Δu p.1 * B p.1 p * g x p)) '' X) := by
  have hΔy : ∀ p : ι × κ, 0 ≤ Δu p.1 * B p.1 p :=
    fun ⟨i, j⟩ ↦ mul_nonneg (hΔu i) (hB_nonneg i j)
  have hE := gammaCounterpart_blockRowDiag_eq_of_existsUnique hB_off hB_nonneg uBar hΔu
    hg_nonneg hg_uniq Γ
  rw [gammaCounterpart_interval_mul_eq_discreteBudgetMax uBar hΔu
      (fun x hx i ↦ blockRow_mulVec_nonneg hB_off hB_nonneg (hg_nonneg x hx) i) Γ,
    blockRow_interval_eq,
    gammaCounterpart_interval_mul_eq_discreteBudgetMax (fun p ↦ uBar p.1 * B p.1 p) hΔy hg_nonneg Γ,
    ← coe_sInf_eq_biInf_ereal hX hBdd] at hE
  have hBdd_rhs : BddBelow ((fun x ↦ (∑ p : ι × κ, uBar p.1 * B p.1 p * g x p) +
      Optimization.discreteBudgetMax Γ (fun p ↦ Δu p.1 * B p.1 p * g x p)) '' X) := by
    refine ⟨sInf ((fun x ↦ (∑ i : ι, uBar i * (B *ᵥ g x) i) +
      Optimization.discreteBudgetMax Γ (fun i ↦ Δu i * (B *ᵥ g x) i)) '' X), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hE.le.trans (iInf₂_le x hx))
  rw [← coe_sInf_eq_biInf_ereal hX hBdd_rhs, EReal.coe_eq_coe_iff] at hE
  exact hE

end BlockRowDiag

/-! ### Section 2: Assignment LP threshold counterpart -/

section AssignmentMatrixLP

private lemma existsUnique_ne_zero_of_binary_sum_eq_one {κ : Type*} [Fintype κ] {v : κ → ℝ}
    (hbin : ∀ j, Optimization.IsBinary (v j)) (hsum : ∑ j : κ, v j = 1) :
    ∃! j : κ, v j ≠ 0 := by
  classical
  have hex : ∃ j : κ, v j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : κ, v j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  refine ⟨j₀, hj₀, fun j hj ↦ ?_⟩
  by_contra hne
  have hj₀1 : v j₀ = 1 := (hbin j₀).eq_one_of_ne_zero hj₀
  have hj1 : v j = 1 := (hbin j).eq_one_of_ne_zero hj
  have hrest : 0 ≤ ∑ c ∈ (Finset.univ.erase j₀).erase j, v c :=
    Finset.sum_nonneg fun c _ ↦ (hbin c).nonneg
  have hsplit : ∑ c : κ, v c = v j₀ + (v j + ∑ c ∈ (Finset.univ.erase j₀).erase j, v c) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)]
  linarith

/-- **Assignment LP threshold $\Gamma$-counterpart**: on a feasible set `X : Set (Matrix ι κ ℝ)` of
binary matrices whose rows each sum to `1`, the $\Gamma$-counterpart of `uᵀ B x` for a
row-block-diagonal nonnegative matrix `B` under interval uncertainty
`u_i ∈ [uBar i, uBar i + Δu i]` reduces to a finite threshold minimum over `Option (ι × κ)`. -/
theorem gammaCounterpart_assignmentMatrix_eq_threshold {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Set (Matrix ι κ ℝ)}
    (hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : κ, x i j = 1)
    {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (hB_nonneg : ∀ i j, 0 ≤ B i (i, j)) (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    (Γ : ℕ) :
    gammaCounterpart X (fun i (x : Matrix ι κ ℝ) u ↦ u * (B *ᵥ fun p : ι × κ ↦ x p.1 p.2) i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar Γ =
      ⨅ k : Option (ι × κ),
        ((Γ : EReal) * ((Option.elim k 0 (fun p : ι × κ ↦ Δu p.1 * B p.1 p) : ℝ) : EReal) +
          ⨅ x ∈ X, (((∑ i : ι, uBar i * (B *ᵥ fun p : ι × κ ↦ x p.1 p.2) i) +
            ∑ p : ι × κ, max 0 (Δu p.1 * B p.1 p -
              Option.elim k 0 (fun q : ι × κ ↦ Δu q.1 * B q.1 q)) * x p.1 p.2 : ℝ) : EReal)) := by
  let g : Matrix ι κ ℝ → ι × κ → ℝ := fun x p ↦ x p.1 p.2
  have hg_nonneg : ∀ x ∈ X, ∀ p : ι × κ, 0 ≤ g x p :=
    fun x hx p ↦ ((hX x hx).1 p.1 p.2).nonneg
  have hg_uniq : ∀ x ∈ X, ∀ i : ι, ∃! j : κ, g x (i, j) ≠ 0 :=
    fun x hx i ↦ existsUnique_ne_zero_of_binary_sum_eq_one ((hX x hx).1 i) ((hX x hx).2 i)
  have hΔy : ∀ p : ι × κ, 0 ≤ Δu p.1 * B p.1 p :=
    fun ⟨i, j⟩ ↦ mul_nonneg (hΔu i) (hB_nonneg i j)
  rw [gammaCounterpart_blockRowDiag_eq_of_existsUnique hB_off hB_nonneg uBar hΔu hg_nonneg
      hg_uniq Γ,
    blockRow_interval_eq,
    gammaCounterpart_interval_mul_eq_discreteBudgetMax (fun p ↦ uBar p.1 * B p.1 p) hΔy hg_nonneg Γ]
  simp_rw [← sum_blockRow_mulVec hB_off uBar (g _)]
  exact Optimization.iInf_add_discreteBudgetMax_eq_iInf X
    (fun x ↦ ∑ i : ι, uBar i * (B *ᵥ g x) i) hΔy g (fun x hx p ↦ (hX x hx).1 p.1 p.2) Γ

/-- Real-valued `sInf` corollary of `gammaCounterpart_assignmentMatrix_eq_threshold` on a nonempty
feasible set `X : Set (Matrix ι κ ℝ)` of binary row-assignment matrices: finiteness of `X`
(via `finite_matrix_of_forall_isBinary`) yields lower boundedness automatically. -/
theorem sInf_gammaCounterpart_assignmentMatrix_eq_threshold {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : Set (Matrix ι κ ℝ)} (hXne : X.Nonempty)
    (hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : κ, x i j = 1)
    {B : Matrix ι (ι × κ) ℝ} (hB_off : ∀ i r s, i ≠ r → B i (r, s) = 0)
    (hB_nonneg : ∀ i j, 0 ≤ B i (i, j)) (uBar : ι → ℝ) {Δu : ι → ℝ} (hΔu : ∀ i, 0 ≤ Δu i)
    (Γ : ℕ) :
    sInf ((fun x : Matrix ι κ ℝ ↦
      (∑ i : ι, uBar i * (B *ᵥ fun p : ι × κ ↦ x p.1 p.2) i) +
        Optimization.discreteBudgetMax Γ
          (fun i : ι ↦ Δu i * (B *ᵥ fun p : ι × κ ↦ x p.1 p.2) i)) '' X) =
      ⨅ k : Option (ι × κ),
        ((Γ : ℝ) * Option.elim k 0 (fun p : ι × κ ↦ Δu p.1 * B p.1 p) +
          sInf ((fun x : Matrix ι κ ℝ ↦
            (∑ i : ι, uBar i * (B *ᵥ fun p : ι × κ ↦ x p.1 p.2) i) +
              ∑ p : ι × κ, max 0 (Δu p.1 * B p.1 p -
                Option.elim k 0 (fun q : ι × κ ↦ Δu q.1 * B q.1 q)) * x p.1 p.2) '' X)) := by
  have hfin : X.Finite := finite_matrix_of_forall_isBinary fun x hx i j ↦ (hX x hx).1 i j
  have hBg_nonneg : ∀ x ∈ X, ∀ i : ι, 0 ≤ (B *ᵥ fun p : ι × κ ↦ x p.1 p.2) i :=
    fun x hx i ↦ blockRow_mulVec_nonneg hB_off hB_nonneg (fun p ↦ ((hX x hx).1 p.1 p.2).nonneg) i
  have hE := (gammaCounterpart_interval_mul_eq_discreteBudgetMax uBar hΔu hBg_nonneg Γ).symm.trans
    (gammaCounterpart_assignmentMatrix_eq_threshold hX hB_off hB_nonneg uBar hΔu Γ)
  rw [← coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow] at hE
  have hR : (⨅ k : Option (ι × κ),
      ((Γ : EReal) * ((Option.elim k 0 (fun p : ι × κ ↦ Δu p.1 * B p.1 p) : ℝ) : EReal) +
        ⨅ x ∈ X, (((∑ i : ι, uBar i * (B *ᵥ fun p : ι × κ ↦ x p.1 p.2) i) +
          ∑ p : ι × κ, max 0 (Δu p.1 * B p.1 p -
            Option.elim k 0 (fun q : ι × κ ↦ Δu q.1 * B q.1 q)) * x p.1 p.2 : ℝ) : EReal))) =
      ((⨅ k : Option (ι × κ),
        ((Γ : ℝ) * Option.elim k 0 (fun p : ι × κ ↦ Δu p.1 * B p.1 p) +
          sInf ((fun x : Matrix ι κ ℝ ↦
            (∑ i : ι, uBar i * (B *ᵥ fun p : ι × κ ↦ x p.1 p.2) i) +
              ∑ p : ι × κ, max 0 (Δu p.1 * B p.1 p -
                Option.elim k 0 (fun q : ι × κ ↦ Δu q.1 * B q.1 q)) *
                x p.1 p.2) '' X)) : ℝ) : EReal) := by
    rw [coe_iInf_finite_ereal]
    exact iInf_congr fun k ↦ by
      rw [← coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow, ← EReal.coe_natCast,
        ← EReal.coe_mul, ← EReal.coe_add]
  rw [hR, EReal.coe_eq_coe_iff] at hE
  exact hE

end AssignmentMatrixLP

/-! ### Concrete `Fin 2 × Fin 2` non-vacuity witnesses -/

section NonVacuityWitnesses

private lemma fin2_witness_data :
    let B : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := blockRowDiagMatrix ![![2, 1], ![3, 1]]
    let Δu : Fin 2 → ℝ := ![5, 1]
    (∀ i r s : Fin 2, i ≠ r → B i (r, s) = 0) ∧
      (∀ i j : Fin 2, 0 ≤ B i (i, j)) ∧
      (∀ i : Fin 2, 0 ≤ Δu i) :=
  ⟨fun _ _ s hne ↦ blockRowDiagMatrix_eq_zero_of_ne _ s hne,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num⟩

/-- Non-vacuity witness on `Fin 2 × Fin 2` permutation assignment matrices at budget `Γ = 1`: with
`B = blockRowDiagMatrix ![![2, 1], ![3, 1]]`, `uBar = ![1, 2]`, and `Δu = ![5, 1]`, the identity
assignment has strictly lower nominal cost (`4 < 7`) whereas the swap assignment uniquely attains
the robust optimal value `12` in both `gammaCounterpart` and the `Option (Fin 2 × Fin 2)` threshold
reformulation of `gammaCounterpart_assignmentMatrix_eq_threshold`. -/
theorem fin2_assignmentMatrix_gammaCounterpart_witness :
    let x₁ : Matrix (Fin 2) (Fin 2) ℝ := permAssignMatrix (1 : Equiv.Perm (Fin 2))
    let x₂ : Matrix (Fin 2) (Fin 2) ℝ := permAssignMatrix (Equiv.swap 0 1)
    let X : Set (Matrix (Fin 2) (Fin 2) ℝ) := {x₁, x₂}
    let B : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := blockRowDiagMatrix ![![2, 1], ![3, 1]]
    let uBar : Fin 2 → ℝ := ![1, 2]
    let Δu : Fin 2 → ℝ := ![5, 1]
    (∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : Fin 2, x i j = 1) ∧
      gammaCounterpart X (fun i x u ↦ u * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i)
        (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar 1 = 12 ∧
      (⨅ k : Option (Fin 2 × Fin 2),
        (((1 : ℕ) : EReal) *
          ((Option.elim k 0 (fun p : Fin 2 × Fin 2 ↦ Δu p.1 * B p.1 p) : ℝ) : EReal) +
          ⨅ x ∈ X, (((∑ i : Fin 2, uBar i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i) +
            ∑ p : Fin 2 × Fin 2, max 0 (Δu p.1 * B p.1 p -
              Option.elim k 0 (fun q : Fin 2 × Fin 2 ↦ Δu q.1 * B q.1 q)) *
                x p.1 p.2 : ℝ) : EReal))) = 12 := by
  intro x₁ x₂ X B uBar Δu
  have hX : ∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : Fin 2, x i j = 1 := by
    rintro x (rfl | rfl) <;>
      [have hp := isPermAssignMatrix_iff.mp
        (isPermAssignMatrix_permAssignMatrix (1 : Equiv.Perm (Fin 2)));
       have hp := isPermAssignMatrix_iff.mp
        (isPermAssignMatrix_permAssignMatrix (Equiv.swap (0 : Fin 2) 1))] <;>
      exact ⟨hp.1, hp.2.2⟩
  obtain ⟨hB_off, hB_nonneg, hΔu⟩ := fin2_witness_data
  have hBg_nonneg : ∀ x ∈ X, ∀ i : Fin 2, 0 ≤ (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i :=
    fun x hx i ↦ blockRow_mulVec_nonneg hB_off hB_nonneg (fun p ↦ ((hX x hx).1 p.1 p.2).nonneg) i
  have hBx₁ : (fun i : Fin 2 ↦ (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x₁ p.1 p.2) i) = ![2, 1] := by
    ext i; rw [mulVec_eq_sum_row hB_off _ i, Fin.sum_univ_two]
    fin_cases i <;> simp [x₁, permAssignMatrix_apply]
  have hBx₂ : (fun i : Fin 2 ↦ (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x₂ p.1 p.2) i) = ![1, 3] := by
    ext i; rw [mulVec_eq_sum_row hB_off _ i, Fin.sum_univ_two]
    fin_cases i <;> simp [x₂, permAssignMatrix_apply]
  have hd₁ : Optimization.discreteBudgetMax 1
      (fun i : Fin 2 ↦ Δu i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x₁ p.1 p.2) i) = 10 := by
    rw [show (fun i : Fin 2 ↦ Δu i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x₁ p.1 p.2) i) =
        fun i : Fin 2 ↦ Δu i * (![2, 1] : Fin 2 → ℝ) i from
      funext fun i ↦ congrArg (Δu i * ·) (congrFun hBx₁ i),
      discreteBudgetMax_one_eq_of_max (i₀ := 0)
        (fun i ↦ by fin_cases i <;> norm_num [Δu]) (by norm_num [Δu])]
    norm_num [Δu]
  have hd₂ : Optimization.discreteBudgetMax 1
      (fun i : Fin 2 ↦ Δu i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x₂ p.1 p.2) i) = 5 := by
    rw [show (fun i : Fin 2 ↦ Δu i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x₂ p.1 p.2) i) =
        fun i : Fin 2 ↦ Δu i * (![1, 3] : Fin 2 → ℝ) i from
      funext fun i ↦ congrArg (Δu i * ·) (congrFun hBx₂ i),
      discreteBudgetMax_one_eq_of_max (i₀ := 0)
        (fun i ↦ by fin_cases i <;> norm_num [Δu]) (by norm_num [Δu])]
    norm_num [Δu]
  have hgamma : gammaCounterpart X (fun i x u ↦ u * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i)
      (fun i ↦ Set.Icc (uBar i) (uBar i + Δu i)) uBar 1 = 12 := by
    rw [gammaCounterpart_interval_mul_eq_discreteBudgetMax uBar hΔu hBg_nonneg 1, iInf_pair,
      hd₁, hd₂, Fin.sum_univ_two, Fin.sum_univ_two, congrFun hBx₁ 0, congrFun hBx₁ 1,
      congrFun hBx₂ 0, congrFun hBx₂ 1, ← coe_min_ereal]
    exact congrArg Real.toEReal (by norm_num [uBar])
  exact ⟨hX, hgamma, (gammaCounterpart_assignmentMatrix_eq_threshold hX hB_off hB_nonneg
    uBar hΔu 1).symm.trans hgamma⟩

/-- Real-valued `sInf` non-vacuity witness on `Fin 2 × Fin 2` permutation assignment matrices at
budget `Γ = 1` with `B = blockRowDiagMatrix ![![2, 1], ![3, 1]]`, `uBar = ![1, 2]`, and
`Δu = ![5, 1]`, witnessing `sInf_gammaCounterpart_assignmentMatrix_eq_threshold` with optimal
value `12`. -/
theorem fin2_assignmentMatrix_sInf_gammaCounterpart_witness :
    let x₁ : Matrix (Fin 2) (Fin 2) ℝ := permAssignMatrix (1 : Equiv.Perm (Fin 2))
    let x₂ : Matrix (Fin 2) (Fin 2) ℝ := permAssignMatrix (Equiv.swap 0 1)
    let X : Set (Matrix (Fin 2) (Fin 2) ℝ) := {x₁, x₂}
    let B : Matrix (Fin 2) (Fin 2 × Fin 2) ℝ := blockRowDiagMatrix ![![2, 1], ![3, 1]]
    let uBar : Fin 2 → ℝ := ![1, 2]
    let Δu : Fin 2 → ℝ := ![5, 1]
    X.Nonempty ∧
      (∀ x ∈ X, (∀ i j, Optimization.IsBinary (x i j)) ∧ ∀ i, ∑ j : Fin 2, x i j = 1) ∧
      sInf ((fun x : Matrix (Fin 2) (Fin 2) ℝ ↦
        (∑ i : Fin 2, uBar i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i) +
          Optimization.discreteBudgetMax 1
            (fun i : Fin 2 ↦ Δu i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i)) '' X) = 12 ∧
      (⨅ k : Option (Fin 2 × Fin 2),
        ((1 : ℝ) * Option.elim k 0 (fun p : Fin 2 × Fin 2 ↦ Δu p.1 * B p.1 p) +
          sInf ((fun x : Matrix (Fin 2) (Fin 2) ℝ ↦
            (∑ i : Fin 2, uBar i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i) +
              ∑ p : Fin 2 × Fin 2, max 0 (Δu p.1 * B p.1 p -
                Option.elim k 0 (fun q : Fin 2 × Fin 2 ↦ Δu q.1 * B q.1 q)) *
                x p.1 p.2) '' X))) = 12 := by
  intro x₁ x₂ X B uBar Δu
  obtain ⟨hX, hgamma, _⟩ := fin2_assignmentMatrix_gammaCounterpart_witness
  have hXne : X.Nonempty := ⟨x₁, by simp [X]⟩
  obtain ⟨hB_off, hB_nonneg, hΔu⟩ := fin2_witness_data
  have hBg_nonneg : ∀ x ∈ X, ∀ i : Fin 2, 0 ≤ (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i :=
    fun x hx i ↦ blockRow_mulVec_nonneg hB_off hB_nonneg (fun p ↦ ((hX x hx).1 p.1 p.2).nonneg) i
  have hfin : X.Finite := finite_matrix_of_forall_isBinary fun x hx i j ↦ (hX x hx).1 i j
  have hsInf : sInf ((fun x : Matrix (Fin 2) (Fin 2) ℝ ↦
      (∑ i : Fin 2, uBar i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i) +
        Optimization.discreteBudgetMax 1
          (fun i : Fin 2 ↦ Δu i * (B *ᵥ fun p : Fin 2 × Fin 2 ↦ x p.1 p.2) i)) '' X) = 12 := by
    rw [← EReal.coe_eq_coe_iff, coe_sInf_eq_biInf_ereal hXne (hfin.image _).bddBelow,
      ← gammaCounterpart_interval_mul_eq_discreteBudgetMax uBar hΔu hBg_nonneg 1]
    exact hgamma
  have hrhs := (sInf_gammaCounterpart_assignmentMatrix_eq_threshold hXne hX hB_off hB_nonneg
    uBar hΔu 1).symm.trans hsInf
  rw [Nat.cast_one] at hrhs
  exact ⟨hXne, hX, hsInf, hrhs⟩

end NonVacuityWitnesses

end Papers.arxiv_2304_01688
