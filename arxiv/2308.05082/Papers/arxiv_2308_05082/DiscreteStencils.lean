module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.DiscreteContinuousAction
public import Papers.arxiv_2308_05082.DiscreteMeshAction

/-!
# 7-Point and 9-Point Discrete Euler--Lagrange Stencils

This module formalizes the explicit 7-point (`del3ptStencil`) and 9-point (`del4ptStencil`)
discrete Euler--Lagrange lattice stencils (`VariationalPrinciples.tex` `ex:3ptLd`, `eq:DEL3pt`,
`eq:DEL4pt`), proves their equivalence with `generalDEL` on 2D interior grids, and bridges them
to the functional operators `del3ptFunc` and `del4ptFunc` on `TorusC1`.

## Main declarations

* `Papers.arxiv_2308_05082.del3ptStencil`, `Papers.arxiv_2308_05082.del4ptStencil`:
  7-point and 9-point discrete Euler--Lagrange stencils on 2D lattices `ℤ → ℤ → E`.
* `Papers.arxiv_2308_05082.del3ptStencil_sampled_eq_del3ptFunc`,
  `Papers.arxiv_2308_05082.del4ptStencil_sampled_eq_del4ptFunc`: bridges along sampled grid
  values from `TorusC1` fields to lattice stencils.
* `Papers.arxiv_2308_05082.generalDEL_threePoint_eq_del3ptStencil`,
  `Papers.arxiv_2308_05082.generalDEL_fourPoint_eq_del4ptStencil`: equivalence with
  `generalDEL` on 2D hypercube meshes at any interior node.

## Source correspondence

* `VariationalPrinciples.tex`: Section 2.2 (`ex:3ptLd`, `eq:DEL3pt`, `eq:DEL4pt`, lines 218–248).

## Formalization Notes

None.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

namespace Papers.arxiv_2308_05082

/-! ### 3-Point and 4-Point Lattice Stencils (`ex:3ptLd`, `eq:DEL3pt`, `eq:DEL4pt`) -/

section DiscreteStencils

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- 7-point discrete Euler--Lagrange stencil for an autonomous 3-point discrete Lagrangian
`L_d : E × E × E → ℝ` on a 2D integer lattice `U : ℤ → ℤ → E`. -/
noncomputable def del3ptStencil (Ld : E × E × E → ℝ) (U : ℤ → ℤ → E) (i j : ℤ) :
    StrongDual ℝ E :=
  fderiv ℝ (fun y : E ↦
      Ld (y, U (i + 1) j, U i (j + 1)) +
      Ld (U (i - 1) j, y, U (i - 1) (j + 1)) +
      Ld (U i (j - 1), U (i + 1) (j - 1), y)) (U i j)

theorem del3ptStencil_def (Ld : E × E × E → ℝ) (U : ℤ → ℤ → E) (i j : ℤ) :
    del3ptStencil Ld U i j = fderiv ℝ (fun y : E ↦
      Ld (y, U (i + 1) j, U i (j + 1)) +
      Ld (U (i - 1) j, y, U (i - 1) (j + 1)) +
      Ld (U i (j - 1), U (i + 1) (j - 1), y)) (U i j) := rfl

/-- 9-point discrete Euler--Lagrange stencil for an autonomous 4-point discrete Lagrangian
`L_d : E × E × E × E → ℝ` on a 2D integer lattice `U : ℤ → ℤ → E`. -/
noncomputable def del4ptStencil (Ld : E × E × E × E → ℝ) (U : ℤ → ℤ → E) (i j : ℤ) :
    StrongDual ℝ E :=
  fderiv ℝ (fun y : E ↦
      Ld (y, U (i + 1) j, U i (j + 1), U (i + 1) (j + 1)) +
      Ld (U (i - 1) j, y, U (i - 1) (j + 1), U i (j + 1)) +
      Ld (U i (j - 1), U (i + 1) (j - 1), y, U (i + 1) j) +
      Ld (U (i - 1) (j - 1), U i (j - 1), U (i - 1) j, y)) (U i j)

theorem del4ptStencil_def (Ld : E × E × E × E → ℝ) (U : ℤ → ℤ → E) (i j : ℤ) :
    del4ptStencil Ld U i j = fderiv ℝ (fun y : E ↦
      Ld (y, U (i + 1) j, U i (j + 1), U (i + 1) (j + 1)) +
      Ld (U (i - 1) j, y, U (i - 1) (j + 1), U i (j + 1)) +
      Ld (U i (j - 1), U (i + 1) (j - 1), y, U (i + 1) j) +
      Ld (U (i - 1) (j - 1), U i (j - 1), U (i - 1) j, y)) (U i j) := rfl

/-- Bridge from the 7-point lattice stencil `del3ptStencil` to the functional DEL operator
`del3ptFunc` on `TorusC1 b₀ b₁ E` along sampled grid values `u(i Δt, j Δx)`. -/
theorem del3ptStencil_sampled_eq_del3ptFunc {b₀ b₁ : ℝ} (Δt Δx : ℝ) (Ld : E × E × E → ℝ)
    (hLd : ContDiff ℝ 1 Ld) (u : TorusC1 b₀ b₁ E) (i j : ℤ) :
    del3ptStencil Ld (fun i' j' ↦ u ((i' : ℝ) * Δt, (j' : ℝ) * Δx)) i j =
      del3ptFunc Δt Δx Ld u ((i : ℝ) * Δt) ((j : ℝ) * Δx) := by
  rw [del3ptStencil_def, del3ptFunc_def, del3ptDir_def]
  let t : ℝ := (i : ℝ) * Δt
  let x : ℝ := (j : ℝ) * Δx
  have htp : ((i + 1 : ℤ) : ℝ) * Δt = t + Δt := by push_cast; ring
  have htm : ((i - 1 : ℤ) : ℝ) * Δt = t - Δt := by push_cast; ring
  have hxp : ((j + 1 : ℤ) : ℝ) * Δx = x + Δx := by push_cast; ring
  have hxm : ((j - 1 : ℤ) : ℝ) * Δx = x - Δx := by push_cast; ring
  simp only [htp, htm, hxp, hxm]
  have hd1 : HasFDerivAt (fun y : E ↦ Ld (y, u (t + Δt, x), u (t, x + Δx)))
      ((fderiv ℝ Ld (u (t, x), u (t + Δt, x), u (t, x + Δx))).comp
        ((ContinuousLinearMap.id ℝ E).prod 0)) (u (t, x)) := by
    have hL := (hLd.differentiable one_ne_zero
      (u (t, x), u (t + Δt, x), u (t, x + Δx))).hasFDerivAt
    have hp : HasFDerivAt (fun y : E ↦ (y, u (t + Δt, x), u (t, x + Δx)))
        ((ContinuousLinearMap.id ℝ E).prod 0) (u (t, x)) :=
      (hasFDerivAt_id (u (t, x))).prodMk (hasFDerivAt_const _ (u (t, x)))
    exact hL.comp (u (t, x)) hp
  have hd2 : HasFDerivAt (fun y : E ↦ Ld (u (t - Δt, x), y, u (t - Δt, x + Δx)))
      ((fderiv ℝ Ld (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx))).comp
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0))) (u (t, x)) := by
    have hL := (hLd.differentiable one_ne_zero
      (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx))).hasFDerivAt
    have hp : HasFDerivAt (fun y : E ↦ (u (t - Δt, x), y, u (t - Δt, x + Δx)))
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)) (u (t, x)) :=
      (hasFDerivAt_const _ (u (t, x))).prodMk
        ((hasFDerivAt_id (u (t, x))).prodMk (hasFDerivAt_const _ (u (t, x))))
    exact hL.comp (u (t, x)) hp
  have hd3 : HasFDerivAt (fun y : E ↦ Ld (u (t, x - Δx), u (t + Δt, x - Δx), y))
      ((fderiv ℝ Ld (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x))).comp
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))))
      (u (t, x)) := by
    have hL := (hLd.differentiable one_ne_zero
      (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x))).hasFDerivAt
    have hp : HasFDerivAt (fun y : E ↦ (u (t, x - Δx), u (t + Δt, x - Δx), y))
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))
        (u (t, x)) :=
      (hasFDerivAt_const _ (u (t, x))).prodMk
        ((hasFDerivAt_const _ (u (t, x))).prodMk (hasFDerivAt_id (u (t, x))))
    exact hL.comp (u (t, x)) hp
  exact ((hd1.fun_add hd2).fun_add hd3).fderiv

/-- Bridge from the 9-point lattice stencil `del4ptStencil` to the functional DEL operator
`del4ptFunc` on `TorusC1 b₀ b₁ E` along sampled grid values `u(i Δt, j Δx)`. -/
theorem del4ptStencil_sampled_eq_del4ptFunc {b₀ b₁ : ℝ} (Δt Δx : ℝ)
    (Ld : E × E × E × E → ℝ) (hLd : ContDiff ℝ 1 Ld) (u : TorusC1 b₀ b₁ E) (i j : ℤ) :
    del4ptStencil Ld (fun i' j' ↦ u ((i' : ℝ) * Δt, (j' : ℝ) * Δx)) i j =
      del4ptFunc Δt Δx Ld u ((i : ℝ) * Δt) ((j : ℝ) * Δx) := by
  rw [del4ptStencil_def, del4ptFunc_def]
  let t : ℝ := (i : ℝ) * Δt
  let x : ℝ := (j : ℝ) * Δx
  have htp : ((i + 1 : ℤ) : ℝ) * Δt = t + Δt := by push_cast; ring
  have htm : ((i - 1 : ℤ) : ℝ) * Δt = t - Δt := by push_cast; ring
  have hxp : ((j + 1 : ℤ) : ℝ) * Δx = x + Δx := by push_cast; ring
  have hxm : ((j - 1 : ℤ) : ℝ) * Δx = x - Δx := by push_cast; ring
  simp only [htp, htm, hxp, hxm]
  have hd1 : HasFDerivAt (fun y : E ↦ Ld (y, u (t + Δt, x), u (t, x + Δx), u (t + Δt, x + Δx)))
      ((fderiv ℝ Ld (u (t, x), u (t + Δt, x), u (t, x + Δx), u (t + Δt, x + Δx))).comp
        ((ContinuousLinearMap.id ℝ E).prod 0)) (u (t, x)) := by
    have hL := (hLd.differentiable one_ne_zero
      (u (t, x), u (t + Δt, x), u (t, x + Δx), u (t + Δt, x + Δx))).hasFDerivAt
    have hp : HasFDerivAt
        (fun y : E ↦ (y, u (t + Δt, x), u (t, x + Δx), u (t + Δt, x + Δx)))
        ((ContinuousLinearMap.id ℝ E).prod 0) (u (t, x)) :=
      (hasFDerivAt_id (u (t, x))).prodMk (hasFDerivAt_const _ (u (t, x)))
    exact hL.comp (u (t, x)) hp
  have hd2 : HasFDerivAt
      (fun y : E ↦ Ld (u (t - Δt, x), y, u (t - Δt, x + Δx), u (t, x + Δx)))
      ((fderiv ℝ Ld (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx), u (t, x + Δx))).comp
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0))) (u (t, x)) := by
    have hL := (hLd.differentiable one_ne_zero
      (u (t - Δt, x), u (t, x), u (t - Δt, x + Δx), u (t, x + Δx))).hasFDerivAt
    have hp : HasFDerivAt
        (fun y : E ↦ (u (t - Δt, x), y, u (t - Δt, x + Δx), u (t, x + Δx)))
        ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)) (u (t, x)) :=
      (hasFDerivAt_const _ (u (t, x))).prodMk
        ((hasFDerivAt_id (u (t, x))).prodMk (hasFDerivAt_const _ (u (t, x))))
    exact hL.comp (u (t, x)) hp
  have hd3 : HasFDerivAt
      (fun y : E ↦ Ld (u (t, x - Δx), u (t + Δt, x - Δx), y, u (t + Δt, x)))
      ((fderiv ℝ Ld (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x), u (t + Δt, x))).comp
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
          ((ContinuousLinearMap.id ℝ E).prod 0)))) (u (t, x)) := by
    have hL := (hLd.differentiable one_ne_zero
      (u (t, x - Δx), u (t + Δt, x - Δx), u (t, x), u (t + Δt, x))).hasFDerivAt
    have hp : HasFDerivAt
        (fun y : E ↦ (u (t, x - Δx), u (t + Δt, x - Δx), y, u (t + Δt, x)))
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
          ((ContinuousLinearMap.id ℝ E).prod 0))) (u (t, x)) :=
      (hasFDerivAt_const _ (u (t, x))).prodMk
        ((hasFDerivAt_const _ (u (t, x))).prodMk
          ((hasFDerivAt_id (u (t, x))).prodMk (hasFDerivAt_const _ (u (t, x)))))
    exact hL.comp (u (t, x)) hp
  have hd4 : HasFDerivAt
      (fun y : E ↦ Ld (u (t - Δt, x - Δx), u (t, x - Δx), u (t - Δt, x), y))
      ((fderiv ℝ Ld (u (t - Δt, x - Δx), u (t, x - Δx), u (t - Δt, x), u (t, x))).comp
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
          ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))))) (u (t, x)) := by
    have hL := (hLd.differentiable one_ne_zero
      (u (t - Δt, x - Δx), u (t, x - Δx), u (t - Δt, x), u (t, x))).hasFDerivAt
    have hp : HasFDerivAt
        (fun y : E ↦ (u (t - Δt, x - Δx), u (t, x - Δx), u (t - Δt, x), y))
        ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
          ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))) (u (t, x)) :=
      (hasFDerivAt_const _ (u (t, x))).prodMk
        ((hasFDerivAt_const _ (u (t, x))).prodMk
          ((hasFDerivAt_const _ (u (t, x))).prodMk (hasFDerivAt_id (u (t, x)))))
    exact hL.comp (u (t, x)) hp
  exact (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).fderiv

private lemma fin2_ext_eq {α : Type*} (f g : Fin 2 → α) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  ext k
  fin_cases k
  · exact h0
  · exact h1

private lemma fin2_cases_eq_iff {α : Type*} (a₀ b₀ a₁ b₁ : α) :
    (Fin.cases a₀ (fun _ ↦ b₀) : Fin 2 → α) = Fin.cases a₁ (fun _ ↦ b₁) ↔
      a₀ = a₁ ∧ b₀ = b₁ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma cellVertex_fin2_apply (a b : ℕ) (b₀ b₁ : Bool) :
    cellVertex (n := 1) (Fin.cases a (fun _ : Fin 1 ↦ b))
        (Fin.cases b₀ (fun _ : Fin 1 ↦ b₁)) =
      Fin.cases (a + if b₀ then 1 else 0) (fun _ ↦ b + if b₁ then 1 else 0) :=
  fin2_ext_eq _ _ rfl rfl

private lemma incidentCells_fin2_eq (N₀ N₁ i j : ℕ) (hi0 : 0 < i) (hiN : i < N₀)
    (hj0 : 0 < j) (hjN : j < N₁) :
    let N : Fin 2 → ℕ := Fin.cases N₀ fun _ ↦ N₁
    let v : Fin 2 → ℕ := Fin.cases i fun _ ↦ j
    let l₀ : Fin 2 → ℕ := Fin.cases i fun _ ↦ j
    let l₁ : Fin 2 → ℕ := Fin.cases (i - 1) fun _ ↦ j
    let l₂ : Fin 2 → ℕ := Fin.cases i fun _ ↦ j - 1
    let l₃ : Fin 2 → ℕ := Fin.cases (i - 1) fun _ ↦ j - 1
    incidentCells N v = {l₀, l₁, l₂, l₃} ∧
      l₀ ≠ l₁ ∧ l₀ ≠ l₂ ∧ l₀ ≠ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := by
  intro N v l₀ l₁ l₂ l₃
  have hinc : incidentCells N v = {l₀, l₁, l₂, l₃} := by
    ext l
    rw [mem_incidentCells_iff, mem_cellIndices_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, ε, hε⟩
      have hv0 : l 0 + (if ε 0 then 1 else 0) = i := congrFun hε 0
      have hv1 : l 1 + (if ε 1 then 1 else 0) = j := congrFun hε 1
      have hl_eq : l = Fin.cases (l 0) (fun _ ↦ l 1) := fin2_ext_eq _ _ rfl rfl
      rw [hl_eq]
      cases h0 : ε 0 <;> cases h1 : ε 1
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero, h1] at hv0 hv1
        rw [hv0, hv1]; exact Or.inl rfl
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, add_zero, h1] at hv0 hv1
        have hl1 : l 1 = j - 1 := by omega
        rw [hv0, hl1]; exact Or.inr (Or.inr (Or.inl rfl))
      · simp only [h0, ↓reduceIte, h1, Bool.false_eq_true, add_zero] at hv0 hv1
        have hl0 : l 0 = i - 1 := by omega
        rw [hl0, hv1]; exact Or.inr (Or.inl rfl)
      · simp only [h0, ↓reduceIte, h1] at hv0 hv1
        have hl0 : l 0 = i - 1 := by omega
        have hl1 : l 1 = j - 1 := by omega
        rw [hl0, hl1]; exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨fun r ↦ by fin_cases r <;> [exact hiN; exact hjN],
          Fin.cases false (fun _ ↦ false), fin2_ext_eq _ _ rfl rfl⟩
      · exact ⟨fun r ↦ by fin_cases r <;>
          [exact lt_of_le_of_lt (Nat.sub_le _ _) hiN; exact hjN],
          Fin.cases true (fun _ ↦ false),
          fin2_ext_eq _ _ (by change i - 1 + 1 = i; omega) rfl⟩
      · exact ⟨fun r ↦ by fin_cases r <;>
          [exact hiN; exact lt_of_le_of_lt (Nat.sub_le _ _) hjN],
          Fin.cases false (fun _ ↦ true),
          fin2_ext_eq _ _ rfl (by change j - 1 + 1 = j; omega)⟩
      · exact ⟨fun r ↦ by fin_cases r <;>
          [exact lt_of_le_of_lt (Nat.sub_le _ _) hiN; exact lt_of_le_of_lt (Nat.sub_le _ _) hjN],
          Fin.cases true (fun _ ↦ true),
          fin2_ext_eq _ _ (by change i - 1 + 1 = i; omega) (by change j - 1 + 1 = j; omega)⟩
  refine ⟨hinc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [fin2_cases_eq_iff] at h; omega
  · intro h; rw [fin2_cases_eq_iff] at h; omega
  · intro h; rw [fin2_cases_eq_iff] at h; omega
  · intro h; rw [fin2_cases_eq_iff] at h; omega
  · intro h; rw [fin2_cases_eq_iff] at h; omega
  · intro h; rw [fin2_cases_eq_iff] at h; omega

/-- Equivalence between `generalDEL` on a 2D mesh (`N 0 = N₀, N 1 = N₁`) with a 3-point
autonomous Lagrangian and `del3ptStencil` at any interior node `v`. -/
theorem generalDEL_threePoint_eq_del3ptStencil (N₀ N₁ : ℕ) (Ld : E × E × E → ℝ)
    (U : (Fin 2 → ℕ) → E) (i j : ℕ) (hi0 : 0 < i) (hiN : i < N₀) (hj0 : 0 < j) (hjN : j < N₁) :
    let N : Fin 2 → ℕ := Fin.cases N₀ fun _ ↦ N₁
    let v : Fin 2 → ℕ := Fin.cases i fun _ ↦ j
    let LdCell : (Fin 2 → ℕ) → ((Fin 2 → Bool) → E) → ℝ := fun _ w ↦
      Ld (w (Fin.cases false fun _ ↦ false),
          w (Fin.cases true fun _ ↦ false),
          w (Fin.cases false fun _ ↦ true))
    generalDEL N LdCell U v =
      del3ptStencil Ld (fun i' j' ↦ U (Fin.cases i'.toNat fun _ ↦ j'.toNat)) i j := by
  intro N v LdCell
  let l₀ : Fin 2 → ℕ := Fin.cases i fun _ ↦ j
  let l₁ : Fin 2 → ℕ := Fin.cases (i - 1) fun _ ↦ j
  let l₂ : Fin 2 → ℕ := Fin.cases i fun _ ↦ j - 1
  let l₃ : Fin 2 → ℕ := Fin.cases (i - 1) fun _ ↦ j - 1
  obtain ⟨hinc, hne01, hne02, hne03, hne12, hne13, hne23⟩ :=
    incidentCells_fin2_eq N₀ N₁ i j hi0 hiN hj0 hjN
  have hip : ((i : ℤ) + 1).toNat = i + 1 := by omega
  have him : ((i : ℤ) - 1).toNat = i - 1 := by omega
  have hjp : ((j : ℤ) + 1).toNat = j + 1 := by omega
  have hjm : ((j : ℤ) - 1).toNat = j - 1 := by omega
  have hi0' : (i : ℤ).toNat = i := Int.toNat_natCast i
  have hj0' : (j : ℤ).toNat = j := Int.toNat_natCast j
  have hsum_fn : (fun y : E ↦ ∑ l ∈ incidentCells N v,
        LdCell l (fun ε ↦ if cellVertex l ε = v then y else U (cellVertex l ε))) =
      fun y ↦
        (Ld (y, U (Fin.cases (i + 1) fun _ ↦ j), U (Fin.cases i fun _ ↦ j + 1)) +
          Ld (U (Fin.cases (i - 1) fun _ ↦ j), y, U (Fin.cases (i - 1) fun _ ↦ j + 1)) +
          Ld (U (Fin.cases i fun _ ↦ j - 1), U (Fin.cases (i + 1) fun _ ↦ j - 1), y)) +
          LdCell l₃ (fun ε ↦ U (cellVertex l₃ ε)) := by
    ext y
    rw [hinc, Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
    have h0 : LdCell l₀ (fun ε ↦ if cellVertex l₀ ε = v then y else U (cellVertex l₀ ε)) =
        Ld (y, U (Fin.cases (i + 1) fun _ ↦ j), U (Fin.cases i fun _ ↦ j + 1)) := by
      dsimp only [LdCell, l₀, v]
      rw [cellVertex_fin2_apply, cellVertex_fin2_apply, cellVertex_fin2_apply]
      simp [fin2_cases_eq_iff]
    have h1 : LdCell l₁ (fun ε ↦ if cellVertex l₁ ε = v then y else U (cellVertex l₁ ε)) =
        Ld (U (Fin.cases (i - 1) fun _ ↦ j), y, U (Fin.cases (i - 1) fun _ ↦ j + 1)) := by
      dsimp only [LdCell, l₁, v]
      rw [cellVertex_fin2_apply, cellVertex_fin2_apply, cellVertex_fin2_apply]
      simp [fin2_cases_eq_iff, show i - 1 + 1 = i by omega, show ¬ i - 1 = i by omega]
    have h2 : LdCell l₂ (fun ε ↦ if cellVertex l₂ ε = v then y else U (cellVertex l₂ ε)) =
        Ld (U (Fin.cases i fun _ ↦ j - 1), U (Fin.cases (i + 1) fun _ ↦ j - 1), y) := by
      dsimp only [LdCell, l₂, v]
      rw [cellVertex_fin2_apply, cellVertex_fin2_apply, cellVertex_fin2_apply]
      simp [fin2_cases_eq_iff, show j - 1 + 1 = j by omega, show ¬ j - 1 = j by omega]
    have h3 : LdCell l₃ (fun ε ↦ if cellVertex l₃ ε = v then y else U (cellVertex l₃ ε)) =
        LdCell l₃ (fun ε ↦ U (cellVertex l₃ ε)) := by
      dsimp only [LdCell, l₃, v]
      rw [cellVertex_fin2_apply, cellVertex_fin2_apply, cellVertex_fin2_apply]
      simp [fin2_cases_eq_iff, show ¬ i - 1 = i by omega, show ¬ j - 1 = j by omega]
    rw [h0, h1, h2, h3]
    ring
  rw [generalDEL_def, del3ptStencil_def, hsum_fn, fderiv_add_const]
  simp only [hip, him, hjp, hjm, hi0', hj0']
  rfl

/-- Equivalence between `generalDEL` on a 2D mesh (`N 0 = N₀, N 1 = N₁`) with a 4-point
autonomous Lagrangian and `del4ptStencil` at any interior node `v`. -/
theorem generalDEL_fourPoint_eq_del4ptStencil (N₀ N₁ : ℕ) (Ld : E × E × E × E → ℝ)
    (U : (Fin 2 → ℕ) → E) (i j : ℕ) (hi0 : 0 < i) (hiN : i < N₀) (hj0 : 0 < j) (hjN : j < N₁) :
    let N : Fin 2 → ℕ := Fin.cases N₀ fun _ ↦ N₁
    let v : Fin 2 → ℕ := Fin.cases i fun _ ↦ j
    let LdCell : (Fin 2 → ℕ) → ((Fin 2 → Bool) → E) → ℝ := fun _ w ↦
      Ld (w (Fin.cases false fun _ ↦ false),
          w (Fin.cases true fun _ ↦ false),
          w (Fin.cases false fun _ ↦ true),
          w (Fin.cases true fun _ ↦ true))
    generalDEL N LdCell U v =
      del4ptStencil Ld (fun i' j' ↦ U (Fin.cases i'.toNat fun _ ↦ j'.toNat)) i j := by
  intro N v LdCell
  let l₀ : Fin 2 → ℕ := Fin.cases i fun _ ↦ j
  let l₁ : Fin 2 → ℕ := Fin.cases (i - 1) fun _ ↦ j
  let l₂ : Fin 2 → ℕ := Fin.cases i fun _ ↦ j - 1
  let l₃ : Fin 2 → ℕ := Fin.cases (i - 1) fun _ ↦ j - 1
  obtain ⟨hinc, hne01, hne02, hne03, hne12, hne13, hne23⟩ :=
    incidentCells_fin2_eq N₀ N₁ i j hi0 hiN hj0 hjN
  have hip : ((i : ℤ) + 1).toNat = i + 1 := by omega
  have him : ((i : ℤ) - 1).toNat = i - 1 := by omega
  have hjp : ((j : ℤ) + 1).toNat = j + 1 := by omega
  have hjm : ((j : ℤ) - 1).toNat = j - 1 := by omega
  have hi0' : (i : ℤ).toNat = i := Int.toNat_natCast i
  have hj0' : (j : ℤ).toNat = j := Int.toNat_natCast j
  rw [generalDEL_def, del4ptStencil_def]
  congr 1
  · ext y
    rw [hinc, Finset.sum_insert (by simp [hne01, hne02, hne03]),
      Finset.sum_insert (by simp [hne12, hne13]),
      Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
    have h0 : LdCell l₀ (fun ε ↦ if cellVertex l₀ ε = v then y else U (cellVertex l₀ ε)) =
        Ld (y, U (Fin.cases (i + 1) fun _ ↦ j), U (Fin.cases i fun _ ↦ j + 1),
          U (Fin.cases (i + 1) fun _ ↦ j + 1)) := by
      dsimp only [LdCell, l₀, v]
      rw [cellVertex_fin2_apply, cellVertex_fin2_apply, cellVertex_fin2_apply,
        cellVertex_fin2_apply]
      simp [fin2_cases_eq_iff]
    have h1 : LdCell l₁ (fun ε ↦ if cellVertex l₁ ε = v then y else U (cellVertex l₁ ε)) =
        Ld (U (Fin.cases (i - 1) fun _ ↦ j), y, U (Fin.cases (i - 1) fun _ ↦ j + 1),
          U (Fin.cases i fun _ ↦ j + 1)) := by
      dsimp only [LdCell, l₁, v]
      rw [cellVertex_fin2_apply, cellVertex_fin2_apply, cellVertex_fin2_apply,
        cellVertex_fin2_apply]
      simp [fin2_cases_eq_iff, show i - 1 + 1 = i by omega, show ¬ i - 1 = i by omega]
    have h2 : LdCell l₂ (fun ε ↦ if cellVertex l₂ ε = v then y else U (cellVertex l₂ ε)) =
        Ld (U (Fin.cases i fun _ ↦ j - 1), U (Fin.cases (i + 1) fun _ ↦ j - 1), y,
          U (Fin.cases (i + 1) fun _ ↦ j)) := by
      dsimp only [LdCell, l₂, v]
      rw [cellVertex_fin2_apply, cellVertex_fin2_apply, cellVertex_fin2_apply,
        cellVertex_fin2_apply]
      simp [fin2_cases_eq_iff, show j - 1 + 1 = j by omega, show ¬ j - 1 = j by omega]
    have h3 : LdCell l₃ (fun ε ↦ if cellVertex l₃ ε = v then y else U (cellVertex l₃ ε)) =
        Ld (U (Fin.cases (i - 1) fun _ ↦ j - 1), U (Fin.cases i fun _ ↦ j - 1),
          U (Fin.cases (i - 1) fun _ ↦ j), y) := by
      dsimp only [LdCell, l₃, v]
      rw [cellVertex_fin2_apply, cellVertex_fin2_apply, cellVertex_fin2_apply,
        cellVertex_fin2_apply]
      simp [fin2_cases_eq_iff, show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega,
        show ¬ i - 1 = i by omega, show ¬ j - 1 = j by omega]
    rw [h0, h1, h2, h3]
    simp only [hip, him, hjp, hjm, hi0', hj0']
    ring

end DiscreteStencils

end Papers.arxiv_2308_05082
