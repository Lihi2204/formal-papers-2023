module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.SpatialSliceDEL

import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Block-Tridiagonal Mixed Second Derivative `Λ` (Dirichlet and Periodic)

This module formalizes the block-tridiagonal mixed second derivative
`Λ = ∂² L_{Δx}^{Δt} / (∂U^i ∂U^{i+1})` for 4-point spatial-slice Lagrangians under Dirichlet
and periodic spatial boundary conditions (`Appendix.tex`, `rem:periodicBD`, `eq:ABCLambda`).

## Main declarations

- `Papers.arxiv_2308_05082.periodicNext`, `Papers.arxiv_2308_05082.periodicPrev`,
  `Papers.arxiv_2308_05082.periodicSliceLd4pt`: cyclic grid shifts and periodic slice Lagrangian.
- `Papers.arxiv_2308_05082.lambdaBlockA`, `Papers.arxiv_2308_05082.lambdaBlockB`,
  `Papers.arxiv_2308_05082.lambdaBlockC`: block entries `A_j, B_j, C_j` of `Λ` (`eq:ABCLambda`).
- `Papers.arxiv_2308_05082.mixedSliceHessianDirichlet`,
  `Papers.arxiv_2308_05082.mixedSliceHessianDirichlet_apply_single`,
  `Papers.arxiv_2308_05082.mixedSliceHessianDirichlet_diag`,
  `Papers.arxiv_2308_05082.mixedSliceHessianDirichlet_superdiag`,
  `Papers.arxiv_2308_05082.mixedSliceHessianDirichlet_subdiag`,
  `Papers.arxiv_2308_05082.mixedSliceHessianDirichlet_off_tridiag`: Dirichlet block-tridiagonal
  structure (`Appendix.tex` lines 78–104).
- `Papers.arxiv_2308_05082.mixedSliceHessianPeriodic`,
  `Papers.arxiv_2308_05082.mixedSliceHessianPeriodic_apply_single`,
  `Papers.arxiv_2308_05082.mixedSliceHessianPeriodic_corner_zero_last`,
  `Papers.arxiv_2308_05082.mixedSliceHessianPeriodic_corner_last_zero`,
  `Papers.arxiv_2308_05082.mixedSliceHessianPeriodic_off_tridiag`: periodic cyclic
  block-tridiagonal structure including corners (`rem:periodicBD`, `Appendix.tex` lines 106–116).

## Source correspondence

* `Appendix.tex`: `rem:periodicBD` (`eq:ABCLambda`, lines 77–117).
* `VariationalPrinciples.tex`: `eq:rhoU` (block-tridiagonal sparsity of `Λ`).

## Formalization Notes

None.
-/

@[expose] public section

open ContinuousLinearMap

namespace Papers.arxiv_2308_05082

/-! ### 1. Shared Mixed Second-Derivative Helpers -/

private lemma hasFDerivAt_mixed_comp {F G Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Ld : Z → ℝ} (hLd : ContDiff ℝ 2 Ld) (c : Z)
    (P₀ : F →L[ℝ] Z) (P₁ : G →L[ℝ] Z) (U₀ : F) (U₁ : G) :
    HasFDerivAt (fun x : F ↦ fderiv ℝ (fun y : G ↦ Ld (c + P₀ x + P₁ y)) U₁)
      (((compL ℝ G Z ℝ).flip P₁).comp
        ((fderiv ℝ (fderiv ℝ Ld) (c + P₀ U₀ + P₁ U₁)).comp P₀)) U₀ := by
  have hinner : ∀ x : F, fderiv ℝ (fun y : G ↦ Ld (c + P₀ x + P₁ y)) U₁ =
      (fderiv ℝ Ld (c + P₀ x + P₁ U₁)).comp P₁ := fun x ↦
    ((hLd.differentiable two_ne_zero (c + P₀ x + P₁ U₁)).hasFDerivAt.comp U₁
      (((hasFDerivAt_const (c + P₀ x) U₁).add P₁.hasFDerivAt).congr_fderiv (zero_add P₁))).fderiv
  simp_rw [hinner]
  have hx : HasFDerivAt (fun x : F ↦ c + P₀ x + P₁ U₁) P₀ U₀ :=
    (((hasFDerivAt_const c U₀).add P₀.hasFDerivAt).add
      (hasFDerivAt_const (P₁ U₁) U₀)).congr_fderiv (by simp)
  have hL2 : HasFDerivAt (fderiv ℝ Ld) (fderiv ℝ (fderiv ℝ Ld) (c + P₀ U₀ + P₁ U₁))
      (c + P₀ U₀ + P₁ U₁) :=
    ((hLd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero _).hasFDerivAt
  exact ((compL ℝ G Z ℝ).flip P₁).hasFDerivAt.comp U₀ (hL2.comp U₀ hx)

private lemma fderiv_mixed_sum_apply {α F G Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (s : Finset α) {Ld : Z → ℝ} (hLd : ContDiff ℝ 2 Ld)
    (c : α → Z) (P₀ : α → F →L[ℝ] Z) (P₁ : α → G →L[ℝ] Z) (U₀ : F) (U₁ : G) (v : F) (w : G) :
    fderiv ℝ (fun x : F ↦ fderiv ℝ (fun y : G ↦ ∑ r ∈ s, Ld (c r + P₀ r x + P₁ r y)) U₁) U₀ v w =
      ∑ r ∈ s, fderiv ℝ (fderiv ℝ Ld) (c r + P₀ r U₀ + P₁ r U₁) (P₀ r v) (P₁ r w) := by
  have hinner : ∀ x : F, fderiv ℝ (fun y : G ↦ ∑ r ∈ s, Ld (c r + P₀ r x + P₁ r y)) U₁ =
      ∑ r ∈ s, fderiv ℝ (fun y : G ↦ Ld (c r + P₀ r x + P₁ r y)) U₁ := fun x ↦
    (HasFDerivAt.fun_sum fun r _ ↦ ((hLd.differentiable two_ne_zero _).comp U₁
      ((differentiableAt_const (c r + P₀ r x)).add (P₁ r).differentiableAt)).hasFDerivAt).fderiv
  simp_rw [hinner]
  rw [(HasFDerivAt.fun_sum fun r (_ : r ∈ s) ↦
    hasFDerivAt_mixed_comp hLd (c r) (P₀ r) (P₁ r) U₀ U₁).fderiv]
  simp only [sum_apply, comp_apply, flip_apply, compL_apply]

/-! ### 2. Block-Tridiagonal Mixed Second Derivative `Λ` (`rem:periodicBD`, `eq:ABCLambda`) -/

section BlockTridiagonalMixedHessian

/-- Cyclic forward shift `(j + 1) % N₁` on `Fin N₁` for periodic spatial meshes. -/
def periodicNext {N₁ : ℕ} (j : Fin N₁) : Fin N₁ :=
  ⟨(j.1 + 1) % N₁, Nat.mod_lt _ (Nat.zero_le j.1 |>.trans_lt j.isLt)⟩

theorem periodicNext_def {N₁ : ℕ} (j : Fin N₁) :
    periodicNext j = ⟨(j.1 + 1) % N₁, Nat.mod_lt _ (Nat.zero_le j.1 |>.trans_lt j.isLt)⟩ := rfl

/-- Cyclic backward shift `(j + N₁ - 1) % N₁` on `Fin N₁` for periodic spatial meshes. -/
def periodicPrev {N₁ : ℕ} (j : Fin N₁) : Fin N₁ :=
  ⟨(j.1 + N₁ - 1) % N₁, Nat.mod_lt _ (Nat.zero_le j.1 |>.trans_lt j.isLt)⟩

theorem periodicPrev_def {N₁ : ℕ} (j : Fin N₁) :
    periodicPrev j = ⟨(j.1 + N₁ - 1) % N₁, Nat.mod_lt _ (Nat.zero_le j.1 |>.trans_lt j.isLt)⟩ :=
  rfl

@[simp, grind =]
theorem periodicNext_periodicPrev {N₁ : ℕ} (j : Fin N₁) : periodicNext (periodicPrev j) = j := by
  ext; simp only [periodicNext_def, periodicPrev_def]
  have hN : 0 < N₁ := Nat.zero_le j.1 |>.trans_lt j.isLt
  by_cases hj : j.1 = 0
  · simp [hj, Nat.mod_eq_of_lt (show N₁ - 1 < N₁ by omega), show N₁ - 1 + 1 = N₁ by omega]
  · rw [show j.1 + N₁ - 1 = (j.1 - 1) + N₁ by have := j.isLt; omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j.1 - 1 < N₁ by have := j.isLt; omega),
      show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.isLt]

@[simp, grind =]
theorem periodicPrev_periodicNext {N₁ : ℕ} (j : Fin N₁) : periodicPrev (periodicNext j) = j := by
  ext; simp only [periodicNext_def, periodicPrev_def]
  by_cases hj : j.1 + 1 < N₁
  · rw [Nat.mod_eq_of_lt hj, show j.1 + 1 + N₁ - 1 = j.1 + N₁ by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  · rw [show j.1 + 1 = N₁ by have := j.isLt; omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega)]; omega

private lemma periodicNext_eq_iff {N₁ : ℕ} (r j : Fin N₁) :
    periodicNext r = j ↔ r = periodicPrev j :=
  ⟨fun h ↦ by rw [← h, periodicPrev_periodicNext], fun h ↦ by rw [h, periodicNext_periodicPrev]⟩

private lemma periodic_neighbors_distinct {N₁ : ℕ} (hN₁ : 3 ≤ N₁) (j : Fin N₁) :
    periodicNext j ≠ j ∧ periodicPrev j ≠ j ∧ periodicNext j ≠ periodicPrev j := by
  have hnext : ∀ m : Fin N₁, periodicNext m ≠ m := fun m h ↦ by
    have hv := congrArg Fin.val h; simp only [periodicNext_def] at hv
    by_cases hm : m.1 + 1 < N₁
    · rw [Nat.mod_eq_of_lt hm] at hv; omega
    · rw [show m.1 + 1 = N₁ by have := m.isLt; omega, Nat.mod_self] at hv; omega
  refine ⟨hnext j, fun h ↦ hnext (periodicPrev j) (by rw [periodicNext_periodicPrev, h]),
    fun h ↦ ?_⟩
  have hv := congrArg Fin.val (congrArg periodicNext h)
  rw [periodicNext_periodicPrev] at hv; simp only [periodicNext_def] at hv
  by_cases hj1 : j.1 + 1 < N₁
  · rw [Nat.mod_eq_of_lt hj1] at hv
    by_cases hj2 : j.1 + 2 < N₁
    · rw [show j.1 + 1 + 1 = j.1 + 2 by omega, Nat.mod_eq_of_lt hj2] at hv; omega
    · rw [show j.1 + 1 + 1 = N₁ by omega, Nat.mod_self] at hv; omega
  · rw [show j.1 + 1 = N₁ by have := j.isLt; omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- Periodic two-slice 4-point discrete Lagrangian `L_{Δx}^{Δt}(U^i, U^{i+1}) =
∑_{j : Fin N₁} L_d(u^i_j, u^{i+1}_j, u^i_{(j+1) mod N₁}, u^{i+1}_{(j+1) mod N₁})`
(`rem:periodicBD`). -/
def periodicSliceLd4pt {E : Type*} (N₁ : ℕ) (Ld : E × E × E × E → ℝ) (U₀ U₁ : Fin N₁ → E) : ℝ :=
  ∑ j : Fin N₁, Ld (U₀ j, U₁ j, U₀ (periodicNext j), U₁ (periodicNext j))

theorem periodicSliceLd4pt_def {E : Type*} (N₁ : ℕ) (Ld : E × E × E × E → ℝ)
    (U₀ U₁ : Fin N₁ → E) :
    periodicSliceLd4pt N₁ Ld U₀ U₁ =
      ∑ j : Fin N₁, Ld (U₀ j, U₁ j, U₀ (periodicNext j), U₁ (periodicNext j)) := rfl

section NormedMixedHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Diagonal block `A_j` of the mixed Hessian `Λ` (`eq:ABCLambda`). -/
noncomputable def lambdaBlockA (Ld : E × E × E × E → ℝ)
    (u_i_jm1 u_ip1_jm1 u_ij u_ip1_j u_i_jp1 u_ip1_jp1 : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun x : E ↦
    fderiv ℝ (fun y : E ↦
      Ld (x, y, u_i_jp1, u_ip1_jp1) + Ld (u_i_jm1, u_ip1_jm1, x, y)) u_ip1_j) u_ij

theorem lambdaBlockA_def (Ld : E × E × E × E → ℝ)
    (u_i_jm1 u_ip1_jm1 u_ij u_ip1_j u_i_jp1 u_ip1_jp1 : E) :
    lambdaBlockA Ld u_i_jm1 u_ip1_jm1 u_ij u_ip1_j u_i_jp1 u_ip1_jp1 =
      fderiv ℝ (fun x : E ↦ fderiv ℝ (fun y : E ↦
        Ld (x, y, u_i_jp1, u_ip1_jp1) + Ld (u_i_jm1, u_ip1_jm1, x, y)) u_ip1_j) u_ij := rfl

/-- Superdiagonal block `B_j` of the mixed Hessian `Λ` (`eq:ABCLambda`). -/
noncomputable def lambdaBlockB (Ld : E × E × E × E → ℝ)
    (u_ij u_ip1_j u_i_jp1 u_ip1_jp1 : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun x : E ↦ fderiv ℝ (fun y : E ↦ Ld (x, u_ip1_j, u_i_jp1, y)) u_ip1_jp1) u_ij

theorem lambdaBlockB_def (Ld : E × E × E × E → ℝ) (u_ij u_ip1_j u_i_jp1 u_ip1_jp1 : E) :
    lambdaBlockB Ld u_ij u_ip1_j u_i_jp1 u_ip1_jp1 =
      fderiv ℝ (fun x : E ↦ fderiv ℝ (fun y : E ↦ Ld (x, u_ip1_j, u_i_jp1, y)) u_ip1_jp1) u_ij :=
  rfl

/-- Subdiagonal block `C_j` of the mixed Hessian `Λ` (`eq:ABCLambda`). -/
noncomputable def lambdaBlockC (Ld : E × E × E × E → ℝ)
    (u_i_jm1 u_ip1_jm1 u_ij u_ip1_j : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun x : E ↦ fderiv ℝ (fun y : E ↦ Ld (u_i_jm1, y, x, u_ip1_j)) u_ip1_jm1) u_ij

theorem lambdaBlockC_def (Ld : E × E × E × E → ℝ) (u_i_jm1 u_ip1_jm1 u_ij u_ip1_j : E) :
    lambdaBlockC Ld u_i_jm1 u_ip1_jm1 u_ij u_ip1_j =
      fderiv ℝ (fun x : E ↦ fderiv ℝ (fun y : E ↦ Ld (u_i_jm1, y, x, u_ip1_j)) u_ip1_jm1) u_ij :=
  rfl

private lemma lambdaBlockB_eq_sndFDeriv {Ld : E × E × E × E → ℝ} (hLd : ContDiff ℝ 2 Ld)
    (z₁ z₂ z₃ z₄ v w : E) :
    lambdaBlockB Ld z₁ z₂ z₃ z₄ v w =
      fderiv ℝ (fderiv ℝ Ld) (z₁, z₂, z₃, z₄) (v, 0, 0, 0) (0, 0, 0, w) := by
  let P₀ : E →L[ℝ] E × E × E × E := (ContinuousLinearMap.id ℝ E).prod 0
  let P₁ : E →L[ℝ] E × E × E × E :=
    (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))
  have h := hasFDerivAt_mixed_comp hLd ((0 : E), z₂, z₃, (0 : E)) P₀ P₁ z₁ z₄
  have hfn : (fun x : E ↦ fderiv ℝ (fun y : E ↦ Ld (((0 : E), z₂, z₃, (0 : E)) + P₀ x + P₁ y)) z₄) =
      fun x : E ↦ fderiv ℝ (fun y : E ↦ Ld (x, z₂, z₃, y)) z₄ := by
    ext x w'; congr 2; ext y; simp [P₀, P₁]
  rw [lambdaBlockB_def, ← hfn, h.fderiv,
    show ((0 : E), z₂, z₃, (0 : E)) + P₀ z₁ + P₁ z₄ = (z₁, z₂, z₃, z₄) by simp [P₀, P₁]]; rfl

private lemma lambdaBlockC_eq_sndFDeriv {Ld : E × E × E × E → ℝ} (hLd : ContDiff ℝ 2 Ld)
    (z₁ z₂ z₃ z₄ v w : E) :
    lambdaBlockC Ld z₁ z₂ z₃ z₄ v w =
      fderiv ℝ (fderiv ℝ Ld) (z₁, z₂, z₃, z₄) (0, 0, v, 0) (0, w, 0, 0) := by
  let P₀ : E →L[ℝ] E × E × E × E :=
    (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0))
  let P₁ : E →L[ℝ] E × E × E × E := (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
  have h := hasFDerivAt_mixed_comp hLd (z₁, (0 : E), (0 : E), z₄) P₀ P₁ z₃ z₂
  have hfn : (fun x : E ↦ fderiv ℝ (fun y : E ↦ Ld ((z₁, (0 : E), (0 : E), z₄) + P₀ x + P₁ y)) z₂) =
      fun x : E ↦ fderiv ℝ (fun y : E ↦ Ld (z₁, y, x, z₄)) z₂ := by
    ext x w'; congr 2; ext y; simp [P₀, P₁]
  rw [lambdaBlockC_def, ← hfn, h.fderiv,
    show (z₁, (0 : E), (0 : E), z₄) + P₀ z₃ + P₁ z₂ = (z₁, z₂, z₃, z₄) by simp [P₀, P₁]]; rfl

private lemma lambdaBlockA_eq_sndFDeriv {Ld : E × E × E × E → ℝ} (hLd : ContDiff ℝ 2 Ld)
    (u_i_jm1 u_ip1_jm1 u_ij u_ip1_j u_i_jp1 u_ip1_jp1 v w : E) :
    lambdaBlockA Ld u_i_jm1 u_ip1_jm1 u_ij u_ip1_j u_i_jp1 u_ip1_jp1 v w =
      fderiv ℝ (fderiv ℝ Ld) (u_ij, u_ip1_j, u_i_jp1, u_ip1_jp1) (v, 0, 0, 0) (0, w, 0, 0) +
        fderiv ℝ (fderiv ℝ Ld) (u_i_jm1, u_ip1_jm1, u_ij, u_ip1_j) (0, 0, v, 0) (0, 0, 0, w) := by
  let c : Bool → E × E × E × E := fun b ↦
    if b then ((0 : E), (0 : E), u_i_jp1, u_ip1_jp1) else (u_i_jm1, u_ip1_jm1, (0 : E), (0 : E))
  let P₀ : Bool → E →L[ℝ] E × E × E × E := fun b ↦
    if b then (ContinuousLinearMap.id ℝ E).prod 0
    else (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0))
  let P₁ : Bool → E →L[ℝ] E × E × E × E := fun b ↦
    if b then (0 : E →L[ℝ] E).prod ((ContinuousLinearMap.id ℝ E).prod 0)
    else (0 : E →L[ℝ] E).prod ((0 : E →L[ℝ] E).prod
      ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)))
  have h := fderiv_mixed_sum_apply ({true, false} : Finset Bool) hLd c P₀ P₁ u_ij u_ip1_j v w
  rw [Finset.sum_pair (by decide)] at h
  have hfn : (fun x : E ↦ fderiv ℝ (fun y : E ↦
        ∑ r ∈ ({true, false} : Finset Bool), Ld (c r + P₀ r x + P₁ r y)) u_ip1_j) =
      fun x : E ↦ fderiv ℝ (fun y : E ↦
        Ld (x, y, u_i_jp1, u_ip1_jp1) + Ld (u_i_jm1, u_ip1_jm1, x, y)) u_ip1_j := by
    ext x w'; congr 2; ext y; rw [Finset.sum_pair (by decide)]; simp [c, P₀, P₁]
  rw [lambdaBlockA_def, ← hfn, h,
    show c true + P₀ true u_ij + P₁ true u_ip1_j =
      (u_ij, u_ip1_j, u_i_jp1, u_ip1_jp1) by simp [c, P₀, P₁],
    show c false + P₀ false u_ij + P₁ false u_ip1_j =
      (u_i_jm1, u_ip1_jm1, u_ij, u_ip1_j) by simp [c, P₀, P₁]]; rfl

/-- Mixed second derivative operator `Λ = ∂² L_{Δx}^{Δt} / (∂U^i ∂U^{i+1})` for Dirichlet boundary
conditions on `Fin (N₁ - 1) → E` (`rem:periodicBD`, `eq:rhoU`). -/
noncomputable def mixedSliceHessianDirichlet (N₁ : ℕ) (u₀ uN : E) (Ld : E × E × E × E → ℝ)
    (U₀ U₁ : Fin (N₁ - 1) → E) : (Fin (N₁ - 1) → E) →L[ℝ] (Fin (N₁ - 1) → E) →L[ℝ] ℝ :=
  fderiv ℝ (fun U_prev ↦ fderiv ℝ (fun U_next ↦ spatialSliceLd4pt N₁ u₀ uN Ld U_prev U_next) U₁) U₀

theorem mixedSliceHessianDirichlet_def (N₁ : ℕ) (u₀ uN : E) (Ld : E × E × E × E → ℝ)
    (U₀ U₁ : Fin (N₁ - 1) → E) :
    mixedSliceHessianDirichlet N₁ u₀ uN Ld U₀ U₁ = fderiv ℝ
      (fun U_prev ↦ fderiv ℝ (fun U_next ↦ spatialSliceLd4pt N₁ u₀ uN Ld U_prev U_next) U₁) U₀ :=
  rfl

private lemma dirichletP₀_single {N₁ : ℕ} (r : ℕ) (j : Fin (N₁ - 1)) (v : E) :
    ((spatialGridProjCLM N₁ r).prod
      ((0 : (Fin (N₁ - 1) → E) →L[ℝ] E).prod ((spatialGridProjCLM N₁ (r + 1)).prod 0)))
      (Pi.single j v : Fin (N₁ - 1) → E) =
    (if r = j.1 + 1 then v else 0, (0 : E), if r + 1 = j.1 + 1 then v else 0, (0 : E)) := by
  simp only [ContinuousLinearMap.prod_apply, zero_apply, spatialGridProjCLM_single]

private lemma dirichletP₁_single {N₁ : ℕ} (r : ℕ) (k : Fin (N₁ - 1)) (w : E) :
    ((0 : (Fin (N₁ - 1) → E) →L[ℝ] E).prod
      ((spatialGridProjCLM N₁ r).prod
        ((0 : (Fin (N₁ - 1) → E) →L[ℝ] E).prod (spatialGridProjCLM N₁ (r + 1)))))
      (Pi.single k w : Fin (N₁ - 1) → E) =
    ((0 : E), if r = k.1 + 1 then w else 0, (0 : E), if r + 1 = k.1 + 1 then w else 0) := by
  simp only [ContinuousLinearMap.prod_apply, zero_apply, spatialGridProjCLM_single]

/-- **Dirichlet Block-Tridiagonal Structure of `Λ` (`rem:periodicBD`, `Appendix.tex`
lines 78–104):**
Evaluating `mixedSliceHessianDirichlet N₁ u₀ uN Ld U₀ U₁` on `(Pi.single j v)` and `(Pi.single k w)`
gives `lambdaBlockA` when `k = j`, `lambdaBlockB` when `k.1 = j.1 + 1`, `lambdaBlockC` when
`j.1 = k.1 + 1`, and `0` on all off-tridiagonal entries. -/
theorem mixedSliceHessianDirichlet_apply_single {N₁ : ℕ} (u₀ uN : E)
    {Ld : E × E × E × E → ℝ} (hLd : ContDiff ℝ 2 Ld)
    (U₀ U₁ : Fin (N₁ - 1) → E) (j k : Fin (N₁ - 1)) (v w : E) :
    let ext₀ := spatialGridExt N₁ u₀ uN U₀
    let ext₁ := spatialGridExt N₁ u₀ uN U₁
    mixedSliceHessianDirichlet N₁ u₀ uN Ld U₀ U₁
        (Pi.single j v : Fin (N₁ - 1) → E) (Pi.single k w : Fin (N₁ - 1) → E) =
      if k = j then
        lambdaBlockA Ld (ext₀ j.1) (ext₁ j.1) (ext₀ (j.1 + 1)) (ext₁ (j.1 + 1))
          (ext₀ (j.1 + 2)) (ext₁ (j.1 + 2)) v w
      else if k.1 = j.1 + 1 then
        lambdaBlockB Ld (ext₀ (j.1 + 1)) (ext₁ (j.1 + 1)) (ext₀ (j.1 + 2)) (ext₁ (j.1 + 2)) v w
      else if j.1 = k.1 + 1 then
        lambdaBlockC Ld (ext₀ j.1) (ext₁ j.1) (ext₀ (j.1 + 1)) (ext₁ (j.1 + 1)) v w
      else 0 := by
  intro ext₀ ext₁
  let c : ℕ → E × E × E × E := fun r ↦
    (spatialGridConst N₁ u₀ uN r, spatialGridConst N₁ u₀ uN r,
     spatialGridConst N₁ u₀ uN (r + 1), spatialGridConst N₁ u₀ uN (r + 1))
  let P₀ : ℕ → (Fin (N₁ - 1) → E) →L[ℝ] E × E × E × E := fun r ↦
    (spatialGridProjCLM N₁ r).prod
      ((0 : (Fin (N₁ - 1) → E) →L[ℝ] E).prod ((spatialGridProjCLM N₁ (r + 1)).prod 0))
  let P₁ : ℕ → (Fin (N₁ - 1) → E) →L[ℝ] E × E × E × E := fun r ↦
    (0 : (Fin (N₁ - 1) → E) →L[ℝ] E).prod
      ((spatialGridProjCLM N₁ r).prod
        ((0 : (Fin (N₁ - 1) → E) →L[ℝ] E).prod (spatialGridProjCLM N₁ (r + 1))))
  have hcell : ∀ r : ℕ, ∀ X Y : Fin (N₁ - 1) → E, c r + P₀ r X + P₁ r Y =
      (spatialGridExt N₁ u₀ uN X r, spatialGridExt N₁ u₀ uN Y r,
       spatialGridExt N₁ u₀ uN X (r + 1), spatialGridExt N₁ u₀ uN Y (r + 1)) := by
    intro r X Y; ext <;> simp [c, P₀, P₁, spatialGridExt_eq_const_add_proj]
  have hslice : ∀ X Y : Fin (N₁ - 1) → E,
      spatialSliceLd4pt N₁ u₀ uN Ld X Y = ∑ r ∈ Finset.range N₁, Ld (c r + P₀ r X + P₁ r Y) :=
    fun X Y ↦ by rw [spatialSliceLd4pt_def]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hcell]
  rw [mixedSliceHessianDirichlet_def]; simp_rw [hslice]
  rw [fderiv_mixed_sum_apply (Finset.range N₁) hLd c P₀ P₁ U₀ U₁
    (Pi.single j v : Fin (N₁ - 1) → E) (Pi.single k w : Fin (N₁ - 1) → E)]
  simp_rw [fun r ↦ hcell r U₀ U₁]
  have hpair_sub : {j.1 + 1, j.1} ⊆ Finset.range N₁ := fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hr0
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hr0]; exact Finset.mem_range.mpr (by omega)
  have hvanish_outside : ∀ r ∈ Finset.range N₁, r ∉ ({j.1 + 1, j.1} : Finset ℕ) →
      fderiv ℝ (fderiv ℝ Ld) (ext₀ r, ext₁ r, ext₀ (r + 1), ext₁ (r + 1))
        (P₀ r (Pi.single j v : Fin (N₁ - 1) → E))
        (P₁ r (Pi.single k w : Fin (N₁ - 1) → E)) = 0 := fun r _ hrnot ↦ by
    have hr1 : r ≠ j.1 + 1 := fun h ↦ hrnot (by simp [h])
    have hr0 : r + 1 ≠ j.1 + 1 := fun h ↦ hrnot (by simp [show r = j.1 by omega])
    have hp0 : P₀ r (Pi.single j v : Fin (N₁ - 1) → E) = 0 := by
      dsimp only [P₀]; rw [dirichletP₀_single]; simp only [hr1, hr0, ↓reduceIte]; rfl
    rw [hp0, map_zero, zero_apply]
  rw [← Finset.sum_subset hpair_sub hvanish_outside, Finset.sum_pair (by omega)]
  have hp0_a : P₀ (j.1 + 1) (Pi.single j v : Fin (N₁ - 1) → E) = (v, 0, 0, 0) := by
    dsimp only [P₀]; rw [dirichletP₀_single]
    simp only [↓reduceIte, show j.1 + 1 + 1 ≠ j.1 + 1 by omega]
  have hp0_b : P₀ j.1 (Pi.single j v : Fin (N₁ - 1) → E) = (0, 0, v, 0) := by
    dsimp only [P₀]; rw [dirichletP₀_single]; simp only [↓reduceIte, show j.1 ≠ j.1 + 1 by omega]
  rw [hp0_a, hp0_b, show j.1 + 1 + 1 = j.1 + 2 by omega]
  by_cases hkj : k = j
  · simp only [hkj, ↓reduceIte]
    have hp1_a : P₁ (j.1 + 1) (Pi.single j w : Fin (N₁ - 1) → E) = (0, w, 0, 0) := by
      dsimp only [P₁]; rw [dirichletP₁_single]
      simp only [↓reduceIte, show j.1 + 1 + 1 ≠ j.1 + 1 by omega]
    have hp1_b : P₁ j.1 (Pi.single j w : Fin (N₁ - 1) → E) = (0, 0, 0, w) := by
      dsimp only [P₁]; rw [dirichletP₁_single]; simp only [↓reduceIte, show j.1 ≠ j.1 + 1 by omega]
    rw [hp1_a, hp1_b, lambdaBlockA_eq_sndFDeriv hLd]
  · simp only [hkj, ↓reduceIte]
    by_cases hksup : k.1 = j.1 + 1
    · simp only [hksup, ↓reduceIte]
      have hp1_a : P₁ (j.1 + 1) (Pi.single k w : Fin (N₁ - 1) → E) = (0, 0, 0, w) := by
        dsimp only [P₁]; rw [dirichletP₁_single]
        simp only [show j.1 + 1 ≠ k.1 + 1 by omega, show j.1 + 1 + 1 = k.1 + 1 by omega, ↓reduceIte]
      have hp1_b : P₁ j.1 (Pi.single k w : Fin (N₁ - 1) → E) = 0 := by
        dsimp only [P₁]; rw [dirichletP₁_single]
        simp only [show j.1 ≠ k.1 + 1 by omega, show j.1 + 1 ≠ k.1 + 1 by omega, ↓reduceIte]; rfl
      rw [hp1_a, hp1_b, map_zero, add_zero, lambdaBlockB_eq_sndFDeriv hLd]
    · simp only [hksup, ↓reduceIte]
      by_cases hjsub : j.1 = k.1 + 1
      · simp only [hjsub, ↓reduceIte]
        have hp1_a : P₁ (k.1 + 1 + 1) (Pi.single k w : Fin (N₁ - 1) → E) = 0 := by
          dsimp only [P₁]; rw [dirichletP₁_single]
          simp only [show k.1 + 1 + 1 ≠ k.1 + 1 by omega, show k.1 + 1 + 1 + 1 ≠ k.1 + 1 by omega,
            ↓reduceIte]; rfl
        have hp1_b : P₁ (k.1 + 1) (Pi.single k w : Fin (N₁ - 1) → E) = (0, w, 0, 0) := by
          dsimp only [P₁]; rw [dirichletP₁_single]
          simp only [↓reduceIte, show k.1 + 1 + 1 ≠ k.1 + 1 by omega]
        rw [hp1_a, hp1_b, map_zero, zero_add, lambdaBlockC_eq_sndFDeriv hLd]
      · simp only [hjsub, ↓reduceIte]
        have hkj_val : k.1 ≠ j.1 := fun h ↦ hkj (Fin.ext h)
        have hp1_a : P₁ (j.1 + 1) (Pi.single k w : Fin (N₁ - 1) → E) = 0 := by
          dsimp only [P₁]; rw [dirichletP₁_single]
          simp only [show j.1 + 1 ≠ k.1 + 1 by omega, show j.1 + 1 + 1 ≠ k.1 + 1 by omega,
            ↓reduceIte]; rfl
        have hp1_b : P₁ j.1 (Pi.single k w : Fin (N₁ - 1) → E) = 0 := by
          dsimp only [P₁]; rw [dirichletP₁_single]
          simp only [show j.1 ≠ k.1 + 1 by omega, show j.1 + 1 ≠ k.1 + 1 by omega, ↓reduceIte]; rfl
        rw [hp1_a, hp1_b, map_zero, map_zero, add_zero]

/-- Diagonal block evaluation (`k = j`) of `mixedSliceHessianDirichlet`. -/
theorem mixedSliceHessianDirichlet_diag {N₁ : ℕ} (u₀ uN : E) {Ld : E × E × E × E → ℝ}
    (hLd : ContDiff ℝ 2 Ld) (U₀ U₁ : Fin (N₁ - 1) → E) (j : Fin (N₁ - 1)) (v w : E) :
    let ext₀ := spatialGridExt N₁ u₀ uN U₀; let ext₁ := spatialGridExt N₁ u₀ uN U₁
    mixedSliceHessianDirichlet N₁ u₀ uN Ld U₀ U₁
        (Pi.single j v : Fin (N₁ - 1) → E) (Pi.single j w : Fin (N₁ - 1) → E) =
      lambdaBlockA Ld (ext₀ j.1) (ext₁ j.1) (ext₀ (j.1 + 1)) (ext₁ (j.1 + 1))
        (ext₀ (j.1 + 2)) (ext₁ (j.1 + 2)) v w := by
  have h := mixedSliceHessianDirichlet_apply_single u₀ uN hLd U₀ U₁ j j v w
  dsimp only at h; simpa only [↓reduceIte] using h

/-- Superdiagonal block evaluation (`k.1 = j.1 + 1`) of `mixedSliceHessianDirichlet`. -/
theorem mixedSliceHessianDirichlet_superdiag {N₁ : ℕ} (u₀ uN : E) {Ld : E × E × E × E → ℝ}
    (hLd : ContDiff ℝ 2 Ld) (U₀ U₁ : Fin (N₁ - 1) → E) {j k : Fin (N₁ - 1)} (hk : k.1 = j.1 + 1)
    (v w : E) :
    let ext₀ := spatialGridExt N₁ u₀ uN U₀; let ext₁ := spatialGridExt N₁ u₀ uN U₁
    mixedSliceHessianDirichlet N₁ u₀ uN Ld U₀ U₁
        (Pi.single j v : Fin (N₁ - 1) → E) (Pi.single k w : Fin (N₁ - 1) → E) =
      lambdaBlockB Ld (ext₀ (j.1 + 1)) (ext₁ (j.1 + 1)) (ext₀ (j.1 + 2)) (ext₁ (j.1 + 2)) v w := by
  have hne : k ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  have h := mixedSliceHessianDirichlet_apply_single u₀ uN hLd U₀ U₁ j k v w
  dsimp only at h; simpa only [hne, hk, ↓reduceIte] using h

/-- Subdiagonal block evaluation (`j.1 = k.1 + 1`) of `mixedSliceHessianDirichlet`. -/
theorem mixedSliceHessianDirichlet_subdiag {N₁ : ℕ} (u₀ uN : E) {Ld : E × E × E × E → ℝ}
    (hLd : ContDiff ℝ 2 Ld) (U₀ U₁ : Fin (N₁ - 1) → E) {j k : Fin (N₁ - 1)} (hj : j.1 = k.1 + 1)
    (v w : E) :
    let ext₀ := spatialGridExt N₁ u₀ uN U₀; let ext₁ := spatialGridExt N₁ u₀ uN U₁
    mixedSliceHessianDirichlet N₁ u₀ uN Ld U₀ U₁
        (Pi.single j v : Fin (N₁ - 1) → E) (Pi.single k w : Fin (N₁ - 1) → E) =
      lambdaBlockC Ld (ext₀ j.1) (ext₁ j.1) (ext₀ (j.1 + 1)) (ext₁ (j.1 + 1)) v w := by
  intro ext₀ ext₁; have h := mixedSliceHessianDirichlet_apply_single u₀ uN hLd U₀ U₁ j k v w
  dsimp only at h; split_ifs at h with h1 h2
  · exfalso; have := congrArg Fin.val h1; omega
  · omega
  · exact h

/-- Off-tridiagonal vanishing (`k.1 + 1 < j.1 ∨ j.1 + 1 < k.1`) of `mixedSliceHessianDirichlet`. -/
theorem mixedSliceHessianDirichlet_off_tridiag {N₁ : ℕ} (u₀ uN : E) {Ld : E × E × E × E → ℝ}
    (hLd : ContDiff ℝ 2 Ld) (U₀ U₁ : Fin (N₁ - 1) → E) {j k : Fin (N₁ - 1)}
    (hoff : k.1 + 1 < j.1 ∨ j.1 + 1 < k.1) (v w : E) :
    mixedSliceHessianDirichlet N₁ u₀ uN Ld U₀ U₁
      (Pi.single j v : Fin (N₁ - 1) → E) (Pi.single k w : Fin (N₁ - 1) → E) = 0 := by
  have hne : k ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  have h := mixedSliceHessianDirichlet_apply_single u₀ uN hLd U₀ U₁ j k v w
  dsimp only at h
  simpa only [hne, show k.1 ≠ j.1 + 1 by omega, show j.1 ≠ k.1 + 1 by omega, ↓reduceIte] using h

/-- Mixed second derivative operator `Λ = ∂² L_{Δx}^{Δt} / (∂U^i ∂U^{i+1})` for periodic spatial
boundary conditions on `Fin N₁ → E` (`rem:periodicBD`). -/
noncomputable def mixedSliceHessianPeriodic (N₁ : ℕ) (Ld : E × E × E × E → ℝ)
    (U₀ U₁ : Fin N₁ → E) : (Fin N₁ → E) →L[ℝ] (Fin N₁ → E) →L[ℝ] ℝ :=
  fderiv ℝ (fun U_prev ↦ fderiv ℝ (fun U_next ↦ periodicSliceLd4pt N₁ Ld U_prev U_next) U₁) U₀

theorem mixedSliceHessianPeriodic_def (N₁ : ℕ) (Ld : E × E × E × E → ℝ) (U₀ U₁ : Fin N₁ → E) :
    mixedSliceHessianPeriodic N₁ Ld U₀ U₁ = fderiv ℝ
      (fun U_prev ↦ fderiv ℝ (fun U_next ↦ periodicSliceLd4pt N₁ Ld U_prev U_next) U₁) U₀ := rfl

private lemma proj_single_fin {N₁ : ℕ} (r j : Fin N₁) (v : E) :
    proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ E) r (Pi.single j v : Fin N₁ → E) =
      if r = j then v else 0 := by
  rw [proj_apply]; split_ifs with h
  · rw [h, Pi.single_eq_same]
  · exact Pi.single_eq_of_ne (M := fun _ : Fin N₁ ↦ E) h v

private lemma periodicP₀_single {N₁ : ℕ} (r j : Fin N₁) (v : E) :
    ((proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ E) r).prod
      ((0 : (Fin N₁ → E) →L[ℝ] E).prod
        ((proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ E) (periodicNext r)).prod 0)))
      (Pi.single j v : Fin N₁ → E) =
    (if r = j then v else 0, (0 : E), if periodicNext r = j then v else 0, (0 : E)) := by
  simp only [ContinuousLinearMap.prod_apply, zero_apply, proj_single_fin]

private lemma periodicP₁_single {N₁ : ℕ} (r k : Fin N₁) (w : E) :
    ((0 : (Fin N₁ → E) →L[ℝ] E).prod ((proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ E) r).prod
      ((0 : (Fin N₁ → E) →L[ℝ] E).prod
        (proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ E) (periodicNext r)))))
      (Pi.single k w : Fin N₁ → E) =
    ((0 : E), if r = k then w else 0, (0 : E), if periodicNext r = k then w else 0) := by
  simp only [ContinuousLinearMap.prod_apply, zero_apply, proj_single_fin]

/-- **Periodic Cyclic Block-Tridiagonal Structure of `Λ` (`rem:periodicBD`, `Appendix.tex`
lines 106–116):**
For `3 ≤ N₁` and `C^2` `Ld`, evaluating `mixedSliceHessianPeriodic N₁ Ld U₀ U₁` on `(Pi.single j v)`
and `(Pi.single k w)` gives `lambdaBlockA` when `k = j`, `lambdaBlockB` when `k = periodicNext j`
(including corner `(N₁ - 1, 0)`), `lambdaBlockC` when `k = periodicPrev j` (including corner
`(0, N₁ - 1)`), and `0` on all non-adjacent entries. -/
theorem mixedSliceHessianPeriodic_apply_single {N₁ : ℕ} (hN₁ : 3 ≤ N₁) {Ld : E × E × E × E → ℝ}
    (hLd : ContDiff ℝ 2 Ld) (U₀ U₁ : Fin N₁ → E) (j k : Fin N₁) (v w : E) :
    mixedSliceHessianPeriodic N₁ Ld U₀ U₁
        (Pi.single j v : Fin N₁ → E) (Pi.single k w : Fin N₁ → E) =
      if k = j then
        lambdaBlockA Ld (U₀ (periodicPrev j)) (U₁ (periodicPrev j)) (U₀ j) (U₁ j)
          (U₀ (periodicNext j)) (U₁ (periodicNext j)) v w
      else if k = periodicNext j then
        lambdaBlockB Ld (U₀ j) (U₁ j) (U₀ (periodicNext j)) (U₁ (periodicNext j)) v w
      else if k = periodicPrev j then
        lambdaBlockC Ld (U₀ (periodicPrev j)) (U₁ (periodicPrev j)) (U₀ j) (U₁ j) v w
      else 0 := by
  let pr (r : Fin N₁) : (Fin N₁ → E) →L[ℝ] E := proj (R := ℝ) (φ := fun _ : Fin N₁ ↦ E) r
  let c : Fin N₁ → E × E × E × E := fun _ ↦ 0
  let P₀ : Fin N₁ → (Fin N₁ → E) →L[ℝ] E × E × E × E := fun r ↦
    (pr r).prod ((0 : (Fin N₁ → E) →L[ℝ] E).prod ((pr (periodicNext r)).prod 0))
  let P₁ : Fin N₁ → (Fin N₁ → E) →L[ℝ] E × E × E × E := fun r ↦
    (0 : (Fin N₁ → E) →L[ℝ] E).prod
      ((pr r).prod ((0 : (Fin N₁ → E) →L[ℝ] E).prod (pr (periodicNext r))))
  have hcell : ∀ r : Fin N₁, ∀ X Y : Fin N₁ → E,
      c r + P₀ r X + P₁ r Y = (X r, Y r, X (periodicNext r), Y (periodicNext r)) := by
    intro r X Y; ext <;> simp [c, P₀, P₁, pr]
  have hslice : ∀ X Y : Fin N₁ → E,
      periodicSliceLd4pt N₁ Ld X Y = ∑ r ∈ Finset.univ, Ld (c r + P₀ r X + P₁ r Y) :=
    fun X Y ↦ by rw [periodicSliceLd4pt_def]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hcell]
  rw [mixedSliceHessianPeriodic_def]; simp_rw [hslice]
  rw [fderiv_mixed_sum_apply Finset.univ hLd c P₀ P₁ U₀ U₁
    (Pi.single j v : Fin N₁ → E) (Pi.single k w : Fin N₁ → E)]
  simp_rw [fun r ↦ hcell r U₀ U₁]
  obtain ⟨hnext_ne, hprev_ne, hnext_ne_prev⟩ := periodic_neighbors_distinct hN₁ j
  have hvanish : ∀ r ∈ (Finset.univ : Finset (Fin N₁)),
      r ∉ ({j, periodicPrev j} : Finset (Fin N₁)) →
      fderiv ℝ (fderiv ℝ Ld) (U₀ r, U₁ r, U₀ (periodicNext r), U₁ (periodicNext r))
        (P₀ r (Pi.single j v : Fin N₁ → E)) (P₁ r (Pi.single k w : Fin N₁ → E)) = 0 :=
    fun r _ hrnot ↦ by
      have hrj : r ≠ j := fun h ↦ hrnot (by simp [h])
      have hrn : periodicNext r ≠ j := fun h ↦ hrnot (by simp [(periodicNext_eq_iff r j).mp h])
      have hp0 : P₀ r (Pi.single j v : Fin N₁ → E) = 0 := by
        dsimp only [P₀, pr]; rw [periodicP₀_single]; simp only [hrj, hrn, ↓reduceIte]; rfl
      rw [hp0, map_zero, zero_apply]
  rw [← Finset.sum_subset (Finset.subset_univ _) hvanish, Finset.sum_pair hprev_ne.symm,
    periodicNext_periodicPrev]
  have hp0_a : P₀ j (Pi.single j v : Fin N₁ → E) = (v, 0, 0, 0) := by
    dsimp only [P₀, pr]; rw [periodicP₀_single]; simp only [hnext_ne, ↓reduceIte]
  have hp0_b : P₀ (periodicPrev j) (Pi.single j v : Fin N₁ → E) = (0, 0, v, 0) := by
    dsimp only [P₀, pr]; rw [periodicP₀_single]
    simp only [hprev_ne, periodicNext_periodicPrev, ↓reduceIte]
  rw [hp0_a, hp0_b]
  by_cases hkj : k = j
  · simp only [hkj, ↓reduceIte]
    have hp1_a : P₁ j (Pi.single j w : Fin N₁ → E) = (0, w, 0, 0) := by
      dsimp only [P₁, pr]; rw [periodicP₁_single]; simp only [hnext_ne, ↓reduceIte]
    have hp1_b : P₁ (periodicPrev j) (Pi.single j w : Fin N₁ → E) = (0, 0, 0, w) := by
      dsimp only [P₁, pr]; rw [periodicP₁_single]
      simp only [hprev_ne, periodicNext_periodicPrev, ↓reduceIte]
    rw [hp1_a, hp1_b, lambdaBlockA_eq_sndFDeriv hLd]
  · simp only [hkj, ↓reduceIte]
    by_cases hknext : k = periodicNext j
    · simp only [hknext, ↓reduceIte]
      have hp1_a : P₁ j (Pi.single (periodicNext j) w : Fin N₁ → E) = (0, 0, 0, w) := by
        dsimp only [P₁, pr]; rw [periodicP₁_single]; simp only [hnext_ne.symm, ↓reduceIte]
      have hp1_b : P₁ (periodicPrev j) (Pi.single (periodicNext j) w : Fin N₁ → E) = 0 := by
        dsimp only [P₁, pr]; rw [periodicP₁_single]
        simp only [hnext_ne_prev.symm, periodicNext_periodicPrev, hnext_ne.symm, ↓reduceIte]; rfl
      rw [hp1_a, hp1_b, map_zero, add_zero, lambdaBlockB_eq_sndFDeriv hLd]
    · simp only [hknext, ↓reduceIte]
      by_cases hkprev : k = periodicPrev j
      · simp only [hkprev, ↓reduceIte]
        have hp1_a : P₁ j (Pi.single (periodicPrev j) w : Fin N₁ → E) = 0 := by
          dsimp only [P₁, pr]; rw [periodicP₁_single]
          simp only [hprev_ne.symm, hnext_ne_prev, ↓reduceIte]; rfl
        have hp1_b : P₁ (periodicPrev j) (Pi.single (periodicPrev j) w : Fin N₁ → E) =
            (0, w, 0, 0) := by
          dsimp only [P₁, pr]; rw [periodicP₁_single]
          simp only [periodicNext_periodicPrev, hprev_ne.symm, ↓reduceIte]
        rw [hp1_a, hp1_b, map_zero, zero_add, lambdaBlockC_eq_sndFDeriv hLd]
      · simp only [hkprev, ↓reduceIte]
        have hp1_a : P₁ j (Pi.single k w : Fin N₁ → E) = 0 := by
          dsimp only [P₁, pr]; rw [periodicP₁_single]
          simp only [Ne.symm hkj, Ne.symm hknext, ↓reduceIte]; rfl
        have hp1_b : P₁ (periodicPrev j) (Pi.single k w : Fin N₁ → E) = 0 := by
          dsimp only [P₁, pr]; rw [periodicP₁_single]
          simp only [Ne.symm hkprev, periodicNext_periodicPrev, Ne.symm hkj, ↓reduceIte]; rfl
        rw [hp1_a, hp1_b, map_zero, map_zero, add_zero]

/-- Periodic corner block `C_0` at `(0, N₁ - 1)` in `mixedSliceHessianPeriodic`. -/
theorem mixedSliceHessianPeriodic_corner_zero_last {N₁ : ℕ} (hN₁ : 3 ≤ N₁)
    {Ld : E × E × E × E → ℝ} (hLd : ContDiff ℝ 2 Ld) (U₀ U₁ : Fin N₁ → E) (v w : E) :
    let j₀ : Fin N₁ := ⟨0, by omega⟩; let jLast : Fin N₁ := ⟨N₁ - 1, by omega⟩
    mixedSliceHessianPeriodic N₁ Ld U₀ U₁ (Pi.single j₀ v : Fin N₁ → E)
        (Pi.single jLast w : Fin N₁ → E) =
      lambdaBlockC Ld (U₀ jLast) (U₁ jLast) (U₀ j₀) (U₁ j₀) v w := by
  intro j₀ jLast
  have hprev : periodicPrev j₀ = jLast := by
    ext; simp [periodicPrev_def, j₀, jLast, Nat.mod_eq_of_lt (show N₁ - 1 < N₁ by omega)]
  obtain ⟨_, hprev_ne, hnext_ne_prev⟩ := periodic_neighbors_distinct hN₁ j₀
  simpa only [show jLast ≠ j₀ from hprev ▸ hprev_ne,
    show jLast ≠ periodicNext j₀ from hprev ▸ hnext_ne_prev.symm, hprev, ↓reduceIte] using
    mixedSliceHessianPeriodic_apply_single hN₁ hLd U₀ U₁ j₀ jLast v w

/-- Periodic corner block `B_{N₁ - 1}` at `(N₁ - 1, 0)` in `mixedSliceHessianPeriodic`. -/
theorem mixedSliceHessianPeriodic_corner_last_zero {N₁ : ℕ} (hN₁ : 3 ≤ N₁)
    {Ld : E × E × E × E → ℝ} (hLd : ContDiff ℝ 2 Ld) (U₀ U₁ : Fin N₁ → E) (v w : E) :
    let jLast : Fin N₁ := ⟨N₁ - 1, by omega⟩; let j₀ : Fin N₁ := ⟨0, by omega⟩
    mixedSliceHessianPeriodic N₁ Ld U₀ U₁ (Pi.single jLast v : Fin N₁ → E)
        (Pi.single j₀ w : Fin N₁ → E) =
      lambdaBlockB Ld (U₀ jLast) (U₁ jLast) (U₀ j₀) (U₁ j₀) v w := by
  intro jLast j₀
  have hnext : periodicNext jLast = j₀ := by
    ext; simp [periodicNext_def, jLast, j₀, show N₁ - 1 + 1 = N₁ by omega]
  obtain ⟨hnext_ne, _, _⟩ := periodic_neighbors_distinct hN₁ jLast
  simpa only [show j₀ ≠ jLast from hnext ▸ hnext_ne, hnext, ↓reduceIte] using
    mixedSliceHessianPeriodic_apply_single hN₁ hLd U₀ U₁ jLast j₀ v w

/-- Off-tridiagonal vanishing of `mixedSliceHessianPeriodic` for non-adjacent indices (`3 ≤ N₁`). -/
theorem mixedSliceHessianPeriodic_off_tridiag {N₁ : ℕ} (hN₁ : 3 ≤ N₁) {Ld : E × E × E × E → ℝ}
    (hLd : ContDiff ℝ 2 Ld) (U₀ U₁ : Fin N₁ → E) {j k : Fin N₁}
    (hkj : k ≠ j) (hknext : k ≠ periodicNext j) (hkprev : k ≠ periodicPrev j) (v w : E) :
    mixedSliceHessianPeriodic N₁ Ld U₀ U₁
      (Pi.single j v : Fin N₁ → E) (Pi.single k w : Fin N₁ → E) = 0 := by
  simpa only [hkj, hknext, hkprev, ↓reduceIte] using
    mixedSliceHessianPeriodic_apply_single hN₁ hLd U₀ U₁ j k v w

end NormedMixedHessian

end BlockTridiagonalMixedHessian

end Papers.arxiv_2308_05082
