module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.DiscreteStencils

/-!
# Spatial-Slice Lagrangians and Discrete Euler--Lagrange Bridges

This module formalizes spatial-slice discretizations of 3-point and 4-point spacetime discrete
Lagrangians (`VariationalPrinciples.tex` Section 2.2.3, `rem:comp34Ld`, `rem:useLocalStencil`,
`eq:LdelXdelT`, `eq:LdelXdelT4`, `eq:DELLdxU`), proving exact equivalence between
`VariationalIntegrator.IsDiscreteEulerLagrange` on spatial slices and interior vanishing of the
lattice stencils `del3ptStencil` and `del4ptStencil`.

## Main declarations

- `Papers.arxiv_2308_05082.spatialGridExt`,
  `Papers.arxiv_2308_05082.spacetimeGridExt`: Dirichlet boundary grid extensions.
- `Papers.arxiv_2308_05082.spatialGridProjCLM`,
  `Papers.arxiv_2308_05082.spatialGridConst`,
  `Papers.arxiv_2308_05082.spatialGridExt_eq_const_add_proj`: affine decomposition of
  `spatialGridExt`.
- `Papers.arxiv_2308_05082.spatialSliceLd3pt`,
  `Papers.arxiv_2308_05082.spatialSliceLd4pt`: 3-point and 4-point spatial-slice Lagrangians.
- `Papers.arxiv_2308_05082.spatialSliceDEL3pt_apply_single_eq_del3ptStencil`,
  `Papers.arxiv_2308_05082.spatialSliceDEL3pt_iff_del3ptStencil`,
  `Papers.arxiv_2308_05082.spatialSliceDEL4pt_apply_single_eq_del4ptStencil`,
  `Papers.arxiv_2308_05082.spatialSliceDEL4pt_iff_del4ptStencil`: spatial-slice DEL equivalences.

## Source correspondence

* `VariationalPrinciples.tex`: Section 2.2.3 (`rem:comp34Ld`, `eq:LdelXdelT`, `eq:LdelXdelT4`,
  `eq:DELLdxU`, `rem:useLocalStencil`, lines 327–365).

## Formalization Notes

None.
-/

@[expose] public section

open ContinuousLinearMap

namespace Papers.arxiv_2308_05082

private lemma pi_strongDual_eq_zero_iff {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (L : StrongDual ℝ (Fin M → E)) :
    L = 0 ↔ ∀ (k : Fin M) (v : E), L (Pi.single k v : Fin M → E) = 0 := by
  refine ⟨fun h k v ↦ by rw [h, zero_apply], fun h ↦ ?_⟩
  ext V
  have hV : V = ∑ k : Fin M, (Pi.single k (V k) : Fin M → E) := by
    ext m; rw [Finset.sum_apply, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; exact Pi.single_eq_of_ne (M := fun _ : Fin M ↦ E) hkm.symm (V k)
    · intro hm; exact absurd (Finset.mem_univ m) hm
  rw [hV, map_sum, zero_apply]; exact Finset.sum_eq_zero fun k _ ↦ h k (V k)

/-! ### Spatial-Slice Lagrangians and DEL Bridges (`rem:comp34Ld`, `rem:useLocalStencil`) -/

section SpatialSliceDEL

/-- Extension of an interior spatial slice `U : Fin (N₁ - 1) → E` to `j : ℕ` with Dirichlet
boundary values `u₀` at `j = 0` and `uN` for `j ≥ N₁` (`rem:comp34Ld`). -/
def spatialGridExt {E : Type*} (N₁ : ℕ) (u₀ uN : E) (U : Fin (N₁ - 1) → E) (j : ℕ) : E :=
  if h0 : j = 0 then u₀ else if hN : j < N₁ then U ⟨j - 1, by omega⟩ else uN

theorem spatialGridExt_def {E : Type*} (N₁ : ℕ) (u₀ uN : E) (U : Fin (N₁ - 1) → E) (j : ℕ) :
    spatialGridExt N₁ u₀ uN U j =
      if h0 : j = 0 then u₀ else if hN : j < N₁ then U ⟨j - 1, by omega⟩ else uN := rfl

@[simp, grind =]
theorem spatialGridExt_zero {E : Type*} (N₁ : ℕ) (u₀ uN : E) (U : Fin (N₁ - 1) → E) :
    spatialGridExt N₁ u₀ uN U 0 = u₀ := rfl

@[simp, grind =]
theorem spatialGridExt_succ {E : Type*} {N₁ : ℕ} (u₀ uN : E) (U : Fin (N₁ - 1) → E)
    (k : Fin (N₁ - 1)) : spatialGridExt N₁ u₀ uN U (k.1 + 1) = U k := by
  simp [spatialGridExt_def, show k.1 + 1 < N₁ by omega]

/-- For `1 ≤ N₁` and `j ≥ N₁`, `spatialGridExt` evaluates to the right boundary value `uN`. -/
theorem spatialGridExt_of_ge {E : Type*} {N₁ j : ℕ} (hN₁ : 1 ≤ N₁) (hj : N₁ ≤ j) (u₀ uN : E)
    (U : Fin (N₁ - 1) → E) : spatialGridExt N₁ u₀ uN U j = uN := by
  simp [spatialGridExt_def, show j ≠ 0 by omega, show ¬ j < N₁ by omega]

/-- Extension of interior spatial slices `U : Fin (N₀ + 1) → Fin (N₁ - 1) → E` to `ℤ → ℤ → E`
using `spatialGridExt` on `0 ≤ i ≤ N₀`. -/
def spacetimeGridExt {E : Type*} {N₀ : ℕ} (N₁ : ℕ) (u₀ uN : E)
    (U : Fin (N₀ + 1) → Fin (N₁ - 1) → E) (i j : ℤ) : E :=
  if hi : 0 ≤ i ∧ i.toNat < N₀ + 1 then spatialGridExt N₁ u₀ uN (U ⟨i.toNat, hi.2⟩) j.toNat else u₀

theorem spacetimeGridExt_def {E : Type*} {N₀ : ℕ} (N₁ : ℕ) (u₀ uN : E)
    (U : Fin (N₀ + 1) → Fin (N₁ - 1) → E) (i j : ℤ) :
    spacetimeGridExt N₁ u₀ uN U i j =
      if hi : 0 ≤ i ∧ i.toNat < N₀ + 1 then
        spatialGridExt N₁ u₀ uN (U ⟨i.toNat, hi.2⟩) j.toNat else u₀ := rfl

@[simp, grind =]
theorem spacetimeGridExt_natCast {E : Type*} {N₀ : ℕ} (N₁ : ℕ) (u₀ uN : E)
    (U : Fin (N₀ + 1) → Fin (N₁ - 1) → E) (i : Fin (N₀ + 1)) (j : ℕ) :
    spacetimeGridExt N₁ u₀ uN U (i.1 : ℤ) (j : ℤ) = spatialGridExt N₁ u₀ uN (U i) j := by
  simp [spacetimeGridExt_def, i.isLt]

/-- Two-slice discrete Lagrangian `L_{Δx}^{Δt}(U^i, U^{i+1}) = ∑_{j=0}^{N₁-1} L_d(u^i_j, u^{i+1}_j,
u^i_{j+1})` for a 3-point discrete Lagrangian density (`eq:LdelXdelT`, `rem:comp34Ld`). -/
def spatialSliceLd3pt {E : Type*} (N₁ : ℕ) (u₀ uN : E) (Ld : E × E × E → ℝ)
    (U₀ U₁ : Fin (N₁ - 1) → E) : ℝ :=
  ∑ j ∈ Finset.range N₁, Ld (spatialGridExt N₁ u₀ uN U₀ j, spatialGridExt N₁ u₀ uN U₁ j,
    spatialGridExt N₁ u₀ uN U₀ (j + 1))

theorem spatialSliceLd3pt_def {E : Type*} (N₁ : ℕ) (u₀ uN : E) (Ld : E × E × E → ℝ)
    (U₀ U₁ : Fin (N₁ - 1) → E) :
    spatialSliceLd3pt N₁ u₀ uN Ld U₀ U₁ = ∑ j ∈ Finset.range N₁,
      Ld (spatialGridExt N₁ u₀ uN U₀ j, spatialGridExt N₁ u₀ uN U₁ j,
        spatialGridExt N₁ u₀ uN U₀ (j + 1)) := rfl

/-- Two-slice discrete Lagrangian `L_{Δx}^{Δt}(U^i, U^{i+1}) = ∑_{j=0}^{N₁-1} L_d(u^i_j, u^{i+1}_j,
u^i_{j+1}, u^{i+1}_{j+1})` for a 4-point discrete Lagrangian density (`eq:LdelXdelT4`). -/
def spatialSliceLd4pt {E : Type*} (N₁ : ℕ) (u₀ uN : E) (Ld : E × E × E × E → ℝ)
    (U₀ U₁ : Fin (N₁ - 1) → E) : ℝ :=
  ∑ j ∈ Finset.range N₁, Ld (spatialGridExt N₁ u₀ uN U₀ j, spatialGridExt N₁ u₀ uN U₁ j,
    spatialGridExt N₁ u₀ uN U₀ (j + 1), spatialGridExt N₁ u₀ uN U₁ (j + 1))

theorem spatialSliceLd4pt_def {E : Type*} (N₁ : ℕ) (u₀ uN : E) (Ld : E × E × E × E → ℝ)
    (U₀ U₁ : Fin (N₁ - 1) → E) :
    spatialSliceLd4pt N₁ u₀ uN Ld U₀ U₁ = ∑ j ∈ Finset.range N₁,
      Ld (spatialGridExt N₁ u₀ uN U₀ j, spatialGridExt N₁ u₀ uN U₁ j,
        spatialGridExt N₁ u₀ uN U₀ (j + 1), spatialGridExt N₁ u₀ uN U₁ (j + 1)) := rfl

private def updateSlice {E : Type*} [AddCommGroup E] {M : ℕ} (U : Fin M → E) (k : Fin M) (y : E) :
    Fin M → E := U + (Pi.single k (y - U k) : Fin M → E)

private lemma spatialGridExt_updateSlice {E : Type*} [AddCommGroup E] {N₁ : ℕ} (u₀ uN : E)
    (U : Fin (N₁ - 1) → E) (k : Fin (N₁ - 1)) (y : E) (j : ℕ) :
    spatialGridExt N₁ u₀ uN (updateSlice U k y) j =
      if j = k.1 + 1 then y else spatialGridExt N₁ u₀ uN U j := by
  by_cases hj : j = k.1 + 1
  · subst hj; simp [updateSlice]
  · simp only [hj, ↓reduceIte, spatialGridExt_def]
    split_ifs with h0 hN
    · rfl
    · have hne : (⟨j - 1, by omega⟩ : Fin (N₁ - 1)) ≠ k := fun heq ↦ by
        have hv := congrArg Fin.val heq; dsimp only at hv; omega
      simp [updateSlice, Pi.single_eq_of_ne hne]
    · rfl

/-- Constant boundary contribution of `spatialGridExt` at index `j`: `u₀` at `j = 0`, `0` on
interior nodes `0 < j < N₁`, and `uN` for `j ≥ N₁`. -/
def spatialGridConst {E : Type*} [Zero E] (N₁ : ℕ) (u₀ uN : E) (j : ℕ) : E :=
  if j = 0 then u₀ else if j < N₁ then 0 else uN

theorem spatialGridConst_def {E : Type*} [Zero E] (N₁ : ℕ) (u₀ uN : E) (j : ℕ) :
    spatialGridConst N₁ u₀ uN j = if j = 0 then u₀ else if j < N₁ then 0 else uN := rfl

section NormedSliceDEL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear homogeneous-Dirichlet grid projection mapping `V : Fin (N₁ - 1) → E` to
`V ⟨j - 1, _⟩` for `0 < j < N₁` and `0` on `j = 0` or `j ≥ N₁`. -/
def spatialGridProjCLM (N₁ j : ℕ) : (Fin (N₁ - 1) → E) →L[ℝ] E :=
  if h0 : j = 0 then 0 else if hN : j < N₁ then
    proj (R := ℝ) (φ := fun _ : Fin (N₁ - 1) ↦ E) ⟨j - 1, by omega⟩ else 0

theorem spatialGridProjCLM_def (N₁ j : ℕ) :
    spatialGridProjCLM (E := E) N₁ j = if h0 : j = 0 then 0 else if hN : j < N₁ then
      proj (R := ℝ) (φ := fun _ : Fin (N₁ - 1) ↦ E) ⟨j - 1, by omega⟩ else 0 := rfl

@[simp, grind =]
theorem spatialGridProjCLM_single {N₁ : ℕ} (j : ℕ) (k : Fin (N₁ - 1)) (v : E) :
    spatialGridProjCLM N₁ j (Pi.single k v : Fin (N₁ - 1) → E) =
      if j = k.1 + 1 then v else 0 := by
  by_cases h0 : j = 0
  · simp [spatialGridProjCLM_def, h0]
  · by_cases hN : j < N₁
    · simp only [spatialGridProjCLM_def, h0, hN, ↓reduceDIte, proj_apply]
      by_cases hjk : j = k.1 + 1
      · subst hjk; simp
      · simp only [hjk, ↓reduceIte]
        have hne : (⟨j - 1, by omega⟩ : Fin (N₁ - 1)) ≠ k := fun heq ↦ by
          have hv := congrArg Fin.val heq; dsimp only at hv; omega
        exact Pi.single_eq_of_ne (M := fun _ : Fin (N₁ - 1) ↦ E) hne v
    · simp [spatialGridProjCLM_def, h0, hN, show j ≠ k.1 + 1 by have := k.isLt; omega]

/-- Decomposition of `spatialGridExt` into constant boundary offset plus linear projection. -/
theorem spatialGridExt_eq_const_add_proj (N₁ : ℕ) (u₀ uN : E) (U : Fin (N₁ - 1) → E)
    (j : ℕ) :
    spatialGridExt N₁ u₀ uN U j = spatialGridConst N₁ u₀ uN j + spatialGridProjCLM N₁ j U := by
  rw [spatialGridExt_def, spatialGridProjCLM_def, spatialGridConst_def]; split_ifs <;> simp

private lemma differentiable_spatialGridExt (N₁ : ℕ) (u₀ uN : E) (j : ℕ) :
    Differentiable ℝ (fun U : Fin (N₁ - 1) → E ↦ spatialGridExt N₁ u₀ uN U j) := by
  rw [show (fun U : Fin (N₁ - 1) → E ↦ spatialGridExt N₁ u₀ uN U j) =
    fun U ↦ spatialGridConst N₁ u₀ uN j + spatialGridProjCLM N₁ j U from
      funext fun U ↦ spatialGridExt_eq_const_add_proj N₁ u₀ uN U j]
  exact (differentiable_const _).add (spatialGridProjCLM (E := E) N₁ j).differentiable

private lemma fderiv_apply_single_eq_fderiv_updateSlice {M : ℕ}
    {G : (Fin M → E) → ℝ} {U : Fin M → E} (hG : DifferentiableAt ℝ G U) (k : Fin M) (v : E) :
    fderiv ℝ G U (Pi.single k v : Fin M → E) =
      fderiv ℝ (fun y : E ↦ G (updateSlice U k y)) (U k) v := by
  let S : E →L[ℝ] (Fin M → E) := single ℝ (fun _ : Fin M ↦ E) k
  have hsub : HasFDerivAt (fun y : E ↦ y - U k) (ContinuousLinearMap.id ℝ E) (U k) :=
    ((hasFDerivAt_id (U k)).sub (hasFDerivAt_const (U k) (U k))).congr_fderiv (sub_zero _)
  have hins : HasFDerivAt (updateSlice U k) S (U k) := by
    rw [show updateSlice U k = fun y : E ↦ U + S (y - U k) by ext y m; simp [updateSlice, S]]
    exact ((hasFDerivAt_const U (U k)).add (S.hasFDerivAt.comp (U k) hsub)).congr_fderiv
      (by ext w m; simp [S])
  have hG0 : HasFDerivAt G (fderiv ℝ G U) (updateSlice U k (U k)) := by
    simpa only [show updateSlice U k (U k) = U by simp [updateSlice]] using hG.hasFDerivAt
  have hcomp : HasFDerivAt (fun y : E ↦ G (updateSlice U k y)) ((fderiv ℝ G U).comp S) (U k) :=
    HasFDerivAt.comp (g := G) (f := updateSlice U k) (U k) hG0 hins
  rw [hcomp.fderiv, comp_apply, single_apply]

private lemma spatialSliceDEL_iff_of_single {N₀ N₁ : ℕ}
    {SliceLd : (Fin (N₁ - 1) → E) → (Fin (N₁ - 1) → E) → ℝ}
    {stencil : (ℤ → ℤ → E) → ℤ → ℤ → StrongDual ℝ E}
    {extG : ℤ → ℤ → E} {U : Fin (N₀ + 1) → Fin (N₁ - 1) → E}
    (hsingle : ∀ {i : Fin N₀} (hi : i.1 + 1 < N₀) (k : Fin (N₁ - 1)) (v : E),
      (fderiv ℝ (fun Y ↦ SliceLd (U i.castSucc) Y) (U i.succ) +
        fderiv ℝ (fun X ↦ SliceLd X (U ⟨i.1 + 2, by omega⟩)) (U i.succ))
        (Pi.single k v : Fin (N₁ - 1) → E) =
      stencil extG (i.1 + 1 : ℤ) (k.1 + 1 : ℤ) v) :
    VariationalIntegrator.IsDiscreteEulerLagrange SliceLd U ↔
      ∀ i : ℕ, 0 < i → i < N₀ → ∀ j : ℕ, 0 < j → j < N₁ → stencil extG i j = 0 := by
  rw [VariationalIntegrator.isDiscreteEulerLagrange_iff]
  refine ⟨fun hEL i hi0 hiN j hj0 hjN ↦ ?_, fun hst i₀ hi₀ ↦ ?_⟩
  · let i₀ : Fin N₀ := ⟨i - 1, by omega⟩
    let k₀ : Fin (N₁ - 1) := ⟨j - 1, by omega⟩
    have hi₀ : i₀.1 + 1 < N₀ := by dsimp [i₀]; omega
    ext v
    have h0 := congrArg (fun L : StrongDual ℝ (Fin (N₁ - 1) → E) ↦
      L (Pi.single k₀ v : Fin (N₁ - 1) → E)) (hEL i₀ hi₀)
    rw [zero_apply, hsingle hi₀ k₀ v, show (i₀.1 + 1 : ℤ) = (i : ℤ) by dsimp [i₀]; omega,
      show (k₀.1 + 1 : ℤ) = (j : ℤ) by dsimp [k₀]; omega] at h0
    simpa using h0
  · rw [pi_strongDual_eq_zero_iff]; intro k₀ v
    rw [hsingle hi₀ k₀ v, show (i₀.1 + 1 : ℤ) = ((i₀.1 + 1 : ℕ) : ℤ) by push_cast; ring,
      show (k₀.1 + 1 : ℤ) = ((k₀.1 + 1 : ℕ) : ℤ) by push_cast; ring,
      hst (i₀.1 + 1) (by omega) hi₀ (k₀.1 + 1) (by omega) (by omega), zero_apply]

/-- Evaluating the two-slice discrete Euler--Lagrange functional of `spatialSliceLd3pt` on a single
interior node perturbation `Pi.single k v` recovers `del3ptStencil` (`eq:DELLdxU`, `eq:DEL3pt`). -/
theorem spatialSliceDEL3pt_apply_single_eq_del3ptStencil {N₀ N₁ : ℕ} (u₀ uN : E)
    {Ld : E × E × E → ℝ} (hLd : Differentiable ℝ Ld)
    (U : Fin (N₀ + 1) → Fin (N₁ - 1) → E) {i : Fin N₀} (hi : i.1 + 1 < N₀)
    (k : Fin (N₁ - 1)) (v : E) :
    (fderiv ℝ (fun Y ↦ spatialSliceLd3pt N₁ u₀ uN Ld (U i.castSucc) Y) (U i.succ) +
        fderiv ℝ (fun X ↦ spatialSliceLd3pt N₁ u₀ uN Ld X (U ⟨i.1 + 2, by omega⟩)) (U i.succ))
        (Pi.single k v : Fin (N₁ - 1) → E) =
      del3ptStencil Ld (spacetimeGridExt N₁ u₀ uN U) (i.1 + 1 : ℤ) (k.1 + 1 : ℤ) v := by
  have hdY : DifferentiableAt ℝ
      (fun Y ↦ spatialSliceLd3pt N₁ u₀ uN Ld (U i.castSucc) Y) (U i.succ) :=
    DifferentiableAt.fun_sum fun j _ ↦ hLd.differentiableAt.comp (U i.succ)
      ((differentiableAt_const _).prodMk (((differentiable_spatialGridExt N₁ u₀ uN j)
        (U i.succ)).prodMk (differentiableAt_const _)))
  have hdX : DifferentiableAt ℝ
      (fun X ↦ spatialSliceLd3pt N₁ u₀ uN Ld X (U ⟨i.1 + 2, by omega⟩)) (U i.succ) :=
    DifferentiableAt.fun_sum fun j _ ↦ hLd.differentiableAt.comp (U i.succ)
      (((differentiable_spatialGridExt N₁ u₀ uN j) (U i.succ)).prodMk
        ((differentiableAt_const _).prodMk
          ((differentiable_spatialGridExt N₁ u₀ uN (j + 1)) (U i.succ))))
  rw [← (hdY.hasFDerivAt.fun_add hdX.hasFDerivAt).fderiv,
    fderiv_apply_single_eq_fderiv_updateSlice (hdY.fun_add hdX) k v]
  let i₂ : Fin (N₀ + 1) := ⟨i.1 + 2, by omega⟩
  let ext₀ := spatialGridExt N₁ u₀ uN (U i.castSucc); let ext₁ := spatialGridExt N₁ u₀ uN (U i.succ)
  let ext₂ := spatialGridExt N₁ u₀ uN (U i₂)
  let S₁ := (Finset.range N₁).erase (k.1 + 1); let S₂ := S₁.erase k.1
  let C : ℝ := (∑ j ∈ S₁, Ld (ext₀ j, ext₁ j, ext₀ (j + 1))) +
    ∑ j ∈ S₂, Ld (ext₁ j, ext₂ j, ext₁ (j + 1))
  have hfn : (fun y : E ↦
        spatialSliceLd3pt N₁ u₀ uN Ld (U i.castSucc) (updateSlice (U i.succ) k y) +
          spatialSliceLd3pt N₁ u₀ uN Ld (updateSlice (U i.succ) k y) (U i₂)) =
      fun y : E ↦
        (Ld (y, spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) + 1) (k.1 + 1 : ℤ),
            spacetimeGridExt N₁ u₀ uN U (i.1 + 1 : ℤ) ((k.1 + 1 : ℤ) + 1)) +
          Ld (spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) - 1) (k.1 + 1 : ℤ), y,
            spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) - 1) ((k.1 + 1 : ℤ) + 1)) +
          Ld (spacetimeGridExt N₁ u₀ uN U (i.1 + 1 : ℤ) ((k.1 + 1 : ℤ) - 1),
            spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) + 1) ((k.1 + 1 : ℤ) - 1), y)) + C := by
    ext y
    have hk1_mem : k.1 + 1 ∈ Finset.range N₁ := Finset.mem_range.mpr (by omega)
    have hk0_mem : k.1 ∈ S₁ := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hA := (Finset.add_sum_erase (Finset.range N₁)
      (fun j ↦ Ld (ext₀ j, spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₀ (j + 1)))
      hk1_mem).symm
    have hB1 := (Finset.add_sum_erase (Finset.range N₁)
      (fun j ↦ Ld (spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₂ j,
        spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1))) hk1_mem).symm
    have hB2 := (Finset.add_sum_erase S₁
      (fun j ↦ Ld (spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₂ j,
        spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1))) hk0_mem).symm
    have hs1 : (∑ j ∈ S₁,
        Ld (ext₀ j, spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₀ (j + 1))) =
        ∑ j ∈ S₁, Ld (ext₀ j, ext₁ j, ext₀ (j + 1)) := Finset.sum_congr rfl fun j hj ↦ by
      simp only [spatialGridExt_updateSlice, (Finset.mem_erase.mp hj).1, ↓reduceIte, ext₁]
    have hs2 : (∑ j ∈ S₂,
        Ld (spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₂ j,
          spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1))) =
        ∑ j ∈ S₂, Ld (ext₁ j, ext₂ j, ext₁ (j + 1)) := Finset.sum_congr rfl fun j hj ↦ by
      have hj0 := (Finset.mem_erase.mp hj).1
      have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp only [spatialGridExt_updateSlice, hj1, show j + 1 ≠ k.1 + 1 by omega, ↓reduceIte, ext₁]
    rw [spatialSliceLd3pt_def, spatialSliceLd3pt_def]
    change (∑ j ∈ Finset.range N₁,
        Ld (ext₀ j, spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₀ (j + 1))) +
      (∑ j ∈ Finset.range N₁,
        Ld (spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₂ j,
          spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1))) = _
    rw [hA, hB1, hB2, hs1, hs2,
      show ((i.1 + 1 : ℤ) - 1) = (i.castSucc.1 : ℤ) by simp,
      show ((i.1 + 1 : ℤ) + 1) = (i₂.1 : ℤ) by dsimp [i₂]; omega,
      show (i.1 + 1 : ℤ) = (i.succ.1 : ℤ) by simp, show ((k.1 + 1 : ℤ) - 1) = (k.1 : ℤ) by ring,
      show ((k.1 + 1 : ℤ) + 1) = ((k.1 + 2 : ℕ) : ℤ) by push_cast; ring,
      show (k.1 + 1 : ℤ) = ((k.1 + 1 : ℕ) : ℤ) by push_cast; ring,
      spacetimeGridExt_natCast N₁ u₀ uN U i₂ (k.1 + 1),
      spacetimeGridExt_natCast N₁ u₀ uN U i.succ (k.1 + 2),
      spacetimeGridExt_natCast N₁ u₀ uN U i.castSucc (k.1 + 1),
      spacetimeGridExt_natCast N₁ u₀ uN U i.castSucc (k.1 + 2),
      spacetimeGridExt_natCast N₁ u₀ uN U i.succ k.1, spacetimeGridExt_natCast N₁ u₀ uN U i₂ k.1]
    simp only [spatialGridExt_updateSlice, ↓reduceIte,
      show k.1 + 1 + 1 ≠ k.1 + 1 by omega, show k.1 ≠ k.1 + 1 by omega, C]
    rw [show k.1 + 1 + 1 = k.1 + 2 by omega]; dsimp only [ext₀, ext₁, ext₂]; ring
  have hpt : U i.succ k = spacetimeGridExt N₁ u₀ uN U (i.1 + 1 : ℤ) (k.1 + 1 : ℤ) := by
    rw [show (i.1 + 1 : ℤ) = (i.succ.1 : ℤ) by simp,
      show (k.1 + 1 : ℤ) = ((k.1 + 1 : ℕ) : ℤ) by push_cast; ring,
      spacetimeGridExt_natCast, spatialGridExt_succ]
  rw [hfn, hpt, fderiv_add_const, ← del3ptStencil_def]

/-- **Spatial-Slice 3-Point DEL Equivalence (`rem:comp34Ld`, `rem:useLocalStencil`,
`eq:LdelXdelT`, `eq:DELLdxU`):**
For differentiable `Ld : E × E × E → ℝ`, interior spatial slices `U` satisfy
`VariationalIntegrator.IsDiscreteEulerLagrange (spatialSliceLd3pt N₁ u₀ uN Ld) U` if and only if
`del3ptStencil Ld` vanishes at every interior spacetime node `(i, j)`. -/
theorem spatialSliceDEL3pt_iff_del3ptStencil {N₀ N₁ : ℕ} (u₀ uN : E) {Ld : E × E × E → ℝ}
    (hLd : Differentiable ℝ Ld) (U : Fin (N₀ + 1) → Fin (N₁ - 1) → E) :
    VariationalIntegrator.IsDiscreteEulerLagrange (spatialSliceLd3pt N₁ u₀ uN Ld) U ↔
      ∀ i : ℕ, 0 < i → i < N₀ → ∀ j : ℕ, 0 < j → j < N₁ →
        del3ptStencil Ld (spacetimeGridExt N₁ u₀ uN U) i j = 0 :=
  spatialSliceDEL_iff_of_single (fun hi k v ↦
    spatialSliceDEL3pt_apply_single_eq_del3ptStencil u₀ uN hLd U hi k v)

/-- Evaluating the two-slice discrete Euler--Lagrange functional of `spatialSliceLd4pt` on a single
interior node perturbation `Pi.single k v` recovers `del4ptStencil` (`eq:DELLdxU`, `eq:DEL4pt`). -/
theorem spatialSliceDEL4pt_apply_single_eq_del4ptStencil {N₀ N₁ : ℕ} (u₀ uN : E)
    {Ld : E × E × E × E → ℝ} (hLd : Differentiable ℝ Ld) (U : Fin (N₀ + 1) → Fin (N₁ - 1) → E)
    {i : Fin N₀} (hi : i.1 + 1 < N₀) (k : Fin (N₁ - 1)) (v : E) :
    (fderiv ℝ (fun Y ↦ spatialSliceLd4pt N₁ u₀ uN Ld (U i.castSucc) Y) (U i.succ) +
        fderiv ℝ (fun X ↦ spatialSliceLd4pt N₁ u₀ uN Ld X (U ⟨i.1 + 2, by omega⟩)) (U i.succ))
        (Pi.single k v : Fin (N₁ - 1) → E) =
      del4ptStencil Ld (spacetimeGridExt N₁ u₀ uN U) (i.1 + 1 : ℤ) (k.1 + 1 : ℤ) v := by
  have hdY : DifferentiableAt ℝ
      (fun Y ↦ spatialSliceLd4pt N₁ u₀ uN Ld (U i.castSucc) Y) (U i.succ) :=
    DifferentiableAt.fun_sum fun j _ ↦ hLd.differentiableAt.comp (U i.succ)
      ((differentiableAt_const _).prodMk (((differentiable_spatialGridExt N₁ u₀ uN j)
        (U i.succ)).prodMk ((differentiableAt_const _).prodMk
          ((differentiable_spatialGridExt N₁ u₀ uN (j + 1)) (U i.succ)))))
  have hdX : DifferentiableAt ℝ
      (fun X ↦ spatialSliceLd4pt N₁ u₀ uN Ld X (U ⟨i.1 + 2, by omega⟩)) (U i.succ) :=
    DifferentiableAt.fun_sum fun j _ ↦ hLd.differentiableAt.comp (U i.succ)
      (((differentiable_spatialGridExt N₁ u₀ uN j) (U i.succ)).prodMk
        ((differentiableAt_const _).prodMk
          (((differentiable_spatialGridExt N₁ u₀ uN (j + 1)) (U i.succ)).prodMk
            (differentiableAt_const _))))
  rw [← (hdY.hasFDerivAt.fun_add hdX.hasFDerivAt).fderiv,
    fderiv_apply_single_eq_fderiv_updateSlice (hdY.fun_add hdX) k v]
  let i₂ : Fin (N₀ + 1) := ⟨i.1 + 2, by omega⟩
  let ext₀ := spatialGridExt N₁ u₀ uN (U i.castSucc); let ext₁ := spatialGridExt N₁ u₀ uN (U i.succ)
  let ext₂ := spatialGridExt N₁ u₀ uN (U i₂)
  let S₁ := (Finset.range N₁).erase (k.1 + 1); let S₂ := S₁.erase k.1
  let C : ℝ := (∑ j ∈ S₂, Ld (ext₀ j, ext₁ j, ext₀ (j + 1), ext₁ (j + 1))) +
    ∑ j ∈ S₂, Ld (ext₁ j, ext₂ j, ext₁ (j + 1), ext₂ (j + 1))
  have hfn : (fun y : E ↦
        spatialSliceLd4pt N₁ u₀ uN Ld (U i.castSucc) (updateSlice (U i.succ) k y) +
          spatialSliceLd4pt N₁ u₀ uN Ld (updateSlice (U i.succ) k y) (U i₂)) =
      fun y : E ↦
        (Ld (y, spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) + 1) (k.1 + 1 : ℤ),
            spacetimeGridExt N₁ u₀ uN U (i.1 + 1 : ℤ) ((k.1 + 1 : ℤ) + 1),
            spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) + 1) ((k.1 + 1 : ℤ) + 1)) +
          Ld (spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) - 1) (k.1 + 1 : ℤ), y,
            spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) - 1) ((k.1 + 1 : ℤ) + 1),
            spacetimeGridExt N₁ u₀ uN U (i.1 + 1 : ℤ) ((k.1 + 1 : ℤ) + 1)) +
          Ld (spacetimeGridExt N₁ u₀ uN U (i.1 + 1 : ℤ) ((k.1 + 1 : ℤ) - 1),
            spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) + 1) ((k.1 + 1 : ℤ) - 1), y,
            spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) + 1) (k.1 + 1 : ℤ)) +
          Ld (spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) - 1) ((k.1 + 1 : ℤ) - 1),
            spacetimeGridExt N₁ u₀ uN U (i.1 + 1 : ℤ) ((k.1 + 1 : ℤ) - 1),
            spacetimeGridExt N₁ u₀ uN U ((i.1 + 1 : ℤ) - 1) (k.1 + 1 : ℤ), y)) + C := by
    ext y
    have hk1 : k.1 + 1 ∈ Finset.range N₁ := Finset.mem_range.mpr (by omega)
    have hk0 : k.1 ∈ S₁ := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hA1 := (Finset.add_sum_erase (Finset.range N₁)
      (fun j ↦ Ld (ext₀ j, spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₀ (j + 1),
        spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1))) hk1).symm
    have hA2 := (Finset.add_sum_erase S₁
      (fun j ↦ Ld (ext₀ j, spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₀ (j + 1),
        spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1))) hk0).symm
    have hB1 := (Finset.add_sum_erase (Finset.range N₁)
      (fun j ↦ Ld (spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₂ j,
        spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1), ext₂ (j + 1))) hk1).symm
    have hB2 := (Finset.add_sum_erase S₁
      (fun j ↦ Ld (spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₂ j,
        spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1), ext₂ (j + 1))) hk0).symm
    have hs1 : (∑ j ∈ S₂,
        Ld (ext₀ j, spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₀ (j + 1),
          spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1))) =
        ∑ j ∈ S₂, Ld (ext₀ j, ext₁ j, ext₀ (j + 1), ext₁ (j + 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj0 := (Finset.mem_erase.mp hj).1
        have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [spatialGridExt_updateSlice, hj1, show j + 1 ≠ k.1 + 1 by omega, ↓reduceIte, ext₁]
    have hs2 : (∑ j ∈ S₂,
        Ld (spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₂ j,
          spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1), ext₂ (j + 1))) =
        ∑ j ∈ S₂, Ld (ext₁ j, ext₂ j, ext₁ (j + 1), ext₂ (j + 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj0 := (Finset.mem_erase.mp hj).1
        have hj1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [spatialGridExt_updateSlice, hj1, show j + 1 ≠ k.1 + 1 by omega, ↓reduceIte, ext₁]
    rw [spatialSliceLd4pt_def, spatialSliceLd4pt_def]
    change (∑ j ∈ Finset.range N₁,
        Ld (ext₀ j, spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₀ (j + 1),
          spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1))) +
      (∑ j ∈ Finset.range N₁,
        Ld (spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) j, ext₂ j,
          spatialGridExt N₁ u₀ uN (updateSlice (U i.succ) k y) (j + 1), ext₂ (j + 1))) = _
    rw [hA1, hA2, hB1, hB2, hs1, hs2,
      show ((i.1 + 1 : ℤ) - 1) = (i.castSucc.1 : ℤ) by simp,
      show ((i.1 + 1 : ℤ) + 1) = (i₂.1 : ℤ) by dsimp [i₂]; omega,
      show (i.1 + 1 : ℤ) = (i.succ.1 : ℤ) by simp, show ((k.1 + 1 : ℤ) - 1) = (k.1 : ℤ) by ring,
      show ((k.1 + 1 : ℤ) + 1) = ((k.1 + 2 : ℕ) : ℤ) by push_cast; ring,
      show (k.1 + 1 : ℤ) = ((k.1 + 1 : ℕ) : ℤ) by push_cast; ring,
      spacetimeGridExt_natCast N₁ u₀ uN U i₂ (k.1 + 1),
      spacetimeGridExt_natCast N₁ u₀ uN U i.succ (k.1 + 2),
      spacetimeGridExt_natCast N₁ u₀ uN U i₂ (k.1 + 2),
      spacetimeGridExt_natCast N₁ u₀ uN U i.castSucc (k.1 + 1),
      spacetimeGridExt_natCast N₁ u₀ uN U i.castSucc (k.1 + 2),
      spacetimeGridExt_natCast N₁ u₀ uN U i.succ k.1, spacetimeGridExt_natCast N₁ u₀ uN U i₂ k.1,
      spacetimeGridExt_natCast N₁ u₀ uN U i.castSucc k.1]
    simp only [spatialGridExt_updateSlice, ↓reduceIte,
      show k.1 + 1 + 1 ≠ k.1 + 1 by omega, show k.1 ≠ k.1 + 1 by omega, C]
    rw [show k.1 + 1 + 1 = k.1 + 2 by omega]; dsimp only [ext₀, ext₁, ext₂]; ring
  have hpt : U i.succ k = spacetimeGridExt N₁ u₀ uN U (i.1 + 1 : ℤ) (k.1 + 1 : ℤ) := by
    rw [show (i.1 + 1 : ℤ) = (i.succ.1 : ℤ) by simp,
      show (k.1 + 1 : ℤ) = ((k.1 + 1 : ℕ) : ℤ) by push_cast; ring,
      spacetimeGridExt_natCast, spatialGridExt_succ]
  rw [hfn, hpt, fderiv_add_const, ← del4ptStencil_def]

/-- **Spatial-Slice 4-Point DEL Equivalence (`rem:comp34Ld`, `rem:useLocalStencil`,
`eq:LdelXdelT4`, `eq:DELLdxU`):**
For differentiable `Ld : E × E × E × E → ℝ`, interior spatial slices `U` satisfy
`VariationalIntegrator.IsDiscreteEulerLagrange (spatialSliceLd4pt N₁ u₀ uN Ld) U` if and only if
`del4ptStencil Ld` vanishes at every interior spacetime node `(i, j)`. -/
theorem spatialSliceDEL4pt_iff_del4ptStencil {N₀ N₁ : ℕ} (u₀ uN : E)
    {Ld : E × E × E × E → ℝ} (hLd : Differentiable ℝ Ld)
    (U : Fin (N₀ + 1) → Fin (N₁ - 1) → E) :
    VariationalIntegrator.IsDiscreteEulerLagrange (spatialSliceLd4pt N₁ u₀ uN Ld) U ↔
      ∀ i : ℕ, 0 < i → i < N₀ → ∀ j : ℕ, 0 < j → j < N₁ →
        del4ptStencil Ld (spacetimeGridExt N₁ u₀ uN U) i j = 0 :=
  spatialSliceDEL_iff_of_single (fun hi k v ↦
    spatialSliceDEL4pt_apply_single_eq_del4ptStencil u₀ uN hLd U hi k v)

end NormedSliceDEL

end SpatialSliceDEL

end Papers.arxiv_2308_05082
