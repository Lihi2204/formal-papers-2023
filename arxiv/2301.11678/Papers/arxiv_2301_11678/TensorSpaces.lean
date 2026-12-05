module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

import Mathlib.GroupTheory.Perm.Fin

/-!
# Symmetric $p$-Tensors, Order Casts, Symmetrization, and Contractions

Foundational tensor types, order reindexing, permutation action, symmetry submodules, the
orthogonal symmetrizer `P_{\mathrm{sym}}`, and single- and multi-vector contractions on
`EuclideanSpace ℝ (Fin n)` matching Section 2 of `arXiv:2301.11678v2`:

- **Canonical carrier**: `Tensor n p` abbreviates
  `ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ`, matching the
  codomain of `iteratedFDeriv ℝ p f x` and carrying the injective/operator `2`-norm `‖T‖`.
- **Symmetry and projection**: `castOrder`, `permAct`, `IsSymmetric` (bridged to
  `MultilinearMap.IsSymmetric`), `symTensorSubmodule`, `symmetrize` (`P_{\mathrm{sym}}`), and
  `symmetrizeCLM`.
- **Vector contractions**: `applyVec` (`T[s]`), `applyVecRight`, `applyVecCLM`, and
  `contractVecPow` (`T[s]^j`).

## Main declarations

- `Papers.«arxiv-2301.11678».Tensor`, `Papers.«arxiv-2301.11678».castOrder`,
  `Papers.«arxiv-2301.11678».permAct`, `Papers.«arxiv-2301.11678».IsSymmetric`,
  `Papers.«arxiv-2301.11678».symTensorSubmodule`, `Papers.«arxiv-2301.11678».symmetrize`,
  `Papers.«arxiv-2301.11678».symmetrizeCLM`.
- `Papers.«arxiv-2301.11678».applyVec`, `Papers.«arxiv-2301.11678».applyVecRight`,
  `Papers.«arxiv-2301.11678».applyVecCLM`, `Papers.«arxiv-2301.11678».contractVecPow`,
  `Papers.«arxiv-2301.11678».applyVec_castOrder_contractVecPow`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 2 (lines 27–60): `Tensor`, `applyVec`,
  `contractVecPow`, `permAct`, `IsSymmetric`, `symTensorSubmodule`, `symmetrize`.
-/

public section

namespace Papers.arxiv_2301_11678

open scoped InnerProductSpace

/-- Canonical order-`p`, dimension-`n` real tensor carrier, matching `iteratedFDeriv ℝ p f x`
and equipped with the injective/operator `2`-norm `‖T‖`. -/
abbrev Tensor (n p : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin n)) ℝ

/-! ### Order casts and permutation symmetry -/

section SymmetryAndCasts

/-- Reindex a tensor along an equality of tensor orders `h : p = q`. -/
noncomputable def castOrder {n p q : ℕ} (h : p = q) : Tensor n p ≃ₗᵢ[ℝ] Tensor n q :=
  ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (EuclideanSpace ℝ (Fin n)) ℝ (finCongr h)

theorem castOrder_def {n p q : ℕ} (h : p = q) :
    castOrder (n := n) h =
      ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (EuclideanSpace ℝ (Fin n)) ℝ (finCongr h) := by
  rfl

@[simp, grind =] theorem castOrder_apply {n p q : ℕ} (h : p = q) (T : Tensor n p)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    castOrder h T v = T (fun i ↦ v (Fin.cast h i)) := by
  rfl

@[simp, grind =] theorem castOrder_rfl {n p : ℕ} (T : Tensor n p) :
    castOrder (n := n) (rfl : p = p) T = T := by
  ext v; simp

@[simp] theorem castOrder_symm_apply {n p q : ℕ} (h : p = q) (T : Tensor n q)
    (v : Fin p → EuclideanSpace ℝ (Fin n)) :
    (castOrder h).symm T v = T (fun i ↦ v (Fin.cast h.symm i)) := by
  rfl

theorem norm_castOrder {n p q : ℕ} (h : p = q) (T : Tensor n p) :
    ‖castOrder h T‖ = ‖T‖ :=
  (castOrder h).norm_map T

/-- Permutation action `(permAct σ T) v = T (v ∘ σ)` on `Tensor n p`. -/
noncomputable def permAct {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T : Tensor n p) : Tensor n p :=
  T.domDomCongr σ

theorem permAct_def {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T : Tensor n p) :
    permAct σ T = T.domDomCongr σ := by
  rfl

@[simp, grind =] theorem permAct_apply {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T : Tensor n p)
    (v : Fin p → EuclideanSpace ℝ (Fin n)) : permAct σ T v = T (v ∘ σ) := by
  simp [permAct_def, Function.comp_def]

@[simp] theorem permAct_one {n p : ℕ} (T : Tensor n p) :
    permAct (1 : Equiv.Perm (Fin p)) T = T := by
  ext v; simp

@[simp] theorem permAct_mul {n p : ℕ} (σ τ : Equiv.Perm (Fin p)) (T : Tensor n p) :
    permAct (σ * τ) T = permAct σ (permAct τ T) := by
  ext v; simp [Function.comp_def]

@[simp] theorem permAct_add {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T₁ T₂ : Tensor n p) :
    permAct σ (T₁ + T₂) = permAct σ T₁ + permAct σ T₂ := by
  ext v; simp

@[simp] theorem permAct_sub {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T₁ T₂ : Tensor n p) :
    permAct σ (T₁ - T₂) = permAct σ T₁ - permAct σ T₂ := by
  ext v; simp

@[simp] theorem permAct_smul {n p : ℕ} (σ : Equiv.Perm (Fin p)) (c : ℝ) (T : Tensor n p) :
    permAct σ (c • T) = c • permAct σ T := by
  ext v; simp

@[simp] theorem permAct_neg {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T : Tensor n p) :
    permAct σ (-T) = -permAct σ T := by
  ext v; simp

@[simp] theorem norm_permAct {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T : Tensor n p) :
    ‖permAct σ T‖ = ‖T‖ := by
  rw [permAct_def, ContinuousMultilinearMap.norm_domDomCongr]

/-- A tensor `T : Tensor n p` is symmetric if `T.toMultilinearMap` is symmetric under mode
permutations. -/
def IsSymmetric {n p : ℕ} (T : Tensor n p) : Prop :=
  MultilinearMap.IsSymmetric T.toMultilinearMap

theorem isSymmetric_def {n p : ℕ} (T : Tensor n p) :
    IsSymmetric T = MultilinearMap.IsSymmetric T.toMultilinearMap := by
  rfl

@[simp, grind =] theorem isSymmetric_iff {n p : ℕ} {T : Tensor n p} :
    IsSymmetric T ↔
      ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → EuclideanSpace ℝ (Fin n)), T (v ∘ σ) = T v :=
  MultilinearMap.isSymmetric_iff

theorem IsSymmetric.apply_comp {n p : ℕ} {T : Tensor n p} (hT : IsSymmetric T)
    (σ : Equiv.Perm (Fin p)) (v : Fin p → EuclideanSpace ℝ (Fin n)) : T (v ∘ σ) = T v :=
  (isSymmetric_iff.mp hT) σ v

theorem IsSymmetric.permAct_eq {n p : ℕ} {T : Tensor n p} (hT : IsSymmetric T)
    (σ : Equiv.Perm (Fin p)) : permAct σ T = T := by
  ext v; simp [hT.apply_comp σ v]

theorem isSymmetric_zero (n p : ℕ) : IsSymmetric (0 : Tensor n p) :=
  MultilinearMap.IsSymmetric.zero

theorem IsSymmetric.add {n p : ℕ} {T₁ T₂ : Tensor n p} (h₁ : IsSymmetric T₁)
    (h₂ : IsSymmetric T₂) : IsSymmetric (T₁ + T₂) :=
  MultilinearMap.IsSymmetric.add h₁ h₂

theorem IsSymmetric.sub {n p : ℕ} {T₁ T₂ : Tensor n p} (h₁ : IsSymmetric T₁)
    (h₂ : IsSymmetric T₂) : IsSymmetric (T₁ - T₂) :=
  MultilinearMap.IsSymmetric.sub h₁ h₂

theorem IsSymmetric.neg {n p : ℕ} {T : Tensor n p} (hT : IsSymmetric T) : IsSymmetric (-T) :=
  MultilinearMap.IsSymmetric.neg hT

theorem IsSymmetric.smul {n p : ℕ} (c : ℝ) {T : Tensor n p} (hT : IsSymmetric T) :
    IsSymmetric (c • T) :=
  MultilinearMap.IsSymmetric.smul c hT

theorem IsSymmetric.sum {n p : ℕ} {α : Type*} (s : Finset α) {f : α → Tensor n p}
    (hf : ∀ a ∈ s, IsSymmetric (f a)) : IsSymmetric (∑ a ∈ s, f a) := by
  rw [isSymmetric_iff]; intro σ v
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun a ha ↦ (hf a ha).apply_comp σ v

theorem IsSymmetric.castOrder {n p q : ℕ} (h : p = q) {T : Tensor n p} (hT : IsSymmetric T) :
    IsSymmetric (castOrder h T) := by
  subst h; simpa using hT

/-- The linear submodule of symmetric order-`p` tensors on `EuclideanSpace ℝ (Fin n)`. -/
def symTensorSubmodule (n p : ℕ) : Submodule ℝ (Tensor n p) where
  carrier := {T | IsSymmetric T}
  zero_mem' := isSymmetric_zero n p
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hT := hT.smul c

@[simp] theorem mem_symTensorSubmodule_iff {n p : ℕ} {T : Tensor n p} :
    T ∈ symTensorSubmodule n p ↔ IsSymmetric T :=
  Iff.rfl

/-- Orthogonal projection `P_{\mathrm{sym}}(T) = (p!)⁻¹ ∑_{σ ∈ S_p} σ(T)` onto symmetric
tensors. -/
noncomputable def symmetrize {n p : ℕ} (T : Tensor n p) : Tensor n p :=
  ((Nat.factorial p : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin p), permAct σ T

theorem symmetrize_def {n p : ℕ} (T : Tensor n p) :
    symmetrize T = ((Nat.factorial p : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin p), permAct σ T := by
  rfl

@[simp, grind =] theorem symmetrize_apply {n p : ℕ} (T : Tensor n p)
    (v : Fin p → EuclideanSpace ℝ (Fin n)) :
    symmetrize T v = (Nat.factorial p : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), T (v ∘ σ) := by
  simp [symmetrize_def]

@[simp] theorem symmetrize_zero (n p : ℕ) : symmetrize (0 : Tensor n p) = 0 := by
  ext v; simp

@[simp] theorem symmetrize_add {n p : ℕ} (T₁ T₂ : Tensor n p) :
    symmetrize (T₁ + T₂) = symmetrize T₁ + symmetrize T₂ := by
  ext v; simp [Finset.sum_add_distrib, mul_add]

@[simp] theorem symmetrize_sub {n p : ℕ} (T₁ T₂ : Tensor n p) :
    symmetrize (T₁ - T₂) = symmetrize T₁ - symmetrize T₂ := by
  ext v; simp [Finset.sum_sub_distrib, mul_sub]

@[simp] theorem symmetrize_neg {n p : ℕ} (T : Tensor n p) :
    symmetrize (-T) = -symmetrize T := by
  ext v; simp [Finset.sum_neg_distrib]

@[simp] theorem symmetrize_smul {n p : ℕ} (c : ℝ) (T : Tensor n p) :
    symmetrize (c • T) = c • symmetrize T := by
  ext v; simp only [symmetrize_apply, smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

theorem symmetrize_sum {n p : ℕ} {α : Type*} (s : Finset α) (f : α → Tensor n p) :
    symmetrize (∑ a ∈ s, f a) = ∑ a ∈ s, symmetrize (f a) := by
  ext v
  simp only [symmetrize_apply, sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

@[simp] theorem symmetrize_permAct {n p : ℕ} (σ : Equiv.Perm (Fin p)) (T : Tensor n p) :
    symmetrize (permAct σ T) = symmetrize T := by
  ext v; simp only [symmetrize_apply, permAct_apply]; congr 1
  exact Fintype.sum_equiv (Equiv.mulRight σ) (fun τ ↦ T ((v ∘ τ) ∘ σ)) (fun τ ↦ T (v ∘ τ))
    fun _ ↦ rfl

theorem isSymmetric_symmetrize {n p : ℕ} (T : Tensor n p) : IsSymmetric (symmetrize T) := by
  rw [isSymmetric_iff]; intro τ v; simp only [symmetrize_apply]; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ) (fun σ ↦ T ((v ∘ τ) ∘ σ)) (fun σ ↦ T (v ∘ σ))
    fun _ ↦ rfl

theorem IsSymmetric.symmetrize_eq_self {n p : ℕ} {T : Tensor n p} (hT : IsSymmetric T) :
    symmetrize T = T := by
  have hfac : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  ext v; rw [symmetrize_apply]
  simp only [hT.apply_comp _ v, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hfac]

@[simp] theorem symmetrize_symmetrize {n p : ℕ} (T : Tensor n p) :
    symmetrize (symmetrize T) = symmetrize T :=
  (isSymmetric_symmetrize T).symmetrize_eq_self

theorem symmetrize_castOrder {n p q : ℕ} (h : p = q) (T : Tensor n p) :
    symmetrize (castOrder h T) = castOrder h (symmetrize T) := by
  subst h; simp

theorem norm_symmetrize_le {n p : ℕ} (T : Tensor n p) : ‖symmetrize T‖ ≤ ‖T‖ := by
  have hfac : (0 : ℝ) < Nat.factorial p := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rw [symmetrize_def]
  calc
    ‖((Nat.factorial p : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin p), permAct σ T‖
        = (Nat.factorial p : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin p), permAct σ T‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfac.le)]
    _ ≤ (Nat.factorial p : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin p), ‖permAct σ T‖ := by
          gcongr; exact norm_sum_le _ _
    _ = ‖T‖ := by
          simp only [norm_permAct, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hfac.ne']

/-- Continuous linear symmetrization operator `Tensor n p →L[ℝ] Tensor n p`. -/
noncomputable def symmetrizeCLM (n p : ℕ) : Tensor n p →L[ℝ] Tensor n p :=
  LinearMap.mkContinuous
    { toFun := symmetrize
      map_add' := symmetrize_add
      map_smul' := symmetrize_smul }
    1 (fun T ↦ by simpa using norm_symmetrize_le T)

@[simp, grind =] theorem symmetrizeCLM_apply {n p : ℕ} (T : Tensor n p) :
    symmetrizeCLM n p T = symmetrize T := by
  rfl

end SymmetryAndCasts

/-! ### Contractions and vector applications -/

section Contractions

/-- Apply a tensor `T : Tensor n (p + 1)` to a single vector `s` on the first mode: `T[s]`. -/
noncomputable def applyVec {n p : ℕ} (T : Tensor n (p + 1)) (s : EuclideanSpace ℝ (Fin n)) :
    Tensor n p :=
  T.curryLeft s

theorem applyVec_def {n p : ℕ} (T : Tensor n (p + 1)) (s : EuclideanSpace ℝ (Fin n)) :
    applyVec T s = T.curryLeft s := by
  rfl

@[simp, grind =] theorem applyVec_apply {n p : ℕ} (T : Tensor n (p + 1))
    (s : EuclideanSpace ℝ (Fin n)) (u : Fin p → EuclideanSpace ℝ (Fin n)) :
    applyVec T s u = T (Fin.cons s u) := by
  rfl

/-- Apply a tensor `T : Tensor n (p + 1)` to a single vector `s` on the last mode. -/
noncomputable def applyVecRight {n p : ℕ} (T : Tensor n (p + 1)) (s : EuclideanSpace ℝ (Fin n)) :
    Tensor n p :=
  MultilinearMap.mkContinuous
    { toFun := fun u ↦ T (Fin.snoc u s)
      map_update_add' := fun u i x y ↦ by
        have hupd : ∀ w : EuclideanSpace ℝ (Fin n),
            Fin.snoc (Function.update u i w) s =
              Function.update (β := fun _ : Fin (p + 1) ↦ EuclideanSpace ℝ (Fin n))
                (Fin.snoc u s) i.castSucc w := fun w ↦ by
          funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last]
          · rw [Fin.snoc_castSucc]; by_cases hj : j = i
            · subst hj; simp
            · rw [Function.update_of_ne hj,
                Function.update_of_ne (fun h ↦ hj (Fin.castSucc_inj.mp h)), Fin.snoc_castSucc]
        rw [hupd (x + y), hupd x, hupd y, T.map_update_add]
      map_update_smul' := fun u i c x ↦ by
        have hupd : ∀ w : EuclideanSpace ℝ (Fin n),
            Fin.snoc (Function.update u i w) s =
              Function.update (β := fun _ : Fin (p + 1) ↦ EuclideanSpace ℝ (Fin n))
                (Fin.snoc u s) i.castSucc w := fun w ↦ by
          funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
          · rw [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm, Fin.snoc_last]
          · rw [Fin.snoc_castSucc]; by_cases hj : j = i
            · subst hj; simp
            · rw [Function.update_of_ne hj,
                Function.update_of_ne (fun h ↦ hj (Fin.castSucc_inj.mp h)), Fin.snoc_castSucc]
        rw [hupd (c • x), hupd x, T.map_update_smul, RingHom.id_apply] }
    (‖T‖ * ‖s‖) (fun u ↦ (T.norm_map_snoc_le u s).trans_eq (by ring))

@[simp, grind =] theorem applyVecRight_apply {n p : ℕ} (T : Tensor n (p + 1))
    (s : EuclideanSpace ℝ (Fin n)) (u : Fin p → EuclideanSpace ℝ (Fin n)) :
    applyVecRight T s u = T (Fin.snoc u s) := by
  rfl

theorem IsSymmetric.applyVecRight_eq_applyVec {n p : ℕ} {T : Tensor n (p + 1)}
    (hT : IsSymmetric T) (s : EuclideanSpace ℝ (Fin n)) :
    applyVecRight T s = applyVec T s := by
  ext u
  let σ : Equiv.Perm (Fin (p + 1)) := Fin.cycleRange (Fin.last p)
  have hcomp : Fin.snoc u s = Fin.cons s u ∘ σ := by
    ext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp [σ]
    · simp [σ]
  rw [applyVecRight_apply, applyVec_apply, hcomp, hT.apply_comp]

@[simp] theorem applyVec_zero_left {n p : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    applyVec (0 : Tensor n (p + 1)) s = 0 := by
  ext u; simp

@[simp] theorem applyVec_zero_right {n p : ℕ} (T : Tensor n (p + 1)) :
    applyVec T 0 = 0 := by
  ext u; simp [applyVec_def]

@[simp] theorem applyVec_add_left {n p : ℕ} (T₁ T₂ : Tensor n (p + 1))
    (s : EuclideanSpace ℝ (Fin n)) :
    applyVec (T₁ + T₂) s = applyVec T₁ s + applyVec T₂ s := by
  ext u; simp

@[simp] theorem applyVec_sub_left {n p : ℕ} (T₁ T₂ : Tensor n (p + 1))
    (s : EuclideanSpace ℝ (Fin n)) :
    applyVec (T₁ - T₂) s = applyVec T₁ s - applyVec T₂ s := by
  ext u; simp

@[simp] theorem applyVec_neg_left {n p : ℕ} (T : Tensor n (p + 1))
    (s : EuclideanSpace ℝ (Fin n)) : applyVec (-T) s = -applyVec T s := by
  ext u; simp

@[simp] theorem applyVec_smul_left {n p : ℕ} (c : ℝ) (T : Tensor n (p + 1))
    (s : EuclideanSpace ℝ (Fin n)) : applyVec (c • T) s = c • applyVec T s := by
  ext u; simp

@[simp] theorem applyVec_add_right {n p : ℕ} (T : Tensor n (p + 1))
    (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    applyVec T (s₁ + s₂) = applyVec T s₁ + applyVec T s₂ := by
  ext u; simp [applyVec_def]

@[simp] theorem applyVec_sub_right {n p : ℕ} (T : Tensor n (p + 1))
    (s₁ s₂ : EuclideanSpace ℝ (Fin n)) :
    applyVec T (s₁ - s₂) = applyVec T s₁ - applyVec T s₂ := by
  ext u; simp [applyVec_def]

@[simp] theorem applyVec_smul_right {n p : ℕ} (T : Tensor n (p + 1)) (c : ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : applyVec T (c • s) = c • applyVec T s := by
  ext u; simp [applyVec_def]

theorem norm_applyVec_le {n p : ℕ} (T : Tensor n (p + 1)) (s : EuclideanSpace ℝ (Fin n)) :
    ‖applyVec T s‖ ≤ ‖T‖ * ‖s‖ := by
  rw [applyVec_def, ← T.curryLeft_norm]
  exact T.curryLeft.le_opNorm s

theorem IsSymmetric.applyVec {n p : ℕ} {T : Tensor n (p + 1)} (hT : IsSymmetric T)
    (s : EuclideanSpace ℝ (Fin n)) : IsSymmetric (applyVec T s) := by
  rw [isSymmetric_iff]; intro σ u; simp only [applyVec_apply]
  let σ' : Equiv.Perm (Fin (p + 1)) :=
    { toFun := Fin.cases 0 (fun j ↦ (σ j).succ)
      invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
      left_inv := fun k ↦ by induction k using Fin.cases <;> simp
      right_inv := fun k ↦ by induction k using Fin.cases <;> simp }
  have hcomp : Fin.cons s (u ∘ σ) = Fin.cons s u ∘ σ' := by
    ext k; induction k using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [hcomp]; exact hT.apply_comp σ' (Fin.cons s u)

/-- Continuous linear map `T ↦ applyVec T s` for commuting with integrals. -/
noncomputable def applyVecCLM {n p : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    Tensor n (p + 1) →L[ℝ] Tensor n p :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ applyVec T s
      map_add' := fun T₁ T₂ ↦ applyVec_add_left T₁ T₂ s
      map_smul' := fun c T ↦ applyVec_smul_left c T s }
    ‖s‖ (fun T ↦ (norm_applyVec_le T s).trans_eq (mul_comm _ _))

@[simp, grind =] theorem applyVecCLM_apply {n p : ℕ} (s : EuclideanSpace ℝ (Fin n))
    (T : Tensor n (p + 1)) : applyVecCLM s T = applyVec T s := by
  rfl

/-- Apply `T : Tensor n p` repeatedly to `j` copies of `s`, yielding `Tensor n (p - j)`. -/
noncomputable def contractVecPow {n p : ℕ} (T : Tensor n p) (j : ℕ)
    (s : EuclideanSpace ℝ (Fin n)) : Tensor n (p - j) :=
  if hj : j ≤ p then
    MultilinearMap.mkContinuous
      { toFun := fun u ↦
          T (fun k ↦ if hk : k.val < j then s else u ⟨k.val - j, by omega⟩)
        map_update_add' := fun u i x y ↦ by
          let idx : Fin p := ⟨j + i.val, by omega⟩
          have hupd : ∀ w : EuclideanSpace ℝ (Fin n),
              (fun k : Fin p ↦ if hk : k.val < j then s
                else Function.update u i w ⟨k.val - j, by omega⟩) =
              Function.update
                (fun k : Fin p ↦ if hk : k.val < j then s else u ⟨k.val - j, by omega⟩)
                idx w := fun w ↦ by
            funext k; by_cases hk : k = idx
            · subst hk; simp [idx]
            · rw [Function.update_of_ne hk]
              by_cases hklt : k.val < j
              · simp [hklt]
              · have hne : (⟨k.val - j, by omega⟩ : Fin (p - j)) ≠ i := by
                  intro heq; apply hk; apply Fin.ext
                  have := congrArg Fin.val heq; dsimp [idx] at this ⊢; omega
                simp [hklt, Function.update_of_ne hne]
          rw [hupd (x + y), hupd x, hupd y, T.map_update_add]
        map_update_smul' := fun u i c x ↦ by
          let idx : Fin p := ⟨j + i.val, by omega⟩
          have hupd : ∀ w : EuclideanSpace ℝ (Fin n),
              (fun k : Fin p ↦ if hk : k.val < j then s
                else Function.update u i w ⟨k.val - j, by omega⟩) =
              Function.update
                (fun k : Fin p ↦ if hk : k.val < j then s else u ⟨k.val - j, by omega⟩)
                idx w := fun w ↦ by
            funext k; by_cases hk : k = idx
            · subst hk; simp [idx]
            · rw [Function.update_of_ne hk]
              by_cases hklt : k.val < j
              · simp [hklt]
              · have hne : (⟨k.val - j, by omega⟩ : Fin (p - j)) ≠ i := by
                  intro heq; apply hk; apply Fin.ext
                  have := congrArg Fin.val heq; dsimp [idx] at this ⊢; omega
                simp [hklt, Function.update_of_ne hne]
          rw [hupd (c • x), hupd x, T.map_update_smul, RingHom.id_apply] }
      (‖T‖ * ‖s‖ ^ j) (fun u ↦ by
        have hle := T.le_opNorm (fun k : Fin p ↦
          if hk : k.val < j then s else u ⟨k.val - j, by omega⟩)
        let e : Fin j ⊕ Fin (p - j) ≃ Fin p :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hj))
        have hprod_equiv :
            (∏ x : Fin j ⊕ Fin (p - j), Sum.elim (fun _ ↦ ‖s‖) (fun i ↦ ‖u i‖) x) =
              ∏ k : Fin p, ‖if hk : k.val < j then s else u ⟨k.val - j, by omega⟩‖ := by
          refine Fintype.prod_equiv e _ _ fun x ↦ ?_
          rcases x with i | i
          · simp [e]
          · simp [e]
        have hprod : (∏ k : Fin p,
            ‖if hk : k.val < j then s else u ⟨k.val - j, by omega⟩‖) =
            ‖s‖ ^ j * ∏ i : Fin (p - j), ‖u i‖ := by
          rw [← hprod_equiv, Fintype.prod_sum_type]
          simp [Finset.prod_const]
        rw [Real.norm_eq_abs]
        exact hle.trans_eq (by rw [hprod, mul_assoc]))
  else 0

theorem contractVecPow_apply {n p j : ℕ} (hj : j ≤ p) (T : Tensor n p)
    (s : EuclideanSpace ℝ (Fin n)) (u : Fin (p - j) → EuclideanSpace ℝ (Fin n)) :
    contractVecPow T j s u =
      T (fun k ↦ if hk : k.val < j then s else u ⟨k.val - j, by omega⟩) := by
  simp only [contractVecPow, hj, ↓reduceDIte]; rfl

@[simp] theorem contractVecPow_zero {n p : ℕ} (T : Tensor n p) (s : EuclideanSpace ℝ (Fin n)) :
    contractVecPow T 0 s = T := by
  ext u; rw [contractVecPow_apply (Nat.zero_le p)]; congr 1

@[simp] theorem contractVecPow_one {n p : ℕ} (T : Tensor n (p + 1))
    (s : EuclideanSpace ℝ (Fin n)) : contractVecPow T 1 s = applyVec T s := by
  ext u; rw [contractVecPow_apply (Nat.le_add_left 1 p), applyVec_apply]; congr 1
  funext k; induction k using Fin.cases with
  | zero => simp
  | succ i => simp

@[simp] theorem contractVecPow_add_left {n p : ℕ} (T₁ T₂ : Tensor n p) (j : ℕ)
    (s : EuclideanSpace ℝ (Fin n)) :
    contractVecPow (T₁ + T₂) j s = contractVecPow T₁ j s + contractVecPow T₂ j s := by
  by_cases hj : j ≤ p
  · ext u; simp [contractVecPow_apply hj]
  · simp [contractVecPow, hj]

@[simp] theorem contractVecPow_sub_left {n p : ℕ} (T₁ T₂ : Tensor n p) (j : ℕ)
    (s : EuclideanSpace ℝ (Fin n)) :
    contractVecPow (T₁ - T₂) j s = contractVecPow T₁ j s - contractVecPow T₂ j s := by
  by_cases hj : j ≤ p
  · ext u; simp [contractVecPow_apply hj]
  · simp [contractVecPow, hj]

@[simp] theorem contractVecPow_smul_left {n p : ℕ} (c : ℝ) (T : Tensor n p) (j : ℕ)
    (s : EuclideanSpace ℝ (Fin n)) :
    contractVecPow (c • T) j s = c • contractVecPow T j s := by
  by_cases hj : j ≤ p
  · ext u; simp [contractVecPow_apply hj]
  · simp [contractVecPow, hj]

theorem norm_contractVecPow_le {n p j : ℕ} (T : Tensor n p) (s : EuclideanSpace ℝ (Fin n)) :
    ‖contractVecPow T j s‖ ≤ ‖T‖ * ‖s‖ ^ j := by
  by_cases hj : j ≤ p
  · simp only [contractVecPow, hj, ↓reduceDIte]
    exact MultilinearMap.mkContinuous_norm_le _ (by positivity) _
  · simp only [contractVecPow, hj, ↓reduceDIte, norm_zero]; positivity

theorem IsSymmetric.contractVecPow {n p j : ℕ} {T : Tensor n p} (hT : IsSymmetric T)
    (s : EuclideanSpace ℝ (Fin n)) : IsSymmetric (contractVecPow T j s) := by
  by_cases hj : j ≤ p
  · rw [isSymmetric_iff]; intro σ u
    simp only [contractVecPow_apply hj]
    let σ' : Equiv.Perm (Fin p) :=
      { toFun := fun k ↦
          if hk : k.val < j then k else ⟨j + (σ ⟨k.val - j, by omega⟩).val, by omega⟩
        invFun := fun k ↦
          if hk : k.val < j then k else ⟨j + (σ.symm ⟨k.val - j, by omega⟩).val, by omega⟩
        left_inv := fun k ↦ by
          by_cases hk : k.val < j
          · simp [hk]
          · apply Fin.ext; simp only [hk, ↓reduceDIte]; split_ifs
            · omega
            · simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
        right_inv := fun k ↦ by
          by_cases hk : k.val < j
          · simp [hk]
          · apply Fin.ext; simp only [hk, ↓reduceDIte]; split_ifs
            · omega
            · simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega }
    have hcomp : (fun k : Fin p ↦ if hk : k.val < j then s else (u ∘ σ) ⟨k.val - j, by omega⟩) =
        (fun k : Fin p ↦ if hk : k.val < j then s else u ⟨k.val - j, by omega⟩) ∘ σ' := by
      funext k; by_cases hk : k.val < j
      · simp [σ', hk]
      · simp [σ', hk]
    rw [hcomp, hT.apply_comp σ']
  · rw [isSymmetric_iff]; intro σ u; simp [Papers.arxiv_2301_11678.contractVecPow, hj]

theorem applyVec_castOrder_contractVecPow {n p j : ℕ} (hj : j + 1 ≤ p) (T : Tensor n p)
    (s : EuclideanSpace ℝ (Fin n)) :
    applyVec (castOrder (by omega : p - j = (p - (j + 1)) + 1) (contractVecPow T j s)) s =
      contractVecPow T (j + 1) s := by
  ext u
  rw [applyVec_apply, castOrder_apply, contractVecPow_apply (Nat.le_of_succ_le hj),
    contractVecPow_apply hj]
  congr 1; funext k; by_cases hlt : k.val < j
  · have hlt1 : k.val < j + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hlt1]
  · by_cases heq : k.val = j
    · simp [heq]
    · have hnot : ¬ k.val < j + 1 := by omega
      have hsucc : Fin.cast (by omega : p - j = (p - (j + 1)) + 1) ⟨k.val - j, by omega⟩ =
          (⟨k.val - (j + 1), by omega⟩ : Fin (p - (j + 1))).succ := by
        apply Fin.ext; simp; omega
      simp only [hlt, hnot, ↓reduceDIte, hsucc, Fin.cons_succ]

end Contractions

end Papers.arxiv_2301_11678
