module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzhou Qiu, E. Alper Yıldırım, "Polyhedral
   Properties of RLT Relaxations of Nonconvex Quadratic Programs and Their Implications on Exact
   Relaxations", arXiv:2303.15073, https://arxiv.org/abs/2303.15073, DOI:
   https://doi.org/10.1007/s10107-024-02070-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SymmFrobenius
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Foundational Definitions for Quadratic Programs and RLT Relaxations

This module establishes the core definitions, polyhedral presentations, recession cones, and
extended-real optimal values for nonconvex quadratic programs `(QP)` and their
Reformulation-Linearization Technique `(RLT)` linear programming relaxations, over general finite
index types `n`, `m`, and `p` with symmetric matrix variables in `Matrix.SymmFrobenius n`.

## Main declarations

- `Papers.arxiv_2303_15073.symmOuter`, `Papers.arxiv_2303_15073.symmCross`: symmetric
  rank-one outer product $x x^\top$ and symmetrized cross product $\frac{1}{2}(x y^\top + y x^\top)$
  in `Matrix.SymmFrobenius n`.
- `Papers.arxiv_2303_15073.qpObj`, `Papers.arxiv_2303_15073.rltObj`,
  `Papers.arxiv_2303_15073.rltObjLinearMap`: quadratic objective
  $q(x) = \frac{1}{2} x^\top Q x + c^\top x$ and linearized RLT objective
  $\frac{1}{2}\langle Q, X \rangle + c^\top x$.
- `Papers.arxiv_2303_15073.qpConstraintMatrix`, `Papers.arxiv_2303_15073.qpConstraintRhs`,
  `Papers.arxiv_2303_15073.qpFeasible`, `Papers.arxiv_2303_15073.qpRecession`: QP feasible
  polyhedron $F = \{x : G^\top x \le g,\, H^\top x = h\}$, its half-space matrix form, its
  recession cone $F_\infty$, and its active-constraint extreme-point characterization.
- `Papers.arxiv_2303_15073.qpOptVal`, `Papers.arxiv_2303_15073.rltOptVal`,
  `Papers.arxiv_2303_15073.IsRLTExact`: extended-real optimal values
  $\ell^*, \ell_R^* \in \mathrm{EReal}$ and exactness predicate $\ell_R^* = \ell^*$.

## Source correspondence

Formalizes foundational definitions and immediate properties from `arXiv:2303.15073` (Section 1
and Section 2):
- `\eqref{def_qx}`, `\eqref{def_F}`: `qpObj`, `qpFeasible`.
- `\eqref{def_Dinf}`: `qpRecession`, `recessionCone_qpFeasible_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

/-! ### Private polyhedral and extended-real helpers -/

section PrivateHelpers

private lemma isConvexPolyhedron_of_polyhedron
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] [Finite ι]
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    TauCeti.IsConvexPolyhedron (TauCeti.polyhedron f c) := by
  let g : ι → (E →ᴬ[ℝ] ℝ) := fun i ↦
    ContinuousAffineMap.const ℝ E (c i) -
      (ContinuousLinearMap.mk (f i) (f i).continuous_of_finiteDimensional).toContinuousAffineMap
  have hcarrier : TauCeti.polyhedron f c = {x : E | ∀ i, g i x ≤ 0} := by
    ext x; simp [g, TauCeti.mem_polyhedron]
  rw [hcarrier]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

private lemma isClosed_of_polyhedron
    {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) :
    IsClosed (TauCeti.polyhedron f c) := by
  have hcarrier : TauCeti.polyhedron f c = ⋂ i : ι, {x : E | c i ≤ f i x} := by
    ext x; simp [TauCeti.mem_polyhedron]
  rw [hcarrier]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (f i).continuous_of_finiteDimensional

private lemma recessionCone_of_polyhedron
    {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (f : ι → Module.Dual ℝ E) (c : ι → ℝ) (hne : (TauCeti.polyhedron f c).Nonempty) :
    (Set.recessionCone ℝ (TauCeti.polyhedron f c) : Set E) = {v : E | ∀ i, 0 ≤ f i v} := by
  let g : ι → (E →ᵃ[ℝ] ℝ) := fun i ↦ AffineMap.const ℝ E (c i) - (f i).toAffineMap
  have hcarrier : TauCeti.polyhedron f c = {x : E | ∀ i, g i x ≤ 0} := by
    ext x; simp [g, TauCeti.mem_polyhedron]
  rw [hcarrier, Set.recessionCone_setOf_forall_eq g (hcarrier ▸ hne)]
  ext v; simp [g]

private lemma sInf_ereal_image_eq_top_iff {α : Type*} (f : α → ℝ) (S : Set α) :
    sInf ((fun x ↦ (f x : EReal)) '' S) = ⊤ ↔ S = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hle : sInf ((fun y ↦ (f y : EReal)) '' S) ≤ (f x : EReal) := sInf_le ⟨x, hx, rfl⟩
  rw [h] at hle
  exact (EReal.coe_lt_top (f x)).not_ge hle

private lemma sInf_ereal_image_le_of_mem {α : Type*} (f : α → ℝ) {S : Set α} {x : α} (hx : x ∈ S) :
    sInf ((fun y ↦ (f y : EReal)) '' S) ≤ (f x : EReal) :=
  sInf_le ⟨x, hx, rfl⟩

private lemma le_sInf_ereal_image_iff {α : Type*} (f : α → ℝ) (S : Set α) (r : ℝ) :
    (r : EReal) ≤ sInf ((fun y ↦ (f y : EReal)) '' S) ↔ ∀ x ∈ S, r ≤ f x := by
  simp only [le_sInf_iff, Set.forall_mem_image, EReal.coe_le_coe_iff]

private lemma sInf_ereal_image_eq_bot_iff {α : Type*} (f : α → ℝ) (S : Set α) :
    sInf ((fun y ↦ (f y : EReal)) '' S) = ⊥ ↔ ∀ M : ℝ, ∃ x ∈ S, f x < M := by
  constructor
  · intro h M
    have hlt : sInf ((fun y ↦ (f y : EReal)) '' S) < (M : EReal) := h ▸ EReal.bot_lt_coe M
    obtain ⟨_, ⟨x, hx, rfl⟩, hfx⟩ := sInf_lt_iff.mp hlt
    exact ⟨x, hx, EReal.coe_lt_coe_iff.mp hfx⟩
  · intro h
    refine (EReal.eq_bot_iff_forall_lt _).mpr fun M ↦ ?_
    obtain ⟨x, hx, hfx⟩ := h M
    exact (sInf_ereal_image_le_of_mem f hx).trans_lt (EReal.coe_lt_coe_iff.mpr hfx)

private lemma sInf_ereal_image_ne_top_and_ne_bot_iff {α : Type*} (f : α → ℝ) (S : Set α) :
    sInf ((fun y ↦ (f y : EReal)) '' S) ≠ ⊤ ∧ sInf ((fun y ↦ (f y : EReal)) '' S) ≠ ⊥ ↔
      S.Nonempty ∧ BddBelow (f '' S) := by
  rw [ne_eq, sInf_ereal_image_eq_top_iff, ← ne_eq, ← Set.nonempty_iff_ne_empty,
    ne_eq, sInf_ereal_image_eq_bot_iff]
  refine and_congr_right fun _ ↦ ?_
  push Not
  simp only [BddBelow, Set.Nonempty, lowerBounds, Set.forall_mem_image, Set.mem_ofPred_eq]

private lemma isMinOn_iff_eq_sInf_ereal_image {α : Type*} (f : α → ℝ) {S : Set α} {x : α}
    (hx : x ∈ S) :
    IsMinOn f S x ↔ (f x : EReal) = sInf ((fun y ↦ (f y : EReal)) '' S) := by
  refine ⟨fun hmin ↦ le_antisymm ((le_sInf_ereal_image_iff f S (f x)).mpr fun y hy ↦ hmin hy)
    (sInf_ereal_image_le_of_mem f hx), fun heq y hy ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp (heq ▸ sInf_ereal_image_le_of_mem f hy)

end PrivateHelpers

/-! ### Symmetric outer and cross products -/

section SymmProducts
variable {n : Type*}

/-- Symmetric rank-one outer product $x x^\top \in \mathbb{S}^n$ of a vector `x : n → ℝ`. -/
def symmOuter (x : n → ℝ) : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.vecMulVec x x) <| by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

lemma symmOuter_def (x : n → ℝ) : (symmOuter x).toMatrix = Matrix.vecMulVec x x := rfl

@[simp, grind =] lemma toMatrix_symmOuter_apply (x : n → ℝ) (i j : n) :
    (symmOuter x).toMatrix i j = x i * x j := rfl

/-- Symmetrized rank-two cross product $\frac{1}{2}(x y^\top + y x^\top) \in \mathbb{S}^n$ of
vectors `x y : n → ℝ`. -/
noncomputable def symmCross (x y : n → ℝ) : Matrix.SymmFrobenius n :=
  Matrix.SymmFrobenius.ofIsSymm
    ((1 / 2 : ℝ) • (Matrix.vecMulVec x y + Matrix.vecMulVec y x)) <| by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    ring

lemma symmCross_def (x y : n → ℝ) :
    (symmCross x y).toMatrix = (1 / 2 : ℝ) • (Matrix.vecMulVec x y + Matrix.vecMulVec y x) := rfl

@[simp, grind =] lemma toMatrix_symmCross_apply (x y : n → ℝ) (i j : n) :
    (symmCross x y).toMatrix i j = (1 / 2 : ℝ) * (x i * y j + y i * x j) := rfl

/-- Commutativity `symmCross x y = symmCross y x`. -/
theorem symmCross_comm (x y : n → ℝ) : symmCross x y = symmCross y x := by
  ext i j; simp only [toMatrix_symmCross_apply]; ring

@[simp, grind =] lemma symmCross_self (x : n → ℝ) : symmCross x x = symmOuter x := by
  ext i j; simp only [toMatrix_symmCross_apply, toMatrix_symmOuter_apply]; ring

@[simp, grind =] lemma symmOuter_zero : symmOuter (0 : n → ℝ) = 0 := by ext i j; simp

@[simp, grind =] lemma symmOuter_neg (x : n → ℝ) : symmOuter (-x) = symmOuter x := by ext i j; simp

/-- Scaling `x` by `t` scales `symmOuter x` by `t ^ 2`. -/
theorem symmOuter_smul (t : ℝ) (x : n → ℝ) : symmOuter (t • x) = (t ^ 2) • symmOuter x := by
  ext i j
  simp only [toMatrix_symmOuter_apply, Pi.smul_apply, smul_eq_mul, map_smul, Matrix.smul_apply]
  ring

/-- `symmOuter x` vanishes if and only if `x = 0`. -/
@[simp, grind =] theorem symmOuter_eq_zero_iff {x : n → ℝ} : symmOuter x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by simp [hx]⟩
  ext i
  have hi : (symmOuter x).toMatrix i i = 0 := by rw [h, map_zero]; rfl
  simpa only [toMatrix_symmOuter_apply, mul_self_eq_zero, Pi.zero_apply] using hi

@[simp, grind =] lemma symmCross_zero_left (y : n → ℝ) : symmCross 0 y = 0 := by ext i j; simp
@[simp, grind =] lemma symmCross_zero_right (x : n → ℝ) : symmCross x 0 = 0 := by ext i j; simp

@[simp, grind =] lemma symmCross_neg_left (x y : n → ℝ) : symmCross (-x) y = -symmCross x y := by
  ext i j; simp only [toMatrix_symmCross_apply, Pi.neg_apply, map_neg, Matrix.neg_apply]; ring

@[simp, grind =] lemma symmCross_neg_right (x y : n → ℝ) : symmCross x (-y) = -symmCross x y := by
  rw [symmCross_comm, symmCross_neg_left, symmCross_comm]

lemma symmCross_smul_left (t : ℝ) (x y : n → ℝ) : symmCross (t • x) y = t • symmCross x y := by
  ext i j
  simp only [toMatrix_symmCross_apply, Pi.smul_apply, smul_eq_mul, map_smul, Matrix.smul_apply]
  ring

lemma symmCross_smul_right (t : ℝ) (x y : n → ℝ) : symmCross x (t • y) = t • symmCross x y := by
  rw [symmCross_comm, symmCross_smul_left, symmCross_comm]

lemma symmCross_add_left (x₁ x₂ y : n → ℝ) :
    symmCross (x₁ + x₂) y = symmCross x₁ y + symmCross x₂ y := by
  ext i j; simp only [toMatrix_symmCross_apply, Pi.add_apply, map_add, Matrix.add_apply]; ring

lemma symmCross_add_right (x y₁ y₂ : n → ℝ) :
    symmCross x (y₁ + y₂) = symmCross x y₁ + symmCross x y₂ := by
  rw [symmCross_comm, symmCross_add_left, symmCross_comm y₁ x, symmCross_comm y₂ x]

/-- Expansion of `symmOuter (x + d)` into outer and cross products. -/
theorem symmOuter_add (x d : n → ℝ) :
    symmOuter (x + d) = symmOuter x + 2 • symmCross x d + symmOuter d := by
  ext i j
  simp only [toMatrix_symmOuter_apply, toMatrix_symmCross_apply, Pi.add_apply, map_add,
    Matrix.add_apply, two_nsmul]
  ring

section Inner
variable [Fintype n]

/-- Frobenius inner product of `Q` with `symmOuter x` equals the quadratic form `x ⬝ᵥ (Q *ᵥ x)`. -/
@[simp, grind =] theorem inner_symmOuter (Q : Matrix.SymmFrobenius n) (x : n → ℝ) :
    inner ℝ Q (symmOuter x) = x ⬝ᵥ (Q.toMatrix *ᵥ x) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [toMatrix_symmOuter_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Frobenius inner product of `Q` with `symmCross x y` equals the bilinear form
`x ⬝ᵥ (Q *ᵥ y)`. -/
@[simp, grind =] theorem inner_symmCross (Q : Matrix.SymmFrobenius n) (x y : n → ℝ) :
    inner ℝ Q (symmCross x y) = x ⬝ᵥ (Q.toMatrix *ᵥ y) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  have h1 : (∑ i : n, ∑ j : n, Q.toMatrix i j * ((1 / 2 : ℝ) * (x i * y j + y i * x j))) =
      (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, Q.toMatrix i j * (x i * y j)) +
        (1 / 2 : ℝ) * (∑ i : n, ∑ j : n, Q.toMatrix i j * (y i * x j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : n, ∑ j : n, Q.toMatrix i j * (y i * x j)) =
      ∑ i : n, ∑ j : n, Q.toMatrix i j * (x i * y j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Q.toMatrix_apply_comm j i]; ring
  simp only [toMatrix_symmCross_apply]
  rw [h1, h2]
  have h3 : (∑ i : n, ∑ j : n, Q.toMatrix i j * (x i * y j)) = x ⬝ᵥ (Q.toMatrix *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h3]; ring

end Inner
end SymmProducts

/-! ### Quadratic and RLT objective functions -/

section Objectives
variable {n : Type*} [Fintype n]

/-- Quadratic program objective function $q(x) = \frac{1}{2} x^\top Q x + c^\top x$. -/
noncomputable def qpObj (Q : Matrix.SymmFrobenius n) (c x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (Q.toMatrix *ᵥ x)) + c ⬝ᵥ x

lemma qpObj_def (Q : Matrix.SymmFrobenius n) (c x : n → ℝ) :
    qpObj Q c x = (1 / 2 : ℝ) * (x ⬝ᵥ (Q.toMatrix *ᵥ x)) + c ⬝ᵥ x := rfl

@[simp, grind =] lemma qpObj_zero (Q : Matrix.SymmFrobenius n) (c : n → ℝ) :
    qpObj Q c 0 = 0 := by simp [qpObj]

/-- Continuity of `qpObj Q c` on `n → ℝ`. -/
theorem continuous_qpObj (Q : Matrix.SymmFrobenius n) (c : n → ℝ) : Continuous (qpObj Q c) := by
  unfold qpObj
  have hmul : Continuous fun x : n → ℝ ↦ Q.toMatrix *ᵥ x :=
    Q.toMatrix.mulVecLin.continuous_of_finiteDimensional
  have hdot : Continuous fun x : n → ℝ ↦ x ⬝ᵥ (Q.toMatrix *ᵥ x) := by
    have hsum : ∀ s : Finset n, Continuous fun x : n → ℝ ↦ ∑ i ∈ s, x i * (Q.toMatrix *ᵥ x) i := by
      intro s
      classical
      refine Finset.induction_on s (by simpa using continuous_const) fun i s hi ih ↦ ?_
      have hterm : Continuous fun x : n → ℝ ↦ x i * (Q.toMatrix *ᵥ x) i :=
        Continuous.mul (continuous_apply i) ((continuous_apply i).comp hmul)
      have hadd : Continuous fun x : n → ℝ ↦
          x i * (Q.toMatrix *ᵥ x) i + ∑ j ∈ s, x j * (Q.toMatrix *ᵥ x) j := hterm.add ih
      simpa only [Finset.sum_insert hi] using hadd
    exact hsum Finset.univ
  have hlin : Continuous fun x : n → ℝ ↦ c ⬝ᵥ x := by
    let ℓ : (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ c ⬝ᵥ x
        map_add' := dotProduct_add c
        map_smul' := fun t x ↦ by simp [dotProduct_smul] }
    exact ℓ.continuous_of_finiteDimensional
  exact (continuous_const.mul hdot).add hlin

/-- Linearized RLT objective function $\frac{1}{2}\langle Q, X \rangle + c^\top x$ on
`(n → ℝ) × Matrix.SymmFrobenius n`. -/
noncomputable def rltObj (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (z : (n → ℝ) × Matrix.SymmFrobenius n) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ Q z.2 + c ⬝ᵥ z.1

lemma rltObj_def (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltObj Q c z = (1 / 2 : ℝ) * inner ℝ Q z.2 + c ⬝ᵥ z.1 := rfl

@[simp, grind =] lemma rltObj_zero (Q : Matrix.SymmFrobenius n) (c : n → ℝ) :
    rltObj Q c 0 = 0 := by simp [rltObj]

/-- `rltObj Q c` as an `ℝ`-linear functional on `(n → ℝ) × Matrix.SymmFrobenius n`. -/
noncomputable def rltObjLinearMap (Q : Matrix.SymmFrobenius n) (c : n → ℝ) :
    ((n → ℝ) × Matrix.SymmFrobenius n) →ₗ[ℝ] ℝ where
  toFun := rltObj Q c
  map_add' z₁ z₂ := by
    simp only [rltObj, Prod.fst_add, Prod.snd_add, inner_add_right, dotProduct_add]; ring
  map_smul' t z := by
    simp only [rltObj, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, dotProduct_smul,
      smul_eq_mul, RingHom.id_apply]; ring

lemma rltObjLinearMap_def (Q : Matrix.SymmFrobenius n) (c : n → ℝ) :
    (rltObjLinearMap Q c : ((n → ℝ) × Matrix.SymmFrobenius n) → ℝ) = rltObj Q c := rfl

@[simp, grind =] lemma rltObjLinearMap_apply (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (z : (n → ℝ) × Matrix.SymmFrobenius n) : rltObjLinearMap Q c z = rltObj Q c z := rfl

lemma rltObj_add (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (z₁ z₂ : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltObj Q c (z₁ + z₂) = rltObj Q c z₁ + rltObj Q c z₂ := (rltObjLinearMap Q c).map_add z₁ z₂

lemma rltObj_smul (Q : Matrix.SymmFrobenius n) (c : n → ℝ) (t : ℝ)
    (z : (n → ℝ) × Matrix.SymmFrobenius n) :
    rltObj Q c (t • z) = t * rltObj Q c z := (rltObjLinearMap Q c).map_smul t z

/-- Continuity of `rltObj Q c`. -/
theorem continuous_rltObj (Q : Matrix.SymmFrobenius n) (c : n → ℝ) : Continuous (rltObj Q c) :=
  (rltObjLinearMap Q c).continuous_of_finiteDimensional

/-- Evaluating `rltObj Q c` on a lifted rank-one point `(x, symmOuter x)` recovers `qpObj Q c x`. -/
@[simp, grind =] theorem rltObj_symmOuter (Q : Matrix.SymmFrobenius n) (c x : n → ℝ) :
    rltObj Q c (x, symmOuter x) = qpObj Q c x := by simp [rltObj, qpObj]

/-- Evaluating `rltObj Q c` on the midpoint cross lift `((1/2) • (v₁ + v₂), symmCross v₁ v₂)`
yields `(1 / 2) * (v₁ ⬝ᵥ (Q *ᵥ v₂) + c ⬝ᵥ (v₁ + v₂))`. -/
theorem rltObj_symmCross (Q : Matrix.SymmFrobenius n) (c v₁ v₂ : n → ℝ) :
    rltObj Q c ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) =
      (1 / 2 : ℝ) * (v₁ ⬝ᵥ (Q.toMatrix *ᵥ v₂) + c ⬝ᵥ (v₁ + v₂)) := by
  simp only [rltObj, inner_symmCross, dotProduct_smul, smul_eq_mul]; ring

end Objectives

/-! ### QP feasible polyhedron and recession cone -/

section QPFeasible
variable {n m p : Type*}

/-- Stacked inequality constraint matrix `[Gᵀ; Hᵀ; -Hᵀ]` encoding `Gᵀ *ᵥ x ≤ g ∧ Hᵀ *ᵥ x = h` as a
single half-space system. -/
def qpConstraintMatrix (G : Matrix n m ℝ) (H : Matrix n p ℝ) : Matrix (m ⊕ p ⊕ p) n ℝ :=
  Matrix.of (Sum.elim Gᵀ (Sum.elim Hᵀ (-Hᵀ)))

lemma qpConstraintMatrix_def (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    qpConstraintMatrix G H = Matrix.of (Sum.elim Gᵀ (Sum.elim Hᵀ (-Hᵀ))) := rfl

@[simp, grind =] lemma qpConstraintMatrix_apply_inl (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (i : m) (j : n) : qpConstraintMatrix G H (Sum.inl i) j = G j i := rfl
@[simp, grind =] lemma qpConstraintMatrix_apply_inr_inl (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (k : p) (j : n) : qpConstraintMatrix G H (Sum.inr (Sum.inl k)) j = H j k := rfl
@[simp, grind =] lemma qpConstraintMatrix_apply_inr_inr (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (k : p) (j : n) : qpConstraintMatrix G H (Sum.inr (Sum.inr k)) j = -H j k := rfl

/-- Stacked right-hand side vector `[g; h; -h]` matching `qpConstraintMatrix`. -/
def qpConstraintRhs (g : m → ℝ) (h : p → ℝ) : (m ⊕ p ⊕ p) → ℝ :=
  Sum.elim g (Sum.elim h (-h))

lemma qpConstraintRhs_def (g : m → ℝ) (h : p → ℝ) :
    qpConstraintRhs g h = Sum.elim g (Sum.elim h (-h)) := rfl

@[simp, grind =] lemma qpConstraintRhs_inl (g : m → ℝ) (h : p → ℝ) (i : m) :
    qpConstraintRhs g h (Sum.inl i) = g i := rfl
@[simp, grind =] lemma qpConstraintRhs_inr_inl (g : m → ℝ) (h : p → ℝ) (k : p) :
    qpConstraintRhs g h (Sum.inr (Sum.inl k)) = h k := rfl
@[simp, grind =] lemma qpConstraintRhs_inr_inr (g : m → ℝ) (h : p → ℝ) (k : p) :
    qpConstraintRhs g h (Sum.inr (Sum.inr k)) = -h k := rfl

variable [Fintype n]

@[simp, grind =] lemma qpConstraintMatrix_mulVec_inl (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (x : n → ℝ) (i : m) : (qpConstraintMatrix G H *ᵥ x) (Sum.inl i) = (Gᵀ *ᵥ x) i := rfl
@[simp, grind =] lemma qpConstraintMatrix_mulVec_inr_inl (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (x : n → ℝ) (k : p) : (qpConstraintMatrix G H *ᵥ x) (Sum.inr (Sum.inl k)) = (Hᵀ *ᵥ x) k := rfl
@[simp, grind =] lemma qpConstraintMatrix_mulVec_inr_inr (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (x : n → ℝ) (k : p) :
    (qpConstraintMatrix G H *ᵥ x) (Sum.inr (Sum.inr k)) = -(Hᵀ *ᵥ x) k := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- Feasible polyhedron $F = \{x \in \mathbb{R}^n : G^\top x \le g,\; H^\top x = h\}$ of `(QP)`. -/
def qpFeasible (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) : Set (n → ℝ) :=
  {x | Gᵀ *ᵥ x ≤ g ∧ Hᵀ *ᵥ x = h}

lemma qpFeasible_def (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    qpFeasible G g H h = {x | Gᵀ *ᵥ x ≤ g ∧ Hᵀ *ᵥ x = h} := rfl

@[simp, grind =] lemma mem_qpFeasible_iff {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ}
    {h : p → ℝ} {x : n → ℝ} : x ∈ qpFeasible G g H h ↔ Gᵀ *ᵥ x ≤ g ∧ Hᵀ *ᵥ x = h := Iff.rfl

/-- `qpFeasible G g H h` coincides with the matrix half-space polyhedron cut out by
`qpConstraintMatrix G H` and `qpConstraintRhs g h`. -/
theorem qpFeasible_eq_halfspacePolyhedron (G : Matrix n m ℝ) (g : m → ℝ)
    (H : Matrix n p ℝ) (h : p → ℝ) :
    qpFeasible G g H h = (qpConstraintMatrix G H).halfspacePolyhedron (qpConstraintRhs g h) := by
  ext x
  simp only [mem_qpFeasible_iff, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall,
    qpConstraintMatrix_mulVec_inl, qpConstraintMatrix_mulVec_inr_inl,
    qpConstraintMatrix_mulVec_inr_inr, qpConstraintRhs_inl, qpConstraintRhs_inr_inl,
    qpConstraintRhs_inr_inr, neg_le_neg_iff, funext_iff]
  exact ⟨fun ⟨hG, hH⟩ ↦ ⟨hG, fun k ↦ (hH k).le, fun k ↦ (hH k).ge⟩,
    fun ⟨hG, hH₁, hH₂⟩ ↦ ⟨hG, fun k ↦ le_antisymm (hH₁ k) (hH₂ k)⟩⟩

/-- `qpFeasible G g H h` is convex. -/
theorem convex_qpFeasible (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    Convex ℝ (qpFeasible G g H h) := by
  rw [qpFeasible_eq_halfspacePolyhedron]
  exact (qpConstraintMatrix G H).convex_halfspacePolyhedron (qpConstraintRhs g h)

/-- `qpFeasible G g H h` is closed in `n → ℝ`. -/
theorem isClosed_qpFeasible (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    IsClosed (qpFeasible G g H h) := by
  rw [qpFeasible_eq_halfspacePolyhedron]
  exact (qpConstraintMatrix G H).isClosed_halfspacePolyhedron (qpConstraintRhs g h)

/-- For finite constraint index types `m` and `p`, `qpFeasible G g H h` is a convex polyhedron. -/
theorem isConvexPolyhedron_qpFeasible [Finite m] [Finite p]
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    TauCeti.IsConvexPolyhedron (qpFeasible G g H h) := by
  rw [qpFeasible_eq_halfspacePolyhedron, Matrix.halfspacePolyhedron_eq_tauCeti_polyhedron]
  exact isConvexPolyhedron_of_polyhedron _ _

/-- Recession cone $F_\infty = \{d \in \mathbb{R}^n : G^\top d \le 0,\; H^\top d = 0\}$ of
`(QP)`. -/
def qpRecession (G : Matrix n m ℝ) (H : Matrix n p ℝ) : Set (n → ℝ) :=
  {d | Gᵀ *ᵥ d ≤ 0 ∧ Hᵀ *ᵥ d = 0}

lemma qpRecession_def (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    qpRecession G H = {d | Gᵀ *ᵥ d ≤ 0 ∧ Hᵀ *ᵥ d = 0} := rfl

@[simp, grind =] lemma mem_qpRecession_iff {G : Matrix n m ℝ} {H : Matrix n p ℝ} {d : n → ℝ} :
    d ∈ qpRecession G H ↔ Gᵀ *ᵥ d ≤ 0 ∧ Hᵀ *ᵥ d = 0 := Iff.rfl

/-- `qpRecession G H` coincides with the homogeneous half-space polyhedron of
`qpConstraintMatrix G H`. -/
theorem qpRecession_eq_halfspacePolyhedron (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    qpRecession G H = (qpConstraintMatrix G H).halfspacePolyhedron 0 := by
  have h0 : qpConstraintRhs (0 : m → ℝ) (0 : p → ℝ) = 0 := by
    ext idx; rcases idx with i | k | k <;> simp
  simpa [qpRecession, qpFeasible, h0] using qpFeasible_eq_halfspacePolyhedron G 0 H 0

/-- For a nonempty QP feasible region, its `Set.recessionCone` equals `qpRecession G H`. -/
theorem recessionCone_qpFeasible_eq {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    (hne : (qpFeasible G g H h).Nonempty) :
    (Set.recessionCone ℝ (qpFeasible G g H h) : Set (n → ℝ)) = qpRecession G H := by
  rw [qpFeasible_eq_halfspacePolyhedron,
    Matrix.recessionCone_halfspacePolyhedron (by rwa [← qpFeasible_eq_halfspacePolyhedron]),
    ← qpRecession_eq_halfspacePolyhedron]

/-- The zero vector belongs to `qpRecession G H`. -/
theorem zero_mem_qpRecession (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    (0 : n → ℝ) ∈ qpRecession G H := by simp [mem_qpRecession_iff]

/-- `qpRecession G H` is closed under addition. -/
theorem add_mem_qpRecession {G : Matrix n m ℝ} {H : Matrix n p ℝ} {d₁ d₂ : n → ℝ}
    (hd₁ : d₁ ∈ qpRecession G H) (hd₂ : d₂ ∈ qpRecession G H) :
    d₁ + d₂ ∈ qpRecession G H :=
  ⟨by rw [Matrix.mulVec_add]; exact add_nonpos hd₁.1 hd₂.1,
    by rw [Matrix.mulVec_add, hd₁.2, hd₂.2, add_zero]⟩

/-- `qpRecession G H` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_qpRecession {G : Matrix n m ℝ} {H : Matrix n p ℝ} {t : ℝ} {d : n → ℝ}
    (ht : 0 ≤ t) (hd : d ∈ qpRecession G H) :
    t • d ∈ qpRecession G H :=
  ⟨by rw [Matrix.mulVec_smul]; exact fun i ↦ mul_nonpos_of_nonneg_of_nonpos ht (hd.1 i),
    by rw [Matrix.mulVec_smul, hd.2, smul_zero]⟩

/-- Translating a feasible point of `qpFeasible` by a nonnegative multiple of a recession direction
stays in `qpFeasible`. -/
theorem add_smul_mem_qpFeasible {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x d : n → ℝ} {t : ℝ} (hx : x ∈ qpFeasible G g H h) (hd : d ∈ qpRecession G H) (ht : 0 ≤ t) :
    x + t • d ∈ qpFeasible G g H h := by
  refine ⟨fun i ↦ ?_, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.2, hd.2, smul_zero,
    add_zero]⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hle : t * (Gᵀ *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht (hd.1 i)
  linarith [hx.1 i]

/-- Active-constraint kernel characterization of extreme points of `qpFeasible G g H h`. -/
theorem mem_extremePoints_qpFeasible_iff [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ} {x : n → ℝ} :
    x ∈ Set.extremePoints ℝ (qpFeasible G g H h) ↔
      x ∈ qpFeasible G g H h ∧
        ∀ d : n → ℝ, (∀ i : m, (Gᵀ *ᵥ x) i = g i → (Gᵀ *ᵥ d) i = 0) → Hᵀ *ᵥ d = 0 → d = 0 := by
  rw [qpFeasible_eq_halfspacePolyhedron, Matrix.mem_extremePoints_halfspacePolyhedron_iff,
    ← qpFeasible_eq_halfspacePolyhedron]
  refine and_congr_right fun hx ↦ forall_congr' fun d ↦ ?_
  have hcond :
      (∀ idx : m ⊕ p ⊕ p,
        (qpConstraintMatrix G H *ᵥ x) idx = qpConstraintRhs g h idx →
          (qpConstraintMatrix G H *ᵥ d) idx = 0) ↔
      (∀ i : m, (Gᵀ *ᵥ x) i = g i → (Gᵀ *ᵥ d) i = 0) ∧ Hᵀ *ᵥ d = 0 := by
    simp only [Sum.forall, qpConstraintMatrix_mulVec_inl, qpConstraintMatrix_mulVec_inr_inl,
      qpConstraintMatrix_mulVec_inr_inr, qpConstraintRhs_inl, qpConstraintRhs_inr_inl,
      qpConstraintRhs_inr_inr, neg_inj, neg_eq_zero, funext_iff]
    exact ⟨fun ⟨hG, hH₁, _⟩ ↦ ⟨hG, fun k ↦ hH₁ k (congrFun hx.2 k)⟩,
      fun ⟨hG, hH⟩ ↦ ⟨hG, fun k _ ↦ hH k, fun k _ ↦ hH k⟩⟩
  rw [hcond, and_imp]

end QPFeasible

/-! ### Extended-real optimal value of `(QP)` -/

section QPOptVal
variable {n m p : Type*} [Fintype n]

/-- Extended-real optimal value $\ell^* \in \mathrm{EReal}$ of `(QP)`, equal to `⊤` if infeasible
and `⊥` if unbounded below. -/
noncomputable def qpOptVal (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) : EReal :=
  sInf ((fun x ↦ (qpObj Q c x : EReal)) '' qpFeasible G g H h)

lemma qpOptVal_def (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    qpOptVal Q c G g H h = sInf ((fun x ↦ (qpObj Q c x : EReal)) '' qpFeasible G g H h) := rfl

/-- `qpOptVal` equals `⊤` if and only if `qpFeasible` is empty. -/
theorem qpOptVal_eq_top_iff (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    qpOptVal Q c G g H h = ⊤ ↔ qpFeasible G g H h = ∅ :=
  sInf_ereal_image_eq_top_iff (qpObj Q c) (qpFeasible G g H h)

/-- `qpOptVal` equals `⊥` if and only if `qpObj` takes arbitrarily small values on `qpFeasible`. -/
theorem qpOptVal_eq_bot_iff (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    qpOptVal Q c G g H h = ⊥ ↔ ∀ M : ℝ, ∃ x ∈ qpFeasible G g H h, qpObj Q c x < M :=
  sInf_ereal_image_eq_bot_iff (qpObj Q c) (qpFeasible G g H h)

/-- Every feasible point of `(QP)` gives an upper bound on `qpOptVal`. -/
theorem qpOptVal_le_of_mem {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) :
    qpOptVal Q c G g H h ≤ (qpObj Q c x : EReal) :=
  sInf_ereal_image_le_of_mem (qpObj Q c) hx

/-- A real number `r` lower-bounds `qpOptVal` iff it lower-bounds `qpObj` on `qpFeasible`. -/
theorem le_qpOptVal_iff {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ} {r : ℝ} :
    (r : EReal) ≤ qpOptVal Q c G g H h ↔ ∀ x ∈ qpFeasible G g H h, r ≤ qpObj Q c x :=
  le_sInf_ereal_image_iff (qpObj Q c) (qpFeasible G g H h) r

/-- A feasible point `x ∈ qpFeasible` minimizes `qpObj` on `qpFeasible` iff its objective value
equals `qpOptVal`. -/
theorem isMinOn_iff_qpObj_eq_qpOptVal {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) :
    IsMinOn (qpObj Q c) (qpFeasible G g H h) x ↔
      (qpObj Q c x : EReal) = qpOptVal Q c G g H h :=
  isMinOn_iff_eq_sInf_ereal_image (qpObj Q c) hx

/-- `qpOptVal` is finite (`≠ ⊤` and `≠ ⊥`) iff `qpFeasible` is nonempty and `qpObj` is bounded
below on it. -/
theorem qpOptVal_ne_top_and_ne_bot_iff (Q : Matrix.SymmFrobenius n) (c : n → ℝ)
    (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) :
    qpOptVal Q c G g H h ≠ ⊤ ∧ qpOptVal Q c G g H h ≠ ⊥ ↔
      (qpFeasible G g H h).Nonempty ∧ BddBelow (qpObj Q c '' qpFeasible G g H h) :=
  sInf_ereal_image_ne_top_and_ne_bot_iff (qpObj Q c) (qpFeasible G g H h)

end QPOptVal

end Papers.arxiv_2303_15073
