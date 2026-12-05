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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2303_15073.RLTFeasible

/-!
# Faces, Minimal Faces, Constraint Rank, and Vertex Characterizations

This module formalizes constraint block rank $\rho = \mathrm{rank}([G \; H])$, faces and minimal
faces of polyhedra, supporting-hyperplane and active-set characterizations, dimension
$\dim(F_0) = n - \rho$ of minimal faces, and the five-way vertex characterizations of Lemma 2.1,
together with a 2D counterexample clarifying the role of $0 \in \mathrm{ext}(F_\infty)$.

## Main declarations

- `Papers.arxiv_2303_15073.qpConstraintBlock`, `Papers.arxiv_2303_15073.qpConstraintRank`,
  `Papers.arxiv_2303_15073.qpConstraintRank_le_card`,
  `Papers.arxiv_2303_15073.qpConstraintRank_eq_card_iff_ker_eq_bot`: constraint block $[G \; H]$
  and its rank.
- `Papers.arxiv_2303_15073.IsFace`, `Papers.arxiv_2303_15073.IsMinimalFace`,
  `Papers.arxiv_2303_15073.activeIneq`, `Papers.arxiv_2303_15073.activeFace`: face predicates
  and active-inequality faces.
- `Papers.arxiv_2303_15073.isFace_qpFeasible_iff_exists_activeSet`,
  `Papers.arxiv_2303_15073.isFace_qpFeasible_iff_supporting_hyperplane`,
  `Papers.arxiv_2303_15073.isMinimalFace_qpFeasible_iff_exists_affine_eq`,
  `Papers.arxiv_2303_15073.isMinimalFace_qpFeasible_iff_affineSubspace`,
  `Papers.arxiv_2303_15073.finrank_direction_affineSpan_of_isMinimalFace`: face and minimal-face
  characterizations and dimension formula.
- `Papers.arxiv_2303_15073.mem_extremePoints_qpFeasible_iff_sub_add_mem`,
  `Papers.arxiv_2303_15073.mem_extremePoints_qpFeasible_iff_active_fullRowRank`,
  `Papers.arxiv_2303_15073.mem_extremePoints_qpFeasible_iff_exists_partition`,
  `Papers.arxiv_2303_15073.mem_extremePoints_qpFeasible_iff_exists_unique_minimizer`,
  `Papers.arxiv_2303_15073.mem_extremePoints_qpFeasible_iff_zero_mem_extremePoints_activeCone`,
  `Papers.arxiv_2303_15073.zero_mem_extremePoints_qpRecession_iff_nonempty_extremePoints`,
  `Papers.arxiv_2303_15073.exists_counterexample_vertex_chars_v_fin2`: Lemma 2.1
  characterizations.

## Source correspondence

Formalizes Section 2 through Lemma 2.1 of
`arXiv:2303.15073`:
- `\eqref{rank-const-mat}`: `qpConstraintBlock`, `qpConstraintRank`, `qpConstraintRank_le_card`,
  `qpConstraintRank_eq_card_iff_ker_eq_bot`.
- `\eqref{face_def}`, `\eqref{min_face_def}`, dimension $n - \rho$, finiteness:
  `isFace_qpFeasible_iff_exists_activeSet`, `isFace_qpFeasible_iff_supporting_hyperplane`,
  `isMinimalFace_qpFeasible_iff_exists_affine_eq`, `isMinimalFace_qpFeasible_iff_affineSubspace`,
  `exists_isMinimalFace_subset_of_isFace`, `exists_isMinimalFace_qpFeasible_of_nonempty`,
  `disjoint_of_isMinimalFace_ne`, `finite_setOf_isMinimalFace_qpFeasible`,
  `minimalFace_eq_vadd_ker`, `finrank_direction_affineSpan_of_isMinimalFace`.
- `\label{vertex_chars}` (Lemma 2.1): `mem_extremePoints_iff_sub_add_mem_of_convex`, `activeCone`,
  `mem_extremePoints_qpFeasible_iff_sub_add_mem`,
  `mem_extremePoints_qpFeasible_iff_active_fullRowRank`,
  `mem_extremePoints_qpFeasible_iff_exists_partition`,
  `mem_extremePoints_qpFeasible_iff_exists_unique_minimizer`,
  `mem_extremePoints_qpFeasible_iff_zero_mem_extremePoints_activeCone`,
  `zero_mem_extremePoints_qpRecession_of_mem_extremePoints`,
  `zero_mem_extremePoints_qpRecession_iff_nonempty_extremePoints`,
  `exists_counterexample_vertex_chars_v_fin2`, `mem_extremePoints_rltFeasible_iff_sub_add_mem`.

## Formalization Notes

- **Statement discrepancy in Lemma 2.1(v) (`\label{vertex_chars}`, `arXiv:2303.15073`)**:
  For a fixed $\hat{x} \in F$, item `(v)` states that $0 \in \mathbb{R}^n$ is a vertex of
  $F_\infty$. Since $F_\infty$ is independent of $\hat{x}$, $0$ is a vertex of $F_\infty$ iff $F$
  has a vertex (`zero_mem_extremePoints_qpRecession_iff_nonempty_extremePoints`), even when
  $\hat{x}$ is non-extremal (`exists_counterexample_vertex_chars_v_fin2`); `(i) → (v)` holds
  (`zero_mem_extremePoints_qpRecession_of_mem_extremePoints`), and `activeCone` at $\hat{x}$ gives
  an exact equivalence (`mem_extremePoints_qpFeasible_iff_zero_mem_extremePoints_activeCone`).
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix
open scoped Pointwise

/-! ### Constraint block matrix `[G H]` and constraint rank -/

section ConstraintBlock
variable {n m p : Type*}

/-- Combined `n × (m ⊕ p)` constraint block matrix $[G \; H]$. -/
def qpConstraintBlock (G : Matrix n m ℝ) (H : Matrix n p ℝ) : Matrix n (m ⊕ p) ℝ :=
  Matrix.of fun i ↦ Sum.elim (G i) (H i)

lemma qpConstraintBlock_def (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    qpConstraintBlock G H = Matrix.of fun i ↦ Sum.elim (G i) (H i) := rfl

@[simp, grind =] lemma qpConstraintBlock_apply_inl (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (i : n) (j : m) : qpConstraintBlock G H i (Sum.inl j) = G i j := rfl
@[simp, grind =] lemma qpConstraintBlock_apply_inr (G : Matrix n m ℝ) (H : Matrix n p ℝ)
    (i : n) (k : p) : qpConstraintBlock G H i (Sum.inr k) = H i k := rfl

section MulVec
variable [Fintype n]

@[simp, grind =] lemma transpose_qpConstraintBlock_mulVec_inl (G : Matrix n m ℝ)
    (H : Matrix n p ℝ) (d : n → ℝ) (j : m) :
    ((qpConstraintBlock G H)ᵀ *ᵥ d) (Sum.inl j) = (Gᵀ *ᵥ d) j := rfl

@[simp, grind =] lemma transpose_qpConstraintBlock_mulVec_inr (G : Matrix n m ℝ)
    (H : Matrix n p ℝ) (d : n → ℝ) (k : p) :
    ((qpConstraintBlock G H)ᵀ *ᵥ d) (Sum.inr k) = (Hᵀ *ᵥ d) k := rfl

/-- `(qpConstraintBlock G H)ᵀ *ᵥ d = 0` holds iff `Gᵀ *ᵥ d = 0` and `Hᵀ *ᵥ d = 0`. -/
theorem transpose_qpConstraintBlock_mulVec_eq_zero_iff {G : Matrix n m ℝ} {H : Matrix n p ℝ}
    {d : n → ℝ} : (qpConstraintBlock G H)ᵀ *ᵥ d = 0 ↔ Gᵀ *ᵥ d = 0 ∧ Hᵀ *ᵥ d = 0 := by
  simp [funext_iff, Sum.forall]

end MulVec

section Rank
variable [Fintype m] [Fintype p]

/-- Rank $\rho = \mathrm{rank}([G \; H])$ of `qpConstraintBlock G H`. -/
noncomputable def qpConstraintRank (G : Matrix n m ℝ) (H : Matrix n p ℝ) : ℕ :=
  (qpConstraintBlock G H).rank

lemma qpConstraintRank_def (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    qpConstraintRank G H = (qpConstraintBlock G H).rank := rfl

section RankFiniteDim
variable [Fintype n]

private lemma qpConstraintRank_add_finrank_ker (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    qpConstraintRank G H +
      Module.finrank ℝ (LinearMap.ker (qpConstraintBlock G H)ᵀ.mulVecLin) = Fintype.card n := by
  rw [qpConstraintRank_def, ← Matrix.rank_transpose, Matrix.rank]
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_range_add_finrank_ker (qpConstraintBlock G H)ᵀ.mulVecLin

/-- The constraint rank `qpConstraintRank G H` is at most `Fintype.card n`. -/
theorem qpConstraintRank_le_card (G : Matrix n m ℝ) (H : Matrix n p ℝ) :
    qpConstraintRank G H ≤ Fintype.card n := by
  have h := qpConstraintRank_add_finrank_ker G H; omega

/-- Full row rank `qpConstraintRank G H = Fintype.card n` holds iff `Gᵀ *ᵥ d = 0 ∧ Hᵀ *ᵥ d = 0`
implies `d = 0`. -/
theorem qpConstraintRank_eq_card_iff_ker_eq_bot {G : Matrix n m ℝ} {H : Matrix n p ℝ} :
    qpConstraintRank G H = Fintype.card n ↔ ∀ d : n → ℝ, Gᵀ *ᵥ d = 0 → Hᵀ *ᵥ d = 0 → d = 0 := by
  have h := qpConstraintRank_add_finrank_ker G H
  have hker0 : qpConstraintRank G H = Fintype.card n ↔
      Module.finrank ℝ (LinearMap.ker (qpConstraintBlock G H)ᵀ.mulVecLin) = 0 := by omega
  rw [hker0, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    transpose_qpConstraintBlock_mulVec_eq_zero_iff, and_imp]

end RankFiniteDim
end Rank
end ConstraintBlock

/-! ### Faces, minimal faces, and active-inequality faces -/

section Faces
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A *face* `F₀` of `F` is a nonempty convex extreme subset of `F`. -/
def IsFace (F F₀ : Set E) : Prop :=
  F₀.Nonempty ∧ Convex ℝ F₀ ∧ IsExtreme ℝ F F₀

lemma isFace_def (F F₀ : Set E) :
    IsFace F F₀ = (F₀.Nonempty ∧ Convex ℝ F₀ ∧ IsExtreme ℝ F F₀) := rfl

@[simp, grind =] lemma isFace_iff {F F₀ : Set E} :
    IsFace F F₀ ↔ F₀.Nonempty ∧ Convex ℝ F₀ ∧ IsExtreme ℝ F F₀ := Iff.rfl

/-- Every face is nonempty. -/
theorem IsFace.nonempty {F F₀ : Set E} (h : IsFace F F₀) : F₀.Nonempty := h.1
/-- Every face is convex. -/
theorem IsFace.convex {F F₀ : Set E} (h : IsFace F F₀) : Convex ℝ F₀ := h.2.1
/-- Every face is an extreme subset. -/
theorem IsFace.isExtreme {F F₀ : Set E} (h : IsFace F F₀) : IsExtreme ℝ F F₀ := h.2.2
/-- Every face of `F` is a subset of `F`. -/
theorem IsFace.subset {F F₀ : Set E} (h : IsFace F F₀) : F₀ ⊆ F := h.2.2.subset

/-- Any nonempty convex set is a face of itself. -/
theorem IsFace.refl {F : Set E} (hne : F.Nonempty) (hconv : Convex ℝ F) : IsFace F F :=
  ⟨hne, hconv, IsExtreme.rfl⟩

/-- A face of a face is a face. -/
theorem IsFace.trans {F F₁ F₂ : Set E} (h₁ : IsFace F F₁) (h₂ : IsFace F₁ F₂) : IsFace F F₂ :=
  ⟨h₂.nonempty, h₂.convex, h₁.isExtreme.trans h₂.isExtreme⟩

/-- A nonempty intersection of two faces of `F` is a face of `F`. -/
theorem IsFace.inter {F F₁ F₂ : Set E} (h₁ : IsFace F F₁) (h₂ : IsFace F F₂)
    (hne : (F₁ ∩ F₂).Nonempty) : IsFace F (F₁ ∩ F₂) :=
  ⟨hne, h₁.convex.inter h₂.convex, h₁.isExtreme.inter h₂.isExtreme⟩

/-- A singleton `{x}` is a face of `F` if and only if `x` is an extreme point of `F`. -/
theorem isFace_singleton_iff_mem_extremePoints {F : Set E} {x : E} :
    IsFace F {x} ↔ x ∈ Set.extremePoints ℝ F := by
  simp only [isFace_iff, Set.singleton_nonempty, convex_singleton, true_and, isExtreme_singleton]

/-- A *minimal face* `F₀` of `F` is a face of `F` containing no strictly smaller face of `F`. -/
def IsMinimalFace (F F₀ : Set E) : Prop :=
  IsFace F F₀ ∧ ∀ F₁, IsFace F F₁ → F₁ ⊆ F₀ → F₁ = F₀

lemma isMinimalFace_def (F F₀ : Set E) :
    IsMinimalFace F F₀ = (IsFace F F₀ ∧ ∀ F₁, IsFace F F₁ → F₁ ⊆ F₀ → F₁ = F₀) := rfl

@[simp, grind =] lemma isMinimalFace_iff {F F₀ : Set E} :
    IsMinimalFace F F₀ ↔ IsFace F F₀ ∧ ∀ F₁, IsFace F F₁ → F₁ ⊆ F₀ → F₁ = F₀ := Iff.rfl

/-- Every minimal face is a face. -/
theorem IsMinimalFace.isFace {F F₀ : Set E} (h : IsMinimalFace F F₀) : IsFace F F₀ := h.1

/-- A singleton `{x}` is a minimal face of `F` if and only if `x` is an extreme point of `F`. -/
theorem isMinimalFace_singleton_iff_mem_extremePoints {F : Set E} {x : E} :
    IsMinimalFace F {x} ↔ x ∈ Set.extremePoints ℝ F := by
  rw [isMinimalFace_iff, isFace_singleton_iff_mem_extremePoints]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun F₁ hF₁ hsub ↦ ?_⟩⟩
  obtain ⟨y, hy⟩ := hF₁.nonempty
  have hyx : y = x := Set.mem_singleton_iff.mp (hsub hy)
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr (hyx ▸ hy))

/-- Distinct minimal faces of any set `F` in a real vector space are disjoint. -/
theorem disjoint_of_isMinimalFace_ne {F F₁ F₂ : Set E}
    (h₁ : IsMinimalFace F F₁) (h₂ : IsMinimalFace F F₂) (hne : F₁ ≠ F₂) :
    Disjoint F₁ F₂ := by
  rw [Set.disjoint_iff_inter_eq_empty]; by_contra h
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
  have hinter : IsFace F (F₁ ∩ F₂) := h₁.isFace.inter h₂.isFace ⟨x, hx⟩
  exact hne
    ((h₁.2 _ hinter Set.inter_subset_left).symm.trans (h₂.2 _ hinter Set.inter_subset_right))

end Faces

section ActiveFace
variable {n m p : Type*} [Fintype n]

/-- Set of inequality indices active (holding with equality) at `x` for `Gᵀ *ᵥ x ≤ g`. -/
def activeIneq (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ) : Set m :=
  {i | (Gᵀ *ᵥ x) i = g i}

lemma activeIneq_def (G : Matrix n m ℝ) (g : m → ℝ) (x : n → ℝ) :
    activeIneq G g x = {i | (Gᵀ *ᵥ x) i = g i} := rfl

@[simp, grind =] lemma mem_activeIneq_iff {G : Matrix n m ℝ} {g : m → ℝ} {x : n → ℝ} {i : m} :
    i ∈ activeIneq G g x ↔ (Gᵀ *ᵥ x) i = g i := Iff.rfl

/-- Active-inequality face of `qpFeasible G g H h` determined by the inequalities active at `x`. -/
def activeFace (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    Set (n → ℝ) :=
  {y ∈ qpFeasible G g H h | ∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ y) i = g i}

lemma activeFace_def (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ) (x : n → ℝ) :
    activeFace G g H h x = {y ∈ qpFeasible G g H h | ∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ y) i = g i} :=
  rfl

@[simp, grind =] lemma mem_activeFace_iff {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ}
    {h : p → ℝ} {x y : n → ℝ} :
    y ∈ activeFace G g H h x ↔
      y ∈ qpFeasible G g H h ∧ ∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ y) i = g i := Iff.rfl

lemma self_mem_activeFace {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) : x ∈ activeFace G g H h x := ⟨hx, fun _ hi ↦ hi⟩

lemma activeFace_subset_qpFeasible (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (h : p → ℝ)
    (x : n → ℝ) : activeFace G g H h x ⊆ qpFeasible G g H h := fun _ hy ↦ hy.1

/-- For any feasible point `x ∈ qpFeasible G g H h`, `activeFace G g H h x` is a face of
`qpFeasible G g H h`. -/
theorem isFace_activeFace {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) :
    IsFace (qpFeasible G g H h) (activeFace G g H h x) := by
  refine ⟨⟨x, self_mem_activeFace hx⟩, ?_, activeFace_subset_qpFeasible G g H h x, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨convex_qpFeasible G g H h hy₁.1 hy₂.1 ha hb hab, fun i hi ↦ ?_⟩
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hy₁.2 i hi, hy₂.2 i hi]
    linear_combination g i * hab
  · rintro y₁ hy₁ y₂ hy₂ y hy ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hy₁, fun i hi ↦ ?_⟩
    have hyi : a * (Gᵀ *ᵥ y₁) i + b * (Gᵀ *ᵥ y₂) i = g i := by
      simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] using hy.2 i hi
    have h₁ : 0 ≤ a * (g i - (Gᵀ *ᵥ y₁) i) := mul_nonneg ha.le (sub_nonneg.mpr (hy₁.1 i))
    have h₂ : 0 ≤ b * (g i - (Gᵀ *ᵥ y₂) i) := mul_nonneg hb.le (sub_nonneg.mpr (hy₂.1 i))
    have hsum : a * (g i - (Gᵀ *ᵥ y₁) i) + b * (g i - (Gᵀ *ᵥ y₂) i) = 0 := by
      linear_combination g i * hab - hyi
    have hzero : a * (g i - (Gᵀ *ᵥ y₁) i) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left ha.ne')).symm

end ActiveFace

/-! ### Polyhedral face and minimal-face characterizations -/

section QPFaces
private lemma isFace_inter_eq_of_forall_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S F₀ : Set E} {I : Set ι} {φ : ι → E →ₗ[ℝ] ℝ} {α : ι → ℝ} (hS : Convex ℝ S)
    (hne : F₀.Nonempty) (hle : ∀ i ∈ I, ∀ x ∈ S, α i ≤ φ i x)
    (hF₀ : F₀ = {x ∈ S | ∀ i ∈ I, φ i x = α i}) : IsFace S F₀ := by
  rw [hF₀, isFace_iff]; refine ⟨hF₀ ▸ hne, ?_, fun _ hx ↦ hx.1, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ u v hu hv huv; refine ⟨hS hx₁.1 hx₂.1 hu hv huv, fun i hi ↦ ?_⟩
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx₁.2 i hi, hx₂.2 i hi]
    linear_combination α i * huv
  · rintro x₁ hx₁ x₂ hx₂ x ⟨_, hx⟩ ⟨u, v, hu, hv, huv, rfl⟩; refine ⟨hx₁, fun i hi ↦ ?_⟩
    have hxi := hx i hi; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hxi
    have h₁ : 0 ≤ u * (φ i x₁ - α i) := mul_nonneg hu.le (sub_nonneg.mpr (hle i hi x₁ hx₁))
    have h₂ : 0 ≤ v * (φ i x₂ - α i) := mul_nonneg hv.le (sub_nonneg.mpr (hle i hi x₂ hx₂))
    have hsum : u * (φ i x₁ - α i) + v * (φ i x₂ - α i) = 0 := by linear_combination hxi - α i * huv
    have hz : u * (φ i x₁ - α i) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hu.ne')

variable {n m p : Type*} [Fintype n] {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}

private lemma lineality_add_mem_of_isFace {F₀ : Set (n → ℝ)} (hF₀ : IsFace (qpFeasible G g H h) F₀)
    {x d : n → ℝ} (hx : x ∈ F₀) (hdG : Gᵀ *ᵥ d = 0) (hdH : Hᵀ *ᵥ d = 0) : x + d ∈ F₀ := by
  have hxF := hF₀.subset hx
  have hpos : x + d ∈ qpFeasible G g H h := by
    rw [mem_qpFeasible_iff, Matrix.mulVec_add, hdG, add_zero, Matrix.mulVec_add, hdH, add_zero]
    exact ⟨hxF.1, hxF.2⟩
  have hneg : x - d ∈ qpFeasible G g H h := by
    rw [mem_qpFeasible_iff, Matrix.mulVec_sub, hdG, sub_zero, Matrix.mulVec_sub, hdH, sub_zero]
    exact ⟨hxF.1, hxF.2⟩
  exact hF₀.isExtreme.2 hpos hneg hx
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩

/-- If an affine line `t ↦ x₀ + t • d` stays in `qpFeasible G g H h`, then `Gᵀ *ᵥ d = 0` and
`Hᵀ *ᵥ d = 0`. -/
theorem ker_of_line_mem_qpFeasible {x₀ d : n → ℝ}
    (hline : ∀ t : ℝ, x₀ + t • d ∈ qpFeasible G g H h) : Gᵀ *ᵥ d = 0 ∧ Hᵀ *ᵥ d = 0 := by
  have hx₀ := by simpa using hline 0
  have hx₁ := by simpa using hline 1
  refine ⟨?_, by have h1 := hx₁.2; rw [Matrix.mulVec_add, hx₀.2] at h1; exact add_eq_left.mp h1⟩
  ext i; rw [Pi.zero_apply]; by_contra hdi
  let t : ℝ := (g i - (Gᵀ *ᵥ x₀) i + 1) / (Gᵀ *ᵥ d) i
  have hle := (hline t).1 i
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle
  linarith [div_mul_cancel₀ (g i - (Gᵀ *ᵥ x₀) i + 1) hdi]

private lemma isFace_of_activeSet_eq {F₀ : Set (n → ℝ)} {I₀ : Set m} (hne : F₀.Nonempty)
    (hF₀ : F₀ = {x ∈ qpFeasible G g H h | ∀ i ∈ I₀, (Gᵀ *ᵥ x) i = g i}) :
    IsFace (qpFeasible G g H h) F₀ := by
  refine isFace_inter_eq_of_forall_le (I := I₀) (φ := fun i ↦ -(LinearMap.proj i ∘ₗ Gᵀ.mulVecLin))
    (α := -g) (convex_qpFeasible G g H h) hne (fun i _ x hx ↦ neg_le_neg (hx.1 i)) ?_
  rw [hF₀]; ext x; simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, LinearMap.coe_comp,
    LinearMap.coe_proj, Function.comp_apply, Matrix.mulVecLin_apply, Pi.neg_apply, neg_inj]

section FiniteIneq
variable [Finite m]

/-- Small symmetric step lemma: if `x ∈ qpFeasible G g H h` and `d` vanishes on `activeIneq G g x`
and `ker Hᵀ`, then `x ± t • d ∈ qpFeasible G g H h` for some `t > 0`. -/
theorem exists_pos_add_sub_mem_qpFeasible_of_active_zero {x d : n → ℝ}
    (hx : x ∈ qpFeasible G g H h) (hdG : ∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ d) i = 0)
    (hdH : Hᵀ *ᵥ d = 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ qpFeasible G g H h ∧ x - t • d ∈ qpFeasible G g H h := by
  let _ := Fintype.ofFinite m
  let S : ℝ := ∑ i : m, |(Gᵀ *ᵥ d) i| / (g i - (Gᵀ *ᵥ x) i)
  have hterm (i : m) : 0 ≤ |(Gᵀ *ᵥ d) i| / (g i - (Gᵀ *ᵥ x) i) :=
    div_nonneg (abs_nonneg _) (sub_nonneg.mpr (hx.1 i))
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hterm i
  let t : ℝ := (1 + S)⁻¹; have ht₀ : 0 < t := inv_pos.mpr (by linarith)
  have hbound (i : m) : t * |(Gᵀ *ᵥ d) i| ≤ g i - (Gᵀ *ᵥ x) i := by
    rcases (sub_nonneg.mpr (hx.1 i)).eq_or_lt with hi | hi
    · rw [hdG i (mem_activeIneq_iff.mpr (sub_eq_zero.mp hi.symm).symm), abs_zero, mul_zero, ← hi]
    · have hle := (div_le_iff₀ hi).mp (Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i))
      rw [inv_mul_le_iff₀ (by linarith)]; nlinarith [abs_nonneg ((Gᵀ *ᵥ d) i)]
  have hmem (s : ℝ) (hs : |s| ≤ t) : x + s • d ∈ qpFeasible G g H h := by
    rw [mem_qpFeasible_iff]
    refine ⟨fun i ↦ ?_,
      by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.2, hdH, smul_zero, add_zero]⟩
    have habs : |s * (Gᵀ *ᵥ d) i| ≤ t * |(Gᵀ *ᵥ d) i| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hbound i, le_abs_self (s * (Gᵀ *ᵥ d) i)]
  exact ⟨t, ht₀, hmem t (abs_of_pos ht₀).le,
    by simpa only [sub_eq_add_neg, neg_smul] using hmem (-t) (by rw [abs_neg, abs_of_pos ht₀])⟩

/-- If `F₀` is a face of `qpFeasible G g H h` and `x ∈ F₀`, then `activeFace G g H h x ⊆ F₀`. -/
theorem activeFace_subset_of_mem_isFace {F₀ : Set (n → ℝ)} {x : n → ℝ}
    (hF₀ : IsFace (qpFeasible G g H h) F₀) (hx : x ∈ F₀) : activeFace G g H h x ⊆ F₀ := by
  intro y hy; rw [mem_activeFace_iff] at hy; have hxF := hF₀.subset hx
  have hdG : ∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ (y - x)) i = 0 := fun i hi ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply, hy.2 i hi, mem_activeIneq_iff.mp hi, sub_self]
  have hdH : Hᵀ *ᵥ (y - x) = 0 := by rw [Matrix.mulVec_sub, hy.1.2, hxF.2, sub_self]
  obtain ⟨t, ht, _, hminus⟩ := exists_pos_add_sub_mem_qpFeasible_of_active_zero hxF hdG hdH
  have hden : 0 < 1 + t := by linarith
  refine hF₀.isExtreme.2 hy.1 hminus hx
    ⟨t / (1 + t), 1 / (1 + t), div_pos ht hden, div_pos one_pos hden,
      by rw [← add_div, add_comm t 1, div_self hden.ne'], ?_⟩
  ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hden.ne']; ring

/-- Every face `F₀` of `qpFeasible G g H h` equals `activeFace G g H h x₀` for some `x₀ ∈ F₀`. -/
theorem exists_mem_eq_activeFace_of_isFace {F₀ : Set (n → ℝ)}
    (hF₀ : IsFace (qpFeasible G g H h) F₀) : ∃ x₀ ∈ F₀, F₀ = activeFace G g H h x₀ := by
  classical
  let _ := Fintype.ofFinite m; let I₀ : Set m := {i : m | ∀ y ∈ F₀, (Gᵀ *ᵥ y) i = g i}
  obtain ⟨z₀, hz₀⟩ := hF₀.nonempty
  have hex : ∀ j : {i : m // i ∉ I₀}, ∃ y ∈ F₀, (Gᵀ *ᵥ y) j.1 < g j.1 := by
    rintro ⟨i, hi⟩; simp only [I₀, Set.mem_ofPred_eq, not_forall] at hi
    obtain ⟨y, hy, hne⟩ := hi; exact ⟨y, hy, lt_of_le_of_ne ((hF₀.subset hy).1 i) hne⟩
  choose y hyF₀ hylt using hex
  let α := Option {i : m // i ∉ I₀}; let pts : α → n → ℝ := Option.elim' z₀ y
  have hpts_mem : ∀ a : α, pts a ∈ F₀ := Option.rec hz₀ hyF₀
  have hcard_pos : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let w : α → ℝ := fun _ ↦ (Fintype.card α : ℝ)⁻¹; let x₀ : n → ℝ := ∑ a : α, w a • pts a
  have hw_one : ∑ a : α, w a = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  have hx₀_mem : x₀ ∈ F₀ := hF₀.convex.sum_mem (t := Finset.univ)
    (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le) hw_one (fun a _ ↦ hpts_mem a)
  have hact_eq : activeIneq G g x₀ = I₀ := by
    ext i; rw [mem_activeIneq_iff]
    have heval : (Gᵀ *ᵥ x₀) i = ∑ a : α, w a * (Gᵀ *ᵥ pts a) i := by
      simp [x₀, Matrix.mulVec_sum, Matrix.mulVec_smul]
    have hw_sum : ∑ a : α, w a * g i = g i := by rw [← Finset.sum_mul, hw_one, one_mul]
    refine ⟨fun hxeq ↦ ?_, fun hi ↦ ?_⟩
    · by_contra hi
      have hsum_lt := Finset.sum_lt_sum
        (fun a (_ : a ∈ Finset.univ) ↦ mul_le_mul_of_nonneg_left ((hF₀.subset (hpts_mem a)).1 i)
          (inv_nonneg.mpr hcard_pos.le))
        ⟨some ⟨i, hi⟩, Finset.mem_univ _,
          mul_lt_mul_of_pos_left (hylt ⟨i, hi⟩) (inv_pos.mpr hcard_pos)⟩
      rw [← heval, hw_sum] at hsum_lt; exact hsum_lt.ne hxeq
    · rw [heval, ← hw_sum]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hi (pts a) (hpts_mem a)]
  refine ⟨x₀, hx₀_mem, Set.Subset.antisymm ?_ (activeFace_subset_of_mem_isFace hF₀ hx₀_mem)⟩
  intro z hz; rw [mem_activeFace_iff, hact_eq]; exact ⟨hF₀.subset hz, fun i hi ↦ hi z hz⟩

/-- `F₀` is a face of `qpFeasible G g H h` iff `F₀` is nonempty and cut out inside
`qpFeasible G g H h` by setting a subset `I₀ : Set m` of inequality constraints to equality. -/
theorem isFace_qpFeasible_iff_exists_activeSet {F₀ : Set (n → ℝ)} :
    IsFace (qpFeasible G g H h) F₀ ↔
      F₀.Nonempty ∧ ∃ I₀ : Set m, F₀ = {x ∈ qpFeasible G g H h | ∀ i ∈ I₀, (Gᵀ *ᵥ x) i = g i} := by
  refine ⟨fun hF₀ ↦ ?_, fun ⟨hne, I₀, hF₀⟩ ↦ isFace_of_activeSet_eq hne hF₀⟩
  obtain ⟨x₀, _, hF₀_eq⟩ := exists_mem_eq_activeFace_of_isFace hF₀
  exact ⟨hF₀.nonempty, activeIneq G g x₀, by rwa [activeFace_def] at hF₀_eq⟩

private lemma finite_setOf_isFace_qpFeasible (G : Matrix n m ℝ) (g : m → ℝ)
    (H : Matrix n p ℝ) (h : p → ℝ) : {F₀ : Set (n → ℝ) | IsFace (qpFeasible G g H h) F₀}.Finite :=
  (Set.finite_range
    (fun I₀ : Set m ↦ {x ∈ qpFeasible G g H h | ∀ i ∈ I₀, (Gᵀ *ᵥ x) i = g i})).subset
    fun _ hF₀ ↦ let ⟨_, I₀, hEq⟩ := isFace_qpFeasible_iff_exists_activeSet.mp hF₀; ⟨I₀, hEq.symm⟩

/-- Every face `F₁` of `qpFeasible G g H h` contains a minimal face `F₀ ⊆ F₁`. -/
theorem exists_isMinimalFace_subset_of_isFace {F₁ : Set (n → ℝ)}
    (hF₁ : IsFace (qpFeasible G g H h) F₁) :
    ∃ F₀, IsMinimalFace (qpFeasible G g H h) F₀ ∧ F₀ ⊆ F₁ := by
  classical
  have hSfin : {F₀ | IsFace (qpFeasible G g H h) F₀ ∧ F₀ ⊆ F₁}.Finite :=
    (finite_setOf_isFace_qpFeasible G g H h).subset fun _ hF₀ ↦ hF₀.1
  obtain ⟨F₀, hF₀_mem, hF₀_min⟩ :=
    hSfin.toFinset.exists_minimal ⟨F₁, hSfin.mem_toFinset.mpr ⟨hF₁, Set.Subset.rfl⟩⟩
  obtain ⟨hF₀_face, hF₀_sub⟩ := hSfin.mem_toFinset.mp hF₀_mem
  exact ⟨F₀, ⟨hF₀_face, fun F₂ hF₂ hsub ↦ Set.Subset.antisymm hsub
    (hF₀_min (hSfin.mem_toFinset.mpr ⟨hF₂, hsub.trans hF₀_sub⟩) hsub)⟩, hF₀_sub⟩

/-- Every nonempty `qpFeasible G g H h` admits at least one minimal face. -/
theorem exists_isMinimalFace_qpFeasible_of_nonempty (hne : (qpFeasible G g H h).Nonempty) :
    ∃ F₀, IsMinimalFace (qpFeasible G g H h) F₀ :=
  let ⟨F₀, hF₀, _⟩ :=
    exists_isMinimalFace_subset_of_isFace (IsFace.refl hne (convex_qpFeasible G g H h)); ⟨F₀, hF₀⟩

/-- The set of minimal faces of `qpFeasible G g H h` is finite. -/
theorem finite_setOf_isMinimalFace_qpFeasible (G : Matrix n m ℝ) (g : m → ℝ)
    (H : Matrix n p ℝ) (h : p → ℝ) :
    {F₀ : Set (n → ℝ) | IsMinimalFace (qpFeasible G g H h) F₀}.Finite :=
  (finite_setOf_isFace_qpFeasible G g H h).subset fun _ hF₀ ↦ hF₀.isFace

/-- Ray-hitting lemma: if `d` vanishes on `activeIneq G g x` and `ker Hᵀ` and `(Gᵀ *ᵥ d) j > 0`
for some `j`, moving along `x + t • d` reaches a feasible point with strictly larger active set. -/
theorem exists_pos_ray_ssubset_activeIneq {x d : n → ℝ} (hx : x ∈ qpFeasible G g H h)
    (hdG : ∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ d) i = 0) (hdH : Hᵀ *ᵥ d = 0)
    (hpos : ∃ j : m, 0 < (Gᵀ *ᵥ d) j) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ qpFeasible G g H h ∧
      activeIneq G g x ⊂ activeIneq G g (x + t • d) := by
  classical
  let _ := Fintype.ofFinite m; obtain ⟨j₀, hj₀⟩ := hpos
  let ratio : m → ℝ := fun i ↦ (g i - (Gᵀ *ᵥ x) i) / (Gᵀ *ᵥ d) i
  obtain ⟨i_min, hi_min_mem, hi_min_le⟩ :=
    (Finset.univ.filter (fun i : m ↦ 0 < (Gᵀ *ᵥ d) i)).exists_min_image ratio
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hi_min_pos : 0 < (Gᵀ *ᵥ d) i_min := (Finset.mem_filter.mp hi_min_mem).2
  have hi_min_not_act : i_min ∉ activeIneq G g x := fun hact ↦ hi_min_pos.ne' (hdG i_min hact)
  have ht_pos : 0 < ratio i_min := div_pos
    (sub_pos.mpr (lt_of_le_of_ne (hx.1 i_min) (mt mem_activeIneq_iff.mpr hi_min_not_act)))
    hi_min_pos
  have hz_mem : x + ratio i_min • d ∈ qpFeasible G g H h := by
    rw [mem_qpFeasible_iff]
    refine ⟨fun i ↦ ?_,
      by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx.2, hdH, smul_zero, add_zero]⟩
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hdi : 0 < (Gᵀ *ᵥ d) i
    · linarith [(le_div_iff₀ hdi).mp (hi_min_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩))]
    · linarith [hx.1 i, mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hdi)]
  have hsub : activeIneq G g x ⊆ activeIneq G g (x + ratio i_min • d) := fun i hi ↦ by
    rw [mem_activeIneq_iff, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hdG i hi, mul_zero, add_zero]; exact mem_activeIneq_iff.mp hi
  have hi_min_new : i_min ∈ activeIneq G g (x + ratio i_min • d) := by
    rw [mem_activeIneq_iff, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; linarith [div_mul_cancel₀ (g i_min - (Gᵀ *ᵥ x) i_min) hi_min_pos.ne']
  exact ⟨ratio i_min, ht_pos, hz_mem,
    ssubset_of_subset_not_subset hsub fun hrev ↦ hi_min_not_act (hrev hi_min_new)⟩

/-- Every minimal face `F₀` of `qpFeasible G g H h` containing `x₀` equals the affine translate
`{x | Gᵀ *ᵥ (x - x₀) = 0 ∧ Hᵀ *ᵥ (x - x₀) = 0}`. -/
theorem minimalFace_eq_vadd_ker {F₀ : Set (n → ℝ)} {x₀ : n → ℝ}
    (hF₀ : IsMinimalFace (qpFeasible G g H h) F₀) (hx₀ : x₀ ∈ F₀) :
    F₀ = {x : n → ℝ | Gᵀ *ᵥ (x - x₀) = 0 ∧ Hᵀ *ᵥ (x - x₀) = 0} := by
  obtain ⟨x₁, hx₁, hF₀_act⟩ := exists_mem_eq_activeFace_of_isFace hF₀.isFace
  have hx₁F := hF₀.isFace.subset hx₁
  have hno_pos : ∀ d : n → ℝ, (∀ i ∈ activeIneq G g x₁, (Gᵀ *ᵥ d) i = 0) → Hᵀ *ᵥ d = 0 →
      ∀ j : m, (Gᵀ *ᵥ d) j ≤ 0 := by
    intro d hdG hdH j; by_contra hgt
    obtain ⟨t, _, hzF, hss⟩ := exists_pos_ray_ssubset_activeIneq hx₁F hdG hdH ⟨j, lt_of_not_ge hgt⟩
    let F_z := activeFace G g H h (x₁ + t • d)
    have hFz_sub : F_z ⊆ F₀ := by
      rw [hF₀_act]; intro u hu; rw [mem_activeFace_iff] at hu ⊢
      exact ⟨hu.1, fun i hi ↦ hu.2 i (hss.1 hi)⟩
    have hx₁_Fz : x₁ ∈ F_z := (hF₀.2 F_z (isFace_activeFace hzF) hFz_sub).symm ▸ hx₁
    exact hss.2 fun i hi ↦ mem_activeIneq_iff.mpr ((mem_activeFace_iff.mp hx₁_Fz).2 i hi)
  have hker_x₁ : ∀ y ∈ F₀, Gᵀ *ᵥ (y - x₁) = 0 ∧ Hᵀ *ᵥ (y - x₁) = 0 := by
    intro y hy
    have hdH : Hᵀ *ᵥ (y - x₁) = 0 := by
      rw [Matrix.mulVec_sub, (hF₀.isFace.subset hy).2, hx₁F.2, sub_self]
    have hy_act : y ∈ activeFace G g H h x₁ := hF₀_act ▸ hy
    have hdG : ∀ i ∈ activeIneq G g x₁, (Gᵀ *ᵥ (y - x₁)) i = 0 := fun i hi ↦ by
      rw [Matrix.mulVec_sub, Pi.sub_apply, (mem_activeFace_iff.mp hy_act).2 i hi,
        mem_activeIneq_iff.mp hi, sub_self]
    refine ⟨funext fun j ↦ le_antisymm (hno_pos (y - x₁) hdG hdH j) ?_, hdH⟩
    have hneg := hno_pos (-(y - x₁))
      (fun i hi ↦ by rw [Matrix.mulVec_neg, Pi.neg_apply, hdG i hi, neg_zero])
      (by rw [Matrix.mulVec_neg, hdH, neg_zero]) j
    rw [Matrix.mulVec_neg, Pi.neg_apply] at hneg; rw [Pi.zero_apply]; linarith
  obtain ⟨hx₀G, hx₀H⟩ := hker_x₁ x₀ hx₀; ext x; refine ⟨fun hx ↦ ?_, fun ⟨hxG, hxH⟩ ↦ ?_⟩
  · obtain ⟨hxG, hxH⟩ := hker_x₁ x hx
    rw [Set.mem_ofPred_eq, show x - x₀ = (x - x₁) - (x₀ - x₁) by abel,
      Matrix.mulVec_sub, hxG, hx₀G, sub_self, Matrix.mulVec_sub, hxH, hx₀H, sub_self]
    exact ⟨rfl, rfl⟩
  · rw [show x = x₀ + (x - x₀) by abel]; exact lineality_add_mem_of_isFace hF₀.isFace hx₀ hxG hxH

/-- `F₀` is a minimal face of `qpFeasible G g H h` iff it is a face of `qpFeasible G g H h` that is
also an affine subspace of `n → ℝ`. -/
theorem isMinimalFace_qpFeasible_iff_affineSubspace {F₀ : Set (n → ℝ)} :
    IsMinimalFace (qpFeasible G g H h) F₀ ↔
      IsFace (qpFeasible G g H h) F₀ ∧ ∃ A : AffineSubspace ℝ (n → ℝ), (A : Set (n → ℝ)) = F₀ := by
  constructor
  · intro hF₀; obtain ⟨x₀, hx₀⟩ := hF₀.isFace.nonempty
    let K : Submodule ℝ (n → ℝ) := LinearMap.ker (qpConstraintBlock G H)ᵀ.mulVecLin
    refine ⟨hF₀.isFace, AffineSubspace.mk' x₀ K, ?_⟩
    rw [minimalFace_eq_vadd_ker hF₀ hx₀]; ext x
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, K, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, transpose_qpConstraintBlock_mulVec_eq_zero_iff, Set.mem_ofPred_eq]
  · rintro ⟨hface, A, hA⟩; refine ⟨hface, fun F₁ hF₁ hsub ↦ Set.Subset.antisymm hsub ?_⟩
    obtain ⟨y, hy⟩ := hF₁.nonempty; have hyA : y ∈ A := by rw [← SetLike.mem_coe, hA]; exact hsub hy
    intro x hx; have hxA : x ∈ A := by rw [← SetLike.mem_coe, hA]; exact hx
    have hline : ∀ t : ℝ, y + t • (x - y) ∈ qpFeasible G g H h := fun t ↦ by
      have hmemF₀ : AffineMap.lineMap y x t ∈ F₀ := by
        rw [← hA, SetLike.mem_coe]; exact AffineMap.lineMap_mem t hyA hxA
      have heq : y + t • (x - y) = AffineMap.lineMap y x t := by
        rw [AffineMap.lineMap_apply_module]; module
      exact hface.subset (heq ▸ hmemF₀)
    obtain ⟨hdG, hdH⟩ := ker_of_line_mem_qpFeasible hline
    rw [show x = y + (x - y) by abel]; exact lineality_add_mem_of_isFace hF₁ hy hdG hdH

/-- A subset `F₀ ⊆ qpFeasible G g H h` is a minimal face of `qpFeasible G g H h` iff `F₀` is
nonempty and equals `{x | (∀ i ∈ I₀, (Gᵀ *ᵥ x) i = g i) ∧ Hᵀ *ᵥ x = h}` for some `I₀ : Set m`. -/
theorem isMinimalFace_qpFeasible_iff_exists_affine_eq {F₀ : Set (n → ℝ)}
    (hsub : F₀ ⊆ qpFeasible G g H h) :
    IsMinimalFace (qpFeasible G g H h) F₀ ↔
      F₀.Nonempty ∧
        ∃ I₀ : Set m, F₀ = {x : n → ℝ | (∀ i ∈ I₀, (Gᵀ *ᵥ x) i = g i) ∧ Hᵀ *ᵥ x = h} := by
  constructor
  · intro hF₀; obtain ⟨x₀, hx₀⟩ := hF₀.isFace.nonempty
    have hx₀F := hsub hx₀; have hker := minimalFace_eq_vadd_ker hF₀ hx₀
    refine ⟨⟨x₀, hx₀⟩, activeIneq G g x₀, ?_⟩; ext x; constructor
    · intro hx; have hx_ker : Gᵀ *ᵥ (x - x₀) = 0 ∧ Hᵀ *ᵥ (x - x₀) = 0 := by rwa [hker] at hx
      refine ⟨fun i hi ↦ ?_, (hsub hx).2⟩; have h0 := congrFun hx_ker.1 i
      rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, mem_activeIneq_iff.mp hi] at h0; linarith
    · rintro ⟨hI₀, hHx⟩
      have hdG_act : ∀ i ∈ activeIneq G g x₀, (Gᵀ *ᵥ (x - x₀)) i = 0 := fun i hi ↦ by
        rw [Matrix.mulVec_sub, Pi.sub_apply, hI₀ i hi, mem_activeIneq_iff.mp hi, sub_self]
      have hdH : Hᵀ *ᵥ (x - x₀) = 0 := by rw [Matrix.mulVec_sub, hHx, hx₀F.2, sub_self]
      obtain ⟨t, ht, hz_pos, hz_neg⟩ :=
        exists_pos_add_sub_mem_qpFeasible_of_active_zero hx₀F hdG_act hdH
      have hz_in_F₀ : x₀ + t • (x - x₀) ∈ F₀ := hF₀.isFace.isExtreme.2 hz_pos hz_neg hx₀
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
      rw [hker] at hz_in_F₀ ⊢; rw [Set.mem_ofPred_eq] at hz_in_F₀ ⊢
      rw [show x₀ + t • (x - x₀) - x₀ = t • (x - x₀) by abel, Matrix.mulVec_smul] at hz_in_F₀
      exact ⟨(smul_eq_zero.mp hz_in_F₀.1).resolve_left ht.ne', hdH⟩
  · rintro ⟨⟨x₀, hx₀⟩, I₀, hEq⟩
    have hface_eq : F₀ = {x ∈ qpFeasible G g H h | ∀ i ∈ I₀, (Gᵀ *ᵥ x) i = g i} := by
      ext x; refine ⟨fun hx ↦ ⟨hsub hx, ?_⟩, fun ⟨hxF, hI⟩ ↦ ?_⟩
      · rw [hEq, Set.mem_ofPred_eq] at hx; exact hx.1
      · rw [hEq, Set.mem_ofPred_eq]; exact ⟨hI, hxF.2⟩
    refine ⟨isFace_of_activeSet_eq ⟨x₀, hx₀⟩ hface_eq,
      fun F₁ hF₁ hsub₁ ↦ Set.Subset.antisymm hsub₁ ?_⟩
    obtain ⟨y, hy⟩ := hF₁.nonempty
    have hy_eq : (∀ i ∈ I₀, (Gᵀ *ᵥ y) i = g i) ∧ Hᵀ *ᵥ y = h := by
      have h := hsub₁ hy; rwa [hEq, Set.mem_ofPred_eq] at h
    intro x hx; have hx_eq : (∀ i ∈ I₀, (Gᵀ *ᵥ x) i = g i) ∧ Hᵀ *ᵥ x = h := by
      rwa [hEq, Set.mem_ofPred_eq] at hx
    have hline : ∀ t : ℝ, y + t • (x - y) ∈ qpFeasible G g H h := fun t ↦ hsub <| by
      rw [hEq, Set.mem_ofPred_eq]
      refine ⟨fun i hi ↦ ?_, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
        hy_eq.2, hx_eq.2, sub_self, smul_zero, add_zero]⟩
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hy_eq.1 i hi, hx_eq.1 i hi]; ring
    obtain ⟨hdG, hdH⟩ := ker_of_line_mem_qpFeasible hline
    rw [show x = y + (x - y) by abel]; exact lineality_add_mem_of_isFace hF₁ hy hdG hdH

/-- Supporting-hyperplane characterization of faces of `qpFeasible G g H h`. -/
theorem isFace_qpFeasible_iff_supporting_hyperplane {F₀ : Set (n → ℝ)} :
    IsFace (qpFeasible G g H h) F₀ ↔ F₀.Nonempty ∧
      ∃ (a : n → ℝ) (α : ℝ), (∀ x ∈ qpFeasible G g H h, α ≤ a ⬝ᵥ x) ∧
        F₀ = {x ∈ qpFeasible G g H h | a ⬝ᵥ x = α} := by
  constructor
  · intro hF₀; classical
    let _ := Fintype.ofFinite m
    obtain ⟨hne, I₀, hEq⟩ := isFace_qpFeasible_iff_exists_activeSet.mp hF₀
    let u : m → ℝ := fun i ↦ if i ∈ I₀ then 1 else 0
    let a : n → ℝ := -(G *ᵥ u); let α : ℝ := -(u ⬝ᵥ g)
    have hdiff (x : n → ℝ) : a ⬝ᵥ x - α = ∑ i : m, u i * (g i - (Gᵀ *ᵥ x) i) := by
      have hpair : (G *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (Gᵀ *ᵥ x) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      change -(G *ᵥ u) ⬝ᵥ x - -(u ⬝ᵥ g) = _
      rw [neg_dotProduct, hpair, sub_neg_eq_add]; simp only [dotProduct]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hu_nn (i : m) : 0 ≤ u i := by simp only [u]; split_ifs <;> norm_num
    refine ⟨hne, a, α, fun x hx ↦ ?_, ?_⟩
    · linarith [hdiff x, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        mul_nonneg (hu_nn i) (sub_nonneg.mpr (hx.1 i))]
    · rw [hEq]; ext x; refine ⟨fun ⟨hx, hI₀⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hax⟩ ↦ ⟨hx, fun i hi ↦ ?_⟩⟩
      · have h0 : a ⬝ᵥ x - α = 0 := by
          rw [hdiff]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i ∈ I₀
          · rw [hI₀ i hi, sub_self, mul_zero]
          · simp [u, hi]
        linarith
      · have hsum0 : ∑ j : m, u j * (g j - (Gᵀ *ᵥ x) j) = 0 := by rw [← hdiff]; linarith
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg (hu_nn j) (sub_nonneg.mpr (hx.1 j))).mp hsum0 i (Finset.mem_univ i)
        simp only [u, hi, ↓reduceIte, one_mul] at hterm0; linarith
  · rintro ⟨hne, a, α, hsupp, hF₀⟩
    let φa : (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ a ⬝ᵥ x
        map_add' := dotProduct_add a
        map_smul' := fun r x ↦ by simp [dotProduct_smul] }
    refine isFace_inter_eq_of_forall_le (I := Set.univ) (φ := fun _ : Unit ↦ φa)
      (α := fun _ ↦ α) (convex_qpFeasible G g H h) hne (fun _ _ x hx ↦ hsupp x hx) ?_
    rw [hF₀]; ext x; simp [φa]

omit [Finite m] in
/-- Every minimal face `F₀` of `qpFeasible G g H h` has affine dimension
`Fintype.card n - qpConstraintRank G H`. -/
theorem finrank_direction_affineSpan_of_isMinimalFace [Fintype m] [Fintype p]
    {F₀ : Set (n → ℝ)} (hF₀ : IsMinimalFace (qpFeasible G g H h) F₀) :
    Module.finrank ℝ (affineSpan ℝ F₀).direction = Fintype.card n - qpConstraintRank G H := by
  obtain ⟨x₀, hx₀⟩ := hF₀.isFace.nonempty
  let K : Submodule ℝ (n → ℝ) := LinearMap.ker (qpConstraintBlock G H)ᵀ.mulVecLin
  have hF₀_coe : (AffineSubspace.mk' x₀ K : Set (n → ℝ)) = F₀ := by
    rw [minimalFace_eq_vadd_ker hF₀ hx₀]; ext x
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, K, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, transpose_qpConstraintBlock_mulVec_eq_zero_iff, Set.mem_ofPred_eq]
  rw [← hF₀_coe, AffineSubspace.affineSpan_coe, AffineSubspace.direction_mk']
  have h := qpConstraintRank_add_finrank_ker G H; dsimp only [K]; omega

end FiniteIneq
end QPFaces

/-! ### Vertex characterizations (Lemma 2.1) -/

section VertexCharacterizations

/-- A point `x ∈ S` of a convex set `S` in a real vector space is an extreme point of `S` iff
`x - d ∈ S ∧ x + d ∈ S` holds precisely for `d = 0`. -/
theorem mem_extremePoints_iff_sub_add_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x : E} (hx : x ∈ S) :
    x ∈ Set.extremePoints ℝ S ↔ ∀ d : E, (x - d ∈ S ∧ x + d ∈ S ↔ d = 0) := by
  constructor
  · intro hext d
    refine ⟨fun ⟨hsub, hadd⟩ ↦ add_eq_left.mp (hext.2 hadd hsub
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩),
      fun hd ↦ by simp [hd, hx]⟩
  · intro h
    refine mem_extremePoints_iff_left.mpr ⟨hx, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, heq⟩ ↦ ?_⟩
    let ε : ℝ := min a b
    have hε_pos : 0 < ε := lt_min ha hb
    have hsub : x - ε • (y₁ - y₂) ∈ S := by
      rw [show x - ε • (y₁ - y₂) = (a - ε) • y₁ + (b + ε) • y₂ by rw [← heq]; module]
      exact hS hy₁ hy₂ (sub_nonneg.mpr (min_le_left a b)) (by linarith) (by linarith)
    have hadd : x + ε • (y₁ - y₂) ∈ S := by
      rw [show x + ε • (y₁ - y₂) = (a + ε) • y₁ + (b - ε) • y₂ by rw [← heq]; module]
      exact hS hy₁ hy₂ (by linarith) (sub_nonneg.mpr (min_le_right a b)) (by linarith)
    have hy_eq : y₁ = y₂ :=
      sub_eq_zero.mp ((smul_eq_zero.mp ((h (ε • (y₁ - y₂))).mp ⟨hsub, hadd⟩)).resolve_left
        hε_pos.ne')
    rw [hy_eq, ← add_smul, hab, one_smul] at heq; exact hy_eq.trans heq

section ActiveConeAndVertices
variable {n m p : Type*} [Fintype n] {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}

/-- Active cone `{d | (∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ d) i ≤ 0) ∧ Hᵀ *ᵥ d = 0}` at `x`. -/
def activeCone (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (x : n → ℝ) : Set (n → ℝ) :=
  {d | (∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ d) i ≤ 0) ∧ Hᵀ *ᵥ d = 0}

lemma activeCone_def (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (x : n → ℝ) :
    activeCone G g H x = {d | (∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ d) i ≤ 0) ∧ Hᵀ *ᵥ d = 0} := rfl

@[simp, grind =] lemma mem_activeCone_iff {x d : n → ℝ} :
    d ∈ activeCone G g H x ↔ (∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ d) i ≤ 0) ∧ Hᵀ *ᵥ d = 0 := Iff.rfl

private lemma convex_activeCone (G : Matrix n m ℝ) (g : m → ℝ) (H : Matrix n p ℝ) (x : n → ℝ) :
    Convex ℝ (activeCone G g H x) := by
  intro d₁ hd₁ d₂ hd₂ a b ha hb _; rw [mem_activeCone_iff] at hd₁ hd₂ ⊢
  refine ⟨fun i hi ↦ ?_, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hd₁.2, hd₂.2, smul_zero, smul_zero, add_zero]⟩
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hd₁.1 i hi))
    (mul_nonpos_of_nonneg_of_nonpos hb (hd₂.1 i hi))

/-- Symmetric perturbation characterization of vertices of `qpFeasible G g H h`. -/
theorem mem_extremePoints_qpFeasible_iff_sub_add_mem {x : n → ℝ} (hx : x ∈ qpFeasible G g H h) :
    x ∈ Set.extremePoints ℝ (qpFeasible G g H h) ↔
      ∀ d : n → ℝ, (x - d ∈ qpFeasible G g H h ∧ x + d ∈ qpFeasible G g H h ↔ d = 0) :=
  mem_extremePoints_iff_sub_add_mem_of_convex (convex_qpFeasible G g H h) hx

/-- Symmetric perturbation characterization of vertices of `rltFeasible G g H h`. -/
theorem mem_extremePoints_rltFeasible_iff_sub_add_mem {z : (n → ℝ) × Matrix.SymmFrobenius n}
    (hz : z ∈ rltFeasible G g H h) :
    z ∈ Set.extremePoints ℝ (rltFeasible G g H h) ↔
      ∀ w : (n → ℝ) × Matrix.SymmFrobenius n,
        (z - w ∈ rltFeasible G g H h ∧ z + w ∈ rltFeasible G g H h ↔ w = 0) :=
  mem_extremePoints_iff_sub_add_mem_of_convex (convex_rltFeasible G g H h) hz

/-- If `qpFeasible G g H h` has an extreme point `x`, then `0` is an extreme point of
`qpRecession G H`. -/
theorem zero_mem_extremePoints_qpRecession_of_mem_extremePoints {x : n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (qpFeasible G g H h)) :
    (0 : n → ℝ) ∈ Set.extremePoints ℝ (qpRecession G H) := by
  have hconv : Convex ℝ (qpRecession G H) :=
    (show qpRecession G H = qpFeasible G 0 H 0 by ext d; simp) ▸ convex_qpFeasible G 0 H 0
  rw [mem_extremePoints_iff_sub_add_mem_of_convex hconv (zero_mem_qpRecession G H)]; intro d
  refine ⟨fun ⟨hnd, hd⟩ ↦ ?_, by rintro rfl; exact ⟨by simp, by simp⟩⟩
  rw [zero_sub] at hnd; rw [zero_add] at hd
  exact ((mem_extremePoints_qpFeasible_iff_sub_add_mem hx.1).mp hx d).mp
    ⟨by simpa [sub_eq_add_neg] using add_smul_mem_qpFeasible hx.1 hnd zero_le_one,
     by simpa using add_smul_mem_qpFeasible hx.1 hd zero_le_one⟩

section FiniteIneqVertices
variable [Finite m]

private lemma mem_extremePoints_qpFeasible_iff_active_ker {x : n → ℝ}
    (hx : x ∈ qpFeasible G g H h) :
    x ∈ Set.extremePoints ℝ (qpFeasible G g H h) ↔
      ∀ d : n → ℝ, (∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ d) i = 0) → Hᵀ *ᵥ d = 0 → d = 0 := by
  rw [mem_extremePoints_qpFeasible_iff_sub_add_mem hx]
  refine ⟨fun hext d hdG hdH ↦ ?_, fun hker d ↦ ⟨fun ⟨hsub, hadd⟩ ↦ hker d (fun i hi ↦ ?_) ?_,
    fun hd0 ↦ by simp [hd0, hx]⟩⟩
  · obtain ⟨t, ht, hadd, hsub⟩ := exists_pos_add_sub_mem_qpFeasible_of_active_zero hx hdG hdH
    exact (smul_eq_zero.mp ((hext (t • d)).mp ⟨hsub, hadd⟩)).resolve_left ht.ne'
  · have h₁ := hsub.1 i; have h₂ := hadd.1 i
    rw [Matrix.mulVec_sub, Pi.sub_apply, mem_activeIneq_iff.mp hi] at h₁
    rw [Matrix.mulVec_add, Pi.add_apply, mem_activeIneq_iff.mp hi] at h₂; linarith
  · have h₂ := hadd.2; rw [Matrix.mulVec_add, hx.2] at h₂; exact add_eq_left.mp h₂

/-- A feasible point `x` of `qpFeasible G g H h` is an extreme point iff `0` is an extreme point of
`activeCone G g H x`. -/
theorem mem_extremePoints_qpFeasible_iff_zero_mem_extremePoints_activeCone {x : n → ℝ}
    (hx : x ∈ qpFeasible G g H h) :
    x ∈ Set.extremePoints ℝ (qpFeasible G g H h) ↔
      (0 : n → ℝ) ∈ Set.extremePoints ℝ (activeCone G g H x) := by
  have h0 : (0 : n → ℝ) ∈ activeCone G g H x := by simp
  rw [mem_extremePoints_qpFeasible_iff_active_ker hx,
    mem_extremePoints_iff_sub_add_mem_of_convex (convex_activeCone G g H x) h0]
  refine forall_congr' fun d ↦ ⟨fun h ↦ ⟨fun ⟨hnd, hd⟩ ↦ h (fun i hi ↦ ?_) ?_,
      fun hd0 ↦ by simp [hd0, h0]⟩, fun h hdG hdH ↦ h.mp ⟨?_, ?_⟩⟩
  · rw [zero_sub, mem_activeCone_iff] at hnd; rw [zero_add, mem_activeCone_iff] at hd
    have h₁ := hnd.1 i hi; rw [Matrix.mulVec_neg, Pi.neg_apply] at h₁; linarith [hd.1 i hi]
  · rw [zero_add, mem_activeCone_iff] at hd; exact hd.2
  · rw [zero_sub, mem_activeCone_iff]
    exact ⟨fun i hi ↦ by rw [Matrix.mulVec_neg, Pi.neg_apply, hdG i hi, neg_zero],
      by rw [Matrix.mulVec_neg, hdH, neg_zero]⟩
  · rw [zero_add, mem_activeCone_iff]; exact ⟨fun i hi ↦ (hdG i hi).le, hdH⟩

/-- For a nonempty `qpFeasible G g H h`, `0` is an extreme point of `qpRecession G H` iff
`qpFeasible G g H h` has at least one extreme point. -/
theorem zero_mem_extremePoints_qpRecession_iff_nonempty_extremePoints
    (hne : (qpFeasible G g H h).Nonempty) :
    (0 : n → ℝ) ∈ Set.extremePoints ℝ (qpRecession G H) ↔
      (Set.extremePoints ℝ (qpFeasible G g H h)).Nonempty := by
  refine ⟨fun h0 ↦ ?_, fun ⟨x, hx⟩ ↦ zero_mem_extremePoints_qpRecession_of_mem_extremePoints hx⟩
  have hconv : Convex ℝ (qpRecession G H) :=
    (show qpRecession G H = qpFeasible G 0 H 0 by ext d; simp) ▸ convex_qpFeasible G 0 H 0
  have h0_iff :=
    (mem_extremePoints_iff_sub_add_mem_of_convex hconv (zero_mem_qpRecession G H)).mp h0
  obtain ⟨F₀, hF₀⟩ := exists_isMinimalFace_qpFeasible_of_nonempty hne
  obtain ⟨x₀, hx₀⟩ := hF₀.isFace.nonempty
  have hker := minimalFace_eq_vadd_ker hF₀ hx₀
  have hsing : F₀ = {x₀} := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hx₀⟩; rw [hker] at hx
    have hnd : 0 - (x - x₀) ∈ qpRecession G H := by
      rw [zero_sub, mem_qpRecession_iff, Matrix.mulVec_neg, hx.1, neg_zero, Matrix.mulVec_neg,
        hx.2, neg_zero]; exact ⟨le_rfl, rfl⟩
    have hd : 0 + (x - x₀) ∈ qpRecession G H := by
      rw [zero_add, mem_qpRecession_iff, hx.1, hx.2]; exact ⟨le_rfl, rfl⟩
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp ((h0_iff (x - x₀)).mp ⟨hnd, hd⟩))
  exact ⟨x₀, isMinimalFace_singleton_iff_mem_extremePoints.mp (hsing ▸ hF₀)⟩

/-- Unique linear-program minimizer characterization of vertices of `qpFeasible G g H h`. -/
theorem mem_extremePoints_qpFeasible_iff_exists_unique_minimizer {x : n → ℝ}
    (hx : x ∈ qpFeasible G g H h) :
    x ∈ Set.extremePoints ℝ (qpFeasible G g H h) ↔
      ∃ a : n → ℝ, ∀ y ∈ qpFeasible G g H h, a ⬝ᵥ x ≤ a ⬝ᵥ y ∧ (a ⬝ᵥ y = a ⬝ᵥ x → y = x) := by
  constructor
  · intro hext
    obtain ⟨_, a, α, hsupp, hEq⟩ := isFace_qpFeasible_iff_supporting_hyperplane.mp
      (isFace_singleton_iff_mem_extremePoints.mpr hext)
    have hx_eq : a ⬝ᵥ x = α := (hEq ▸ Set.mem_singleton x).2
    refine ⟨a, fun y hy ↦ ⟨hx_eq ▸ hsupp y hy, fun hay ↦ ?_⟩⟩
    have hmem : y ∈ {z ∈ qpFeasible G g H h | a ⬝ᵥ z = α} := ⟨hy, hay.trans hx_eq⟩
    rw [← hEq] at hmem; exact Set.mem_singleton_iff.mp hmem
  · rintro ⟨a, ha⟩; rw [mem_extremePoints_qpFeasible_iff_sub_add_mem hx]; intro d
    refine ⟨fun ⟨hsub, hadd⟩ ↦ ?_, fun hd0 ↦ by simp [hd0, hx]⟩
    have h₁ := (ha (x - d) hsub).1; rw [dotProduct_sub] at h₁
    have h₂ := (ha (x + d) hadd).1; rw [dotProduct_add] at h₂
    exact add_eq_left.mp ((ha (x + d) hadd).2 (by rw [dotProduct_add]; linarith))

/-- Full-row-rank characterization of vertices via the active submatrix block `[G⁰ H]`. -/
theorem mem_extremePoints_qpFeasible_iff_active_fullRowRank [Finite p] {x : n → ℝ}
    (hx : x ∈ qpFeasible G g H h) :
    x ∈ Set.extremePoints ℝ (qpFeasible G g H h) ↔
      ((qpConstraintBlock (G.submatrix id (Subtype.val : activeIneq G g x → m)) H)ᵀ).rank =
        Fintype.card n := by
  let _ := Fintype.ofFinite (activeIneq G g x); let _ := Fintype.ofFinite p
  rw [Matrix.rank_transpose, mem_extremePoints_qpFeasible_iff_active_ker hx,
    ← qpConstraintRank_def, qpConstraintRank_eq_card_iff_ker_eq_bot]
  refine forall_congr' fun d ↦ ?_
  have hG : (G.submatrix id (Subtype.val : activeIneq G g x → m))ᵀ *ᵥ d = 0 ↔
      ∀ i ∈ activeIneq G g x, (Gᵀ *ᵥ d) i = 0 := by simp [funext_iff, Matrix.mulVec, dotProduct]
  rw [hG]

/-- Explicit column-partition characterization of vertices of `qpFeasible G g H h`. -/
theorem mem_extremePoints_qpFeasible_iff_exists_partition [Fintype p] {x : n → ℝ}
    (hx : x ∈ qpFeasible G g H h) :
    x ∈ Set.extremePoints ℝ (qpFeasible G g H h) ↔
      ∃ (k₀ k₁ : ℕ) (e : Fin k₀ ⊕ Fin k₁ ≃ m),
        (∀ i : Fin k₀, (Gᵀ *ᵥ x) (e (Sum.inl i)) = g (e (Sum.inl i))) ∧
        (∀ j : Fin k₁, (Gᵀ *ᵥ x) (e (Sum.inr j)) < g (e (Sum.inr j))) ∧
        (qpConstraintBlock (G.submatrix id (e ∘ Sum.inl)) H).rank = Fintype.card n := by
  rw [mem_extremePoints_qpFeasible_iff_active_ker hx]; constructor
  · intro hker; classical
    let _ := Fintype.ofFinite m
    let e₀ := (Fintype.equivFin (activeIneq G g x)).symm
    let e₁ := (Fintype.equivFin {j : m // j ∉ activeIneq G g x}).symm
    let e := (Equiv.sumCongr e₀ e₁).trans (Equiv.sumCompl (· ∈ activeIneq G g x))
    refine ⟨_, _, e, fun i ↦ mem_activeIneq_iff.mp (e₀ i).2, fun j ↦
      lt_of_le_of_ne (hx.1 (e₁ j)) (mt mem_activeIneq_iff.mpr (e₁ j).2), ?_⟩
    rw [← qpConstraintRank_def, qpConstraintRank_eq_card_iff_ker_eq_bot]; intro d hdG₀ hdH
    refine hker d (fun idx hidx ↦ ?_) hdH
    let i := e₀.symm ⟨idx, hidx⟩; have he : e (Sum.inl i) = idx := by simp [e, i]
    simpa [Matrix.mulVec, dotProduct, he] using congrFun hdG₀ i
  · rintro ⟨k₀, k₁, e, heq, _, hrank⟩ d hdG hdH
    rw [← qpConstraintRank_def, qpConstraintRank_eq_card_iff_ker_eq_bot] at hrank
    refine hrank d (funext fun i ↦ ?_) hdH
    simpa [Matrix.mulVec, dotProduct] using hdG (e (Sum.inl i)) (mem_activeIneq_iff.mpr (heq i))

end FiniteIneqVertices
end ActiveConeAndVertices

/-- Planar counterexample on `[0, 1]^2 ⊆ Fin 2 → ℝ` showing that `0` can be an extreme point of
`qpRecession G H` while `![1 / 2, 1 / 2] ∈ qpFeasible G g H h` is not an extreme point. -/
theorem exists_counterexample_vertex_chars_v_fin2 :
    ∃ (G : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (g : Fin 2 ⊕ Fin 2 → ℝ)
      (H : Matrix (Fin 2) Empty ℝ) (h : Empty → ℝ) (x₀ : Fin 2 → ℝ),
      qpFeasible G g H h = Set.Icc 0 1 ∧ x₀ = ![1 / 2, 1 / 2] ∧ x₀ ∈ qpFeasible G g H h ∧
      (0 : Fin 2 → ℝ) ∈ Set.extremePoints ℝ (qpRecession G H) ∧
      x₀ ∉ Set.extremePoints ℝ (qpFeasible G g H h) := by
  let G : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ := qpConstraintBlock (-1) 1
  let g : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let H : Matrix (Fin 2) Empty ℝ := Matrix.of fun _ k ↦ k.elim
  let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hbox : qpFeasible G g H Empty.elim = Set.Icc 0 1 := by
    ext x; rw [mem_qpFeasible_iff, Set.mem_Icc]
    have hH : Hᵀ *ᵥ x = Empty.elim := funext fun k ↦ k.elim
    simp only [G, Pi.le_def, Sum.forall, transpose_qpConstraintBlock_mulVec_inl,
      transpose_qpConstraintBlock_mulVec_inr, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, g, Sum.elim_inl, Sum.elim_inr,
      hH, and_true]; simp
  have hrec : qpRecession G H = {0} := by
    ext d; rw [mem_qpRecession_iff, Set.mem_singleton_iff]
    have hH : Hᵀ *ᵥ d = 0 := funext fun k ↦ k.elim
    simp only [G, Pi.le_def, Sum.forall, transpose_qpConstraintBlock_mulVec_inl,
      transpose_qpConstraintBlock_mulVec_inr, Matrix.transpose_neg, Matrix.transpose_one,
      Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply, neg_nonpos, hH, and_true]
    exact ⟨fun ⟨hge, hle⟩ ↦ funext fun j ↦ le_antisymm (hle j) (hge j),
      fun hd ↦ by subst hd; simp⟩
  have hx₀_mem : x₀ ∈ qpFeasible G g H Empty.elim := by
    rw [hbox, Set.mem_Icc]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [x₀], fun j ↦ by fin_cases j <;> norm_num [x₀]⟩
  refine ⟨G, g, H, Empty.elim, x₀, hbox, rfl, hx₀_mem,
    by rw [hrec, extremePoints_singleton]; exact Set.mem_singleton 0, ?_⟩
  rw [mem_extremePoints_qpFeasible_iff_sub_add_mem hx₀_mem]; intro hall
  let d : Fin 2 → ℝ := ![1 / 4, 0]
  have hsub : x₀ - d ∈ qpFeasible G g H Empty.elim := by
    rw [hbox, Set.mem_Icc]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [x₀, d], fun j ↦ by fin_cases j <;> norm_num [x₀, d]⟩
  have hadd : x₀ + d ∈ qpFeasible G g H Empty.elim := by
    rw [hbox, Set.mem_Icc]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [x₀, d], fun j ↦ by fin_cases j <;> norm_num [x₀, d]⟩
  have h0 := congrFun ((hall d).mp ⟨hsub, hadd⟩) 0; norm_num [d] at h0

end VertexCharacterizations

end Papers.arxiv_2303_15073
