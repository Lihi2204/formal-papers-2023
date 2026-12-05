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

public import Papers.arxiv_2303_15073.Duality

/-!
# Optimality and Uniqueness at Midpoint Cross Vertices for RLT Relaxations

This module formalizes primal-dual optimality and uniqueness characterizations at midpoint cross
vertices `((1/2)(v₁ + v₂), (1/2)(v₁ v₂ᵀ + v₂ v₁ᵀ))` of the Reformulation-Linearization Technique
`(RLT)` relaxation in both general index form and explicit 4-block partitioned form, together with
a concrete counterexample on `[0, 1]^2` demonstrating that entrywise nonnegativity of the dual
matrix `S` on the `(0, 3)` block cannot be omitted.

## Main declarations

- `Papers.arxiv_2303_15073.isMinOn_symmCross_rltFeasible_of_dual_support`: dual-support
  sufficiency for any two QP-feasible points `v₁, v₂`.
- `Papers.arxiv_2303_15073.isMinOn_symmCross_rltFeasible_iff`,
  `Papers.arxiv_2303_15073.eq_symmCross_of_isMinOn_of_pos`: necessary and sufficient optimality
  and uniqueness characterizations at midpoint cross lifts of extreme points in general index form.
- `Papers.arxiv_2303_15073.isMinOn_symmCross_block_iff`,
  `Papers.arxiv_2303_15073.eq_symmCross_block_of_isMinOn_of_pos`: explicit 4-block partitioned
  optimality and uniqueness characterizations at midpoint cross lifts.
- `Papers.arxiv_2303_15073.exists_counterexample_type2vertices_not_nonneg_fin2`: counterexample
  on `[0, 1]^2` showing that omitting entrywise nonnegativity on the `(0, 3)` block of `S` breaks
  sufficiency in the midpoint-vertex optimality characterization.

## Source correspondence

Formalizes Proposition 4.2 (`\label{type2vertices}`, `\eqref{defuStype2}`) in Section 4 of
`arXiv:2303.15073`:
- Proposition 4.2 (`\label{type2vertices}`, `\eqref{defuStype2}`):
  `isMinOn_symmCross_rltFeasible_of_dual_support`, `isMinOn_symmCross_rltFeasible_iff`,
  `eq_symmCross_of_isMinOn_of_pos`, `isMinOn_symmCross_block_iff`,
  `eq_symmCross_block_of_isMinOn_of_pos`,
  `exists_counterexample_type2vertices_not_nonneg_fin2`.

## Formalization Notes

- In `arXiv:2303.15073`, Proposition 4.2 (`\label{type2vertices}`, display `\eqref{defuStype2}`,
  line 895) writes `\hat S \in \mathcal{S}^m` instead of `\hat S \in \mathcal{N}^m` (entrywise
  nonnegative symmetric matrices, as required by `(RLT-D)` and Lemma 4.1). Because the RLT
  quadratic constraint matrix vanishes on the `(0, 3)` and `(3, 0)` blocks at the midpoint cross
  lift while taking positive values there at other RLT-feasible points, allowing a negative entry
  in `\hat S^{03}` violates dual nonnegativity and invalidates sufficiency even when
  `\hat u^0, \hat S^{00}, \hat S^{01}, \hat S^{02}, \hat S^{11}, \hat S^{22}` are all strictly
  positive (`exists_counterexample_type2vertices_not_nonneg_fin2`). Requiring entrywise
  nonnegativity (`IsRLTDualFeasible`, i.e., `\hat S \in \mathcal{N}^m`) restores both the
  equivalence and the uniqueness conclusion (`isMinOn_symmCross_rltFeasible_iff`,
  `isMinOn_symmCross_block_iff`, `eq_symmCross_of_isMinOn_of_pos`,
  `eq_symmCross_block_of_isMinOn_of_pos`). Note also a minor subscript typo on line 892 where
  `(G^1)^T v^2 < g^2` and `(G^2)^T v^1 < g^1` stand for `(G^1)^T v^2 < g^1` and
  `(G^2)^T v^1 < g^2` (matching `g^1 \in \mathbb{R}^{m_1}`, `g^2 \in \mathbb{R}^{m_2}`, and
  lines 470–471).
-/

@[expose] public section

namespace Papers.arxiv_2303_15073

open Matrix

/-! ### Private algebraic helpers -/

section PrivateHelpers

private lemma dotProduct_eq_zero_iff_of_nonneg {m : Type*} [Fintype m] {u r : m → ℝ}
    (hu : 0 ≤ u) (hr : 0 ≤ r) :
    u ⬝ᵥ r = 0 ↔ ∀ i, 0 < r i → u i = 0 := by
  simp only [dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hu i) (hr i))]
  refine ⟨fun h i hri ↦ (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_right hri.ne',
    fun h i _ ↦ ?_⟩
  rcases eq_or_lt_of_le (hr i) with hri | hri
  · have hri0 : r i = 0 := hri.symm; rw [hri0, mul_zero]
  · rw [h i hri, zero_mul]

private lemma double_sum_mul_eq_zero_iff_of_nonneg {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    (∑ i : m, ∑ j : m, A i j * B i j) = 0 ↔ ∀ i j, 0 < B i j → A i j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hB i j))]
  refine ⟨fun h i j hBij ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · have hsum := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (fun k _ ↦ mul_nonneg (hA i k) (hB i k))
    have hi := hsum.mp (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hi).resolve_right hBij.ne'
  · rcases eq_or_lt_of_le (hB i j) with hBij | hBij
    · have hBij0 : B i j = 0 := hBij.symm; rw [hBij0, mul_zero]
    · rw [h i j hBij, zero_mul]

private lemma eq_zero_of_symmCross_eq_zero {n : Type*} {w d : n → ℝ} (hw : w ≠ 0)
    (hcross : symmCross w d = 0) : d = 0 := by
  have hne : ∃ a₀ : n, w a₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨a₀, ha₀⟩ := hne
  have hdiag : (symmCross w d).toMatrix a₀ a₀ = 0 := by rw [hcross, map_zero, Matrix.zero_apply]
  rw [toMatrix_symmCross_apply] at hdiag
  have hda₀ : d a₀ = 0 := (mul_eq_zero.mp (by linarith : w a₀ * d a₀ = 0)).resolve_left ha₀
  ext b
  have hab : (symmCross w d).toMatrix a₀ b = 0 := by rw [hcross, map_zero, Matrix.zero_apply]
  rw [toMatrix_symmCross_apply, hda₀, zero_mul, add_zero] at hab
  simpa only [Pi.zero_apply] using
    (mul_eq_zero.mp (by linarith : w a₀ * d b = 0)).resolve_left ha₀

private lemma cross_slack_pos_iff {n m p : Type*} [Fintype n]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v₁ v₂ : n → ℝ} (hv₁ : v₁ ∈ qpFeasible G g H h) (hv₂ : v₂ ∈ qpFeasible G g H h) (i j : m) :
    0 < (g i - (Gᵀ *ᵥ v₁) i) * (g j - (Gᵀ *ᵥ v₂) j) +
          (g i - (Gᵀ *ᵥ v₂) i) * (g j - (Gᵀ *ᵥ v₁) j) ↔
      ((Gᵀ *ᵥ v₁) i < g i ∧ (Gᵀ *ᵥ v₂) j < g j) ∨
        ((Gᵀ *ᵥ v₂) i < g i ∧ (Gᵀ *ᵥ v₁) j < g j) := by
  have hr₁i : 0 ≤ g i - (Gᵀ *ᵥ v₁) i := sub_nonneg.mpr ((mem_qpFeasible_iff.mp hv₁).1 i)
  have hr₁j : 0 ≤ g j - (Gᵀ *ᵥ v₁) j := sub_nonneg.mpr ((mem_qpFeasible_iff.mp hv₁).1 j)
  have hr₂i : 0 ≤ g i - (Gᵀ *ᵥ v₂) i := sub_nonneg.mpr ((mem_qpFeasible_iff.mp hv₂).1 i)
  have hr₂j : 0 ≤ g j - (Gᵀ *ᵥ v₂) j := sub_nonneg.mpr ((mem_qpFeasible_iff.mp hv₂).1 j)
  constructor
  · intro hpos
    by_contra hnot; push Not at hnot; obtain ⟨h1, h2⟩ := hnot
    have hterm1 : (g i - (Gᵀ *ᵥ v₁) i) * (g j - (Gᵀ *ᵥ v₂) j) = 0 := by
      rcases lt_or_eq_of_le ((mem_qpFeasible_iff.mp hv₁).1 i) with hi | hi
      · rw [le_antisymm (sub_nonpos.mpr (h1 hi)) hr₂j, mul_zero]
      · rw [hi, sub_self, zero_mul]
    have hterm2 : (g i - (Gᵀ *ᵥ v₂) i) * (g j - (Gᵀ *ᵥ v₁) j) = 0 := by
      rcases lt_or_eq_of_le ((mem_qpFeasible_iff.mp hv₂).1 i) with hi | hi
      · rw [le_antisymm (sub_nonpos.mpr (h2 hi)) hr₁j, mul_zero]
      · rw [hi, sub_self, zero_mul]
    linarith
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj))
        (mul_nonneg hr₂i hr₁j)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hr₁i hr₂j)
        (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj))

private lemma eq_two_nsmul_symmCross_of_active_quad
    {n m p : Type*} [Fintype n] [Finite m] [Finite p]
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v : n → ℝ} (hv : v ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    {d : n → ℝ} {D : Matrix.SymmFrobenius n}
    (hd_H : Hᵀ *ᵥ d = 0)
    (hD_H : Hᵀ * D.toMatrix = Matrix.vecMulVec h d)
    (hq_act : ∀ i ∈ activeIneq G g v, ∀ j ∈ activeIneq G g v, rltQuadLin G g d D i j = 0) :
    D = 2 • symmCross v d := by
  refine sub_eq_zero.mp
    (eq_zero_of_extremePoint_active_quad_eq_zero hv ?_ fun i hi j hj ↦ ?_)
  · rw [map_sub, Matrix.mul_sub, hD_H]
    ext k b
    have hkv : (Hᵀ *ᵥ v) k = h k := congrFun (mem_qpFeasible_iff.mp hv.1).2 k
    have hkd : (Hᵀ *ᵥ d) k = 0 := congrFun hd_H k
    have hcross_kb : (Hᵀ * (2 • symmCross v d).toMatrix) k b =
        (Hᵀ *ᵥ v) k * d b + (Hᵀ *ᵥ d) k * v b := by
      simp only [two_nsmul, map_add, Matrix.add_apply, Matrix.mul_apply,
        Matrix.transpose_apply, toMatrix_symmCross_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [Matrix.sub_apply, hcross_kb, hkv, hkd, Matrix.vecMulVec_apply, Matrix.zero_apply]; ring
  · have hqlin := hq_act i hi j hj
    rw [rltQuadLin_apply] at hqlin
    have hcross_ij : (Gᵀ * (2 • symmCross v d).toMatrix * G) i j =
        (Gᵀ *ᵥ v) i * (Gᵀ *ᵥ d) j + (Gᵀ *ᵥ d) i * (Gᵀ *ᵥ v) j := by
      have hmat : (2 • symmCross v d).toMatrix =
          Matrix.vecMulVec v d + Matrix.vecMulVec d v := by
        ext a b
        simp only [two_nsmul, map_add, Matrix.add_apply, toMatrix_symmCross_apply,
          Matrix.vecMulVec_apply]; ring
      have hvec (u₁ u₂ : n → ℝ) :
          (Gᵀ * Matrix.vecMulVec u₁ u₂ * G) i j = (Gᵀ *ᵥ u₁) i * (Gᵀ *ᵥ u₂) j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hmat, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hvec, hvec]
    rw [map_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hcross_ij,
      mem_activeIneq_iff.mp hi, mem_activeIneq_iff.mp hj]
    linarith

end PrivateHelpers

/-! ### General midpoint cross-vertex optimality and uniqueness -/

section General
variable {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]

/-- Dual-support sufficiency for any two QP-feasible points `v₁, v₂ ∈ qpFeasible G g H h` (not
required to be extreme points): if `(u, w, R, S)` is dual-feasible for `(RLT-D)` with `u`
supported on the inequalities jointly active at `v₁` and `v₂` and `S` vanishing wherever the
symmetrized product slack `(g - Gᵀ v₁)(g - Gᵀ v₂)ᵀ + (g - Gᵀ v₂)(g - Gᵀ v₁)ᵀ` is strictly
positive, then `((1/2) • (v₁ + v₂), symmCross v₁ v₂)` minimizes `rltObj Q c` on
`rltFeasible G g H h`. -/
theorem isMinOn_symmCross_rltFeasible_of_dual_support
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v₁ v₂ : n → ℝ} (hv₁ : v₁ ∈ qpFeasible G g H h) (hv₂ : v₂ ∈ qpFeasible G g H h)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S)
    (hu_zero : ∀ i, ¬((Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i) → u i = 0)
    (hS_zero : ∀ i j,
      0 < (g i - (Gᵀ *ᵥ v₁) i) * (g j - (Gᵀ *ᵥ v₂) j) +
            (g i - (Gᵀ *ᵥ v₂) i) * (g j - (Gᵀ *ᵥ v₁) j) →
        S.toMatrix i j = 0) :
    IsMinOn (rltObj Q c) (rltFeasible G g H h)
      ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) := by
  have hz := symmCross_mem_rltFeasible hv₁ hv₂
  rw [isMinOn_rltFeasible_iff_exists_dual hz]
  obtain ⟨hu_nn, hS_nn, _, _⟩ := isRLTDualFeasible_iff.mp hd
  obtain ⟨hGz, _, _, hQz⟩ := mem_rltFeasible_iff.mp hz
  refine ⟨u, w, R, S, hd, ?_, ?_⟩
  · refine (dotProduct_eq_zero_iff_of_nonneg hu_nn (fun i ↦ sub_nonneg.mpr (hGz i))).mpr
      fun i hi ↦ hu_zero i ?_
    rintro ⟨hi₁, hi₂⟩
    simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, hi₁, hi₂] at hi; linarith
  · rw [inner_rltDualResidualMat_sub]
    refine (double_sum_mul_eq_zero_iff_of_nonneg hS_nn hQz).mpr fun i j hij ↦ hS_zero i j ?_
    rw [rltQuadMat_symmCross] at hij
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
      smul_eq_mul] at hij; linarith

/-- Necessary and sufficient optimality conditions for a midpoint cross lift
`((1/2) • (v₁ + v₂), symmCross v₁ v₂)` associated with extreme points `v₁, v₂` of
`qpFeasible G g H h`. -/
theorem isMinOn_symmCross_rltFeasible_iff
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v₁ v₂ : n → ℝ}
    (hv₁ : v₁ ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    (hv₂ : v₂ ∈ Set.extremePoints ℝ (qpFeasible G g H h)) :
    IsMinOn (rltObj Q c) (rltFeasible G g H h)
        ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) ↔
      ∃ (u : m → ℝ) (w : p → ℝ) (R : Matrix p n ℝ) (S : Matrix.SymmFrobenius m),
        IsRLTDualFeasible Q c G g H h u w R S ∧
          (∀ i, ¬((Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i) → u i = 0) ∧
          (∀ i j,
            (((Gᵀ *ᵥ v₁) i < g i ∧ (Gᵀ *ᵥ v₂) j < g j) ∨
              ((Gᵀ *ᵥ v₂) i < g i ∧ (Gᵀ *ᵥ v₁) j < g j)) →
              S.toMatrix i j = 0) := by
  have hz := symmCross_mem_rltFeasible hv₁.1 hv₂.1
  constructor
  · intro hmin
    obtain ⟨u, w, R, S, hd, hu_cs, hS_cs⟩ := (isMinOn_rltFeasible_iff_exists_dual hz).mp hmin
    obtain ⟨hu_nn, hS_nn, _, _⟩ := isRLTDualFeasible_iff.mp hd
    obtain ⟨hGz, _, _, hQz⟩ := mem_rltFeasible_iff.mp hz
    refine ⟨u, w, R, S, hd, fun i hi ↦ ?_, fun i j hij ↦ ?_⟩
    · refine (dotProduct_eq_zero_iff_of_nonneg hu_nn
        (fun k ↦ sub_nonneg.mpr (hGz k))).mp hu_cs i ?_
      have hle₁ := (mem_qpFeasible_iff.mp hv₁.1).1 i
      have hle₂ := (mem_qpFeasible_iff.mp hv₂.1).1 i
      have hstrict : (Gᵀ *ᵥ v₁) i + (Gᵀ *ᵥ v₂) i < 2 * g i := by
        by_contra hge; exact hi ⟨by linarith, by linarith⟩
      simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linarith
    · rw [inner_rltDualResidualMat_sub] at hS_cs
      refine (double_sum_mul_eq_zero_iff_of_nonneg hS_nn hQz).mp hS_cs i j ?_
      have hpos := (cross_slack_pos_iff hv₁.1 hv₂.1 i j).mpr hij
      rw [rltQuadMat_symmCross]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
        smul_eq_mul]; linarith
  · rintro ⟨u, w, R, S, hd, hu_zero, hS_zero⟩
    exact isMinOn_symmCross_rltFeasible_of_dual_support hv₁.1 hv₂.1 hd hu_zero fun i j hij ↦
      hS_zero i j ((cross_slack_pos_iff hv₁.1 hv₂.1 i j).mp hij)

/-- Uniqueness of the optimal midpoint cross lift `((1/2) • (v₁ + v₂), symmCross v₁ v₂)` for
distinct extreme points `v₁ ≠ v₂` of `qpFeasible G g H h` when `u` is strictly positive on the
jointly active block `(0)` and `S` is strictly positive on blocks `(0,0)`, `(0,1)`, `(0,2)`,
`(1,1)`, and `(2,2)` (with `S ≥ 0` on `(0,3)` from `IsRLTDualFeasible`). -/
theorem eq_symmCross_of_isMinOn_of_pos
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G : Matrix n m ℝ} {g : m → ℝ} {H : Matrix n p ℝ} {h : p → ℝ}
    {v₁ v₂ : n → ℝ}
    (hv₁ : v₁ ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    (hv₂ : v₂ ∈ Set.extremePoints ℝ (qpFeasible G g H h))
    (hne : v₁ ≠ v₂)
    {u : m → ℝ} {w : p → ℝ} {R : Matrix p n ℝ} {S : Matrix.SymmFrobenius m}
    (hd : IsRLTDualFeasible Q c G g H h u w R S)
    (hu_zero : ∀ i, ¬((Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i) → u i = 0)
    (hS_zero : ∀ i j,
      (((Gᵀ *ᵥ v₁) i < g i ∧ (Gᵀ *ᵥ v₂) j < g j) ∨
        ((Gᵀ *ᵥ v₂) i < g i ∧ (Gᵀ *ᵥ v₁) j < g j)) →
        S.toMatrix i j = 0)
    (hu_pos : ∀ i, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i → 0 < u i)
    (hS₀₀_pos : ∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j = g j ∧ (Gᵀ *ᵥ v₂) j = g j → 0 < S.toMatrix i j)
    (hS₀₁_pos : ∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j = g j ∧ (Gᵀ *ᵥ v₂) j < g j → 0 < S.toMatrix i j)
    (hS₀₂_pos : ∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j < g j ∧ (Gᵀ *ᵥ v₂) j = g j → 0 < S.toMatrix i j)
    (hS₁₁_pos : ∀ i j, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i < g i →
      (Gᵀ *ᵥ v₁) j = g j ∧ (Gᵀ *ᵥ v₂) j < g j → 0 < S.toMatrix i j)
    (hS₂₂_pos : ∀ i j, (Gᵀ *ᵥ v₁) i < g i ∧ (Gᵀ *ᵥ v₂) i = g i →
      (Gᵀ *ᵥ v₁) j < g j ∧ (Gᵀ *ᵥ v₂) j = g j → 0 < S.toMatrix i j)
    {z : (n → ℝ) × Matrix.SymmFrobenius n}
    (hz : z ∈ rltFeasible G g H h)
    (hz_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) z) :
    z = ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) := by
  let x₀ : n → ℝ := (1 / 2 : ℝ) • (v₁ + v₂)
  let X₀ : Matrix.SymmFrobenius n := symmCross v₁ v₂
  have hz₀ : (x₀, X₀) ∈ rltFeasible G g H h := symmCross_mem_rltFeasible hv₁.1 hv₂.1
  have hz₀_min : IsMinOn (rltObj Q c) (rltFeasible G g H h) (x₀, X₀) :=
    (isMinOn_symmCross_rltFeasible_iff hv₁ hv₂).mpr ⟨u, w, R, S, hd, hu_zero, hS_zero⟩
  obtain ⟨hu_nn, hS_nn, hc, hQ⟩ := isRLTDualFeasible_iff.mp hd
  obtain ⟨hGz₀, _, _, hQz₀⟩ := mem_rltFeasible_iff.mp hz₀
  have hu_cs_z₀ : u ⬝ᵥ (g - Gᵀ *ᵥ x₀) = 0 := by
    refine (dotProduct_eq_zero_iff_of_nonneg hu_nn (fun i ↦ sub_nonneg.mpr (hGz₀ i))).mpr
      fun i hi ↦ hu_zero i ?_
    rintro ⟨hi₁, hi₂⟩
    simp only [x₀, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hi₁, hi₂] at hi; linarith
  have hS_cs_z₀ : (∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g x₀ X₀ i j) = 0 := by
    refine (double_sum_mul_eq_zero_iff_of_nonneg hS_nn hQz₀).mpr fun i j hij ↦ hS_zero i j ?_
    rw [← cross_slack_pos_iff hv₁.1 hv₂.1 i j]
    change 0 < rltQuadMat G g ((1 / 2 : ℝ) • (v₁ + v₂)) (symmCross v₁ v₂) i j at hij
    rw [rltQuadMat_symmCross] at hij
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
      smul_eq_mul] at hij; linarith
  have hz₀_gap := rltObj_sub_rltDualObj_eq hz₀ hc hQ
  rw [hu_cs_z₀, hS_cs_z₀] at hz₀_gap
  have hle_zz₀ : rltObj Q c z ≤ rltObj Q c (x₀, X₀) := hz_min hz₀
  have hle_z₀z : rltObj Q c (x₀, X₀) ≤ rltObj Q c z := hz₀_min hz
  have hobj_eq : rltObj Q c z = rltDualObj g h u w S := by linarith
  obtain ⟨hGz, hHz, hHXz, hQz⟩ := mem_rltFeasible_iff.mp hz
  have hz_gap := rltObj_sub_rltDualObj_eq (x := z.1) (X := z.2) hz hc hQ
  rw [hobj_eq, sub_self] at hz_gap
  have hu_nn_z : 0 ≤ u ⬝ᵥ (g - Gᵀ *ᵥ z.1) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu_nn i) (sub_nonneg.mpr (hGz i))
  have hS_nn_z : 0 ≤ ∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g z.1 z.2 i j :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hS_nn i j) (hQz i j)
  have hu_cs_z : u ⬝ᵥ (g - Gᵀ *ᵥ z.1) = 0 := by linarith
  have hS_cs_z : (∑ i : m, ∑ j : m, S.toMatrix i j * rltQuadMat G g z.1 z.2 i j) = 0 := by linarith
  let d : n → ℝ := z.1 - x₀
  let D : Matrix.SymmFrobenius n := z.2 - X₀
  have hd_I₀ : ∀ i, (Gᵀ *ᵥ v₁) i = g i ∧ (Gᵀ *ᵥ v₂) i = g i → (Gᵀ *ᵥ d) i = 0 := by
    rintro i ⟨hi₁, hi₂⟩
    have hri : ¬ 0 < (g - Gᵀ *ᵥ z.1) i := fun hpos ↦
      (hu_pos i ⟨hi₁, hi₂⟩).ne'
        ((dotProduct_eq_zero_iff_of_nonneg hu_nn
          (fun k ↦ sub_nonneg.mpr (hGz k))).mp hu_cs_z i hpos)
    have hle : g i - (Gᵀ *ᵥ z.1) i ≤ 0 := not_lt.mp hri
    have hzi : (Gᵀ *ᵥ z.1) i = g i := by linarith [hGz i]
    have hx₀i : (Gᵀ *ᵥ x₀) i = g i := by
      simp only [x₀, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, hi₁, hi₂]; ring
    rw [Matrix.mulVec_sub, Pi.sub_apply, hzi, hx₀i, sub_self]
  have hd_H : Hᵀ *ᵥ d = 0 := by
    obtain ⟨_, hHz₀, _, _⟩ := mem_rltFeasible_iff.mp hz₀
    rw [Matrix.mulVec_sub, hHz, hHz₀, sub_self]
  have hD_H : Hᵀ * D.toMatrix = Matrix.vecMulVec h d := by
    obtain ⟨_, _, hHXz₀, _⟩ := mem_rltFeasible_iff.mp hz₀
    rw [map_sub, Matrix.mul_sub, hHXz, hHXz₀]
    ext k b; simp [d, Matrix.sub_apply, Matrix.vecMulVec_apply, mul_sub]
  have hq_zero_of_S_pos : ∀ i j, 0 < S.toMatrix i j → rltQuadLin G g d D i j = 0 := by
    intro i j hSpos
    have hqz : rltQuadMat G g z.1 z.2 i j = 0 := by
      by_contra hne_q
      exact hSpos.ne' ((double_sum_mul_eq_zero_iff_of_nonneg hS_nn hQz).mp hS_cs_z i j
        (lt_of_le_of_ne (hQz i j) (Ne.symm hne_q)))
    have hqz₀ : rltQuadMat G g x₀ X₀ i j = 0 := by
      by_contra hne_q
      exact hSpos.ne' ((double_sum_mul_eq_zero_iff_of_nonneg hS_nn hQz₀).mp hS_cs_z₀ i j
        (lt_of_le_of_ne (hQz₀ i j) (Ne.symm hne_q)))
    have hshift : rltQuadMat G g (x₀ + (1 : ℝ) • d) (X₀ + (1 : ℝ) • D) =
        rltQuadMat G g z.1 z.2 := by simp [d, D]
    have hlin := rltQuadMat_add_smul G g x₀ d X₀ D 1
    rw [hshift] at hlin
    have hij := congrFun (congrFun hlin i) j
    simp only [Matrix.add_apply, one_smul, hqz, hqz₀] at hij; linarith
  have hq_act₁ : ∀ i ∈ activeIneq G g v₁, ∀ j ∈ activeIneq G g v₁,
      rltQuadLin G g d D i j = 0 := by
    intro i hi j hj
    have hi₁ := mem_activeIneq_iff.mp hi; have hj₁ := mem_activeIneq_iff.mp hj
    rcases lt_or_eq_of_le ((mem_qpFeasible_iff.mp hv₂.1).1 i) with hi₂ | hi₂ <;>
      rcases lt_or_eq_of_le ((mem_qpFeasible_iff.mp hv₂.1).1 j) with hj₂ | hj₂
    · exact hq_zero_of_S_pos i j (hS₁₁_pos i j ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩)
    · refine hq_zero_of_S_pos i j ?_
      rw [S.toMatrix_apply_comm i j]; exact hS₀₁_pos j i ⟨hj₁, hj₂⟩ ⟨hi₁, hi₂⟩
    · exact hq_zero_of_S_pos i j (hS₀₁_pos i j ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩)
    · have hdi := hd_I₀ i ⟨hi₁, hi₂⟩
      have hdj := hd_I₀ j ⟨hj₁, hj₂⟩
      have hq := hq_zero_of_S_pos i j (hS₀₀_pos i j ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩)
      rw [rltQuadLin_apply, hdi, hdj] at hq ⊢; exact hq
  have hq_act₂ : ∀ i ∈ activeIneq G g v₂, ∀ j ∈ activeIneq G g v₂,
      rltQuadLin G g d D i j = 0 := by
    intro i hi j hj
    have hi₂ := mem_activeIneq_iff.mp hi; have hj₂ := mem_activeIneq_iff.mp hj
    rcases lt_or_eq_of_le ((mem_qpFeasible_iff.mp hv₁.1).1 i) with hi₁ | hi₁ <;>
      rcases lt_or_eq_of_le ((mem_qpFeasible_iff.mp hv₁.1).1 j) with hj₁ | hj₁
    · exact hq_zero_of_S_pos i j (hS₂₂_pos i j ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩)
    · refine hq_zero_of_S_pos i j ?_
      rw [S.toMatrix_apply_comm i j]; exact hS₀₂_pos j i ⟨hj₁, hj₂⟩ ⟨hi₁, hi₂⟩
    · exact hq_zero_of_S_pos i j (hS₀₂_pos i j ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩)
    · exact hq_zero_of_S_pos i j (hS₀₀_pos i j ⟨hi₁, hi₂⟩ ⟨hj₁, hj₂⟩)
  have hD₁ : D = 2 • symmCross v₁ d :=
    eq_two_nsmul_symmCross_of_active_quad hv₁ hd_H hD_H hq_act₁
  have hD₂ : D = 2 • symmCross v₂ d :=
    eq_two_nsmul_symmCross_of_active_quad hv₂ hd_H hD_H hq_act₂
  have hcross_diff : symmCross (v₁ - v₂) d = 0 := by
    ext a b
    have heq : (2 • symmCross v₁ d).toMatrix a b = (2 • symmCross v₂ d).toMatrix a b := by
      rw [← hD₁, ← hD₂]
    simp only [two_nsmul, map_add, Matrix.add_apply, toMatrix_symmCross_apply, Pi.sub_apply,
      map_zero, Matrix.zero_apply] at heq ⊢; linarith
  have hd_zero : d = 0 := eq_zero_of_symmCross_eq_zero (sub_ne_zero.mpr hne) hcross_diff
  have hD_zero : D = 0 := by rw [hD₁, hd_zero, symmCross_zero_right, smul_zero]
  exact Prod.ext (sub_eq_zero.mp hd_zero) (sub_eq_zero.mp hD_zero)

end General

/-! ### 4-block partitioned midpoint cross-vertex optimality and uniqueness -/

section BlockPartition

private lemma cross_block_S_zero {n m₀ m₁ m₂ m₃ : Type*} [Fintype n]
    {G₀ : Matrix n m₀ ℝ} {G₁ : Matrix n m₁ ℝ} {G₂ : Matrix n m₂ ℝ} {G₃ : Matrix n m₃ ℝ}
    {g₀ : m₀ → ℝ} {g₁ : m₁ → ℝ} {g₂ : m₂ → ℝ} {g₃ : m₃ → ℝ}
    {v₁ v₂ : n → ℝ}
    (hG₀₁ : G₀ᵀ *ᵥ v₁ = g₀) (hG₀₂ : G₀ᵀ *ᵥ v₂ = g₀)
    (hG₁₁ : G₁ᵀ *ᵥ v₁ = g₁) (hG₂₂ : G₂ᵀ *ᵥ v₂ = g₂)
    {S₀₀ : Matrix.SymmFrobenius m₀}
    {S₀₁ : Matrix m₀ m₁ ℝ} {S₀₂ : Matrix m₀ m₂ ℝ} {S₀₃ : Matrix m₀ m₃ ℝ}
    {S₁₁ : Matrix.SymmFrobenius m₁} {S₂₂ : Matrix.SymmFrobenius m₂}
    {S : Matrix.SymmFrobenius ((m₀ ⊕ m₁) ⊕ (m₂ ⊕ m₃))}
    (hS_eq : S.toMatrix = Matrix.fromBlocks
      (Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ S₁₁.toMatrix)
      (Matrix.fromBlocks S₀₂ S₀₃ 0 0)
      (Matrix.fromBlocks S₀₂ᵀ 0 S₀₃ᵀ 0)
      (Matrix.fromBlocks S₂₂.toMatrix 0 0 0)) :
    ∀ idx₁ idx₂ : (m₀ ⊕ m₁) ⊕ (m₂ ⊕ m₃),
      ((((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₁) idx₁ <
          Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx₁ ∧
        ((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₂) idx₂ <
          Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx₂) ∨
      (((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₂) idx₁ <
          Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx₁ ∧
        ((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₁) idx₂ <
          Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx₂)) →
        S.toMatrix idx₁ idx₂ = 0 := by
  rintro ((i | i) | (i | i)) ((j | j) | (j | j)) hij
  · exact hij.elim (fun ⟨h1, _⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₀₁ i)))
      (fun ⟨h2, _⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₀₂ i)))
  · exact hij.elim (fun ⟨h1, _⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₀₁ i)))
      (fun ⟨h2, _⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₀₂ i)))
  · exact hij.elim (fun ⟨h1, _⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₀₁ i)))
      (fun ⟨h2, _⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₀₂ i)))
  · exact hij.elim (fun ⟨h1, _⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₀₁ i)))
      (fun ⟨h2, _⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₀₂ i)))
  · exact hij.elim (fun ⟨_, h2⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₀₂ j)))
      (fun ⟨_, h1⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₀₁ j)))
  · exact hij.elim (fun ⟨h1, _⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₁₁ i)))
      (fun ⟨_, h1⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₁₁ j)))
  · rw [hS_eq]; rfl
  · rw [hS_eq]; rfl
  · exact hij.elim (fun ⟨_, h2⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₀₂ j)))
      (fun ⟨_, h1⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₀₁ j)))
  · rw [hS_eq]; rfl
  · exact hij.elim (fun ⟨_, h2⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₂₂ j)))
      (fun ⟨h2, _⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₂₂ i)))
  · rw [hS_eq]; rfl
  · exact hij.elim (fun ⟨_, h2⟩ ↦ False.elim ((ne_of_lt h2) (congrFun hG₀₂ j)))
      (fun ⟨_, h1⟩ ↦ False.elim ((ne_of_lt h1) (congrFun hG₀₁ j)))
  · rw [hS_eq]; rfl
  · rw [hS_eq]; rfl
  · rw [hS_eq]; rfl

variable {n m₀ m₁ m₂ m₃ p : Type*}
  [Fintype n] [Fintype m₀] [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype p]

/-- 4-block partitioned optimality characterization for a midpoint cross lift
`((1/2) • (v₁ + v₂), symmCross v₁ v₂)` with
`G = Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃)` and
`g = Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)` where block `0` is active at both `v₁, v₂`,
block `1` is active at `v₁` and strictly inactive at `v₂`, block `2` is strictly inactive at `v₁`
and active at `v₂`, and block `3` is strictly inactive at both `v₁, v₂`. -/
theorem isMinOn_symmCross_block_iff
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G₀ : Matrix n m₀ ℝ} {G₁ : Matrix n m₁ ℝ} {G₂ : Matrix n m₂ ℝ} {G₃ : Matrix n m₃ ℝ}
    {g₀ : m₀ → ℝ} {g₁ : m₁ → ℝ} {g₂ : m₂ → ℝ} {g₃ : m₃ → ℝ}
    {H : Matrix n p ℝ} {h : p → ℝ} {v₁ v₂ : n → ℝ}
    (hv₁ : v₁ ∈ Set.extremePoints ℝ
      (qpFeasible (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
        (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h))
    (hv₂ : v₂ ∈ Set.extremePoints ℝ
      (qpFeasible (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
        (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h))
    (hG₀₁ : G₀ᵀ *ᵥ v₁ = g₀) (hG₀₂ : G₀ᵀ *ᵥ v₂ = g₀)
    (hG₁₁ : G₁ᵀ *ᵥ v₁ = g₁) (hG₁₂ : ∀ i : m₁, (G₁ᵀ *ᵥ v₂) i < g₁ i)
    (hG₂₁ : ∀ i : m₂, (G₂ᵀ *ᵥ v₁) i < g₂ i) (hG₂₂ : G₂ᵀ *ᵥ v₂ = g₂)
    (hG₃₁ : ∀ i : m₃, (G₃ᵀ *ᵥ v₁) i < g₃ i) (hG₃₂ : ∀ i : m₃, (G₃ᵀ *ᵥ v₂) i < g₃ i) :
    IsMinOn (rltObj Q c)
        (rltFeasible (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
          (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h)
        ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) ↔
      ∃ (u₀ : m₀ → ℝ) (w : p → ℝ) (R : Matrix p n ℝ)
        (S₀₀ : Matrix.SymmFrobenius m₀)
        (S₀₁ : Matrix m₀ m₁ ℝ) (S₀₂ : Matrix m₀ m₂ ℝ) (S₀₃ : Matrix m₀ m₃ ℝ)
        (S₁₁ : Matrix.SymmFrobenius m₁) (S₂₂ : Matrix.SymmFrobenius m₂)
        (S : Matrix.SymmFrobenius ((m₀ ⊕ m₁) ⊕ (m₂ ⊕ m₃))),
        S.toMatrix = Matrix.fromBlocks
          (Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ S₁₁.toMatrix)
          (Matrix.fromBlocks S₀₂ S₀₃ 0 0)
          (Matrix.fromBlocks S₀₂ᵀ 0 S₀₃ᵀ 0)
          (Matrix.fromBlocks S₂₂.toMatrix 0 0 0) ∧
          IsRLTDualFeasible Q c
            (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
            (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h
            (Sum.elim (Sum.elim u₀ 0) (Sum.elim 0 0)) w R S := by
  rw [isMinOn_symmCross_rltFeasible_iff hv₁ hv₂]
  constructor
  · rintro ⟨u, w, R, S, hd, hu_zero, hS_zero⟩
    let u₀ : m₀ → ℝ := fun i ↦ u (Sum.inl (Sum.inl i))
    let S₀₀ : Matrix.SymmFrobenius m₀ :=
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j ↦ S.toMatrix (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)))
        (by ext i j; simp [S.toMatrix_apply_comm])
    let S₀₁ : Matrix m₀ m₁ ℝ :=
      Matrix.of fun i j ↦ S.toMatrix (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j))
    let S₀₂ : Matrix m₀ m₂ ℝ :=
      Matrix.of fun i j ↦ S.toMatrix (Sum.inl (Sum.inl i)) (Sum.inr (Sum.inl j))
    let S₀₃ : Matrix m₀ m₃ ℝ :=
      Matrix.of fun i j ↦ S.toMatrix (Sum.inl (Sum.inl i)) (Sum.inr (Sum.inr j))
    let S₁₁ : Matrix.SymmFrobenius m₁ :=
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j ↦ S.toMatrix (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)))
        (by ext i j; simp [S.toMatrix_apply_comm])
    let S₂₂ : Matrix.SymmFrobenius m₂ :=
      Matrix.SymmFrobenius.ofIsSymm
        (Matrix.of fun i j ↦ S.toMatrix (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)))
        (by ext i j; simp [S.toMatrix_apply_comm])
    have hu_eq : u = Sum.elim (Sum.elim u₀ 0) (Sum.elim 0 0) := by
      ext ((i | i) | (i | i))
      · rfl
      · exact hu_zero (Sum.inl (Sum.inr i)) fun ⟨_, h2⟩ ↦ (ne_of_lt (hG₁₂ i)) h2
      · exact hu_zero (Sum.inr (Sum.inl i)) fun ⟨h1, _⟩ ↦ (ne_of_lt (hG₂₁ i)) h1
      · exact hu_zero (Sum.inr (Sum.inr i)) fun ⟨h1, _⟩ ↦ (ne_of_lt (hG₃₁ i)) h1
    have hS_eq : S.toMatrix = Matrix.fromBlocks
        (Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ S₁₁.toMatrix)
        (Matrix.fromBlocks S₀₂ S₀₃ 0 0)
        (Matrix.fromBlocks S₀₂ᵀ 0 S₀₃ᵀ 0)
        (Matrix.fromBlocks S₂₂.toMatrix 0 0 0) := by
      ext ((i | i) | (i | i)) ((j | j) | (j | j))
      · rfl
      · rfl
      · rfl
      · rfl
      · simp [S₀₁, S.toMatrix_apply_comm (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j))]
      · rfl
      · simpa using
          hS_zero (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inl j)) (Or.inr ⟨hG₁₂ i, hG₂₁ j⟩)
      · simpa using
          hS_zero (Sum.inl (Sum.inr i)) (Sum.inr (Sum.inr j)) (Or.inr ⟨hG₁₂ i, hG₃₁ j⟩)
      · simp [S₀₂, S.toMatrix_apply_comm (Sum.inr (Sum.inl i)) (Sum.inl (Sum.inl j))]
      · simpa using
          hS_zero (Sum.inr (Sum.inl i)) (Sum.inl (Sum.inr j)) (Or.inl ⟨hG₂₁ i, hG₁₂ j⟩)
      · rfl
      · simpa using
          hS_zero (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) (Or.inl ⟨hG₂₁ i, hG₃₂ j⟩)
      · simp [S₀₃, S.toMatrix_apply_comm (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inl j))]
      · simpa using
          hS_zero (Sum.inr (Sum.inr i)) (Sum.inl (Sum.inr j)) (Or.inl ⟨hG₃₁ i, hG₁₂ j⟩)
      · simpa using
          hS_zero (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) (Or.inr ⟨hG₃₂ i, hG₂₁ j⟩)
      · simpa using
          hS_zero (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) (Or.inl ⟨hG₃₁ i, hG₃₂ j⟩)
    exact ⟨u₀, w, R, S₀₀, S₀₁, S₀₂, S₀₃, S₁₁, S₂₂, S, hS_eq, hu_eq ▸ hd⟩
  · rintro ⟨u₀, w, R, S₀₀, S₀₁, S₀₂, S₀₃, S₁₁, S₂₂, S, hS_eq, hd⟩
    refine ⟨Sum.elim (Sum.elim u₀ 0) (Sum.elim 0 0), w, R, S, hd, ?_,
      cross_block_S_zero hG₀₁ hG₀₂ hG₁₁ hG₂₂ hS_eq⟩
    rintro ((i | i) | (i | i)) hi
    · exact False.elim (hi ⟨congrFun hG₀₁ i, congrFun hG₀₂ i⟩)
    · rfl
    · rfl
    · rfl

/-- 4-block partitioned uniqueness of the optimal midpoint cross lift
`((1/2) • (v₁ + v₂), symmCross v₁ v₂)` when `v₁ ≠ v₂`, `u₀ > 0`, and each of
`S₀₀, S₀₁, S₀₂, S₁₁, S₂₂` is entrywise strictly positive (while `S₀₃` need only be nonnegative). -/
theorem eq_symmCross_block_of_isMinOn_of_pos
    {Q : Matrix.SymmFrobenius n} {c : n → ℝ}
    {G₀ : Matrix n m₀ ℝ} {G₁ : Matrix n m₁ ℝ} {G₂ : Matrix n m₂ ℝ} {G₃ : Matrix n m₃ ℝ}
    {g₀ : m₀ → ℝ} {g₁ : m₁ → ℝ} {g₂ : m₂ → ℝ} {g₃ : m₃ → ℝ}
    {H : Matrix n p ℝ} {h : p → ℝ} {v₁ v₂ : n → ℝ}
    (hv₁ : v₁ ∈ Set.extremePoints ℝ
      (qpFeasible (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
        (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h))
    (hv₂ : v₂ ∈ Set.extremePoints ℝ
      (qpFeasible (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
        (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h))
    (hne : v₁ ≠ v₂)
    (hG₀₁ : G₀ᵀ *ᵥ v₁ = g₀) (hG₀₂ : G₀ᵀ *ᵥ v₂ = g₀)
    (hG₁₁ : G₁ᵀ *ᵥ v₁ = g₁) (hG₁₂ : ∀ i : m₁, (G₁ᵀ *ᵥ v₂) i < g₁ i)
    (hG₂₁ : ∀ i : m₂, (G₂ᵀ *ᵥ v₁) i < g₂ i) (hG₂₂ : G₂ᵀ *ᵥ v₂ = g₂)
    (hG₃₁ : ∀ i : m₃, (G₃ᵀ *ᵥ v₁) i < g₃ i) (hG₃₂ : ∀ i : m₃, (G₃ᵀ *ᵥ v₂) i < g₃ i)
    {u₀ : m₀ → ℝ} {w : p → ℝ} {R : Matrix p n ℝ}
    {S₀₀ : Matrix.SymmFrobenius m₀}
    {S₀₁ : Matrix m₀ m₁ ℝ} {S₀₂ : Matrix m₀ m₂ ℝ} {S₀₃ : Matrix m₀ m₃ ℝ}
    {S₁₁ : Matrix.SymmFrobenius m₁} {S₂₂ : Matrix.SymmFrobenius m₂}
    {S : Matrix.SymmFrobenius ((m₀ ⊕ m₁) ⊕ (m₂ ⊕ m₃))}
    (hS_eq : S.toMatrix = Matrix.fromBlocks
      (Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ S₁₁.toMatrix)
      (Matrix.fromBlocks S₀₂ S₀₃ 0 0)
      (Matrix.fromBlocks S₀₂ᵀ 0 S₀₃ᵀ 0)
      (Matrix.fromBlocks S₂₂.toMatrix 0 0 0))
    (hd : IsRLTDualFeasible Q c
      (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
      (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h
      (Sum.elim (Sum.elim u₀ 0) (Sum.elim 0 0)) w R S)
    (hu₀_pos : ∀ i : m₀, 0 < u₀ i)
    (hS₀₀_pos : ∀ i j : m₀, 0 < S₀₀.toMatrix i j)
    (hS₀₁_pos : ∀ i : m₀, ∀ j : m₁, 0 < S₀₁ i j)
    (hS₀₂_pos : ∀ i : m₀, ∀ j : m₂, 0 < S₀₂ i j)
    (hS₁₁_pos : ∀ i j : m₁, 0 < S₁₁.toMatrix i j)
    (hS₂₂_pos : ∀ i j : m₂, 0 < S₂₂.toMatrix i j)
    {z : (n → ℝ) × Matrix.SymmFrobenius n}
    (hz : z ∈ rltFeasible (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
      (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h)
    (hz_min : IsMinOn (rltObj Q c)
      (rltFeasible (Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))
        (Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)) H h) z) :
    z = ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) := by
  have hnot₀ : ∀ idx : (m₀ ⊕ m₁) ⊕ (m₂ ⊕ m₃),
      (((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₁) idx =
        Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx ∧
      ((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₂) idx =
        Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx) →
      ∃ i : m₀, idx = Sum.inl (Sum.inl i) := by
    rintro ((i | i) | (i | i)) ⟨h1, h2⟩
    · exact ⟨i, rfl⟩
    · exact False.elim ((ne_of_lt (hG₁₂ i)) h2)
    · exact False.elim ((ne_of_lt (hG₂₁ i)) h1)
    · exact False.elim ((ne_of_lt (hG₃₁ i)) h1)
  have hnot₁ : ∀ idx : (m₀ ⊕ m₁) ⊕ (m₂ ⊕ m₃),
      (((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₁) idx =
        Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx ∧
      ((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₂) idx <
        Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx) →
      ∃ i : m₁, idx = Sum.inl (Sum.inr i) := by
    rintro ((i | i) | (i | i)) ⟨h1, h2⟩
    · exact False.elim ((ne_of_lt h2) (congrFun hG₀₂ i))
    · exact ⟨i, rfl⟩
    · exact False.elim ((ne_of_lt (hG₂₁ i)) h1)
    · exact False.elim ((ne_of_lt (hG₃₁ i)) h1)
  have hnot₂ : ∀ idx : (m₀ ⊕ m₁) ⊕ (m₂ ⊕ m₃),
      (((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₁) idx <
        Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx ∧
      ((Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃))ᵀ *ᵥ v₂) idx =
        Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃) idx) →
      ∃ i : m₂, idx = Sum.inr (Sum.inl i) := by
    rintro ((i | i) | (i | i)) ⟨h1, h2⟩
    · exact False.elim ((ne_of_lt h1) (congrFun hG₀₁ i))
    · exact False.elim ((ne_of_lt h1) (congrFun hG₁₁ i))
    · exact ⟨i, rfl⟩
    · exact False.elim ((ne_of_lt (hG₃₂ i)) h2)
  refine eq_symmCross_of_isMinOn_of_pos hv₁ hv₂ hne hd ?_
    (cross_block_S_zero hG₀₁ hG₀₂ hG₁₁ hG₂₂ hS_eq) ?_ ?_ ?_ ?_ ?_ ?_ hz hz_min
  · rintro ((i | i) | (i | i)) hi
    · exact False.elim (hi ⟨congrFun hG₀₁ i, congrFun hG₀₂ i⟩)
    · rfl
    · rfl
    · rfl
  · intro idx hidx; obtain ⟨i, rfl⟩ := hnot₀ idx hidx; exact hu₀_pos i
  · intro idx₁ idx₂ h₁ h₂
    obtain ⟨i, rfl⟩ := hnot₀ idx₁ h₁; obtain ⟨j, rfl⟩ := hnot₀ idx₂ h₂
    rw [hS_eq]; exact hS₀₀_pos i j
  · intro idx₁ idx₂ h₁ h₂
    obtain ⟨i, rfl⟩ := hnot₀ idx₁ h₁; obtain ⟨j, rfl⟩ := hnot₁ idx₂ h₂
    rw [hS_eq]; exact hS₀₁_pos i j
  · intro idx₁ idx₂ h₁ h₂
    obtain ⟨i, rfl⟩ := hnot₀ idx₁ h₁; obtain ⟨j, rfl⟩ := hnot₂ idx₂ h₂
    rw [hS_eq]; exact hS₀₂_pos i j
  · intro idx₁ idx₂ h₁ h₂
    obtain ⟨i, rfl⟩ := hnot₁ idx₁ h₁; obtain ⟨j, rfl⟩ := hnot₁ idx₂ h₂
    rw [hS_eq]; exact hS₁₁_pos i j
  · intro idx₁ idx₂ h₁ h₂
    obtain ⟨i, rfl⟩ := hnot₂ idx₁ h₁; obtain ⟨j, rfl⟩ := hnot₂ idx₂ h₂
    rw [hS_eq]; exact hS₂₂_pos i j

end BlockPartition

/-! ### Nonnegativity sharpness counterexample on `[0, 1]^2` -/

section Counterexample

/-- Counterexample on the unit square `[0, 1]^2 ⊆ Fin 2 → ℝ` with all four constraint blocks
`m₀ = m₁ = m₂ = m₃ = Unit` nonempty and distinct vertices `v₁ = ![0, 0]` and `v₂ = ![1, 0]`:
there exist `u = [u₀; 0; 0; 0] ≥ 0` with `u₀ > 0` and a symmetric 4-block matrix `S` having the
required zero pattern and strictly positive blocks `S₀₀, S₀₁, S₀₂, S₁₁, S₂₂ > 0` while
`S₀₃ < 0` (`S ∉ N^4`), such that when `Q` and `c` are defined by the dual linear equations, the
midpoint cross lift `((1/2) • (v₁ + v₂), symmCross v₁ v₂)` fails to minimize `rltObj Q c` on
`rltFeasible`. -/
theorem exists_counterexample_type2vertices_not_nonneg_fin2 :
    ∃ (G₀ G₁ G₂ G₃ : Matrix (Fin 2) Unit ℝ)
      (g₀ g₁ g₂ g₃ : Unit → ℝ)
      (H : Matrix (Fin 2) Empty ℝ) (h : Empty → ℝ)
      (v₁ v₂ : Fin 2 → ℝ)
      (u₀ : Unit → ℝ) (w : Empty → ℝ) (R : Matrix Empty (Fin 2) ℝ)
      (S₀₀ : Matrix.SymmFrobenius Unit)
      (S₀₁ S₀₂ S₀₃ : Matrix Unit Unit ℝ)
      (S₁₁ S₂₂ : Matrix.SymmFrobenius Unit)
      (S : Matrix.SymmFrobenius ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)))
      (Q : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ),
      let G := Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃)
      let g := Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)
      let u := Sum.elim (Sum.elim u₀ (0 : Unit → ℝ)) (Sum.elim (0 : Unit → ℝ) (0 : Unit → ℝ))
      qpFeasible G g H h = Set.Icc ![0, 0] ![1, 1] ∧
        v₁ = ![0, 0] ∧ v₂ = ![1, 0] ∧
        v₁ ∈ Set.extremePoints ℝ (qpFeasible G g H h) ∧
        v₂ ∈ Set.extremePoints ℝ (qpFeasible G g H h) ∧
        v₁ ≠ v₂ ∧
        G₀ᵀ *ᵥ v₁ = g₀ ∧ G₀ᵀ *ᵥ v₂ = g₀ ∧
        G₁ᵀ *ᵥ v₁ = g₁ ∧ (∀ i, (G₁ᵀ *ᵥ v₂) i < g₁ i) ∧
        (∀ i, (G₂ᵀ *ᵥ v₁) i < g₂ i) ∧ G₂ᵀ *ᵥ v₂ = g₂ ∧
        (∀ i, (G₃ᵀ *ᵥ v₁) i < g₃ i) ∧ (∀ i, (G₃ᵀ *ᵥ v₂) i < g₃ i) ∧
        S.toMatrix = Matrix.fromBlocks
          (Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ S₁₁.toMatrix)
          (Matrix.fromBlocks S₀₂ S₀₃ 0 0)
          (Matrix.fromBlocks S₀₂ᵀ 0 S₀₃ᵀ 0)
          (Matrix.fromBlocks S₂₂.toMatrix 0 0 0) ∧
        (∀ i, 0 < u₀ i) ∧
        (∀ i j, 0 < S₀₀.toMatrix i j) ∧
        (∀ i j, 0 < S₀₁ i j) ∧
        (∀ i j, 0 < S₀₂ i j) ∧
        (∀ i j, 0 < S₁₁.toMatrix i j) ∧
        (∀ i j, 0 < S₂₂.toMatrix i j) ∧
        (∀ i j, S₀₃ i j < 0) ∧
        -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g) = c ∧
        Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ = Q.toMatrix ∧
        ¬ IsMinOn (rltObj Q c) (rltFeasible G g H h)
          ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) := by
  let G₀ : Matrix (Fin 2) Unit ℝ := Matrix.of fun a _ ↦ ![0, -1] a
  let G₁ : Matrix (Fin 2) Unit ℝ := Matrix.of fun a _ ↦ ![-1, 0] a
  let G₂ : Matrix (Fin 2) Unit ℝ := Matrix.of fun a _ ↦ ![1, 0] a
  let G₃ : Matrix (Fin 2) Unit ℝ := Matrix.of fun a _ ↦ ![0, 1] a
  let g₀ : Unit → ℝ := fun _ ↦ 0
  let g₁ : Unit → ℝ := fun _ ↦ 0
  let g₂ : Unit → ℝ := fun _ ↦ 1
  let g₃ : Unit → ℝ := fun _ ↦ 1
  let H : Matrix (Fin 2) Empty ℝ := 0
  let h : Empty → ℝ := 0
  let v₁ : Fin 2 → ℝ := ![0, 0]
  let v₂ : Fin 2 → ℝ := ![1, 0]
  let u₀ : Unit → ℝ := fun _ ↦ 1
  let w : Empty → ℝ := 0
  let R : Matrix Empty (Fin 2) ℝ := 0
  let S₀₀ : Matrix.SymmFrobenius Unit :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ ↦ (1 : ℝ)) (by ext _ _; rfl)
  let S₀₁ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 1
  let S₀₂ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 1
  let S₀₃ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ -10
  let S₁₁ : Matrix.SymmFrobenius Unit :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ ↦ (1 : ℝ)) (by ext _ _; rfl)
  let S₂₂ : Matrix.SymmFrobenius Unit :=
    Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ ↦ (1 : ℝ)) (by ext _ _; rfl)
  let Smat : Matrix ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ℝ :=
    Matrix.fromBlocks
      (Matrix.fromBlocks S₀₀.toMatrix S₀₁ S₀₁ᵀ S₁₁.toMatrix)
      (Matrix.fromBlocks S₀₂ S₀₃ 0 0)
      (Matrix.fromBlocks S₀₂ᵀ 0 S₀₃ᵀ 0)
      (Matrix.fromBlocks S₂₂.toMatrix 0 0 0)
  have hSmat_symm : Smat.IsSymm := by
    ext ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;> rfl
  let S : Matrix.SymmFrobenius ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) :=
    Matrix.SymmFrobenius.ofIsSymm Smat hSmat_symm
  let G := Matrix.fromCols (Matrix.fromCols G₀ G₁) (Matrix.fromCols G₂ G₃)
  let g := Sum.elim (Sum.elim g₀ g₁) (Sum.elim g₂ g₃)
  let u := Sum.elim (Sum.elim u₀ (0 : Unit → ℝ)) (Sum.elim (0 : Unit → ℝ) (0 : Unit → ℝ))
  have hQmat_symm : (Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ).IsSymm := by
    have hGSG : (G * S.toMatrix * Gᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        S.transpose_toMatrix, Matrix.mul_assoc]
    have hRH0 : Rᵀ * Hᵀ + H * R = 0 := by ext a b; simp [R, H]
    rw [hRH0, zero_add]; exact hGSG
  let Q : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.ofIsSymm (Rᵀ * Hᵀ + H * R + G * S.toMatrix * Gᵀ) hQmat_symm
  let c : Fin 2 → ℝ := -G *ᵥ u + H *ᵥ w - Rᵀ *ᵥ h - G *ᵥ (S.toMatrix *ᵥ g)
  have hqp_eq : qpFeasible G g H h = Set.Icc ![0, 0] ![1, 1] := by
    ext x; rw [mem_qpFeasible_iff, Set.mem_Icc]
    have hH_true : Hᵀ *ᵥ x = h := by ext k; exact k.elim
    simp only [hH_true, and_true, Pi.le_def, Sum.forall, Unique.forall_iff, Fin.forall_fin_two,
      G, g, G₀, G₁, G₂, G₃, g₀, g₁, g₂, g₃, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
  have hv₁_mem : v₁ ∈ qpFeasible G g H h := by
    rw [hqp_eq, Set.mem_Icc]
    exact ⟨le_rfl, fun i ↦ by fin_cases i <;> norm_num [v₁]⟩
  have hv₂_mem : v₂ ∈ qpFeasible G g H h := by
    rw [hqp_eq, Set.mem_Icc]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [v₂], fun i ↦ by fin_cases i <;> norm_num [v₂]⟩
  have hv₁_ext : v₁ ∈ Set.extremePoints ℝ (qpFeasible G g H h) := by
    rw [mem_extremePoints_qpFeasible_iff]
    refine ⟨hv₁_mem, fun d hd _ ↦ ?_⟩
    have hd1 := hd (Sum.inl (Sum.inl ()))
      (by simp [G, G₀, g, g₀, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have hd0 := hd (Sum.inl (Sum.inr ()))
      (by simp [G, G₁, g, g₁, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    simp only [G, G₀, G₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd0 hd1
    ext i; fin_cases i <;> simp <;> linarith
  have hv₂_ext : v₂ ∈ Set.extremePoints ℝ (qpFeasible G g H h) := by
    rw [mem_extremePoints_qpFeasible_iff]
    refine ⟨hv₂_mem, fun d hd _ ↦ ?_⟩
    have hd1 := hd (Sum.inl (Sum.inl ()))
      (by simp [G, G₀, g, g₀, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    have hd0 := hd (Sum.inr (Sum.inl ()))
      (by simp [G, G₂, g, g₂, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    simp only [G, G₀, G₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd0 hd1
    ext i; fin_cases i <;> simp <;> linarith
  have hv_ne : v₁ ≠ v₂ := fun heq ↦ by have h0 := congrFun heq 0; norm_num [v₁, v₂] at h0
  refine ⟨G₀, G₁, G₂, G₃, g₀, g₁, g₂, g₃, H, h, v₁, v₂, u₀, w, R, S₀₀, S₀₁, S₀₂, S₀₃,
    S₁₁, S₂₂, S, Q, c, hqp_eq, rfl, rfl, hv₁_ext, hv₂_ext, hv_ne, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · ext ⟨⟩; simp [G₀, g₀, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext ⟨⟩; simp [G₀, g₀, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext ⟨⟩; simp [G₁, g₁, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro ⟨⟩; norm_num [G₁, g₁, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro ⟨⟩; norm_num [G₂, g₂, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext ⟨⟩; simp [G₂, g₂, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro ⟨⟩; norm_num [G₃, g₃, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro ⟨⟩; norm_num [G₃, g₃, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro ⟨⟩; norm_num [u₀]
  · intro ⟨⟩ ⟨⟩; change (0 : ℝ) < 1; norm_num
  · intro ⟨⟩ ⟨⟩; simp [S₀₁]
  · intro ⟨⟩ ⟨⟩; simp [S₀₂]
  · intro ⟨⟩ ⟨⟩; change (0 : ℝ) < 1; norm_num
  · intro ⟨⟩ ⟨⟩; change (0 : ℝ) < 1; norm_num
  · intro ⟨⟩ ⟨⟩; norm_num [S₀₃]
  · intro hmin
    let y : Fin 2 → ℝ := ![0, (1 / 2 : ℝ)]
    have hy_qp : y ∈ qpFeasible G g H h := by
      rw [hqp_eq, Set.mem_Icc]
      exact ⟨fun i ↦ by fin_cases i <;> norm_num [y], fun i ↦ by fin_cases i <;> norm_num [y]⟩
    have hy_rlt := symmOuter_mem_rltFeasible hy_qp
    have hz₀_rlt := symmCross_mem_rltFeasible hv₁_mem hv₂_mem
    have hgap_z₀ := rltObj_sub_rltDualObj_eq (Q := Q) (c := c) hz₀_rlt (u := u) (w := w)
      (R := R) (S := S) rfl rfl
    have hgap_y := rltObj_sub_rltDualObj_eq (Q := Q) (c := c) hy_rlt (u := u) (w := w)
      (R := R) (S := S) rfl rfl
    rw [rltQuadMat_symmCross] at hgap_z₀; rw [rltQuadMat_symmOuter] at hgap_y
    have hGx_v₁ : Gᵀ *ᵥ v₁ = Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))
        (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)) := by
      ext ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;>
        simp [G, G₀, G₁, G₂, G₃, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hGx_v₂ : Gᵀ *ᵥ v₂ = Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ -1))
        (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)) := by
      ext ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;>
        simp [G, G₀, G₁, G₂, G₃, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hGx_mid : Gᵀ *ᵥ ((1 / 2 : ℝ) • (v₁ + v₂)) = (1 / 2 : ℝ) • (Gᵀ *ᵥ v₁ + Gᵀ *ᵥ v₂) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_add]
    have hGx_y : Gᵀ *ᵥ y = Sum.elim (Sum.elim (fun _ ↦ -(1 / 2 : ℝ)) (fun _ ↦ 0))
        (Sum.elim (fun _ ↦ 0) (fun _ ↦ (1 / 2 : ℝ))) := by
      ext ((⟨⟩ | ⟨⟩) | (⟨⟩ | ⟨⟩)) <;>
        simp [G, G₀, G₁, G₂, G₃, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hS₀₀_val : S₀₀.toMatrix () () = 1 := rfl
    have hS₁₁_val : S₁₁.toMatrix () () = 1 := rfl
    have hS₂₂_val : S₂₂.toMatrix () () = 1 := rfl
    have hval_z₀ : u ⬝ᵥ (g - Gᵀ *ᵥ ((1 / 2 : ℝ) • (v₁ + v₂))) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, S.toMatrix i j *
          ((1 / 2 : ℝ) • (Matrix.vecMulVec (g - Gᵀ *ᵥ v₁) (g - Gᵀ *ᵥ v₂) +
            Matrix.vecMulVec (g - Gᵀ *ᵥ v₂) (g - Gᵀ *ᵥ v₁))) i j = 0 := by
      rw [hGx_mid, hGx_v₁, hGx_v₂]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, dotProduct]
      norm_num [g, g₀, g₁, g₂, g₃, u, u₀, S, Smat, S₀₁, S₀₂, S₀₃, hS₀₀_val, hS₁₁_val, hS₂₂_val,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.vecMulVec_apply]
    have hval_y : u ⬝ᵥ (g - Gᵀ *ᵥ y) +
        (1 / 2 : ℝ) * ∑ i, ∑ j, S.toMatrix i j *
          Matrix.vecMulVec (g - Gᵀ *ᵥ y) (g - Gᵀ *ᵥ y) i j = -(7 / 8 : ℝ) := by
      rw [hGx_y]
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, dotProduct]
      norm_num [g, g₀, g₁, g₂, g₃, u, u₀, S, Smat, S₀₁, S₀₂, S₀₃, hS₀₀_val, hS₁₁_val, hS₂₂_val,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.vecMulVec_apply]
    rw [hval_z₀] at hgap_z₀; rw [hval_y] at hgap_y
    have hle : rltObj Q c ((1 / 2 : ℝ) • (v₁ + v₂), symmCross v₁ v₂) ≤
        rltObj Q c (y, symmOuter y) := hmin hy_rlt
    linarith

end Counterexample

end Papers.arxiv_2303_15073
