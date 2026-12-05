module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, "An efficient
   two-grid fourth-order compact difference scheme with variable-step BDF2 method for the
   semilinear parabolic equation", arXiv:2310.09599, https://arxiv.org/abs/2310.09599, DOI:
   https://doi.org/10.1051/m2an/2024008. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09599.GridNorms

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Spectral Equivalences, Summation by Parts, and Inverse Inequalities (`arXiv:2310.09599`)

Formalization of Lemma `lem:cpmpact1`, Lemma `lemp:cpmpact1`, summation-by-parts and DOC-kernel
positivity of `-\Lambda_\kappa` for Dirichlet and periodic compact Laplacians, repaired discrete
inverse inequalities (`lem:inverse`), and boundary / aspect-ratio counterexamples for Zhang and Fu
(`arXiv:2310.09599`, DOI `10.1051/m2an/2024008`).
-/

public section

namespace Papers.arxiv_2310_09599

open scoped BigOperators

/-! ### 6. Spectral Equivalences, Summation by Parts, and Inverse Inequalities -/

section SpectralAndInverse

variable {Nx Ny : ℕ}

private abbrev sX (u : GridFun Nx Ny) (k : Fin Nx) (j : Fin (Ny + 1)) : ℝ :=
  u (k.succ, j) + u (k.castSucc, j)
private abbrev dX (u : GridFun Nx Ny) (k : Fin Nx) (j : Fin (Ny + 1)) : ℝ :=
  u (k.succ, j) - u (k.castSucc, j)
private abbrev sY (u : GridFun Nx Ny) (i : Fin (Nx + 1)) (l : Fin Ny) : ℝ :=
  u (i, l.succ) + u (i, l.castSucc)
private abbrev dY (u : GridFun Nx Ny) (i : Fin (Nx + 1)) (l : Fin Ny) : ℝ :=
  u (i, l.succ) - u (i, l.castSucc)
private abbrev sXp {Mx My : ℕ} (u : GridFun (Mx + 1) (My + 1)) (i : Fin (Mx + 1))
    (j : Fin (My + 1)) : ℝ := u ((i + 1).succ, j.succ) + u (i.succ, j.succ)
private abbrev dXp {Mx My : ℕ} (u : GridFun (Mx + 1) (My + 1)) (i : Fin (Mx + 1))
    (j : Fin (My + 1)) : ℝ := u ((i + 1).succ, j.succ) - u (i.succ, j.succ)
private abbrev sYp {Mx My : ℕ} (u : GridFun (Mx + 1) (My + 1)) (i : Fin (Mx + 1))
    (j : Fin (My + 1)) : ℝ := u (i.succ, (j + 1).succ) + u (i.succ, j.succ)
private abbrev dYp {Mx My : ℕ} (u : GridFun (Mx + 1) (My + 1)) (i : Fin (Mx + 1))
    (j : Fin (My + 1)) : ℝ := u (i.succ, (j + 1).succ) - u (i.succ, j.succ)

private lemma sum2_sq_nonneg {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    0 ≤ ∑ a, ∑ b, f a b * f a b :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private noncomputable def compact1D (N : ℕ) (u : Fin (N + 1) → ℝ) (i : Fin (N - 1)) : ℝ :=
  (u ⟨i.1, by omega⟩ + 10 * u (iIdx i) + u ⟨i.1 + 2, by omega⟩) / 12

private lemma sum_fin_succ_zero_last {N : ℕ} (f : Fin N → ℝ) {v : Fin (N + 1) → ℝ}
    (hvN : v (Fin.last N) = 0) :
    ∑ k : Fin N, f k * v k.succ = ∑ i : Fin (N - 1), f ⟨i.1, by omega⟩ * v (iIdx i) := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Fin.sum_univ_castSucc, show (Fin.last M).succ = Fin.last (M + 1) by ext; simp,
      hvN, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma sum_fin_castSucc_zero_first {N : ℕ} (f : Fin N → ℝ) {v : Fin (N + 1) → ℝ}
    (hv0 : v 0 = 0) :
    ∑ k : Fin N, f k * v k.castSucc = ∑ i : Fin (N - 1), f ⟨i.1 + 1, by omega⟩ * v (iIdx i) := by
  cases N with
  | zero => simp
  | succ M =>
    rw [Fin.sum_univ_succ, show (0 : Fin (M + 1)).castSucc = 0 by ext; simp,
      hv0, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

private lemma sum_fin_pm_inner {N : ℕ} (s : ℝ) (u v : Fin (N + 1) → ℝ)
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 0) :
    ∑ k : Fin N, (u k.succ + s * u k.castSucc) * (v k.succ + s * v k.castSucc) =
      ∑ i : Fin (N - 1), ((1 + s ^ 2) * u (iIdx i) +
        s * (u ⟨i.1, by omega⟩ + u ⟨i.1 + 2, by omega⟩)) * v (iIdx i) := by
  have hsp : ∑ k : Fin N, (u k.succ + s * u k.castSucc) * (v k.succ + s * v k.castSucc) =
      ∑ k : Fin N, (u k.succ + s * u k.castSucc) * v k.succ +
      ∑ k : Fin N, (s * (u k.succ + s * u k.castSucc)) * v k.castSucc := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsp, sum_fin_succ_zero_last _ hvN, sum_fin_castSucc_zero_first _ hv0,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have h1 : (⟨i.1, by omega⟩ : Fin N).succ = iIdx i := Fin.ext (by simp)
    have h2 : (⟨i.1, by omega⟩ : Fin N).castSucc = ⟨i.1, by omega⟩ := Fin.ext (by simp)
    have h3 : (⟨i.1 + 1, by omega⟩ : Fin N).succ = ⟨i.1 + 2, by omega⟩ := Fin.ext (by simp)
    have h4 : (⟨i.1 + 1, by omega⟩ : Fin N).castSucc = iIdx i := Fin.ext (by simp)
    rw [h1, h2, h3, h4]; ring

private lemma compact1D_inner_eq_lower {N : ℕ} (u v : Fin (N + 1) → ℝ)
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 0) :
    ∑ i : Fin (N - 1), compact1D N u i * v (iIdx i) =
      (2 / 3) * ∑ i : Fin (N - 1), u (iIdx i) * v (iIdx i) +
      (1 / 12) * ∑ k : Fin N, (u k.succ + u k.castSucc) * (v k.succ + v k.castSucc) := by
  have h := sum_fin_pm_inner 1 u v hv0 hvN; simp only [one_mul, one_pow] at h
  rw [h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [compact1D]; ring

private lemma neg_diff2_1D_inner_eq {N : ℕ} (u v : Fin (N + 1) → ℝ)
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 0) :
    -∑ i : Fin (N - 1),
        (u ⟨i.1 + 2, by omega⟩ - 2 * u (iIdx i) + u ⟨i.1, by omega⟩) * v (iIdx i) =
      ∑ k : Fin N, (u k.succ - u k.castSucc) * (v k.succ - v k.castSucc) := by
  have h := sum_fin_pm_inner (-1) u v hv0 hvN
  simp only [neg_one_mul, neg_one_sq, ← sub_eq_add_neg] at h
  rw [h, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_compactX_dir {u v : GridFun Nx Ny} (hv : IsZeroBoundary v) :
    ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1), compactX u (iIdx i, iIdx j) * v (iIdx i, iIdx j) =
      (2 / 3) * ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1), u (iIdx i, iIdx j) * v (iIdx i, iIdx j) +
      (1 / 12) * ∑ k : Fin Nx, ∑ j : Fin (Ny - 1), sX u k (iIdx j) * sX v k (iIdx j) := by
  rw [Finset.sum_comm]
  have hx1 : ∀ j : Fin (Ny - 1),
      ∑ i : Fin (Nx - 1), compactX u (iIdx i, iIdx j) * v (iIdx i, iIdx j) =
      (2 / 3) * ∑ i : Fin (Nx - 1), u (iIdx i, iIdx j) * v (iIdx i, iIdx j) +
      (1 / 12) * ∑ k : Fin Nx, sX u k (iIdx j) * sX v k (iIdx j) := fun j ↦ by
    rw [← compact1D_inner_eq_lower (fun i ↦ u (i, iIdx j)) (fun i ↦ v (i, iIdx j))
      (isZeroBoundary_apply_zero_left hv _) (isZeroBoundary_apply_last_left hv _)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [compactX_apply_interior _ (by dsimp; omega) (by dsimp; omega)]
      simp [compact1D]
  simp_rw [hx1, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_comm

private lemma sum_compactY_col {u v : GridFun Nx Ny} (hv : IsZeroBoundary v) (i : Fin (Nx - 1)) :
    ∑ j : Fin (Ny - 1), compactY u (iIdx i, iIdx j) * v (iIdx i, iIdx j) =
      (2 / 3) * ∑ j : Fin (Ny - 1), u (iIdx i, iIdx j) * v (iIdx i, iIdx j) +
      (1 / 12) * ∑ l : Fin Ny, sY u (iIdx i) l * sY v (iIdx i) l := by
  rw [← compact1D_inner_eq_lower (fun j ↦ u (iIdx i, j)) (fun j ↦ v (iIdx i, j))
    (isZeroBoundary_apply_zero_right hv _) (isZeroBoundary_apply_last_right hv _)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [compactY_apply_interior _ _ (by dsimp; omega) (by dsimp; omega)]
    simp [compact1D]

private lemma sum_compactY_dir {u v : GridFun Nx Ny} (hv : IsZeroBoundary v) :
    ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1), compactY u (iIdx i, iIdx j) * v (iIdx i, iIdx j) =
      (2 / 3) * ∑ j : Fin (Ny - 1), ∑ i : Fin (Nx - 1), u (iIdx i, iIdx j) * v (iIdx i, iIdx j) +
      (1 / 12) * ∑ l : Fin Ny, ∑ i : Fin (Nx - 1), sY u (iIdx i) l * sY v (iIdx i) l := by
  simp_rw [sum_compactY_col hv, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_comm

private lemma innerH_compactOp_eq_sum4 (hx hy : ℝ) (u : GridFun Nx Ny) {v : GridFun Nx Ny}
    (hv : IsZeroBoundary v) :
    innerH hx hy (compactOp u) v = hx * hy * (
      (4 / 9) * ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1), u (iIdx i, iIdx j) * v (iIdx i, iIdx j) +
      (1 / 18) * ∑ i : Fin (Nx - 1), ∑ l : Fin Ny, sY u (iIdx i) l * sY v (iIdx i) l +
      (1 / 18) * ∑ k : Fin Nx, ∑ j : Fin (Ny - 1), sX u k (iIdx j) * sX v k (iIdx j) +
      (1 / 144) * ∑ k : Fin Nx, ∑ l : Fin Ny,
        (sX u k l.succ + sX u k l.castSucc) * (sX v k l.succ + sX v k l.castSucc)) := by
  rw [innerH_def, Fintype.sum_prod_type]; congr 1
  change ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1),
    compactOp u (iIdx i, iIdx j) * v (iIdx i, iIdx j) = _
  simp_rw [compactOp_apply]; rw [sum_compactX_dir hv]
  have hy2 : ∀ k : Fin Nx,
      ∑ j : Fin (Ny - 1), sX (compactY u) k (iIdx j) * sX v k (iIdx j) =
      (2 / 3) * ∑ j : Fin (Ny - 1), sX u k (iIdx j) * sX v k (iIdx j) +
      (1 / 12) * ∑ l : Fin Ny,
        (sX u k l.succ + sX u k l.castSucc) * (sX v k l.succ + sX v k l.castSucc) := fun k ↦ by
    rw [← compact1D_inner_eq_lower (fun j ↦ sX u k j) (fun j ↦ sX v k j)
      (by dsimp [sX]; simp [isZeroBoundary_apply_zero_right hv])
      (by dsimp [sX]; simp [isZeroBoundary_apply_last_right hv])]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [sX, compact1D]
      rw [compactY_apply_interior _ _ (by dsimp; omega) (by dsimp; omega),
        compactY_apply_interior _ _ (by dsimp; omega) (by dsimp; omega)]
      have hsub : (⟨(iIdx j).1 - 1, by omega⟩ : Fin (Ny + 1)) = ⟨j.1, by omega⟩ :=
        Fin.ext (by simp)
      have hadd : (⟨(iIdx j).1 + 1, by simp only [iIdx_val]; omega⟩ : Fin (Ny + 1)) =
          ⟨j.1 + 2, by omega⟩ := Fin.ext (by simp)
      rw [hsub, hadd]; ring
  simp_rw [sum_compactY_col hv, hy2, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem innerH_compactOp_symm (hx hy : ℝ) {w q : GridFun Nx Ny}
    (hw : IsZeroBoundary w) (hq : IsZeroBoundary q) :
    innerH hx hy (compactOp w) q = innerH hx hy w (compactOp q) := by
  rw [innerH_compactOp_eq_sum4 hx hy w hq, innerH_symm, innerH_compactOp_eq_sum4 hx hy q hw]
  congr 1; simp only [mul_comm (w _) (q _), mul_comm (sY w _ _) (sY q _ _),
    mul_comm (sX w _ _) (sX q _ _), mul_comm (sX w _ _ + sX w _ _) (sX q _ _ + sX q _ _)]

theorem innerH_compactOp_self_ge {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) : (4 / 9) * innerH hx hy w w ≤ innerH hx hy (compactOp w) w := by
  rw [innerH_compactOp_eq_sum4 hx hy w hw, innerH_def, Fintype.sum_prod_type]
  change (4 / 9) * (hx * hy * ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1),
    w (iIdx i, iIdx j) * w (iIdx i, iIdx j)) ≤ _
  nlinarith [mul_nonneg hhx hhy,
    sum2_sq_nonneg fun (i : Fin (Nx - 1)) (l : Fin Ny) ↦ sY w (iIdx i) l,
    sum2_sq_nonneg fun (k : Fin Nx) (j : Fin (Ny - 1)) ↦ sX w k (iIdx j),
    sum2_sq_nonneg fun (k : Fin Nx) (l : Fin Ny) ↦ sX w k l.succ + sX w k l.castSucc]

theorem innerH_compactOp_self_nonneg {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) : 0 ≤ innerH hx hy (compactOp w) w :=
  le_trans (mul_nonneg (by norm_num) (innerH_self_nonneg hhx hhy w))
    (innerH_compactOp_self_ge hhx hhy hw)

theorem innerH_compactOp_self_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) : innerH hx hy (compactOp w) w ≤ innerH hx hy w w := by
  have h1 := innerH_le_normH_mul_normH hhx hhy (compactOp w) w
  have h2 := (normH_compactOp_le_normTrapez hhx hhy w).trans_eq
    (normTrapez_eq_normH_of_isZeroBoundary hx hy hw)
  rw [← normH_sq hhx hhy w, sq]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (normH_nonneg hx hy w))

theorem normA_nonneg (hx hy : ℝ) (w : GridFun Nx Ny) : 0 ≤ normA hx hy w := by
  rw [normA_def]; exact Real.sqrt_nonneg _
theorem normA_sq {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) : normA hx hy w ^ 2 = innerH hx hy (compactOp w) w :=
  normA_def hx hy w ▸ Real.sq_sqrt (innerH_compactOp_self_nonneg hhx hhy hw)
@[simp] theorem normA_zero (hx hy : ℝ) : normA hx hy (0 : GridFun Nx Ny) = 0 := by simp [normA_def]
theorem normA_smul (hx hy r : ℝ) (w : GridFun Nx Ny) :
    normA hx hy (r • w) = |r| * normA hx hy w := by
  rw [normA_def, normA_def, compactOp_smul, innerH_smul_left, innerH_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
private lemma normA_quad_aux {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w q : GridFun Nx Ny}
    (hw : IsZeroBoundary w) (hq : IsZeroBoundary q) :
    |innerH hx hy (compactOp w) q| ≤ normA hx hy w * normA hx hy q ∧
      normA hx hy (w + q) ≤ normA hx hy w + normA hx hy q := by
  simp only [normA_def]
  refine bilin_quad (P := IsZeroBoundary) (B := fun x y ↦ innerH hx hy (compactOp x) y)
    (fun _ hx' ↦ innerH_compactOp_self_nonneg hhx hhy hx')
    (fun t ↦ isZeroBoundary_add (isZeroBoundary_smul t hw) hq) hw hq fun t ↦ ?_
  rw [compactOp_add, compactOp_smul, innerH_add_left, innerH_add_right, innerH_add_right,
    innerH_smul_left, innerH_smul_right, innerH_smul_left, innerH_smul_right,
    innerH_compactOp_symm hx hy hq hw, innerH_symm hx hy q (compactOp w)]; ring
theorem innerH_compactOp_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w q : GridFun Nx Ny}
    (hw : IsZeroBoundary w) (hq : IsZeroBoundary q) :
    |innerH hx hy (compactOp w) q| ≤ normA hx hy w * normA hx hy q :=
  (normA_quad_aux hhx hhy hw hq).1
theorem normA_add_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w q : GridFun Nx Ny}
    (hw : IsZeroBoundary w) (hq : IsZeroBoundary q) :
    normA hx hy (w + q) ≤ normA hx hy w + normA hx hy q := (normA_quad_aux hhx hhy hw hq).2
theorem innerH_compactOp_sub_self {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {a b : GridFun Nx Ny}
    (ha : IsZeroBoundary a) (hb : IsZeroBoundary b) :
    2 * innerH hx hy (compactOp (a - b)) a =
      normA hx hy a ^ 2 - normA hx hy b ^ 2 + normA hx hy (a - b) ^ 2 := by
  rw [normA_sq hhx hhy ha, normA_sq hhx hhy hb, normA_sq hhx hhy (isZeroBoundary_sub ha hb)]
  simp only [compactOp_sub, innerH_sub_left, innerH_sub_right]
  rw [innerH_compactOp_symm hx hy hb ha, innerH_symm hx hy b (compactOp a)]; ring

/-- Lemma `lem:cpmpact1`: `(1 / 3) * \|w\|_\kappa^2 \le \|w\|_{\mathcal{A},\kappa}^2 \le`
`\|w\|_\kappa^2` for all `w \in \mathcal{V}^0_\kappa`. -/
theorem compact_norm_equiv {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) :
    (1 / 3) * normH hx hy w ^ 2 ≤ normA hx hy w ^ 2 ∧ normA hx hy w ^ 2 ≤ normH hx hy w ^ 2 := by
  rw [normH_sq hhx hhy w, normA_sq hhx hhy hw]
  exact ⟨by linarith [innerH_compactOp_self_ge hhx hhy hw, innerH_self_nonneg hhx hhy w],
    innerH_compactOp_self_le hhx hhy hw⟩
theorem normH_le_sqrt_three_mul_normA {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    {w : GridFun Nx Ny} (hw : IsZeroBoundary w) : normH hx hy w ≤ Real.sqrt 3 * normA hx hy w := by
  have h1 := (compact_norm_equiv hhx hhy hw).1
  rw [← Real.sqrt_sq (normH_nonneg hx hy w), ← Real.sqrt_sq (normA_nonneg hx hy w),
    ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_le_sqrt (by linarith)
theorem normA_le_normH {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) : normA hx hy w ≤ normH hx hy w := by
  rw [← Real.sqrt_sq (normA_nonneg hx hy w), ← Real.sqrt_sq (normH_nonneg hx hy w)]
  exact Real.sqrt_le_sqrt (compact_norm_equiv hhx hhy hw).2

private lemma wrapPred_succ_eq (M : ℕ) (k : Fin (M + 1)) :
    wrapPred (M + 1) k.succ = (k - 1).succ := by
  cases M with
  | zero => rw [Fin.eq_zero k]; ext; simp [wrapPred_def]
  | succ m =>
    by_cases hk0 : k.1 = 0
    · obtain rfl : k = 0 := Fin.ext hk0
      rw [show (0 : Fin (m + 2)).succ = ⟨1, by omega⟩ from rfl, wrapPred_one (by omega)]
      ext; simp
    · rw [wrapPred_interior (by simp; omega)]; ext; have hk := k.isLt
      have h1val : ((1 : Fin (m + 2)) : ℕ) = 1 := Fin.val_one _
      simp only [Fin.val_succ, Fin.val_sub, h1val]
      rw [show m + 2 - 1 + k.1 = (k.1 - 1) + (m + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega

private lemma wrapSucc_succ_eq (M : ℕ) (k : Fin (M + 1)) :
    wrapSucc (M + 1) k.succ = (k + 1).succ := by
  cases M with
  | zero => rw [Fin.eq_zero k]; ext; simp [wrapSucc_def]
  | succ m =>
    by_cases hkN : k.1 = m + 1
    · obtain rfl : k = Fin.last (m + 1) := Fin.ext hkN
      ext; simp [wrapSucc_def]
    · have hk := k.isLt
      have h1val : ((1 : Fin (m + 2)) : ℕ) = 1 := Fin.val_one _
      rw [wrapSucc_interior (by simp) (by simp; omega)]
      ext; simp only [Fin.val_succ, Fin.val_add, h1val]; rw [Nat.mod_eq_of_lt (by omega)]

private lemma sum_fin_pm_inner_per {M : ℕ} (s : ℝ) (a b : Fin (M + 1) → ℝ) :
    ∑ k : Fin (M + 1), (a (k + 1) + s * a k) * (b (k + 1) + s * b k) =
      ∑ k : Fin (M + 1), ((1 + s ^ 2) * a k + s * (a (k - 1) + a (k + 1))) * b k := by
  have h1 : ∑ k : Fin (M + 1), (a (k + 1) + s * a k) * b (k + 1) =
      ∑ k : Fin (M + 1), (a k + s * a (k - 1)) * b k := by
    simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
      Equiv.sum_comp (Equiv.addRight (1 : Fin (M + 1))) (fun k ↦ (a k + s * a (k - 1)) * b k)
  have hsp : ∑ k : Fin (M + 1), (a (k + 1) + s * a k) * (b (k + 1) + s * b k) =
      ∑ k : Fin (M + 1), (a (k + 1) + s * a k) * b (k + 1) +
      ∑ k : Fin (M + 1), (s * (a (k + 1) + s * a k)) * b k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsp, h1, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma compact1DPer_inner_eq_lower {M : ℕ} (a b : Fin (M + 1) → ℝ) :
    ∑ k : Fin (M + 1), ((a (k - 1) + 10 * a k + a (k + 1)) / 12) * b k =
      (2 / 3) * ∑ k : Fin (M + 1), a k * b k +
      (1 / 12) * ∑ k : Fin (M + 1), (a (k + 1) + a k) * (b (k + 1) + b k) := by
  have h := sum_fin_pm_inner_per 1 a b; simp only [one_mul, one_pow] at h
  rw [h, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma neg_diff2_1DPer_inner_eq {M : ℕ} (a b : Fin (M + 1) → ℝ) :
    -∑ k : Fin (M + 1), (a (k + 1) - 2 * a k + a (k - 1)) * b k =
      ∑ k : Fin (M + 1), (a (k + 1) - a k) * (b (k + 1) - b k) := by
  have h := sum_fin_pm_inner_per (-1) a b
  simp only [neg_one_mul, neg_one_sq, ← sub_eq_add_neg] at h
  rw [h, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma compact1DPer_sq_sum_le {M : ℕ} (a : Fin (M + 1) → ℝ) :
    ∑ k : Fin (M + 1), ((a (k - 1) + 10 * a k + a (k + 1)) / 12) ^ 2 ≤
      ∑ k : Fin (M + 1), a k ^ 2 := by
  have hm1 : ∑ k : Fin (M + 1), a (k - 1) ^ 2 = ∑ k : Fin (M + 1), a k ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin (M + 1))) (fun k ↦ a k ^ 2)
  have hp1 : ∑ k : Fin (M + 1), a (k + 1) ^ 2 = ∑ k : Fin (M + 1), a k ^ 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (M + 1))) (fun k ↦ a k ^ 2)
  calc _ ≤ ∑ k : Fin (M + 1), ((1 / 12) * a (k - 1) ^ 2 + (10 / 12) * a k ^ 2 +
          (1 / 12) * a (k + 1) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ by
          nlinarith [sq_nonneg (a (k - 1) - a k), sq_nonneg (a k - a (k + 1)),
            sq_nonneg (a (k - 1) - a (k + 1))]
    _ = ∑ k : Fin (M + 1), a k ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hm1, hp1]; ring

private lemma sum_compactXPer {Mx My : ℕ} (u v : GridFun (Mx + 1) (My + 1)) :
    ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), compactXPer u (i.succ, j.succ) * v (i.succ, j.succ) =
      (2 / 3) * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), u (i.succ, j.succ) * v (i.succ, j.succ) +
      (1 / 12) * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), sXp u i j * sXp v i j := by
  rw [Finset.sum_comm]
  have hx1 : ∀ j : Fin (My + 1),
      ∑ i : Fin (Mx + 1), compactXPer u (i.succ, j.succ) * v (i.succ, j.succ) =
      (2 / 3) * ∑ i : Fin (Mx + 1), u (i.succ, j.succ) * v (i.succ, j.succ) +
      (1 / 12) * ∑ i : Fin (Mx + 1), sXp u i j * sXp v i j := fun j ↦ by
    rw [← compact1DPer_inner_eq_lower (fun i ↦ u (i.succ, j.succ)) (fun i ↦ v (i.succ, j.succ))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [compactXPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq]
  simp_rw [hx1, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_comm

private lemma sum_compactYPer_col {Mx My : ℕ} (u v : GridFun (Mx + 1) (My + 1)) (i : Fin (Mx + 1)) :
    ∑ j : Fin (My + 1), compactYPer u (i.succ, j.succ) * v (i.succ, j.succ) =
      (2 / 3) * ∑ j : Fin (My + 1), u (i.succ, j.succ) * v (i.succ, j.succ) +
      (1 / 12) * ∑ j : Fin (My + 1), sYp u i j * sYp v i j := by
  rw [← compact1DPer_inner_eq_lower (fun j ↦ u (i.succ, j.succ)) (fun j ↦ v (i.succ, j.succ))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [compactYPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq]

private lemma sum_compactYPer {Mx My : ℕ} (u v : GridFun (Mx + 1) (My + 1)) :
    ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), compactYPer u (i.succ, j.succ) * v (i.succ, j.succ) =
      (2 / 3) * ∑ j : Fin (My + 1), ∑ i : Fin (Mx + 1), u (i.succ, j.succ) * v (i.succ, j.succ) +
      (1 / 12) * ∑ j : Fin (My + 1), ∑ i : Fin (Mx + 1), sYp u i j * sYp v i j := by
  simp_rw [sum_compactYPer_col, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1 <;> [congr 1; congr 1] <;> exact Finset.sum_comm

private lemma innerPer_compactOpPer_eq_sum4 {Mx My : ℕ} (hx hy : ℝ)
    (u v : GridFun (Mx + 1) (My + 1)) :
    innerPer hx hy (compactOpPer u) v = hx * hy * (
      (4 / 9) * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), u (i.succ, j.succ) * v (i.succ, j.succ) +
      (1 / 18) * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), sYp u i j * sYp v i j +
      (1 / 18) * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), sXp u i j * sXp v i j +
      (1 / 144) * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1),
        (sXp u i (j + 1) + sXp u i j) * (sXp v i (j + 1) + sXp v i j)) := by
  rw [innerPer_def, Fintype.sum_prod_type]; congr 1
  change ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1),
    compactOpPer u (i.succ, j.succ) * v (i.succ, j.succ) = _
  simp_rw [compactOpPer_apply]; rw [sum_compactXPer]
  have hy2 : ∀ i : Fin (Mx + 1),
      ∑ j : Fin (My + 1), sXp (compactYPer u) i j * sXp v i j =
      (2 / 3) * ∑ j : Fin (My + 1), sXp u i j * sXp v i j +
      (1 / 12) * ∑ j : Fin (My + 1),
        (sXp u i (j + 1) + sXp u i j) * (sXp v i (j + 1) + sXp v i j) := fun i ↦ by
    rw [← compact1DPer_inner_eq_lower (fun j ↦ sXp u i j) (fun j ↦ sXp v i j)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [sXp]
      rw [compactYPer_apply, compactYPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq]
      ring
  simp_rw [sum_compactYPer_col, hy2, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem innerPer_compactOpPer_symm (hx hy : ℝ) (w q : GridFun Nx Ny) :
    innerPer hx hy (compactOpPer w) q = innerPer hx hy w (compactOpPer q) := by
  cases Nx with
  | zero => simp [innerPer_def]
  | succ Mx =>
    cases Ny with
    | zero => simp [innerPer_def]
    | succ My =>
      rw [innerPer_compactOpPer_eq_sum4, innerPer_symm, innerPer_compactOpPer_eq_sum4]
      congr 1; simp only [mul_comm (w _) (q _), mul_comm (sYp w _ _) (sYp q _ _),
        mul_comm (sXp w _ _) (sXp q _ _), mul_comm (sXp w _ _ + sXp w _ _) (sXp q _ _ + sXp q _ _)]

theorem innerPer_compactOpPer_self_ge {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w : GridFun Nx Ny) : (4 / 9) * innerPer hx hy w w ≤ innerPer hx hy (compactOpPer w) w := by
  cases Nx with
  | zero => simp [innerPer_def]
  | succ Mx =>
    cases Ny with
    | zero => simp [innerPer_def]
    | succ My =>
      rw [innerPer_compactOpPer_eq_sum4, innerPer_def, Fintype.sum_prod_type]
      change (4 / 9) * (hx * hy * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1),
        w (i.succ, j.succ) * w (i.succ, j.succ)) ≤ _
      nlinarith [mul_nonneg hhx hhy,
        sum2_sq_nonneg fun (i : Fin (Mx + 1)) (j : Fin (My + 1)) ↦ sYp w i j,
        sum2_sq_nonneg fun (i : Fin (Mx + 1)) (j : Fin (My + 1)) ↦ sXp w i j,
        sum2_sq_nonneg fun (i : Fin (Mx + 1)) (j : Fin (My + 1)) ↦ sXp w i (j + 1) + sXp w i j]

theorem innerPer_compactOpPer_self_nonneg {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w : GridFun Nx Ny) : 0 ≤ innerPer hx hy (compactOpPer w) w :=
  le_trans (mul_nonneg (by norm_num) (innerPer_self_nonneg hhx hhy w))
    (innerPer_compactOpPer_self_ge hhx hhy w)

theorem normPer_compactOpPer_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w : GridFun Nx Ny) : normPer hx hy (compactOpPer w) ≤ normPer hx hy w := by
  cases Nx with
  | zero => simp [normPer_def, innerPer_def]
  | succ Mx =>
    cases Ny with
    | zero => simp [normPer_def, innerPer_def]
    | succ My =>
      rw [normPer_def, normPer_def]; apply Real.sqrt_le_sqrt
      rw [innerPer_def, innerPer_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hhx hhy)
      change ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1),
          compactOpPer w (i.succ, j.succ) * compactOpPer w (i.succ, j.succ) ≤
        ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), w (i.succ, j.succ) * w (i.succ, j.succ)
      calc _ ≤ ∑ j : Fin (My + 1), ∑ i : Fin (Mx + 1), compactYPer w (i.succ, j.succ) ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
            convert compact1DPer_sq_sum_le (fun i ↦ compactYPer w (i.succ, j.succ)) using 2 with i
            rw [compactOpPer_apply, compactXPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq, sq]
        _ ≤ ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1), w (i.succ, j.succ) * w (i.succ, j.succ) := by
            rw [Finset.sum_comm]; refine Finset.sum_le_sum fun i _ ↦ ?_
            convert compact1DPer_sq_sum_le (fun j ↦ w (i.succ, j.succ)) using 2 with j
            · rw [compactYPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq]
            · rw [sq]

theorem innerPer_compactOpPer_self_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w : GridFun Nx Ny) : innerPer hx hy (compactOpPer w) w ≤ innerPer hx hy w w := by
  have h1 := innerPer_le_normPer_mul_normPer hhx hhy (compactOpPer w) w
  rw [← normPer_sq hhx hhy w, sq]
  exact h1.trans (mul_le_mul_of_nonneg_right (normPer_compactOpPer_le hhx hhy w)
    (normPer_nonneg hx hy w))

theorem normAPer_nonneg (hx hy : ℝ) (w : GridFun Nx Ny) :
    0 ≤ normAPer hx hy w := by rw [normAPer_def]; exact Real.sqrt_nonneg _
theorem normAPer_sq {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w : GridFun Nx Ny) :
    normAPer hx hy w ^ 2 = innerPer hx hy (compactOpPer w) w :=
  normAPer_def hx hy w ▸ Real.sq_sqrt (innerPer_compactOpPer_self_nonneg hhx hhy w)
@[simp] theorem normAPer_zero (hx hy : ℝ) :
    normAPer hx hy (0 : GridFun Nx Ny) = 0 := by simp [normAPer_def]
theorem normAPer_smul (hx hy r : ℝ) (w : GridFun Nx Ny) :
    normAPer hx hy (r • w) = |r| * normAPer hx hy w := by
  rw [normAPer_def, normAPer_def, compactOpPer_smul, innerPer_smul_left, innerPer_smul_right,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
private lemma normAPer_quad_aux {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w q : GridFun Nx Ny) :
    |innerPer hx hy (compactOpPer w) q| ≤ normAPer hx hy w * normAPer hx hy q ∧
      normAPer hx hy (w + q) ≤ normAPer hx hy w + normAPer hx hy q := by
  simp only [normAPer_def]
  refine bilin_quad (P := fun _ ↦ True) (B := fun x y ↦ innerPer hx hy (compactOpPer x) y)
    (fun x _ ↦ innerPer_compactOpPer_self_nonneg hhx hhy x) (fun _ ↦ trivial) trivial trivial
    fun t ↦ ?_
  rw [compactOpPer_add, compactOpPer_smul, innerPer_add_left, innerPer_add_right,
    innerPer_add_right, innerPer_smul_left, innerPer_smul_right, innerPer_smul_left,
    innerPer_smul_right, innerPer_compactOpPer_symm hx hy q w,
    innerPer_symm hx hy q (compactOpPer w)]; ring
theorem innerPer_compactOpPer_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w q : GridFun Nx Ny) :
    |innerPer hx hy (compactOpPer w) q| ≤ normAPer hx hy w * normAPer hx hy q :=
  (normAPer_quad_aux hhx hhy w q).1
theorem normAPer_add_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w q : GridFun Nx Ny) :
    normAPer hx hy (w + q) ≤ normAPer hx hy w + normAPer hx hy q :=
  (normAPer_quad_aux hhx hhy w q).2
theorem innerPer_compactOpPer_sub_self {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (a b : GridFun Nx Ny) :
    2 * innerPer hx hy (compactOpPer (a - b)) a =
      normAPer hx hy a ^ 2 - normAPer hx hy b ^ 2 + normAPer hx hy (a - b) ^ 2 := by
  rw [normAPer_sq hhx hhy a, normAPer_sq hhx hhy b, normAPer_sq hhx hhy (a - b)]
  simp only [compactOpPer_sub, innerPer_sub_left, innerPer_sub_right]
  rw [innerPer_compactOpPer_symm hx hy b a, innerPer_symm hx hy b (compactOpPer a)]; ring

/-- Lemma `lemp:cpmpact1`: `(2 / 3) * \|w\|_\kappa \le \|w\|_{\mathcal{A},\kappa} \le \|w\|_\kappa`
in the periodic inner product. -/
theorem compact_norm_equiv_periodic {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w : GridFun Nx Ny) :
    (2 / 3) * normPer hx hy w ≤ normAPer hx hy w ∧ normAPer hx hy w ≤ normPer hx hy w := by
  refine ⟨?_, normAPer_def hx hy w ▸ normPer_def hx hy w ▸
    Real.sqrt_le_sqrt (innerPer_compactOpPer_self_le hhx hhy w)⟩
  have h := innerPer_compactOpPer_self_ge hhx hhy w
  rw [normPer_def, normAPer_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3),
    ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by norm_num at h ⊢; linarith)
theorem normPer_le_three_halves_mul_normAPer {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w : GridFun Nx Ny) : normPer hx hy w ≤ (3 / 2) * normAPer hx hy w := by
  linarith [(compact_norm_equiv_periodic hhx hhy w).1]

/-! #### Summation by Parts and DOC-Kernel Positivity of `-Λ_κ` -/

private lemma psd_kernel_sum_dot {ι : Type*} [Fintype ι] {n : ℕ} {θ : ℕ → ℕ → ℝ}
    (hθ : ∀ a : ℕ → ℝ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k * ∑ m ∈ Finset.Icc 1 k, θ k m * a m)
    (L : ℕ → ι → ℝ) :
    0 ≤ ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p : ι, L m p * L k p := by
  have h : ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p : ι, L m p * L k p =
      ∑ p : ι, ∑ k ∈ Finset.Icc 1 n, L k p * ∑ m ∈ Finset.Icc 1 k, θ k m * L m p := by
    calc _ = ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, ∑ p : ι, θ k m * (L m p * L k p) := by
            simp_rw [Finset.mul_sum]
      _ = ∑ k ∈ Finset.Icc 1 n, ∑ p : ι, ∑ m ∈ Finset.Icc 1 k, θ k m * (L m p * L k p) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : ι, ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * (L m p * L k p) :=
            Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h]; exact Finset.sum_nonneg fun p _ ↦ hθ (fun k ↦ L k p)

private lemma psd_kernel_sum_4 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [Fintype ι₄] {n : ℕ} {θ : ℕ → ℕ → ℝ}
    (hθ : ∀ a : ℕ → ℝ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k * ∑ m ∈ Finset.Icc 1 k, θ k m * a m)
    {c₁ c₂ c₃ c₄ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (L₁ : ℕ → ι₁ → ℝ) (L₂ : ℕ → ι₂ → ℝ) (L₃ : ℕ → ι₃ → ℝ) (L₄ : ℕ → ι₄ → ℝ) {B : ℕ → ℕ → ℝ}
    (hB : ∀ k ∈ Finset.Icc 1 n, ∀ m, -B m k =
      c₁ * (∑ p, L₁ m p * L₁ k p) + c₂ * (∑ p, L₂ m p * L₂ k p) +
      c₃ * (∑ p, L₃ m p * L₃ k p) + c₄ * (∑ p, L₄ m p * L₄ k p)) :
    0 ≤ -∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * B m k := by
  have heq : -∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * B m k =
      c₁ * (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p, L₁ m p * L₁ k p) +
      c₂ * (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p, L₂ m p * L₂ k p) +
      c₃ * (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p, L₃ m p * L₃ k p) +
      c₄ * (∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p, L₄ m p * L₄ k p) := by
    simp_rw [← Finset.sum_neg_distrib, ← mul_neg]
    have hs : ∀ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k, θ k m * (-B m k) =
        c₁ * (∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p, L₁ m p * L₁ k p) +
        c₂ * (∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p, L₂ m p * L₂ k p) +
        c₃ * (∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p, L₃ m p * L₃ k p) +
        c₄ * (∑ m ∈ Finset.Icc 1 k, θ k m * ∑ p, L₄ m p * L₄ k p) := fun k hk ↦ by
      simp_rw [hB k hk, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hs]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [heq]; exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg hc₁ (psd_kernel_sum_dot hθ L₁)) (mul_nonneg hc₂ (psd_kernel_sum_dot hθ L₂)))
    (mul_nonneg hc₃ (psd_kernel_sum_dot hθ L₃))) (mul_nonneg hc₄ (psd_kernel_sum_dot hθ L₄))

private lemma sum_diff2_1D_dir {N : ℕ} (h : ℝ) (u v : Fin (N + 1) → ℝ)
    (hv0 : v 0 = 0) (hvN : v (Fin.last N) = 0) (f : Fin (N - 1) → ℝ)
    (hf : ∀ i : Fin (N - 1), f i =
      (u ⟨i.1 + 2, by omega⟩ - 2 * u (iIdx i) + u ⟨i.1, by omega⟩) / h ^ 2) :
    ∑ i : Fin (N - 1), f i * v (iIdx i) =
      -(1 / h ^ 2) * ∑ k : Fin N, (u k.succ - u k.castSucc) * (v k.succ - v k.castSucc) := by
  rw [← neg_diff2_1D_inner_eq u v hv0 hvN, neg_mul_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hf i]; ring

private lemma sum_diff2_1D_per {M : ℕ} (h : ℝ) (a b : Fin (M + 1) → ℝ) (f : Fin (M + 1) → ℝ)
    (hf : ∀ k : Fin (M + 1), f k = (a (k + 1) - 2 * a k + a (k - 1)) / h ^ 2) :
    ∑ k : Fin (M + 1), f k * b k =
      -(1 / h ^ 2) * ∑ k : Fin (M + 1), (a (k + 1) - a k) * (b (k + 1) - b k) := by
  rw [← neg_diff2_1DPer_inner_eq a b, neg_mul_neg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k]; ring

private lemma neg_innerH_compactLaplacian_eq_sum4 {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (u : GridFun Nx Ny) {v : GridFun Nx Ny} (hv : IsZeroBoundary v) :
    -innerH hx hy (compactLaplacian hx hy u) v =
      (2 * hx / (3 * hy)) * ∑ p : Fin (Nx - 1) × Fin Ny, dY u (iIdx p.1) p.2 * dY v (iIdx p.1) p.2 +
      (hx / (12 * hy)) * ∑ p : Fin Nx × Fin Ny,
        (sX u p.1 p.2.succ - sX u p.1 p.2.castSucc) * (sX v p.1 p.2.succ - sX v p.1 p.2.castSucc) +
      (2 * hy / (3 * hx)) * ∑ p : Fin (Ny - 1) × Fin Nx, dX u p.2 (iIdx p.1) * dX v p.2 (iIdx p.1) +
      (hy / (12 * hx)) * ∑ p : Fin Ny × Fin Nx,
        (sY u p.2.succ p.1 - sY u p.2.castSucc p.1) *
          (sY v p.2.succ p.1 - sY v p.2.castSucc p.1) := by
  have hxne : hx ≠ 0 := hhx.ne'; have hyne : hy ≠ 0 := hhy.ne'
  rw [compactLaplacian_def, innerH_add_left, neg_add, innerH_def, innerH_def]
  simp only [Fintype.sum_prod_type]
  change -(hx * hy * ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1),
      compactX (diff2Y hy u) (iIdx i, iIdx j) * v (iIdx i, iIdx j)) +
    -(hx * hy * ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1),
      compactY (diff2X hx u) (iIdx i, iIdx j) * v (iIdx i, iIdx j)) = _
  rw [sum_compactX_dir hv, sum_compactY_dir hv]
  have hdY1 := fun i : Fin (Nx - 1) ↦
    sum_diff2_1D_dir hy (fun j ↦ u (iIdx i, j)) (fun j ↦ v (iIdx i, j))
      (isZeroBoundary_apply_zero_right hv _) (isZeroBoundary_apply_last_right hv _)
      (fun j ↦ diff2Y hy u (iIdx i, iIdx j))
      (fun j ↦ by rw [diff2Y_apply_interior hy u _ (by dsimp; omega) (by dsimp; omega)]; rfl)
  have hdY2 := fun k : Fin Nx ↦
    sum_diff2_1D_dir hy (fun j ↦ sX u k j) (fun j ↦ sX v k j)
      (by dsimp [sX]; simp [isZeroBoundary_apply_zero_right hv])
      (by dsimp [sX]; simp [isZeroBoundary_apply_last_right hv])
      (fun j ↦ sX (diff2Y hy u) k (iIdx j))
      (fun j ↦ by
        dsimp only [sX]
        rw [diff2Y_apply_interior hy u _ (by dsimp; omega) (by dsimp; omega),
          diff2Y_apply_interior hy u _ (by dsimp; omega) (by dsimp; omega)]
        have hsub : (⟨(iIdx j).1 - 1, by omega⟩ : Fin (Ny + 1)) = ⟨j.1, by omega⟩ :=
          Fin.ext (by simp)
        have hadd : (⟨(iIdx j).1 + 1, by simp only [iIdx_val]; omega⟩ : Fin (Ny + 1)) =
            ⟨j.1 + 2, by omega⟩ := Fin.ext (by simp)
        rw [hsub, hadd]; ring)
  have hdX1 := fun j : Fin (Ny - 1) ↦
    sum_diff2_1D_dir hx (fun i ↦ u (i, iIdx j)) (fun i ↦ v (i, iIdx j))
      (isZeroBoundary_apply_zero_left hv _) (isZeroBoundary_apply_last_left hv _)
      (fun i ↦ diff2X hx u (iIdx i, iIdx j))
      (fun i ↦ by rw [diff2X_apply_interior hx u (by dsimp; omega) (by dsimp; omega)]; rfl)
  have hdX2 := fun l : Fin Ny ↦
    sum_diff2_1D_dir hx (fun i ↦ sY u i l) (fun i ↦ sY v i l)
      (by dsimp [sY]; simp [isZeroBoundary_apply_zero_left hv])
      (by dsimp [sY]; simp [isZeroBoundary_apply_last_left hv])
      (fun i ↦ sY (diff2X hx u) (iIdx i) l)
      (fun i ↦ by
        dsimp only [sY]
        rw [diff2X_apply_interior hx u (by dsimp; omega) (by dsimp; omega),
          diff2X_apply_interior hx u (by dsimp; omega) (by dsimp; omega)]
        have hsub : (⟨(iIdx i).1 - 1, by omega⟩ : Fin (Nx + 1)) = ⟨i.1, by omega⟩ :=
          Fin.ext (by simp)
        have hadd : (⟨(iIdx i).1 + 1, by simp only [iIdx_val]; omega⟩ : Fin (Nx + 1)) =
            ⟨i.1 + 2, by omega⟩ := Fin.ext (by simp)
        rw [hsub, hadd]; ring)
  simp_rw [hdY1, hdY2, hdX1, hdX2, ← Finset.mul_sum]; field_simp [hxne, hyne]; ring

theorem neg_innerH_compactLaplacian_nonneg {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    0 ≤ -innerH hx hy (compactLaplacian hx hy w) w := by
  rw [neg_innerH_compactLaplacian_eq_sum4 hhx hhy w hw]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

theorem neg_kernel_sum_compactLaplacian_nonneg {n : ℕ} {θ : ℕ → ℕ → ℝ}
    (hθ : ∀ a : ℕ → ℝ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k * ∑ m ∈ Finset.Icc 1 k, θ k m * a m)
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) {v : ℕ → GridFun Nx Ny}
    (hv : ∀ m ∈ Finset.Icc 1 n, IsZeroBoundary (v m)) :
    0 ≤ -∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
      θ k m * innerH hx hy (compactLaplacian hx hy (v m)) (v k) :=
  psd_kernel_sum_4 hθ (by positivity) (by positivity) (by positivity) (by positivity)
    (fun m (p : Fin (Nx - 1) × Fin Ny) ↦ dY (v m) (iIdx p.1) p.2)
    (fun m (p : Fin Nx × Fin Ny) ↦ sX (v m) p.1 p.2.succ - sX (v m) p.1 p.2.castSucc)
    (fun m (p : Fin (Ny - 1) × Fin Nx) ↦ dX (v m) p.2 (iIdx p.1))
    (fun m (p : Fin Ny × Fin Nx) ↦ sY (v m) p.2.succ p.1 - sY (v m) p.2.castSucc p.1)
    (fun k hk m ↦ neg_innerH_compactLaplacian_eq_sum4 hhx hhy (v m) (hv k hk))

private lemma neg_innerPer_compactLaplacianPer_eq_sum4 {Mx My : ℕ} {hx hy : ℝ} (hhx : 0 < hx)
    (hhy : 0 < hy) (u v : GridFun (Mx + 1) (My + 1)) :
    -innerPer hx hy (compactLaplacianPer hx hy u) v =
      (2 * hx / (3 * hy)) * ∑ p : Fin (Mx + 1) × Fin (My + 1), dYp u p.1 p.2 * dYp v p.1 p.2 +
      (hx / (12 * hy)) * ∑ p : Fin (Mx + 1) × Fin (My + 1),
        (sXp u p.1 (p.2 + 1) - sXp u p.1 p.2) * (sXp v p.1 (p.2 + 1) - sXp v p.1 p.2) +
      (2 * hy / (3 * hx)) * ∑ p : Fin (My + 1) × Fin (Mx + 1), dXp u p.2 p.1 * dXp v p.2 p.1 +
      (hy / (12 * hx)) * ∑ p : Fin (My + 1) × Fin (Mx + 1),
        (sYp u (p.2 + 1) p.1 - sYp u p.2 p.1) * (sYp v (p.2 + 1) p.1 - sYp v p.2 p.1) := by
  have hxne : hx ≠ 0 := hhx.ne'; have hyne : hy ≠ 0 := hhy.ne'
  rw [compactLaplacianPer_def, innerPer_add_left, neg_add, innerPer_def, innerPer_def]
  simp only [Fintype.sum_prod_type]
  change -(hx * hy * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1),
      compactXPer (diff2YPer hy u) (i.succ, j.succ) * v (i.succ, j.succ)) +
    -(hx * hy * ∑ i : Fin (Mx + 1), ∑ j : Fin (My + 1),
      compactYPer (diff2XPer hx u) (i.succ, j.succ) * v (i.succ, j.succ)) = _
  rw [sum_compactXPer, sum_compactYPer]
  have hdY1 := fun i : Fin (Mx + 1) ↦
    sum_diff2_1D_per hy (fun j ↦ u (i.succ, j.succ)) (fun j ↦ v (i.succ, j.succ))
      (fun j ↦ diff2YPer hy u (i.succ, j.succ))
      (fun j ↦ by rw [diff2YPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq])
  have hdY2 := fun i : Fin (Mx + 1) ↦
    sum_diff2_1D_per hy (fun j ↦ sXp u i j) (fun j ↦ sXp v i j)
      (fun j ↦ sXp (diff2YPer hy u) i j)
      (fun j ↦ by
        dsimp only [sXp]
        rw [diff2YPer_apply, diff2YPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq]; ring)
  have hdX1 := fun j : Fin (My + 1) ↦
    sum_diff2_1D_per hx (fun i ↦ u (i.succ, j.succ)) (fun i ↦ v (i.succ, j.succ))
      (fun i ↦ diff2XPer hx u (i.succ, j.succ))
      (fun i ↦ by rw [diff2XPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq])
  have hdX2 := fun j : Fin (My + 1) ↦
    sum_diff2_1D_per hx (fun i ↦ sYp u i j) (fun i ↦ sYp v i j)
      (fun i ↦ sYp (diff2XPer hx u) i j)
      (fun i ↦ by
        dsimp only [sYp]
        rw [diff2XPer_apply, diff2XPer_apply, wrapPred_succ_eq, wrapSucc_succ_eq]; ring)
  simp_rw [hdY1, hdY2, hdX1, hdX2, ← Finset.mul_sum]; field_simp [hxne, hyne]; ring

theorem neg_innerPer_compactLaplacianPer_nonneg {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (w : GridFun Nx Ny) : 0 ≤ -innerPer hx hy (compactLaplacianPer hx hy w) w := by
  cases Nx with
  | zero => simp [innerPer_def]
  | succ Mx =>
    cases Ny with
    | zero => simp [innerPer_def]
    | succ My =>
      rw [neg_innerPer_compactLaplacianPer_eq_sum4 hhx hhy w w]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)

theorem neg_kernel_sum_compactLaplacianPer_nonneg {n : ℕ} {θ : ℕ → ℕ → ℝ}
    (hθ : ∀ a : ℕ → ℝ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k * ∑ m ∈ Finset.Icc 1 k, θ k m * a m)
    {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (v : ℕ → GridFun Nx Ny) :
    0 ≤ -∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 k,
      θ k m * innerPer hx hy (compactLaplacianPer hx hy (v m)) (v k) := by
  cases Nx with
  | zero => simp [innerPer_def]
  | succ Mx =>
    cases Ny with
    | zero => simp [innerPer_def]
    | succ My =>
      exact psd_kernel_sum_4 hθ (by positivity) (by positivity) (by positivity) (by positivity)
        (fun m (p : Fin (Mx + 1) × Fin (My + 1)) ↦ dYp (v m) p.1 p.2)
        (fun m (p : Fin (Mx + 1) × Fin (My + 1)) ↦ sXp (v m) p.1 (p.2 + 1) - sXp (v m) p.1 p.2)
        (fun m (p : Fin (My + 1) × Fin (Mx + 1)) ↦ dXp (v m) p.2 p.1)
        (fun m (p : Fin (My + 1) × Fin (Mx + 1)) ↦ sYp (v m) (p.2 + 1) p.1 - sYp (v m) p.2 p.1)
        (fun k _ m ↦ neg_innerPer_compactLaplacianPer_eq_sum4 hhx hhy (v m) (v k))

/-! #### Repaired Discrete Inverse Inequalities (`lem:inverse`) and Counterexamples -/

private lemma inv_sqrt_mul_le_sqrt_ratio {hx hy ρ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (hρ : max hx hy / min hx hy ≤ ρ) :
    (Real.sqrt (hx * hy))⁻¹ ≤ Real.sqrt ρ * (max hx hy)⁻¹ := by
  have hM : 0 < max hx hy := lt_max_of_lt_left hhx
  have hm : 0 < min hx hy := lt_min hhx hhy
  have hprod : max hx hy * min hx hy = hx * hy := by
    rcases le_total hx hy with h | h <;> simp [h, mul_comm]
  have hρnn : 0 ≤ ρ := le_trans (div_nonneg hM.le hm.le) hρ
  have hsq : max hx hy ^ 2 ≤ ρ * (hx * hy) := by
    rw [← hprod, sq]; have := (div_le_iff₀ hm).mp hρ; nlinarith
  have hsr : max hx hy ≤ Real.sqrt ρ * Real.sqrt (hx * hy) := by
    rw [← Real.sqrt_mul hρnn, ← Real.sqrt_sq hM.le]; exact Real.sqrt_le_sqrt hsq
  have hpos : 0 < Real.sqrt (hx * hy) := Real.sqrt_pos.mpr (mul_pos hhx hhy)
  rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one, div_le_div_iff₀ hpos hM]; linarith

theorem inverse_ineq_zeroBoundary_exact {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    normInf w ≤ (Real.sqrt (hx * hy))⁻¹ * normH hx hy w := by
  refine normInf_le_iff.mpr fun p ↦ ?_
  by_cases hp : p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny
  · rw [isZeroBoundary_apply hw p hp, abs_zero]
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (normH_nonneg hx hy w)
  · have hpos : 0 < Real.sqrt (hx * hy) := Real.sqrt_pos.mpr (mul_pos hhx hhy)
    have hterm : w p ^ 2 ≤ ∑ q : Fin (Nx - 1) × Fin (Ny - 1),
        w (iIdx q.1, iIdx q.2) * w (iIdx q.1, iIdx q.2) := by
      have h1 := Finset.single_le_sum
        (f := fun q : Fin (Nx - 1) × Fin (Ny - 1) ↦ w (iIdx q.1, iIdx q.2) * w (iIdx q.1, iIdx q.2))
        (fun _ _ ↦ mul_self_nonneg _)
        (Finset.mem_univ (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩))
      rwa [show (iIdx ⟨p.1.1 - 1, by omega⟩, iIdx ⟨p.2.1 - 1, by omega⟩) = p from
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)), ← sq] at h1
    rw [inv_mul_eq_div, le_div_iff₀' hpos, normH_def, ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (mul_pos hhx hhy).le]
    refine Real.sqrt_le_sqrt (innerH_def hx hy w w ▸ mul_le_mul_of_nonneg_left ?_
      (mul_pos hhx hhy).le)
    exact hterm

/-- Repaired Lemma `lem:inverse` on `\mathcal{V}^0_\kappa`: assuming `w ∈ \mathcal{V}^0_\kappa`
and mesh aspect ratio `max hx hy / min hx hy ≤ ρ`, we have
`\|w\|_{\kappa,\infty} \le \sqrt{\rho} (\max(h_x, h_y))^{-1} \|w\|_\kappa`. -/
theorem inverse_ineq_zeroBoundary {hx hy ρ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (hρ : max hx hy / min hx hy ≤ ρ) {w : GridFun Nx Ny} (hw : IsZeroBoundary w) :
    normInf w ≤ Real.sqrt ρ * (max hx hy)⁻¹ * normH hx hy w :=
  (inverse_ineq_zeroBoundary_exact hhx hhy hw).trans
    (mul_le_mul_of_nonneg_right (inv_sqrt_mul_le_sqrt_ratio hhx hhy hρ) (normH_nonneg hx hy w))

theorem inverse_ineq_periodic_exact {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hNx : 1 ≤ Nx)
    (hNy : 1 ≤ Ny) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    normInf w ≤ (Real.sqrt (hx * hy))⁻¹ * normPer hx hy w := by
  refine normInf_le_of_periodic hNx hNy hw fun q ↦ ?_
  have hpos : 0 < Real.sqrt (hx * hy) := Real.sqrt_pos.mpr (mul_pos hhx hhy)
  have hterm : w (pIdx q.1, pIdx q.2) ^ 2 ≤
      ∑ r : Fin Nx × Fin Ny, w (pIdx r.1, pIdx r.2) * w (pIdx r.1, pIdx r.2) := by
    rw [sq]; exact Finset.single_le_sum
      (f := fun r : Fin Nx × Fin Ny ↦ w (pIdx r.1, pIdx r.2) * w (pIdx r.1, pIdx r.2))
      (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ q)
  rw [inv_mul_eq_div, le_div_iff₀' hpos, normPer_def, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (mul_pos hhx hhy).le]
  refine Real.sqrt_le_sqrt (innerPer_def hx hy w w ▸ mul_le_mul_of_nonneg_left ?_
    (mul_pos hhx hhy).le)
  exact hterm

/-- Repaired Lemma `lem:inverse` on `\mathcal{V}^p_\kappa` with mesh aspect ratio `≤ ρ`. -/
theorem inverse_ineq_periodic {hx hy ρ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hNx : 1 ≤ Nx)
    (hNy : 1 ≤ Ny) (hρ : max hx hy / min hx hy ≤ ρ) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) :
    normInf w ≤ Real.sqrt ρ * (max hx hy)⁻¹ * normPer hx hy w :=
  (inverse_ineq_periodic_exact hhx hhy hNx hNy hw).trans
    (mul_le_mul_of_nonneg_right (inv_sqrt_mul_le_sqrt_ratio hhx hhy hρ) (normPer_nonneg hx hy w))

/-- Statement-discrepancy witness for Lemma `lem:inverse`: an unconstrained `w ∈ \mathcal{V}_\kappa`
can vanish on all interior nodes (`\|w\|_\kappa = 0`) while taking value `1` on the boundary. -/
theorem lem_inverse_counterexample_boundary (Nx Ny : ℕ) (hx hy C₀ : ℝ) :
    ∃ w : GridFun Nx Ny, normH hx hy w = 0 ∧ normInf w = 1 ∧
      ¬ (normInf w ≤ C₀ * (max hx hy)⁻¹ * normH hx hy w) := by
  let w : GridFun Nx Ny := fun p ↦ if p = (0, 0) then 1 else 0
  have hn0 : normH hx hy w = 0 := by
    rw [normH_def, innerH_def, Finset.sum_eq_zero, mul_zero, Real.sqrt_zero]
    intro p _; have hne : (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) ≠
        ((0 : Fin (Nx + 1)), (0 : Fin (Ny + 1))) := by
      intro h; have := congrArg (fun q : Fin (Nx + 1) × Fin (Ny + 1) ↦ q.1.1) h; simp at this
    simp [w]
  have hinf : normInf w = 1 := le_antisymm
    (normInf_le_iff.mpr fun p ↦ by dsimp [w]; split_ifs <;> norm_num)
    (by simpa [w] using abs_apply_le_normInf w (0, 0))
  exact ⟨w, hn0, hinf, fun hle ↦ by rw [hn0, hinf, mul_zero] at hle; linarith⟩

/-- Statement-discrepancy witness for Lemma `lem:inverse`: even on `\mathcal{V}^0_\kappa`,
without a uniform mesh aspect-ratio bound, no `(h_x, h_y)`-independent constant `C₀` works. -/
theorem lem_inverse_counterexample_aspect_ratio (C₀ : ℝ) :
    ∃ hx hy : ℝ, 0 < hx ∧ 0 < hy ∧ ∃ w : GridFun 2 2, IsZeroBoundary w ∧
      ¬ (normInf w ≤ C₀ * (max hx hy)⁻¹ * normH hx hy w) := by
  let M : ℝ := max C₀ 0 + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [le_max_right C₀ 0]
  have hCM : C₀ < M := by dsimp [M]; linarith [le_max_left C₀ 0]
  have h2M : 0 < 2 * M := by linarith
  let hx : ℝ := 1; let hy : ℝ := (2 * M)⁻¹ ^ 2
  let c : Fin 3 × Fin 3 := (⟨1, by decide⟩, ⟨1, by decide⟩)
  let w : GridFun 2 2 := fun p ↦ if p = c then 1 else 0
  have hhy : 0 < hy := by positivity
  have hmax : max hx hy = 1 := max_eq_left (by
    dsimp [hx, hy]; rw [inv_pow, inv_le_one₀ (by positivity)]; nlinarith)
  have hzb : IsZeroBoundary w := isZeroBoundary_iff w |>.mpr fun p hp ↦ by
    dsimp only [w, c]; split_ifs with h; · subst h; simp at hp
    · rfl
  have hinf : normInf w = 1 := le_antisymm
    (normInf_le_iff.mpr fun p ↦ by dsimp [w]; split_ifs <;> norm_num)
    (by simpa [w] using abs_apply_le_normInf w c)
  have hnorm : normH hx hy w = (2 * M)⁻¹ := by
    have hin : innerH hx hy w w = (2 * M)⁻¹ ^ 2 := by
      rw [innerH_def]
      have hsum : ∑ p : Fin (2 - 1) × Fin (2 - 1),
          w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) *
            w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) = 1 := by
        rw [Fintype.sum_prod_type]
        simp [w, c]
      rw [hsum]; dsimp [hx, hy]; ring
    rw [normH_def, hin, Real.sqrt_sq (by positivity)]
  refine ⟨hx, hy, zero_lt_one, hhy, w, hzb, fun hle ↦ ?_⟩
  rw [hinf, hmax, inv_one, mul_one, hnorm, ← div_eq_mul_inv] at hle
  linarith [(div_lt_one h2M).mpr (by linarith : C₀ < 2 * M)]

end SpectralAndInverse

end Papers.arxiv_2310_09599
