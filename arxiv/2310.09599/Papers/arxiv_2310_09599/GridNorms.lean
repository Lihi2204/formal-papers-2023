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

public import Papers.arxiv_2310_09599.GridOps

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Discrete Inner Products, Norms, and Compact-Average Bounds (`arXiv:2310.09599`)

Properties of the discrete interior, periodic, maximum, and trapezoidal inner products and norms
from Section 2.1 and Section 5.1 of Zhang and Fu (`arXiv:2310.09599`, DOI
`10.1051/m2an/2024008`), together with the line-204 estimate
`\|\mathcal{A}_\kappa w\|_\kappa \le \interleave w \interleave_\kappa`.
-/

public section

namespace Papers.arxiv_2310_09599

open scoped BigOperators

/-! ### 5. Inner Product, Norm Properties, and Line-204 Estimate -/

section NormProperties

variable {Nx Ny : ℕ}

/-- Interior index embedding `Fin (N - 1) → Fin (N + 1)`, sending `i` to `i + 1`. -/
@[expose] def iIdx {N : ℕ} (i : Fin (N - 1)) : Fin (N + 1) := ⟨i.1 + 1, by omega⟩
/-- Periodic positive index embedding `Fin N → Fin (N + 1)`, sending `i` to `i + 1`. -/
@[expose] def pIdx {N : ℕ} (i : Fin N) : Fin (N + 1) := ⟨i.1 + 1, by omega⟩

@[simp] theorem iIdx_val {N : ℕ} (i : Fin (N - 1)) : (iIdx i).1 = i.1 + 1 := rfl
@[simp] theorem pIdx_val {N : ℕ} (i : Fin N) : (pIdx i).1 = i.1 + 1 := rfl

private lemma quad_nonneg_disc {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · by_contra hb
    have hne : b ≠ 0 := fun h0 ↦ by subst h0; simp at hb
    have hval := h (-(c + 1) / (2 * b))
    have hs : 0 * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
      field_simp [hne]; ring
    linarith
  · have hval := h (-b / a)
    have hs : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [hpos.ne']; ring
    rw [hs, div_nonneg_iff] at hval; rcases hval with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Cauchy-Schwarz and triangle inequality for a positive semi-definite symmetric bilinear form on a
subspace predicate `P`. -/
theorem bilin_quad {α : Type*} [AddCommMonoid α] [Module ℝ α] {P : α → Prop} {B : α → α → ℝ}
    {w q : α} (hnn : ∀ x, P x → 0 ≤ B x x) (hP : ∀ t : ℝ, P (t • w + q)) (hw : P w) (hq : P q)
    (hexp : ∀ t : ℝ, B (t • w + q) (t • w + q) = B w w * t ^ 2 + 2 * B w q * t + B q q) :
    |B w q| ≤ Real.sqrt (B w w) * Real.sqrt (B q q) ∧
      Real.sqrt (B (w + q) (w + q)) ≤ Real.sqrt (B w w) + Real.sqrt (B q q) := by
  have hcs : B w q ^ 2 ≤ B w w * B q q :=
    quad_nonneg_disc (hnn w hw) fun t ↦ hexp t ▸ hnn _ (hP t)
  have habs : |B w q| ≤ Real.sqrt (B w w) * Real.sqrt (B q q) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hnn w hw)]; exact Real.sqrt_le_sqrt hcs
  refine ⟨habs, ?_⟩
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have he1 : B (w + q) (w + q) = B w w + 2 * B w q + B q q := by
    simpa only [one_smul, one_pow, mul_one] using hexp 1
  nlinarith [le_abs_self (B w q), Real.sq_sqrt (hnn w hw), Real.sq_sqrt (hnn q hq)]

private noncomputable def wInner {ι : Type*} [Fintype ι] (c : ℝ) (f g : ι → ℝ) : ℝ :=
  c * ∑ p, f p * g p

private lemma wInner_symm {ι : Type*} [Fintype ι] (c : ℝ) (f g : ι → ℝ) :
    wInner c f g = wInner c g f :=
  congrArg (c * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
private lemma wInner_add_left {ι : Type*} [Fintype ι] (c : ℝ) (f₁ f₂ g : ι → ℝ) :
    wInner c (f₁ + f₂) g = wInner c f₁ g + wInner c f₂ g := by
  simp only [wInner, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
private lemma wInner_sub_left {ι : Type*} [Fintype ι] (c : ℝ) (f₁ f₂ g : ι → ℝ) :
    wInner c (f₁ - f₂) g = wInner c f₁ g - wInner c f₂ g := by
  simp only [wInner, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
private lemma wInner_smul_left {ι : Type*} [Fintype ι] (c r : ℝ) (f g : ι → ℝ) :
    wInner c (r • f) g = r * wInner c f g := by
  simp only [wInner, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
private lemma wInner_self_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    0 ≤ wInner c f f := mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
private lemma wInner_quad {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (f g : ι → ℝ) :
    |wInner c f g| ≤ Real.sqrt (wInner c f f) * Real.sqrt (wInner c g g) ∧
      Real.sqrt (wInner c (f + g) (f + g)) ≤
        Real.sqrt (wInner c f f) + Real.sqrt (wInner c g g) := by
  refine bilin_quad (P := fun _ ↦ True) (fun x _ ↦ wInner_self_nonneg hc x)
    (fun _ ↦ trivial) trivial trivial fun t ↦ ?_
  have hr : ∀ a : ι → ℝ, wInner c a (t • f + g) = t * wInner c a f + wInner c a g := fun a ↦ by
    rw [wInner_symm, wInner_add_left, wInner_smul_left, wInner_symm c f, wInner_symm c g]
  rw [wInner_add_left, wInner_smul_left, hr f, hr g, wInner_symm c g f]; ring
private lemma wInner_sqrt_smul {ι : Type*} [Fintype ι] (c r : ℝ) (f : ι → ℝ) :
    Real.sqrt (wInner c (r • f) (r • f)) = |r| * Real.sqrt (wInner c f f) := by
  rw [wInner_smul_left, wInner_symm, wInner_smul_left, wInner_symm, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

private lemma periodic_forall_of_pos (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) {w : GridFun Nx Ny}
    (hw : IsPeriodicGrid w) {P : ℝ → Prop}
    (h : ∀ p : Fin Nx × Fin Ny, P (w (pIdx p.1, pIdx p.2)))
    (p : Fin (Nx + 1) × Fin (Ny + 1)) : P (w p) := by
  rcases p with ⟨i, j⟩
  have hpos : ∀ (a : Fin (Nx + 1)) (b : Fin (Ny + 1)), 1 ≤ a.1 → 1 ≤ b.1 → P (w (a, b)) := by
    intro a b ha hb
    have h1 := h (⟨a.1 - 1, by omega⟩, ⟨b.1 - 1, by omega⟩)
    rwa [show (pIdx ⟨a.1 - 1, by omega⟩, pIdx ⟨b.1 - 1, by omega⟩) = (a, b) from
      Prod.ext (Fin.ext (by dsimp [pIdx]; omega)) (Fin.ext (by dsimp [pIdx]; omega))] at h1
  by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
  · rw [show i = 0 from Fin.ext hi, show j = 0 from Fin.ext hj, isPeriodicGrid_x hw 0,
      isPeriodicGrid_y hw (Fin.last Nx)]
    exact hpos _ _ (by simp; omega) (by simp; omega)
  · rw [show i = 0 from Fin.ext hi, isPeriodicGrid_x hw j]
    exact hpos _ _ (by simp; omega) (by omega)
  · rw [show j = 0 from Fin.ext hj, isPeriodicGrid_y hw i]
    exact hpos _ _ (by omega) (by simp; omega)
  · exact hpos i j (by omega) (by omega)

private lemma sum_fin_shift {N a b : ℕ} (hab : a + b = 2) (f : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N - 1), f ⟨i.1 + a, by omega⟩ =
      ∑ m : Fin (N + 1), if a ≤ m.1 ∧ m.1 + b ≤ N then f m else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ ↦ ⟨i.1 + a, by omega⟩) (fun i _ ↦ by simp; omega)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun m hm ↦ ⟨⟨m.1 - a, by simp at hm; omega⟩, Finset.mem_univ _,
      by ext; simp at hm ⊢; omega⟩) (fun _ _ ↦ rfl)

private lemma compact1D_sq_sum_le (N : ℕ) (u : Fin (N + 1) → ℝ) :
    ∑ i : Fin (N - 1),
      ((u ⟨i.1, by omega⟩ + 10 * u (iIdx i) + u ⟨i.1 + 2, by omega⟩) / 12) ^ 2 ≤
    ∑ m : Fin (N + 1), trapWeight N m * u m ^ 2 := by
  calc _ ≤ ∑ i : Fin (N - 1), ((1 / 12) * u ⟨i.1, by omega⟩ ^ 2 +
          (10 / 12) * u (iIdx i) ^ 2 + (1 / 12) * u ⟨i.1 + 2, by omega⟩ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by
          nlinarith [sq_nonneg (u ⟨i.1, by omega⟩ - u (iIdx i)),
            sq_nonneg (u (iIdx i) - u ⟨i.1 + 2, by omega⟩),
            sq_nonneg (u ⟨i.1, by omega⟩ - u ⟨i.1 + 2, by omega⟩)]
    _ = ∑ m : Fin (N + 1), ((if 0 ≤ m.1 ∧ m.1 + 2 ≤ N then (1 / 12 : ℝ) else 0) +
          (if 1 ≤ m.1 ∧ m.1 + 1 ≤ N then (10 / 12 : ℝ) else 0) +
          (if 2 ≤ m.1 ∧ m.1 + 0 ≤ N then (1 / 12 : ℝ) else 0)) * u m ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [show (∑ i : Fin (N - 1), u ⟨i.1, by omega⟩ ^ 2) =
            ∑ i : Fin (N - 1), u ⟨i.1 + 0, by omega⟩ ^ 2 from rfl,
          sum_fin_shift (a := 0) (b := 2) rfl (fun m ↦ u m ^ 2),
          show (∑ i : Fin (N - 1), u (iIdx i) ^ 2) =
            ∑ i : Fin (N - 1), u ⟨i.1 + 1, by omega⟩ ^ 2 from rfl,
          sum_fin_shift (a := 1) (b := 1) rfl (fun m ↦ u m ^ 2),
          sum_fin_shift (a := 2) (b := 0) rfl (fun m ↦ u m ^ 2)]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    _ ≤ ∑ m : Fin (N + 1), trapWeight N m * u m ^ 2 := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [trapWeight_apply]; have hm := m.isLt; split_ifs <;> first | omega | norm_num

section
variable (hx hy r : ℝ) (w w₁ w₂ q q₁ q₂ : GridFun Nx Ny)
private lemma innerH_eq_wInner : innerH hx hy w q =
    wInner (hx * hy) (fun p : Fin (Nx - 1) × Fin (Ny - 1) ↦ w (iIdx p.1, iIdx p.2))
      (fun p ↦ q (iIdx p.1, iIdx p.2)) := innerH_def hx hy w q
theorem innerH_symm : innerH hx hy w q = innerH hx hy q w := by
  simpa only [innerH_eq_wInner] using wInner_symm (hx * hy) _ _
@[simp] theorem innerH_zero_left : innerH hx hy 0 q = 0 := by simp [innerH_def]
@[simp] theorem innerH_zero_right : innerH hx hy w 0 = 0 := by simp [innerH_def]
theorem innerH_add_left : innerH hx hy (w₁ + w₂) q = innerH hx hy w₁ q + innerH hx hy w₂ q := by
  rw [innerH_eq_wInner, innerH_eq_wInner, innerH_eq_wInner]
  exact wInner_add_left (hx * hy) (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ w₁ (iIdx p.1, iIdx p.2))
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ w₂ (iIdx p.1, iIdx p.2))
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ q (iIdx p.1, iIdx p.2))
theorem innerH_add_right : innerH hx hy w (q₁ + q₂) = innerH hx hy w q₁ + innerH hx hy w q₂ := by
  rw [innerH_symm, innerH_add_left, innerH_symm, innerH_symm hx hy q₂]
theorem innerH_sub_left : innerH hx hy (w₁ - w₂) q = innerH hx hy w₁ q - innerH hx hy w₂ q := by
  rw [innerH_eq_wInner, innerH_eq_wInner, innerH_eq_wInner]
  exact wInner_sub_left (hx * hy) (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ w₁ (iIdx p.1, iIdx p.2))
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ w₂ (iIdx p.1, iIdx p.2))
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ q (iIdx p.1, iIdx p.2))
theorem innerH_sub_right : innerH hx hy w (q₁ - q₂) = innerH hx hy w q₁ - innerH hx hy w q₂ := by
  rw [innerH_symm, innerH_sub_left, innerH_symm, innerH_symm hx hy q₂]
theorem innerH_smul_left : innerH hx hy (r • w) q = r * innerH hx hy w q := by
  rw [innerH_eq_wInner, innerH_eq_wInner]
  exact wInner_smul_left (hx * hy) r
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ w (iIdx p.1, iIdx p.2))
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ q (iIdx p.1, iIdx p.2))
theorem innerH_smul_right : innerH hx hy w (r • q) = r * innerH hx hy w q := by
  rw [innerH_symm, innerH_smul_left, innerH_symm]
theorem normH_nonneg : 0 ≤ normH hx hy w := by rw [normH_def]; exact Real.sqrt_nonneg _
@[simp] theorem normH_zero : normH hx hy (0 : GridFun Nx Ny) = 0 := by simp [normH_def]
@[simp] theorem normH_neg : normH hx hy (-w) = normH hx hy w := by
  simp only [normH_def, innerH_def, Pi.neg_apply, neg_mul_neg]
theorem normH_smul : normH hx hy (r • w) = |r| * normH hx hy w := by
  rw [normH_def, normH_def, innerH_eq_wInner, innerH_eq_wInner]
  exact wInner_sqrt_smul (hx * hy) r
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ w (iIdx p.1, iIdx p.2))
end

theorem innerH_self_nonneg {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w : GridFun Nx Ny) :
    0 ≤ innerH hx hy w w :=
  innerH_eq_wInner hx hy w w ▸ wInner_self_nonneg (mul_nonneg hhx hhy) _
theorem abs_innerH_le_normH_mul_normH {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w q : GridFun Nx Ny) : |innerH hx hy w q| ≤ normH hx hy w * normH hx hy q := by
  simpa only [normH_def, innerH_eq_wInner] using (wInner_quad (mul_nonneg hhx hhy) _ _).1
theorem innerH_le_normH_mul_normH {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w q : GridFun Nx Ny) : innerH hx hy w q ≤ normH hx hy w * normH hx hy q :=
  (le_abs_self _).trans (abs_innerH_le_normH_mul_normH hhx hhy w q)
theorem normH_sq {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w : GridFun Nx Ny) :
    normH hx hy w ^ 2 = innerH hx hy w w :=
  normH_def hx hy w ▸ Real.sq_sqrt (innerH_self_nonneg hhx hhy w)
theorem normH_add_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w q : GridFun Nx Ny) :
    normH hx hy (w + q) ≤ normH hx hy w + normH hx hy q := by
  rw [normH_def, normH_def, normH_def, innerH_eq_wInner, innerH_eq_wInner, innerH_eq_wInner]
  exact (wInner_quad (mul_nonneg hhx hhy)
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ w (iIdx p.1, iIdx p.2))
    (fun (p : Fin (Nx - 1) × Fin (Ny - 1)) ↦ q (iIdx p.1, iIdx p.2))).2
theorem normH_sub_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w q : GridFun Nx Ny) :
    normH hx hy (w - q) ≤ normH hx hy w + normH hx hy q := by
  simpa only [sub_eq_add_neg, normH_neg] using normH_add_le hhx hhy w (-q)

theorem normH_eq_zero_iff {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) : normH hx hy w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact normH_zero hx hy⟩
  have hsq : innerH hx hy w w = 0 := by rw [← normH_sq hhx.le hhy.le, h, sq, zero_mul]
  rw [innerH_def, mul_eq_zero] at hsq
  rcases hsq with _ | hsum; · linarith [mul_pos hhx hhy]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hsum
  ext p; by_cases hp : p.1.1 = 0 ∨ p.1.1 = Nx ∨ p.2.1 = 0 ∨ p.2.1 = Ny
  · exact isZeroBoundary_apply hw p hp
  have h0 := hsum (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩) (Finset.mem_univ _)
  have heq : (⟨(⟨p.1.1 - 1, by omega⟩ : Fin (Nx - 1)).1 + 1, by omega⟩,
      ⟨(⟨p.2.1 - 1, by omega⟩ : Fin (Ny - 1)).1 + 1, by omega⟩) = p :=
    Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  rw [heq, mul_self_eq_zero] at h0; exact h0

section
variable (hx hy r : ℝ) (w w₁ w₂ q q₁ q₂ : GridFun Nx Ny)
private lemma innerPer_eq_wInner : innerPer hx hy w q =
    wInner (hx * hy) (fun p : Fin Nx × Fin Ny ↦ w (pIdx p.1, pIdx p.2))
      (fun p ↦ q (pIdx p.1, pIdx p.2)) := innerPer_def hx hy w q
theorem innerPer_symm : innerPer hx hy w q = innerPer hx hy q w := by
  simpa only [innerPer_eq_wInner] using wInner_symm (hx * hy) _ _
@[simp] theorem innerPer_zero_left : innerPer hx hy 0 q = 0 := by simp [innerPer_def]
@[simp] theorem innerPer_zero_right : innerPer hx hy w 0 = 0 := by simp [innerPer_def]
theorem innerPer_add_left :
    innerPer hx hy (w₁ + w₂) q = innerPer hx hy w₁ q + innerPer hx hy w₂ q := by
  rw [innerPer_eq_wInner, innerPer_eq_wInner, innerPer_eq_wInner]
  exact wInner_add_left (hx * hy) (fun (p : Fin Nx × Fin Ny) ↦ w₁ (pIdx p.1, pIdx p.2))
    (fun (p : Fin Nx × Fin Ny) ↦ w₂ (pIdx p.1, pIdx p.2))
    (fun (p : Fin Nx × Fin Ny) ↦ q (pIdx p.1, pIdx p.2))
theorem innerPer_add_right :
    innerPer hx hy w (q₁ + q₂) = innerPer hx hy w q₁ + innerPer hx hy w q₂ := by
  rw [innerPer_symm, innerPer_add_left, innerPer_symm, innerPer_symm hx hy q₂]
theorem innerPer_sub_left :
    innerPer hx hy (w₁ - w₂) q = innerPer hx hy w₁ q - innerPer hx hy w₂ q := by
  rw [innerPer_eq_wInner, innerPer_eq_wInner, innerPer_eq_wInner]
  exact wInner_sub_left (hx * hy) (fun (p : Fin Nx × Fin Ny) ↦ w₁ (pIdx p.1, pIdx p.2))
    (fun (p : Fin Nx × Fin Ny) ↦ w₂ (pIdx p.1, pIdx p.2))
    (fun (p : Fin Nx × Fin Ny) ↦ q (pIdx p.1, pIdx p.2))
theorem innerPer_sub_right :
    innerPer hx hy w (q₁ - q₂) = innerPer hx hy w q₁ - innerPer hx hy w q₂ := by
  rw [innerPer_symm, innerPer_sub_left, innerPer_symm, innerPer_symm hx hy q₂]
theorem innerPer_smul_left : innerPer hx hy (r • w) q = r * innerPer hx hy w q := by
  rw [innerPer_eq_wInner, innerPer_eq_wInner]
  exact wInner_smul_left (hx * hy) r (fun (p : Fin Nx × Fin Ny) ↦ w (pIdx p.1, pIdx p.2))
    (fun (p : Fin Nx × Fin Ny) ↦ q (pIdx p.1, pIdx p.2))
theorem innerPer_smul_right : innerPer hx hy w (r • q) = r * innerPer hx hy w q := by
  rw [innerPer_symm, innerPer_smul_left, innerPer_symm]
theorem normPer_nonneg : 0 ≤ normPer hx hy w := by rw [normPer_def]; exact Real.sqrt_nonneg _
@[simp] theorem normPer_zero : normPer hx hy (0 : GridFun Nx Ny) = 0 := by simp [normPer_def]
@[simp] theorem normPer_neg : normPer hx hy (-w) = normPer hx hy w := by
  simp only [normPer_def, innerPer_def, Pi.neg_apply, neg_mul_neg]
theorem normPer_smul : normPer hx hy (r • w) = |r| * normPer hx hy w := by
  rw [normPer_def, normPer_def, innerPer_eq_wInner, innerPer_eq_wInner]
  exact wInner_sqrt_smul (hx * hy) r (fun (p : Fin Nx × Fin Ny) ↦ w (pIdx p.1, pIdx p.2))
end

theorem innerPer_self_nonneg {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w : GridFun Nx Ny) :
    0 ≤ innerPer hx hy w w :=
  innerPer_eq_wInner hx hy w w ▸ wInner_self_nonneg (mul_nonneg hhx hhy) _
theorem abs_innerPer_le_normPer_mul_normPer {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w q : GridFun Nx Ny) : |innerPer hx hy w q| ≤ normPer hx hy w * normPer hx hy q := by
  simpa only [normPer_def, innerPer_eq_wInner] using (wInner_quad (mul_nonneg hhx hhy) _ _).1
theorem innerPer_le_normPer_mul_normPer {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w q : GridFun Nx Ny) : innerPer hx hy w q ≤ normPer hx hy w * normPer hx hy q :=
  (le_abs_self _).trans (abs_innerPer_le_normPer_mul_normPer hhx hhy w q)
theorem normPer_sq {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w : GridFun Nx Ny) :
    normPer hx hy w ^ 2 = innerPer hx hy w w :=
  normPer_def hx hy w ▸ Real.sq_sqrt (innerPer_self_nonneg hhx hhy w)
theorem normPer_add_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w q : GridFun Nx Ny) :
    normPer hx hy (w + q) ≤ normPer hx hy w + normPer hx hy q := by
  rw [normPer_def, normPer_def, normPer_def, innerPer_eq_wInner, innerPer_eq_wInner,
    innerPer_eq_wInner]
  exact (wInner_quad (mul_nonneg hhx hhy) (fun (p : Fin Nx × Fin Ny) ↦ w (pIdx p.1, pIdx p.2))
    (fun (p : Fin Nx × Fin Ny) ↦ q (pIdx p.1, pIdx p.2))).2
theorem normPer_sub_le {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w q : GridFun Nx Ny) :
    normPer hx hy (w - q) ≤ normPer hx hy w + normPer hx hy q := by
  simpa only [sub_eq_add_neg, normPer_neg] using normPer_add_le hhx hhy w (-q)

theorem normPer_eq_zero_iff {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hNx : 1 ≤ Nx)
    (hNy : 1 ≤ Ny) {w : GridFun Nx Ny} (hw : IsPeriodicGrid w) : normPer hx hy w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact normPer_zero hx hy⟩
  have hsq : innerPer hx hy w w = 0 := by rw [← normPer_sq hhx.le hhy.le, h, sq, zero_mul]
  rw [innerPer_def, mul_eq_zero] at hsq
  rcases hsq with _ | hsum; · linarith [mul_pos hhx hhy]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ mul_self_nonneg _)] at hsum
  exact funext (periodic_forall_of_pos hNx hNy hw (P := fun x ↦ x = 0)
    (fun p ↦ mul_self_eq_zero.mp (hsum p (Finset.mem_univ _))))

section
variable (w q : GridFun Nx Ny)
theorem abs_apply_le_normInf (p : Fin (Nx + 1) × Fin (Ny + 1)) : |w p| ≤ normInf w :=
  normInf_def w ▸ Finset.le_sup' (fun q ↦ |w q|) (Finset.mem_univ p)
theorem normInf_nonneg : 0 ≤ normInf w := (abs_nonneg _).trans (abs_apply_le_normInf w (0, 0))
theorem normInf_le_iff {w : GridFun Nx Ny} {c : ℝ} :
    normInf w ≤ c ↔ ∀ p : Fin (Nx + 1) × Fin (Ny + 1), |w p| ≤ c := by
  rw [normInf_def, Finset.sup'_le_iff]; simp
@[simp] theorem normInf_zero : normInf (0 : GridFun Nx Ny) = 0 :=
  le_antisymm (normInf_le_iff.mpr fun _ ↦ by simp) (normInf_nonneg _)
@[simp] theorem normInf_neg : normInf (-w) = normInf w := by
  simp only [normInf_def, Pi.neg_apply, abs_neg]
theorem normInf_add_le : normInf (w + q) ≤ normInf w + normInf q :=
  normInf_le_iff.mpr fun p ↦ (abs_add_le (w p) (q p)).trans
    (add_le_add (abs_apply_le_normInf w p) (abs_apply_le_normInf q p))
theorem normInf_smul (r : ℝ) : normInf (r • w) = |r| * normInf w := by
  refine le_antisymm (normInf_le_iff.mpr fun p ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (abs_apply_le_normInf w p) (abs_nonneg r)) ?_
  rcases eq_or_lt_of_le (abs_nonneg r) with hr0 | hrpos
  · rw [← hr0, zero_mul]; exact normInf_nonneg _
  · rw [← le_div_iff₀' hrpos, normInf_le_iff]; intro p; rw [le_div_iff₀' hrpos, ← abs_mul]
    simpa only [Pi.smul_apply, smul_eq_mul] using abs_apply_le_normInf (r • w) p
theorem normInf_eq_zero_iff : normInf w = 0 ↔ w = 0 :=
  ⟨fun h ↦ funext fun p ↦ abs_nonpos_iff.mp (h ▸ abs_apply_le_normInf w p),
   fun h ↦ by subst h; exact normInf_zero⟩
theorem normInf_le_of_periodic (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) {w : GridFun Nx Ny}
    (hw : IsPeriodicGrid w) {c : ℝ}
    (h : ∀ p : Fin Nx × Fin Ny, |w (pIdx p.1, pIdx p.2)| ≤ c) : normInf w ≤ c :=
  normInf_le_iff.mpr (periodic_forall_of_pos hNx hNy hw (P := fun x ↦ |x| ≤ c) h)
end

theorem innerTrapez_self_nonneg {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w : GridFun Nx Ny) :
    0 ≤ innerTrapez hx hy w w :=
  innerTrapez_def hx hy w w ▸ mul_nonneg (mul_nonneg hhx hhy) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ by
      rw [show trapWeight Nx i * trapWeight Ny j * w (i, j) * w (i, j) =
        trapWeight Nx i * trapWeight Ny j * w (i, j) ^ 2 by ring]
      exact mul_nonneg (mul_nonneg (trapWeight_nonneg _ _) (trapWeight_nonneg _ _)) (sq_nonneg _))
theorem innerTrapez_eq_innerH_of_isZeroBoundary_left (hx hy : ℝ) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) (q : GridFun Nx Ny) : innerTrapez hx hy w q = innerH hx hy w q := by
  rw [innerTrapez_def, innerH_def, Fintype.sum_prod_type]; congr 1
  trans ∑ i : Fin (Nx + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ Nx then
      ∑ j : Fin (Ny + 1), if 1 ≤ j.1 ∧ j.1 + 1 ≤ Ny then w (i, j) * q (i, j) else 0 else 0
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hi
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hj
      · rw [show trapWeight Nx i = 1 by rw [trapWeight_apply]; split_ifs with h <;> [omega; rfl],
          show trapWeight Ny j = 1 by rw [trapWeight_apply]; split_ifs with h <;> [omega; rfl]]
        ring
      · rw [isZeroBoundary_apply hw (i, j) (by dsimp; omega)]; ring
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [isZeroBoundary_apply hw (i, j) (by dsimp; omega)]; ring
  · rw [← sum_fin_shift (a := 1) (b := 1) rfl]
    exact Finset.sum_congr rfl fun _ _ ↦ (sum_fin_shift (a := 1) (b := 1) rfl _).symm
theorem normTrapez_nonneg (hx hy : ℝ) (w : GridFun Nx Ny) :
    0 ≤ normTrapez hx hy w := by rw [normTrapez_def]; exact Real.sqrt_nonneg _
theorem normTrapez_sq {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy) (w : GridFun Nx Ny) :
    normTrapez hx hy w ^ 2 = innerTrapez hx hy w w :=
  normTrapez_def hx hy w ▸ Real.sq_sqrt (innerTrapez_self_nonneg hhx hhy w)
@[simp] theorem normTrapez_zero (hx hy : ℝ) :
    normTrapez hx hy (0 : GridFun Nx Ny) = 0 := by simp [normTrapez_def, innerTrapez_def]
theorem normTrapez_eq_normH_of_isZeroBoundary (hx hy : ℝ) {w : GridFun Nx Ny}
    (hw : IsZeroBoundary w) : normTrapez hx hy w = normH hx hy w := by
  rw [normTrapez_def, normH_def, innerTrapez_eq_innerH_of_isZeroBoundary_left hx hy hw w]
theorem sum_trapWeight {N : ℕ} (hN : 1 ≤ N) : ∑ i : Fin (N + 1), trapWeight N i = (N : ℝ) := by
  cases N with
  | zero => omega
  | succ M =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hmid : ∑ x : Fin M, trapWeight (M + 1) x.castSucc.succ = ∑ _ : Fin M, (1 : ℝ) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [trapWeight_apply]; have hx := x.isLt; split_ifs with h
        · rcases h with h | h <;> simp at h; omega
        · rfl
    rw [show trapWeight (M + 1) 0 = 1 / 2 by simp [trapWeight_apply],
      show trapWeight (M + 1) (Fin.last M).succ = 1 / 2 by simp [trapWeight_apply], hmid]
    simp; ring
theorem normTrapez_le_sqrt_area_mul_normInf {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (w : GridFun Nx Ny) :
    normTrapez hx hy w ≤ Real.sqrt (((Nx : ℝ) * hx) * ((Ny : ℝ) * hy)) * normInf w := by
  rw [normTrapez_def, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (normInf_nonneg w)),
    mul_pow, Real.sq_sqrt (by positivity), innerTrapez_def]
  have hsum : ∑ i : Fin (Nx + 1), ∑ j : Fin (Ny + 1),
      trapWeight Nx i * trapWeight Ny j * w (i, j) * w (i, j) ≤
      (Nx : ℝ) * (Ny : ℝ) * normInf w ^ 2 :=
    calc _ ≤ ∑ i : Fin (Nx + 1), ∑ j : Fin (Ny + 1),
              trapWeight Nx i * trapWeight Ny j * normInf w ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              have hw : w (i, j) * w (i, j) ≤ normInf w ^ 2 := by
                rw [← sq, ← sq_abs]
                exact sq_le_sq' (by linarith [abs_nonneg (w (i, j)), abs_apply_le_normInf w (i, j)])
                  (abs_apply_le_normInf w (i, j))
              nlinarith [mul_nonneg (trapWeight_nonneg Nx i) (trapWeight_nonneg Ny j)]
      _ = (∑ i, trapWeight Nx i) * (∑ j, trapWeight Ny j) * normInf w ^ 2 := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (Nx : ℝ) * (Ny : ℝ) * normInf w ^ 2 := by rw [sum_trapWeight hNx, sum_trapWeight hNy]
  have := mul_le_mul_of_nonneg_left hsum (mul_nonneg hhx hhy); linarith

/-- Line-204 estimate `\|\mathcal{A}_\kappa w\|_\kappa \le \interleave w \interleave_\kappa`. -/
theorem normH_compactOp_le_normTrapez {hx hy : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (w : GridFun Nx Ny) : normH hx hy (compactOp w) ≤ normTrapez hx hy w := by
  rw [normH_def, normTrapez_def]; apply Real.sqrt_le_sqrt
  rw [innerH_def, innerTrapez_def, Fintype.sum_prod_type]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hhx hhy)
  calc ∑ i : Fin (Nx - 1), ∑ j : Fin (Ny - 1),
        compactOp w (iIdx i, iIdx j) * compactOp w (iIdx i, iIdx j)
      ≤ ∑ j : Fin (Ny - 1), ∑ i : Fin (Nx + 1), trapWeight Nx i * compactY w (i, iIdx j) ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun j _ ↦ ?_
        convert compact1D_sq_sum_le Nx (fun i ↦ compactY w (i, iIdx j)) using 2 with i
        rw [compactOp_def, compactX_apply_interior _ (by dsimp [iIdx]; omega)
          (by dsimp [iIdx]; omega), sq]
        rfl
    _ ≤ ∑ i : Fin (Nx + 1), trapWeight Nx i *
          ∑ j : Fin (Ny + 1), trapWeight Ny j * w (i, j) ^ 2 := by
        rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (trapWeight_nonneg Nx i)
        convert compact1D_sq_sum_le Ny (fun j ↦ w (i, j)) using 2 with j
        rw [compactY_apply_interior _ _ (by dsimp [iIdx]; omega) (by dsimp [iIdx]; omega)]; rfl
    _ = ∑ i : Fin (Nx + 1), ∑ j : Fin (Ny + 1),
          trapWeight Nx i * trapWeight Ny j * w (i, j) * w (i, j) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

end NormProperties

end Papers.arxiv_2310_09599
