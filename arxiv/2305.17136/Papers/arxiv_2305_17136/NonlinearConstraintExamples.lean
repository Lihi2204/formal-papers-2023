module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "A simple approach to
   nonlinear nonholonomic systems with several examples", arXiv:2305.17136 (v1),
   https://arxiv.org/abs/2305.17136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Basic
public import PaperLib.Dynamics.Hamiltonian.Nonholonomic.Nonlinear
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Papers.arxiv_2305_17136.AmbientMechanics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Examples of Nonlinear Nonholonomic Systems and Quadratic Constraints

Formalizes Section 2.2 of Talamucci's paper `arXiv:2305.17136v1`, built on
`PaperLib.Dynamics.Nonholonomic` and `Papers.arxiv_2305_17136.AmbientMechanics`.

## Main declarations

- **Prescribed speed**: `constSpeedConstraint`, `generalEllipsoidVelConstraint`,
  `constSpeedAlpha`, `constSpeedConstraint_iff_explicit`, `rank_velJacobian_constSpeedConstraint`.
- **Equal speeds**: `sameSpeedConstraint`,
  `sameSpeedPerm`, `sameSpeedAlpha`, `rank_velJacobian_sameSpeedConstraint`,
  `sameSpeedConstraint_iff_alpha`.
- **Parallel velocities (`\label{velparallvett}`–`\label{velparallexpl}`)**:
  `parallelVelConstraint`, `parallelVelPerm`, `parallelVelAlpha`,
  `parallelVelConstraint_iff_crossProduct_zero`, `parallelVelConstraint_iff_explicit`,
  `rank_velJacobian_parallelVelConstraint`.
- **Perpendicular chain and closure (`\label{velperpvett}`–`\label{closure}`)**:
  `perpVelConstraint`, `closureVelConstraint`, `rank_velJacobian_perpVelConstraint`,
  `perpPair_iff_explicit`, `perpVelConstraint_lastEven_iff`,
  `perpVelConstraint_even_closure_iff`, `perpVelConstraint_odd_closure_iff`,
  `printed_even_closure_counterexample`, `planarPerpChain_explicit_z`,
  `planarPerpChain_even_closure`, `planarPerpChain_odd_no_closure`.
- **Nonholonomic pendulum (`\label{dpxy}`–`\label{nhpexpl}`)**: `normalLine`, `intersectionPoint`,
  `intersectionPoint_mem_normalLines`, `intersectionPoint_on_line_iff`, `nonolPendConstraint`,
  `nonolPendConstraint_zero_a_iff`, `nonolPendAlpha`, `nonolPendConstraint_iff_explicit`.
- **Quadratic class**: `sameSpeedQuadCoeff`, `parallelVelQuadCoeff`,
  `perpVelQuadCoeff`, `nonolPendQuadCoeff`, and `Dynamics.quadraticVelConstraint` identifications.

## Source correspondence

`nonolesempi.tex`, Section 2.2 (lines 360–653).

## Formalization Notes

- `nonolesempi.tex:371`: writes $\dot{x}^2 + \dot{y}^2 + \dot{z}^2 - C(t) = 0$ instead of
  $- C^2(t) = 0$ (and line 372 writes $m = 1$ instead of $m = 2$).
- `nonolesempi.tex:423,427`: `\label{samevelexpl}` prints $\dot{y}_7^2$ and $\dot{y}_{2N+1}^2$
  instead of $\dot{q}_7^2$ and $\dot{q}_{2N+1}^2$; repaired in `sameSpeedConstraint_iff_alpha`.
- `nonolesempi.tex:459`: prints $k = 2(N-2)$ instead of $k = 2(N-1)$.
- `nonolesempi.tex:551-556`: closure formulas for even $N \ge 4$ print $\dot{y}_N \dot{z}_{N-1}$
  instead of $\dot{z}_1 \dot{y}_{N-1}$ in both denominators and negate the $\dot{z}_N$ numerator;
  repaired in `perpVelConstraint_even_closure_iff` and refuted in
  `printed_even_closure_counterexample`.
- `nonolesempi.tex:581`: lists $\dot{y}_1$ instead of $\dot{z}_1$ among independent velocities for
  the planar $y = 0$ chain.
-/

public section

namespace Papers.arxiv_2305_17136

open PaperLib.Dynamics
open scoped Matrix

/-! ### Auxiliary coordinate and matrix helpers -/

section Helpers

private lemma full_rank_of_rightInverse {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin m) ℝ) (hBG : B * G = 1) : B.rank = m := by
  refine le_antisymm (by simpa [Fintype.card_fin] using B.rank_le_card_height) ?_
  calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
    _ = (1 : Matrix (Fin m) (Fin m) ℝ).rank := Matrix.rank_one.symm
    _ = (B * G).rank := by rw [hBG]
    _ ≤ B.rank := Matrix.rank_mul_le_left B G

private lemma sq_sub_eq_zero_iff_sqrt {x r : ℝ} :
    r - x ^ 2 = 0 ↔ 0 ≤ r ∧ (x = Real.sqrt r ∨ x = -Real.sqrt r) := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, h⟩ ↦ by rcases h with rfl | rfl <;> simp [Real.sq_sqrt hr]⟩
  have hx : x ^ 2 = r := by linarith
  have hr : 0 ≤ r := by rw [← hx]; exact sq_nonneg x
  exact ⟨hr, sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hx, Real.sq_sqrt hr])⟩

private lemma partialDeriv_sq_coord {d : ℕ} (k j : Fin d) (v : Fin d → ℝ) :
    partialDeriv k (fun v' : Fin d → ℝ ↦ (v' j) ^ 2) v = if k = j then 2 * v j else 0 := by
  have hid : DifferentiableAt ℝ (fun v' : Fin d → ℝ ↦ v' j) v :=
    differentiableAt_pi.mp differentiableAt_id j
  rw [show (fun v' : Fin d → ℝ ↦ (v' j) ^ 2) = fun v' ↦ v' j * v' j from funext fun _ ↦ sq _,
    partialDeriv_mul k hid hid, partialDeriv_coord]
  split_ifs with h <;> [subst h; skip] <;> ring

private lemma partialDeriv_mul_coord {d : ℕ} (k a b : Fin d) (v : Fin d → ℝ) :
    partialDeriv k (fun v' : Fin d → ℝ ↦ v' a * v' b) v =
      (if k = a then v b else 0) + (if k = b then v a else 0) := by
  have h : ∀ i, DifferentiableAt ℝ (fun v' : Fin d → ℝ ↦ v' i) v :=
    fun i ↦ differentiableAt_pi.mp differentiableAt_id i
  rw [partialDeriv_mul k (h a) (h b), partialDeriv_coord, partialDeriv_coord]; split_ifs <;> ring

private lemma fin3_ne_zero_iff_exists {w : Fin 3 → ℝ} : w ≠ 0 ↔ ∃ c : Fin 3, w c ≠ 0 := by
  rw [ne_eq, funext_iff, not_forall]; simp only [Pi.zero_apply]

private lemma cross_zero (u w : Fin 3 → ℝ) : (u ⨯₃ w) 0 = u 1 * w 2 - u 2 * w 1 := by
  simp [cross_apply]

private lemma cross_one (u w : Fin 3 → ℝ) : (u ⨯₃ w) 1 = u 2 * w 0 - u 0 * w 2 := by
  simp [cross_apply]

private lemma cross_two (u w : Fin 3 → ℝ) : (u ⨯₃ w) 2 = u 0 * w 1 - u 1 * w 0 := by
  simp [cross_apply]

private lemma dite_pos_of {P : Prop} [Decidable P] {α : Type*} (a : P → α) (b : ¬P → α)
    (h : P) : (if h' : P then a h' else b h') = a h := dite_eq_left_of_eq_true (eq_true h)

private lemma dite_neg_of {P : Prop} [Decidable P] {α : Type*} (a : P → α) (b : ¬P → α)
    (h : ¬P) : (if h' : P then a h' else b h') = b h := dite_eq_right_of_eq_false (eq_false h)

private def threeMulEquiv (N : ℕ) : Fin N × Fin 3 ≃ Fin (3 * N) where
  toFun p := ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun k := (⟨k.val / 3, by have := k.isLt; omega⟩, ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    rcases p with ⟨i, c⟩; have := i.isLt; have := c.isLt
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)

private lemma sum_fin_three_mul {N : ℕ} (f : Fin (3 * N) → ℝ) :
    (∑ k : Fin (3 * N), f k) = ∑ i : Fin N, ∑ c : Fin 3,
      f ⟨3 * i.val + c.val, by have := i.isLt; have := c.isLt; omega⟩ := by
  rw [← Equiv.sum_comp (threeMulEquiv N) f, Fintype.sum_prod_type]; rfl

private lemma sum_diag_fin3 {N : ℕ} (c : Fin N → ℝ) (v : Fin (3 * N) → ℝ) :
    (∑ r : Fin (3 * N), ∑ s : Fin (3 * N),
      (if r = s then c ⟨r.val / 3, by have := r.isLt; omega⟩ else 0) * v r * v s) =
      ∑ j : Fin N, c j *
        dotProduct ((particleVecEquiv N).symm v j) ((particleVecEquiv N).symm v j) := by
  have hdiag : (∑ r : Fin (3 * N), ∑ s : Fin (3 * N),
      (if r = s then c ⟨r.val / 3, by have := r.isLt; omega⟩ else 0) * v r * v s) =
      ∑ r : Fin (3 * N), c ⟨r.val / 3, by have := r.isLt; omega⟩ * v r ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single r (fun s _ hsr ↦ by simp [hsr.symm])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp; ring
  rw [hdiag, sum_fin_three_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiv : ∀ a : Fin 3,
      (⟨(3 * j.val + a.val) / 3, by have := j.isLt; have := a.isLt; omega⟩ : Fin N) = j :=
    fun a ↦ Fin.ext (by have := a.isLt; dsimp; omega)
  simp only [hdiv, ← Finset.mul_sum, dotProduct, Fin.sum_univ_three,
    particleVecEquiv_symm_apply, ← sq]

private lemma partialDeriv_particle_normSq {N : ℕ} (j : Fin N) (k : Fin (3 * N))
    (v : Fin (3 * N) → ℝ) :
    partialDeriv k (fun v' : Fin (3 * N) → ℝ ↦
      dotProduct ((particleVecEquiv N).symm v' j) ((particleVecEquiv N).symm v' j)) v =
      if k.val / 3 = j.val then 2 * v k else 0 := by
  have hj := j.isLt; have hk := k.isLt
  have hf : (fun v' : Fin (3 * N) → ℝ ↦
      dotProduct ((particleVecEquiv N).symm v' j) ((particleVecEquiv N).symm v' j)) =
      fun v' ↦ ∑ c : Fin 3, v' ⟨3 * j.val + c.val, by have := c.isLt; omega⟩ ^ 2 := by
    ext v'; simp [dotProduct, particleVecEquiv_symm_apply, ← sq]
  have hd : ∀ c : Fin 3, DifferentiableAt ℝ
      (fun v' : Fin (3 * N) → ℝ ↦ v' ⟨3 * j.val + c.val, by have := c.isLt; omega⟩ ^ 2) v :=
    fun c ↦ (differentiableAt_pi.mp differentiableAt_id _).pow 2
  rw [hf, partialDeriv_finset_sum Finset.univ k (fun c _ ↦ hd c)]
  simp only [partialDeriv_sq_coord]
  let c₀ : Fin 3 := ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩
  have h1 : ∀ c : Fin 3, (k = ⟨3 * j.val + c.val, by have := c.isLt; omega⟩) ↔
      (k.val / 3 = j.val ∧ c = c₀) := fun c ↦ by
    have := c.isLt; simp only [Fin.ext_iff, c₀]; omega
  simp_rw [h1]; by_cases hkj : k.val / 3 = j.val
  · simp only [hkj, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single c₀ (fun c _ hne ↦ by simp [hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte, show (⟨3 * j.val + c₀.val, _⟩ : Fin (3 * N)) = k from
      Fin.ext (by dsimp [c₀]; omega)]
  · simp [hkj]

end Helpers

/-! ### Prescribed speed and ellipsoidal velocity constraints -/

section Example1

/-- Prescribed-speed nonholonomic constraint `v₀² + v₁² + v₂² - C(t)² = 0` on `ℝ³`. -/
def constSpeedConstraint (C : ℝ → ℝ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
  fun _ v t ↦ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - (C t) ^ 2
theorem constSpeedConstraint_def (C : ℝ → ℝ) :
    constSpeedConstraint C = fun _ v t ↦ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - (C t) ^ 2 := by rfl
@[simp] theorem constSpeedConstraint_apply (C : ℝ → ℝ) (q v : Fin 3 → ℝ) (t : ℝ) :
    constSpeedConstraint C q v t = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - (C t) ^ 2 := by rfl

/-- Generalized ellipsoidal velocity constraint `a v₀² + b v₁² + c v₂² - C(t)² = 0` on `ℝ³`. -/
def generalEllipsoidVelConstraint (a b c : ℝ) (C : ℝ → ℝ) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
  fun _ v t ↦ a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 - (C t) ^ 2
theorem generalEllipsoidVelConstraint_def (a b c : ℝ) (C : ℝ → ℝ) :
    generalEllipsoidVelConstraint a b c C =
      fun _ v t ↦ a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 - (C t) ^ 2 := by rfl
@[simp] theorem generalEllipsoidVelConstraint_apply (a b c : ℝ) (C : ℝ → ℝ)
    (q v : Fin 3 → ℝ) (t : ℝ) : generalEllipsoidVelConstraint a b c C q v t =
      a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 - (C t) ^ 2 := by rfl

/-- `constSpeedConstraint C` equals `generalEllipsoidVelConstraint 1 1 1 C`. -/
theorem constSpeedConstraint_eq_generalEllipsoidVelConstraint (C : ℝ → ℝ) :
    constSpeedConstraint C = generalEllipsoidVelConstraint 1 1 1 C := by ext q v t; simp

/-- Explicit branch function `s * √(C(t)² - (v₀² + v₁²))` for the prescribed-speed constraint. -/
noncomputable def constSpeedAlpha (s : ℝ) (C : ℝ → ℝ) :
    Fin 1 → (Fin (2 + 1) → ℝ) → (Fin 2 → ℝ) → ℝ → ℝ :=
  fun _ _ v_m t ↦ s * Real.sqrt ((C t) ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2))
theorem constSpeedAlpha_def (s : ℝ) (C : ℝ → ℝ) : constSpeedAlpha s C =
    fun _ _ v_m t ↦ s * Real.sqrt ((C t) ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) := by rfl
@[simp] theorem constSpeedAlpha_apply (s : ℝ) (C : ℝ → ℝ) (ν : Fin 1)
    (q : Fin (2 + 1) → ℝ) (v_m : Fin 2 → ℝ) (t : ℝ) : constSpeedAlpha s C ν q v_m t =
      s * Real.sqrt ((C t) ^ 2 - (v_m 0 ^ 2 + v_m 1 ^ 2)) := by rfl

/-- Equivalence between `constSpeedConstraint C q v t = 0` and `dotProduct v v = (C t) ^ 2`. -/
theorem constSpeedConstraint_iff_dotProduct_eq (C : ℝ → ℝ) (q v : Fin 3 → ℝ) (t : ℝ) :
    constSpeedConstraint C q v t = 0 ↔ dotProduct v v = (C t) ^ 2 := by
  simp only [constSpeedConstraint_apply, dotProduct, Fin.sum_univ_three, ← sq, sub_eq_zero]

/-- When `0 ≤ C t`, `constSpeedConstraint C q v t = 0` iff `√(dotProduct v v) = C t`. -/
theorem constSpeedConstraint_iff_sqrt_dotProduct (C : ℝ → ℝ) (q v : Fin 3 → ℝ) {t : ℝ}
    (hC : 0 ≤ C t) : constSpeedConstraint C q v t = 0 ↔ Real.sqrt (dotProduct v v) = C t := by
  rw [constSpeedConstraint_iff_dotProduct_eq]; refine ⟨fun h ↦ by rw [h, Real.sqrt_sq hC], ?_⟩
  intro h
  have hd : 0 ≤ dotProduct v v := by simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity
  rw [← h, Real.sq_sqrt hd]

/-- Explicit resolution of the prescribed-speed constraint for `v 2`, including necessity of
`0 ≤ (C t) ^ 2 - (v 0 ^ 2 + v 1 ^ 2)`. -/
theorem constSpeedConstraint_iff_explicit (C : ℝ → ℝ) (q v : Fin 3 → ℝ) (t : ℝ) :
    constSpeedConstraint C q v t = 0 ↔ 0 ≤ (C t) ^ 2 - (v 0 ^ 2 + v 1 ^ 2) ∧
      (v 2 = Real.sqrt ((C t) ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) ∨
        v 2 = -Real.sqrt ((C t) ^ 2 - (v 0 ^ 2 + v 1 ^ 2))) := by
  rw [constSpeedConstraint_apply]
  have hrew : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - (C t) ^ 2 = 0 ↔
      ((C t) ^ 2 - (v 0 ^ 2 + v 1 ^ 2)) - v 2 ^ 2 = 0 := by constructor <;> intro h <;> linarith
  rw [hrew, sq_sub_eq_zero_iff_sqrt]

/-- Connection between `constSpeedConstraint` and `Dynamics.explicitConstraint`. -/
theorem constSpeedConstraint_iff_explicitConstraint (C : ℝ → ℝ) (q v : Fin 3 → ℝ) (t : ℝ) :
    constSpeedConstraint C q v t = 0 ↔ 0 ≤ (C t) ^ 2 - (v 0 ^ 2 + v 1 ^ 2) ∧
      (explicitConstraint (constSpeedAlpha 1 C) 0 q v t = 0 ∨
        explicitConstraint (constSpeedAlpha (-1) C) 0 q v t = 0) := by
  rw [constSpeedConstraint_iff_explicit]
  simp only [explicitConstraint_apply, constSpeedAlpha_apply, projFirst_apply, sub_eq_zero,
    one_mul, neg_one_mul]; rfl

/-- Explicit resolution of `generalEllipsoidVelConstraint` for `v 2` when `c ≠ 0`. -/
theorem generalEllipsoidVelConstraint_iff_explicit (a b c : ℝ) (C : ℝ → ℝ) (q v : Fin 3 → ℝ)
    (t : ℝ) (hc : c ≠ 0) :
    generalEllipsoidVelConstraint a b c C q v t = 0 ↔
      0 ≤ ((C t) ^ 2 - (a * v 0 ^ 2 + b * v 1 ^ 2)) / c ∧
        (v 2 = Real.sqrt (((C t) ^ 2 - (a * v 0 ^ 2 + b * v 1 ^ 2)) / c) ∨
          v 2 = -Real.sqrt (((C t) ^ 2 - (a * v 0 ^ 2 + b * v 1 ^ 2)) / c)) := by
  rw [generalEllipsoidVelConstraint_apply]
  have hrew : a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 - (C t) ^ 2 = 0 ↔
      ((C t) ^ 2 - (a * v 0 ^ 2 + b * v 1 ^ 2)) / c - v 2 ^ 2 = 0 := by
    rw [sub_eq_zero, sub_eq_zero, div_eq_iff hc]; constructor <;> intro h <;> linarith
  rw [hrew, sq_sub_eq_zero_iff_sqrt]

/-- Velocity partial derivatives of `constSpeedConstraint C`. -/
theorem velPartial_constSpeedConstraint (C : ℝ → ℝ) (i : Fin 3) (q v : Fin 3 → ℝ) (t : ℝ) :
    velPartial i (constSpeedConstraint C) q v t = 2 * v i := by
  rw [velPartial_apply]
  have hf : (fun v' : Fin 3 → ℝ ↦ constSpeedConstraint C q v' t) =
      fun v' ↦ (v' 0 ^ 2 + v' 1 ^ 2 + v' 2 ^ 2) - (C t) ^ 2 := rfl
  have hd : ∀ j : Fin 3, DifferentiableAt ℝ (fun v' : Fin 3 → ℝ ↦ v' j ^ 2) v :=
    fun j ↦ (differentiableAt_pi.mp differentiableAt_id j).pow 2
  rw [hf, partialDeriv_sub i (((hd 0).fun_add (hd 1)).fun_add (hd 2)) (differentiableAt_const _),
    partialDeriv_add i ((hd 0).fun_add (hd 1)) (hd 2), partialDeriv_add i (hd 0) (hd 1),
    partialDeriv_const, sub_zero, partialDeriv_sq_coord, partialDeriv_sq_coord,
    partialDeriv_sq_coord]; fin_cases i <;> simp

/-- Full rank `1` of the velocity Jacobian of `constSpeedConstraint C` whenever `v ≠ 0`. -/
theorem rank_velJacobian_constSpeedConstraint (C : ℝ → ℝ) {q v : Fin 3 → ℝ} {t : ℝ}
    (hv : v ≠ 0) : (velJacobian (fun _ : Fin 1 ↦ constSpeedConstraint C) q v t).rank = 1 := by
  obtain ⟨i, hi⟩ := fin3_ne_zero_iff_exists.mp hv
  let G : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = i then (2 * v i)⁻¹ else 0
  refine full_rank_of_rightInverse _ G ?_
  ext ν μ; obtain rfl := Subsingleton.elim ν 0; obtain rfl := Subsingleton.elim μ 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq]
  simp only [velJacobian_apply, velPartial_constSpeedConstraint, G, Matrix.of_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero hi)

/-- Regularity `IsRegularConstraint` of `constSpeedConstraint C` whenever `v ≠ 0`. -/
theorem isRegularConstraint_constSpeedConstraint (C : ℝ → ℝ) {q v : Fin 3 → ℝ} {t : ℝ}
    (hv : v ≠ 0) : IsRegularConstraint (fun _ : Fin 1 ↦ constSpeedConstraint C) q v t :=
  isRegularConstraint_iff.mpr (rank_velJacobian_constSpeedConstraint C hv)

end Example1

/-! ### Equal velocity magnitudes for `N` particles -/

section Example2

/-- Equal-speed constraints `‖Ṗ₀‖² - ‖Ṗ_{i+1}‖² = 0` for `i : Fin (N - 1)`. -/
def sameSpeedConstraint (N : ℕ) :
    Fin (N - 1) → (Fin (3 * N) → ℝ) → (Fin (3 * N) → ℝ) → ℝ → ℝ :=
  fun i _ v _ ↦ let V := (particleVecEquiv N).symm v
    dotProduct (V ⟨0, by have := i.isLt; omega⟩) (V ⟨0, by have := i.isLt; omega⟩) -
      dotProduct (V ⟨i.val + 1, by have := i.isLt; omega⟩)
        (V ⟨i.val + 1, by have := i.isLt; omega⟩)
theorem sameSpeedConstraint_def (N : ℕ) : sameSpeedConstraint N = fun i _ v _ ↦
    let V := (particleVecEquiv N).symm v
    dotProduct (V ⟨0, by have := i.isLt; omega⟩) (V ⟨0, by have := i.isLt; omega⟩) -
      dotProduct (V ⟨i.val + 1, by have := i.isLt; omega⟩)
        (V ⟨i.val + 1, by have := i.isLt; omega⟩) := by rfl
@[simp] theorem sameSpeedConstraint_apply (N : ℕ) (i : Fin (N - 1)) (q v : Fin (3 * N) → ℝ)
    (t : ℝ) : sameSpeedConstraint N i q v t =
      dotProduct ((particleVecEquiv N).symm v ⟨0, by have := i.isLt; omega⟩)
        ((particleVecEquiv N).symm v ⟨0, by have := i.isLt; omega⟩) -
      dotProduct ((particleVecEquiv N).symm v ⟨i.val + 1, by have := i.isLt; omega⟩)
        ((particleVecEquiv N).symm v ⟨i.val + 1, by have := i.isLt; omega⟩) := by rfl

/-- All `N - 1` equal-speed equations hold iff all particles have the same squared speed. -/
theorem sameSpeedConstraint_iff_forall_dotProduct {N : ℕ} (hN : 1 ≤ N)
    (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    (∀ i : Fin (N - 1), sameSpeedConstraint N i q v t = 0) ↔
      ∀ j : Fin N, dotProduct ((particleVecEquiv N).symm v j) ((particleVecEquiv N).symm v j) =
        dotProduct ((particleVecEquiv N).symm v ⟨0, by omega⟩)
          ((particleVecEquiv N).symm v ⟨0, by omega⟩) := by
  refine ⟨fun h j ↦ ?_, fun h i ↦ by
    have hi := i.isLt; rw [sameSpeedConstraint_apply, h ⟨i.val + 1, by omega⟩, sub_self]⟩
  by_cases hj : j.val = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj]
  · have hjlt := j.isLt; have hi := h ⟨j.val - 1, by omega⟩
    rw [sameSpeedConstraint_apply, sub_eq_zero] at hi
    have heq : (⟨(⟨j.val - 1, by omega⟩ : Fin (N - 1)).val + 1, by omega⟩ : Fin N) = j :=
      Fin.ext (by dsimp; omega)
    rw [← heq]; exact hi.symm

/-- Coordinate permutation sending `(ẋ₁, ẏ₁, ż₁, ẋ₂, ẏ₂, ..., ẋ_N, ẏ_N, ż₂, ..., ż_N)` to
ambient particle coordinates `(ẋ₁, ẏ₁, ż₁, ..., ẋ_N, ẏ_N, ż_N)`. -/
def sameSpeedPerm (N : ℕ) : Equiv.Perm (Fin (3 * N)) where
  toFun r := ⟨if r.val < 3 then r.val
    else if r.val < 2 * N + 1 then 3 * ((r.val - 3) / 2 + 1) + (r.val - 3) % 2
    else 3 * (r.val - (2 * N + 1) + 1) + 2, by have := r.isLt; split_ifs <;> omega⟩
  invFun k := ⟨if k.val < 3 then k.val
    else if k.val % 3 = 2 then 2 * N + k.val / 3
    else 3 + 2 * (k.val / 3 - 1) + k.val % 3, by have := k.isLt; split_ifs <;> omega⟩
  left_inv r := Fin.ext (by have := r.isLt; dsimp; split_ifs <;> omega)
  right_inv k := Fin.ext (by have := k.isLt; dsimp; split_ifs <;> omega)

theorem sameSpeedPerm_def (N : ℕ) (r : Fin (3 * N)) : (sameSpeedPerm N r).val =
    if r.val < 3 then r.val else if r.val < 2 * N + 1 then
      3 * ((r.val - 3) / 2 + 1) + (r.val - 3) % 2 else 3 * (r.val - (2 * N + 1) + 1) + 2 := by
  rfl
@[simp] theorem sameSpeedPerm_apply (N : ℕ) (r : Fin (3 * N)) : (sameSpeedPerm N r).val =
    if r.val < 3 then r.val else if r.val < 2 * N + 1 then
      3 * ((r.val - 3) / 2 + 1) + (r.val - 3) % 2 else 3 * (r.val - (2 * N + 1) + 1) + 2 := by
  rfl

theorem sameSpeedPerm_lt_three {N : ℕ} (r : Fin (3 * N)) (hr : r.val < 3) :
    sameSpeedPerm N r = ⟨r.val, r.isLt⟩ := by ext; simp [sameSpeedPerm_apply, hr]

theorem sameSpeedPerm_ind_x {N : ℕ} (i : Fin (N - 1)) :
    sameSpeedPerm N ⟨2 * i.val + 3, by have := i.isLt; omega⟩ =
      ⟨3 * (i.val + 1), by have := i.isLt; omega⟩ := by
  have hi := i.isLt; ext; rw [sameSpeedPerm_apply]; dsimp; split_ifs <;> omega

theorem sameSpeedPerm_ind_y {N : ℕ} (i : Fin (N - 1)) :
    sameSpeedPerm N ⟨2 * i.val + 4, by have := i.isLt; omega⟩ =
      ⟨3 * (i.val + 1) + 1, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; ext; rw [sameSpeedPerm_apply]; dsimp; split_ifs <;> omega

theorem sameSpeedPerm_dep_z {N : ℕ} (i : Fin (N - 1)) :
    sameSpeedPerm N ⟨2 * N + 1 + i.val, by have := i.isLt; omega⟩ =
      ⟨3 * (i.val + 1) + 2, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; ext; rw [sameSpeedPerm_apply]; dsimp; split_ifs <;> omega

/-- Explicit resolution branch `αᵢ` for the equal-speed constraints. -/
noncomputable def sameSpeedAlpha (N : ℕ) (s : Fin (N - 1) → ℝ) :
    Fin (N - 1) → (Fin (2 * N + 1 + (N - 1)) → ℝ) → (Fin (2 * N + 1) → ℝ) → ℝ → ℝ :=
  fun i _ v_m _ ↦ s i * Real.sqrt
    ((v_m ⟨0, by have := i.isLt; omega⟩) ^ 2 + (v_m ⟨1, by have := i.isLt; omega⟩) ^ 2 +
      (v_m ⟨2, by have := i.isLt; omega⟩) ^ 2 -
      ((v_m ⟨2 * i.val + 3, by have := i.isLt; omega⟩) ^ 2 +
        (v_m ⟨2 * i.val + 4, by have := i.isLt; omega⟩) ^ 2))
theorem sameSpeedAlpha_def (N : ℕ) (s : Fin (N - 1) → ℝ) : sameSpeedAlpha N s = fun i _ v_m _ ↦
    s i * Real.sqrt ((v_m ⟨0, by have := i.isLt; omega⟩) ^ 2 +
      (v_m ⟨1, by have := i.isLt; omega⟩) ^ 2 + (v_m ⟨2, by have := i.isLt; omega⟩) ^ 2 -
      ((v_m ⟨2 * i.val + 3, by have := i.isLt; omega⟩) ^ 2 +
        (v_m ⟨2 * i.val + 4, by have := i.isLt; omega⟩) ^ 2)) := by rfl
@[simp] theorem sameSpeedAlpha_apply (N : ℕ) (s : Fin (N - 1) → ℝ) (i : Fin (N - 1))
    (q : Fin (2 * N + 1 + (N - 1)) → ℝ) (v_m : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    sameSpeedAlpha N s i q v_m t = s i * Real.sqrt
      ((v_m ⟨0, by have := i.isLt; omega⟩) ^ 2 + (v_m ⟨1, by have := i.isLt; omega⟩) ^ 2 +
        (v_m ⟨2, by have := i.isLt; omega⟩) ^ 2 -
        ((v_m ⟨2 * i.val + 3, by have := i.isLt; omega⟩) ^ 2 +
          (v_m ⟨2 * i.val + 4, by have := i.isLt; omega⟩) ^ 2)) := by rfl

/-- Velocity partial derivative of `sameSpeedConstraint N i` wrt ambient coordinate `k`. -/
theorem velPartial_sameSpeedConstraint (N : ℕ) (i : Fin (N - 1)) (k : Fin (3 * N))
    (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    velPartial k (sameSpeedConstraint N i) q v t =
      if k.val < 3 then 2 * v k else if k.val / 3 = i.val + 1 then -2 * v k else 0 := by
  have hi := i.isLt; have hk := k.isLt; rw [velPartial_apply]
  have hf : (fun v' : Fin (3 * N) → ℝ ↦ sameSpeedConstraint N i q v' t) = fun v' ↦
      dotProduct ((particleVecEquiv N).symm v' ⟨0, by omega⟩)
        ((particleVecEquiv N).symm v' ⟨0, by omega⟩) -
      dotProduct ((particleVecEquiv N).symm v' ⟨i.val + 1, by omega⟩)
        ((particleVecEquiv N).symm v' ⟨i.val + 1, by omega⟩) := rfl
  have hd : ∀ j : Fin N, DifferentiableAt ℝ (fun v' : Fin (3 * N) → ℝ ↦
      dotProduct ((particleVecEquiv N).symm v' j)
        ((particleVecEquiv N).symm v' j)) v := fun j ↦ by
    have hsum : (fun v' : Fin (3 * N) → ℝ ↦
        dotProduct ((particleVecEquiv N).symm v' j) ((particleVecEquiv N).symm v' j)) =
        fun v' ↦ ∑ c : Fin 3,
          v' ⟨3 * j.val + c.val, by have := j.isLt; have := c.isLt; omega⟩ ^ 2 := by
      ext v'; simp [dotProduct, particleVecEquiv_symm_apply, ← sq]
    rw [hsum]
    exact DifferentiableAt.fun_sum fun c _ ↦ (differentiableAt_pi.mp differentiableAt_id _).pow 2
  rw [hf, partialDeriv_sub k (hd ⟨0, by omega⟩) (hd ⟨i.val + 1, by omega⟩),
    partialDeriv_particle_normSq, partialDeriv_particle_normSq]
  have hlt3 : k.val < 3 ↔ k.val / 3 = 0 := by omega
  by_cases h0 : k.val < 3
  · simp [h0, hlt3.mp h0]
  · have h0' : k.val / 3 ≠ 0 := by omega
    simp only [h0, ↓reduceIte, h0', zero_sub]; split_ifs <;> ring

/-- Full rank `N - 1` of `velJacobian (sameSpeedConstraint N)` whenever every velocity
`Ṗ_{i+1}` (`i : Fin (N - 1)`) is nonzero. -/
theorem rank_velJacobian_sameSpeedConstraint (N : ℕ) (q v : Fin (3 * N) → ℝ) (t : ℝ)
    (hv : ∀ i : Fin (N - 1),
      (particleVecEquiv N).symm v ⟨i.val + 1, by have := i.isLt; omega⟩ ≠ 0) :
    (velJacobian (sameSpeedConstraint N) q v t).rank = N - 1 := by
  choose c hc using fun i : Fin (N - 1) ↦ fin3_ne_zero_iff_exists.mp (hv i)
  let G : Matrix (Fin (3 * N)) (Fin (N - 1)) ℝ := Matrix.of fun k j ↦
    if k.val = 3 * (j.val + 1) + (c j).val then
      (-2 * v ⟨3 * (j.val + 1) + (c j).val, by have := j.isLt; have := (c j).isLt; omega⟩)⁻¹
    else 0
  refine full_rank_of_rightInverse _ G ?_
  ext i j; have hi := i.isLt; have hj := j.isLt; have hc_lt := (c j).isLt
  let idx : Fin (3 * N) := ⟨3 * (j.val + 1) + (c j).val, by omega⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single idx
    (fun k _ hki ↦ by
      have hne : k.val ≠ 3 * (j.val + 1) + (c j).val := fun h ↦ hki (Fin.ext h); simp [G, hne])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hG : G idx j = (-2 * v idx)⁻¹ := by simp [G, idx]
  rw [hG, velJacobian_apply, velPartial_sameSpeedConstraint]
  have hdiv : idx.val / 3 = j.val + 1 := by dsimp [idx]; omega
  have hnot : ¬idx.val < 3 := by dsimp [idx]; omega
  by_cases hij : i = j
  · subst hij; have hvi : v idx ≠ 0 := by simpa [particleVecEquiv_symm_apply, idx] using hc i
    simp only [hnot, ↓reduceIte, hdiv, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (mul_ne_zero (by norm_num) hvi)
  · have hndiv : idx.val / 3 ≠ i.val + 1 := by rw [hdiv]; exact fun h ↦ hij (Fin.ext (by omega))
    simp only [hnot, ↓reduceIte, hndiv, zero_mul, Matrix.one_apply_ne hij]

/-- On the equal-speed locus, non-nullity of `Ṗ₀ ≠ 0` implies full rank `N - 1`. -/
theorem rank_velJacobian_sameSpeedConstraint_of_constraint {N : ℕ} (hN : 1 ≤ N)
    {q v : Fin (3 * N) → ℝ} {t : ℝ} (hcons : ∀ i : Fin (N - 1), sameSpeedConstraint N i q v t = 0)
    (hv0 : (particleVecEquiv N).symm v ⟨0, by omega⟩ ≠ 0) :
    (velJacobian (sameSpeedConstraint N) q v t).rank = N - 1 := by
  refine rank_velJacobian_sameSpeedConstraint N q v t fun i hzero ↦ hv0 ?_
  have hi := hcons i; rw [sameSpeedConstraint_apply, hzero, dotProduct_zero, sub_zero] at hi
  ext c
  have hsum : ∑ a : Fin 3, ((particleVecEquiv N).symm v ⟨0, by omega⟩ a) ^ 2 = 0 := by
    simpa [dotProduct, ← sq] using hi
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ sq_nonneg _).mp hsum c
    (Finset.mem_univ c))

/-- Explicit resolution of `sameSpeedConstraint` under `sameSpeedPerm` into `sameSpeedAlpha`. -/
theorem sameSpeedConstraint_iff_alpha {N : ℕ} (hN : 1 ≤ N)
    (hdim : 2 * N + 1 + (N - 1) = 3 * N) (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    let w : Fin (2 * N + 1 + (N - 1)) → ℝ := fun r ↦ v (sameSpeedPerm N (Fin.cast hdim r))
    let q' : Fin (2 * N + 1 + (N - 1)) → ℝ := fun r ↦ q (sameSpeedPerm N (Fin.cast hdim r))
    (∀ i : Fin (N - 1), sameSpeedConstraint N i q v t = 0) ↔
      ∀ i : Fin (N - 1),
        0 ≤ (w ⟨0, by omega⟩) ^ 2 + (w ⟨1, by omega⟩) ^ 2 + (w ⟨2, by omega⟩) ^ 2 -
              ((w ⟨2 * i.val + 3, by have := i.isLt; omega⟩) ^ 2 +
                (w ⟨2 * i.val + 4, by have := i.isLt; omega⟩) ^ 2) ∧
          (explicitConstraint (sameSpeedAlpha N (fun _ ↦ 1)) i q' w t = 0 ∨
            explicitConstraint (sameSpeedAlpha N (fun _ ↦ -1)) i q' w t = 0) := by
  intro w q'; refine forall_congr' fun i ↦ ?_; have hi := i.isLt
  have hbase : ∀ (k : ℕ) (hk1 : k < 2 * N + 1 + (N - 1)) (hk2 : k < 3 * N), k < 3 →
      w ⟨k, hk1⟩ = v ⟨k, hk2⟩ := fun k hk1 hk2 hk3 ↦
    congrArg v (sameSpeedPerm_lt_three ⟨k, hk2⟩ hk3)
  have hw0 := hbase 0 (by omega) (by omega) (by decide)
  have hw1 := hbase 1 (by omega) (by omega) (by decide)
  have hw2 := hbase 2 (by omega) (by omega) (by decide)
  have hwx : w ⟨2 * i.val + 3, by omega⟩ = v ⟨3 * (i.val + 1), by omega⟩ :=
    congrArg v (sameSpeedPerm_ind_x i)
  have hwy : w ⟨2 * i.val + 4, by omega⟩ = v ⟨3 * (i.val + 1) + 1, by omega⟩ :=
    congrArg v (sameSpeedPerm_ind_y i)
  have hwz : w (Fin.natAdd (2 * N + 1) i) = v ⟨3 * (i.val + 1) + 2, by omega⟩ :=
    congrArg v (sameSpeedPerm_dep_z i)
  simp only [sameSpeedConstraint_apply, dotProduct, Fin.sum_univ_three,
    particleVecEquiv_symm_apply, explicitConstraint_apply, sameSpeedAlpha_apply,
    projFirst_apply, Fin.castAdd_mk, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, zero_add,
    add_zero, hw0, hw1, hw2, hwx, hwy, hwz, one_mul, neg_one_mul, sub_eq_zero, ← sq]
  have hrew : v ⟨0, by omega⟩ ^ 2 + v ⟨1, by omega⟩ ^ 2 + v ⟨2, by omega⟩ ^ 2 =
        v ⟨3 * (i.val + 1), by omega⟩ ^ 2 + v ⟨3 * (i.val + 1) + 1, by omega⟩ ^ 2 +
          v ⟨3 * (i.val + 1) + 2, by omega⟩ ^ 2 ↔
      (v ⟨0, by omega⟩ ^ 2 + v ⟨1, by omega⟩ ^ 2 + v ⟨2, by omega⟩ ^ 2 -
        (v ⟨3 * (i.val + 1), by omega⟩ ^ 2 + v ⟨3 * (i.val + 1) + 1, by omega⟩ ^ 2)) -
        v ⟨3 * (i.val + 1) + 2, by omega⟩ ^ 2 = 0 := by constructor <;> intro h <;> linarith
  exact hrew.trans sq_sub_eq_zero_iff_sqrt

end Example2

/-! ### Parallel velocities for `N` particles -/

section Example3

/-- Parallel-velocity constraints `ẋ₀ ẏ_{i+1} - ẋ_{i+1} ẏ₀ = 0` and
`ẋ₀ ż_{i+1} - ẋ_{i+1} ż₀ = 0` for `2 * (N - 1)` indices. -/
def parallelVelConstraint (N : ℕ) :
    Fin (2 * (N - 1)) → (Fin (3 * N) → ℝ) → (Fin (3 * N) → ℝ) → ℝ → ℝ :=
  fun ν _ v _ ↦ let V := (particleVecEquiv N).symm v
    if hν : ν.val < N - 1 then
      V ⟨0, by have := ν.isLt; omega⟩ 0 * V ⟨ν.val + 1, by have := ν.isLt; omega⟩ 1 -
        V ⟨ν.val + 1, by have := ν.isLt; omega⟩ 0 * V ⟨0, by have := ν.isLt; omega⟩ 1
    else V ⟨0, by have := ν.isLt; omega⟩ 0 *
        V ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ 2 -
      V ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ 0 * V ⟨0, by have := ν.isLt; omega⟩ 2
theorem parallelVelConstraint_def (N : ℕ) : parallelVelConstraint N = fun ν _ v _ ↦
    let V := (particleVecEquiv N).symm v
    if hν : ν.val < N - 1 then
      V ⟨0, by have := ν.isLt; omega⟩ 0 * V ⟨ν.val + 1, by have := ν.isLt; omega⟩ 1 -
        V ⟨ν.val + 1, by have := ν.isLt; omega⟩ 0 * V ⟨0, by have := ν.isLt; omega⟩ 1
    else V ⟨0, by have := ν.isLt; omega⟩ 0 *
        V ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ 2 -
      V ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ 0 * V ⟨0, by have := ν.isLt; omega⟩ 2 :=
  by rfl
@[simp] theorem parallelVelConstraint_apply (N : ℕ) (ν : Fin (2 * (N - 1)))
    (q v : Fin (3 * N) → ℝ) (t : ℝ) : parallelVelConstraint N ν q v t =
      if hν : ν.val < N - 1 then
        (particleVecEquiv N).symm v ⟨0, by have := ν.isLt; omega⟩ 0 *
          (particleVecEquiv N).symm v ⟨ν.val + 1, by have := ν.isLt; omega⟩ 1 -
        (particleVecEquiv N).symm v ⟨ν.val + 1, by have := ν.isLt; omega⟩ 0 *
          (particleVecEquiv N).symm v ⟨0, by have := ν.isLt; omega⟩ 1
      else (particleVecEquiv N).symm v ⟨0, by have := ν.isLt; omega⟩ 0 *
          (particleVecEquiv N).symm v ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ 2 -
        (particleVecEquiv N).symm v ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ 0 *
          (particleVecEquiv N).symm v ⟨0, by have := ν.isLt; omega⟩ 2 := by rfl

theorem parallelVelConstraint_apply_left {N : ℕ} {ν : Fin (2 * (N - 1))} (hν : ν.val < N - 1)
    (q v : Fin (3 * N) → ℝ) (t : ℝ) : parallelVelConstraint N ν q v t =
      (particleVecEquiv N).symm v ⟨0, by have := ν.isLt; omega⟩ 0 *
        (particleVecEquiv N).symm v ⟨ν.val + 1, by have := ν.isLt; omega⟩ 1 -
      (particleVecEquiv N).symm v ⟨ν.val + 1, by have := ν.isLt; omega⟩ 0 *
        (particleVecEquiv N).symm v ⟨0, by have := ν.isLt; omega⟩ 1 := by
  simp [parallelVelConstraint_apply, hν]

theorem parallelVelConstraint_apply_right {N : ℕ} {ν : Fin (2 * (N - 1))}
    (hν : N - 1 ≤ ν.val) (q v : Fin (3 * N) → ℝ) (t : ℝ) : parallelVelConstraint N ν q v t =
      (particleVecEquiv N).symm v ⟨0, by have := ν.isLt; omega⟩ 0 *
        (particleVecEquiv N).symm v ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ 2 -
      (particleVecEquiv N).symm v ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ 0 *
        (particleVecEquiv N).symm v ⟨0, by have := ν.isLt; omega⟩ 2 := by
  simp [parallelVelConstraint_apply, not_lt.mpr hν]

/-- Whenever `ẋ₀ ≠ 0`, the `2 * (N - 1)` conditions `parallelVelConstraint N` are equivalent to
vanishing of all 3D cross products `Ṗ₀ ×₃ Ṗ_{i+1} = 0`. -/
theorem parallelVelConstraint_iff_crossProduct_zero {N : ℕ} (hN : 1 ≤ N)
    {q v : Fin (3 * N) → ℝ} {t : ℝ}
    (hx0 : (particleVecEquiv N).symm v ⟨0, by omega⟩ 0 ≠ 0) :
    (∀ ν : Fin (2 * (N - 1)), parallelVelConstraint N ν q v t = 0) ↔
      ∀ i : Fin (N - 1), (particleVecEquiv N).symm v ⟨0, by omega⟩ ⨯₃
        (particleVecEquiv N).symm v ⟨i.val + 1, by have := i.isLt; omega⟩ = 0 := by
  let V := (particleVecEquiv N).symm v; let V0 := V ⟨0, by omega⟩; constructor
  · intro h i; have hi := i.isLt
    have h1 := h ⟨i.val, by omega⟩; have h2 := h ⟨N - 1 + i.val, by omega⟩
    rw [parallelVelConstraint_apply_left (by dsimp; omega)] at h1
    rw [parallelVelConstraint_apply_right (by dsimp; omega)] at h2; dsimp only at h1 h2
    have h2' : V0 0 * V ⟨i.val + 1, by omega⟩ 2 - V ⟨i.val + 1, by omega⟩ 0 * V0 2 = 0 := by
      have hid : (⟨N - 1 + i.val - (N - 1) + 1, by omega⟩ : Fin N) = ⟨i.val + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hid] at h2
    ext c; fin_cases c <;> simp only [Pi.zero_apply]
    · change (V0 ⨯₃ V ⟨i.val + 1, by omega⟩) 0 = 0; rw [cross_zero]
      have hmul : V0 0 * (V0 1 * V ⟨i.val + 1, by omega⟩ 2 -
          V0 2 * V ⟨i.val + 1, by omega⟩ 1) = 0 := by linear_combination V0 1 * h2' - V0 2 * h1
      exact (mul_eq_zero.mp hmul).resolve_left hx0
    · change (V0 ⨯₃ V ⟨i.val + 1, by omega⟩) 1 = 0; rw [cross_one]; linarith [h2']
    · change (V0 ⨯₃ V ⟨i.val + 1, by omega⟩) 2 = 0; rw [cross_two]; linarith [h1]
  · intro h ν; have hνlt := ν.isLt; by_cases hν : ν.val < N - 1
    · rw [parallelVelConstraint_apply_left hν]
      have hc := congrFun (h ⟨ν.val, hν⟩) 2; rw [cross_two, Pi.zero_apply] at hc
      dsimp at hc; linarith [hc]
    · rw [parallelVelConstraint_apply_right (by omega)]
      have hc := congrFun (h ⟨ν.val - (N - 1), by omega⟩) 1
      rw [cross_one, Pi.zero_apply] at hc; dsimp at hc; linarith [hc]

private def parTo (N r : ℕ) : ℕ :=
  if r < N then 3 * r else if r = N then 1 else if r = N + 1 then 2
  else if r < 2 * N + 1 then 3 * (r - (N + 2) + 1) + 1 else 3 * (r - (2 * N + 1) + 1) + 2

private def parInv (N k : ℕ) : ℕ :=
  if k % 3 = 0 then k / 3 else if k = 1 then N else if k = 2 then N + 1
  else if k % 3 = 1 then N + 1 + k / 3 else 2 * N + k / 3

private lemma parTo_lt {N r : ℕ} (hr : r < 3 * N) : parTo N r < 3 * N := by
  dsimp [parTo]; split_ifs <;> omega

private lemma parInv_lt {N k : ℕ} (hk : k < 3 * N) : parInv N k < 3 * N := by
  dsimp [parInv]; split_ifs <;> omega

private lemma parInv_parTo {N r : ℕ} (hr : r < 3 * N) : parInv N (parTo N r) = r := by
  by_cases h1 : r < N
  · have h : parTo N r = 3 * r := by dsimp [parTo]; rw [ite_eq_left h1]
    rw [h]; dsimp [parInv]; rw [ite_eq_left (by omega)]; omega
  · by_cases h2 : r = N
    · subst r; have h : parTo N N = 1 := by
        dsimp [parTo]; rw [ite_eq_right (Nat.lt_irrefl N), ite_eq_left rfl]
      rw [h]; rfl
    · by_cases h3 : r = N + 1
      · subst r; have h : parTo N (N + 1) = 2 := by
          dsimp [parTo]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        rw [h]; rfl
      · by_cases h4 : r < 2 * N + 1
        · have h : parTo N r = 3 * (r - (N + 2) + 1) + 1 := by
            dsimp [parTo]; split_ifs; omega
          rw [h]; dsimp [parInv]; split_ifs <;> omega
        · have h : parTo N r = 3 * (r - (2 * N + 1) + 1) + 2 := by
            dsimp [parTo]; split_ifs; omega
          rw [h]; dsimp [parInv]; split_ifs <;> omega

private lemma parTo_parInv {N k : ℕ} (hk : k < 3 * N) : parTo N (parInv N k) = k := by
  by_cases h1 : k % 3 = 0
  · have h : parInv N k = k / 3 := by dsimp [parInv]; rw [ite_eq_left h1]
    rw [h]; dsimp [parTo]; rw [ite_eq_left (by omega)]; omega
  · by_cases h2 : k = 1
    · subst h2; have h : parInv N 1 = N := rfl
      rw [h]; dsimp [parTo]; rw [ite_eq_right (Nat.lt_irrefl N), ite_eq_left rfl]
    · by_cases h3 : k = 2
      · subst h3; have h : parInv N 2 = N + 1 := rfl
        rw [h]; dsimp [parTo]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl]
      · by_cases h4 : k % 3 = 1
        · have h : parInv N k = N + 1 + k / 3 := by
            dsimp [parInv]; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
          rw [h]; dsimp [parTo]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]; omega
        · have h : parInv N k = 2 * N + k / 3 := by
            dsimp [parInv]
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
          rw [h]; dsimp [parTo]; rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- Coordinate permutation sending `(ẋ₁, ..., ẋ_N, ẏ₁, ż₁, ẏ₂, ..., ẏ_N, ż₂, ..., ż_N)` to
ambient coordinates `(ẋ₁, ẏ₁, ż₁, ..., ẋ_N, ẏ_N, ż_N)`. -/
def parallelVelPerm (N : ℕ) : Equiv.Perm (Fin (3 * N)) where
  toFun r := ⟨parTo N r.val, parTo_lt r.isLt⟩
  invFun k := ⟨parInv N k.val, parInv_lt k.isLt⟩
  left_inv r := Fin.ext (parInv_parTo r.isLt)
  right_inv k := Fin.ext (parTo_parInv k.isLt)

theorem parallelVelPerm_def (N : ℕ) (r : Fin (3 * N)) :
    (parallelVelPerm N r).val = if r.val < N then 3 * r.val else if r.val = N then 1
      else if r.val = N + 1 then 2 else if r.val < 2 * N + 1 then 3 * (r.val - (N + 2) + 1) + 1
      else 3 * (r.val - (2 * N + 1) + 1) + 2 := by rfl
@[simp] theorem parallelVelPerm_apply (N : ℕ) (r : Fin (3 * N)) :
    (parallelVelPerm N r).val = if r.val < N then 3 * r.val else if r.val = N then 1
      else if r.val = N + 1 then 2 else if r.val < 2 * N + 1 then 3 * (r.val - (N + 2) + 1) + 1
      else 3 * (r.val - (2 * N + 1) + 1) + 2 := by rfl

theorem parallelVelPerm_x {N : ℕ} (i : Fin N) :
    parallelVelPerm N ⟨i.val, by have := i.isLt; omega⟩ =
      ⟨3 * i.val, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; ext; rw [parallelVelPerm_apply]; dsimp; rw [ite_eq_left hi]

theorem parallelVelPerm_y0 {N : ℕ} (hN : 1 ≤ N) :
    parallelVelPerm N ⟨N, by omega⟩ = ⟨1, by omega⟩ := by
  ext; rw [parallelVelPerm_apply]; dsimp; rw [ite_eq_right (Nat.lt_irrefl N), ite_eq_left rfl]

theorem parallelVelPerm_z0 {N : ℕ} (hN : 1 ≤ N) :
    parallelVelPerm N ⟨N + 1, by omega⟩ = ⟨2, by omega⟩ := by
  ext; rw [parallelVelPerm_apply]; dsimp
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem parallelVelPerm_y {N : ℕ} (i : Fin (N - 1)) :
    parallelVelPerm N ⟨N + 2 + i.val, by have := i.isLt; omega⟩ =
      ⟨3 * (i.val + 1) + 1, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; ext; rw [parallelVelPerm_apply]; dsimp; split_ifs <;> omega

theorem parallelVelPerm_z {N : ℕ} (i : Fin (N - 1)) :
    parallelVelPerm N ⟨N + 2 + (N - 1 + i.val), by have := i.isLt; omega⟩ =
      ⟨3 * (i.val + 1) + 2, by have := i.isLt; omega⟩ := by
  have hi := i.isLt; ext; rw [parallelVelPerm_apply]; dsimp; split_ifs <;> omega

/-- Explicit linear-in-`ẋ` formulas for the dependent velocities `(ẏ₂,...,ẏ_N, ż₂,...,ż_N)`
in the parallel-velocity constraint system. -/
noncomputable def parallelVelAlpha (N : ℕ) :
    Fin (2 * (N - 1)) → (Fin (N + 2 + 2 * (N - 1)) → ℝ) → (Fin (N + 2) → ℝ) → ℝ → ℝ :=
  fun ν _ v_m _ ↦ if hν : ν.val < N - 1 then
      (v_m ⟨N, by have := ν.isLt; omega⟩ / v_m ⟨0, by have := ν.isLt; omega⟩) *
        v_m ⟨ν.val + 1, by have := ν.isLt; omega⟩
    else (v_m ⟨N + 1, by have := ν.isLt; omega⟩ / v_m ⟨0, by have := ν.isLt; omega⟩) *
      v_m ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩
theorem parallelVelAlpha_def (N : ℕ) : parallelVelAlpha N = fun ν _ v_m _ ↦
    if hν : ν.val < N - 1 then
      (v_m ⟨N, by have := ν.isLt; omega⟩ / v_m ⟨0, by have := ν.isLt; omega⟩) *
        v_m ⟨ν.val + 1, by have := ν.isLt; omega⟩
    else (v_m ⟨N + 1, by have := ν.isLt; omega⟩ / v_m ⟨0, by have := ν.isLt; omega⟩) *
      v_m ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ := by rfl
@[simp] theorem parallelVelAlpha_apply (N : ℕ) (ν : Fin (2 * (N - 1)))
    (q : Fin (N + 2 + 2 * (N - 1)) → ℝ) (v_m : Fin (N + 2) → ℝ) (t : ℝ) :
    parallelVelAlpha N ν q v_m t = if hν : ν.val < N - 1 then
        (v_m ⟨N, by have := ν.isLt; omega⟩ / v_m ⟨0, by have := ν.isLt; omega⟩) *
          v_m ⟨ν.val + 1, by have := ν.isLt; omega⟩
      else (v_m ⟨N + 1, by have := ν.isLt; omega⟩ / v_m ⟨0, by have := ν.isLt; omega⟩) *
        v_m ⟨ν.val - (N - 1) + 1, by have := ν.isLt; omega⟩ := by rfl

/-- Explicit resolution of `parallelVelConstraint N` under `parallelVelPerm N` when `ẋ₀ ≠ 0`. -/
theorem parallelVelConstraint_iff_explicit {N : ℕ} (hN : 1 ≤ N)
    (hdim : N + 2 + 2 * (N - 1) = 3 * N) (q v : Fin (3 * N) → ℝ) (t : ℝ)
    (hx0 : v ⟨0, by omega⟩ ≠ 0) :
    let w : Fin (N + 2 + 2 * (N - 1)) → ℝ := fun r ↦ v (parallelVelPerm N (Fin.cast hdim r))
    let q' : Fin (N + 2 + 2 * (N - 1)) → ℝ := fun r ↦ q (parallelVelPerm N (Fin.cast hdim r))
    (∀ ν : Fin (2 * (N - 1)), parallelVelConstraint N ν q v t = 0) ↔
      ∀ ν : Fin (2 * (N - 1)), explicitConstraint (parallelVelAlpha N) ν q' w t = 0 := by
  intro w q'
  have hw0 : w ⟨0, by omega⟩ = v ⟨0, by omega⟩ := congrArg v (parallelVelPerm_x ⟨0, by omega⟩)
  have hwy0 : w ⟨N, by omega⟩ = v ⟨1, by omega⟩ := congrArg v (parallelVelPerm_y0 hN)
  have hwz0 : w ⟨N + 1, by omega⟩ = v ⟨2, by omega⟩ := congrArg v (parallelVelPerm_z0 hN)
  refine forall_congr' fun ν ↦ ?_; have hνlt := ν.isLt; by_cases hν : ν.val < N - 1
  · have hwx : w ⟨ν.val + 1, by omega⟩ = v ⟨3 * (ν.val + 1), by omega⟩ :=
      congrArg v (parallelVelPerm_x ⟨ν.val + 1, by omega⟩)
    have hwy : w (Fin.natAdd (N + 2) ν) = v ⟨3 * (ν.val + 1) + 1, by omega⟩ :=
      congrArg v (parallelVelPerm_y ⟨ν.val, hν⟩)
    rw [parallelVelConstraint_apply_left hν, explicitConstraint_apply, parallelVelAlpha_apply]
    split_ifs; simp only [projFirst_apply, particleVecEquiv_symm_apply, Fin.val_zero, mul_zero,
      zero_add, add_zero, Fin.val_one, Fin.castAdd_mk, hw0, hwy0, hwx, hwy, sub_eq_zero,
      div_mul_eq_mul_div]
    rw [eq_comm (a := v _), div_eq_iff hx0, eq_comm]; constructor <;> intro h <;> linarith
  · have hwx : w ⟨ν.val - (N - 1) + 1, by omega⟩ =
        v ⟨3 * (ν.val - (N - 1) + 1), by omega⟩ :=
      congrArg v (parallelVelPerm_x ⟨ν.val - (N - 1) + 1, by omega⟩)
    have hwz : w (Fin.natAdd (N + 2) ν) = v ⟨3 * (ν.val - (N - 1) + 1) + 2, by omega⟩ := by
      have heq : (⟨N + 2 + ν.val, by omega⟩ : Fin (3 * N)) =
          ⟨N + 2 + (N - 1 + (ν.val - (N - 1))), by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [w, Fin.natAdd, Fin.cast_mk, heq]
      exact congrArg v (parallelVelPerm_z ⟨ν.val - (N - 1), by omega⟩)
    rw [parallelVelConstraint_apply_right (by omega), explicitConstraint_apply,
      parallelVelAlpha_apply]; split_ifs
    simp only [projFirst_apply, particleVecEquiv_symm_apply, Fin.val_zero, mul_zero, zero_add,
      add_zero, Fin.val_two, Fin.castAdd_mk, hw0, hwz0, hwx, hwz, sub_eq_zero,
      div_mul_eq_mul_div]
    rw [eq_comm (a := v _), div_eq_iff hx0, eq_comm]; constructor <;> intro h <;> linarith

/-- Velocity partial derivative of `parallelVelConstraint N ν` wrt ambient coordinate `k`. -/
theorem velPartial_parallelVelConstraint (N : ℕ) (ν : Fin (2 * (N - 1))) (k : Fin (3 * N))
    (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    velPartial k (parallelVelConstraint N ν) q v t =
      if hν : ν.val < N - 1 then
        (if k.val = 0 then v ⟨3 * (ν.val + 1) + 1, by have := ν.isLt; omega⟩ else 0) +
        (if k.val = 3 * (ν.val + 1) + 1 then v ⟨0, by have := ν.isLt; omega⟩ else 0) -
        ((if k.val = 3 * (ν.val + 1) then v ⟨1, by have := ν.isLt; omega⟩ else 0) +
         (if k.val = 1 then v ⟨3 * (ν.val + 1), by have := ν.isLt; omega⟩ else 0))
      else
        (if k.val = 0 then v ⟨3 * (ν.val - (N - 1) + 1) + 2, by have := ν.isLt; omega⟩ else 0) +
        (if k.val = 3 * (ν.val - (N - 1) + 1) + 2 then v ⟨0, by have := ν.isLt; omega⟩ else 0) -
        ((if k.val = 3 * (ν.val - (N - 1) + 1) then v ⟨2, by have := ν.isLt; omega⟩ else 0) +
         (if k.val = 2 then v ⟨3 * (ν.val - (N - 1) + 1), by have := ν.isLt; omega⟩ else 0)) := by
  have hνlt := ν.isLt; rw [velPartial_apply]
  have hid : ∀ idx : Fin (3 * N), DifferentiableAt ℝ (fun v' : Fin (3 * N) → ℝ ↦ v' idx) v :=
    fun idx ↦ differentiableAt_pi.mp differentiableAt_id idx
  by_cases hν : ν.val < N - 1
  · rw [dite_pos_of _ _ hν]
    have hf : (fun v' : Fin (3 * N) → ℝ ↦ parallelVelConstraint N ν q v' t) =
        fun v' ↦ v' ⟨0, by omega⟩ * v' ⟨3 * (ν.val + 1) + 1, by omega⟩ -
          v' ⟨3 * (ν.val + 1), by omega⟩ * v' ⟨1, by omega⟩ := by
      ext v'; rw [parallelVelConstraint_apply_left hν]; simp [particleVecEquiv_symm_apply]
    rw [hf, partialDeriv_sub k ((hid _).fun_mul (hid _)) ((hid _).fun_mul (hid _)),
      partialDeriv_mul_coord, partialDeriv_mul_coord]; simp only [Fin.ext_iff]
  · rw [dite_neg_of _ _ hν]
    have hf : (fun v' : Fin (3 * N) → ℝ ↦ parallelVelConstraint N ν q v' t) =
        fun v' ↦ v' ⟨0, by omega⟩ * v' ⟨3 * (ν.val - (N - 1) + 1) + 2, by omega⟩ -
          v' ⟨3 * (ν.val - (N - 1) + 1), by omega⟩ * v' ⟨2, by omega⟩ := by
      ext v'; rw [parallelVelConstraint_apply_right (by omega)]
      simp [particleVecEquiv_symm_apply]
    rw [hf, partialDeriv_sub k ((hid _).fun_mul (hid _)) ((hid _).fun_mul (hid _)),
      partialDeriv_mul_coord, partialDeriv_mul_coord]; simp only [Fin.ext_iff]

/-- Full rank `2 * (N - 1)` of `velJacobian (parallelVelConstraint N)` whenever `ẋ₀ ≠ 0`. -/
theorem rank_velJacobian_parallelVelConstraint {N : ℕ} (hN : 1 ≤ N)
    {q v : Fin (3 * N) → ℝ} {t : ℝ} (hx0 : v ⟨0, by omega⟩ ≠ 0) :
    (velJacobian (parallelVelConstraint N) q v t).rank = 2 * (N - 1) := by
  let depCoord : Fin (2 * (N - 1)) → Fin (3 * N) := fun ν ↦
    if hν : ν.val < N - 1 then ⟨3 * (ν.val + 1) + 1, by have := ν.isLt; omega⟩
    else ⟨3 * (ν.val - (N - 1) + 1) + 2, by have := ν.isLt; omega⟩
  have hdep : ∀ i j : Fin (2 * (N - 1)),
      velPartial (depCoord j) (parallelVelConstraint N i) q v t =
        if i = j then v ⟨0, by omega⟩ else 0 := by
    intro i j; have hi := i.isLt; have hj := j.isLt; rw [velPartial_parallelVelConstraint]
    by_cases hij : i = j
    · subst hij; by_cases hi1 : i.val < N - 1
      · have hdj : depCoord i = ⟨3 * (i.val + 1) + 1, by omega⟩ := dite_pos_of _ _ hi1
        rw [dite_pos_of _ _ hi1, hdj]; dsimp; split_ifs <;> first | omega | ring
      · have hdj : depCoord i = ⟨3 * (i.val - (N - 1) + 1) + 2, by omega⟩ := dite_neg_of _ _ hi1
        rw [dite_neg_of _ _ hi1, hdj]; dsimp; split_ifs <;> first | omega | ring
    · have hne : i.val ≠ j.val := Fin.ext_iff.not.mp hij; rw [ite_eq_right hij]
      by_cases hi1 : i.val < N - 1 <;> by_cases hj1 : j.val < N - 1
      · have hdj : depCoord j = ⟨3 * (j.val + 1) + 1, by omega⟩ := dite_pos_of _ _ hj1
        rw [dite_pos_of _ _ hi1, hdj]; dsimp; split_ifs <;> first | omega | ring
      · have hdj : depCoord j = ⟨3 * (j.val - (N - 1) + 1) + 2, by omega⟩ := dite_neg_of _ _ hj1
        rw [dite_pos_of _ _ hi1, hdj]; dsimp; split_ifs <;> first | omega | ring
      · have hdj : depCoord j = ⟨3 * (j.val + 1) + 1, by omega⟩ := dite_pos_of _ _ hj1
        rw [dite_neg_of _ _ hi1, hdj]; dsimp; split_ifs <;> first | omega | ring
      · have hdj : depCoord j = ⟨3 * (j.val - (N - 1) + 1) + 2, by omega⟩ := dite_neg_of _ _ hj1
        rw [dite_neg_of _ _ hi1, hdj]; dsimp; split_ifs <;> first | omega | ring
  let G : Matrix (Fin (3 * N)) (Fin (2 * (N - 1))) ℝ :=
    Matrix.of fun k ν ↦ if k = depCoord ν then (v ⟨0, by omega⟩)⁻¹ else 0
  refine full_rank_of_rightInverse _ G ?_; ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (depCoord j)
    (fun k _ hkj ↦ by simp [G, hkj]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hG : G (depCoord j) j = (v ⟨0, by omega⟩)⁻¹ := by simp [G]
  rw [hG, velJacobian_apply, hdep i j]; split_ifs with hij
  · subst hij; rw [Matrix.one_apply_eq]; exact mul_inv_cancel₀ hx0
  · rw [zero_mul, Matrix.one_apply_ne hij]

end Example3

/-! ### Perpendicular chain, closure, and planar chain parity -/

section Example4

/-- Perpendicular-velocity chain constraints `Ṗᵢ · Ṗ_{i+1} = 0` for `i : Fin (N - 1)`. -/
def perpVelConstraint (N : ℕ) :
    Fin (N - 1) → (Fin (3 * N) → ℝ) → (Fin (3 * N) → ℝ) → ℝ → ℝ :=
  fun i _ v _ ↦ let V := (particleVecEquiv N).symm v
    dotProduct (V ⟨i.val, by have := i.isLt; omega⟩) (V ⟨i.val + 1, by have := i.isLt; omega⟩)
theorem perpVelConstraint_def (N : ℕ) : perpVelConstraint N = fun i _ v _ ↦
    let V := (particleVecEquiv N).symm v
    dotProduct (V ⟨i.val, by have := i.isLt; omega⟩)
      (V ⟨i.val + 1, by have := i.isLt; omega⟩) := by rfl
@[simp] theorem perpVelConstraint_apply (N : ℕ) (i : Fin (N - 1)) (q v : Fin (3 * N) → ℝ)
    (t : ℝ) : perpVelConstraint N i q v t =
      dotProduct ((particleVecEquiv N).symm v ⟨i.val, by have := i.isLt; omega⟩)
        ((particleVecEquiv N).symm v ⟨i.val + 1, by have := i.isLt; omega⟩) := by rfl

/-- Closure constraint `Ṗ₀ · Ṗ_{N-1} = 0` for a closed `N`-particle perpendicular chain. -/
def closureVelConstraint (N : ℕ) : (Fin (3 * N) → ℝ) → (Fin (3 * N) → ℝ) → ℝ → ℝ :=
  fun _ v _ ↦ if h : 0 < N then let V := (particleVecEquiv N).symm v
    dotProduct (V ⟨0, h⟩) (V ⟨N - 1, Nat.sub_lt h Nat.zero_lt_one⟩) else 0
theorem closureVelConstraint_def (N : ℕ) : closureVelConstraint N = fun _ v _ ↦
    if h : 0 < N then let V := (particleVecEquiv N).symm v
      dotProduct (V ⟨0, h⟩) (V ⟨N - 1, Nat.sub_lt h Nat.zero_lt_one⟩) else 0 := by rfl
@[simp] theorem closureVelConstraint_apply (N : ℕ) (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    closureVelConstraint N q v t = if h : 0 < N then
      dotProduct ((particleVecEquiv N).symm v ⟨0, h⟩)
        ((particleVecEquiv N).symm v ⟨N - 1, Nat.sub_lt h Nat.zero_lt_one⟩) else 0 := by rfl

theorem closureVelConstraint_apply_pos {N : ℕ} (hN : 1 ≤ N) (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    closureVelConstraint N q v t = dotProduct ((particleVecEquiv N).symm v ⟨0, by omega⟩)
      ((particleVecEquiv N).symm v ⟨N - 1, by omega⟩) := by
  simp [closureVelConstraint_apply, show 0 < N by omega]

/-- Velocity partial derivative of `perpVelConstraint N i` wrt ambient coordinate `k`. -/
theorem velPartial_perpVelConstraint (N : ℕ) (i : Fin (N - 1)) (k : Fin (3 * N))
    (q v : Fin (3 * N) → ℝ) (t : ℝ) :
    velPartial k (perpVelConstraint N i) q v t =
      if k.val / 3 = i.val then v ⟨3 * (i.val + 1) + k.val % 3, by have := i.isLt; omega⟩
      else if k.val / 3 = i.val + 1 then v ⟨3 * i.val + k.val % 3, by have := i.isLt; omega⟩
      else 0 := by
  have hi := i.isLt; have hk := k.isLt; rw [velPartial_apply]
  have hf : (fun v' : Fin (3 * N) → ℝ ↦ perpVelConstraint N i q v' t) = fun v' ↦ ∑ c : Fin 3,
      v' ⟨3 * i.val + c.val, by have := c.isLt; omega⟩ *
        v' ⟨3 * (i.val + 1) + c.val, by have := c.isLt; omega⟩ := by
    ext v'; simp [dotProduct, particleVecEquiv_symm_apply]
  have hid : ∀ idx : Fin (3 * N), DifferentiableAt ℝ (fun v' : Fin (3 * N) → ℝ ↦ v' idx) v :=
    fun idx ↦ differentiableAt_pi.mp differentiableAt_id idx
  rw [hf, partialDeriv_finset_sum (s := Finset.univ)
      (f := fun (c : Fin 3) (v' : Fin (3 * N) → ℝ) ↦
        v' ⟨3 * i.val + c.val, by have := c.isLt; omega⟩ *
          v' ⟨3 * (i.val + 1) + c.val, by have := c.isLt; omega⟩)
      k (fun c _ ↦ (hid _).fun_mul (hid _))]
  simp only [partialDeriv_mul_coord]
  let c₀ : Fin 3 := ⟨k.val % 3, Nat.mod_lt _ (by omega)⟩
  have h1 : ∀ c : Fin 3, (k = ⟨3 * i.val + c.val, by have := c.isLt; omega⟩) ↔
      (k.val / 3 = i.val ∧ c = c₀) := fun c ↦ by
    have := c.isLt; simp only [Fin.ext_iff, c₀]; omega
  have h2 : ∀ c : Fin 3, (k = ⟨3 * (i.val + 1) + c.val, by have := c.isLt; omega⟩) ↔
      (k.val / 3 = i.val + 1 ∧ c = c₀) := fun c ↦ by
    have := c.isLt; simp only [Fin.ext_iff, c₀]; omega
  simp_rw [h1, h2]; by_cases hq1 : k.val / 3 = i.val
  · have hne : i.val ≠ i.val + 1 := by omega
    simp only [hq1, true_and, hne, false_and, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single c₀ (fun c _ hne ↦ by simp [hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp only [↓reduceIte, c₀]
  · by_cases hq2 : k.val / 3 = i.val + 1
    · have hne : i.val + 1 ≠ i.val := by omega
      simp only [hq2, true_and, hne, false_and, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single c₀ (fun c _ hne ↦ by simp [hne])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp only [↓reduceIte, c₀]
    · simp only [hq1, hq2, false_and, ↓reduceIte, add_zero, Finset.sum_const_zero]

/-- Full rank `N - 1` of `velJacobian (perpVelConstraint N)` whenever `Ṗᵢ ≠ 0` for all
`i : Fin (N - 1)`. -/
theorem rank_velJacobian_perpVelConstraint (N : ℕ) (q v : Fin (3 * N) → ℝ) (t : ℝ)
    (hv : ∀ i : Fin (N - 1),
      (particleVecEquiv N).symm v ⟨i.val, by have := i.isLt; omega⟩ ≠ 0) :
    (velJacobian (perpVelConstraint N) q v t).rank = N - 1 := by
  let B := velJacobian (perpVelConstraint N) q v t
  have hinj : Function.Injective Bᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro u hu
    have hdown : ∀ d (i : Fin (N - 1)), N - 1 - i.val ≤ d → u i = 0 := by
      intro d; induction d with
      | zero => intro i hi; have := i.isLt; omega
      | succ d ih =>
        intro i hi; by_cases hle : N - 1 - i.val ≤ d
        · exact ih i hle
        · have hi_lt := i.isLt; obtain ⟨c, hc⟩ := fin3_ne_zero_iff_exists.mp (hv i)
          have hc_lt := c.isLt; let col : Fin (3 * N) := ⟨3 * (i.val + 1) + c.val, by omega⟩
          have hcol := congrFun hu col
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Pi.zero_apply] at hcol
          have hdiv : col.val / 3 = i.val + 1 := by dsimp [col]; omega
          have hmod : col.val % 3 = c.val := by dsimp [col]; omega
          have hrem : ∀ r : Fin (N - 1), r ≠ i → r.val ≠ i.val + 1 → B r col * u r = 0 := by
            intro r hri hr1; simp only [B, velJacobian_apply, velPartial_perpVelConstraint, hdiv]
            split_ifs with h1 h2
            · exact (hr1 h1.symm).elim
            · exact (hri (Fin.ext (by omega))).elim
            · exact zero_mul _
          have hsum : (∑ r : Fin (N - 1), B r col * u r) = B i col * u i := by
            by_cases hn : i.val + 1 < N - 1
            · let j : Fin (N - 1) := ⟨i.val + 1, hn⟩
              have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j] at this; omega
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
              have hz : ∑ r ∈ (Finset.univ.erase i).erase j, B r col * u r = 0 :=
                Finset.sum_eq_zero fun r hr ↦ hrem r (Finset.mem_erase.mp
                  (Finset.mem_erase.mp hr).2).1 (fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h))
              rw [hz, add_zero, ih j (by dsimp [j]; omega), mul_zero, add_zero]
            · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
              have hz : ∑ r ∈ Finset.univ.erase i, B r col * u r = 0 :=
                Finset.sum_eq_zero fun r hr ↦ hrem r (Finset.mem_erase.mp hr).1
                  (fun h ↦ hn (by rw [← h]; exact r.isLt))
              rw [hz, add_zero]
          have hne : i.val + 1 ≠ i.val := by omega
          have hB : B i col = (particleVecEquiv N).symm v ⟨i.val, by omega⟩ c := by
            simp only [B, velJacobian_apply, velPartial_perpVelConstraint, hdiv, hne, ↓reduceIte,
              hmod, particleVecEquiv_symm_apply]
          rw [hsum, hB] at hcol; exact (mul_eq_zero.mp hcol).resolve_left hc
    ext i; exact hdown (N - 1) i (by omega)
  rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fin_fun]

/-- Pairwise Cramer resolution for two perpendicularity conditions `u · w = 0` and `w · z = 0`
in `ℝ³` when `(u ×₃ z)₀ ≠ 0`. -/
theorem perpPair_iff_explicit (u w z : Fin 3 → ℝ) (hdet : (u ⨯₃ z) 0 ≠ 0) :
    (dotProduct u w = 0 ∧ dotProduct w z = 0) ↔
      w 1 = w 0 * (u 2 * z 0 - u 0 * z 2) / (u 1 * z 2 - u 2 * z 1) ∧
        w 2 = w 0 * (u 0 * z 1 - u 1 * z 0) / (u 1 * z 2 - u 2 * z 1) := by
  have hdet' : u 1 * z 2 - u 2 * z 1 ≠ 0 := by rwa [cross_zero] at hdet
  simp only [dotProduct, Fin.sum_univ_three]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(eq_div_iff hdet').mpr ?_, (eq_div_iff hdet').mpr ?_⟩, ?_⟩
  · linear_combination z 2 * h1 - u 2 * h2
  · linear_combination -z 1 * h1 + u 1 * h2
  · rintro ⟨hw1, hw2⟩; rw [hw1, hw2]; constructor <;>
    · apply mul_right_cancel₀ hdet'
      simp only [zero_mul, add_mul, ← mul_div_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hdet']
      ring

/-- Pairwise Cramer resolution applied to consecutive constraints `2 * j` and `2 * j + 1` of
`perpVelConstraint N`. -/
theorem perpVelConstraint_pair_iff_explicit {N : ℕ} (j : ℕ) (hj : 2 * j + 1 < N - 1)
    (q v : Fin (3 * N) → ℝ) (t : ℝ) (hdet : ((particleVecEquiv N).symm v ⟨2 * j, by omega⟩ ⨯₃
      (particleVecEquiv N).symm v ⟨2 * j + 2, by omega⟩) 0 ≠ 0) :
    let V := (particleVecEquiv N).symm v
    (perpVelConstraint N ⟨2 * j, by omega⟩ q v t = 0 ∧
      perpVelConstraint N ⟨2 * j + 1, hj⟩ q v t = 0) ↔
      V ⟨2 * j + 1, by omega⟩ 1 = V ⟨2 * j + 1, by omega⟩ 0 *
        (V ⟨2 * j, by omega⟩ 2 * V ⟨2 * j + 2, by omega⟩ 0 -
          V ⟨2 * j, by omega⟩ 0 * V ⟨2 * j + 2, by omega⟩ 2) /
        (V ⟨2 * j, by omega⟩ 1 * V ⟨2 * j + 2, by omega⟩ 2 -
          V ⟨2 * j, by omega⟩ 2 * V ⟨2 * j + 2, by omega⟩ 1) ∧
      V ⟨2 * j + 1, by omega⟩ 2 = V ⟨2 * j + 1, by omega⟩ 0 *
        (V ⟨2 * j, by omega⟩ 0 * V ⟨2 * j + 2, by omega⟩ 1 -
          V ⟨2 * j, by omega⟩ 1 * V ⟨2 * j + 2, by omega⟩ 0) /
        (V ⟨2 * j, by omega⟩ 1 * V ⟨2 * j + 2, by omega⟩ 2 -
          V ⟨2 * j, by omega⟩ 2 * V ⟨2 * j + 2, by omega⟩ 1) :=
  perpPair_iff_explicit _ _ _ hdet

/-- Explicit resolution of the final constraint in `perpVelConstraint N` when `ż_{N-2} ≠ 0`. -/
theorem perpVelConstraint_lastEven_iff {N : ℕ} (hN : 2 ≤ N) (q v : Fin (3 * N) → ℝ) (t : ℝ)
    (hz : (particleVecEquiv N).symm v ⟨N - 2, by omega⟩ 2 ≠ 0) :
    let V := (particleVecEquiv N).symm v
    perpVelConstraint N ⟨N - 2, by omega⟩ q v t = 0 ↔ V ⟨N - 1, by omega⟩ 2 =
      -(V ⟨N - 2, by omega⟩ 0 * V ⟨N - 1, by omega⟩ 0 +
        V ⟨N - 2, by omega⟩ 1 * V ⟨N - 1, by omega⟩ 1) / V ⟨N - 2, by omega⟩ 2 := by
  intro V; have hsub : (⟨(⟨N - 2, by omega⟩ : Fin (N - 1)).val + 1, by omega⟩ : Fin N) =
      ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  simp only [perpVelConstraint_apply, hsub, dotProduct, Fin.sum_univ_three]
  rw [eq_div_iff hz]; constructor <;> intro h <;> linarith

/-- Repaired 3D closure resolution for even `N ≥ 4` when `(Ṗ₀ ×₃ Ṗ_{N-2})₀ ≠ 0`. -/
theorem perpVelConstraint_even_closure_iff {N : ℕ} (hN : 4 ≤ N) (q v : Fin (3 * N) → ℝ) (t : ℝ)
    (hdet : ((particleVecEquiv N).symm v ⟨0, by omega⟩ ⨯₃
      (particleVecEquiv N).symm v ⟨N - 2, by omega⟩) 0 ≠ 0) :
    let V := (particleVecEquiv N).symm v
    (perpVelConstraint N ⟨N - 2, by omega⟩ q v t = 0 ∧ closureVelConstraint N q v t = 0) ↔
      V ⟨N - 1, by omega⟩ 1 = V ⟨N - 1, by omega⟩ 0 *
        (V ⟨0, by omega⟩ 2 * V ⟨N - 2, by omega⟩ 0 -
          V ⟨0, by omega⟩ 0 * V ⟨N - 2, by omega⟩ 2) /
        (V ⟨0, by omega⟩ 1 * V ⟨N - 2, by omega⟩ 2 -
          V ⟨0, by omega⟩ 2 * V ⟨N - 2, by omega⟩ 1) ∧
      V ⟨N - 1, by omega⟩ 2 = V ⟨N - 1, by omega⟩ 0 *
        (V ⟨0, by omega⟩ 0 * V ⟨N - 2, by omega⟩ 1 -
          V ⟨0, by omega⟩ 1 * V ⟨N - 2, by omega⟩ 0) /
        (V ⟨0, by omega⟩ 1 * V ⟨N - 2, by omega⟩ 2 -
          V ⟨0, by omega⟩ 2 * V ⟨N - 2, by omega⟩ 1) := by
  intro V; have hsub : (⟨(⟨N - 2, by omega⟩ : Fin (N - 1)).val + 1, by omega⟩ : Fin N) =
      ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [perpVelConstraint_apply, closureVelConstraint_apply_pos (by omega), hsub, dotProduct_comm,
    and_comm]
  exact perpPair_iff_explicit (V ⟨0, by omega⟩) (V ⟨N - 1, by omega⟩) (V ⟨N - 2, by omega⟩) hdet

/-- Explicit resolution of `closureVelConstraint N` for `ż_{N-1}` when `ż₀ ≠ 0`. -/
theorem perpVelConstraint_odd_closure_iff {N : ℕ} (hN : 1 ≤ N) (q v : Fin (3 * N) → ℝ) (t : ℝ)
    (hz : (particleVecEquiv N).symm v ⟨0, by omega⟩ 2 ≠ 0) :
    let V := (particleVecEquiv N).symm v
    closureVelConstraint N q v t = 0 ↔ V ⟨N - 1, by omega⟩ 2 =
      -(V ⟨0, by omega⟩ 0 * V ⟨N - 1, by omega⟩ 0 +
        V ⟨0, by omega⟩ 1 * V ⟨N - 1, by omega⟩ 1) / V ⟨0, by omega⟩ 2 := by
  intro V; simp only [closureVelConstraint_apply_pos hN, dotProduct, Fin.sum_univ_three]
  rw [eq_div_iff hz]; constructor <;> intro h <;> linarith

/-- Explicit counterexample showing both printed closure equations with the misprinted
denominator and negated `ż`-numerator fail on a valid 4-particle configuration satisfying all
perpendicularity and closure constraints. -/
theorem printed_even_closure_counterexample :
    ∃ (q v : Fin (3 * 4) → ℝ) (t : ℝ),
      (∀ i : Fin 4, (particleVecEquiv 4).symm v i ≠ 0) ∧
      ((particleVecEquiv 4).symm v 0 ⨯₃ (particleVecEquiv 4).symm v 2) 0 ≠ 0 ∧
      (∀ i : Fin 3, perpVelConstraint 4 i q v t = 0) ∧
      closureVelConstraint 4 q v t = 0 ∧
      let V := (particleVecEquiv 4).symm v
      V 3 1 ≠ V 3 0 * (V 0 2 * V 2 0 - V 0 0 * V 2 2) / (V 0 1 * V 2 2 - V 3 1 * V 2 2) ∧
      V 3 2 ≠ V 3 0 * (V 0 1 * V 2 0 - V 0 0 * V 2 1) / (V 0 1 * V 2 2 - V 3 1 * V 2 2) := by
  let P : Fin 4 → Fin 3 → ℝ := ![ ![1, 1, 0], ![1, -1, -1], ![1, 0, 1], ![1, -1, -1] ]
  let v := particleVecEquiv 4 P; refine ⟨0, v, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h0; have h1 := congrFun h0 0; fin_cases i <;> simp [v, P] at h1
  · simp [v, cross_apply, P]
  · intro i; fin_cases i <;> simp [v, dotProduct, Fin.sum_univ_three, P]
  · simp [v, dotProduct, Fin.sum_univ_three, P]
  · simp [v, P]; norm_num

private lemma fin3_y0_sq_pos {w : Fin 3 → ℝ} (hy : w 1 = 0) (hw : w ≠ 0) :
    0 < w 0 ^ 2 + w 2 ^ 2 := by
  by_contra hle; have h0 : w 0 ^ 2 + w 2 ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
  have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 2)])
  have hw2 : w 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0)])
  apply hw; ext c; fin_cases c <;> assumption

private lemma planar_step_even {x₀ z₀ x₁ z₁ x₂ z₂ : ℝ} (hne : x₁ ≠ 0 ∨ z₁ ≠ 0)
    (h1 : x₁ * x₂ + z₁ * z₂ = 0) (h2 : x₁ * z₀ - z₁ * x₀ = 0) : x₂ * x₀ + z₂ * z₀ = 0 := by
  rcases hne with hx | hz
  · exact mul_left_cancel₀ hx (by linear_combination x₀ * h1 + z₂ * h2)
  · exact mul_left_cancel₀ hz (by linear_combination z₀ * h1 - x₂ * h2)

private lemma planar_step_odd {x₀ z₀ x₁ z₁ x₂ z₂ : ℝ} (hne : x₁ ≠ 0 ∨ z₁ ≠ 0)
    (h1 : x₁ * x₂ + z₁ * z₂ = 0) (h2 : x₁ * x₀ + z₁ * z₀ = 0) : x₂ * z₀ - z₂ * x₀ = 0 := by
  rcases hne with hx | hz
  · exact mul_left_cancel₀ hx (by linear_combination z₀ * h1 - z₂ * h2)
  · exact mul_left_cancel₀ hz (by linear_combination -x₀ * h1 + x₂ * h2)

private lemma planarPerpChain_dichotomy {N : ℕ} (hN : 1 ≤ N) {q v : Fin (3 * N) → ℝ} {t : ℝ}
    (hy : ∀ i : Fin N, (particleVecEquiv N).symm v i 1 = 0)
    (hv : ∀ i : Fin N, (particleVecEquiv N).symm v i ≠ 0)
    (hperp : ∀ i : Fin (N - 1), perpVelConstraint N i q v t = 0) :
    ∀ m : ℕ, ∀ hm : m < N, let V := (particleVecEquiv N).symm v
      if Even m then V ⟨m, hm⟩ 0 * V ⟨0, by omega⟩ 2 - V ⟨m, hm⟩ 2 * V ⟨0, by omega⟩ 0 = 0
      else V ⟨m, hm⟩ 0 * V ⟨0, by omega⟩ 0 + V ⟨m, hm⟩ 2 * V ⟨0, by omega⟩ 2 = 0 := by
  intro m; induction m with
  | zero => intro hm; dsimp only; simp [Even.zero]; ring
  | succ m ih =>
    intro hm; dsimp only; have ih' := ih (by omega); have hdot := hperp ⟨m, by omega⟩
    simp only [perpVelConstraint_apply, dotProduct, Fin.sum_univ_three] at hdot
    rw [hy ⟨m, by omega⟩, hy ⟨m + 1, hm⟩, mul_zero, add_zero] at hdot
    have hnz : (particleVecEquiv N).symm v ⟨m, by omega⟩ 0 ≠ 0 ∨
        (particleVecEquiv N).symm v ⟨m, by omega⟩ 2 ≠ 0 := by
      have hp := fin3_y0_sq_pos (hy ⟨m, by omega⟩) (hv ⟨m, by omega⟩)
      by_contra hboth; push Not at hboth; rw [hboth.1, hboth.2] at hp; norm_num at hp
    by_cases hm_even : Even m
    · have hno : ¬Even (m + 1) := Nat.even_add_one.not.mpr (not_not.mpr hm_even)
      simp only [hm_even, ↓reduceIte] at ih'; simp only [hno, ↓reduceIte]
      exact planar_step_even hnz hdot ih'
    · have hyes : Even (m + 1) := Nat.even_add_one.mpr hm_even
      simp only [hm_even, ↓reduceIte] at ih'; simp only [hyes, ↓reduceIte]
      exact planar_step_odd hnz hdot ih'

/-- Explicit `ż` alternation formula for a nonzero planar `y = 0` perpendicular chain when
`ẋ₀ ≠ 0` and `ż₀ ≠ 0`. -/
theorem planarPerpChain_explicit_z {N : ℕ} (hN : 1 ≤ N) {q v : Fin (3 * N) → ℝ} {t : ℝ}
    (hy : ∀ i : Fin N, (particleVecEquiv N).symm v i 1 = 0)
    (hv : ∀ i : Fin N, (particleVecEquiv N).symm v i ≠ 0)
    (hperp : ∀ i : Fin (N - 1), perpVelConstraint N i q v t = 0)
    (hx0 : (particleVecEquiv N).symm v ⟨0, by omega⟩ 0 ≠ 0)
    (hz0 : (particleVecEquiv N).symm v ⟨0, by omega⟩ 2 ≠ 0) :
    ∀ i : Fin N, (particleVecEquiv N).symm v i 2 =
      (-1 : ℝ) ^ (i.val + 2) * (particleVecEquiv N).symm v i 0 *
        ((particleVecEquiv N).symm v ⟨0, by omega⟩ 0 /
          (particleVecEquiv N).symm v ⟨0, by omega⟩ 2) ^ ((-1 : ℤ) ^ (i.val + 1)) := by
  intro i; have hd := planarPerpChain_dichotomy hN hy hv hperp i.val i.isLt; dsimp only at hd
  by_cases hi : Even i.val
  · simp only [hi, ↓reduceIte] at hd
    have h1 : (-1 : ℝ) ^ (i.val + 2) = 1 := (Even.add hi (by decide)).neg_one_pow
    have h2 : ((-1 : ℤ) ^ (i.val + 1)) = -1 :=
      (Nat.odd_iff.mpr (by obtain ⟨k, hk⟩ := hi; omega)).neg_one_pow
    rw [h1, h2, one_mul, zpow_neg_one, inv_div, ← mul_div_assoc, eq_div_iff hx0]; linarith [hd]
  · simp only [hi, ↓reduceIte] at hd
    have h1 : (-1 : ℝ) ^ (i.val + 2) = -1 :=
      ((Nat.not_even_iff_odd.mp hi).add_even (by decide)).neg_one_pow
    have h2 : ((-1 : ℤ) ^ (i.val + 1)) = 1 := (Nat.even_add_one.mpr hi).neg_one_pow
    rw [h1, h2, zpow_one, neg_one_mul, neg_mul, ← mul_div_assoc, ← neg_div, eq_div_iff hz0]
    linarith [hd]

/-- Planar `y = 0` perpendicular chain dichotomy (even case): closure holds automatically for
every nonzero planar chain with even `N ≥ 2`. -/
theorem planarPerpChain_even_closure {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    {q v : Fin (3 * N) → ℝ} {t : ℝ} (hy : ∀ i : Fin N, (particleVecEquiv N).symm v i 1 = 0)
    (hv : ∀ i : Fin N, (particleVecEquiv N).symm v i ≠ 0)
    (hperp : ∀ i : Fin (N - 1), perpVelConstraint N i q v t = 0) :
    closureVelConstraint N q v t = 0 := by
  have hd := planarPerpChain_dichotomy (by omega) hy hv hperp (N - 1) (by omega); dsimp only at hd
  have hodd : ¬Even (N - 1) :=
    Nat.not_even_iff_odd.mpr (Nat.Even.sub_odd (by omega) heven odd_one)
  simp only [hodd, ↓reduceIte] at hd
  rw [closureVelConstraint_apply_pos (by omega), dotProduct, Fin.sum_univ_three,
    hy ⟨0, by omega⟩, hy ⟨N - 1, by omega⟩, mul_zero, add_zero]; linarith [hd]

/-- Planar `y = 0` perpendicular chain dichotomy (odd case): closure is impossible for any
nonzero planar chain with odd `N ≥ 1`. -/
theorem planarPerpChain_odd_no_closure {N : ℕ} (hN : 1 ≤ N) (hodd : Odd N)
    {q v : Fin (3 * N) → ℝ} {t : ℝ} (hy : ∀ i : Fin N, (particleVecEquiv N).symm v i 1 = 0)
    (hv : ∀ i : Fin N, (particleVecEquiv N).symm v i ≠ 0)
    (hperp : ∀ i : Fin (N - 1), perpVelConstraint N i q v t = 0) :
    closureVelConstraint N q v t ≠ 0 := by
  have hd := planarPerpChain_dichotomy hN hy hv hperp (N - 1) (by omega); dsimp only at hd
  have heven : Even (N - 1) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k, by omega⟩
  simp only [heven, ↓reduceIte] at hd
  rw [closureVelConstraint_apply_pos hN, dotProduct, Fin.sum_univ_three,
    hy ⟨0, by omega⟩, hy ⟨N - 1, by omega⟩, mul_zero, add_zero]
  let V := (particleVecEquiv N).symm v
  have hpos0 := fin3_y0_sq_pos (hy ⟨0, by omega⟩) (hv ⟨0, by omega⟩)
  have hposN := fin3_y0_sq_pos (hy ⟨N - 1, by omega⟩) (hv ⟨N - 1, by omega⟩)
  intro hclos
  have hid : (V ⟨0, by omega⟩ 0 * V ⟨N - 1, by omega⟩ 0 +
      V ⟨0, by omega⟩ 2 * V ⟨N - 1, by omega⟩ 2) ^ 2 +
      (V ⟨N - 1, by omega⟩ 0 * V ⟨0, by omega⟩ 2 -
        V ⟨N - 1, by omega⟩ 2 * V ⟨0, by omega⟩ 0) ^ 2 =
      (V ⟨0, by omega⟩ 0 ^ 2 + V ⟨0, by omega⟩ 2 ^ 2) *
        (V ⟨N - 1, by omega⟩ 0 ^ 2 + V ⟨N - 1, by omega⟩ 2 ^ 2) := by ring
  have hz : V ⟨0, by omega⟩ 0 * V ⟨N - 1, by omega⟩ 0 +
      V ⟨0, by omega⟩ 2 * V ⟨N - 1, by omega⟩ 2 = 0 := hclos
  rw [hz, hd] at hid; linarith [mul_pos hpos0 hposN]

end Example4

/-! ### Planar normal-line intersection and the nonholonomic pendulum -/

section Example5

/-- Line through `(px, py)` perpendicular to `(vx, vy)`: `(x - px) * vx + (y - py) * vy = 0`. -/
def normalLine (px py vx vy x y : ℝ) : Prop := (x - px) * vx + (y - py) * vy = 0
theorem normalLine_def (px py vx vy x y : ℝ) :
    normalLine px py vx vy x y ↔ (x - px) * vx + (y - py) * vy = 0 := by rfl
@[simp] theorem normalLine_iff (px py vx vy x y : ℝ) :
    normalLine px py vx vy x y ↔ (x - px) * vx + (y - py) * vy = 0 := by rfl

/-- Intersection point `(x̄, ȳ)` of the two planar lines normal to `(vx₁, vy₁)` through
`(x₁, y₁)` and to `(vx₂, vy₂)` through `(x₂, y₂)`. -/
noncomputable def intersectionPoint (x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ : ℝ) : ℝ × ℝ :=
  ((vy₁ * vy₂ * (y₁ - y₂) - x₂ * vy₁ * vx₂ + x₁ * vx₁ * vy₂) / (vx₁ * vy₂ - vx₂ * vy₁),
   (vx₁ * vx₂ * (x₂ - x₁) - y₁ * vy₁ * vx₂ + y₂ * vx₁ * vy₂) / (vx₁ * vy₂ - vx₂ * vy₁))
theorem intersectionPoint_def (x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ : ℝ) :
    intersectionPoint x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ =
      ((vy₁ * vy₂ * (y₁ - y₂) - x₂ * vy₁ * vx₂ + x₁ * vx₁ * vy₂) / (vx₁ * vy₂ - vx₂ * vy₁),
       (vx₁ * vx₂ * (x₂ - x₁) - y₁ * vy₁ * vx₂ + y₂ * vx₁ * vy₂) / (vx₁ * vy₂ - vx₂ * vy₁)) :=
  by rfl
@[simp] theorem intersectionPoint_fst (x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ : ℝ) :
    (intersectionPoint x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂).1 =
      (vy₁ * vy₂ * (y₁ - y₂) - x₂ * vy₁ * vx₂ + x₁ * vx₁ * vy₂) / (vx₁ * vy₂ - vx₂ * vy₁) :=
  by rfl
@[simp] theorem intersectionPoint_snd (x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ : ℝ) :
    (intersectionPoint x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂).2 =
      (vx₁ * vx₂ * (x₂ - x₁) - y₁ * vy₁ * vx₂ + y₂ * vx₁ * vy₂) / (vx₁ * vy₂ - vx₂ * vy₁) :=
  by rfl

/-- When `vx₁ * vy₂ - vx₂ * vy₁ ≠ 0`, `intersectionPoint` lies on both normal lines. -/
theorem intersectionPoint_mem_normalLines {x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ : ℝ}
    (hdet : vx₁ * vy₂ - vx₂ * vy₁ ≠ 0) :
    let p := intersectionPoint x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂
    normalLine x₁ y₁ vx₁ vy₁ p.1 p.2 ∧ normalLine x₂ y₂ vx₂ vy₂ p.1 p.2 := by
  intro p; simp only [normalLine_iff, p, intersectionPoint_fst, intersectionPoint_snd]
  constructor <;> · apply mul_right_cancel₀ hdet
                    simp only [zero_mul, add_mul, sub_mul, div_mul_eq_mul_div,
                      div_mul_cancel₀ _ hdet]; ring

/-- Uniqueness and existence of the intersection of the two normal lines when
`vx₁ * vy₂ - vx₂ * vy₁ ≠ 0`. -/
theorem normalLines_iff_eq_intersectionPoint {x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ x y : ℝ}
    (hdet : vx₁ * vy₂ - vx₂ * vy₁ ≠ 0) :
    (normalLine x₁ y₁ vx₁ vy₁ x y ∧ normalLine x₂ y₂ vx₂ vy₂ x y) ↔
      (x, y) = intersectionPoint x₁ y₁ x₂ y₂ vx₁ vy₁ vx₂ vy₂ := by
  constructor
  · rintro ⟨h1, h2⟩; rw [normalLine_iff] at h1 h2
    ext <;> [rw [intersectionPoint_fst]; rw [intersectionPoint_snd]] <;> rw [eq_div_iff hdet]
    · linear_combination vy₂ * h1 - vy₁ * h2
    · linear_combination -vx₂ * h1 + vx₁ * h2
  · intro h; rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    exact intersectionPoint_mem_normalLines hdet

/-- Nonholonomic pendulum constraint in Lagrangian planar coordinates `(q₀, q₁, q₂, q₃)` for the
line `a x + b y = 0`. -/
def nonolPendConstraint (a b : ℝ) : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ :=
  fun q v _ ↦ a * (v 1 * v 3 * (q 1 - q 3) - q 2 * v 1 * v 2 + q 0 * v 0 * v 3) +
    b * (v 0 * v 2 * (q 2 - q 0) - q 1 * v 1 * v 2 + q 3 * v 0 * v 3)
theorem nonolPendConstraint_def (a b : ℝ) : nonolPendConstraint a b = fun q v _ ↦
    a * (v 1 * v 3 * (q 1 - q 3) - q 2 * v 1 * v 2 + q 0 * v 0 * v 3) +
      b * (v 0 * v 2 * (q 2 - q 0) - q 1 * v 1 * v 2 + q 3 * v 0 * v 3) := by rfl
@[simp] theorem nonolPendConstraint_apply (a b : ℝ) (q v : Fin 4 → ℝ) (t : ℝ) :
    nonolPendConstraint a b q v t =
      a * (v 1 * v 3 * (q 1 - q 3) - q 2 * v 1 * v 2 + q 0 * v 0 * v 3) +
        b * (v 0 * v 2 * (q 2 - q 0) - q 1 * v 1 * v 2 + q 3 * v 0 * v 3) := by rfl

/-- The intersection point lies on `a x + b y = 0` iff `nonolPendConstraint a b` vanishes. -/
theorem intersectionPoint_on_line_iff (a b : ℝ) (q v : Fin 4 → ℝ) (t : ℝ)
    (hdet : v 0 * v 3 - v 2 * v 1 ≠ 0) :
    let p := intersectionPoint (q 0) (q 1) (q 2) (q 3) (v 0) (v 1) (v 2) (v 3)
    a * p.1 + b * p.2 = 0 ↔ nonolPendConstraint a b q v t = 0 := by
  intro p; simp only [p, intersectionPoint_fst, intersectionPoint_snd, nonolPendConstraint_apply]
  have hdiv : ∀ x y : ℝ, a * (x / (v 0 * v 3 - v 2 * v 1)) + b * (y / (v 0 * v 3 - v 2 * v 1)) =
      (a * x + b * y) / (v 0 * v 3 - v 2 * v 1) := fun x y ↦ by ring
  rw [hdiv, div_eq_zero_iff]; simp [hdet]

/-- Specialization to the `x`-axis (`a = 0`, `b ≠ 0`), yielding the classical nonholonomic
pendulum condition `v₀ (q₂ v₂ + q₃ v₃) - v₂ (q₀ v₀ + q₁ v₁) = 0`. -/
theorem nonolPendConstraint_zero_a_iff {b : ℝ} (hb : b ≠ 0) (q v : Fin 4 → ℝ) (t : ℝ) :
    nonolPendConstraint 0 b q v t = 0 ↔
      v 0 * (q 2 * v 2 + q 3 * v 3) - v 2 * (q 0 * v 0 + q 1 * v 1) = 0 := by
  rw [nonolPendConstraint_apply, zero_mul, zero_add, mul_eq_zero]
  have hring : v 0 * v 2 * (q 2 - q 0) - q 1 * v 1 * v 2 + q 3 * v 0 * v 3 =
      v 0 * (q 2 * v 2 + q 3 * v 3) - v 2 * (q 0 * v 0 + q 1 * v 1) := by ring
  rw [hring]; simp [hb]

/-- Explicit resolution function `α₁` for `q̇₄` in the nonholonomic pendulum constraint. -/
noncomputable def nonolPendAlpha (a b : ℝ) :
    Fin 1 → (Fin (3 + 1) → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ :=
  fun _ q v_m _ ↦ ((b * (q 0 - q 2) * v_m 0 + (b * q 1 + a * q 2) * v_m 1) /
    ((a * q 0 + b * q 3) * v_m 0 + a * (q 1 - q 3) * v_m 1)) * v_m 2
theorem nonolPendAlpha_def (a b : ℝ) : nonolPendAlpha a b = fun _ q v_m _ ↦
    ((b * (q 0 - q 2) * v_m 0 + (b * q 1 + a * q 2) * v_m 1) /
      ((a * q 0 + b * q 3) * v_m 0 + a * (q 1 - q 3) * v_m 1)) * v_m 2 := by rfl
@[simp] theorem nonolPendAlpha_apply (a b : ℝ) (ν : Fin 1) (q : Fin (3 + 1) → ℝ)
    (v_m : Fin 3 → ℝ) (t : ℝ) : nonolPendAlpha a b ν q v_m t =
      ((b * (q 0 - q 2) * v_m 0 + (b * q 1 + a * q 2) * v_m 1) /
        ((a * q 0 + b * q 3) * v_m 0 + a * (q 1 - q 3) * v_m 1)) * v_m 2 := by rfl

/-- Explicit equivalence between `nonolPendConstraint a b q v t = 0` and
`explicitConstraint (nonolPendAlpha a b) 0 q v t = 0` when the denominator is nonzero. -/
theorem nonolPendConstraint_iff_explicit (a b : ℝ) (q v : Fin 4 → ℝ) (t : ℝ)
    (hden : (a * q 0 + b * q 3) * v 0 + a * (q 1 - q 3) * v 1 ≠ 0) :
    nonolPendConstraint a b q v t = 0 ↔ explicitConstraint (nonolPendAlpha a b) 0 q v t = 0 := by
  simp only [nonolPendConstraint_apply, explicitConstraint_apply, nonolPendAlpha_apply,
    projFirst_apply]
  change a * (v 1 * v 3 * (q 1 - q 3) - q 2 * v 1 * v 2 + q 0 * v 0 * v 3) +
      b * (v 0 * v 2 * (q 2 - q 0) - q 1 * v 1 * v 2 + q 3 * v 0 * v 3) = 0 ↔
    v 3 - ((b * (q 0 - q 2) * v 0 + (b * q 1 + a * q 2) * v 1) /
      ((a * q 0 + b * q 3) * v 0 + a * (q 1 - q 3) * v 1)) * v 2 = 0
  rw [sub_eq_zero, div_mul_eq_mul_div, eq_comm (a := v 3), div_eq_iff hden, eq_comm]
  constructor <;> intro h <;> linarith

/-- General graph curve kinematic constraint `ȳ - g(x̄) = 0` (`nonolesempi.tex:618-621`)
requiring the intersection point `(x̄, ȳ)` of the two velocity normal lines to lie on `y = g(x)`.
-/
noncomputable def graphIntersectionConstraint (g : ℝ → ℝ) :
    (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ → ℝ := fun q v _ ↦
  let p := intersectionPoint (q 0) (q 1) (q 2) (q 3) (v 0) (v 1) (v 2) (v 3)
  p.2 - g p.1

theorem graphIntersectionConstraint_def (g : ℝ → ℝ) :
    graphIntersectionConstraint g = fun q v _ ↦
      let p := intersectionPoint (q 0) (q 1) (q 2) (q 3) (v 0) (v 1) (v 2) (v 3)
      p.2 - g p.1 := by rfl

@[simp] theorem graphIntersectionConstraint_apply (g : ℝ → ℝ) (q v : Fin 4 → ℝ) (t : ℝ) :
    graphIntersectionConstraint g q v t =
      let p := intersectionPoint (q 0) (q 1) (q 2) (q 3) (v 0) (v 1) (v 2) (v 3)
      p.2 - g p.1 := by rfl

/-- Zero-locus equivalence `graphIntersectionConstraint g q v t = 0 ↔ ȳ = g(x̄)`. -/
theorem graphIntersectionConstraint_eq_zero_iff (g : ℝ → ℝ) (q v : Fin 4 → ℝ) (t : ℝ) :
    graphIntersectionConstraint g q v t = 0 ↔
      let p := intersectionPoint (q 0) (q 1) (q 2) (q 3) (v 0) (v 1) (v 2) (v 3)
      p.2 = g p.1 := by
  simp only [graphIntersectionConstraint_apply, sub_eq_zero]

/-- When `v₀ v₃ - v₂ v₁ ≠ 0`, a common intersection point `(x, y)` of the two normal lines lies
on the curve `y = g(x)` if and only if `graphIntersectionConstraint g q v t = 0`. -/
theorem normalLines_on_graph_iff (g : ℝ → ℝ) (q v : Fin 4 → ℝ) (t : ℝ)
    (hdet : v 0 * v 3 - v 2 * v 1 ≠ 0) :
    (∃ x y : ℝ, normalLine (q 0) (q 1) (v 0) (v 1) x y ∧
      normalLine (q 2) (q 3) (v 2) (v 3) x y ∧ y = g x) ↔
      graphIntersectionConstraint g q v t = 0 := by
  rw [graphIntersectionConstraint_eq_zero_iff]
  constructor
  · rintro ⟨x, y, h1, h2, hy⟩
    have hpt : (x, y) = intersectionPoint (q 0) (q 1) (q 2) (q 3) (v 0) (v 1) (v 2) (v 3) :=
      (normalLines_iff_eq_intersectionPoint hdet).mp ⟨h1, h2⟩
    rcases Prod.ext_iff.mp hpt with ⟨rfl, rfl⟩
    exact hy
  · intro hg
    let p := intersectionPoint (q 0) (q 1) (q 2) (q 3) (v 0) (v 1) (v 2) (v 3)
    have hmem := intersectionPoint_mem_normalLines (x₁ := q 0) (y₁ := q 1) (x₂ := q 2)
      (y₂ := q 3) (vx₁ := v 0) (vy₁ := v 1) (vx₂ := v 2) (vy₂ := v 3) hdet
    exact ⟨p.1, p.2, hmem.1, hmem.2, hg⟩

/-- Specialization of `graphIntersectionConstraint` to the line `y = -(a/b) x` (`b ≠ 0`),
recovering `nonolPendConstraint a b q v t = 0`. -/
theorem graphIntersectionConstraint_line_iff (a b : ℝ) (hb : b ≠ 0) (q v : Fin 4 → ℝ) (t : ℝ)
    (hdet : v 0 * v 3 - v 2 * v 1 ≠ 0) :
    graphIntersectionConstraint (fun x ↦ -(a / b) * x) q v t = 0 ↔
      nonolPendConstraint a b q v t = 0 := by
  have hline := intersectionPoint_on_line_iff a b q v t hdet
  dsimp only at hline
  rw [graphIntersectionConstraint_eq_zero_iff, ← hline]
  dsimp only
  set p := intersectionPoint (q 0) (q 1) (q 2) (q 3) (v 0) (v 1) (v 2) (v 3)
  constructor
  · intro h; rw [h]; field_simp [hb]; ring
  · intro h; apply mul_left_cancel₀ hb; field_simp [hb]; linarith

end Example5

end Papers.arxiv_2305_17136
