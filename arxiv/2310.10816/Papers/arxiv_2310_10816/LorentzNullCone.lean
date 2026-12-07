module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergei Drozdov, "Egan conjecture holds",
arXiv:2310.10816 (arXiv:2310.10816v2, 2023-10-16), https://arxiv.org/abs/2310.10816v2.
Original paper copyright © 2023 Sergei Drozdov, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see Section 5
of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author or licensor is implied.
See README.md. -/

public import Papers.arxiv_2310_10816.LorentzSVD
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lorentzian Null-Cone Trace Inequality and Three-Dimensional Equality

This module formalizes the Lorentzian null-cone trace lemma from Sergei Drozdov's proof of Egan's
conjecture (`arXiv:2310.10816v2`, Section 2, Steps 5–6):

1. **Lorentzian metric diagonal (`lorentzMetricDiag`,
   `lorentzSignDiag_mul_lorentzSingularDiag`)**: signature-`(1, n - 1)` diagonal matrix
   `diagonal (m 0, -m 1, ..., -m (n - 1))` and identification with
   `lorentzSignDiag n * lorentzSingularDiag n K L`.
2. **Lorentzian null-cone trace inequality (`trace_lorentzMetricDiag_nonneg`)**: for `3 ≤ n` and
   `m i > 0`, if `n × n` matrices `U, V` have positive top rows, null columns under
   `M = lorentzMetricDiag m`, and `Uᵀ * V` is diagonal with positive diagonal entries, then
   `0 ≤ M.trace`.
3. **Three-dimensional trace equality (`trace_lorentzMetricDiag_eq_zero_three`)**: when `n = 3`, the
   same hypotheses force `M.trace = 0`.

## Main declarations (in namespace `Papers.arxiv_2310_10816`)

* `lorentzMetricDiag`, `lorentzSignDiag_mul_lorentzSingularDiag`.
* `trace_lorentzMetricDiag_nonneg`.
* `trace_lorentzMetricDiag_eq_zero_three`.

## Source correspondence

* Section 2, Step 5 (`\eqref{eq:g}`): `lorentzMetricDiag`, `trace_lorentzMetricDiag_nonneg`.
* Section 2, Step 6: `trace_lorentzMetricDiag_eq_zero_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_10816

open Matrix

/-- General Lorentzian metric diagonal matrix `diagonal (m 0, -m 1, ..., -m (n - 1))`. -/
def lorentzMetricDiag {n : ℕ} (m : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then m i else -m i

/-- Definitional unfolding of `lorentzMetricDiag`. -/
theorem lorentzMetricDiag_def {n : ℕ} (m : Fin n → ℝ) :
    lorentzMetricDiag m = Matrix.diagonal fun i : Fin n ↦ if i.1 = 0 then m i else -m i := rfl

@[simp, grind =]
theorem lorentzMetricDiag_apply {n : ℕ} (m : Fin n → ℝ) (i j : Fin n) :
    lorentzMetricDiag m i j = if i = j then (if i.1 = 0 then m i else -m i) else 0 := by
  rw [lorentzMetricDiag, diagonal_apply]

@[simp]
theorem lorentzMetricDiag_transpose {n : ℕ} (m : Fin n → ℝ) :
    (lorentzMetricDiag m)ᵀ = lorentzMetricDiag m := by
  rw [lorentzMetricDiag, diagonal_transpose]

/-- Expresses `lorentzSignDiag n * lorentzSingularDiag n K L` as `lorentzMetricDiag`. -/
theorem lorentzSignDiag_mul_lorentzSingularDiag (n : ℕ) (K L : ℝ) :
    lorentzSignDiag n * lorentzSingularDiag n K L =
      lorentzMetricDiag fun i : Fin n ↦ if i.1 = 0 then K else if i.1 = 1 then L else 1 := by
  rw [lorentzSignDiag_def, lorentzSingularDiag_def, lorentzMetricDiag, diagonal_mul_diagonal]
  congr 1; ext i
  by_cases hi0 : i.1 = 0
  · simp [hi0]
  · by_cases hi1 : i.1 = 1 <;> simp [hi0, hi1]

private lemma transpose_mul_lorentzMetricDiag_mul_diag {n : ℕ} (hn : 0 < n)
    (X Y : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ) (j : Fin n) :
    (Xᵀ * lorentzMetricDiag m * Y) j j =
      m ⟨0, hn⟩ * X ⟨0, hn⟩ j * Y ⟨0, hn⟩ j -
        ∑ k ∈ Finset.univ.erase ⟨0, hn⟩, m k * X k j * Y k j := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hXM : ∀ k : Fin n,
      (Xᵀ * lorentzMetricDiag m) j k = X k j * if k.1 = 0 then m k else -m k := fun k ↦ by
    rw [lorentzMetricDiag, Matrix.mul_diagonal, transpose_apply]
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h0 : (Xᵀ * lorentzMetricDiag m) j i₀ * Y i₀ j = m i₀ * X i₀ j * Y i₀ j := by
    rw [hXM]; simp only [i₀, ↓reduceIte]; ring
  have hrest :
      ∑ k ∈ Finset.univ.erase i₀, (Xᵀ * lorentzMetricDiag m) j k * Y k j =
        -∑ k ∈ Finset.univ.erase i₀, m k * X k j * Y k j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    rw [hXM]; simp only [hk0, ↓reduceIte]; ring
  rw [h0, hrest, sub_eq_add_neg]

private lemma mul_diag_inv_eq_one {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hUV_off : ∀ i j, i ≠ j → (Uᵀ * V) i j = 0)
    (hUV_diag : ∀ j, 0 < (Uᵀ * V) j j) :
    Uᵀ * (V * Matrix.diagonal fun j ↦ ((Uᵀ * V) j j)⁻¹) = 1 :=
  Matrix.ext fun i j ↦ by
    rw [← Matrix.mul_assoc, Matrix.mul_diagonal, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [(hUV_diag i).ne']
    · simp [hij, hUV_off i j hij]

/-- Lorentzian null-cone trace inequality: for `3 ≤ n` and `m i > 0`, if `U` and `V` have
positive top rows, null columns under `M = lorentzMetricDiag m`, and `Uᵀ * V` is diagonal with
positive diagonal entries, then `0 ≤ M.trace`. -/
theorem trace_lorentzMetricDiag_nonneg {n : ℕ} (hn : 3 ≤ n)
    {U V : Matrix (Fin n) (Fin n) ℝ} {m : Fin n → ℝ}
    (hU0 : ∀ j, 0 < U ⟨0, by omega⟩ j) (hV0 : ∀ j, 0 < V ⟨0, by omega⟩ j)
    (hm : ∀ i, 0 < m i)
    (hUMU : ∀ j, (Uᵀ * lorentzMetricDiag m * U) j j = 0)
    (hVMV : ∀ j, (Vᵀ * lorentzMetricDiag m * V) j j = 0)
    (hUV_off : ∀ i j, i ≠ j → (Uᵀ * V) i j = 0)
    (hUV_diag : ∀ j, 0 < (Uᵀ * V) j j) :
    0 ≤ (lorentzMetricDiag m).trace := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j ↦ ((Uᵀ * V) j j)⁻¹
  have hVDU : (V * Dinv) * Uᵀ = 1 := mul_eq_one_comm.mp (mul_diag_inv_eq_one hUV_off hUV_diag)
  have htr :
      (lorentzMetricDiag m).trace =
        ∑ j : Fin n, (Uᵀ * lorentzMetricDiag m * V) j j * ((Uᵀ * V) j j)⁻¹ := by
    calc
      (lorentzMetricDiag m).trace
          = ((lorentzMetricDiag m * (V * Dinv)) * Uᵀ).trace := by
            rw [Matrix.mul_assoc, hVDU, Matrix.mul_one]
      _ = ((Uᵀ * lorentzMetricDiag m * V) * Dinv).trace := by
            rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ j : Fin n, (Uᵀ * lorentzMetricDiag m * V) j j * ((Uᵀ * V) j j)⁻¹ := by
            simp [Dinv, trace, diag_apply, Matrix.mul_diagonal]
  rw [htr]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (inv_nonneg.mpr (hUV_diag j).le)
  have hn0 : 0 < n := by omega
  rw [transpose_mul_lorentzMetricDiag_mul_diag hn0 U V m j]
  let s := Finset.univ.erase i₀
  have hU_eq : ∑ k ∈ s, (Real.sqrt (m k) * U k j) ^ 2 = m i₀ * U i₀ j * U i₀ j := by
    have h := hUMU j; rw [transpose_mul_lorentzMetricDiag_mul_diag hn0 U U m j] at h
    have hsum : ∑ k ∈ s, (Real.sqrt (m k) * U k j) ^ 2 = ∑ k ∈ s, m k * U k j * U k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hm k).le]; ring
    linarith
  have hV_eq : ∑ k ∈ s, (Real.sqrt (m k) * V k j) ^ 2 = m i₀ * V i₀ j * V i₀ j := by
    have h := hVMV j; rw [transpose_mul_lorentzMetricDiag_mul_diag hn0 V V m j] at h
    have hsum : ∑ k ∈ s, (Real.sqrt (m k) * V k j) ^ 2 = ∑ k ∈ s, m k * V k j * V k j :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hm k).le]; ring
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun k ↦ Real.sqrt (m k) * U k j) (fun k ↦ Real.sqrt (m k) * V k j)
  have hcs_lhs :
      ∑ k ∈ s, (Real.sqrt (m k) * U k j) * (Real.sqrt (m k) * V k j) =
        ∑ k ∈ s, m k * U k j * V k j :=
    Finset.sum_congr rfl fun k _ ↦ by
      linear_combination U k j * V k j * Real.mul_self_sqrt (hm k).le
  rw [hcs_lhs, hU_eq, hV_eq] at hcs
  have hpos : 0 < m i₀ * U i₀ j * V i₀ j := mul_pos (mul_pos (hm i₀) (hU0 j)) (hV0 j)
  nlinarith

private lemma fin3_lorentz_entry (X Y : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℝ) (i j : Fin 3) :
    (Xᵀ * lorentzMetricDiag m * Y) i j =
      m 0 * X 0 i * Y 0 j - m 1 * X 1 i * Y 1 j - m 2 * X 2 i * Y 2 j := by
  have hXM : ∀ k : Fin 3,
      (Xᵀ * lorentzMetricDiag m) i k = X k i * if k.1 = 0 then m k else -m k := fun k ↦ by
    rw [lorentzMetricDiag, Matrix.mul_diagonal, transpose_apply]
  rw [Matrix.mul_apply, Fin.sum_univ_three, hXM 0, hXM 1, hXM 2]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero]
  ring

private lemma offDiag_pos_of_null_fin3 {U V₁ : Matrix (Fin 3) (Fin 3) ℝ} {m : Fin 3 → ℝ}
    (hU0 : ∀ j, 0 < U 0 j) (hm : ∀ i, 0 < m i)
    (hUMU : ∀ j, (Uᵀ * lorentzMetricDiag m * U) j j = 0)
    (hV₁tU : V₁ᵀ * U = 1) {i j : Fin 3} (hij : i ≠ j) :
    0 < (Uᵀ * lorentzMetricDiag m * U) i j := by
  have hi_null : m 0 * U 0 i * U 0 i - m 1 * U 1 i * U 1 i - m 2 * U 2 i * U 2 i = 0 := by
    simpa only [fin3_lorentz_entry] using hUMU i
  have hj_null : m 0 * U 0 j * U 0 j - m 1 * U 1 j * U 1 j - m 2 * U 2 j * U 2 j = 0 := by
    simpa only [fin3_lorentz_entry] using hUMU j
  have hid :
      2 * U 0 i * U 0 j * (Uᵀ * lorentzMetricDiag m * U) i j =
        m 1 * (U 0 i * U 1 j - U 0 j * U 1 i) ^ 2 +
          m 2 * (U 0 i * U 2 j - U 0 j * U 2 i) ^ 2 := by
    rw [fin3_lorentz_entry]
    linear_combination (U 0 i) ^ 2 * hj_null + (U 0 j) ^ 2 * hi_null
  by_contra! hA_np
  have hprod_np : 2 * U 0 i * U 0 j * (Uᵀ * lorentzMetricDiag m * U) i j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg zero_le_two (hU0 i).le) (hU0 j).le) hA_np
  have hm1 := hm 1; have hm2 := hm 2
  have hp1 : U 0 i * U 1 j - U 0 j * U 1 i = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hp2 : U 0 i * U 2 j - U 0 j * U 2 i = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hij0 : V₁ 0 i * U 0 j + V₁ 1 i * U 1 j + V₁ 2 i * U 2 j = 0 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
      Matrix.one_apply_ne hij] using congr_fun (congr_fun hV₁tU i) j
  have hii1 : V₁ 0 i * U 0 i + V₁ 1 i * U 1 i + V₁ 2 i * U 2 i = 1 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, Matrix.one_apply_eq] using
      congr_fun (congr_fun hV₁tU i) i
  have hU0j_zero : U 0 j = 0 := by
    linear_combination U 0 i * hij0 - U 0 j * hii1 - V₁ 1 i * hp1 - V₁ 2 i * hp2
  exact (hU0 j).ne' hU0j_zero

private lemma gram_minor_pos_fin3 {U V₁ : Matrix (Fin 3) (Fin 3) ℝ}
    (hV₁0 : ∀ j, 0 < V₁ 0 j) (hUV₁ : Uᵀ * V₁ = 1) {i j : Fin 3} (hij : i ≠ j) :
    0 < (V₁ᵀ * V₁) i i * (V₁ᵀ * V₁) j j - (V₁ᵀ * V₁) i j ^ 2 := by
  have hid :
      (V₁ᵀ * V₁) i i * (V₁ᵀ * V₁) j j - (V₁ᵀ * V₁) i j ^ 2 =
        (V₁ 0 i * V₁ 1 j - V₁ 1 i * V₁ 0 j) ^ 2 +
          (V₁ 0 i * V₁ 2 j - V₁ 2 i * V₁ 0 j) ^ 2 +
          (V₁ 1 i * V₁ 2 j - V₁ 2 i * V₁ 1 j) ^ 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]; ring
  by_contra! h_np
  have g1 : V₁ 0 i * V₁ 1 j - V₁ 1 i * V₁ 0 j = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have g2 : V₁ 0 i * V₁ 2 j - V₁ 2 i * V₁ 0 j = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have gij0 : U 0 i * V₁ 0 j + U 1 i * V₁ 1 j + U 2 i * V₁ 2 j = 0 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
      Matrix.one_apply_ne hij] using congr_fun (congr_fun hUV₁ i) j
  have gii1 : U 0 i * V₁ 0 i + U 1 i * V₁ 1 i + U 2 i * V₁ 2 i = 1 := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, Matrix.one_apply_eq] using
      congr_fun (congr_fun hUV₁ i) i
  have hV0j_zero : V₁ 0 j = 0 := by
    linear_combination V₁ 0 i * gij0 - V₁ 0 j * gii1 - U 1 i * g1 - U 2 i * g2
  exact (hV₁0 j).ne' hV0j_zero

private lemma neg_cube_sum_contradiction {μ X Y Z : ℝ}
    (hμ : 0 < μ) (hX : 0 < X) (hY : Y < 0) (hZ : Z < 0) (hS : 0 < X + Y + Z)
    (hid : μ * (X + Y) * (X + Z) + X ^ 3 * (X + Y + Z) = 0) : False := by
  have h1 : 0 < μ * (X + Y) * (X + Z) := mul_pos (mul_pos hμ (by linarith)) (by linarith)
  have h2 : 0 < X ^ 3 * (X + Y + Z) := mul_pos (pow_pos hX 3) hS
  linarith

private lemma sum_not_pos_of_relations {a b c k1 k2 k3 m1 m2 m3 P Q R : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hk1 : 0 < k1) (hk2 : 0 < k2) (hk3 : 0 < k3)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (E0 : k1 * (P + Q) + a * P * Q = 0)
    (E1 : k2 * (P + R) + b * P * R = 0)
    (E2 : k3 * (Q + R) + c * Q * R = 0)
    (I1 : m1 * (P + Q) * (P + R) + P ^ 3 * (P + Q + R) = 0)
    (I2 : m2 * (P + Q) * (Q + R) + Q ^ 3 * (P + Q + R) = 0)
    (I3 : m3 * (P + R) * (Q + R) + R ^ 3 * (P + Q + R) = 0) :
    ¬ 0 < P + Q + R := by
  intro hS
  have hP0 : P ≠ 0 := fun hP ↦ by
    have hQ : Q = 0 := mul_eq_zero.mp (by rw [hP] at E0; linarith) |>.resolve_left hk1.ne'
    have hR : R = 0 := mul_eq_zero.mp (by rw [hP] at E1; linarith) |>.resolve_left hk2.ne'
    linarith
  have hQ0 : Q ≠ 0 := fun hQ ↦ by
    have hP : P = 0 := mul_eq_zero.mp (by rw [hQ] at E0; linarith) |>.resolve_left hk1.ne'
    have hR : R = 0 := mul_eq_zero.mp (by rw [hQ] at E2; linarith) |>.resolve_left hk3.ne'
    linarith
  have hR0 : R ≠ 0 := fun hR ↦ by
    have hP : P = 0 := mul_eq_zero.mp (by rw [hR] at E1; linarith) |>.resolve_left hk2.ne'
    have hQ : Q = 0 := mul_eq_zero.mp (by rw [hR] at E2; linarith) |>.resolve_left hk3.ne'
    linarith
  rcases lt_or_gt_of_ne hP0 with hP | hP <;>
    rcases lt_or_gt_of_ne hQ0 with hQ | hQ <;>
    rcases lt_or_gt_of_ne hR0 with hR | hR
  · linarith
  · exact neg_cube_sum_contradiction hm3 hR hP hQ (by linarith)
      (by linear_combination I3)
  · exact neg_cube_sum_contradiction hm2 hQ hP hR (by linarith)
      (by linear_combination I2)
  · linarith [E2, mul_pos hk3 (add_pos hQ hR), mul_pos hc (mul_pos hQ hR)]
  · exact neg_cube_sum_contradiction hm1 hP hQ hR hS I1
  · linarith [E1, mul_pos hk2 (add_pos hP hR), mul_pos hb (mul_pos hP hR)]
  · linarith [E0, mul_pos hk1 (add_pos hP hQ), mul_pos ha (mul_pos hP hQ)]
  · linarith [E0, mul_pos hk1 (add_pos hP hQ), mul_pos ha (mul_pos hP hQ)]

private lemma sum_eq_zero_of_cone_gram_fin3 {a b c x y z p q r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : 0 < x * y - p ^ 2) (hxz : 0 < x * z - q ^ 2) (hyz : 0 < y * z - r ^ 2)
    (hS_nonneg : 0 ≤ c * p + b * q + a * r)
    (e0 : x * (c * p + b * q) + a * p * q = 0)
    (e1 : y * (c * p + a * r) + b * p * r = 0)
    (e2 : z * (b * q + a * r) + c * q * r = 0) :
    c * p + b * q + a * r = 0 := by
  have hnot := sum_not_pos_of_relations ha hb hc
    (mul_pos (mul_pos hb hc) hx) (mul_pos (mul_pos ha hc) hy) (mul_pos (mul_pos ha hb) hz)
    (mul_pos (pow_pos hc 2) hxy) (mul_pos (pow_pos hb 2) hxz) (mul_pos (pow_pos ha 2) hyz)
    (P := c * p) (Q := b * q) (R := a * r)
    (by linear_combination b * c * e0)
    (by linear_combination a * c * e1)
    (by linear_combination a * b * e2)
    (by linear_combination c ^ 2 * y * (c * p + a * r) * e0 - c ^ 2 * a * p * q * e1)
    (by linear_combination b ^ 2 * z * (b * q + a * r) * e0 - b ^ 2 * a * p * q * e2)
    (by linear_combination a ^ 2 * z * (b * q + a * r) * e1 - a ^ 2 * b * p * r * e2)
  linarith

/-- Three-dimensional Lorentzian null-cone trace equality: for `n = 3` and `m i > 0`, if `U` and
`V` have positive top rows, null columns under `M = lorentzMetricDiag m`, and `Uᵀ * V` is diagonal
with positive diagonal entries, then `M.trace = 0`. -/
theorem trace_lorentzMetricDiag_eq_zero_three
    {U V : Matrix (Fin 3) (Fin 3) ℝ} {m : Fin 3 → ℝ}
    (hU0 : ∀ j, 0 < U 0 j) (hV0 : ∀ j, 0 < V 0 j)
    (hm : ∀ i, 0 < m i)
    (hUMU : ∀ j, (Uᵀ * lorentzMetricDiag m * U) j j = 0)
    (hVMV : ∀ j, (Vᵀ * lorentzMetricDiag m * V) j j = 0)
    (hUV_off : ∀ i j, i ≠ j → (Uᵀ * V) i j = 0)
    (hUV_diag : ∀ j, 0 < (Uᵀ * V) j j) :
    (lorentzMetricDiag m).trace = 0 := by
  let M := lorentzMetricDiag m
  have htr_nonneg : 0 ≤ M.trace :=
    trace_lorentzMetricDiag_nonneg (by decide : 3 ≤ 3) hU0 hV0 hm hUMU hVMV hUV_off hUV_diag
  let Dinv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun j ↦ ((Uᵀ * V) j j)⁻¹
  let V₁ : Matrix (Fin 3) (Fin 3) ℝ := V * Dinv
  have hUV₁ : Uᵀ * V₁ = 1 := mul_diag_inv_eq_one hUV_off hUV_diag
  have hV₁U : V₁ * Uᵀ = 1 := mul_eq_one_comm.mp hUV₁
  have hUV₁t : U * V₁ᵀ = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using
      congr_arg Matrix.transpose hV₁U
  have hV₁tU : V₁ᵀ * U = 1 := by
    simpa only [transpose_mul, transpose_transpose, transpose_one] using
      congr_arg Matrix.transpose hUV₁
  have hV₁0 : ∀ j, 0 < V₁ 0 j := fun j ↦ by
    simp only [V₁, Dinv, Matrix.mul_diagonal]
    exact mul_pos (hV0 j) (inv_pos.mpr (hUV_diag j))
  have hV₁MV₁ : ∀ j, (V₁ᵀ * M * V₁) j j = 0 := fun j ↦ by
    have heq : V₁ᵀ * M * V₁ = Dinv * (Vᵀ * M * V) * Dinv := by
      simp only [V₁, Dinv, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    rw [heq, Matrix.mul_diagonal, Matrix.diagonal_mul, hVMV j]; ring
  let A := Uᵀ * M * U
  let H := V₁ᵀ * V₁
  have hA_symm : ∀ i j, A i j = A j i := fun i j ↦ by
    dsimp only [A, M]; rw [fin3_lorentz_entry, fin3_lorentz_entry]; ring
  have hH_symm : ∀ i j, H i j = H j i := fun i j ↦ by
    simp only [H, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]; ring
  have hH_diag_pos : ∀ i, 0 < H i i := fun i ↦ by
    simp only [H, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]; nlinarith [hV₁0 i]
  have hUH : U * H = V₁ := by
    calc
      U * H = (U * V₁ᵀ) * V₁ := by simp only [H, Matrix.mul_assoc]
      _ = V₁ := by rw [hUV₁t, Matrix.one_mul]
  have hHAH : H * A * H = V₁ᵀ * M * V₁ := by
    have hHt : Hᵀ = H := by simp only [H, transpose_mul, transpose_transpose]
    calc
      H * A * H = Hᵀ * (Uᵀ * M * U) * H := by rw [hHt]
      _ = (U * H)ᵀ * M * (U * H) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = V₁ᵀ * M * V₁ := by rw [hUH]
  have htr_AH : M.trace = (A * H).trace := by
    calc
      M.trace = ((M * V₁) * Uᵀ).trace := by rw [Matrix.mul_assoc, hV₁U, Matrix.mul_one]
      _ = (Uᵀ * M * (U * H)).trace := by rw [trace_mul_comm, hUH]; simp only [Matrix.mul_assoc]
      _ = (A * H).trace := by simp only [A, Matrix.mul_assoc]
  have hA00 : A 0 0 = 0 := hUMU 0
  have hA11 : A 1 1 = 0 := hUMU 1
  have hA22 : A 2 2 = 0 := hUMU 2
  have hA10 : A 1 0 = A 0 1 := hA_symm 1 0
  have hA20 : A 2 0 = A 0 2 := hA_symm 2 0
  have hA21 : A 2 1 = A 1 2 := hA_symm 2 1
  have hH10 : H 1 0 = H 0 1 := hH_symm 1 0
  have hH20 : H 2 0 = H 0 2 := hH_symm 2 0
  have hH21 : H 2 1 = H 1 2 := hH_symm 2 1
  have htr_eq : M.trace = 2 * (A 0 1 * H 0 1 + A 0 2 * H 0 2 + A 1 2 * H 1 2) := by
    rw [htr_AH]
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_three, hA00, hA11, hA22, hA10,
      hA20, hA21, hH10, hH20, hH21]
    ring
  have e0 : H 0 0 * (A 0 1 * H 0 1 + A 0 2 * H 0 2) + A 1 2 * H 0 1 * H 0 2 = 0 := by
    have h0 := hV₁MV₁ 0; rw [← hHAH] at h0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hA00, hA11, hA22, hA10, hA20, hA21, hH10,
      hH20] at h0
    linarith
  have e1 : H 1 1 * (A 0 1 * H 0 1 + A 1 2 * H 1 2) + A 0 2 * H 0 1 * H 1 2 = 0 := by
    have h1 := hV₁MV₁ 1; rw [← hHAH] at h1
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hA00, hA11, hA22, hA10, hA20, hA21, hH10,
      hH21] at h1
    linarith
  have e2 : H 2 2 * (A 0 2 * H 0 2 + A 1 2 * H 1 2) + A 0 1 * H 0 2 * H 1 2 = 0 := by
    have h2 := hV₁MV₁ 2; rw [← hHAH] at h2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hA00, hA11, hA22, hA10, hA20, hA21, hH20,
      hH21] at h2
    linarith
  have hS0 : A 0 1 * H 0 1 + A 0 2 * H 0 2 + A 1 2 * H 1 2 = 0 :=
    sum_eq_zero_of_cone_gram_fin3
      (offDiag_pos_of_null_fin3 hU0 hm hUMU hV₁tU (by decide))
      (offDiag_pos_of_null_fin3 hU0 hm hUMU hV₁tU (by decide))
      (offDiag_pos_of_null_fin3 hU0 hm hUMU hV₁tU (by decide))
      (hH_diag_pos 0) (hH_diag_pos 1) (hH_diag_pos 2)
      (gram_minor_pos_fin3 hV₁0 hUV₁ (by decide))
      (gram_minor_pos_fin3 hV₁0 hUV₁ (by decide))
      (gram_minor_pos_fin3 hV₁0 hUV₁ (by decide))
      (by linarith) e0 e1 e2
  linarith

end Papers.arxiv_2310_10816
