module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.OddBoundaryParseval

/-!
# Odd-Degree Boundary Algebra (Section 6)

Exact algebraic replacement for equation `(40)` (`main.tex:571-579`) in Section 6 of Benjamin
Bedert, *"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`), proved under
standard Lean axioms.

## Main declarations

- `exists_abs_Bl_gt_abs_im_B0`: exact boundary inequality replacing `(40)` on `‖B_l(θ)‖` vs
  `|Im B_0(θ)|` via polynomial divisibility by `X^D - 1` over `ℤ[X]`, telescoping Fourier
  inversion, and `[0, 1]` integration.

## Source correspondence

- `main.tex:540-591`: odd-degree boundary comparison replacing `(40)` (`main.tex:579`).

## Formalization Notes

- Discrepancy 6 in `README.md#formalization-notes`: `(40)` (`main.tex:579`) asserts
  `|Im B_l| ≥ |Im B_0| + κ`, which
  fails for `K_l = K_0` (e.g. `D = 4`, `ε = (0, 1, 0, -1)`, `K_l = K_0 = {1}`); replacing
  `|Im B_l|` by `‖B_l‖` recovers the exact `signchange` input.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset

public section

/-- Algebraic boundary dominance for odd degrees (`main.tex:540-591`, replacing `(40)`):
for any `M ≥ 2` (`D = 2 * M`), an even tail remainder `rTop < D`, a `D`-periodic antisymmetric
odd-supported sequence `εZ : ℤ → ℤ`, finite odd-integer flip sets `K₀, K_l` of positive integers,
and tail signs `tail : ℕ → ℤ` matching `±εZ m` on odd `m < rTop`, if `‖B_l θ‖ ≤ |(B_0 θ).im|`
holds for all `θ : ℝ`, then necessarily `K_l = ∅`, `tail` is unflipped on odd `m < rTop`,
`K₀ = ∅`, and `‖B_l θ‖ = |(B_0 θ).im|` identically. -/
theorem exists_abs_Bl_gt_abs_im_B0 {M rTop : ℕ} (hM : 2 ≤ M)
    (hrTop : rTop < 2 * M) (hrEven : Even rTop) (εZ : ℤ → ℤ)
    (hper : ∀ k, εZ (k + (2 * M : ℤ)) = εZ k)
    (hsymm : ∀ k, εZ (-k) = -εZ k)
    (hodd : ∀ k : ℤ, Odd k → εZ k = 1 ∨ εZ k = -1)
    (heven : ∀ k : ℤ, Even k → εZ k = 0)
    (K₀ K_l : Finset ℕ) (hK₀_odd : ∀ n ∈ K₀, Odd n) (hK_l_odd : ∀ k ∈ K_l, Odd k)
    (tail : ℕ → ℤ)
    (htail : ∀ m < rTop, (Odd m → tail m = εZ (m : ℤ) ∨ tail m = -εZ (m : ℤ)) ∧
      (Even m → tail m = 0)) :
    let D := 2 * M
    let A₀ : ℝ → ℂ := fun θ ↦ ∑ m ∈ Finset.range D,
      (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ)
    let B₀ : ℝ → ℂ := fun θ ↦ -A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) *
      ∑ n ∈ K₀, (-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ)
    let B_l : ℝ → ℂ := fun θ ↦ A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) *
      (∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ) +
        ∑ k ∈ K_l, (2 * εZ (k : ℤ) : ℂ) * eUnit (-(k : ℝ) * θ))
    (∀ θ : ℝ, ‖B_l θ‖ ≤ |(B₀ θ).im|) →
      K_l = ∅ ∧ (∀ m < rTop, Odd m → tail m = εZ (m : ℤ)) ∧ K₀ = ∅ ∧
        ∀ θ : ℝ, ‖B_l θ‖ = |(B₀ θ).im| := by
  classical
  intro D A₀ B₀ B_l hle
  have hMpos : 0 < M := by omega
  have hDpos : 0 < D := by dsimp [D]; omega
  have hK₀_pos : ∀ n ∈ K₀, 1 ≤ n := fun n hn ↦ by
    rcases hK₀_odd n hn with ⟨t, rfl⟩; omega
  have hK_l_pos : ∀ k ∈ K_l, 1 ≤ k := fun k hk ↦ by
    rcases hK_l_odd k hk with ⟨t, rfl⟩; omega
  have hper_nat : ∀ q : ℕ, ∀ k : ℤ, εZ (k + (q : ℕ) * (D : ℤ)) = εZ k := fun q ↦ by
    induction q with
    | zero => intro k; simp
    | succ q ih =>
      intro k
      rw [show k + ((q + 1 : ℕ) : ℤ) * (D : ℤ) =
        (k + (q : ℕ) * (D : ℤ)) + (2 * M : ℤ) by dsimp [D]; ring]
      exact (hper _).trans (ih k)
  have hper_sub : ∀ m ∈ Finset.range D, εZ (((D : ℤ) - (m : ℤ))) = -εZ (m : ℤ) := fun m hm ↦ by
    rw [Finset.mem_range] at hm
    have h1 := hper (-(m : ℤ))
    have h2 : -(m : ℤ) + (2 * M : ℤ) = (D : ℤ) - (m : ℤ) := by dsimp [D]; ring
    rw [h2, hsymm] at h1; exact h1
  have hA0_conj : ∀ θ : ℝ, starRingEnd ℂ (A₀ θ) = -A₀ θ := fun θ ↦ by
    dsimp only [A₀]; rw [map_sum]
    have h0 : εZ 0 = 0 := heven 0 ⟨0, by ring⟩
    have hsplit : Finset.range D = insert 0 (Finset.Icc 1 (D - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    rw [Nat.cast_zero, h0, Int.cast_zero, zero_mul, map_zero, zero_add, zero_add,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun m _ ↦ D - m)
      (fun m hm ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega)
      (fun m hm ↦ ⟨D - m, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hm; omega),
        by rw [Finset.mem_Icc] at hm; omega⟩)
      (fun m hm ↦ by
        rw [Finset.mem_Icc] at hm
        rw [map_mul, map_intCast, ← eUnit_neg]
        have heq1 : -((((m : ℤ) - (M : ℤ) : ℤ) : ℝ) * θ) =
            ((((D - m : ℕ) : ℤ) - (M : ℤ) : ℤ) : ℝ) * θ := by
          rw [Nat.cast_sub (by omega : m ≤ D)]; dsimp [D]; push_cast; ring
        have hsym : εZ (((D - m : ℕ) : ℤ)) = -εZ (m : ℤ) := by
          rw [Nat.cast_sub (by omega : m ≤ D)]
          exact hper_sub m (Finset.mem_range.mpr (by omega))
        rw [heq1, hsym]; push_cast; ring)
  have hA0_re : ∀ θ : ℝ, (A₀ θ).re = 0 := fun θ ↦ by
    have h := congrArg Complex.re (hA0_conj θ)
    rw [Complex.conj_re, Complex.neg_re] at h; linarith
  let S₀ : ℝ → ℂ := fun θ ↦
    ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * (eUnit ((n : ℝ) * θ) + eUnit (-(n : ℝ) * θ))
  let U_l : ℝ → ℂ := fun θ ↦ ∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ) +
    ∑ k ∈ K_l, (2 * εZ (k : ℤ) : ℂ) * eUnit (-(k : ℝ) * θ)
  let G₀ : ℝ → ℂ := fun θ ↦ -A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * S₀ θ
  have hS0_conj : ∀ θ : ℝ, starRingEnd ℂ (S₀ θ) = S₀ θ := fun θ ↦ by
    dsimp only [S₀]; rw [map_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, map_neg, map_intCast, map_add, ← eUnit_neg, ← eUnit_neg]
    congr 1
    rw [show -(-(n : ℝ) * θ) = (n : ℝ) * θ by ring, add_comm, neg_mul]
  have hd_conj : ∀ θ : ℝ, starRingEnd ℂ (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) =
      -(eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) := fun θ ↦ by
    rw [map_sub, ← eUnit_neg, ← eUnit_neg, neg_mul, neg_neg]; ring
  have hB0_conj : ∀ θ : ℝ, (B₀ θ - starRingEnd ℂ (B₀ θ)) / 2 = G₀ θ := fun θ ↦ by
    have hB0_diff : (∑ n ∈ K₀, (-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ)) +
        ∑ n ∈ K₀, starRingEnd ℂ ((-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ)) =
        2 * S₀ θ := by
      rw [← Finset.sum_add_distrib]
      dsimp only [S₀]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, map_mul, map_neg, map_ofNat, map_intCast, ← eUnit_neg]
      simp only [neg_mul]; ring
    dsimp only [B₀, G₀]
    rw [map_add, map_neg, hA0_conj θ, neg_neg, map_mul, hd_conj θ, map_sum]
    calc (-A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) *
            ∑ n ∈ K₀, (-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ) -
          (A₀ θ + -(eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) *
            ∑ n ∈ K₀, starRingEnd ℂ ((-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ)))) / 2
        = (-2 * A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) *
            ((∑ n ∈ K₀, (-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ)) +
              ∑ n ∈ K₀, starRingEnd ℂ ((-2 * εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ)))) / 2 := by
          ring
      _ = -A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * S₀ θ := by
          rw [hB0_diff]; ring
  have hG0_eq_im : ∀ θ : ℝ, G₀ θ = Complex.I * ((B₀ θ).im : ℂ) := fun θ ↦ by
    rw [← hB0_conj θ, Complex.sub_conj]; push_cast; ring
  have hG0_conj : ∀ θ : ℝ, starRingEnd ℂ (G₀ θ) = -G₀ θ := fun θ ↦ by
    rw [hG0_eq_im]; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hBl_conj : ∀ θ : ℝ, starRingEnd ℂ (B_l θ) = -A₀ θ -
      (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * starRingEnd ℂ (U_l θ) := fun θ ↦ by
    change starRingEnd ℂ (A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * U_l θ) = _
    rw [map_add, hA0_conj θ, map_mul, hd_conj θ]; ring
  let W : ℝ → ℝ := fun θ ↦ ‖B_l θ‖ ^ 2 - |(B₀ θ).im| ^ 2
  have hW_nonpos : ∀ θ : ℝ, W θ ≤ 0 := fun θ ↦ by
    dsimp only [W]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hle θ) 2
    linarith
  let F₁ : ℝ → ℂ := fun θ ↦ -A₀ θ * (U_l θ + starRingEnd ℂ (U_l θ) + 2 * S₀ θ)
  let F₂ : ℝ → ℂ := fun θ ↦ (S₀ θ) ^ 2 - U_l θ * starRingEnd ℂ (U_l θ)
  have hW_alg : ∀ θ : ℝ, (W θ : ℂ) =
      (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * F₁ θ +
        (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) ^ 2 * F₂ θ := fun θ ↦ by
    have hBl_sq : (‖B_l θ‖ ^ 2 : ℂ) = B_l θ * starRingEnd ℂ (B_l θ) := by
      rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hIm_sq : ((|(B₀ θ).im| : ℝ) ^ 2 : ℂ) = -(G₀ θ ^ 2) := by
      rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, hG0_eq_im, mul_pow, Complex.I_sq]; ring
    dsimp only [W]
    rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, hBl_sq, hIm_sq, hBl_conj]
    dsimp only [F₁, F₂, B_l, G₀]
    change (A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * U_l θ) *
        (-A₀ θ - (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * starRingEnd ℂ (U_l θ)) -
      -((-A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * S₀ θ) ^ 2) = _
    ring
  let maxK₀ : ℕ := K₀.sup id
  let maxKl : ℕ := K_l.sup id
  let K_R : ℕ := maxK₀ + maxKl + rTop + 2
  let R_pos : ℤ[X] :=
    (∑ m ∈ Finset.range rTop, Polynomial.C (tail m) *
      (X ^ (K_R + m) + X ^ (K_R - m))) +
    (∑ k ∈ K_l, Polynomial.C (2 * εZ (k : ℤ)) *
      (X ^ (K_R - k) + X ^ (K_R + k))) +
    ∑ n ∈ K₀, Polynomial.C (-2 * εZ (n : ℤ)) * (X ^ (K_R + n) + X ^ (K_R - n))
  let A₀_pos : ℤ[X] := ∑ m ∈ Finset.range D, Polynomial.C (εZ (m : ℤ)) * X ^ m
  let P_F1 : ℤ[X] := -(A₀_pos * R_pos)
  let K_F1 : ℕ := M + K_R
  have hA0_pos_eval : ∀ θ : ℝ, A₀ θ = eUnit (-(M : ℝ) * θ) *
      (A₀_pos.map (Int.castRingHom ℂ)).eval (eUnit θ) := fun θ ↦ by
    dsimp only [A₀, A₀_pos]
    rw [Polynomial.map_sum, eval_finset_sum_c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hc : (Int.castRingHom ℂ) (εZ (m : ℤ)) = (εZ (m : ℤ) : ℂ) := rfl
    have hpow : (eUnit θ) ^ m = eUnit ((m : ℝ) * θ) := by
      rw [eUnit_apply, ← Complex.exp_nat_mul, eUnit_apply]; congr 1; push_cast; ring
    rw [hc, hpow, show eUnit (-(M : ℝ) * θ) * ((εZ (m : ℤ) : ℂ) * eUnit ((m : ℝ) * θ)) =
      (εZ (m : ℤ) : ℂ) * (eUnit (-(M : ℝ) * θ) * eUnit ((m : ℝ) * θ)) by ring, ← eUnit_add]
    congr 2; push_cast; ring
  have hR_pos_eval : ∀ θ : ℝ, U_l θ + starRingEnd ℂ (U_l θ) + 2 * S₀ θ =
      eUnit (-(K_R : ℝ) * θ) * (R_pos.map (Int.castRingHom ℂ)).eval (eUnit θ) := fun θ ↦ by
    have hpowZ : ∀ k : ℕ, k ≤ K_R →
        eUnit (-(K_R : ℝ) * θ) * ((eUnit θ) ^ (K_R + k) + (eUnit θ) ^ (K_R - k)) =
          eUnit ((k : ℝ) * θ) + eUnit (-(k : ℝ) * θ) := fun k hk ↦ by
      have hp : ∀ j : ℕ, (eUnit θ) ^ j = eUnit ((j : ℝ) * θ) := fun j ↦ by
        rw [eUnit_apply, ← Complex.exp_nat_mul, eUnit_apply]; congr 1; push_cast; ring
      rw [hp, hp, mul_add, ← eUnit_add, ← eUnit_add, Nat.cast_sub hk]
      congr 2 <;> [push_cast; push_cast] <;> ring
    dsimp only [U_l, S₀, R_pos]
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.map_sum, Polynomial.map_sum, Polynomial.map_sum,
      eval_finset_sum_c, eval_finset_sum_c, eval_finset_sum_c,
      mul_add, mul_add]
    simp_rw [Finset.mul_sum]
    have h1 : (∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ)) +
        starRingEnd ℂ (∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit ((m : ℝ) * θ)) =
        ∑ m ∈ Finset.range rTop, eUnit (-(K_R : ℝ) * θ) *
          ((Polynomial.C (tail m) * (X ^ (K_R + m) + X ^ (K_R - m))).map
            (Int.castRingHom ℂ)).eval (eUnit θ) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ K_R := by rw [Finset.mem_range] at hm; dsimp [K_R]; omega
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hc : (Int.castRingHom ℂ) (tail m) = (tail m : ℂ) := rfl
      rw [hc, show eUnit (-(K_R : ℝ) * θ) * ((tail m : ℂ) * ((eUnit θ) ^ (K_R + m) +
          (eUnit θ) ^ (K_R - m))) =
        (tail m : ℂ) * (eUnit (-(K_R : ℝ) * θ) * ((eUnit θ) ^ (K_R + m) +
          (eUnit θ) ^ (K_R - m))) by ring, hpowZ m hm_le]
      rw [map_mul, map_intCast, ← eUnit_neg, neg_mul]; ring
    have h2 : (∑ k ∈ K_l, (2 * εZ (k : ℤ) : ℂ) * eUnit (-(k : ℝ) * θ)) +
        starRingEnd ℂ (∑ k ∈ K_l, (2 * εZ (k : ℤ) : ℂ) * eUnit (-(k : ℝ) * θ)) =
        ∑ k ∈ K_l, eUnit (-(K_R : ℝ) * θ) *
          ((Polynomial.C (2 * εZ (k : ℤ)) * (X ^ (K_R - k) + X ^ (K_R + k))).map
            (Int.castRingHom ℂ)).eval (eUnit θ) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ K_R := by
        have : k ≤ maxKl := Finset.le_sup (f := id) hk
        dsimp [K_R]; omega
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hc : (Int.castRingHom ℂ) (2 * εZ (k : ℤ)) = (2 * εZ (k : ℤ) : ℂ) := by simp
      rw [hc, show eUnit (-(K_R : ℝ) * θ) * ((2 * εZ (k : ℤ) : ℂ) *
          ((eUnit θ) ^ (K_R - k) + (eUnit θ) ^ (K_R + k))) =
        (2 * εZ (k : ℤ) : ℂ) * (eUnit (-(K_R : ℝ) * θ) *
          ((eUnit θ) ^ (K_R + k) + (eUnit θ) ^ (K_R - k))) by ring, hpowZ k hk_le]
      rw [map_mul, map_mul, map_ofNat, map_intCast, ← eUnit_neg, neg_mul, neg_neg]
      ring
    have h3 : (∑ n ∈ K₀, 2 * ((-εZ (n : ℤ) : ℂ) *
          (eUnit ((n : ℝ) * θ) + eUnit (-(n : ℝ) * θ)))) =
        ∑ n ∈ K₀, eUnit (-(K_R : ℝ) * θ) *
          ((Polynomial.C (-2 * εZ (n : ℤ)) * (X ^ (K_R + n) + X ^ (K_R - n))).map
            (Int.castRingHom ℂ)).eval (eUnit θ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_le : n ≤ K_R := by
        have : n ≤ maxK₀ := Finset.le_sup (f := id) hn
        dsimp [K_R]; omega
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hc : (Int.castRingHom ℂ) (-2 * εZ (n : ℤ)) = (-2 * εZ (n : ℤ) : ℂ) := by simp
      rw [hc, show eUnit (-(K_R : ℝ) * θ) * ((-2 * εZ (n : ℤ) : ℂ) *
          ((eUnit θ) ^ (K_R + n) + (eUnit θ) ^ (K_R - n))) =
        (-2 * εZ (n : ℤ) : ℂ) * (eUnit (-(K_R : ℝ) * θ) *
          ((eUnit θ) ^ (K_R + n) + (eUnit θ) ^ (K_R - n))) by ring, hpowZ n hn_le]
      ring
    rw [← h1, ← h2, ← h3, map_add]; ring
  have hF1_eval : ∀ θ : ℝ, F₁ θ = eUnit (-(K_F1 : ℝ) * θ) *
      (P_F1.map (Int.castRingHom ℂ)).eval (eUnit θ) := fun θ ↦ by
    dsimp only [F₁, P_F1, K_F1]
    rw [hA0_pos_eval θ, hR_pos_eval θ, Polynomial.map_neg, Polynomial.map_mul,
      Polynomial.eval_neg, Polynomial.eval_mul]
    have hexp : eUnit (-(M : ℝ) * θ) * eUnit (-(K_R : ℝ) * θ) =
        eUnit (-((M + K_R : ℕ) : ℝ) * θ) := by
      rw [← eUnit_add]; congr 1; push_cast; ring
    calc -(eUnit (-(M : ℝ) * θ) * (A₀_pos.map (Int.castRingHom ℂ)).eval (eUnit θ)) *
          (eUnit (-(K_R : ℝ) * θ) * (R_pos.map (Int.castRingHom ℂ)).eval (eUnit θ))
        = (eUnit (-(M : ℝ) * θ) * eUnit (-(K_R : ℝ) * θ)) *
            -((A₀_pos.map (Int.castRingHom ℂ)).eval (eUnit θ) *
              (R_pos.map (Int.castRingHom ℂ)).eval (eUnit θ)) := by ring
      _ = eUnit (-((M + K_R : ℕ) : ℝ) * θ) * _ := by rw [hexp]
  let dFn : ℝ → ℂ := fun θ ↦ eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)
  have hd_deriv : ∀ θ : ℝ, HasDerivAt dFn
      (2 * (Real.pi : ℂ) * (M : ℂ) * Complex.I *
        (eUnit ((M : ℝ) * θ) + eUnit (-(M : ℝ) * θ))) θ := fun θ ↦ by
    have h1 := deriv_eUnit_mul_at (M : ℝ) θ
    have h2 := deriv_eUnit_mul_at (-(M : ℝ)) θ
    refine (h1.sub h2).congr_deriv ?_
    push_cast; ring
  let W_C : ℝ → ℂ := fun θ ↦ dFn θ * F₁ θ + dFn θ ^ 2 * F₂ θ
  have hF1_cont_deriv : ∃ F₁' : ℝ → ℂ, ∀ θ, HasDerivAt F₁ (F₁' θ) θ := by
    have hA_d : ∃ A₀' : ℝ → ℂ, ∀ θ, HasDerivAt A₀ (A₀' θ) θ := by
      refine ⟨fun θ ↦ ∑ m ∈ Finset.range D, (εZ (m : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * (((m : ℤ) - (M : ℤ) : ℤ) : ℂ) * Complex.I *
            eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ)), fun θ ↦ ?_⟩
      dsimp only [A₀]; exact HasDerivAt.fun_sum fun m _ ↦
        ((deriv_eUnit_mul_at (((m : ℤ) - (M : ℤ) : ℤ) : ℝ) θ).const_mul _).congr_deriv
          (by push_cast; ring)
    have hR_d : ∃ R' : ℝ → ℂ, ∀ θ,
        HasDerivAt (fun t ↦ U_l t + starRingEnd ℂ (U_l t) + 2 * S₀ t) (R' θ) θ := by
      let Rfn : ℝ → ℂ := fun θ ↦ eUnit (-(K_R : ℝ) * θ) *
        (R_pos.map (Int.castRingHom ℂ)).eval (eUnit θ)
      have hReq : Rfn = fun t ↦ U_l t + starRingEnd ℂ (U_l t) + 2 * S₀ t :=
        funext fun t ↦ (hR_pos_eval t).symm
      rw [← hReq]
      have hsum : ∀ θ : ℝ, Rfn θ = ∑ m ∈ Finset.range (R_pos.natDegree + 1),
          (R_pos.coeff m : ℂ) * eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ) := fun θ ↦ by
        simpa [Rfn] using eUnit_int_poly_eval_eq R_pos (-(K_R : ℤ)) θ
      refine ⟨fun θ ↦ ∑ m ∈ Finset.range (R_pos.natDegree + 1), (R_pos.coeff m : ℂ) *
          (2 * (Real.pi : ℂ) * ((-(K_R : ℤ) + m : ℤ) : ℂ) * Complex.I *
            eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ)), fun θ ↦ ?_⟩
      have he : Rfn = fun t ↦ ∑ m ∈ Finset.range (R_pos.natDegree + 1),
          (R_pos.coeff m : ℂ) * eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * t) := funext hsum
      rw [he]
      exact HasDerivAt.fun_sum fun m _ ↦
        ((deriv_eUnit_mul_at (((-(K_R : ℤ) + m : ℤ) : ℝ)) θ).const_mul _).congr_deriv
          (by push_cast; ring)
    rcases hA_d with ⟨A₀', hA₀'⟩; rcases hR_d with ⟨R', hR'⟩
    exact ⟨fun θ ↦ (-A₀' θ) * (U_l θ + starRingEnd ℂ (U_l θ) + 2 * S₀ θ) + (-A₀ θ) * R' θ,
      fun θ ↦ (hA₀' θ).neg.mul (hR' θ)⟩
  have hF2_cont_deriv : ∃ F₂' : ℝ → ℂ, ∀ θ, HasDerivAt F₂ (F₂' θ) θ := by
    have hS_d : ∃ S' : ℝ → ℂ, ∀ θ, HasDerivAt S₀ (S' θ) θ := by
      refine ⟨fun θ ↦ ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) *
          (2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I * eUnit ((n : ℝ) * θ) +
           2 * (Real.pi : ℂ) * (-(n : ℂ)) * Complex.I * eUnit (-(n : ℝ) * θ)), fun θ ↦ ?_⟩
      dsimp only [S₀]; exact HasDerivAt.fun_sum fun n _ ↦ by
        have h1 := deriv_eUnit_mul_at (n : ℝ) θ
        have h2 := deriv_eUnit_mul_at (-(n : ℝ)) θ
        exact ((h1.add h2).const_mul _).congr_deriv (by push_cast; ring)
    have hU_d : ∃ U' : ℝ → ℂ, ∀ θ, HasDerivAt U_l (U' θ) θ := by
      refine ⟨fun θ ↦ ∑ m ∈ Finset.range rTop, (tail m : ℂ) *
          (2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I * eUnit ((m : ℝ) * θ)) +
          ∑ k ∈ K_l, (2 * εZ (k : ℤ) : ℂ) *
            (2 * (Real.pi : ℂ) * (-(k : ℂ)) * Complex.I * eUnit (-(k : ℝ) * θ)), fun θ ↦ ?_⟩
      dsimp only [U_l]
      refine (HasDerivAt.fun_sum fun m _ ↦ ?_).add (HasDerivAt.fun_sum fun k _ ↦ ?_)
      · exact ((deriv_eUnit_mul_at (m : ℝ) θ).const_mul (tail m : ℂ)).congr_deriv
          (by push_cast; ring)
      · exact ((deriv_eUnit_mul_at (-(k : ℝ)) θ).const_mul (2 * εZ (k : ℤ) : ℂ)).congr_deriv
          (by push_cast; ring)
    have hUc_d : ∃ Uc' : ℝ → ℂ, ∀ θ, HasDerivAt (fun t ↦ starRingEnd ℂ (U_l t)) (Uc' θ) θ := by
      let Uc : ℝ → ℂ := fun θ ↦ ∑ m ∈ Finset.range rTop, (tail m : ℂ) * eUnit (-(m : ℝ) * θ) +
        ∑ k ∈ K_l, (2 * εZ (k : ℤ) : ℂ) * eUnit ((k : ℝ) * θ)
      have hUc_eq : Uc = fun t ↦ starRingEnd ℂ (U_l t) := funext fun t ↦ by
        dsimp only [Uc, U_l]; rw [map_add, map_sum, map_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
        · rw [map_mul, map_intCast, ← eUnit_neg, neg_mul]
        · rw [map_mul, map_mul, map_ofNat, map_intCast, ← eUnit_neg, neg_mul, neg_neg]
      rw [← hUc_eq]
      refine ⟨fun θ ↦ ∑ m ∈ Finset.range rTop, (tail m : ℂ) *
          (2 * (Real.pi : ℂ) * (-(m : ℂ)) * Complex.I * eUnit (-(m : ℝ) * θ)) +
          ∑ k ∈ K_l, (2 * εZ (k : ℤ) : ℂ) *
            (2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I * eUnit ((k : ℝ) * θ)), fun θ ↦ ?_⟩
      dsimp only [Uc]
      refine (HasDerivAt.fun_sum fun m _ ↦ ?_).add (HasDerivAt.fun_sum fun k _ ↦ ?_)
      · exact ((deriv_eUnit_mul_at (-(m : ℝ)) θ).const_mul (tail m : ℂ)).congr_deriv
          (by push_cast; ring)
      · exact ((deriv_eUnit_mul_at (k : ℝ) θ).const_mul (2 * εZ (k : ℤ) : ℂ)).congr_deriv
          (by push_cast; ring)
    rcases hS_d with ⟨S', hS'⟩; rcases hU_d with ⟨U', hU'⟩; rcases hUc_d with ⟨Uc', hUc'⟩
    exact ⟨fun θ ↦ 2 * S₀ θ ^ 1 * S' θ - (U' θ * starRingEnd ℂ (U_l θ) + U_l θ * Uc' θ),
      fun θ ↦ ((hS' θ).pow 2).sub ((hU' θ).mul (hUc' θ))⟩
  rcases hF1_cont_deriv with ⟨F₁', hF₁'⟩; rcases hF2_cont_deriv with ⟨F₂', hF₂'⟩
  have hP_roots : ∀ r ∈ Finset.range D,
      (P_F1.map (Int.castRingHom ℂ)).eval (eUnit ((r : ℝ) / D)) = 0 := fun r _ ↦ by
    let θr : ℝ := (r : ℝ) / (D : ℝ)
    rcases eUnit_sub_neg_at_div M r hMpos with ⟨hd0, he_pos⟩
    have he_neg : eUnit (-(M : ℝ) * θr) = (((-1 : ℝ) ^ r : ℝ) : ℂ) :=
      (sub_eq_zero.mp hd0).symm.trans he_pos
    have hW0 : W θr = 0 := by
      have := congrArg Complex.re (hW_alg θr)
      have hd0' : dFn θr = 0 := hd0
      rw [Complex.ofReal_re] at this
      change W θr = (dFn θr * F₁ θr + dFn θr ^ 2 * F₂ θr).re at this
      rw [this, hd0']; simp
    have hder_all : ∀ θ : ℝ, HasDerivAt W
        ((((2 * (Real.pi : ℂ) * (M : ℂ) * Complex.I * (eUnit ((M : ℝ) * θ) +
            eUnit (-(M : ℝ) * θ))) * F₁ θ + dFn θ * F₁' θ) +
          ((2 * dFn θ ^ 1 * (2 * (Real.pi : ℂ) * (M : ℂ) * Complex.I *
            (eUnit ((M : ℝ) * θ) + eUnit (-(M : ℝ) * θ)))) * F₂ θ +
            dFn θ ^ 2 * F₂' θ)).re) θ := fun θ ↦ by
      have hWC : HasDerivAt W_C _ θ :=
        ((hd_deriv θ).mul (hF₁' θ)).add ((((hd_deriv θ).pow 2).mul (hF₂' θ)))
      have hWeq : W = fun t ↦ (W_C t).re := funext fun t ↦ by
        have := congrArg Complex.re (hW_alg t)
        simpa [Complex.ofReal_re, W_C, dFn] using this
      rw [hWeq]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hWC
    have hder0 := max_local_deriv_eq_zero hder_all hW_nonpos hW0
    have hd0' : dFn θr = 0 := hd0
    rw [hd0', zero_mul, add_zero, pow_one, mul_zero, zero_mul, zero_mul, zero_pow two_ne_zero,
      zero_mul, add_zero, add_zero, he_pos, he_neg] at hder0
    have hF1_re : (F₁ θr).re = 0 := by
      have hR_im : (U_l θr + starRingEnd ℂ (U_l θr) + 2 * S₀ θr).im = 0 := by
        have h1 : (U_l θr + starRingEnd ℂ (U_l θr)).im = 0 := by simp
        have h2 : (S₀ θr).im = 0 := by
          have := congrArg Complex.im (hS0_conj θr)
          rw [Complex.conj_im] at this; linarith
        simp [h1, h2]
      dsimp only [F₁]
      rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, hA0_re θr, hR_im]
      ring
    have hF1_eq0 : F₁ θr = 0 := by
      have h1 : (((-1 : ℝ) ^ r : ℝ) : ℂ) + (((-1 : ℝ) ^ r : ℝ) : ℂ) =
          ((2 * (-1 : ℝ) ^ r : ℝ) : ℂ) := by push_cast; ring
      have hF1C : F₁ θr = Complex.I * ((F₁ θr).im : ℂ) :=
        Complex.ext (by simp [hF1_re]) (by simp)
      rw [h1, hF1C] at hder0
      have hre_calc : (2 * (Real.pi : ℂ) * (M : ℂ) * Complex.I *
          ((2 * (-1 : ℝ) ^ r : ℝ) : ℂ) * (Complex.I * ((F₁ θr).im : ℂ))).re =
          -(4 * Real.pi * (M : ℝ) * (-1 : ℝ) ^ r * (F₁ θr).im) := by
        have hrew : 2 * (Real.pi : ℂ) * (M : ℂ) * Complex.I * ((2 * (-1 : ℝ) ^ r : ℝ) : ℂ) *
            (Complex.I * ((F₁ θr).im : ℂ)) =
            (Complex.I * Complex.I) *
              ((4 * Real.pi * (M : ℝ) * (-1 : ℝ) ^ r * (F₁ θr).im : ℝ) : ℂ) := by
          push_cast; ring
        rw [hrew, Complex.I_mul_I, neg_one_mul, Complex.neg_re, Complex.ofReal_re]
      have hpow_ne : (-1 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      have him0 : (F₁ θr).im = 0 := by
        have hmul : (4 * Real.pi * (M : ℝ) * (-1 : ℝ) ^ r) * (F₁ θr).im = 0 := by
          linarith [hre_calc, hder0]
        have hcoef : (4 * Real.pi * (M : ℝ) * (-1 : ℝ) ^ r) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
            (Nat.cast_ne_zero.mpr hMpos.ne')) hpow_ne
        exact (mul_eq_zero.mp hmul).resolve_left hcoef
      exact Complex.ext hF1_re him0
    have hpow_ne : eUnit (-(K_F1 : ℝ) * θr) ≠ 0 := by rw [eUnit_apply]; exact Complex.exp_ne_zero _
    rw [hF1_eval θr] at hF1_eq0
    exact (mul_eq_zero.mp hF1_eq0).resolve_left hpow_ne
  obtain ⟨H_pos, hH_fac⟩ := polynomial_dvd_of_eval_roots_of_unity hDpos P_F1 hP_roots
  let H : ℝ → ℂ := fun θ ↦
    eUnit (-(K_R : ℝ) * θ) * (H_pos.map (Int.castRingHom ℂ)).eval (eUnit θ)
  let Q_minus : ℝ → ℂ := fun θ ↦ H θ + F₂ θ
  have hF1_H : ∀ θ : ℝ, F₁ θ = (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * H θ := fun θ ↦ by
    have hpowD : (eUnit θ) ^ D = eUnit ((D : ℝ) * θ) := by
      rw [eUnit_apply, ← Complex.exp_nat_mul, eUnit_apply]; congr 1; push_cast; ring
    have hD_fac : eUnit (-(M : ℝ) * θ) * ((eUnit θ) ^ D - 1) =
        eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ) := by
      rw [hpowD, mul_sub, mul_one, ← eUnit_add]; congr 2; dsimp [D]; push_cast; ring
    rw [hF1_eval θ, hH_fac, Polynomial.map_mul, Polynomial.eval_mul]
    have hX : ((X ^ D - 1 : ℤ[X]).map (Int.castRingHom ℂ)).eval (eUnit θ) = (eUnit θ) ^ D - 1 := by
      simp
    rw [hX]
    calc eUnit (-(K_F1 : ℝ) * θ) * (((eUnit θ) ^ D - 1) *
            (H_pos.map (Int.castRingHom ℂ)).eval (eUnit θ))
        = (eUnit (-(M : ℝ) * θ) * ((eUnit θ) ^ D - 1)) *
            (eUnit (-(K_R : ℝ) * θ) * (H_pos.map (Int.castRingHom ℂ)).eval (eUnit θ)) := by
          have hex : eUnit (-(K_F1 : ℝ) * θ) = eUnit (-(M : ℝ) * θ) * eUnit (-(K_R : ℝ) * θ) := by
            rw [← eUnit_add]; congr 1; dsimp [K_F1]; push_cast; ring
          rw [hex]; ring
      _ = (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * H θ := by rw [hD_fac]
  have hW_Q_minus : ∀ θ : ℝ,
      (W θ : ℂ) = (-4 * Real.sin (2 * Real.pi * (M : ℝ) * θ) ^ 2 : ℝ) * Q_minus θ := fun θ ↦ by
    have hd_sin : eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ) =
        2 * Complex.I * (Real.sin (2 * Real.pi * (M : ℝ) * θ) : ℂ) := by
      rw [eUnit_apply, eUnit_apply]
      have h1 : 2 * (Real.pi : ℂ) * ((M : ℝ) * θ : ℝ) * Complex.I =
          ((2 * Real.pi * (M : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : 2 * (Real.pi : ℂ) * (-(M : ℝ) * θ : ℝ) * Complex.I =
          ((-(2 * Real.pi * (M : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hsq_sin : (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) ^ 2 =
        ((-4 * Real.sin (2 * Real.pi * (M : ℝ) * θ) ^ 2 : ℝ) : ℂ) := by
      rw [hd_sin, mul_pow, mul_pow, Complex.I_sq]; push_cast; ring
    rw [hW_alg θ, hF1_H θ, ← mul_assoc, ← sq, ← mul_add, hsq_sin]
  have hQ_cont : Continuous Q_minus := by
    have hH_cont : Continuous H := by
      have hHeq : H = fun θ ↦ ∑ m ∈ Finset.range (H_pos.natDegree + 1),
          (H_pos.coeff m : ℂ) * eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ) := funext fun θ ↦ by
        simpa [H] using eUnit_int_poly_eval_eq H_pos (-(K_R : ℤ)) θ
      rw [hHeq]; exact continuous_finsetSum _ fun m _ ↦
        continuous_const.mul (continuous_eUnit_mul_b _)
    have hF2_cont : Continuous F₂ := by
      have hS_cont : Continuous S₀ := continuous_finsetSum _ fun n _ ↦
        continuous_const.mul ((continuous_eUnit_mul_b _).add (continuous_eUnit_mul_b _))
      have hU_cont : Continuous U_l :=
        (continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_eUnit_mul_b _)).add
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_eUnit_mul_b _))
      exact (hS_cont.pow 2).sub (hU_cont.mul (Complex.continuous_conj.comp hU_cont))
    exact hH_cont.add hF2_cont
  have hQ_dense : Dense {θ : ℝ | Real.sin (2 * Real.pi * (M : ℝ) * θ) ≠ 0} := by
    rw [Metric.dense_iff]; intro x r hr
    by_cases hsx : Real.sin (2 * Real.pi * (M : ℝ) * x) ≠ 0
    · exact ⟨x, Metric.mem_ball_self hr, hsx⟩
    · have hMpi : 0 < 2 * Real.pi * (M : ℝ) := by positivity
      let δ := min (r / 2) (Real.pi / (4 * Real.pi * (M : ℝ)))
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      refine ⟨x + δ, by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
        linarith [min_le_left (r / 2) (Real.pi / (4 * Real.pi * (M : ℝ)))], ?_⟩
      have hsin0 : Real.sin (2 * Real.pi * (M : ℝ) * x) = 0 := not_not.mp hsx
      have hcos_sq : Real.cos (2 * Real.pi * (M : ℝ) * x) ^ 2 = 1 := by
        have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (M : ℝ) * x)
        rw [hsin0] at hsc; linarith
      change Real.sin (2 * Real.pi * (M : ℝ) * (x + δ)) ≠ 0
      rw [mul_add, Real.sin_add, hsin0, zero_mul, zero_add]
      have hbound : 2 * Real.pi * (M : ℝ) * δ ≤ Real.pi / 2 := by
        have hle := min_le_right (r / 2) (Real.pi / (4 * Real.pi * (M : ℝ)))
        have hmul := mul_le_mul_of_nonneg_left hle hMpi.le
        have hcalc : 2 * Real.pi * (M : ℝ) * (Real.pi / (4 * Real.pi * (M : ℝ))) = Real.pi / 2 := by
          have h4 : (4 : ℝ) = 2 * 2 := by norm_num
          rw [h4]
          field_simp [hMpi.ne']
        linarith
      have hsin_pos : 0 < Real.sin (2 * Real.pi * (M : ℝ) * δ) :=
        Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
      have hcos_ne : Real.cos (2 * Real.pi * (M : ℝ) * x) ≠ 0 := fun h ↦ by
        rw [h] at hcos_sq; norm_num at hcos_sq
      exact mul_ne_zero hcos_ne hsin_pos.ne'
  have hQ_real_nn : ∀ θ : ℝ, (Q_minus θ).im = 0 ∧ 0 ≤ (Q_minus θ).re := fun θ ↦ by
    have h_on_dense : ∀ t ∈ {t : ℝ | Real.sin (2 * Real.pi * (M : ℝ) * t) ≠ 0},
        (Q_minus t).im = 0 ∧ 0 ≤ (Q_minus t).re := fun t ht ↦ by
      have h1 := hW_Q_minus t
      have hsne : (-4 * Real.sin (2 * Real.pi * (M : ℝ) * t) ^ 2 : ℝ) < 0 := by
        have hsq : 0 < Real.sin (2 * Real.pi * (M : ℝ) * t) ^ 2 := sq_pos_of_ne_zero ht
        linarith
      have him := congrArg Complex.im h1
      have hre := congrArg Complex.re h1
      rw [Complex.ofReal_im, Complex.im_ofReal_mul] at him
      rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre
      constructor
      · exact (mul_eq_zero.mp him.symm).resolve_left hsne.ne
      · have := hW_nonpos t; rw [hre] at this
        exact nonneg_of_mul_nonpos_right this hsne
    constructor
    · have him_eq : (fun t ↦ (Q_minus t).im) = fun _ ↦ (0 : ℝ) :=
        Continuous.ext_on hQ_dense (Complex.continuous_im.comp hQ_cont) continuous_const
          (fun t ht ↦ (h_on_dense t ht).1)
      exact congrFun him_eq θ
    · have hsub : {t : ℝ | Real.sin (2 * Real.pi * (M : ℝ) * t) ≠ 0} ⊆
          {t : ℝ | (0 : ℝ) ≤ (Q_minus t).re} := fun t ht ↦ (h_on_dense t ht).2
      have hcl : IsClosed {t : ℝ | (0 : ℝ) ≤ (Q_minus t).re} :=
        isClosed_le continuous_const (Complex.continuous_re.comp hQ_cont)
      have hsub_cl := hcl.closure_subset_iff.mpr hsub
      rw [hQ_dense.closure_eq] at hsub_cl
      exact hsub_cl (Set.mem_univ θ)
  have hQ_int_eq : ∫ θ in (0 : ℝ)..1, (Q_minus θ).re =
      (-2 * (K_l.card : ℝ) + ∑ m ∈ (Finset.range rTop).filter Odd,
        ((εZ (m : ℤ) * tail m : ℤ) : ℝ) - ((Finset.range rTop).filter Odd).card) := by
    have hH_int : ∫ θ in (0 : ℝ)..1, (H θ).re = (H_pos.coeff K_R : ℝ) := by
      have hHeq : ∀ θ : ℝ, (H θ).re = ∑ m ∈ Finset.range (H_pos.natDegree + 1),
          ((H_pos.coeff m : ℂ) * eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ)).re := fun θ ↦ by
        have h1 := congrArg Complex.re (eUnit_int_poly_eval_eq H_pos (-(K_R : ℤ)) θ)
        rw [Complex.re_sum] at h1
        simpa [H] using h1
      simp_rw [hHeq]
      have hsum : ∫ θ in (0 : ℝ)..1, ∑ m ∈ Finset.range (H_pos.natDegree + 1),
            ((H_pos.coeff m : ℂ) * eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ)).re =
          ∑ m ∈ Finset.range (H_pos.natDegree + 1),
            ∫ θ in (0 : ℝ)..1,
              ((H_pos.coeff m : ℂ) * eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ)).re :=
        intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
          (s := Finset.range (H_pos.natDegree + 1))
          (f := fun m θ ↦ ((H_pos.coeff m : ℂ) * eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ)).re)
          fun m _ ↦
            (Complex.continuous_re.comp
              (continuous_const.mul (continuous_eUnit_mul_b _))).intervalIntegrable 0 1
      rw [hsum]
      have hterm : ∀ m ∈ Finset.range (H_pos.natDegree + 1),
          ∫ θ in (0 : ℝ)..1, ((H_pos.coeff m : ℂ) *
            eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ)).re =
          if m = K_R then (H_pos.coeff K_R : ℝ) else 0 := fun m _ ↦ by
        rw [integral_eUnit_int_mul_re]
        have hiff : -(K_R : ℤ) + (m : ℤ) = 0 ↔ m = K_R := by omega
        rw [if_congr hiff rfl rfl]
        split_ifs with heq
        · subst heq; simp
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hKR : K_R ∈ Finset.range (H_pos.natDegree + 1)
      · rw [ite_eq_left hKR]
      · rw [ite_eq_right hKR]; rw [Finset.mem_range, not_lt] at hKR
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hKR]; simp
    have hH_coeff : H_pos.coeff K_R =
        (∑ m ∈ (Finset.range rTop).filter Odd, εZ (m : ℤ) * tail m) +
          2 * (K_l.card : ℤ) - 2 * (K₀.card : ℤ) := by
      let J : ℕ := K_R + H_pos.natDegree
      have htele : H_pos.coeff K_R =
          ∑ j ∈ Finset.range (J + 1), P_F1.coeff (K_R + 2 * (j + 1) * M) := by
        have hstep : ∀ j : ℕ, P_F1.coeff (K_R + 2 * (j + 1) * M) =
            H_pos.coeff (K_R + 2 * j * M) - H_pos.coeff (K_R + 2 * (j + 1) * M) := fun j ↦ by
          rw [hH_fac, sub_mul, one_mul, Polynomial.coeff_sub]
          have hpowD : (X ^ D * H_pos).coeff (K_R + 2 * (j + 1) * M) =
              H_pos.coeff (K_R + 2 * j * M) := by
            have heq : K_R + 2 * (j + 1) * M = (K_R + 2 * j * M) + D := by dsimp [D]; ring
            rw [heq, mul_comm (X ^ D), Polynomial.coeff_mul_X_pow]
          rw [hpowD]
        simp_rw [hstep, Finset.sum_range_sub']
        have hzero : H_pos.coeff (K_R + 2 * (J + 1) * M) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by dsimp [J]; nlinarith)
        rw [hzero, sub_zero, show K_R + 2 * 0 * M = K_R by ring]
      have hP_coeff : ∀ j ∈ Finset.range (J + 1),
          P_F1.coeff (K_R + 2 * (j + 1) * M) =
          ∑ s ∈ Finset.range D, εZ ((2 * (j + 1) * M - s : ℕ) : ℤ) *
            R_pos.coeff (K_R + (2 * (j + 1) * M - s)) := fun j _ ↦ by
        dsimp only [P_F1]; rw [Polynomial.coeff_neg]
        have hA0_deg : ∀ s, D ≤ s → A₀_pos.coeff s = 0 := fun s hs ↦ by
          dsimp only [A₀_pos]; rw [coeff_finset_sum_z]
          exact Finset.sum_eq_zero fun m hm ↦ by
            rw [Finset.mem_range] at hm
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              ite_eq_right (fun h ↦ by omega), mul_zero]
        rw [polynomial_coeff_mul_shifted A₀_pos R_pos D (K_R + 2 * (j + 1) * M) hA0_deg
          (by dsimp [D]; nlinarith)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsD := Finset.mem_range.mp hs
        have hA_s : A₀_pos.coeff s = εZ (s : ℤ) := by
          dsimp only [A₀_pos]; rw [coeff_finset_sum_z]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single s]
          · rw [ite_eq_left rfl]
          · intro m _ hm; exact ite_eq_right hm.symm
          · intro hn; exact absurd (Finset.mem_range.mpr hsD) hn
        have hs_le : s ≤ 2 * (j + 1) * M := by dsimp [D] at hsD; nlinarith
        have hk_sub : K_R + 2 * (j + 1) * M - s = K_R + (2 * (j + 1) * M - s) := by omega
        rw [hA_s, hk_sub, ← neg_mul,
          shifted_period_eps_neg M εZ hper hsymm j s (by dsimp [D] at hsD; exact hsD)]
      rw [htele, Finset.sum_congr rfl hP_coeff, ← Finset.sum_product']
      have hsum_Icc : ∑ p ∈ Finset.range (J + 1) ×ˢ Finset.range D,
          εZ ((2 * (p.1 + 1) * M - p.2 : ℕ) : ℤ) *
            R_pos.coeff (K_R + (2 * (p.1 + 1) * M - p.2)) =
          ∑ n ∈ Finset.Icc 1 ((J + 1) * D), εZ (n : ℤ) * R_pos.coeff (K_R + n) := by
        symm
        refine Finset.sum_bij'
          (fun n _ ↦ (((n - 1) / D, D - 1 - (n - 1) % D)))
          (fun p _ ↦ 2 * (p.1 + 1) * M - p.2)
          (fun n hn ↦ by
            rw [Finset.mem_Icc] at hn
            have hm := Nat.mod_lt (n - 1) hDpos
            have hdiv := Nat.div_add_mod (n - 1) D
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            have hq : (n - 1) / D < J + 1 := by
              have hmul1 : D * ((n - 1) / D) < (J + 1) * D := by omega
              have hmul2 : ((n - 1) / D) * D < (J + 1) * D := by rw [mul_comm]; exact hmul1
              exact (Nat.mul_lt_mul_right hDpos).mp hmul2
            exact ⟨hq, by omega⟩)
          (fun p hp ↦ by
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
            rw [Finset.mem_Icc]; dsimp [D] at hp ⊢
            have hp1_le : 2 * M ≤ 2 * (p.1 + 1) * M := by
              have : 2 * (p.1 + 1) * M = 2 * M * p.1 + 2 * M := by ring
              omega
            have h1 : 1 ≤ 2 * (p.1 + 1) * M - p.2 := by omega
            have h2 : 2 * (p.1 + 1) * M - p.2 ≤ (J + 1) * (2 * M) := by
              calc 2 * (p.1 + 1) * M - p.2 ≤ 2 * (p.1 + 1) * M := Nat.sub_le _ _
                _ = (p.1 + 1) * (2 * M) := by ring
                _ ≤ (J + 1) * (2 * M) := Nat.mul_le_mul_right _ hp.1
            exact ⟨h1, h2⟩)
          (fun n hn ↦ by
            rw [Finset.mem_Icc] at hn
            have hm := Nat.mod_lt (n - 1) hDpos
            have hdiv := Nat.div_add_mod (n - 1) D
            have hd_eq : D = 2 * M := rfl
            have hd2 : 2 * ((n - 1) / D + 1) * M = D * ((n - 1) / D) + D := by rw [hd_eq]; ring
            dsimp only; rw [hd2]; omega)
          (fun p hp ↦ by
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
            dsimp [D] at hp ⊢
            have hp1_le : 2 * M ≤ 2 * (p.1 + 1) * M := by
              have : 2 * (p.1 + 1) * M = 2 * M * p.1 + 2 * M := by ring
              omega
            have h1 : 1 ≤ 2 * (p.1 + 1) * M - p.2 := by omega
            have h2 : 2 * (p.1 + 1) * M - p.2 ≤ (J + 1) * (2 * M) := by
              calc 2 * (p.1 + 1) * M - p.2 ≤ 2 * (p.1 + 1) * M := Nat.sub_le _ _
                _ = (p.1 + 1) * (2 * M) := by ring
                _ ≤ (J + 1) * (2 * M) := Nat.mul_le_mul_right _ hp.1
            rcases (shifted_Icc_bijection M J hMpos (2 * (p.1 + 1) * M - p.2)
              (Finset.mem_Icc.mpr ⟨h1, h2⟩)) with ⟨q, _, huniq⟩
            have heq1 := huniq p ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1,
              Finset.mem_range.mpr hp.2⟩, rfl⟩
            have hmem2 : (((2 * (p.1 + 1) * M - p.2 - 1) / (2 * M)),
                2 * M - 1 - (2 * (p.1 + 1) * M - p.2 - 1) % (2 * M)) ∈
                Finset.range (J + 1) ×ˢ Finset.range (2 * M) := by
              rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
              have hm := Nat.mod_lt (2 * (p.1 + 1) * M - p.2 - 1) (by omega : 0 < 2 * M)
              have hdiv := Nat.div_add_mod (2 * (p.1 + 1) * M - p.2 - 1) (2 * M)
              refine ⟨?_, by omega⟩
              have hle : 2 * M * ((2 * (p.1 + 1) * M - p.2 - 1) / (2 * M)) <
                  (J + 1) * (2 * M) := by omega
              have hle' : ((2 * (p.1 + 1) * M - p.2 - 1) / (2 * M)) * (2 * M) <
                  (J + 1) * (2 * M) := by rw [mul_comm]; exact hle
              exact (Nat.mul_lt_mul_right (by omega : 0 < 2 * M)).mp hle'
            have heq2 := huniq _ ⟨hmem2, by
              set m := 2 * (p.1 + 1) * M - p.2
              have hm := Nat.mod_lt (m - 1) (by omega : 0 < 2 * M)
              have hdiv := Nat.div_add_mod (m - 1) (2 * M)
              have hm_eq : 2 * ((m - 1) / (2 * M) + 1) * M =
                  2 * M * ((m - 1) / (2 * M)) + 2 * M := by ring
              dsimp only; rw [hm_eq]; omega⟩
            rw [heq2, ← heq1])
          (fun n hn ↦ by
            rw [Finset.mem_Icc] at hn
            have hm := Nat.mod_lt (n - 1) hDpos
            have hdiv := Nat.div_add_mod (n - 1) D
            have hd_eq : D = 2 * M := rfl
            have hd2 : 2 * ((n - 1) / D + 1) * M = D * ((n - 1) / D) + D := by rw [hd_eq]; ring
            dsimp only
            have hsub : 2 * ((n - 1) / D + 1) * M - (D - 1 - (n - 1) % D) = n := by rw [hd2]; omega
            rw [hsub])
      rw [hsum_Icc]
      have hR_coeff : ∀ n, 1 ≤ n → R_pos.coeff (K_R + n) =
          (if n < rTop then tail n else 0) +
          (if n ∈ K_l then 2 * εZ (n : ℤ) else 0) +
          (if n ∈ K₀ then -2 * εZ (n : ℤ) else 0) := fun n hn1 ↦ by
        dsimp only [R_pos]
        simp only [Polynomial.coeff_add, coeff_finset_sum_z, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        have ha : (∑ x ∈ Finset.range rTop, tail x *
              ((if K_R + n = K_R + x then 1 else 0) +
                (if K_R + n = K_R - x then 1 else 0))) =
            if n < rTop then tail n else 0 := by
          by_cases hn : n < rTop
          · rw [ite_eq_left hn, Finset.sum_eq_single n]
            · have hle : n ≤ K_R := by dsimp [K_R]; omega
              have hne : K_R + n ≠ K_R - n := by omega
              simp [hne]
            · intro m hm hmn
              have hm_le : m ≤ K_R := by rw [Finset.mem_range] at hm; dsimp [K_R]; omega
              rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
            · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
          · rw [ite_eq_right hn]; exact Finset.sum_eq_zero fun m hm ↦ by
              rw [Finset.mem_range] at hm
              have hm_le : m ≤ K_R := by dsimp [K_R]; omega
              rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
        have hb : (∑ x ∈ K_l, 2 * εZ (x : ℤ) *
              ((if K_R + n = K_R - x then 1 else 0) +
                (if K_R + n = K_R + x then 1 else 0))) =
            if n ∈ K_l then 2 * εZ (n : ℤ) else 0 := by
          by_cases hk : n ∈ K_l
          · rw [ite_eq_left hk, Finset.sum_eq_single n]
            · have hk_le : n ≤ K_R := by
                have : n ≤ maxKl := Finset.le_sup (f := id) hk; dsimp [K_R]; omega
              have hne : K_R + n ≠ K_R - n := by omega
              rw [ite_eq_right hne, ite_eq_left rfl, zero_add, mul_one]
            · intro k hk' hkn
              have hk_le : k ≤ K_R := by
                have : k ≤ maxKl := Finset.le_sup (f := id) hk'; dsimp [K_R]; omega
              rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
            · intro hnot; exact absurd hk hnot
          · rw [ite_eq_right hk]; exact Finset.sum_eq_zero fun k hk' ↦ by
              have hk_le : k ≤ K_R := by
                have : k ≤ maxKl := Finset.le_sup (f := id) hk'; dsimp [K_R]; omega
              have hne2 : K_R + n ≠ K_R - k := by omega
              have hne1 : K_R + n ≠ K_R + k := fun h ↦ hk (by
                have heq : n = k := by omega
                rwa [heq])
              rw [ite_eq_right hne2, ite_eq_right hne1, add_zero, mul_zero]
        have hc : (∑ x ∈ K₀, -2 * εZ (x : ℤ) *
              ((if K_R + n = K_R + x then 1 else 0) +
                (if K_R + n = K_R - x then 1 else 0))) =
            if n ∈ K₀ then -2 * εZ (n : ℤ) else 0 := by
          by_cases hn : n ∈ K₀
          · rw [ite_eq_left hn, Finset.sum_eq_single n]
            · have hn_le : n ≤ K_R := by
                have : n ≤ maxK₀ := Finset.le_sup (f := id) hn; dsimp [K_R]; omega
              have hne : K_R + n ≠ K_R - n := by omega
              rw [ite_eq_left rfl, ite_eq_right hne, add_zero, mul_one]
            · intro m hm' hmn
              have hm_le : m ≤ K_R := by
                have : m ≤ maxK₀ := Finset.le_sup (f := id) hm'; dsimp [K_R]; omega
              rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero, mul_zero]
            · intro hnot; exact absurd hn hnot
          · rw [ite_eq_right hn]; exact Finset.sum_eq_zero fun m hm' ↦ by
              have hm_le : m ≤ K_R := by
                have : m ≤ maxK₀ := Finset.le_sup (f := id) hm'; dsimp [K_R]; omega
              have hne2 : K_R + n ≠ K_R - m := by omega
              have hne1 : K_R + n ≠ K_R + m := fun h ↦ hn (by
                have heq : n = m := by omega
                rwa [heq])
              rw [ite_eq_right hne1, ite_eq_right hne2, add_zero, mul_zero]
        rw [ha, hb, hc]
      have hterm_Icc : ∀ n ∈ Finset.Icc 1 ((J + 1) * D),
          εZ (n : ℤ) * R_pos.coeff (K_R + n) =
          (if n < rTop then εZ (n : ℤ) * tail n else 0) +
          (if n ∈ K_l then 2 else 0) +
          (if n ∈ K₀ then -2 else 0) := fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        rw [hR_coeff n hn.1, mul_add, mul_add]
        congr 2
        · split_ifs <;> ring
        · split_ifs with hk
          · have hsq := odd_coeff_unit_sq (hodd (n : ℤ) (by exact_mod_cast hK_l_odd n hk))
            linarith
          · simp
        · split_ifs with hk
          · have hsq := odd_coeff_unit_sq (hodd (n : ℤ) (by exact_mod_cast hK₀_odd n hk))
            linarith
          · simp
      rw [Finset.sum_congr rfl hterm_Icc, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hJD : ∀ x, x < K_R → 1 ≤ x → x ∈ Finset.Icc 1 ((J + 1) * D) := fun x hx1 hx2 ↦
        Finset.mem_Icc.mpr ⟨hx2, by
          have : K_R ≤ J := by dsimp [J]; omega
          nlinarith [show 1 ≤ D by omega]⟩
      have hs1 : ∑ n ∈ Finset.Icc 1 ((J + 1) * D),
          (if n < rTop then εZ (n : ℤ) * tail n else 0) =
          ∑ m ∈ (Finset.range rTop).filter Odd, εZ (m : ℤ) * tail m := by
        rw [← Finset.sum_filter]
        have hsub : (Finset.range rTop).filter Odd ⊆
            (Finset.Icc 1 ((J + 1) * D)).filter (fun n ↦ n < rTop) := fun m hm ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hm
          have hm1 : 1 ≤ m := by rcases hm.2 with ⟨t, rfl⟩; omega
          exact Finset.mem_filter.mpr ⟨hJD m (by dsimp [K_R]; omega) hm1, hm.1⟩
        symm
        exact Finset.sum_subset hsub fun m hm hmnot ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          rw [Finset.mem_filter, Finset.mem_range, not_and] at hmnot
          have hm_even : Even m := Nat.not_odd_iff_even.mp (hmnot hm.2)
          rw [heven (m : ℤ) (by exact_mod_cast hm_even), zero_mul]
      have hs2 : ∑ n ∈ Finset.Icc 1 ((J + 1) * D), (if n ∈ K_l then (2 : ℤ) else 0) =
          2 * (K_l.card : ℤ) := by
        rw [← Finset.sum_filter]
        have heq : (Finset.Icc 1 ((J + 1) * D)).filter (· ∈ K_l) = K_l := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
          intro hk
          have hk1 := hK_l_pos k hk
          have hk_le : k ≤ maxKl := Finset.le_sup (f := id) hk
          exact (Finset.mem_Icc.mp (hJD k (by dsimp [K_R]; omega) hk1))
        rw [heq, Finset.sum_const, nsmul_eq_mul]; ring
      have hs3 : ∑ n ∈ Finset.Icc 1 ((J + 1) * D), (if n ∈ K₀ then (-2 : ℤ) else 0) =
          -(2 * (K₀.card : ℤ)) := by
        rw [← Finset.sum_filter]
        have heq : (Finset.Icc 1 ((J + 1) * D)).filter (· ∈ K₀) = K₀ := by
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
          intro hn
          have hn1 := hK₀_pos n hn
          have hn_le : n ≤ maxK₀ := Finset.le_sup (f := id) hn
          exact (Finset.mem_Icc.mp (hJD n (by dsimp [K_R]; omega) hn1))
        rw [heq, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hs1, hs2, hs3]; ring
    have hF2_int : ∫ θ in (0 : ℝ)..1, (F₂ θ).re =
        2 * (K₀.card : ℝ) - ((Finset.range rTop).filter Odd).card - 4 * (K_l.card : ℝ) := by
      have hS_sq : ∀ θ : ℝ, (S₀ θ ^ 2).re = ‖S₀ θ‖ ^ 2 := fun θ ↦ by
        rw [sq]
        conv_lhs => arg 1; arg 2; rw [← hS0_conj θ]
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hU_sq : ∀ θ : ℝ, (U_l θ * starRingEnd ℂ (U_l θ)).re = ‖U_l θ‖ ^ 2 := fun θ ↦ by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hS_int : ∫ θ in (0 : ℝ)..1, ‖S₀ θ‖ ^ 2 = 2 * (K₀.card : ℝ) := by
        let idx : Fin 2 × K₀ → ℤ := fun p ↦ if p.1 = 0 then (p.2.1 : ℤ) else -(p.2.1 : ℤ)
        have hinj : Function.Injective idx := fun ⟨s₁, ⟨n₁, hn₁⟩⟩ ⟨s₂, ⟨n₂, hn₂⟩⟩ heq ↦ by
          have hp1 := hK₀_pos n₁ hn₁; have hp2 := hK₀_pos n₂ hn₂
          fin_cases s₁ <;> fin_cases s₂
          · have h' : (n₁ : ℤ) = (n₂ : ℤ) := by simpa [idx] using heq
            have : n₁ = n₂ := Int.ofNat.inj h'
            subst this; rfl
          · have h' : (n₁ : ℤ) = -(n₂ : ℤ) := by simpa [idx] using heq
            omega
          · have h' : -(n₁ : ℤ) = (n₂ : ℤ) := by simpa [idx] using heq
            omega
          · have h' : -(n₁ : ℤ) = -(n₂ : ℤ) := by simpa [idx] using heq
            have : n₁ = n₂ := by omega
            subst this; rfl
        have hS_eq : ∀ θ : ℝ, S₀ θ = ∑ p ∈ Finset.univ,
            ((-εZ (p.2.1 : ℤ) : ℂ)) * eUnit ((idx p : ℝ) * θ) := fun θ ↦ by
          dsimp only [S₀]; rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          have h0 : ∑ x : K₀, (-εZ (x.1 : ℤ) : ℂ) * eUnit ((idx (0, x) : ℝ) * θ) =
              ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ) :=
            Finset.sum_coe_sort K₀ (fun n ↦ (-εZ (n : ℤ) : ℂ) * eUnit ((n : ℝ) * θ))
          have h1 : ∑ x : K₀, (-εZ (x.1 : ℤ) : ℂ) * eUnit ((idx (1, x) : ℝ) * θ) =
              ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit (-(n : ℝ) * θ) := by
            simpa [idx] using Finset.sum_coe_sort K₀
              (fun n ↦ (-εZ (n : ℤ) : ℂ) * eUnit (-(n : ℝ) * θ))
          rw [h0, h1, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
        simp_rw [hS_eq, integral_normSq_trigSum _ _ idx hinj, Fintype.sum_prod_type,
          Fin.sum_univ_two]
        have hsq : ∀ x : K₀, ‖(-εZ (x.1 : ℤ) : ℂ)‖ ^ 2 = 1 := fun x ↦ by
          rcases hodd (x.1 : ℤ) (by exact_mod_cast hK₀_odd x.1 x.2) with h | h <;> simp [h]
        simp_rw [hsq]; simp; ring
      have hU_int : ∫ θ in (0 : ℝ)..1, ‖U_l θ‖ ^ 2 =
          ((Finset.range rTop).filter Odd).card + 4 * (K_l.card : ℝ) := by
        let sTail := (Finset.range rTop).filter Odd
        let sIdx := sTail.image (fun m : ℕ ↦ (m : ℤ)) ∪ K_l.image (fun k : ℕ ↦ -(k : ℤ))
        let cU : ℤ → ℂ := fun k ↦ if 0 ≤ k then (tail k.toNat : ℂ) else (2 * εZ ((-k) : ℤ) : ℂ)
        have hdisj : Disjoint (sTail.image (fun m : ℕ ↦ (m : ℤ)))
            (K_l.image (fun k : ℕ ↦ -(k : ℤ))) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨m, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨k, hk, heq⟩
          have hk1 := hK_l_pos k hk; omega
        have hU_eq : ∀ θ : ℝ, U_l θ = ∑ z ∈ sIdx, cU z * eUnit ((z : ℝ) * θ) := fun θ ↦ by
          dsimp only [U_l, sIdx]; rw [Finset.sum_union hdisj]
          congr 1
          · have himg : ∑ x ∈ sTail.image (fun m : ℕ ↦ (m : ℤ)), cU x * eUnit ((x : ℝ) * θ) =
                ∑ m ∈ sTail, cU (m : ℤ) * eUnit ((m : ℝ) * θ) :=
              Finset.sum_image fun m₁ _ m₂ _ h ↦ Int.ofNat.inj h
            rw [himg]
            have hsub : sTail ⊆ Finset.range rTop := Finset.filter_subset _ _
            rw [← Finset.sum_subset hsub (fun m hm hmnot ↦ by
              rw [Finset.mem_filter, not_and] at hmnot
              have hme : Even m := Nat.not_odd_iff_even.mp (hmnot hm)
              rw [Finset.mem_range] at hm
              rw [(htail m hm).2 hme, Int.cast_zero, zero_mul])]
            refine Finset.sum_congr rfl fun m _ ↦ by simp [cU]
          · rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ by omega)]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk1 := hK_l_pos k hk
            have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
            simp only [cU, hneg, ↓reduceIte, neg_neg]; push_cast; rfl
        have hU_int_id : ∫ θ in (0 : ℝ)..1, ‖∑ z ∈ sIdx, cU z * eUnit ((id z : ℝ) * θ)‖ ^ 2 =
            ∑ z ∈ sIdx, ‖cU z‖ ^ 2 :=
          integral_normSq_trigSum sIdx cU id (fun _ _ h ↦ h)
        have hU_int' : ∫ θ in (0 : ℝ)..1, ‖U_l θ‖ ^ 2 = ∑ z ∈ sIdx, ‖cU z‖ ^ 2 := by
          refine Eq.trans ?_ hU_int_id
          congr 1; ext θ; rw [hU_eq θ]; rfl
        rw [hU_int', Finset.sum_union hdisj]
        have himg1 : ∑ x ∈ sTail.image (fun m : ℕ ↦ (m : ℤ)), ‖cU x‖ ^ 2 =
            ∑ m ∈ sTail, ‖cU (m : ℤ)‖ ^ 2 :=
          Finset.sum_image fun m₁ _ m₂ _ h ↦ Int.ofNat.inj h
        have himg2 : ∑ x ∈ K_l.image (fun k : ℕ ↦ -(k : ℤ)), ‖cU x‖ ^ 2 =
            ∑ k ∈ K_l, ‖cU (-(k : ℤ))‖ ^ 2 :=
          Finset.sum_image fun k₁ _ k₂ _ h ↦ by omega
        rw [himg1, himg2]
        have htail_sq : ∑ m ∈ sTail, ‖cU (m : ℤ)‖ ^ 2 = (sTail.card : ℝ) := by
          have h1 : ∀ m ∈ sTail, ‖cU (m : ℤ)‖ ^ 2 = (1 : ℝ) := fun m hm ↦ by
            rw [Finset.mem_filter, Finset.mem_range] at hm
            have hc : cU (m : ℤ) = (tail m : ℂ) := by
              dsimp only [cU]; simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
            rw [hc]
            rcases (htail m hm.1).1 hm.2 with h | h
            · rw [h]; rcases hodd (m : ℤ) (by exact_mod_cast hm.2) with h1 | h1 <;> simp [h1]
            · rw [h]; rcases hodd (m : ℤ) (by exact_mod_cast hm.2) with h1 | h1 <;> simp [h1]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hKl_sq : ∑ k ∈ K_l, ‖cU (-(k : ℤ))‖ ^ 2 = 4 * (K_l.card : ℝ) := by
          have h1 : ∀ k ∈ K_l, ‖cU (-(k : ℤ))‖ ^ 2 = (4 : ℝ) := fun k hk ↦ by
            have hk1 := hK_l_pos k hk
            have hneg : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
            have hc : cU (-(k : ℤ)) = (2 * εZ (k : ℤ) : ℂ) := by
              dsimp only [cU]; simp only [hneg, ↓reduceIte, neg_neg]
            rw [hc]
            rcases hodd (k : ℤ) (by exact_mod_cast hK_l_odd k hk) with h | h
            · rw [h, show (2 * (1 : ℤ) : ℂ) = 2 by norm_num]; norm_num
            · rw [h, show (2 * (-1 : ℤ) : ℂ) = -2 by norm_num]; norm_num
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rw [htail_sq, hKl_sq]
      have hF2_re_eq : ∀ θ : ℝ, (F₂ θ).re = ‖S₀ θ‖ ^ 2 - ‖U_l θ‖ ^ 2 := fun θ ↦ by
        dsimp only [F₂]; rw [Complex.sub_re, hS_sq θ, hU_sq θ]
      have hcontS : Continuous (fun θ : ℝ ↦ ‖S₀ θ‖ ^ 2) :=
        ((continuous_finsetSum _ fun n _ ↦
          continuous_const.mul ((continuous_eUnit_mul_b _).add
            (continuous_eUnit_mul_b _))).norm).pow 2
      have hcontU : Continuous (fun θ : ℝ ↦ ‖U_l θ‖ ^ 2) :=
        (((continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_eUnit_mul_b _)).add
          (continuous_finsetSum _ fun k _ ↦
            continuous_const.mul (continuous_eUnit_mul_b _))).norm).pow 2
      simp_rw [hF2_re_eq]
      rw [intervalIntegral.integral_sub (hcontS.intervalIntegrable 0 1)
        (hcontU.intervalIntegrable 0 1), hS_int, hU_int]
      ring
    have hcontH : Continuous (fun θ : ℝ ↦ (H θ).re) := Complex.continuous_re.comp (by
      have hHeq : H = fun θ ↦ ∑ m ∈ Finset.range (H_pos.natDegree + 1),
          (H_pos.coeff m : ℂ) * eUnit (((-(K_R : ℤ) + m : ℤ) : ℝ) * θ) := funext fun θ ↦ by
        simpa [H] using eUnit_int_poly_eval_eq H_pos (-(K_R : ℤ)) θ
      rw [hHeq]; exact continuous_finsetSum _ fun m _ ↦
        continuous_const.mul (continuous_eUnit_mul_b _))
    have hcontF2 : Continuous (fun θ : ℝ ↦ (F₂ θ).re) := Complex.continuous_re.comp (by
      have hS_cont : Continuous S₀ := continuous_finsetSum _ fun n _ ↦
        continuous_const.mul ((continuous_eUnit_mul_b _).add (continuous_eUnit_mul_b _))
      have hU_cont : Continuous U_l :=
        (continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_eUnit_mul_b _)).add
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_eUnit_mul_b _))
      exact (hS_cont.pow 2).sub (hU_cont.mul (Complex.continuous_conj.comp hU_cont)))
    have hQ_sum : ∀ θ : ℝ, (Q_minus θ).re = (H θ).re + (F₂ θ).re := fun θ ↦ rfl
    simp_rw [hQ_sum]
    rw [intervalIntegral.integral_add (hcontH.intervalIntegrable 0 1)
      (hcontF2.intervalIntegrable 0 1), hH_int, hF2_int, hH_coeff]
    push_cast; ring
  have hQ_int_nn : 0 ≤ ∫ θ in (0 : ℝ)..1, (Q_minus θ).re :=
    intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ (hQ_real_nn θ).2
  have hterm_tail_le : ∀ m ∈ (Finset.range rTop).filter Odd,
      ((εZ (m : ℤ) * tail m : ℤ) : ℝ) ≤ 1 := fun m hm ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rcases (htail m hm.1).1 hm.2 with h | h <;> rw [h]
    · have h1 := odd_coeff_unit_sq (hodd (m : ℤ) (by exact_mod_cast hm.2))
      exact_mod_cast h1.le
    · have h1 := odd_coeff_unit_sq (hodd (m : ℤ) (by exact_mod_cast hm.2))
      exact_mod_cast (by linarith : εZ (m : ℤ) * -εZ (m : ℤ) ≤ 1)
  have hsum_tail_le : ∑ m ∈ (Finset.range rTop).filter Odd, ((εZ (m : ℤ) * tail m : ℤ) : ℝ) ≤
      ((Finset.range rTop).filter Odd).card := by
    calc ∑ m ∈ (Finset.range rTop).filter Odd, ((εZ (m : ℤ) * tail m : ℤ) : ℝ)
        ≤ ∑ _m ∈ (Finset.range rTop).filter Odd, (1 : ℝ) :=
          Finset.sum_le_sum hterm_tail_le
      _ = ((Finset.range rTop).filter Odd).card := by simp
  have hKl0 : K_l = ∅ := by
    by_contra hne
    have hpos : 0 < (K_l.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
    linarith
  have htail_eq : ∀ m < rTop, Odd m → tail m = εZ (m : ℤ) := by
    intro m hm hmodd
    by_contra hne
    have hmem : m ∈ (Finset.range rTop).filter Odd :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hmodd⟩
    have h1 := (htail m hm).1 hmodd
    have hneg : tail m = -εZ (m : ℤ) := h1.resolve_left hne
    have hsq := odd_coeff_unit_sq (hodd (m : ℤ) (by exact_mod_cast hmodd))
    have hm_val : ((εZ (m : ℤ) * tail m : ℤ) : ℝ) = -1 := by
      rw [hneg]; exact_mod_cast (by linarith : εZ (m : ℤ) * -εZ (m : ℤ) = -1)
    have hrest : ∑ m' ∈ ((Finset.range rTop).filter Odd).erase m,
        ((εZ (m' : ℤ) * tail m' : ℤ) : ℝ) ≤ (((Finset.range rTop).filter Odd).card : ℝ) - 1 := by
      calc ∑ m' ∈ ((Finset.range rTop).filter Odd).erase m, ((εZ (m' : ℤ) * tail m' : ℤ) : ℝ)
          ≤ ∑ _m' ∈ ((Finset.range rTop).filter Odd).erase m, (1 : ℝ) :=
            Finset.sum_le_sum fun m' hm' ↦ hterm_tail_le m' (Finset.mem_of_mem_erase hm')
        _ = ((((Finset.range rTop).filter Odd).erase m).card : ℝ) := by simp
        _ = (((Finset.range rTop).filter Odd).card : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.card_pos.mpr ⟨m, hmem⟩)]
            norm_num
    have hsum_all : ∑ m' ∈ (Finset.range rTop).filter Odd,
        ((εZ (m' : ℤ) * tail m' : ℤ) : ℝ) =
        (-1 : ℝ) + ∑ m' ∈ ((Finset.range rTop).filter Odd).erase m,
          ((εZ (m' : ℤ) * tail m' : ℤ) : ℝ) := by
      rw [← Finset.add_sum_erase ((Finset.range rTop).filter Odd)
        (fun m' ↦ ((εZ (m' : ℤ) * tail m' : ℤ) : ℝ)) hmem, hm_val]
    linarith [hKl0]
  have hQ_int0 : ∫ θ in (0 : ℝ)..1, (Q_minus θ).re = 0 := by
    have hsum_all : ∑ m ∈ (Finset.range rTop).filter Odd, ((εZ (m : ℤ) * tail m : ℤ) : ℝ) =
        ((Finset.range rTop).filter Odd).card := by
      have h1 : ∀ m ∈ (Finset.range rTop).filter Odd, ((εZ (m : ℤ) * tail m : ℤ) : ℝ) = 1 :=
        fun m hm ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hm
          rw [htail_eq m hm.1 hm.2]
          exact_mod_cast odd_coeff_unit_sq (hodd (m : ℤ) (by exact_mod_cast hm.2))
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard0 : (K_l.card : ℝ) = 0 := by rw [hKl0, Finset.card_empty, Nat.cast_zero]
    linarith [hQ_int_eq, hcard0, hsum_all]
  have hW_zero : ∀ θ ∈ Set.Icc (0 : ℝ) 1, W θ = 0 := fun θ hθ ↦ by
    have hQre := continuous_im_eq_zero_of_integral_zero_of_nonneg
      (Complex.continuous_re.comp hQ_cont) (fun t ↦ (hQ_real_nn t).2) hQ_int0 θ hθ
    have hQ0 : Q_minus θ = 0 := Complex.ext hQre (hQ_real_nn θ).1
    have hW0 := hW_Q_minus θ
    rw [hQ0, mul_zero] at hW0
    exact_mod_cast hW0
  have hBl_eq_B0_all : ∀ θ : ℝ, ‖B_l θ‖ = |(B₀ θ).im| := by
    have hW_per : ∀ θ : ℝ, W (θ - (⌊θ⌋ : ℝ)) = W θ := fun θ ↦ by
      have hshift : ∀ (k : ℤ), eUnit ((k : ℝ) * (θ - (⌊θ⌋ : ℝ))) = eUnit ((k : ℝ) * θ) :=
        fun k ↦ by
          rw [mul_sub, eUnit_sub, show (k : ℝ) * (⌊θ⌋ : ℝ) = ((k * ⌊θ⌋ : ℤ) : ℝ) by push_cast; ring,
            eUnit_int, div_one]
      have hA_eq : A₀ (θ - (⌊θ⌋ : ℝ)) = A₀ θ := by
        dsimp only [A₀]; refine Finset.sum_congr rfl fun m _ ↦ by congr 1; exact hshift _
      have hB0_eq : B₀ (θ - (⌊θ⌋ : ℝ)) = B₀ θ := by
        dsimp only [B₀]; rw [hA_eq,
          show (M : ℝ) * (θ - (⌊θ⌋ : ℝ)) = ((M : ℤ) : ℝ) * (θ - (⌊θ⌋ : ℝ)) by push_cast; ring,
          show -(M : ℝ) * (θ - (⌊θ⌋ : ℝ)) = ((-(M : ℤ) : ℤ) : ℝ) * (θ - (⌊θ⌋ : ℝ)) by
            push_cast; ring,
          hshift (M : ℤ), hshift (-(M : ℤ))]
        congr 2
        · push_cast; rfl
        · refine Finset.sum_congr rfl fun n _ ↦ by congr 1; exact hshift (n : ℤ)
      have hBl_eq : B_l (θ - (⌊θ⌋ : ℝ)) = B_l θ := by
        dsimp only [B_l]; rw [hA_eq,
          show (M : ℝ) * (θ - (⌊θ⌋ : ℝ)) = ((M : ℤ) : ℝ) * (θ - (⌊θ⌋ : ℝ)) by push_cast; ring,
          show -(M : ℝ) * (θ - (⌊θ⌋ : ℝ)) = ((-(M : ℤ) : ℤ) : ℝ) * (θ - (⌊θ⌋ : ℝ)) by
            push_cast; ring,
          hshift (M : ℤ), hshift (-(M : ℤ))]
        congr 2
        · push_cast; rfl
        · congr 1
          · refine Finset.sum_congr rfl fun m _ ↦ by congr 1; exact hshift (m : ℤ)
          · refine Finset.sum_congr rfl fun k _ ↦ by
              congr 1; simpa using hshift (-(k : ℤ))
      dsimp only [W]; rw [hBl_eq, hB0_eq]
    intro θ
    have hmem : θ - (⌊θ⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le θ),
       sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one θ])⟩
    have h0 := hW_zero (θ - (⌊θ⌋ : ℝ)) hmem
    rw [hW_per θ] at h0
    have hsq : ‖B_l θ‖ ^ 2 = |(B₀ θ).im| ^ 2 := sub_eq_zero.mp h0
    nlinarith [norm_nonneg (B_l θ), abs_nonneg (B₀ θ).im]
  have hK0_empty : K₀ = ∅ := by
    by_contra hne
    have hK0ne : K₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    let nMax := K₀.max' hK0ne
    have hnMax_mem : nMax ∈ K₀ := Finset.max'_mem K₀ hK0ne
    have hnMax_pos : 1 ≤ nMax := hK₀_pos nMax hnMax_mem
    have hBl_shift : ∀ θ : ℝ, B_l θ = ∑ m ∈ Finset.Icc 1 (D - 1),
        (εZ ((rTop + m : ℕ) : ℤ) : ℂ) * eUnit (((rTop + m - (M : ℤ) : ℤ) : ℝ) * θ) :=
      fun θ ↦ by
        have hU_eq : U_l θ = ∑ m ∈ Finset.range rTop, (εZ (m : ℤ) : ℂ) * eUnit ((m : ℝ) * θ) := by
          dsimp only [U_l]; rw [hKl0, Finset.sum_empty, add_zero]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_range] at hm
          by_cases hmodd : Odd m
          · rw [htail_eq m hm hmodd]
          · have hme : Even m := Nat.not_odd_iff_even.mp hmodd
            rw [(htail m hm).2 hme, heven (m : ℤ) (by exact_mod_cast hme)]
        have he1 : A₀ θ =
            (∑ m ∈ Finset.range rTop, (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ)) +
            ∑ m ∈ Finset.Ico rTop D,
              (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ) := by
          dsimp only [A₀]
          have h1 : Finset.range D = Finset.range rTop ∪ Finset.Ico rTop D := by
            ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun _ ha hb ↦ by
            rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega)]
        have he2 : (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * U_l θ =
            (∑ m ∈ Finset.range rTop,
              (εZ (m : ℤ) : ℂ) * eUnit (((D + m - (M : ℤ) : ℤ) : ℝ) * θ)) -
            ∑ m ∈ Finset.range rTop,
              (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ) := by
          rw [hU_eq, sub_mul, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_
          · rw [show eUnit ((M : ℝ) * θ) * ((εZ (m : ℤ) : ℂ) * eUnit ((m : ℝ) * θ)) =
              (εZ (m : ℤ) : ℂ) * (eUnit ((M : ℝ) * θ) * eUnit ((m : ℝ) * θ)) by ring, ← eUnit_add]
            congr 2; dsimp [D]; push_cast; ring
          · rw [show eUnit (-(M : ℝ) * θ) * ((εZ (m : ℤ) : ℂ) * eUnit ((m : ℝ) * θ)) =
              (εZ (m : ℤ) : ℂ) * (eUnit (-(M : ℝ) * θ) * eUnit ((m : ℝ) * θ)) by ring, ← eUnit_add]
            congr 2; push_cast; ring
        have he3 :
            (∑ m ∈ Finset.Ico rTop D, (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ)) +
            ∑ m ∈ Finset.range rTop,
              (εZ (m : ℤ) : ℂ) * eUnit (((D + m - (M : ℤ) : ℤ) : ℝ) * θ) =
            ∑ m ∈ Finset.range D, (εZ ((rTop + m : ℕ) : ℤ) : ℂ) *
              eUnit ((((rTop + m : ℕ) : ℤ) - (M : ℤ) : ℤ) * θ) := by
          have hI1 : ∑ m ∈ Finset.Ico rTop D,
                (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ) =
              ∑ m ∈ Finset.range (D - rTop), (εZ ((rTop + m : ℕ) : ℤ) : ℂ) *
                eUnit ((((rTop + m : ℕ) : ℤ) - (M : ℤ) : ℤ) * θ) := by
            refine Finset.sum_bij (fun m _ ↦ m - rTop)
              (fun m hm ↦ by rw [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega))
              (fun m₁ hm₁ m₂ hm₂ h ↦ by rw [Finset.mem_Ico] at hm₁ hm₂; omega)
              (fun k hk ↦ ⟨rTop + k, Finset.mem_Ico.mpr ⟨by omega,
                by rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
              (fun m hm ↦ by
                rw [Finset.mem_Ico] at hm; have hsub : rTop + (m - rTop) = m := by omega
                rw [hsub])
          have hI2 : ∑ m ∈ Finset.range rTop, (εZ (m : ℤ) : ℂ) *
                eUnit (((D + m - (M : ℤ) : ℤ) : ℝ) * θ) =
              ∑ m ∈ Finset.Ico (D - rTop) D, (εZ ((rTop + m : ℕ) : ℤ) : ℂ) *
                eUnit ((((rTop + m : ℕ) : ℤ) - (M : ℤ) : ℤ) * θ) := by
            refine Finset.sum_bij (fun m _ ↦ D - rTop + m)
              (fun m hm ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
              (fun _ _ _ _ h ↦ by omega)
              (fun k hk ↦ ⟨k - (D - rTop),
                Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega),
                by rw [Finset.mem_Ico] at hk; omega⟩)
              (fun m _ ↦ by
                have hle : rTop ≤ D := by dsimp [D]; omega
                have hidx : ((rTop + (D - rTop + m) : ℕ) : ℤ) = (m : ℤ) + (D : ℤ) := by
                  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle]; ring
                rw [hidx]
                have hp := hper_nat 1 (m : ℤ); rw [Nat.cast_one, one_mul] at hp; rw [hp]
                congr 2; push_cast; ring)
          have hsplit : Finset.range D = Finset.range (D - rTop) ∪ Finset.Ico (D - rTop) D := by
            ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          rw [hI1, hI2, hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun _ ha hb ↦ by
            rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega)]
        dsimp only [B_l]; change A₀ θ + (eUnit ((M : ℝ) * θ) - eUnit (-(M : ℝ) * θ)) * U_l θ = _
        rw [he1, he2]
        have he4 :
            (∑ m ∈ Finset.range rTop, (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ)) +
            ∑ m ∈ Finset.Ico rTop D, (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ) +
            ((∑ m ∈ Finset.range rTop,
                (εZ (m : ℤ) : ℂ) * eUnit (((D + m - (M : ℤ) : ℤ) : ℝ) * θ)) -
              ∑ m ∈ Finset.range rTop,
                (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ)) =
            (∑ m ∈ Finset.Ico rTop D, (εZ (m : ℤ) : ℂ) * eUnit (((m : ℤ) - (M : ℤ) : ℤ) * θ)) +
              ∑ m ∈ Finset.range rTop,
                (εZ (m : ℤ) : ℂ) * eUnit (((D + m - (M : ℤ) : ℤ) : ℝ) * θ) := by
          ring
        rw [he4, he3]
        have h0drop : Finset.range D = insert 0 (Finset.Icc 1 (D - 1)) := by
          ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h0drop, Finset.sum_insert (by simp)]
        have hrE : Even (rTop : ℤ) := by exact_mod_cast hrEven
        rw [add_zero, heven _ hrE, Int.cast_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun m _ ↦ by push_cast; rfl
    have hBl_int : ∫ θ in (0 : ℝ)..1,
        (B_l θ * starRingEnd ℂ (B_l θ)) * eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ) = 0 := by
      let S_Bl : Finset ℤ :=
        (Finset.Icc 1 (D - 1)).image fun m : ℕ ↦ (rTop : ℤ) + (m : ℤ) - (M : ℤ)
      let c_Bl : ℤ → ℂ := fun k ↦ (εZ (k + (M : ℤ)) : ℂ)
      have hBl_eq : ∀ θ : ℝ, B_l θ = ∑ k ∈ S_Bl, c_Bl k * eUnit ((k : ℝ) * θ) := fun θ ↦ by
        rw [hBl_shift θ]; dsimp only [S_Bl]
        rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [c_Bl]; congr 2
        congr 2; omega
      simp_rw [hBl_eq]
      exact sum_eUnit_conj_prod_freq_bound S_Bl c_Bl ((rTop : ℤ) + 1 - (M : ℤ))
        ((rTop : ℤ) + (D : ℤ) - 1 - (M : ℤ)) (2 * (M : ℤ) + 2 * (nMax : ℤ))
        (fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          rw [Finset.mem_Icc] at hm; omega)
        (by dsimp [D]; omega)
    let K₀' := K₀.erase nMax
    let s1 := (Finset.range D).image (fun m : ℕ ↦ (m : ℤ) - (M : ℤ))
    let s2 := K₀'.image (fun n : ℕ ↦ (M : ℤ) + (n : ℤ))
    let s3 := K₀.image (fun n : ℕ ↦ (M : ℤ) - (n : ℤ))
    let s4 := K₀.image (fun n : ℕ ↦ -(M : ℤ) + (n : ℤ))
    let s5 := K₀.image (fun n : ℕ ↦ -(M : ℤ) - (n : ℤ))
    let sRest : Finset ℤ := s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5
    let c1 : ℤ → ℂ := fun k ↦ if k ∈ s1 then -(εZ (k + (M : ℤ)) : ℂ) else 0
    let c2 : ℤ → ℂ := fun k ↦ if k ∈ s2 then -(εZ (k - (M : ℤ)) : ℂ) else 0
    let c3 : ℤ → ℂ := fun k ↦ if k ∈ s3 then -(εZ ((M : ℤ) - k) : ℂ) else 0
    let c4 : ℤ → ℂ := fun k ↦ if k ∈ s4 then (εZ (k + (M : ℤ)) : ℂ) else 0
    let c5 : ℤ → ℂ := fun k ↦ if k ∈ s5 then (εZ (-(M : ℤ) - k) : ℂ) else 0
    let cRest : ℤ → ℂ := fun k ↦ c1 k + c2 k + c3 k + c4 k + c5 k
    have hG0_dec : ∀ θ : ℝ, G₀ θ = (-εZ (nMax : ℤ) : ℂ) * eUnit (((M + nMax : ℕ) : ℝ) * θ) +
        ∑ k ∈ sRest, cRest k * eUnit ((k : ℝ) * θ) := fun θ ↦ by
      have hA_sum : -A₀ θ = ∑ k ∈ s1, c1 k * eUnit ((k : ℝ) * θ) := by
        dsimp only [A₀, s1]; rw [← Finset.sum_neg_distrib,
          Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmem : (m : ℤ) - (M : ℤ) ∈ s1 := Finset.mem_image_of_mem _ hm
        simp only [c1, hmem, ↓reduceIte, sub_add_cancel]; push_cast; ring
      have he_split : ∀ (s : ℝ) (f : ℕ → ℝ) (g : ℕ → ℂ),
          (∑ n ∈ K₀, eUnit (s * θ) * (g n * (eUnit (f n * θ) + eUnit (-f n * θ)))) =
          (∑ n ∈ K₀, g n * eUnit ((s + f n) * θ)) +
            ∑ n ∈ K₀, g n * eUnit ((s - f n) * θ) := fun s f g ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_add, mul_add]
        have ha : eUnit (s * θ) * (g n * eUnit (f n * θ)) = g n * eUnit ((s + f n) * θ) := by
          rw [mul_left_comm, ← eUnit_add, show s * θ + f n * θ = (s + f n) * θ by ring]
        have hb : eUnit (s * θ) * (g n * eUnit (-f n * θ)) = g n * eUnit ((s - f n) * θ) := by
          rw [mul_left_comm, ← eUnit_add, show s * θ + -f n * θ = (s - f n) * θ by ring]
        rw [ha, hb]
      have hposM := he_split (M : ℝ) (fun n ↦ (n : ℝ)) (fun n ↦ (-εZ (n : ℤ) : ℂ))
      have hnegM := he_split (-(M : ℝ)) (fun n ↦ (n : ℝ)) (fun n ↦ (-εZ (n : ℤ) : ℂ))
      have hK0_split : ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit (((M : ℝ) + (n : ℝ)) * θ) =
          (-εZ (nMax : ℤ) : ℂ) * eUnit (((M + nMax : ℕ) : ℝ) * θ) +
            ∑ k ∈ s2, c2 k * eUnit ((k : ℝ) * θ) := by
        rw [← Finset.add_sum_erase K₀ _ hnMax_mem]; dsimp only [s2, K₀']
        rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        congr 1
        · push_cast; rfl
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hmem : (M : ℤ) + (n : ℤ) ∈ s2 := Finset.mem_image_of_mem _ hn
          simp only [c2, hmem, ↓reduceIte, add_sub_cancel_left]; push_cast; rfl
      have hM1 : ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit (((M : ℝ) - (n : ℝ)) * θ) =
          ∑ k ∈ s3, c3 k * eUnit ((k : ℝ) * θ) := by
        dsimp only [s3]; rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hmem : (M : ℤ) - (n : ℤ) ∈ s3 := Finset.mem_image_of_mem _ hn
        simp only [c3, hmem, ↓reduceIte, sub_sub_cancel]; push_cast; rfl
      have hM2 : -(∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit ((-(M : ℝ) + (n : ℝ)) * θ)) =
          ∑ k ∈ s4, c4 k * eUnit ((k : ℝ) * θ) := by
        dsimp only [s4]; rw [← Finset.sum_neg_distrib, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hmem : -(M : ℤ) + (n : ℤ) ∈ s4 := Finset.mem_image_of_mem _ hn
        simp only [c4, hmem, ↓reduceIte, neg_add_cancel_comm]; push_cast; simp
      have hM3 : -(∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit ((-(M : ℝ) - (n : ℝ)) * θ)) =
          ∑ k ∈ s5, c5 k * eUnit ((k : ℝ) * θ) := by
        dsimp only [s5]; rw [← Finset.sum_neg_distrib, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hmem : -(M : ℤ) - (n : ℤ) ∈ s5 := Finset.mem_image_of_mem _ hn
        simp only [c5, hmem, ↓reduceIte]
        rw [show -(M : ℤ) - (-(M : ℤ) - (n : ℤ)) = (n : ℤ) by ring]
        push_cast; ring
      have hsub_sum : ∀ (S : Finset ℤ) (f : ℤ → ℂ), S ⊆ sRest → (∀ k ∉ S, f k = 0) →
          ∑ k ∈ S, f k * eUnit ((k : ℝ) * θ) = ∑ k ∈ sRest, f k * eUnit ((k : ℝ) * θ) :=
        fun S f hS h0 ↦ Finset.sum_subset hS fun k _ hk ↦ by rw [h0 k hk, zero_mul]
      have hS1 : s1 ⊆ sRest := fun _ hx ↦ by simp [sRest, hx]
      have hS2 : s2 ⊆ sRest := fun _ hx ↦ by simp [sRest, hx]
      have hS3 : s3 ⊆ sRest := fun _ hx ↦ by simp [sRest, hx]
      have hS4 : s4 ⊆ sRest := fun _ hx ↦ by simp [sRest, hx]
      have hS5 : s5 ⊆ sRest := fun _ hx ↦ by simp [sRest, hx]
      have hG_expand : G₀ θ = (-A₀ θ) +
          (((-εZ (nMax : ℤ) : ℂ) * eUnit (((M + nMax : ℕ) : ℝ) * θ) +
            ∑ k ∈ s2, c2 k * eUnit ((k : ℝ) * θ)) +
            ∑ k ∈ s3, c3 k * eUnit ((k : ℝ) * θ) +
            ∑ k ∈ s4, c4 k * eUnit ((k : ℝ) * θ) +
            ∑ k ∈ s5, c5 k * eUnit ((k : ℝ) * θ)) := by
        dsimp only [G₀, S₀]; rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
        have hpos_rw : ∑ n ∈ K₀, eUnit ((M : ℝ) * θ) *
              ((-εZ (n : ℤ) : ℂ) * (eUnit ((n : ℝ) * θ) + eUnit (-(n : ℝ) * θ))) =
            ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit (((M : ℝ) + (n : ℝ)) * θ) +
              ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit (((M : ℝ) - (n : ℝ)) * θ) := by
          simpa [neg_mul] using hposM
        have hneg_rw : ∑ n ∈ K₀, eUnit (-(M : ℝ) * θ) *
              ((-εZ (n : ℤ) : ℂ) * (eUnit ((n : ℝ) * θ) + eUnit (-(n : ℝ) * θ))) =
            ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit ((-(M : ℝ) + (n : ℝ)) * θ) +
              ∑ n ∈ K₀, (-εZ (n : ℤ) : ℂ) * eUnit ((-(M : ℝ) - (n : ℝ)) * θ) := by
          simpa [neg_mul] using hnegM
        rw [hpos_rw, hneg_rw, hK0_split, hM1, ← hM2, ← hM3]; ring
      rw [hG_expand, hA_sum,
        hsub_sum s1 c1 hS1 (fun k hk ↦ by simp [c1, hk]),
        hsub_sum s2 c2 hS2 (fun k hk ↦ by simp [c2, hk]),
        hsub_sum s3 c3 hS3 (fun k hk ↦ by simp [c3, hk]),
        hsub_sum s4 c4 hS4 (fun k hk ↦ by simp [c4, hk]),
        hsub_sum s5 c5 hS5 (fun k hk ↦ by simp [c5, hk])]
      have hsum_combine : ∑ k ∈ sRest, cRest k * eUnit ((k : ℝ) * θ) =
          (∑ k ∈ sRest, c1 k * eUnit ((k : ℝ) * θ)) +
          (∑ k ∈ sRest, c2 k * eUnit ((k : ℝ) * θ)) +
          (∑ k ∈ sRest, c3 k * eUnit ((k : ℝ) * θ)) +
          (∑ k ∈ sRest, c4 k * eUnit ((k : ℝ) * θ)) +
          (∑ k ∈ sRest, c5 k * eUnit ((k : ℝ) * θ)) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [cRest]; ring
      rw [hsum_combine]; ring
    have hsRest_bd : ∀ k ∈ sRest, k < ((M + nMax : ℕ) : ℤ) := fun k hk ↦ by
      simp only [sRest, Finset.mem_union] at hk
      rcases hk with ((((hk | hk) | hk) | hk) | hk)
      · rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        rw [Finset.mem_range] at hm; dsimp [D] at hm; omega
      · rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        rw [Finset.mem_erase] at hn
        have hle : n ≤ nMax := Finset.le_max' K₀ n hn.2
        omega
      · rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        have := hK₀_pos n hn; omega
      · rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        have hle : n ≤ nMax := Finset.le_max' K₀ n hn
        omega
      · rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        have := hK₀_pos n hn; omega
    have hcTop_sq : (-εZ (nMax : ℤ) : ℂ) ^ 2 = 1 := by
      have h1 := odd_coeff_unit_sq (hodd (nMax : ℤ) (by exact_mod_cast hK₀_odd nMax hnMax_mem))
      have : ((-εZ (nMax : ℤ) : ℂ) ^ 2) = (((εZ (nMax : ℤ) * εZ (nMax : ℤ) : ℤ) : ℂ)) := by
        push_cast; ring
      rw [this, h1]; simp
    have hG0_int : ∫ θ in (0 : ℝ)..1,
        (G₀ θ) ^ 2 * eUnit (-((2 * (M + nMax) : ℤ) : ℝ) * θ) = 1 :=
      intervalIntegral_sq_top_freq_eq_one hcTop_sq hsRest_bd G₀ hG0_dec
    have hW_int0 : ∫ θ in (0 : ℝ)..1,
        (W θ : ℂ) * eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ) = 0 := by
      have hzero : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          (W θ : ℂ) * eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ) = 0 := fun θ hθ ↦ by
        rw [hW_zero θ hθ]; simp
      have hcon : Set.EqOn
          (fun θ ↦ (W θ : ℂ) * eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ)) (fun _ ↦ 0)
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]; exact hzero
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_zero]
    have hW_split_int : ∫ θ in (0 : ℝ)..1,
          (W θ : ℂ) * eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ) =
        (∫ θ in (0 : ℝ)..1, (B_l θ * starRingEnd ℂ (B_l θ)) *
          eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ)) +
        ∫ θ in (0 : ℝ)..1, (G₀ θ) ^ 2 * eUnit (-((2 * (M + nMax) : ℤ) : ℝ) * θ) := by
      have hWeq : ∀ θ : ℝ, (W θ : ℂ) * eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ) =
          (B_l θ * starRingEnd ℂ (B_l θ)) * eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ) +
          (G₀ θ) ^ 2 * eUnit (-((2 * (M + nMax) : ℤ) : ℝ) * θ) := fun θ ↦ by
        have hBl_sq : (‖B_l θ‖ ^ 2 : ℂ) = B_l θ * starRingEnd ℂ (B_l θ) := by
          rw [← Complex.ofReal_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hIm_sq : ((|(B₀ θ).im| : ℝ) ^ 2 : ℂ) = -(G₀ θ ^ 2) := by
          rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, hG0_eq_im, mul_pow, Complex.I_sq]
          ring
        have hW_c : (W θ : ℂ) = B_l θ * starRingEnd ℂ (B_l θ) + G₀ θ ^ 2 := by
          dsimp only [W]
          rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow, hBl_sq, hIm_sq]; ring
        have hexp : (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ) =
            (-((2 * (M + nMax) : ℤ) : ℝ) * θ) := by push_cast; ring
        rw [hW_c, add_mul]; congr 2; rw [hexp]
      have hcontBl : Continuous (fun θ : ℝ ↦ (B_l θ * starRingEnd ℂ (B_l θ)) *
          eUnit (-((2 * M + 2 * nMax : ℤ) : ℝ) * θ)) := by
        have hA : Continuous A₀ := continuous_finsetSum _ fun m _ ↦
          continuous_const.mul (continuous_eUnit_mul_b _)
        have hU : Continuous U_l :=
          (continuous_finsetSum _ fun m _ ↦ continuous_const.mul (continuous_eUnit_mul_b _)).add
          (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_eUnit_mul_b _))
        have hB : Continuous B_l := hA.add (((continuous_eUnit_mul_b _).sub
          (continuous_eUnit_mul_b _)).mul hU)
        exact (hB.mul (Complex.continuous_conj.comp hB)).mul (continuous_eUnit_mul_b _)
      have hcontG : Continuous (fun θ : ℝ ↦ (G₀ θ) ^ 2 *
          eUnit (-((2 * (M + nMax) : ℤ) : ℝ) * θ)) := by
        have hA : Continuous A₀ := continuous_finsetSum _ fun m _ ↦
          continuous_const.mul (continuous_eUnit_mul_b _)
        have hS : Continuous S₀ := continuous_finsetSum _ fun n _ ↦
          continuous_const.mul ((continuous_eUnit_mul_b _).add (continuous_eUnit_mul_b _))
        have hG : Continuous G₀ :=
          hA.neg.add (((continuous_eUnit_mul_b _).sub (continuous_eUnit_mul_b _)).mul hS)
        exact (hG.pow 2).mul (continuous_eUnit_mul_b _)
      simp_rw [hWeq]
      exact intervalIntegral.integral_add (hcontBl.intervalIntegrable 0 1)
        (hcontG.intervalIntegrable 0 1)
    rw [hW_int0, hBl_int, hG0_int, zero_add] at hW_split_int
    norm_num at hW_split_int
  exact ⟨hKl0, htail_eq, hK0_empty, hBl_eq_B0_all⟩

end

end Papers.arxiv_2312_04454
