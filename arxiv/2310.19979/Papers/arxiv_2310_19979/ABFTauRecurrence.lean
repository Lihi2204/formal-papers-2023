module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Christiana, Huizheng Guo, Jozef H.
   Przytycki, "Using Fibonacci Numbers and Chebyshev Polynomials to Express Fox Coloring Groups
   and Alexander-Burau-Fox Modules of Diagrams of Wheel Graphs", arXiv:2310.19979v2,
   https://arxiv.org/abs/2310.19979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19979.ABFAction

/-!
# Auxiliary ABF Recurrences and `2 × 2` Cokernel Equivalences over Commutative Rings

Bridges `TauCeti.OrientedPDCode`'s crossing-orientation convention (`tauAbfMatrix`) with the
paper's `2 × 2` Alexander-Burau-Fox relation matrix (`abfMatrix`) via an explicit diagonal unit
equivalence, and provides unimodular row/column cokernel isomorphisms over arbitrary commutative
rings `R`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_19979

open Matrix

section TauCetiABFAux

variable {R : Type*} [CommRing R] (t tInv : R)

/-- Auxiliary recurrence sequences `(P̃_n, Q̃_n)` matching `TauCeti.OrientedPDCode`'s
left-over-right orientation convention on `(σ₁ σ₂⁻¹)^n` with `b_0 = 0`. -/
def tauAbfPQ : ℕ → R → R → R × R
  | 0, _, _ => (0, 0)
  | n + 1, a, c =>
      let pq := tauAbfPQ n a c
      let qPrev := if n = 0 then 0 else (tauAbfPQ (n - 1) a c).2 + c
      let pNext := (1 - t) * (pq.1 + a) + t * qPrev - a
      let qNext := tInv * (pq.1 + a) + (1 - tInv) * (pq.2 + c) - c
      (pNext, qNext)

/-- First component `P̃_n(a, c)` of `tauAbfPQ t tInv n a c`. -/
def tauAbfP (n : ℕ) (a c : R) : R := (tauAbfPQ t tInv n a c).1

/-- Second component `Q̃_n(a, c)` of `tauAbfPQ t tInv n a c`. -/
def tauAbfQ (n : ℕ) (a c : R) : R := (tauAbfPQ t tInv n a c).2

@[simp] theorem tauAbfP_zero (a c : R) : tauAbfP t tInv 0 a c = 0 := by
  simp [tauAbfP, tauAbfPQ]

@[simp] theorem tauAbfQ_zero (a c : R) : tauAbfQ t tInv 0 a c = 0 := by
  simp [tauAbfQ, tauAbfPQ]

theorem tauAbfP_one (a c : R) : tauAbfP t tInv 1 a c = -t * a := by
  simp only [tauAbfP, tauAbfPQ, ↓reduceIte, zero_add, mul_zero, add_zero]
  ring

theorem tauAbfQ_one (a c : R) : tauAbfQ t tInv 1 a c = tInv * a - tInv * c := by
  simp only [tauAbfQ, tauAbfPQ, zero_add]
  ring

theorem tauAbfP_succ_succ (n : ℕ) (a c : R) :
    tauAbfP t tInv (n + 2) a c =
      (1 - t) * (tauAbfP t tInv (n + 1) a c + a) + t * (tauAbfQ t tInv n a c + c) - a := by
  simp [tauAbfP, tauAbfQ, tauAbfPQ]

theorem tauAbfQ_succ (n : ℕ) (a c : R) :
    tauAbfQ t tInv (n + 1) a c =
      tInv * (tauAbfP t tInv n a c + a) + (1 - tInv) * (tauAbfQ t tInv n a c + c) - c := by
  simp [tauAbfP, tauAbfQ, tauAbfPQ]

/-- Coefficient polynomial `P̃_n^a = P̃_n(1, 0)`. -/
def tauAbfPa (n : ℕ) : R := tauAbfP t tInv n 1 0

/-- Coefficient polynomial `P̃_n^c = P̃_n(0, 1)`. -/
def tauAbfPc (n : ℕ) : R := tauAbfP t tInv n 0 1

/-- Coefficient polynomial `Q̃_n^a = Q̃_n(1, 0)`. -/
def tauAbfQa (n : ℕ) : R := tauAbfQ t tInv n 1 0

/-- Coefficient polynomial `Q̃_n^c = Q̃_n(0, 1)`. -/
def tauAbfQc (n : ℕ) : R := tauAbfQ t tInv n 0 1

theorem tauAbfPa_def (n : ℕ) : tauAbfPa t tInv n = tauAbfP t tInv n 1 0 := by rfl
theorem tauAbfPc_def (n : ℕ) : tauAbfPc t tInv n = tauAbfP t tInv n 0 1 := by rfl
theorem tauAbfQa_def (n : ℕ) : tauAbfQa t tInv n = tauAbfQ t tInv n 1 0 := by rfl
theorem tauAbfQc_def (n : ℕ) : tauAbfQc t tInv n = tauAbfQ t tInv n 0 1 := by rfl

/-- `2 × 2` presentation matrix `Ã_n` arising from `TauCeti.OrientedPDCode`'s crossing
convention. -/
def tauAbfMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  !![tauAbfPa t tInv n, tauAbfPc t tInv n; tauAbfQa t tInv n, tauAbfQc t tInv n]

theorem tauAbfMatrix_def (n : ℕ) :
    tauAbfMatrix t tInv n =
      !![tauAbfPa t tInv n, tauAbfPc t tInv n; tauAbfQa t tInv n, tauAbfQc t tInv n] := by rfl

theorem tauAbfMatrix_zero : tauAbfMatrix t tInv 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tauAbfMatrix, tauAbfPa, tauAbfPc, tauAbfQa, tauAbfQc]

theorem tauAbfMatrix_one : tauAbfMatrix t tInv 1 = !![-t, 0; tInv, -tInv] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauAbfMatrix, tauAbfPa, tauAbfPc, tauAbfQa, tauAbfQc, tauAbfP_one, tauAbfQ_one]

theorem tauAbfP_add_three (ht : t * tInv = 1) (m : ℕ) (a c : R) :
    tauAbfP t tInv (m + 3) a c =
      (abfZ t tInv + 1) * tauAbfP t tInv (m + 2) a c -
        (abfZ t tInv + 1) * tauAbfP t tInv (m + 1) a c + tauAbfP t tInv m a c := by
  have hp3 := tauAbfP_succ_succ t tInv (m + 1) a c
  have hq1 := tauAbfQ_succ t tInv m a c
  have hp2 := tauAbfP_succ_succ t tInv m a c
  simp only [Nat.add_assoc, Nat.reduceAdd] at hp3
  rw [hp3, hq1, abfZ_def]
  linear_combination
    (tauAbfP t tInv m a c - tauAbfP t tInv (m + 1) a c) * ht + (tInv - 1) * hp2

theorem tauAbfP_add_two (ht : t * tInv = 1) (n : ℕ) (a c : R) :
    tauAbfP t tInv (n + 2) a c =
      abfZ t tInv * tauAbfP t tInv (n + 1) a c - tauAbfP t tInv n a c + (-t - 1) * a + t * c := by
  induction n with
  | zero =>
    rw [tauAbfP_succ_succ, tauAbfP_one, tauAbfP_zero, tauAbfQ_zero, abfZ_def]
    linear_combination (-a) * ht
  | succ m ih =>
    rw [tauAbfP_add_three t tInv ht m a c, ih]
    ring

theorem tauAbfQ_add_three (ht : t * tInv = 1) (m : ℕ) (a c : R) :
    tauAbfQ t tInv (m + 3) a c =
      (abfZ t tInv + 1) * tauAbfQ t tInv (m + 2) a c -
        (abfZ t tInv + 1) * tauAbfQ t tInv (m + 1) a c + tauAbfQ t tInv m a c := by
  have hq3 := tauAbfQ_succ t tInv (m + 2) a c
  have hp2 := tauAbfP_succ_succ t tInv m a c
  have hq2 := tauAbfQ_succ t tInv (m + 1) a c
  simp only [Nat.add_assoc, Nat.reduceAdd] at hq3
  rw [hq3, hp2, abfZ_def]
  linear_combination
    (tauAbfQ t tInv m a c - tauAbfQ t tInv (m + 1) a c) * ht + (t - 1) * hq2

theorem tauAbfQ_add_two (ht : t * tInv = 1) (n : ℕ) (a c : R) :
    tauAbfQ t tInv (n + 2) a c =
      abfZ t tInv * tauAbfQ t tInv (n + 1) a c - tauAbfQ t tInv n a c +
        tInv * a + (-tInv - 1) * c := by
  induction n with
  | zero =>
    have hq2 := tauAbfQ_succ t tInv 1 a c
    have hq1 := tauAbfQ_succ t tInv 0 a c
    simp only [Nat.zero_add, Nat.reduceAdd] at hq2 hq1
    rw [hq2, hq1, tauAbfP_one, tauAbfP_zero, tauAbfQ_zero, abfZ_def]
    linear_combination (-c) * ht
  | succ m ih =>
    rw [tauAbfQ_add_three t tInv ht m a c, ih]
    ring

theorem tauAbfMatrix_add_two (ht : t * tInv = 1) (n : ℕ) :
    tauAbfMatrix t tInv (n + 2) =
      abfZ t tInv • tauAbfMatrix t tInv (n + 1) - tauAbfMatrix t tInv n +
        !![-t - 1, t; tInv, -tInv - 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tauAbfMatrix, tauAbfPa, tauAbfPc, tauAbfQa, tauAbfQc, tauAbfP_add_two,
      tauAbfQ_add_two, ht]

theorem abfMatrix_add_two (ht : t * tInv = 1) (n : ℕ) :
    abfMatrix t tInv (n + 2) =
      abfZ t tInv • abfMatrix t tInv (n + 1) - abfMatrix t tInv n +
        !![-(1 + tInv), tInv; t, -(1 + t)] := by
  have hqa2 : abfQa t tInv (n + 2) =
      abfZ t tInv * abfQa t tInv (n + 1) - abfQa t tInv n + t := by
    cases n with
    | zero =>
      rw [abfQa_eq t tInv 1, abfQa_eq t tInv 0, abfPa_add_two t tInv ht 0]
      simp only [zero_add, abfPa_zero, abfQa_zero, abfPa_one]
      rw [abfZ_def]
      linear_combination 1 * ht
    | succ m =>
      have hp_n1 := abfPa_add_two t tInv ht (m + 1)
      have hp_n := abfPa_add_two t tInv ht m
      simp only [Nat.add_assoc, Nat.reduceAdd] at hp_n1
      rw [abfQa_eq t tInv (m + 2), abfQa_eq t tInv (m + 1), abfQa_eq t tInv m]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      rw [hp_n1, hp_n]
      simp only [abfZ_def]
      ring
  have hqc2 : abfQc t tInv (n + 2) =
      abfZ t tInv * abfQc t tInv (n + 1) - abfQc t tInv n - (1 + t) := by
    cases n with
    | zero =>
      rw [abfQc_eq t tInv 1, abfQc_eq t tInv 0, abfPc_add_two t tInv ht 0]
      simp only [zero_add, abfPc_zero, abfQc_zero, abfPc_one]
      rw [abfZ_def]
      linear_combination -1 * ht
    | succ m =>
      have hp_n1 := abfPc_add_two t tInv ht (m + 1)
      have hp_n := abfPc_add_two t tInv ht m
      simp only [Nat.add_assoc, Nat.reduceAdd] at hp_n1
      rw [abfQc_eq t tInv (m + 2), abfQc_eq t tInv (m + 1), abfQc_eq t tInv m]
      simp only [Nat.add_assoc, Nat.reduceAdd]
      rw [hp_n1, hp_n]
      simp only [abfZ_def]
      ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [abfMatrix_def, abfPa_add_two, abfPc_add_two, hqa2, hqc2, ht] <;>
    ring

/-- Exact diagonal unit equivalence between `abfMatrix` and `tauAbfMatrix` for all `n : ℕ`. -/
theorem diag_mul_abfMatrix_mul_diag_eq_tauAbfMatrix (ht : t * tInv = 1) (n : ℕ) :
    !![(1 : R), 0; 0, tInv ^ 3] * abfMatrix t tInv n * !![t, 0; 0, t ^ 2] =
      tauAbfMatrix t tInv n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [tauAbfMatrix_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [abfMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]
  | one =>
    rw [tauAbfMatrix_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [abfMatrix_def, abfPa_one, abfPc_one, abfQa_one, abfQc_one,
        Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (tInv ^ 2 * t + tInv) * ht
    · linear_combination (tInv ^ 2 * t + tInv) * ht
  | more k ih0 ih1 =>
    rw [abfMatrix_add_two t tInv ht, tauAbfMatrix_add_two t tInv ht]
    have hdist : ∀ (A B C : Matrix (Fin 2) (Fin 2) R),
        !![(1 : R), 0; 0, tInv ^ 3] * (abfZ t tInv • A - B + C) * !![t, 0; 0, t ^ 2] =
          abfZ t tInv • (!![(1 : R), 0; 0, tInv ^ 3] * A * !![t, 0; 0, t ^ 2]) -
            !![(1 : R), 0; 0, tInv ^ 3] * B * !![t, 0; 0, t ^ 2] +
            !![(1 : R), 0; 0, tInv ^ 3] * C * !![t, 0; 0, t ^ 2] := by
      intro A B C
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> ring
    rw [hdist, ih1, ih0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -1 * ht
    · linear_combination t * ht
    · linear_combination (tInv ^ 2 * t + tInv) * ht
    · linear_combination -(tInv ^ 2 * t ^ 2 + tInv ^ 2 * t + tInv * t + tInv + 1) * ht

theorem tauAbfP_succ_step (j : ℕ) :
    tauAbfPa t tInv (j + 1) =
      (1 - t) * (tauAbfPa t tInv j + 1) +
        t * (if j = 0 then 0 else tauAbfQa t tInv (j - 1)) - 1 := by
  simp [tauAbfPa, tauAbfQa, tauAbfP, tauAbfQ, tauAbfPQ]

theorem tauAbfPc_succ_step (j : ℕ) :
    tauAbfPc t tInv (j + 1) =
      (1 - t) * tauAbfPc t tInv j +
        t * (if j = 0 then 0 else tauAbfQc t tInv (j - 1) + 1) := by
  simp only [tauAbfPc, tauAbfQc, tauAbfP, tauAbfQ, tauAbfPQ, add_zero, sub_zero]

theorem tauAbfQa_succ_step (j : ℕ) :
    tauAbfQa t tInv (j + 1) =
      tInv * (tauAbfPa t tInv j + 1) + (1 - tInv) * tauAbfQa t tInv j := by
  simp [tauAbfPa, tauAbfQa, tauAbfP, tauAbfQ, tauAbfPQ]

theorem tauAbfQc_succ_step (j : ℕ) :
    tauAbfQc t tInv (j + 1) =
      tInv * tauAbfPc t tInv j + (1 - tInv) * (tauAbfQc t tInv j + 1) - 1 := by
  simp [tauAbfPc, tauAbfQc, tauAbfP, tauAbfQ, tauAbfPQ]

/-- Unrolls a cyclic `3`-strand system `(x_k, y_k, z_k)` over an `R`-module `M` with `y_0 = 0`
in terms of `tauAbfPa`, `tauAbfPc`, `tauAbfQa`, `tauAbfQc`. -/
theorem wheel_abf_unroll_of_y0_zero {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (hn : 1 ≤ n)
    (x y z : ℕ → M) (hy0 : y 0 = 0)
    (hx : ∀ k < n, x ((k + 1) % n) = (1 - t) • x k + t • y k)
    (hy : ∀ k < n, y ((k + 1) % n) = z k)
    (hz : ∀ k < n, z ((k + 1) % n) = tInv • x k + (1 - tInv) • z k)
    (m : ℕ) :
    x (m % n) = x 0 + (tauAbfPa t tInv m • x 0 + tauAbfPc t tInv m • z 0) ∧
      z (m % n) = z 0 + (tauAbfQa t tInv m • x 0 + tauAbfQc t tInv m • z 0) ∧
      ∀ r, m = r + 1 → y (m % n) = z 0 + (tauAbfQa t tInv r • x 0 + tauAbfQc t tInv r • z 0) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, fun _ h ↦ absurd h (by omega)⟩
    · simp [tauAbfPa, tauAbfPc]
    · simp [tauAbfQa, tauAbfQc]
  | succ k ih =>
    rcases ih with ⟨ihx, ihz, ihy⟩
    have hkmod : k % n < n := Nat.mod_lt k (by omega)
    have hmod_succ : (k + 1) % n = (k % n + 1) % n := by simp [Nat.add_mod]
    have hy_step : y ((k + 1) % n) = z 0 + (tauAbfQa t tInv k • x 0 + tauAbfQc t tInv k • z 0) := by
      rw [hmod_succ, hy (k % n) hkmod, ihz]
    have hx_step : x ((k + 1) % n) =
        x 0 + (tauAbfPa t tInv (k + 1) • x 0 + tauAbfPc t tInv (k + 1) • z 0) := by
      rw [hmod_succ, hx (k % n) hkmod, ihx]
      cases k with
      | zero =>
        rw [Nat.zero_mod, hy0, Nat.zero_add]
        simp only [tauAbfPa, tauAbfPc]
        rw [tauAbfP_one, tauAbfP_one, tauAbfP_zero, tauAbfP_zero]
        simp only [zero_smul, add_zero, smul_zero]
        module
      | succ r =>
        have hp_next := tauAbfP_succ_step t tInv (r + 1)
        have hpc_next := tauAbfPc_succ_step t tInv (r + 1)
        have hne : r + 1 ≠ 0 := Nat.succ_ne_zero r
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hne), Nat.add_sub_cancel] at hp_next hpc_next
        rw [ihy r rfl, hp_next, hpc_next]
        module
    have hz_step : z ((k + 1) % n) =
        z 0 + (tauAbfQa t tInv (k + 1) • x 0 + tauAbfQc t tInv (k + 1) • z 0) := by
      rw [hmod_succ, hz (k % n) hkmod, ihz, ihx, tauAbfQa_succ_step, tauAbfQc_succ_step]
      module
    refine ⟨hx_step, hz_step, fun r hr ↦ ?_⟩
    cases hr
    exact hy_step

end TauCetiABFAux

section CokernelTools

/-- Row space of a `2 × 2` matrix over a commutative ring `R`. -/
@[expose]
def matRowSpaceR {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Submodule R (Fin 2 → R) :=
  Submodule.span R (Set.range fun i ↦ M i)

/-- Row-relation cokernel `(Fin 2 → R) ⧸ matRowSpaceR M`. -/
abbrev MatrixCokernelR {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) : Type _ :=
  (Fin 2 → R) ⧸ matRowSpaceR M

theorem matRowSpaceR_mul_left_eq {R : Type*} [CommRing R] {U M : Matrix (Fin 2) (Fin 2) R}
    (hU : IsUnit U.det) : matRowSpaceR (U * M) = matRowSpaceR M := by
  have hle : ∀ (A B : Matrix (Fin 2) (Fin 2) R), matRowSpaceR (A * B) ≤ matRowSpaceR B := by
    intro A B
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
    have hrow : (A * B) i = A i 0 • B 0 + A i 1 • B 1 := by
      ext j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [SetLike.mem_coe, hrow]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  refine le_antisymm (hle U M) ?_
  have hinv : U⁻¹ * (U * M) = M := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  calc
    matRowSpaceR M = matRowSpaceR (U⁻¹ * (U * M)) := by rw [hinv]
    _ ≤ matRowSpaceR (U * M) := hle U⁻¹ (U * M)

/-- Right multiplication by an invertible `2 × 2` matrix `V` induces an `R`-linear isomorphism
between row-space cokernels `MatrixCokernelR M ≃ₗ[R] MatrixCokernelR (M * V)`. -/
def cokernelEquivMulRightR {R : Type*} [CommRing R] {M V : Matrix (Fin 2) (Fin 2) R}
    (hV : IsUnit V.det) : MatrixCokernelR M ≃ₗ[R] MatrixCokernelR (M * V) :=
  let vecMulLin (A : Matrix (Fin 2) (Fin 2) R) : (Fin 2 → R) →ₗ[R] (Fin 2 → R) :=
    { toFun := fun v ↦ v ᵥ* A
      map_add' := fun u v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext j; simp [Matrix.vecMul, dotProduct]; ring }
  let fwd : MatrixCokernelR M →ₗ[R] MatrixCokernelR (M * V) :=
    (matRowSpaceR M).liftQ ((matRowSpaceR (M * V)).mkQ.comp (vecMulLin V))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        have hrow : vecMulLin V (M i) = (M * V) i := by
          ext j; simp [vecMulLin, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hrow]
        exact Submodule.subset_span ⟨i, rfl⟩))
  let bwd : MatrixCokernelR (M * V) →ₗ[R] MatrixCokernelR M :=
    (matRowSpaceR (M * V)).liftQ ((matRowSpaceR M).mkQ.comp (vecMulLin V⁻¹))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ by
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        have hrow : vecMulLin V⁻¹ ((M * V) i) = M i := by
          have h1 : (M * V) i = (M i) ᵥ* V := by
            ext j; simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
          dsimp only [vecMulLin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [h1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hV, Matrix.vecMul_one]
        rw [hrow]
        exact Submodule.subset_span ⟨i, rfl⟩))
  LinearEquiv.ofLinearMap fwd bwd
    (by
      apply LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have h1 : bwd (Submodule.Quotient.mk v) = (matRowSpaceR M).mkQ (vecMulLin V⁻¹ v) := rfl
        have h2 : fwd ((matRowSpaceR M).mkQ (vecMulLin V⁻¹ v)) =
            (matRowSpaceR (M * V)).mkQ (vecMulLin V (vecMulLin V⁻¹ v)) := rfl
        rw [LinearMap.comp_apply, LinearMap.id_apply, h1, h2]
        dsimp only [vecMulLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
        rfl)
    (by
      apply LinearMap.ext fun q ↦ ?_
      induction q using Submodule.Quotient.induction_on with
      | H v =>
        have h1 : fwd (Submodule.Quotient.mk v) = (matRowSpaceR (M * V)).mkQ (vecMulLin V v) := rfl
        have h2 : bwd ((matRowSpaceR (M * V)).mkQ (vecMulLin V v)) =
            (matRowSpaceR M).mkQ (vecMulLin V⁻¹ (vecMulLin V v)) := rfl
        rw [LinearMap.comp_apply, LinearMap.id_apply, h1, h2]
        dsimp only [vecMulLin, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hV, Matrix.vecMul_one]
        rfl)

/-- The row-space cokernel of a `2 × 2` diagonal matrix `diag(d₁, d₂)` over `R` is `R`-linearly
isomorphic to `(R ⧸ Ideal.span {d₁}) × (R ⧸ Ideal.span {d₂})`. -/
def diagonalCokernelEquivR {R : Type*} [CommRing R] (d₁ d₂ : R) :
    MatrixCokernelR !![d₁, 0; 0, d₂] ≃ₗ[R]
      (R ⧸ Ideal.span ({d₁} : Set R)) × (R ⧸ Ideal.span ({d₂} : Set R)) :=
  let f : (Fin 2 → R) →ₗ[R]
      (R ⧸ Ideal.span ({d₁} : Set R)) × (R ⧸ Ideal.span ({d₂} : Set R)) :=
    { toFun := fun v ↦
        (Ideal.Quotient.mk (Ideal.span {d₁}) (v 0), Ideal.Quotient.mk (Ideal.span {d₂}) (v 1))
      map_add' := fun u v ↦ by simp
      map_smul' := fun r v ↦ rfl }
  have hker : LinearMap.ker f = matRowSpaceR !![d₁, 0; 0, d₂] := by
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [LinearMap.mem_ker] at hv
      have h0 : d₁ ∣ v 0 := by
        have h0' : Ideal.Quotient.mk (Ideal.span {d₁}) (v 0) = 0 := congrArg Prod.fst hv
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0'
        exact h0'
      have h1 : d₂ ∣ v 1 := by
        have h1' : Ideal.Quotient.mk (Ideal.span {d₂}) (v 1) = 0 := congrArg Prod.snd hv
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h1'
        exact h1'
      rcases h0 with ⟨q₀, hq₀⟩
      rcases h1 with ⟨q₁, hq₁⟩
      have hv_eq : v = q₀ • (!![d₁, 0; 0, d₂] 0) + q₁ • (!![d₁, 0; 0, d₂] 1) := by
        ext i; fin_cases i <;> simp [hq₀, hq₁, mul_comm]
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      fin_cases i
      · ext
        · exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)
        · exact map_zero _
      · ext
        · exact map_zero _
        · exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)
  have hsurj : Function.Surjective f := by
    rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨![x, y], rfl⟩
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (f.quotKerEquivOfSurjective hsurj)

end CokernelTools

end Papers.arxiv_2310_19979
