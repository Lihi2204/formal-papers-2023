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
public import TauCeti.KnotTheory.Burau.Basic

/-!
# Relation to the Unreduced Burau Representation

Formalizes Section 4 of Christiana, Guo, and Przytycki (`arXiv:2310.19979v2`, lines 1113–1153):
- The unreduced Burau representation `paperBurau n t : BraidGroup n →* GL (Fin n) R` in the
  paper's convention `B(σ_i) = [[I_{i-1}, 0, 0, 0], [0, 0, 1, 0], [0, t, 1 - t, 0], [0, 0, 0, I]]`,
- Exact conjugation relating `paperBurau` to `TauCeti.KnotTheory.burau` via strand reversal,
- Explicit inverse `B(σ_i⁻¹)` and Reidemeister II identity `B(σ_i) * B(σ_i⁻¹) = I_n`,
- Identification of the `(0, 2)` principal submatrix of `B((σ₂⁻¹ σ₁)^m) - I₃` (conjugate to
  `B((σ₁ σ₂⁻¹)^m) - I₃`) with the `2 × 2` Alexander-Burau-Fox relation matrix `abfMatrix`.
-/

public section

namespace Papers.arxiv_2310_19979

open TauCeti TauCeti.BraidGroup TauCeti.KnotTheory Matrix

section BurauSection

/-- Strand-reversal involution matrix `J` on `Fin n`. -/
def strandRevMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun a b ↦ if Fin.rev a = b then 1 else 0

theorem strandRevMatrix_mul_self {R : Type*} [CommRing R] (n : ℕ) :
    strandRevMatrix R n * strandRevMatrix R n = 1 := by
  ext a b
  simp only [Matrix.mul_apply, strandRevMatrix, mul_ite, mul_one, mul_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single b.rev]
  · simp
  · intro j _ hj
    have hjb : j.rev ≠ b := fun h ↦ hj (by simpa using congrArg Fin.rev h)
    simp [hjb]
  · intro hb; exact absurd (Finset.mem_univ _) hb

/-- Strand-reversal general linear element `J ∈ GL (Fin n) R`. -/
def strandRevGL (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R where
  val := strandRevMatrix R n
  inv := strandRevMatrix R n
  val_inv := strandRevMatrix_mul_self n
  inv_val := strandRevMatrix_mul_self n

variable {R : Type*} [CommRing R]

@[simp]
theorem coe_strandRevGL (n : ℕ) :
    (strandRevGL R n : Matrix (Fin n) (Fin n) R) = strandRevMatrix R n := by rfl

private theorem rev_strand_rev {n : ℕ} (i : Fin (n - 1)) :
    Fin.rev (BraidGroup.strand (Fin.rev i)) = BraidGroup.strandSucc i := by
  ext
  simp only [Fin.val_rev, BraidGroup.val_strand, BraidGroup.val_strandSucc]
  have hi := i.isLt
  omega

private theorem rev_strandSucc_rev {n : ℕ} (i : Fin (n - 1)) :
    Fin.rev (BraidGroup.strandSucc (Fin.rev i)) = BraidGroup.strand i := by
  ext
  simp only [Fin.val_rev, BraidGroup.val_strand, BraidGroup.val_strandSucc]
  have hi := i.isLt
  omega

/-- Elementary Burau matrix in the paper's convention (Section 4, line 1126):
`!![0, 1; t, 1 - t]` on `(strand i, strandSucc i)` and the identity elsewhere. -/
def paperBurauMatrix {n : ℕ} (t : R) (i : Fin (n - 1)) : Matrix (Fin n) (Fin n) R :=
  strandRevMatrix R n * burauMatrix t (Fin.rev i) * strandRevMatrix R n

theorem paperBurauMatrix_eq_conj_burauMatrix {n : ℕ} (t : R) (i : Fin (n - 1)) :
    paperBurauMatrix t i =
      strandRevMatrix R n * burauMatrix t (Fin.rev i) * strandRevMatrix R n := by rfl

/-- Entrywise formula
`paperBurauMatrix t i a b = burauMatrix t (Fin.rev i) (Fin.rev a) (Fin.rev b)`. -/
theorem paperBurauMatrix_apply {n : ℕ} (t : R) (i : Fin (n - 1)) (a b : Fin n) :
    paperBurauMatrix t i a b = burauMatrix t (Fin.rev i) (Fin.rev a) (Fin.rev b) := by
  simp only [paperBurauMatrix, strandRevMatrix, Matrix.mul_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single b.rev]
  · simp
  · intro j _ hj
    have hjb : j.rev ≠ b := fun h ↦ hj (by simpa using congrArg Fin.rev h)
    simp [hjb]
  · intro hb; exact absurd (Finset.mem_univ _) hb

theorem paperBurauMatrix_apply_strand_strand {n : ℕ} (t : R) (i : Fin (n - 1)) :
    paperBurauMatrix t i (BraidGroup.strand i) (BraidGroup.strand i) = 0 := by
  rw [paperBurauMatrix_apply, ← rev_strandSucc_rev i, Fin.rev_rev,
    burauMatrix_apply_strandSucc_strandSucc]

theorem paperBurauMatrix_apply_strand_strandSucc {n : ℕ} (t : R) (i : Fin (n - 1)) :
    paperBurauMatrix t i (BraidGroup.strand i) (BraidGroup.strandSucc i) = 1 := by
  rw [paperBurauMatrix_apply, ← rev_strandSucc_rev i, ← rev_strand_rev i, Fin.rev_rev, Fin.rev_rev,
    burauMatrix_apply_strandSucc_strand]

theorem paperBurauMatrix_apply_strandSucc_strand {n : ℕ} (t : R) (i : Fin (n - 1)) :
    paperBurauMatrix t i (BraidGroup.strandSucc i) (BraidGroup.strand i) = t := by
  rw [paperBurauMatrix_apply, ← rev_strand_rev i, ← rev_strandSucc_rev i, Fin.rev_rev, Fin.rev_rev,
    burauMatrix_apply_strand_strandSucc]

theorem paperBurauMatrix_apply_strandSucc_strandSucc {n : ℕ} (t : R) (i : Fin (n - 1)) :
    paperBurauMatrix t i (BraidGroup.strandSucc i) (BraidGroup.strandSucc i) = 1 - t := by
  rw [paperBurauMatrix_apply, ← rev_strand_rev i, Fin.rev_rev,
    burauMatrix_apply_strand_strand]

theorem paperBurauMatrix_apply_of_ne {n : ℕ} (t : R) (i : Fin (n - 1)) {a : Fin n}
    (h : a ≠ BraidGroup.strand i) (h' : a ≠ BraidGroup.strandSucc i) (b : Fin n) :
    paperBurauMatrix t i a b = if a = b then 1 else 0 := by
  have hr1 : Fin.rev a ≠ BraidGroup.strand (Fin.rev i) := by
    intro heq
    apply h'
    simpa [rev_strand_rev] using congrArg Fin.rev heq
  have hr2 : Fin.rev a ≠ BraidGroup.strandSucc (Fin.rev i) := by
    intro heq
    apply h
    simpa [rev_strandSucc_rev] using congrArg Fin.rev heq
  rw [paperBurauMatrix_apply, burauMatrix_apply_of_ne t (Fin.rev i) hr1 hr2]
  simp [Fin.rev_eq_iff]

/-- The unreduced Burau representation `B : BraidGroup n →* GL (Fin n) R` in the convention of
Section 4 (`B(σ_i) = J * burau(σ_{rev i}) * J`). -/
def paperBurau (n : ℕ) (t : Rˣ) : BraidGroup n →* GL (Fin n) R :=
  BraidGroup.lift
    (fun i ↦ strandRevGL R n * burauGL t (Fin.rev i) * strandRevGL R n)
    (fun {i j} h ↦ by
      have hrev : ((Fin.rev i : Fin (n - 1)) : ℕ) + 2 ≤ (Fin.rev j : Fin (n - 1)) ∨
          ((Fin.rev j : Fin (n - 1)) : ℕ) + 2 ≤ (Fin.rev i : Fin (n - 1)) := by
        simp only [Fin.val_rev]
        have hi := i.isLt
        have hj := j.isLt
        omega
      have hc := burauMatrix_mul_comm (t : R) hrev
      apply Units.ext
      simp only [Units.val_mul, coe_strandRevGL, coe_burauGL]
      calc
        strandRevMatrix R n * burauMatrix (t : R) (Fin.rev i) * strandRevMatrix R n *
            (strandRevMatrix R n * burauMatrix (t : R) (Fin.rev j) * strandRevMatrix R n)
          = strandRevMatrix R n * (burauMatrix (t : R) (Fin.rev i) *
              (strandRevMatrix R n * strandRevMatrix R n) *
              burauMatrix (t : R) (Fin.rev j)) * strandRevMatrix R n := by
            simp only [Matrix.mul_assoc]
        _ = strandRevMatrix R n * (burauMatrix (t : R) (Fin.rev j) *
              (strandRevMatrix R n * strandRevMatrix R n) *
              burauMatrix (t : R) (Fin.rev i)) * strandRevMatrix R n := by
            simp only [strandRevMatrix_mul_self, Matrix.mul_one, hc]
        _ = strandRevMatrix R n * burauMatrix (t : R) (Fin.rev j) * strandRevMatrix R n *
            (strandRevMatrix R n * burauMatrix (t : R) (Fin.rev i) * strandRevMatrix R n) := by
            simp only [Matrix.mul_assoc])
    (fun {i j} h ↦ by
      have hrev : ((Fin.rev i : Fin (n - 1)) : ℕ) + 1 = (Fin.rev j : Fin (n - 1)) ∨
          ((Fin.rev j : Fin (n - 1)) : ℕ) + 1 = (Fin.rev i : Fin (n - 1)) := by
        simp only [Fin.val_rev]
        have hi := i.isLt
        have hj := j.isLt
        omega
      have hb := burauMatrix_braid (t : R) hrev
      apply Units.ext
      simp only [Units.val_mul, coe_strandRevGL, coe_burauGL]
      calc
        strandRevMatrix R n * burauMatrix (t : R) (Fin.rev i) * strandRevMatrix R n *
            (strandRevMatrix R n * burauMatrix (t : R) (Fin.rev j) * strandRevMatrix R n) *
            (strandRevMatrix R n * burauMatrix (t : R) (Fin.rev i) * strandRevMatrix R n)
          = strandRevMatrix R n * (burauMatrix (t : R) (Fin.rev i) *
              (strandRevMatrix R n * strandRevMatrix R n) *
              burauMatrix (t : R) (Fin.rev j) *
              (strandRevMatrix R n * strandRevMatrix R n) *
              burauMatrix (t : R) (Fin.rev i)) * strandRevMatrix R n := by
            simp only [Matrix.mul_assoc]
        _ = strandRevMatrix R n * (burauMatrix (t : R) (Fin.rev j) *
              (strandRevMatrix R n * strandRevMatrix R n) *
              burauMatrix (t : R) (Fin.rev i) *
              (strandRevMatrix R n * strandRevMatrix R n) *
              burauMatrix (t : R) (Fin.rev j)) * strandRevMatrix R n := by
            simp only [strandRevMatrix_mul_self, Matrix.mul_one, hb]
        _ = strandRevMatrix R n * burauMatrix (t : R) (Fin.rev j) * strandRevMatrix R n *
            (strandRevMatrix R n * burauMatrix (t : R) (Fin.rev i) * strandRevMatrix R n) *
            (strandRevMatrix R n * burauMatrix (t : R) (Fin.rev j) * strandRevMatrix R n) := by
            simp only [Matrix.mul_assoc])

@[simp]
theorem coe_paperBurau_sigma {n : ℕ} (t : Rˣ) (i : Fin (n - 1)) :
    (paperBurau n t (BraidGroup.sigma i) : Matrix (Fin n) (Fin n) R) =
      paperBurauMatrix (t : R) i := by
  simp [paperBurau, paperBurauMatrix]

/-- Reidemeister II identity `B(σ_i) * B(σ_i⁻¹) = I_n` (Section 4, line 1147). -/
theorem paperBurau_sigma_mul_inv {n : ℕ} (t : Rˣ) (i : Fin (n - 1)) :
    (paperBurau n t (BraidGroup.sigma i) : Matrix (Fin n) (Fin n) R) *
      (paperBurau n t (BraidGroup.sigma i)⁻¹ : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

/-- Explicit `2 × 2` Burau matrix `B(σ_1) = !![0, 1; t, 1 - t]` (Section 4, line 1117). -/
theorem coe_paperBurau_two_sigma (t : Rˣ) :
    (paperBurau 2 t (BraidGroup.sigma 0) : Matrix (Fin 2) (Fin 2) R) =
      !![0, 1; (t : R), 1 - (t : R)] := by
  have h0 : BraidGroup.strand (n := 2) 0 = 0 := by simp [Fin.ext_iff]
  have h1 : BraidGroup.strandSucc (n := 2) 0 = 1 := by simp [Fin.ext_iff]
  ext i j
  rw [coe_paperBurau_sigma]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simpa [h0] using paperBurauMatrix_apply_strand_strand (n := 2) (t : R) (0 : Fin 1)
  · simpa [h0, h1] using paperBurauMatrix_apply_strand_strandSucc (n := 2) (t : R) (0 : Fin 1)
  · simpa [h0, h1] using paperBurauMatrix_apply_strandSucc_strand (n := 2) (t : R) (0 : Fin 1)
  · simpa [h1] using paperBurauMatrix_apply_strandSucc_strandSucc (n := 2) (t : R) (0 : Fin 1)

/-- Explicit `3 × 3` Burau matrix `B(σ_1)` on `3` strands (Section 4, line 1126). -/
theorem coe_paperBurau_three_sigma_zero (t : Rˣ) :
    (paperBurau 3 t (BraidGroup.sigma 0) : Matrix (Fin 3) (Fin 3) R) =
      !![0, 1, 0; (t : R), 1 - (t : R), 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_paperBurau_sigma, paperBurauMatrix_apply, burauMatrix_apply, burauCol_apply,
      burauRow_apply, Fin.ext_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc]

/-- Explicit `3 × 3` Burau matrix `B(σ_2)` on `3` strands (Section 4, line 1126). -/
theorem coe_paperBurau_three_sigma_one (t : Rˣ) :
    (paperBurau 3 t (BraidGroup.sigma 1) : Matrix (Fin 3) (Fin 3) R) =
      !![1, 0, 0; 0, 0, 1; 0, (t : R), 1 - (t : R)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_paperBurau_sigma, paperBurauMatrix_apply, burauMatrix_apply, burauCol_apply,
      burauRow_apply, Fin.ext_iff, BraidGroup.val_strand, BraidGroup.val_strandSucc]

/-- Explicit `3 × 3` inverse Burau matrix `B(σ_2⁻¹)` on `3` strands (Section 4, line 1137). -/
theorem coe_paperBurau_three_sigma_one_inv (t : Rˣ) :
    (paperBurau 3 t (BraidGroup.sigma 1)⁻¹ : Matrix (Fin 3) (Fin 3) R) =
      !![1, 0, 0; 0, 1 - ((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R); 0, 1, 0] := by
  have hinv := paperBurau_sigma_mul_inv (n := 3) t (1 : Fin 2)
  rw [coe_paperBurau_three_sigma_one] at hinv
  have hprod :
      (!![1, 0, 0; 0, 0, 1; 0, (t : R), 1 - (t : R)] : Matrix (Fin 3) (Fin 3) R) *
        !![1, 0, 0; 0, 1 - ((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R); 0, 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, mul_sub, Units.mul_inv]
  calc
    (paperBurau 3 t (BraidGroup.sigma 1)⁻¹ : Matrix (Fin 3) (Fin 3) R)
      = 1 * (paperBurau 3 t (BraidGroup.sigma 1)⁻¹ : Matrix (Fin 3) (Fin 3) R) := by
        rw [Matrix.one_mul]
    _ = !![1, 0, 0; 0, 1 - ((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R); 0, 1, 0] *
          !![1, 0, 0; 0, 0, 1; 0, (t : R), 1 - (t : R)] *
          (paperBurau 3 t (BraidGroup.sigma 1)⁻¹ : Matrix (Fin 3) (Fin 3) R) := by
        rw [mul_eq_one_comm.1 hprod]
    _ = !![1, 0, 0; 0, 1 - ((t⁻¹ : Rˣ) : R), ((t⁻¹ : Rˣ) : R); 0, 1, 0] := by
        rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Top-to-bottom propagation of `(σ₁ σ₂⁻¹)^m` via `paperBurau 3 t` agrees with `abfTwistStep`
(Section 4, lines 1151–1153). -/
theorem paperBurau_three_twist_mulVec (t : Rˣ) (m : ℕ) (v : Fin 3 → R) :
    (paperBurau 3 t (((BraidGroup.sigma 1)⁻¹ * BraidGroup.sigma 0) ^ m) :
        Matrix (Fin 3) (Fin 3) R) *ᵥ v =
      (abfTwistStep (t : R) ((t⁻¹ : Rˣ) : R))^[m] v := by
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ', map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
    rw [map_mul, Units.val_mul, coe_paperBurau_three_sigma_one_inv,
      coe_paperBurau_three_sigma_zero]
    ext i
    fin_cases i <;>
      simp [abfTwistStep_def, abfSigmaZero_def, abfSigmaOneInv_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three];
      ring

/-- Deleting the middle row and middle column (`index 1`) of `B((σ₂⁻¹ σ₁)^m) - I₃` (conjugate to
`B((σ₁ σ₂⁻¹)^m) - I₃`) recovers the `2 × 2` Alexander-Burau-Fox presentation matrix `abfMatrix`
(Section 4, lines 1151–1153). -/
theorem submatrix_paperBurau_three_twist_sub_one (t : Rˣ) (m : ℕ) :
    ((paperBurau 3 t (((BraidGroup.sigma 1)⁻¹ * BraidGroup.sigma 0) ^ m) :
        Matrix (Fin 3) (Fin 3) R) - 1).submatrix ![0, 2] ![0, 2] =
      abfMatrix (t : R) ((t⁻¹ : Rˣ) : R) m := by
  let M : Matrix (Fin 3) (Fin 3) R :=
    (paperBurau 3 t (((BraidGroup.sigma 1)⁻¹ * BraidGroup.sigma 0) ^ m) :
      Matrix (Fin 3) (Fin 3) R)
  have hv0 : M *ᵥ ![1, 0, 0] =
      ![abfPa (t : R) ((t⁻¹ : Rˣ) : R) m + 1,
        -(t : R) * abfPa (t : R) ((t⁻¹ : Rˣ) : R) m -
          ((t⁻¹ : Rˣ) : R) * abfQa (t : R) ((t⁻¹ : Rˣ) : R) m,
        abfQa (t : R) ((t⁻¹ : Rˣ) : R) m] := by
    dsimp only [M]
    rw [paperBurau_three_twist_mulVec, abfTwistStep_iterate_zero_mid]
    ext i
    fin_cases i <;> simp [abfPa_def, abfQa_def]
  have hv2 : M *ᵥ ![0, 0, 1] =
      ![abfPc (t : R) ((t⁻¹ : Rˣ) : R) m,
        -(t : R) * abfPc (t : R) ((t⁻¹ : Rˣ) : R) m -
          ((t⁻¹ : Rˣ) : R) * abfQc (t : R) ((t⁻¹ : Rˣ) : R) m,
        abfQc (t : R) ((t⁻¹ : Rˣ) : R) m + 1] := by
    dsimp only [M]
    rw [paperBurau_three_twist_mulVec, abfTwistStep_iterate_zero_mid]
    ext i
    fin_cases i <;> simp [abfPc_def, abfQc_def]
  have h00 : M 0 0 = abfPa (t : R) ((t⁻¹ : Rˣ) : R) m + 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv0 0
  have h02 : M 0 2 = abfPc (t : R) ((t⁻¹ : Rˣ) : R) m := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv2 0
  have h20 : M 2 0 = abfQa (t : R) ((t⁻¹ : Rˣ) : R) m := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv0 2
  have h22 : M 2 2 = abfQc (t : R) ((t⁻¹ : Rˣ) : R) m + 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv2 2
  change (M - 1).submatrix ![0, 2] ![0, 2] = abfMatrix (t : R) ((t⁻¹ : Rˣ) : R) m
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, abfMatrix_def, h00, h02, h20, h22]

end BurauSection

end Papers.arxiv_2310_19979
