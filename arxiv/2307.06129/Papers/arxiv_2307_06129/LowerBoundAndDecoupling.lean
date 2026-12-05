module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Yumeng Zhang, Bruno Clerckx,
   "Channel Estimation for Beyond Diagonal Reconfigurable Intelligent Surfaces with
   Group-Connected Architectures", arXiv:2307.06129 (v1), https://arxiv.org/abs/2307.06129v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06129.SystemModel
public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import PaperLib.Analysis.Matrix.InverseTraceDet
import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

/-!
# MSE Lower Bound and Kronecker Decoupling for BD-RIS Training Design

Formalization of Section III-B (`V5.tex:215-292`, equations `(6)–(12)`, Lemma 1, and Lemma 2)
of `arXiv:2307.06129v1` under standard Lean axioms (`sorry`-free).

## Main declarations

- `posDef_mul_conjTranspose_of_rank`, `re_diag_pos_of_posDef`,
  `sum_inv_re_diag_le_re_trace_inv`, `card_sq_div_sum_le_sum_inv`: positive-definiteness of
  `\widehat{\mathbf{\Phi}}\widehat{\mathbf{\Phi}}^H` under full row rank, inverse-diagonal Schur
  bound `(7)`, and harmonic-arithmetic mean inequality `(8)`.
- `trace_mul_conjTranspose_of_isGroupUnitaryCols`, `re_trace_inv_mul_conjTranspose_ge`,
  `lemma_one_trace_inv_lower_bound`, `mul_conjTranspose_eq_smul_one_iff_conjTranspose_mul`,
  `lemma_one_equality_achieved`: Lemma 1 lower bound `tr((\widehat{\Phi}\widehat{\Phi}^H)⁻¹) ≥
  \bar{M}` and equality characterization `\widehat{\Phi}\widehat{\Phi}^H =
  \widehat{\Phi}^H\widehat{\Phi} = M I`.
- `IsOptimalTrainingMatrix`, `IsGroupFactor`, `isGroupFactor_iff_isHadamard`, `IsInnerPattern`,
  `kroneckerTrainingDesign`, `lemma_two_kronecker_decoupling`: feasibility problems `(9)`, `(11)`,
  `(12)`, equivalence of `(11)` with `Matrix.IsHadamard`, and Lemma 2 Kronecker decoupling
  `\widehat{\mathbf{\Phi}} = \mathbf{X} \otimes \bar{\mathbf{\Phi}}`.

## Source correspondence

- `V5.tex`, Section III-B (`V5.tex:215-292`), equations `(6)–(12)`,
  Lemma 1, and Lemma 2.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_06129

open scoped Matrix ComplexOrder InnerProductSpace

/-! ### Positive-Definite Inverse-Diagonal and Harmonic–Arithmetic Mean Bounds -/

section PosDefBounds

/-- Under full row rank `G * Mbar^2`, the Gram matrix `Φhat * Φhatᴴ` is positive definite. -/
theorem posDef_mul_conjTranspose_of_rank {G Mbar T : ℕ}
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    (Φhat * Φhatᴴ).PosDef := by
  rw [(Matrix.posSemidef_self_mul_conjTranspose Φhat).posDef_iff_isUnit,
    Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card, Fintype.card_fin]
  exact hrank

/-- Every diagonal entry of a Hermitian complex matrix has zero imaginary part. -/
theorem im_diag_eq_zero_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (i : Fin n) :
    (A i i).im = 0 := by
  have h : star (A i i) = A i i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq i) i
  have him : -(A i i).im = (A i i).im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im h
  linarith

/-- The trace of a Hermitian complex matrix has zero imaginary part. -/
theorem im_trace_eq_zero_of_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    (A.trace).im = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  exact Finset.sum_eq_zero fun i _ ↦ im_diag_eq_zero_of_isHermitian hA i

/-- The inverse trace of a positive-definite complex matrix has zero imaginary part. -/
theorem im_trace_inv_eq_zero_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) :
    (A⁻¹.trace).im = 0 :=
  im_trace_eq_zero_of_isHermitian hA.inv.isHermitian

/-- Every diagonal entry of a positive-definite complex matrix has strictly positive real part. -/
theorem re_diag_pos_of_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (i : Fin n) :
    0 < (A i i).re :=
  (Complex.lt_def.mp hA.diag_pos).1

/-- For a positive-definite complex matrix `A`, the sum of reciprocals of the real parts of its
diagonal entries is at most `Re(tr(A⁻¹))`. -/
theorem sum_inv_re_diag_le_re_trace_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) :
    ∑ i : Fin n, ((A i i).re)⁻¹ ≤ (A⁻¹.trace).re := by
  let e := EuclideanSpace.basisFun (Fin n) ℂ
  have hschur := hA.sum_inv_re_inner_le_invTrace e
  rw [Matrix.invTrace_def] at hschur
  refine le_of_eq_of_le ?_ hschur
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hinner : ⟪A.toEuclideanLin (e i), e i⟫_ℂ = star (A i i) := by
    have he_i : e i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply (Fin n) ℂ i
    rw [PiLp.inner_apply]
    simp [he_i, Matrix.toLpLin_apply, RCLike.inner_apply]
  rw [hinner, Complex.star_def, Complex.conj_re]

/-- Harmonic–arithmetic mean inequality: for strictly positive real entries `x : Fin n → ℝ` with
`n ≥ 1`, `n ^ 2 / ∑ i, x i ≤ ∑ i, (x i)⁻¹`. -/
theorem card_sq_div_sum_le_sum_inv {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i) :
    (n : ℝ) ^ 2 / (∑ i : Fin n, x i) ≤ ∑ i : Fin n, (x i)⁻¹ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun i ↦ Real.sqrt (x i)) (fun i ↦ (Real.sqrt (x i))⁻¹)
  have hlhs : (∑ i : Fin n, Real.sqrt (x i) * (Real.sqrt (x i))⁻¹) ^ 2 = (n : ℝ) ^ 2 := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Real.sqrt (x i) * (Real.sqrt (x i))⁻¹ = 1 := fun i _ ↦
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hx i))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hsq1 : ∑ i : Fin n, (Real.sqrt (x i)) ^ 2 = ∑ i : Fin n, x i :=
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hx i).le
  have hsq2 : ∑ i : Fin n, ((Real.sqrt (x i))⁻¹) ^ 2 = ∑ i : Fin n, (x i)⁻¹ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, Real.sq_sqrt (hx i).le]
  rw [hlhs, hsq1, hsq2] at hcs
  have hsum_pos : 0 < ∑ i : Fin n, x i :=
    Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  exact (div_le_iff₀' hsum_pos).mpr hcs

end PosDefBounds

/-! ### Lemma 1: Trace-Inverse Lower Bound and Equality Characterization -/

section LemmaOne

/-- Under groupwise unitarity, `tr(Φhat * Φhatᴴ) = T * (G * Mbar)`. -/
theorem trace_mul_conjTranspose_of_isGroupUnitaryCols {G Mbar T : ℕ}
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hU : IsGroupUnitaryCols Φhat) :
    (Φhat * Φhatᴴ).trace = ((T * (G * Mbar) : ℕ) : ℂ) := by
  rw [Matrix.trace_mul_comm, Matrix.trace]
  have hdiag : ∀ t : Fin T, Matrix.diag (Φhatᴴ * Φhat) t = ((G * Mbar : ℕ) : ℂ) := fun t ↦
    conjTranspose_mul_col_diag_of_isGroupUnitaryCols hU t
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]

/-- Real-part form of `trace_mul_conjTranspose_of_isGroupUnitaryCols`. -/
theorem re_trace_mul_conjTranspose_of_isGroupUnitaryCols {G Mbar T : ℕ}
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hU : IsGroupUnitaryCols Φhat) :
    ((Φhat * Φhatᴴ).trace).re = (T : ℝ) * ((G * Mbar : ℕ) : ℝ) := by
  rw [trace_mul_conjTranspose_of_isGroupUnitaryCols hU, Complex.natCast_re, Nat.cast_mul]

/-- Rectangular MSE trace-inverse lower bound: for any `T ≥ 1`, groupwise unitarity and full row
rank `G * Mbar^2` yield `(G * Mbar^3) / T ≤ Re(tr((Φhat * Φhatᴴ)⁻¹))`. -/
theorem re_trace_inv_mul_conjTranspose_ge {G Mbar T : ℕ} [NeZero G] [NeZero Mbar] [NeZero T]
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin T) ℂ}
    (hU : IsGroupUnitaryCols Φhat) (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    ((G * Mbar ^ 3 : ℕ) : ℝ) / (T : ℝ) ≤ (((Φhat * Φhatᴴ)⁻¹).trace).re := by
  have hne_n : NeZero (G * (Mbar * Mbar)) :=
    ⟨Nat.mul_ne_zero (NeZero.ne G) (Nat.mul_ne_zero (NeZero.ne Mbar) (NeZero.ne Mbar))⟩
  have hpd : (Φhat * Φhatᴴ).PosDef := posDef_mul_conjTranspose_of_rank hrank
  have hdiag_pos : ∀ i : Fin (G * (Mbar * Mbar)), 0 < ((Φhat * Φhatᴴ) i i).re :=
    re_diag_pos_of_posDef hpd
  have hschur : ∑ i : Fin (G * (Mbar * Mbar)), (((Φhat * Φhatᴴ) i i).re)⁻¹ ≤
      (((Φhat * Φhatᴴ)⁻¹).trace).re := sum_inv_re_diag_le_re_trace_inv hpd
  have hamhm := card_sq_div_sum_le_sum_inv hdiag_pos
  have hsum_re : ∑ i : Fin (G * (Mbar * Mbar)), ((Φhat * Φhatᴴ) i i).re =
      (T : ℝ) * ((G * Mbar : ℕ) : ℝ) := by
    rw [← Complex.re_sum]
    exact re_trace_mul_conjTranspose_of_isGroupUnitaryCols hU
  rw [hsum_re] at hamhm
  have hG0 : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne G)
  have hM0 : (Mbar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mbar)
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have heq : ((G * (Mbar * Mbar) : ℕ) : ℝ) ^ 2 / ((T : ℝ) * ((G * Mbar : ℕ) : ℝ)) =
      ((G * Mbar ^ 3 : ℕ) : ℝ) / (T : ℝ) := by
    push_cast
    field_simp [hG0, hM0, hT0]
  exact heq ▸ hamhm.trans hschur

/-- Square trace-inverse lower bound (Lemma 1): for `T = G * Mbar^2` under groupwise unitarity
and full rank, `Mbar ≤ Re(tr((Φhat * Φhatᴴ)⁻¹))`. -/
theorem lemma_one_trace_inv_lower_bound {G Mbar : ℕ} [NeZero G] [NeZero Mbar]
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ}
    (hU : IsGroupUnitaryCols Φhat) (hrank : Φhat.rank = G * (Mbar * Mbar)) :
    (Mbar : ℝ) ≤ (((Φhat * Φhatᴴ)⁻¹).trace).re := by
  have hne_n : NeZero (G * (Mbar * Mbar)) :=
    ⟨Nat.mul_ne_zero (NeZero.ne G) (Nat.mul_ne_zero (NeZero.ne Mbar) (NeZero.ne Mbar))⟩
  have hge := re_trace_inv_mul_conjTranspose_ge hU hrank
  have hG0 : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne G)
  have hM0 : (Mbar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mbar)
  have heq : ((G * Mbar ^ 3 : ℕ) : ℝ) / ((G * (Mbar * Mbar) : ℕ) : ℝ) = (Mbar : ℝ) := by
    push_cast
    field_simp [hG0, hM0]
  exact heq ▸ hge

/-- For a square complex matrix `A` and nonzero scalar `c : ℂ`, `A * Aᴴ = c • 1` if and only if
`Aᴴ * A = c • 1`. -/
theorem mul_conjTranspose_eq_smul_one_iff_conjTranspose_mul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} {c : ℂ} (hc : c ≠ 0) :
    A * Aᴴ = c • 1 ↔ Aᴴ * A = c • 1 := by
  have fwd : ∀ B : Matrix (Fin n) (Fin n) ℂ, B * Bᴴ = c • 1 → Bᴴ * B = c • 1 := fun B hB ↦ by
    have hmul : B * (c⁻¹ • Bᴴ) = 1 := by
      rw [Matrix.mul_smul, hB, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hdet : IsUnit B.det :=
      isUnit_iff_exists_inv.mpr ⟨(c⁻¹ • Bᴴ).det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
    have hcomm : (c⁻¹ • Bᴴ) * B = 1 := by
      rw [← Matrix.inv_eq_right_inv hmul, Matrix.nonsing_inv_mul B hdet]
    rw [Matrix.smul_mul] at hcomm
    have hmul2 := congrArg (c • ·) hcomm
    simpa only [smul_smul, mul_inv_cancel₀ hc, one_smul] using hmul2
  refine ⟨fwd A, fun h ↦ ?_⟩
  simpa only [Matrix.conjTranspose_conjTranspose] using fwd Aᴴ (by simpa using h)

/-- Equality characterization for Lemma 1: if `Φhat * Φhatᴴ = (G * Mbar) • 1` with `G, Mbar ≥ 1`,
then `Φhat` has full rank `G * Mbar^2`, satisfies `Φhatᴴ * Φhat = (G * Mbar) • 1`, and attains
`Re(tr((Φhat * Φhatᴴ)⁻¹)) = Mbar`. -/
theorem lemma_one_equality_achieved {G Mbar : ℕ} [NeZero G] [NeZero Mbar]
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ}
    (h : Φhat * Φhatᴴ = ((G * Mbar : ℕ) : ℂ) • 1) :
    Φhat.rank = G * (Mbar * Mbar) ∧
      Φhatᴴ * Φhat = ((G * Mbar : ℕ) : ℂ) • 1 ∧
      (((Φhat * Φhatᴴ)⁻¹).trace).re = (Mbar : ℝ) := by
  let c : ℂ := ((G * Mbar : ℕ) : ℂ)
  have hc : c ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (NeZero.ne G) (NeZero.ne Mbar))
  have hunit_smul : IsUnit (c • (1 : Matrix (Fin (G * (Mbar * Mbar)))
      (Fin (G * (Mbar * Mbar))) ℂ)) := by
    refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;>
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one] <;>
      simp [hc]
  have hrank : Φhat.rank = G * (Mbar * Mbar) := by
    have hunit : IsUnit (Φhat * Φhatᴴ) := h ▸ hunit_smul
    rwa [Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card, Fintype.card_fin] at hunit
  have hconj : Φhatᴴ * Φhat = c • 1 :=
    (mul_conjTranspose_eq_smul_one_iff_conjTranspose_mul hc).mp h
  have hinv : (c • (1 : Matrix (Fin (G * (Mbar * Mbar)))
      (Fin (G * (Mbar * Mbar))) ℂ))⁻¹ = c⁻¹ • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, mul_inv_cancel₀ hc, one_smul]
  have htrace : (((Φhat * Φhatᴴ)⁻¹).trace).re = (Mbar : ℝ) := by
    rw [h, hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
    have hG0 : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne G)
    have hM0 : (Mbar : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Mbar)
    have hre_inv : c⁻¹.re = ((G : ℝ) * (Mbar : ℝ))⁻¹ := by
      dsimp only [c]
      rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hre_inv]
    push_cast
    field_simp [hG0, hM0]
  exact ⟨hrank, hconj, htrace⟩

end LemmaOne

/-! ### Feasibility Problems and Lemma 2 (Kronecker Decoupling) -/

section KroneckerDecoupling

/-- Feasibility predicate `(9)` for an MSE-optimal square training matrix:
`Φhat * Φhatᴴ = (G * Mbar) • 1` together with groupwise unitarity `IsGroupUnitaryCols Φhat`. -/
def IsOptimalTrainingMatrix {G Mbar : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ) : Prop :=
  Φhat * Φhatᴴ = ((G * Mbar : ℕ) : ℂ) • 1 ∧ IsGroupUnitaryCols Φhat

@[simp]
theorem isOptimalTrainingMatrix_iff {G Mbar : ℕ}
    (Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ) :
    IsOptimalTrainingMatrix Φhat ↔
      Φhat * Φhatᴴ = ((G * Mbar : ℕ) : ℂ) • 1 ∧ IsGroupUnitaryCols Φhat := by
  rfl

/-- Feasibility predicate `(11)` for the inter-group training factor `X : Matrix (Fin G) (Fin G) ℂ`:
`X * Xᴴ = G • 1` and every entry has unit modulus `‖X g g'‖ = 1`. -/
def IsGroupFactor {G : ℕ} (X : Matrix (Fin G) (Fin G) ℂ) : Prop :=
  X * Xᴴ = (G : ℂ) • 1 ∧ ∀ g g' : Fin G, ‖X g g'‖ = 1

@[simp]
theorem isGroupFactor_iff {G : ℕ} (X : Matrix (Fin G) (Fin G) ℂ) :
    IsGroupFactor X ↔ X * Xᴴ = (G : ℂ) • 1 ∧ ∀ g g' : Fin G, ‖X g g'‖ = 1 := by
  rfl

private lemma mem_unitary_complex_iff_norm_eq_one (z : ℂ) : z ∈ unitary ℂ ↔ ‖z‖ = 1 := by
  rw [Unitary.mem_iff]
  refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · have hnorm : ‖z‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re h.2
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg z]
  · have hmul : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
        Complex.ofReal_one]
    exact ⟨by rwa [mul_comm], hmul⟩

/-- For `G ≥ 1`, feasibility condition `(11)` on `X : Matrix (Fin G) (Fin G) ℂ` is equivalent to
`X` being a complex Hadamard matrix (`Matrix.IsHadamard`). -/
theorem isGroupFactor_iff_isHadamard {G : ℕ} [NeZero G] (X : Matrix (Fin G) (Fin G) ℂ) :
    IsGroupFactor X ↔ X.IsHadamard := by
  have hcard : IsRegular (Fintype.card (Fin G) : ℂ) := by
    rw [Fintype.card_fin]
    exact isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne G))
  rw [isGroupFactor_iff, Matrix.isHadamard_iff_mul_conjTranspose hcard, and_comm]
  simp only [Fintype.card_fin, mem_unitary_complex_iff_norm_eq_one]

/-- Feasibility predicate `(12)` for the intra-group pattern
`barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ`: `barPhi * barPhiᴴ = Mbar • 1` and
each reshaped column `unvecFin (fun p ↦ barPhi p m)` is unitary. -/
def IsInnerPattern {Mbar : ℕ} (barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ) :
    Prop :=
  barPhi * barPhiᴴ = (Mbar : ℂ) • 1 ∧
    ∀ m : Fin (Mbar * Mbar),
      (unvecFin fun p ↦ barPhi p m)ᴴ * unvecFin (fun p ↦ barPhi p m) = 1

@[simp]
theorem isInnerPattern_iff {Mbar : ℕ}
    (barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ) :
    IsInnerPattern barPhi ↔
      barPhi * barPhiᴴ = (Mbar : ℂ) • 1 ∧
        ∀ m : Fin (Mbar * Mbar),
          (unvecFin fun p ↦ barPhi p m)ᴴ * unvecFin (fun p ↦ barPhi p m) = 1 := by
  rfl

/-- Kronecker-decoupled training design `Matrix.kroneckerReindex X barPhi` of size
`(G * Mbar^2) × (G * Mbar^2)`. -/
def kroneckerTrainingDesign {G Mbar : ℕ} (X : Matrix (Fin G) (Fin G) ℂ)
    (barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ) :
    Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ :=
  PaperLib.Matrix.kroneckerReindex X barPhi

/-- Definitional expansion of `kroneckerTrainingDesign`. -/
theorem kroneckerTrainingDesign_def {G Mbar : ℕ} (X : Matrix (Fin G) (Fin G) ℂ)
    (barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ) :
    kroneckerTrainingDesign X barPhi = PaperLib.Matrix.kroneckerReindex X barPhi := by
  rfl

/-- Entrywise formula for `kroneckerTrainingDesign X barPhi` via `Fin.divNat` and `Fin.modNat`. -/
@[simp]
theorem kroneckerTrainingDesign_apply {G Mbar : ℕ} (X : Matrix (Fin G) (Fin G) ℂ)
    (barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ)
    (i j : Fin (G * (Mbar * Mbar))) :
    kroneckerTrainingDesign X barPhi i j = X i.divNat j.divNat * barPhi i.modNat j.modNat := by
  rw [kroneckerTrainingDesign_def, PaperLib.Matrix.kroneckerReindex_apply]

/-- Evaluation of `kroneckerTrainingDesign X barPhi` at `finProdFinEquiv` block indices. -/
theorem kroneckerTrainingDesign_apply_finProdFinEquiv {G Mbar : ℕ}
    (X : Matrix (Fin G) (Fin G) ℂ)
    (barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ)
    (g₁ g₂ : Fin G) (p₁ p₂ : Fin (Mbar * Mbar)) :
    kroneckerTrainingDesign X barPhi
        (finProdFinEquiv (g₁, p₁)) (finProdFinEquiv (g₂, p₂)) =
      X g₁ g₂ * barPhi p₁ p₂ := by
  rw [kroneckerTrainingDesign_def, PaperLib.Matrix.kroneckerReindex_apply_finProdFinEquiv]

private lemma kroneckerReindex_conjTranspose {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    (PaperLib.Matrix.kroneckerReindex A B)ᴴ = PaperLib.Matrix.kroneckerReindex Aᴴ Bᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, PaperLib.Matrix.kroneckerReindex_apply, star_mul']

/-- Extracting the `(t, g)` block from `kroneckerTrainingDesign X barPhi` scales the `t.modNat`-th
reshaped column of `barPhi` by `X g t.divNat`. -/
@[simp]
theorem extractTimeGroupBlock_kroneckerTrainingDesign {G Mbar : ℕ}
    (X : Matrix (Fin G) (Fin G) ℂ)
    (barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ)
    (t : Fin (G * (Mbar * Mbar))) (g : Fin G) :
    extractTimeGroupBlock (kroneckerTrainingDesign X barPhi) t g =
      X g t.divNat • unvecFin fun p ↦ barPhi p t.modNat := by
  ext i j
  rw [extractTimeGroupBlock_apply, Matrix.smul_apply, unvecFin_apply, smul_eq_mul]
  have ht : finProdFinEquiv (t.divNat, t.modNat) = t := finProdFinEquiv.apply_symm_apply t
  conv_lhs => rw [← ht, kroneckerTrainingDesign_apply_finProdFinEquiv]

/-- Block-coordinate form of `extractTimeGroupBlock_kroneckerTrainingDesign` at
`t = finProdFinEquiv (g', m)`. -/
theorem extractTimeGroupBlock_kroneckerTrainingDesign_finProdFinEquiv {G Mbar : ℕ}
    (X : Matrix (Fin G) (Fin G) ℂ)
    (barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ)
    (g g' : Fin G) (m : Fin (Mbar * Mbar)) :
    extractTimeGroupBlock (kroneckerTrainingDesign X barPhi) (finProdFinEquiv (g', m)) g =
      X g g' • unvecFin fun p ↦ barPhi p m := by
  ext i j
  rw [extractTimeGroupBlock_apply, Matrix.smul_apply, unvecFin_apply, smul_eq_mul,
    kroneckerTrainingDesign_apply_finProdFinEquiv]

/-- **Lemma 2** (Kronecker decoupling): if `X` satisfies `(11)` (`IsGroupFactor`) and `barPhi`
satisfies `(12)` (`IsInnerPattern`), then `kroneckerTrainingDesign X barPhi` satisfies `(9)`
(`IsOptimalTrainingMatrix`). -/
theorem lemma_two_kronecker_decoupling {G Mbar : ℕ}
    {X : Matrix (Fin G) (Fin G) ℂ}
    {barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ}
    (hX : IsGroupFactor X) (hPhi : IsInnerPattern barPhi) :
    IsOptimalTrainingMatrix (kroneckerTrainingDesign X barPhi) := by
  rw [isOptimalTrainingMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [kroneckerTrainingDesign_def, kroneckerReindex_conjTranspose,
      ← PaperLib.Matrix.kroneckerReindex_mul, hX.1, hPhi.1,
      PaperLib.Matrix.smul_kroneckerReindex, PaperLib.Matrix.kroneckerReindex_smul,
      PaperLib.Matrix.kroneckerReindex_one_one, smul_smul, ← Nat.cast_mul]
  · rw [isGroupUnitaryCols_iff]
    intro t g
    rw [extractTimeGroupBlock_kroneckerTrainingDesign, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hX.2 g t.divNat, one_pow, Complex.ofReal_one, one_smul,
      hPhi.2 t.modNat]

/-- Every optimal training matrix solving `(9)` with `G, Mbar ≥ 1` has full rank `G * Mbar^2`. -/
theorem isOptimalTrainingMatrix_rank {G Mbar : ℕ} [NeZero G] [NeZero Mbar]
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ}
    (hΦ : IsOptimalTrainingMatrix Φhat) :
    Φhat.rank = G * (Mbar * Mbar) :=
  (lemma_one_equality_achieved hΦ.1).1

/-- Every optimal training matrix solving `(9)` with `G, Mbar ≥ 1` satisfies
`Φhatᴴ * Φhat = (G * Mbar) • 1`. -/
theorem isOptimalTrainingMatrix_conjTranspose_mul {G Mbar : ℕ} [NeZero G] [NeZero Mbar]
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ}
    (hΦ : IsOptimalTrainingMatrix Φhat) :
    Φhatᴴ * Φhat = ((G * Mbar : ℕ) : ℂ) • 1 :=
  (lemma_one_equality_achieved hΦ.1).2.1

/-- Every optimal training matrix solving `(9)` with `G, Mbar ≥ 1` attains the Lemma 1 lower bound
`Re(tr((Φhat * Φhatᴴ)⁻¹)) = Mbar`. -/
theorem isOptimalTrainingMatrix_attains_lower_bound {G Mbar : ℕ} [NeZero G] [NeZero Mbar]
    {Φhat : Matrix (Fin (G * (Mbar * Mbar))) (Fin (G * (Mbar * Mbar))) ℂ}
    (hΦ : IsOptimalTrainingMatrix Φhat) :
    (((Φhat * Φhatᴴ)⁻¹).trace).re = (Mbar : ℝ) :=
  (lemma_one_equality_achieved hΦ.1).2.2

/-- Every Kronecker-decoupled training matrix built from a group factor `X` and inner pattern
`barPhi` (with `G, Mbar ≥ 1`) attains the Lemma 1 trace-inverse lower bound `Mbar`. -/
theorem kroneckerTrainingDesign_attains_lower_bound {G Mbar : ℕ} [NeZero G] [NeZero Mbar]
    {X : Matrix (Fin G) (Fin G) ℂ}
    {barPhi : Matrix (Fin (Mbar * Mbar)) (Fin (Mbar * Mbar)) ℂ}
    (hX : IsGroupFactor X) (hPhi : IsInnerPattern barPhi) :
    ((((kroneckerTrainingDesign X barPhi) * (kroneckerTrainingDesign X barPhi)ᴴ)⁻¹).trace).re =
      (Mbar : ℝ) :=
  isOptimalTrainingMatrix_attains_lower_bound (lemma_two_kronecker_decoupling hX hPhi)

end KroneckerDecoupling

end Papers.arxiv_2307_06129
