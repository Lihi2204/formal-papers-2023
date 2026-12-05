module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Block

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.HermitianSemidefinite
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Trace and Hermitian Dilation Bounds for Contractions

This module proves the unitary trace inequality and strict Hermitian block dilation theorem used
to realize level-$n$ elements of $\mathcal{C}(D)^{\mathrm{lrg}}$ as projections of the Pauli
free spectrahedron (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».exists_hermitian_dilation_of_strict`.

## Source correspondence

- `OSaNRfinal.tex:253-263`: strict contraction dilation lemma used in the proof of the Pauli
  spectrahedral-shadow characterization of $\mathcal{C}(D)^{\mathrm{lrg}}$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

private lemma conjTranspose_mul_mul_diag {n : ℕ}
    (W A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    (Wᴴ * A * W) j j = star (fun k ↦ W k j) ⬝ᵥ (A *ᵥ fun k ↦ W k j) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, Pi.star_apply, mul_assoc]
  rw [Finset.sum_comm]

private lemma unitary_trace_bound {n : ℕ} {D T' : Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℝ} (hD : D = Matrix.diagonal (fun i ↦ (lam i : ℂ)))
    (hlam : ∀ i, 0 ≤ lam i) (hsum_pos : 0 < ∑ i : Fin n, lam i)
    (hT' : ∀ u : Fin n → ℂ, u ≠ 0 → ‖star u ⬝ᵥ (T' *ᵥ u)‖ < (star u ⬝ᵥ u).re)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    let R := Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ))
    |((Uᴴ * (R * T' * R)).trace).re| < ∑ i : Fin n, lam i := by
  classical
  intro R
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have : IsStarNormal Uᴴ :=
    ⟨by
      change (Uᴴ)ᴴ * Uᴴ = Uᴴ * (Uᴴ)ᴴ
      have h1 : U * Uᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
      have h2 : Uᴴ * U = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
      rw [Matrix.conjTranspose_conjTranspose, h1, h2]⟩
  obtain ⟨W, hW, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal Uᴴ
  have hWW : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hW)
  have hW_ct_W : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hW)
  have hd_norm (j : Fin n) : ‖d j‖ = 1 := by
    have hdiag_u : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
      have h1 : Wᴴ * Uᴴ * W = Matrix.diagonal d := by
        simpa [Matrix.star_eq_conjTranspose] using hd
      rw [← h1]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hUU : U * Uᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
      calc Wᴴ * (U * (W * (Wᴴ * (Uᴴ * W))))
          = Wᴴ * (U * ((W * Wᴴ) * (Uᴴ * W))) := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * ((U * Uᴴ) * W) := by rw [hWW, Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hUU, Matrix.one_mul, hW_ct_W]
    have hjj := congrFun (congrFun hdiag_u j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply_eq] at hjj
    rw [Finset.sum_eq_single j] at hjj
    · simp only [↓reduceIte, RCLike.star_def] at hjj
      have hns : ((‖d j‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        exact hjj
      have hsq1 : ‖d j‖ ^ 2 = 1 := Complex.ofReal_injective hns
      nlinarith [norm_nonneg (d j)]
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  let M := R * T' * R
  have htr_eq : (Uᴴ * M).trace = ∑ j : Fin n, d j * (Wᴴ * M * W) j j := by
    have hU_eq : Uᴴ = W * Matrix.diagonal d * Wᴴ := by
      have h1 : Wᴴ * Uᴴ * W = Matrix.diagonal d := by
        simpa [Matrix.star_eq_conjTranspose] using hd
      calc Uᴴ = (W * Wᴴ) * Uᴴ * (W * Wᴴ) := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
        _ = W * (Wᴴ * Uᴴ * W) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = W * Matrix.diagonal d * Wᴴ := by rw [h1]
    calc (Uᴴ * M).trace = ((W * Matrix.diagonal d * Wᴴ) * M).trace := by rw [hU_eq]
      _ = (Matrix.diagonal d * (Wᴴ * M * W)).trace := by
          rw [Matrix.mul_assoc W (Matrix.diagonal d) Wᴴ, Matrix.mul_assoc W,
            Matrix.trace_mul_comm W]
          simp only [Matrix.mul_assoc]
      _ = ∑ j : Fin n, d j * (Wᴴ * M * W) j j := by
          simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  let u : Fin n → Fin n → ℂ := fun j ↦ R *ᵥ (fun k ↦ W k j)
  have hR_herm : Rᴴ = R := by
    ext p q; by_cases hpq : p = q <;> simp [R, hpq, Ne.symm]
  have hWM_diag (j : Fin n) : (Wᴴ * M * W) j j = star (u j) ⬝ᵥ (T' *ᵥ u j) := by
    let w : Fin n → ℂ := fun k ↦ W k j
    calc (Wᴴ * M * W) j j
        = star w ⬝ᵥ ((R * T' * R) *ᵥ w) := conjTranspose_mul_mul_diag W (R * T' * R) j
      _ = star w ⬝ᵥ (R *ᵥ (T' *ᵥ (R *ᵥ w))) := by
          simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = (star w ᵥ* R) ⬝ᵥ (T' *ᵥ (R *ᵥ w)) := by rw [Matrix.dotProduct_mulVec]
      _ = star (R *ᵥ w) ⬝ᵥ (T' *ᵥ (R *ᵥ w)) := by rw [Matrix.star_mulVec, hR_herm]
  have hu_norm_sum : ∑ j : Fin n, (star (u j) ⬝ᵥ u j).re = ∑ i : Fin n, lam i := by
    have hRR : Rᴴ * R = D := by
      rw [hD]; ext p q
      by_cases hpq : p = q
      · subst hpq
        simp [R, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam p)]
      · simp [R, hpq]
    have huj (j : Fin n) : (star (u j) ⬝ᵥ u j).re = ((Wᴴ * D * W) j j).re := by
      have hWcol : star (u j) ⬝ᵥ u j = (Wᴴ * D * W) j j := by
        let w : Fin n → ℂ := fun k ↦ W k j
        calc star (R *ᵥ w) ⬝ᵥ (R *ᵥ w)
            = (star w ᵥ* Rᴴ) ⬝ᵥ (R *ᵥ w) := by rw [Matrix.star_mulVec]
          _ = star w ⬝ᵥ (Rᴴ *ᵥ (R *ᵥ w)) := by rw [← Matrix.dotProduct_mulVec]
          _ = star w ⬝ᵥ (D *ᵥ w) := by rw [Matrix.mulVec_mulVec, hRR]
          _ = (Wᴴ * D * W) j j := (conjTranspose_mul_mul_diag W D j).symm
      rw [hWcol]
    have hsum1 : ∑ j : Fin n, ((Wᴴ * D * W) j j).re = ((Wᴴ * D * W).trace).re := by
      simp [Matrix.trace, Matrix.diag]
    have htrD : (Wᴴ * D * W).trace = D.trace := by
      rw [Matrix.mul_assoc Wᴴ D W, Matrix.trace_mul_comm Wᴴ, Matrix.mul_assoc D W Wᴴ, hWW,
        Matrix.mul_one]
    simp_rw [huj]
    rw [hsum1, htrD, hD]
    simp [Matrix.trace, Matrix.diag]
  have hterm_le (j : Fin n) : ‖d j * (Wᴴ * M * W) j j‖ ≤ (star (u j) ⬝ᵥ u j).re := by
    rw [norm_mul, hd_norm j, one_mul, hWM_diag j]
    by_cases huj : u j = 0
    · simp [huj]
    · exact (hT' (u j) huj).le
  have hexists_strict :
      ∃ j₀ : Fin n, ‖d j₀ * (Wᴴ * M * W) j₀ j₀‖ < (star (u j₀) ⬝ᵥ u j₀).re := by
    by_contra hall
    push Not at hall
    have hall_zero (j : Fin n) : (star (u j) ⬝ᵥ u j).re = 0 := by
      by_cases huj : u j = 0
      · simp [huj]
      · exfalso
        have hlt : ‖d j * (Wᴴ * M * W) j j‖ < (star (u j) ⬝ᵥ u j).re := by
          rw [norm_mul, hd_norm j, one_mul, hWM_diag j]
          exact hT' (u j) huj
        linarith [hall j]
    have hsum0 : ∑ j : Fin n, (star (u j) ⬝ᵥ u j).re = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hall_zero j
    linarith [hu_norm_sum]
  obtain ⟨j₀, hj₀⟩ := hexists_strict
  calc |((Uᴴ * M).trace).re| ≤ ‖(Uᴴ * M).trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ j : Fin n, ‖d j * (Wᴴ * M * W) j j‖ := by
        rw [htr_eq]; exact norm_sum_le _ _
    _ < ∑ j : Fin n, (star (u j) ⬝ᵥ u j).re :=
        Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
    _ = ∑ i : Fin n, lam i := hu_norm_sum

private lemma fromBlocks_sum_elim_dot {n : ℕ}
    (A B C E : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    star (Sum.elim x y) ⬝ᵥ ((Matrix.fromBlocks A B C E) *ᵥ (Sum.elim x y)) =
      star x ⬝ᵥ (A *ᵥ x + B *ᵥ y) + star y ⬝ᵥ (C *ᵥ x + E *ᵥ y) := by
  have hm : (Matrix.fromBlocks A B C E) *ᵥ Sum.elim x y =
      Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + E *ᵥ y) := by
    ext k
    cases k <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hm]
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromBlocks_single_quad {n : ℕ}
    (A B C E : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ) (i j : Fin n) :
    star (Sum.elim (a • Pi.single i (1 : ℂ)) (b • Pi.single j (1 : ℂ))) ⬝ᵥ
        ((Matrix.fromBlocks A B C E) *ᵥ
          Sum.elim (a • Pi.single i (1 : ℂ)) (b • Pi.single j (1 : ℂ))) =
      star a * A i i * a + star a * B i j * b + star b * C j i * a + star b * E j j * b := by
  rw [fromBlocks_sum_elim_dot]
  have hsingle (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (k : Fin n) :
      M *ᵥ (c • Pi.single k (1 : ℂ)) = fun p ↦ M p k * c := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro x _ hx; simp [hx]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hdot (v : Fin n → ℂ) (c : ℂ) (k : Fin n) :
      star (c • Pi.single k (1 : ℂ)) ⬝ᵥ v = star c * v k := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hx; simp [hx]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hsingle A a i, hsingle B b j, hsingle C a i, hsingle E b j, dotProduct_add, dotProduct_add,
    hdot, hdot, hdot, hdot]
  ring

private lemma block_psd_strict_trace_bound {n : ℕ} {X Z T : Matrix (Fin n) (Fin n) ℂ}
    (hXZ : (Matrix.fromBlocks X Z Zᴴ X).PosSemidef) (hX_ne : X ≠ 0)
    (hT : ∀ v : Fin n → ℂ, v ≠ 0 → ‖star v ⬝ᵥ (T *ᵥ v)‖ < (star v ⬝ᵥ v).re) :
    |((Zᴴ * T).trace).re| < (X.trace).re := by
  classical
  have hX_psd : X.PosSemidef := by
    have hsub : (Matrix.fromBlocks X Z Zᴴ X).submatrix Sum.inl Sum.inl = X := by ext i j; rfl
    rw [← hsub]
    exact hXZ.submatrix Sum.inl
  have hX_herm : X.IsHermitian := hX_psd.isHermitian
  let U₀ : Matrix (Fin n) (Fin n) ℂ := hX_herm.eigenvectorUnitary
  have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (Fin n) ℂ := hX_herm.eigenvectorUnitary.prop
  have hU₀_mul : U₀ * U₀ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU₀_mem)
  have hU₀_ct_mul : U₀ᴴ * U₀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU₀_mem)
  let lam : Fin n → ℝ := hX_herm.eigenvalues
  have hlam (i : Fin n) : 0 ≤ lam i := hX_psd.eigenvalues_nonneg i
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (lam i : ℂ))
  have hD_eq : U₀ᴴ * X * U₀ = D := by
    have hspec := hX_herm.conjStarAlgAut_star_eigenvectorUnitary
    have hspec' : U₀ᴴ * X * U₀ = Matrix.diagonal (Complex.ofReal ∘ lam) := by
      simpa [U₀, lam, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hspec
    exact hspec'
  have htrX : (X.trace).re = ∑ i : Fin n, lam i := by
    have h1 : D.trace = X.trace := by
      rw [← hD_eq, Matrix.mul_assoc U₀ᴴ X U₀, Matrix.trace_mul_comm U₀ᴴ,
        Matrix.mul_assoc X U₀ U₀ᴴ, hU₀_mul, Matrix.mul_one]
    rw [← h1]
    simp [D, Matrix.trace, Matrix.diag]
  have hsum_pos : 0 < ∑ i : Fin n, lam i := by
    by_contra hle
    push Not at hle
    have hall0 (i : Fin n) : lam i = 0 :=
      le_antisymm (Finset.single_le_sum (fun j _ ↦ hlam j) (Finset.mem_univ i) |>.trans hle)
        (hlam i)
    have hD0 : D = 0 := by ext i j; by_cases hij : i = j <;> simp [D, hij, hall0]
    have hX0 : X = 0 := by
      calc X = (U₀ * U₀ᴴ) * X * (U₀ * U₀ᴴ) := by rw [hU₀_mul, Matrix.one_mul, Matrix.mul_one]
        _ = U₀ * (U₀ᴴ * X * U₀) * U₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hD_eq, hD0, Matrix.mul_zero, Matrix.zero_mul]
    exact hX_ne hX0
  let Z' : Matrix (Fin n) (Fin n) ℂ := U₀ᴴ * Z * U₀
  let T' : Matrix (Fin n) (Fin n) ℂ := U₀ᴴ * T * U₀
  have hDZ'_psd : (Matrix.fromBlocks D Z' Z'ᴴ D).PosSemidef := by
    let BU₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks U₀ 0 0 U₀
    have hc := hXZ.conjTranspose_mul_mul_same BU₀
    convert hc using 1
    simp [BU₀, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hD_eq, Z',
      Matrix.mul_assoc]
  have hZ'_zero_left {i j : Fin n} (hi : lam i = 0) : Z' i j = 0 := by
    by_contra hne
    let c : ℂ := star (Z' i j)
    let t : ℝ := -((lam j * Complex.normSq c + 1) / (2 * Complex.normSq (Z' i j)))
    let w : Fin n ⊕ Fin n → ℂ :=
      Sum.elim ((t : ℂ) • Pi.single i (1 : ℂ)) (c • Pi.single j (1 : ℂ))
    have hw : 0 ≤ (star w ⬝ᵥ ((Matrix.fromBlocks D Z' Z'ᴴ D) *ᵥ w)).re := by
      simpa using hDZ'_psd.re_dotProduct_nonneg w
    have hval : (star w ⬝ᵥ ((Matrix.fromBlocks D Z' Z'ᴴ D) *ᵥ w)).re =
        2 * t * Complex.normSq (Z' i j) + lam j * Complex.normSq c := by
      dsimp only [w, c]
      rw [fromBlocks_single_quad]
      simp only [D, Matrix.diagonal_apply_eq, hi, Complex.ofReal_zero, mul_zero, zero_mul,
        zero_add, RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_apply,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.normSq_conj]
      have hns : Z' i j * (starRingEnd ℂ) (Z' i j) = (Complex.normSq (Z' i j) : ℂ) := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      have hc2 : Z' i j * ↑(lam j) * (starRingEnd ℂ) (Z' i j) =
          ↑(lam j) * (Z' i j * (starRingEnd ℂ) (Z' i j)) := by ring
      rw [hc2, mul_assoc (t : ℂ), hns, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re]
      ring
    have hpos_ns : 0 < 2 * Complex.normSq (Z' i j) :=
      mul_pos two_pos (Complex.normSq_pos.mpr hne)
    have hmul : 2 * t * Complex.normSq (Z' i j) = -(lam j * Complex.normSq c + 1) := by
      dsimp only [t]
      have hnz : Complex.normSq (Z' i j) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
      field_simp [hnz]
    linarith
  have hZ'_zero_right {i j : Fin n} (hj : lam j = 0) : Z' i j = 0 := by
    by_contra hne
    let c : ℂ := Z' i j
    let t : ℝ := -((lam i * Complex.normSq c + 1) / (2 * Complex.normSq (Z' i j)))
    let w : Fin n ⊕ Fin n → ℂ :=
      Sum.elim (c • Pi.single i (1 : ℂ)) ((t : ℂ) • Pi.single j (1 : ℂ))
    have hw : 0 ≤ (star w ⬝ᵥ ((Matrix.fromBlocks D Z' Z'ᴴ D) *ᵥ w)).re := by
      simpa using hDZ'_psd.re_dotProduct_nonneg w
    have hval : (star w ⬝ᵥ ((Matrix.fromBlocks D Z' Z'ᴴ D) *ᵥ w)).re =
        lam i * Complex.normSq c + 2 * t * Complex.normSq (Z' i j) := by
      dsimp only [w, c]
      rw [fromBlocks_single_quad]
      simp only [D, Matrix.diagonal_apply_eq, hj, Complex.ofReal_zero, mul_zero, zero_mul,
        add_zero, RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_apply]
      have hns : (starRingEnd ℂ) (Z' i j) * Z' i j = (Complex.normSq (Z' i j) : ℂ) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      have hc2 : (starRingEnd ℂ) (Z' i j) * ↑(lam i) * Z' i j =
          ↑(lam i) * ((starRingEnd ℂ) (Z' i j) * Z' i j) := by ring
      rw [hc2, mul_assoc (t : ℂ), hns, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re]
      ring
    have hpos_ns : 0 < 2 * Complex.normSq (Z' i j) :=
      mul_pos two_pos (Complex.normSq_pos.mpr hne)
    have hmul : 2 * t * Complex.normSq (Z' i j) = -(lam i * Complex.normSq c + 1) := by
      dsimp only [t]
      have hnz : Complex.normSq (Z' i j) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
      field_simp [hnz]
    linarith
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i ↦ (Real.sqrt (lam i) : ℂ))
  let S_inv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ if lam i = 0 then 0 else ((Real.sqrt (lam i))⁻¹ : ℂ))
  have hS_herm : S_invᴴ = S_inv := by
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [S_inv, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
      split_ifs <;> simp [RCLike.star_def]
    · simp [S_inv, hpq, Ne.symm hpq]
  let K : Matrix (Fin n) (Fin n) ℂ := S_inv * Z' * S_inv
  have hZ'_eq : R * K * R = Z' := by
    dsimp only [K, R, S_inv]
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : lam i = 0
    · simp [hi, hZ'_zero_left hi]
    · by_cases hj : lam j = 0
      · simp [hj, hZ'_zero_right hj]
      · have hri : (Real.sqrt (lam i) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hlam i) (Ne.symm hi)))
        have hrj : (Real.sqrt (lam j) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hlam j) (Ne.symm hj)))
        simp [hi, hj]
        field_simp [hri, hrj]
  have h1K_psd : (Matrix.fromBlocks 1 K Kᴴ 1).PosSemidef := by
    let P : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal (fun i ↦ if lam i = 0 then (0 : ℂ) else 1)
    let Q : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal (fun i ↦ if lam i = 0 then (1 : ℂ) else 0)
    have hSDS : S_inv * D * S_inv = P := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : lam i = 0
        · simp [S_inv, D, P, hi]
        · have hri : Real.sqrt (lam i) ≠ 0 :=
            Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hlam i) (Ne.symm hi))
          simp only [S_inv, D, P, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, hi,
            ↓reduceIte]
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
          have hsq : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ = 1 := by
            have := Real.mul_self_sqrt (hlam i)
            field_simp [hri]
            linarith
          simp [hsq]
      · simp [S_inv, D, P, hij]
    have hPK_psd : (Matrix.fromBlocks P K Kᴴ P).PosSemidef := by
      let BS : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks S_inv 0 0 S_inv
      have hc := hDZ'_psd.conjTranspose_mul_mul_same BS
      convert hc using 1
      simp [BS, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hS_herm, hSDS, K,
        Matrix.mul_assoc]
    have hQ_psd : (Matrix.fromBlocks Q (0 : Matrix (Fin n) (Fin n) ℂ) 0 Q).PosSemidef := by
      have hQ1 : Q.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w ↦ ?_⟩
      · simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hQ1.isHermitian.eq]
      · have hw_eq : star w ⬝ᵥ ((Matrix.fromBlocks Q (0 : Matrix (Fin n) (Fin n) ℂ) 0 Q) *ᵥ w) =
            star (w ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (w ∘ Sum.inl)) +
              star (w ∘ Sum.inr) ⬝ᵥ (Q *ᵥ (w ∘ Sum.inr)) := by
          simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
        rw [hw_eq]
        exact add_nonneg (hQ1.dotProduct_mulVec_nonneg _) (hQ1.dotProduct_mulVec_nonneg _)
    have hadd := hPK_psd.add hQ_psd
    convert hadd using 1
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        by_cases hij : i = j
        · subst hij; by_cases hi : lam i = 0 <;> simp [P, Q, hi]
        · simp [P, Q, hij]
      | inr j => simp
    | inr i =>
      cases y with
      | inl j => simp
      | inr j =>
        by_cases hij : i = j
        · subst hij; by_cases hi : lam i = 0 <;> simp [P, Q, hi]
        · simp [P, Q, hij]
  have hK_contr (w : Fin n → ℂ) : (star (K *ᵥ w) ⬝ᵥ (K *ᵥ w)).re ≤ (star w ⬝ᵥ w).re := by
    let u : Fin n ⊕ Fin n → ℂ := Sum.elim (-(K *ᵥ w)) w
    have hu : 0 ≤ (star u ⬝ᵥ ((Matrix.fromBlocks 1 K Kᴴ 1) *ᵥ u)).re := by
      simpa using h1K_psd.re_dotProduct_nonneg u
    have h1 : star (K *ᵥ w) ⬝ᵥ (K *ᵥ w) = star w ⬝ᵥ (Kᴴ *ᵥ (K *ᵥ w)) := by
      calc star (K *ᵥ w) ⬝ᵥ (K *ᵥ w) = (star w ᵥ* Kᴴ) ⬝ᵥ (K *ᵥ w) := by
            rw [Matrix.star_mulVec]
        _ = star w ⬝ᵥ (Kᴴ *ᵥ (K *ᵥ w)) := by rw [← Matrix.dotProduct_mulVec]
    have hval : (star u ⬝ᵥ ((Matrix.fromBlocks 1 K Kᴴ 1) *ᵥ u)).re =
        (star w ⬝ᵥ w).re - (star (K *ᵥ w) ⬝ᵥ (K *ᵥ w)).re := by
      have hdot : star u ⬝ᵥ ((Matrix.fromBlocks 1 K Kᴴ 1) *ᵥ u) =
          star (-(K *ᵥ w)) ⬝ᵥ (-(K *ᵥ w) + K *ᵥ w) +
            star w ⬝ᵥ (Kᴴ *ᵥ (-(K *ᵥ w)) + w) := by
        dsimp only [u]
        rw [fromBlocks_sum_elim_dot, Matrix.one_mulVec, Matrix.one_mulVec]
      rw [hdot, neg_add_cancel, dotProduct_zero, zero_add, Matrix.mulVec_neg, dotProduct_add,
        dotProduct_neg, ← h1, Complex.add_re, Complex.neg_re]
      ring
    linarith
  obtain ⟨U₁, V₁, hK_svd⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary K
  let sig : Fin n → ℝ := fun i ↦ (Matrix.toEuclideanLin K).singularValues i
  have hsig_nonneg (i : Fin n) : 0 ≤ sig i :=
    (Matrix.toEuclideanLin K).singularValues_nonneg i
  have hsig_le_one (i : Fin n) : sig i ≤ 1 := by
    let w : Fin n → ℂ := (V₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ Pi.single i 1
    have hVw : (V₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ w = Pi.single i 1 := by
      have hVV : (V₁ : Matrix (Fin n) (Fin n) ℂ) * (V₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp V₁.prop)
      rw [Matrix.mulVec_mulVec, hVV, Matrix.one_mulVec]
    have hKw : K *ᵥ w = (sig i : ℂ) • ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1) := by
      rw [hK_svd, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVw]
      simp [sig]
    have hnorm_w : (star w ⬝ᵥ w).re = 1 := by
      have hVV : (V₁ : Matrix (Fin n) (Fin n) ℂ) * (V₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp V₁.prop)
      have h1 : star w ⬝ᵥ w =
          star (Pi.single i (1 : ℂ)) ⬝ᵥ
            (((V₁ : Matrix (Fin n) (Fin n) ℂ) * (V₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ) *ᵥ
              Pi.single i 1) := by
        calc star w ⬝ᵥ w = (star (Pi.single i (1 : ℂ)) ᵥ* (V₁ : Matrix (Fin n) (Fin n) ℂ)) ⬝ᵥ
              ((V₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ *ᵥ Pi.single i 1) := by
                simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = star (Pi.single i (1 : ℂ)) ⬝ᵥ
                (((V₁ : Matrix (Fin n) (Fin n) ℂ) * (V₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ) *ᵥ
                  Pi.single i 1) := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [h1, hVV, Matrix.one_mulVec]
      simp
    have hnorm_U : (star ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1) ⬝ᵥ
        ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1)).re = 1 := by
      have hUU : (U₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U₁ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U₁.prop)
      have h1 : star ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1) ⬝ᵥ
          ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1) =
          star (Pi.single i (1 : ℂ)) ⬝ᵥ
            (((U₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U₁ : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
              Pi.single i 1) := by
        calc star ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1) ⬝ᵥ
              ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1)
            = (star (Pi.single i (1 : ℂ)) ᵥ* (U₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ) ⬝ᵥ
                ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1) := by
                rw [Matrix.star_mulVec]
          _ = star (Pi.single i (1 : ℂ)) ⬝ᵥ
                (((U₁ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (U₁ : Matrix (Fin n) (Fin n) ℂ)) *ᵥ
                  Pi.single i 1) := by
                rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [h1, hUU, Matrix.one_mulVec]
      simp
    have hle := hK_contr w
    rw [hKw, hnorm_w] at hle
    have hkw_re : (star ((sig i : ℂ) • ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1)) ⬝ᵥ
        ((sig i : ℂ) • ((U₁ : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single i 1))).re = sig i ^ 2 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, RCLike.star_def, Complex.conj_ofReal,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
        hnorm_U, mul_one]
      ring
    rw [hkw_re] at hle
    nlinarith [hsig_nonneg i]
  let zp : Fin n → ℂ := fun i ↦ (sig i : ℂ) + Complex.I * (Real.sqrt (1 - sig i ^ 2) : ℂ)
  let zm : Fin n → ℂ := fun i ↦ (sig i : ℂ) - Complex.I * (Real.sqrt (1 - sig i ^ 2) : ℂ)
  have hzp_unit : Matrix.diagonal zp ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single i]
      · have h1 : 0 ≤ 1 - sig i ^ 2 := by nlinarith [hsig_nonneg i, hsig_le_one i]
        have hsq : Real.sqrt (1 - sig i ^ 2) ^ 2 = 1 - sig i ^ 2 := Real.sq_sqrt h1
        simp only [↓reduceIte, zp, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        apply Complex.ext
        · simp [Complex.mul_re]; nlinarith
        · simp [Complex.mul_im]; ring
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_apply, hij]
  have hzm_unit : Matrix.diagonal zm ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single i]
      · have h1 : 0 ≤ 1 - sig i ^ 2 := by nlinarith [hsig_nonneg i, hsig_le_one i]
        have hsq : Real.sqrt (1 - sig i ^ 2) ^ 2 = 1 - sig i ^ 2 := Real.sq_sqrt h1
        simp only [↓reduceIte, zm, RCLike.star_def, map_sub, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        apply Complex.ext
        · simp [Complex.mul_re]; nlinarith
        · simp [Complex.mul_im]; ring
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_apply, hij]
  let Up : Matrix (Fin n) (Fin n) ℂ := U₁ * Matrix.diagonal zp * V₁
  let Um : Matrix (Fin n) (Fin n) ℂ := U₁ * Matrix.diagonal zm * V₁
  have hUp_unit : Up ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ U₁.prop hzp_unit) V₁.prop
  have hUm_unit : Um ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ U₁.prop hzm_unit) V₁.prop
  have hK_avg : K = ((1 / 2 : ℂ)) • (Up + Um) := by
    have hdiag_avg :
        Matrix.diagonal (fun i : Fin n ↦ (sig i : ℂ)) =
        ((1 / 2 : ℂ)) • (Matrix.diagonal zp + Matrix.diagonal zm) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [zp, zm, sig]; ring
      · simp [hij]
    have hK_svd' : K = (U₁ : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun i : Fin n ↦ (sig i : ℂ)) * (V₁ : Matrix (Fin n) (Fin n) ℂ) :=
      hK_svd
    rw [hK_svd', hdiag_avg]
    dsimp only [Up, Um]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  have hT'_bound (u : Fin n → ℂ) (hu : u ≠ 0) :
      ‖star u ⬝ᵥ (T' *ᵥ u)‖ < (star u ⬝ᵥ u).re := by
    let v := U₀ *ᵥ u
    have hv : v ≠ 0 := by
      intro hv0
      have hu0 : u = 0 := by
        calc u = (U₀ᴴ * U₀) *ᵥ u := by rw [hU₀_ct_mul, Matrix.one_mulVec]
          _ = U₀ᴴ *ᵥ v := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hv0, Matrix.mulVec_zero]
      exact hu hu0
    have hquad1 : star u ⬝ᵥ (T' *ᵥ u) = star v ⬝ᵥ (T *ᵥ v) := by
      simp [T', v, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    have hquad2 : star u ⬝ᵥ u = star v ⬝ᵥ v := by
      calc star u ⬝ᵥ u = star u ⬝ᵥ ((U₀ᴴ * U₀) *ᵥ u) := by rw [hU₀_ct_mul, Matrix.one_mulVec]
        _ = star v ⬝ᵥ v := by
            simp [v, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    rw [hquad1, hquad2]
    exact hT v hv
  have hbp := unitary_trace_bound rfl hlam hsum_pos hT'_bound Up hUp_unit
  have hbm := unitary_trace_bound rfl hlam hsum_pos hT'_bound Um hUm_unit
  have htr_ZT : (Zᴴ * T).trace = (Kᴴ * (R * T' * R)).trace := by
    have hR_herm : Rᴴ = R := by
      ext p q
      by_cases hpq : p = q
      · subst hpq; simp [R]
      · simp [R, hpq, Ne.symm hpq]
    have h1 : (Z'ᴴ * T').trace = (Zᴴ * T).trace := by
      dsimp only [Z', T']
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm U₀ᴴ (Zᴴ * (U₀ * (U₀ᴴ * (T * U₀))))]
      have hmid : Zᴴ * (U₀ * (U₀ᴴ * (T * U₀))) * U₀ᴴ = Zᴴ * T * (U₀ * U₀ᴴ) := by
        calc Zᴴ * (U₀ * (U₀ᴴ * (T * U₀))) * U₀ᴴ
            = Zᴴ * ((U₀ * U₀ᴴ) * T * (U₀ * U₀ᴴ)) := by simp only [Matrix.mul_assoc]
          _ = Zᴴ * T * (U₀ * U₀ᴴ) := by rw [hU₀_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [hmid, hU₀_mul, Matrix.mul_one]
    rw [← h1, ← hZ'_eq]
    simp only [Matrix.conjTranspose_mul, hR_herm, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm R (Kᴴ * (R * T'))]
    simp only [Matrix.mul_assoc]
  rw [htr_ZT, htrX, hK_avg]
  have havg_re : (((((1 / 2 : ℂ) • (Up + Um))ᴴ * (R * T' * R)).trace).re) =
      (((Upᴴ * (R * T' * R)).trace).re + ((Umᴴ * (R * T' * R)).trace).re) / 2 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul, Matrix.add_mul,
      Matrix.trace_smul, Matrix.trace_add]
    simp [Complex.mul_re]
    ring
  rw [havg_re, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  linarith [abs_add_le ((Upᴴ * (R * T' * R)).trace).re ((Umᴴ * (R * T' * R)).trace).re]

/-- Any matrix $T$ satisfying $\|v^* T v\| < v^* v$ for all $v \ne 0$ admits a Hermitian
matrix $H$ with $\begin{pmatrix} I + H & T \\ T^* & I - H \end{pmatrix} \ge 0$. -/
theorem exists_hermitian_dilation_of_strict {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ v : Fin n → ℂ, v ≠ 0 → ‖star v ⬝ᵥ (T *ᵥ v)‖ < (star v ⬝ᵥ v).re) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧
      (Matrix.fromBlocks (1 + H) T Tᴴ (1 - H)).PosSemidef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨0, Matrix.isHermitian_zero, ?_⟩
    rw [Matrix.PosSemidef]
    exact ⟨by ext x y; cases x with | inl i => exact i.elim0 | inr i => exact i.elim0,
      fun v ↦ by
        have hv0 : v = 0 := by ext x; cases x with | inl i => exact i.elim0 | inr i => exact i.elim0
        simp [hv0]⟩
  by_contra hno
  push Not at hno
  let B₀_mat : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 1 T Tᴴ 1
  have hB₀_herm : B₀_mat.IsHermitian := by
    simp [B₀_mat, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
  let B₀ : Matrix.HermFrobenius (Fin n ⊕ Fin n) :=
    Matrix.HermFrobenius.ofIsHermitian B₀_mat hB₀_herm
  let diagSkew (H : Matrix.HermFrobenius (Fin n)) : Matrix.HermFrobenius (Fin n ⊕ Fin n) :=
    Matrix.HermFrobenius.ofIsHermitian (Matrix.fromBlocks H.toMatrix 0 0 (-H.toMatrix)) <| by
      simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, H.isHermitian_toMatrix.eq]
  have hdiagSkew_to (H : Matrix.HermFrobenius (Fin n)) :
      (diagSkew H).toMatrix = Matrix.fromBlocks H.toMatrix 0 0 (-H.toMatrix) :=
    Matrix.HermFrobenius.toMatrix_ofIsHermitian _ _
  have hdiagSkew_add (H₁ H₂ : Matrix.HermFrobenius (Fin n)) :
      diagSkew (H₁ + H₂) = diagSkew H₁ + diagSkew H₂ := by
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [map_add, hdiagSkew_to, hdiagSkew_to, hdiagSkew_to]
    ext x y
    cases x <;> cases y <;> simp [map_add]; abel
  have hdiagSkew_smul (r : ℝ) (H : Matrix.HermFrobenius (Fin n)) :
      diagSkew (r • H) = r • diagSkew H := by
    apply Matrix.HermFrobenius.toMatrix_injective
    rw [map_smul, hdiagSkew_to, hdiagSkew_to]
    ext x y
    cases x <;> cases y <;> simp [map_smul, Complex.real_smul]
  let W : Set (Matrix.HermFrobenius (Fin n ⊕ Fin n)) :=
    {X | ∃ (P : Matrix.HermFrobenius (Fin n ⊕ Fin n)) (H : Matrix.HermFrobenius (Fin n)),
      P ∈ ProperCone.hermPsdCone (Fin n ⊕ Fin n) ∧ X = P - (B₀ + diagSkew H)}
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨P₁, H₁, hP₁, rfl⟩ _ ⟨P₂, H₂, hP₂, rfl⟩ a b ha hb hab
    refine ⟨a • P₁ + b • P₂, a • H₁ + b • H₂,
      (ProperCone.hermPsdCone _).add_mem ((ProperCone.hermPsdCone _).smul_mem hP₁ ha)
        ((ProperCone.hermPsdCone _).smul_mem hP₂ hb), ?_⟩
    rw [hdiagSkew_add, hdiagSkew_smul, hdiagSkew_smul]
    calc a • (P₁ - (B₀ + diagSkew H₁)) + b • (P₂ - (B₀ + diagSkew H₂))
        = (a • P₁ + b • P₂) - ((a + b) • B₀ + (a • diagSkew H₁ + b • diagSkew H₂)) := by
            simp only [smul_sub, smul_add, add_smul]
            abel
      _ = (a • P₁ + b • P₂) - (B₀ + (a • diagSkew H₁ + b • diagSkew H₂)) := by
            rw [hab, one_smul]
  have hW_ne : W.Nonempty :=
    ⟨0 - (B₀ + diagSkew 0), 0, 0, (ProperCone.hermPsdCone _).zero_mem, rfl⟩
  have h0_notMem : (0 : Matrix.HermFrobenius (Fin n ⊕ Fin n)) ∉ W := by
    rintro ⟨P, H, hP, h0eq⟩
    have hPB : P = B₀ + diagSkew H := eq_of_sub_eq_zero h0eq.symm
    have hpsd : (B₀ + diagSkew H).toMatrix.PosSemidef := by
      rw [← hPB]; exact ProperCone.mem_hermPsdCone_iff.mp hP
    have hmat_eq : (B₀ + diagSkew H).toMatrix =
        Matrix.fromBlocks (1 + H.toMatrix) T Tᴴ (1 - H.toMatrix) := by
      rw [map_add, hdiagSkew_to]
      have hB₀_to : B₀.toMatrix = Matrix.fromBlocks 1 T Tᴴ 1 :=
        Matrix.HermFrobenius.toMatrix_ofIsHermitian _ _
      rw [hB₀_to]
      ext x y
      cases x <;> cases y <;> simp [sub_eq_add_neg]
    rw [hmat_eq] at hpsd
    exact hno H.toMatrix H.isHermitian_toMatrix hpsd
  obtain ⟨V, hV_ne, hV_sep⟩ := Convex.exists_ne_zero_forall_inner_nonneg hW_conv hW_ne h0_notMem
  have hV_psd_cone : V ∈ ProperCone.hermPsdCone (Fin n ⊕ Fin n) := by
    rw [← ProperCone.innerDual_hermPsdCone (Fin n ⊕ Fin n), ProperCone.mem_innerDual]
    intro Q hQ
    rw [real_inner_comm]
    by_contra hlt
    push Not at hlt
    let t : ℝ := (|inner ℝ V B₀| + 1) / (-inner ℝ V Q)
    have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
    have hmem : t • Q - (B₀ + diagSkew 0) ∈ W :=
      ⟨t • Q, 0, (ProperCone.hermPsdCone _).smul_mem hQ ht_pos.le, rfl⟩
    have hge := hV_sep _ hmem
    have hd0 : diagSkew 0 = 0 := by
      apply Matrix.HermFrobenius.toMatrix_injective
      rw [hdiagSkew_to, map_zero, map_zero, neg_zero]
      ext x y; cases x <;> cases y <;> simp
    rw [hd0, add_zero, inner_sub_right, inner_smul_right] at hge
    have hmul : t * inner ℝ V Q = -(|inner ℝ V B₀| + 1) := by
      dsimp only [t]
      have hne : inner ℝ V Q ≠ 0 := by linarith
      field_simp [hne]
    linarith [le_abs_self (inner ℝ V B₀), neg_abs_le (inner ℝ V B₀)]
  have hV_skew_orth (H : Matrix.HermFrobenius (Fin n)) : inner ℝ V (diagSkew H) = 0 := by
    by_contra hne
    let t : ℝ := (-inner ℝ V B₀ + 1) / inner ℝ V (diagSkew H)
    have hmem : 0 - (B₀ + diagSkew (t • H)) ∈ W :=
      ⟨0, t • H, (ProperCone.hermPsdCone _).zero_mem, rfl⟩
    have hge := hV_sep _ hmem
    rw [hdiagSkew_smul, zero_sub, inner_neg_right, inner_add_right, inner_smul_right] at hge
    have hmul : t * inner ℝ V (diagSkew H) = -inner ℝ V B₀ + 1 := div_mul_cancel₀ _ hne
    linarith
  have hVB₀_le : inner ℝ V B₀ ≤ 0 := by
    have hmem : 0 - (B₀ + diagSkew 0) ∈ W :=
      ⟨0, 0, (ProperCone.hermPsdCone _).zero_mem, rfl⟩
    have hd0 : diagSkew 0 = 0 := by
      apply Matrix.HermFrobenius.toMatrix_injective
      rw [hdiagSkew_to, map_zero, map_zero, neg_zero]
      ext x y; cases x <;> cases y <;> simp
    have hge := hV_sep _ hmem
    rw [hd0, add_zero, zero_sub, inner_neg_right] at hge
    linarith
  let X : Matrix (Fin n) (Fin n) ℂ := V.toMatrix.toBlocks₁₁
  let Z : Matrix (Fin n) (Fin n) ℂ := V.toMatrix.toBlocks₁₂
  let Y : Matrix (Fin n) (Fin n) ℂ := V.toMatrix.toBlocks₂₂
  have hV_herm : V.toMatrix.IsHermitian := V.isHermitian_toMatrix
  have hX_herm : X.IsHermitian := by
    ext i j
    change star (V.toMatrix (Sum.inl j) (Sum.inl i)) = V.toMatrix (Sum.inl i) (Sum.inl j)
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hV_herm (Sum.inl i)) (Sum.inl j)
  have hY_herm : Y.IsHermitian := by
    ext i j
    change star (V.toMatrix (Sum.inr j) (Sum.inr i)) = V.toMatrix (Sum.inr i) (Sum.inr j)
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hV_herm (Sum.inr i)) (Sum.inr j)
  have h21_eq : V.toMatrix.toBlocks₂₁ = Zᴴ := by
    ext i j
    change V.toMatrix (Sum.inr i) (Sum.inl j) = star (V.toMatrix (Sum.inl j) (Sum.inr i))
    simpa [Matrix.conjTranspose_apply] using
      (congrFun (congrFun hV_herm (Sum.inr i)) (Sum.inl j)).symm
  have hV_blocks : V.toMatrix = Matrix.fromBlocks X Z Zᴴ Y := by
    rw [← h21_eq]; exact (Matrix.fromBlocks_toBlocks V.toMatrix).symm
  have hXY_eq : X = Y := by
    let H : Matrix.HermFrobenius (Fin n) :=
      Matrix.HermFrobenius.ofIsHermitian (X - Y) (hX_herm.sub hY_herm)
    have horth := hV_skew_orth H
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, hV_blocks] at horth
    have htr_blocks (A B C D : Matrix (Fin n) (Fin n) ℂ) :
        (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
      simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    have htr : ((Matrix.fromBlocks X Z Zᴴ Y * (diagSkew H).toMatrix).trace).re =
        (((X - Y) * (X - Y)).trace).re := by
      rw [hdiagSkew_to]
      simp only [H, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
        htr_blocks, Matrix.trace_neg, Complex.add_re, Complex.neg_re,
        sub_mul, mul_sub, Matrix.trace_sub, Complex.sub_re]
      have hcomm : ((Y * X).trace).re = ((X * Y).trace).re := by
        rw [Matrix.trace_mul_comm Y X]
      linarith
    rw [htr, ← Matrix.HermFrobenius.toMatrix_ofIsHermitian (X - Y) (hX_herm.sub hY_herm),
      ← Matrix.HermFrobenius.norm_sq_eq_re_trace_sq] at horth
    have hH0 : H = 0 := by
      have hn0 : ‖H‖ = 0 := sq_eq_zero_iff.mp horth
      exact norm_eq_zero.mp hn0
    exact sub_eq_zero.mp (congrArg Matrix.HermFrobenius.toMatrix hH0)
  rw [← hXY_eq] at hV_blocks
  have hV_psd : (Matrix.fromBlocks X Z Zᴴ X).PosSemidef :=
    hV_blocks ▸ ProperCone.mem_hermPsdCone_iff.mp hV_psd_cone
  have hX_ne : X ≠ 0 := by
    intro hX0
    apply hV_ne
    apply Matrix.HermFrobenius.toMatrix_eq_zero_iff.mp
    rw [hV_blocks, hX0]
    have h0Z_psd : (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) Z Zᴴ 0).PosSemidef :=
      hX0 ▸ hV_psd
    have hZ0 : Z = 0 := by
      ext i j
      by_contra hne
      let c : ℂ := Z i j
      let t : ℝ := -(1 / (2 * Complex.normSq (Z i j)))
      let w : Fin n ⊕ Fin n → ℂ :=
        Sum.elim (c • Pi.single i (1 : ℂ)) ((t : ℂ) • Pi.single j (1 : ℂ))
      have hw : 0 ≤ (star w ⬝ᵥ ((Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) Z Zᴴ 0) *ᵥ
          w)).re := by
        simpa using h0Z_psd.re_dotProduct_nonneg w
      have hval : (star w ⬝ᵥ ((Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) Z Zᴴ 0) *ᵥ w)).re =
          2 * t * Complex.normSq (Z i j) := by
        dsimp only [w, c]
        rw [fromBlocks_single_quad]
        simp only [Matrix.zero_apply, mul_zero, zero_mul, zero_add, add_zero, RCLike.star_def,
          Complex.conj_ofReal, Matrix.conjTranspose_apply]
        have hns : (starRingEnd ℂ) (Z i j) * Z i j = (Complex.normSq (Z i j) : ℂ) := by
          rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
        rw [mul_assoc (t : ℂ), hns, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_add, Complex.ofReal_re]
        ring
      have hpos_ns : 0 < 2 * Complex.normSq (Z i j) :=
        mul_pos two_pos (Complex.normSq_pos.mpr hne)
      have hmul : 2 * t * Complex.normSq (Z i j) = -1 := by
        dsimp only [t]
        have hnz : Complex.normSq (Z i j) ≠ 0 := (Complex.normSq_pos.mpr hne).ne'
        field_simp [hnz]
      linarith
    simp [hZ0]
  have hstrict := block_psd_strict_trace_bound hV_psd hX_ne hT
  have hVB₀_val : inner ℝ V B₀ = 2 * (X.trace).re + 2 * ((Zᴴ * T).trace).re := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, hV_blocks]
    have htr_blocks (A B C D : Matrix (Fin n) (Fin n) ℂ) :
        (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
      simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
    have hzt_re : ((Z * Tᴴ).trace).re = ((Zᴴ * T).trace).re := by
      have hconj : star (Z * Tᴴ).trace = (Zᴴ * T).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
      simpa [RCLike.star_def] using congrArg Complex.re hconj
    simp only [B₀, B₀_mat, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
      Matrix.fromBlocks_multiply, Matrix.mul_one, htr_blocks, Matrix.trace_add, Complex.add_re]
    linarith
  linarith [neg_abs_le ((Zᴴ * T).trace).re]


end Papers.arxiv_2301_11054

end
