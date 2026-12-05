module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pauline Kergus, Ion Victor Gosea, Mihaly
   Petreczky, "Loewner functions for bilinear systems", arXiv:2311.06125v2,
   https://arxiv.org/abs/2311.06125. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06125.BLFConnection
public import Mathlib.Analysis.Complex.Basic

/-!
# Canonical Complex Bilinear Witness and Standing-Hypothesis Non-Vacuity

This module defines the canonical $2$-dimensional complex SISO bilinear system
`canonicalComplexBilinearSystem` (`arXiv:2311.06125v2`) with $E = I_2$, strictly Hurwitz
$A = \mathrm{diag}(-1, -2)$, nilpotent bilinear coupling $N = \begin{bmatrix} 0 & 1 \\ 0 & 0
\end{bmatrix} \ne 0$, $B = [1, 1]^T$, and $C = [1, 0]$, together with its resolvent, coefficient,
and convergence-radius lemmas.

## Main declarations

- `Papers.arxiv_2311_06125.canonicalComplexBilinearSystem`: canonical complex Hurwitz-stable
  bilinear witness with $N^2 = 0$.
- `Papers.arxiv_2311_06125.canonicalComplexBilinearSystem_joint_nonvacuity`: simultaneous
  non-vacuity witness for the single-generator standing hypotheses, convergence radii, $\kappa = 1$
  Jacobian non-vanishing, and $\kappa = 1$ BLF matrix invertibility.
- `Papers.arxiv_2311_06125.canonicalComplexBilinearSystem_multi_nonvacuity`: simultaneous
  non-vacuity witness for the multi-generator standing hypotheses of Section 3.4 (Theorems 5 and 6)
  with $\Lambda = \mathrm{diag}(i, 2i)$ and $M = \mathrm{diag}(-i, -2i)$.
- Shared arithmetic and convergence-radius helpers `canon_imag_add_pos_ne_zero`,
  `canon_nat_mul_I_add_pos_ne_zero`, `canon_imag_res_ne_zero`, and
  `canon_ofScalars_radius_eq_top_of_eventually_zero`.

## Source correspondence

- `main.tex`, lines 109–690 (`arXiv:2311.06125v2`).
-/

namespace Papers.arxiv_2311_06125

open Matrix FormalMultilinearSeries
open scoped Matrix ENNReal Topology

public section

/-! ### Canonical complex Hurwitz-stable bilinear witness -/

/-- Canonical $2$-dimensional complex SISO bilinear system with $E = I_2$, strictly Hurwitz
$A = \mathrm{diag}(-1, -2)$, nontrivial nilpotent coupling $N = \begin{bmatrix}0 & 1 \\ 0 & 0
\end{bmatrix} \ne 0$, $B = [1, 1]^T$, and $C = [1, 0]$. -/
def canonicalComplexBilinearSystem : BilinearSystem ℂ (Fin 2) where
  E := 1
  A := Matrix.diagonal ![-1, -2]
  N := !![0, 1; 0, 0]
  B := ![1, 1]
  C := ![1, 0]

lemma canonicalComplexBilinearSystem_E_eq_one :
    canonicalComplexBilinearSystem.E = 1 := by
  rfl

lemma canonicalComplexBilinearSystem_A :
    canonicalComplexBilinearSystem.A = Matrix.diagonal ![-1, -2] := by
  rfl

lemma canonicalComplexBilinearSystem_N :
    canonicalComplexBilinearSystem.N = !![0, 1; 0, 0] := by
  rfl

lemma canonicalComplexBilinearSystem_B :
    canonicalComplexBilinearSystem.B = ![1, 1] := by
  rfl

lemma canonicalComplexBilinearSystem_C :
    canonicalComplexBilinearSystem.C = ![1, 0] := by
  rfl

lemma canonicalComplexBilinearSystem_N_ne_zero :
    canonicalComplexBilinearSystem.N ≠ 0 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [canonicalComplexBilinearSystem] at h01

lemma canonicalComplexBilinearSystem_hurwitz :
    ∀ i : Fin 2, (canonicalComplexBilinearSystem.A i i).re < 0 := by
  intro i
  fin_cases i <;> simp [canonicalComplexBilinearSystem]

lemma canonicalComplexBilinearSystem_pencil_eq (s : ℂ) :
    s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - canonicalComplexBilinearSystem.A =
      Matrix.diagonal ![s + 1, s + 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [canonicalComplexBilinearSystem]

lemma canonicalComplexBilinearSystem_pencil_det (s : ℂ) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - canonicalComplexBilinearSystem.A).det =
      (s + 1) * (s + 2) := by
  rw [canonicalComplexBilinearSystem_pencil_eq, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

lemma canonicalComplexBilinearSystem_pencil_isUnit (s : ℂ)
    (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0) :
    IsUnit (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - canonicalComplexBilinearSystem.A).det := by
  rw [canonicalComplexBilinearSystem_pencil_det]
  exact (mul_ne_zero hs1 hs2).isUnit

lemma canonicalComplexBilinearSystem_pencil_inv (s : ℂ)
    (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - canonicalComplexBilinearSystem.A)⁻¹ =
      Matrix.diagonal ![(s + 1)⁻¹, (s + 2)⁻¹] := by
  have hmul :
      (s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - canonicalComplexBilinearSystem.A) *
        Matrix.diagonal ![(s + 1)⁻¹, (s + 2)⁻¹] = 1 := by
    rw [canonicalComplexBilinearSystem_pencil_eq, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ hs1, mul_inv_cancel₀ hs2]
  exact Matrix.inv_eq_right_inv hmul

/-- Any purely imaginary shift of a strictly positive real constant is nonzero. -/
lemma canon_imag_add_pos_ne_zero (t : ℝ) (c : ℝ) (hc : 0 < c) :
    ((t : ℂ) * Complex.I + (c : ℂ)) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add, Complex.zero_re] at hre
  linarith

/-- Any natural multiple of $i$ plus a strictly positive real constant is nonzero. -/
lemma canon_nat_mul_I_add_pos_ne_zero (k : ℕ) (c : ℝ) (hc : 0 < c) :
    (((k : ℕ) : ℂ) * Complex.I + (c : ℂ)) ≠ 0 := by
  simpa using canon_imag_add_pos_ne_zero (k : ℝ) c hc

/-- Bundled nonvanishing of the canonical resolvent denominators at $\lambda = i, 2i$ and
$\mu = -i$. -/
lemma canon_imag_res_ne_zero :
    (Complex.I + 1 ≠ 0) ∧ (Complex.I + 2 ≠ 0) ∧ (2 * Complex.I + 1 ≠ 0) ∧
      (2 * Complex.I + 2 ≠ 0) ∧ (-Complex.I + 1 ≠ 0) ∧ (-Complex.I + 2 ≠ 0) :=
  ⟨by simpa using canon_nat_mul_I_add_pos_ne_zero 1 1 one_pos,
    by simpa using canon_nat_mul_I_add_pos_ne_zero 1 2 two_pos,
    by simpa using canon_nat_mul_I_add_pos_ne_zero 2 1 one_pos,
    by simpa using canon_nat_mul_I_add_pos_ne_zero 2 2 two_pos,
    by simpa using canon_imag_add_pos_ne_zero (-1) 1 one_pos,
    by simpa using canon_imag_add_pos_ne_zero (-1) 2 two_pos⟩

lemma canonicalComplexBilinearSystem_phiCoeff_one (lam R_val : ℂ)
    (h1 : lam + 1 ≠ 0) (h2 : lam + 2 ≠ 0) :
    canonicalComplexBilinearSystem.phiCoeff lam R_val 1 =
      ![R_val * (lam + 1)⁻¹, R_val * (lam + 2)⁻¹] := by
  rw [BilinearSystem.phiCoeff_one, canonicalComplexBilinearSystem_pencil_inv lam h1 h2]
  ext i
  fin_cases i <;> simp [canonicalComplexBilinearSystem, Matrix.mulVec, dotProduct]

lemma canonicalComplexBilinearSystem_phiCoeff_two (lam R_val : ℂ)
    (h1 : lam + 1 ≠ 0) (h2 : lam + 2 ≠ 0)
    (h21 : 2 * lam + 1 ≠ 0) (h22 : 2 * lam + 2 ≠ 0) :
    canonicalComplexBilinearSystem.phiCoeff lam R_val 2 =
      ![R_val ^ 2 * (2 * lam + 1)⁻¹ * (lam + 2)⁻¹, 0] := by
  rw [BilinearSystem.phiCoeff_succ_succ,
    canonicalComplexBilinearSystem_phiCoeff_one lam R_val h1 h2]
  have hcast : ((2 : ℕ) : ℂ) * lam = 2 * lam := by push_cast; ring
  rw [hcast, canonicalComplexBilinearSystem_pencil_inv (2 * lam) h21 h22]
  ext i
  fin_cases i
  · simp [canonicalComplexBilinearSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [canonicalComplexBilinearSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma canonicalComplexBilinearSystem_phiCoeff_ge_three (lam R_val : ℂ)
    (h1 : lam + 1 ≠ 0) (h2 : lam + 2 ≠ 0)
    (h21 : 2 * lam + 1 ≠ 0) (h22 : 2 * lam + 2 ≠ 0) :
    ∀ k : ℕ, canonicalComplexBilinearSystem.phiCoeff lam R_val (k + 3) = 0 := by
  intro k
  induction k with
  | zero =>
    rw [BilinearSystem.phiCoeff_succ_succ,
      canonicalComplexBilinearSystem_phiCoeff_two lam R_val h1 h2 h21 h22]
    have hN : canonicalComplexBilinearSystem.N *ᵥ
        ![R_val ^ 2 * (2 * lam + 1)⁻¹ * (lam + 2)⁻¹, 0] = 0 := by
      ext i
      fin_cases i <;>
        simp [canonicalComplexBilinearSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hN, Matrix.mulVec_zero, smul_zero]
  | succ k ih =>
    rw [BilinearSystem.phiCoeff_succ_succ, ih, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero]

lemma canonicalComplexBilinearSystem_psiLeftCoeff_ge_four (lam R_val mu L_val : ℂ)
    (h1 : lam + 1 ≠ 0) (h2 : lam + 2 ≠ 0)
    (h21 : 2 * lam + 1 ≠ 0) (h22 : 2 * lam + 2 ≠ 0) :
    ∀ k : ℕ, canonicalComplexBilinearSystem.psiLeftCoeff lam R_val mu L_val (k + 4) = 0 := by
  intro k
  rw [BilinearSystem.psiLeftCoeff_succ_succ,
    canonicalComplexBilinearSystem_phiCoeff_ge_three lam R_val h1 h2 h21 h22 k,
    Matrix.mulVec_zero, dotProduct_zero, mul_zero, mul_zero, neg_zero]

lemma canonicalComplexBilinearSystem_psiRightCoeff_ge_three (lam R_val mu L_val : ℂ)
    (h1 : lam + 1 ≠ 0) (h2 : lam + 2 ≠ 0)
    (h21 : 2 * lam + 1 ≠ 0) (h22 : 2 * lam + 2 ≠ 0) :
    ∀ k : ℕ, canonicalComplexBilinearSystem.psiRightCoeff lam R_val mu L_val (k + 3) = 0 := by
  intro k
  have hphi := canonicalComplexBilinearSystem_phiCoeff_ge_three lam R_val h1 h2 h21 h22 k
  cases k with
  | zero =>
    rw [BilinearSystem.psiRightCoeff_def, hphi, dotProduct_zero, mul_zero, zero_sub]
    rw [BilinearSystem.psiLeftCoeff_succ_succ,
      canonicalComplexBilinearSystem_phiCoeff_two lam R_val h1 h2 h21 h22]
    have hN : canonicalComplexBilinearSystem.N *ᵥ
        ![R_val ^ 2 * (2 * lam + 1)⁻¹ * (lam + 2)⁻¹, 0] = 0 := by
      ext i
      fin_cases i <;>
        simp [canonicalComplexBilinearSystem, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hN, dotProduct_zero, mul_zero, mul_zero, neg_zero, neg_zero]
  | succ k' =>
    rw [BilinearSystem.psiRightCoeff_def, hphi,
      canonicalComplexBilinearSystem_psiLeftCoeff_ge_four lam R_val mu L_val h1 h2 h21 h22 k',
      dotProduct_zero, mul_zero, sub_zero]

/-- Any scalar formal power series whose coefficients vanish from some index $M$ onward has
infinite radius of convergence. -/
lemma canon_ofScalars_radius_eq_top_of_eventually_zero {c : ℕ → ℂ} {M : ℕ}
    (hzero : ∀ k, M ≤ k → c k = 0) :
    (ofScalars ℂ c).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  set C : ℝ := ∑ j ∈ Finset.range M, ‖c j‖ * (r : ℝ) ^ j
  refine (ofScalars ℂ c).le_radius_of_bound C fun k ↦ ?_
  by_cases hk : k < M
  · rw [ofScalars_norm]
    exact Finset.single_le_sum (f := fun j ↦ ‖c j‖ * (r : ℝ) ^ j)
      (fun j _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg j))
      (Finset.mem_range.mpr hk)
  · have hck : c k = 0 := hzero k (Nat.le_of_not_lt hk)
    rw [ofScalars_norm, hck, norm_zero, zero_mul]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg j)

lemma canonicalComplexBilinearSystem_controllabilitySeries_eq_poly (lam R_val : ℂ)
    (h1 : lam + 1 ≠ 0) (h2 : lam + 2 ≠ 0)
    (h21 : 2 * lam + 1 ≠ 0) (h22 : 2 * lam + 2 ≠ 0) (ζ_r : Fin 1 → ℂ) :
    canonicalComplexBilinearSystem.controllabilitySeries lam R_val ζ_r =
      fun i ↦
        canonicalComplexBilinearSystem.phiCoeff lam R_val 1 i * ζ_r 0 +
          canonicalComplexBilinearSystem.phiCoeff lam R_val 2 i * (ζ_r 0) ^ 2 := by
  ext i
  rw [BilinearSystem.controllabilitySeries_apply]
  rw [tsum_eq_sum (s := Finset.range 3) fun k hk ↦ by
    have hge : 3 ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
    rw [canonicalComplexBilinearSystem_phiCoeff_ge_three lam R_val h1 h2 h21 h22 m]
    simp]
  simp [Finset.sum_range_succ, BilinearSystem.phiCoeff_zero]

/-! ### Joint non-vacuity witnesses -/

/-- Joint non-vacuity theorem: `canonicalComplexBilinearSystem` simultaneously satisfies all
standing hypotheses of `arXiv:2311.06125v2` — complex state space, $E = I$, strictly Hurwitz
$A = \mathrm{diag}(-1, -2)$, nontrivial $N \ne 0$, distinct purely imaginary generator eigenvalues
$\lambda = i, \mu = -i$ (and $\Lambda = \mathrm{diag}(i, 2i), M = \mathrm{diag}(-i, -2i)$ for
$\rho = 2$), nonsingularity of all resolvents $(k\lambda I - A)$ and $(\mu I - A)$, non-resonance
$k\lambda - \mu \ne 0$, positive (in fact infinite) convergence radii of the controllability and
left/right Loewner power series, non-zero $\kappa = 1$ Jacobian $\mathcal{L}'(0) \ne 0$, and
nonsingularity of the $\kappa = 1$ BLF matrix $E_{\mathrm{BLF}} = -\mathbb{L}$. -/
theorem canonicalComplexBilinearSystem_joint_nonvacuity :
    let bil := canonicalComplexBilinearSystem
    let lam : ℂ := Complex.I
    let mu : ℂ := -Complex.I
    bil.E = 1 ∧
      bil.N ≠ 0 ∧
      (∀ i : Fin 2, (bil.A i i).re < 0) ∧
      lam.re = 0 ∧ mu.re = 0 ∧ lam ≠ mu ∧
      (∀ k : ℕ, k ≠ 0 →
        IsUnit ((((k : ℕ) : ℂ) * lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det) ∧
      IsUnit (mu • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det ∧
      (∀ k : ℕ, k ≠ 0 → ((k : ℕ) : ℂ) * lam - mu ≠ 0) ∧
      (∀ i : Fin 2, 0 < (ofScalars ℂ (fun k ↦ bil.phiCoeff lam 1 k i)).radius) ∧
      0 < (ofScalars ℂ (bil.psiLeftCoeff lam 1 mu 1)).radius ∧
      0 < (ofScalars ℂ (bil.psiRightCoeff lam 1 mu 1)).radius ∧
      deriv (fun z : ℂ ↦
        loewnerFun (bil.controllabilityTrunc lam 1 1) (bil.observabilityLinear mu 1)
          (fun _ ↦ z) 0) 0 ≠ 0 ∧
      IsUnit (bil.blfReducedSystem (momentMatchingLeftTuple mu)
        (momentMatchingRightTuple lam (κ := 1))).E.det := by
  intro bil lam mu
  obtain ⟨h1, h2, h21, h22, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  refine ⟨canonicalComplexBilinearSystem_E_eq_one, canonicalComplexBilinearSystem_N_ne_zero,
    canonicalComplexBilinearSystem_hurwitz, by simp [lam], by simp [mu], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro h
    have him := congrArg Complex.im h
    norm_num [lam, mu] at him
  · intro k _
    exact canonicalComplexBilinearSystem_pencil_isUnit _
      (by simpa [lam] using canon_nat_mul_I_add_pos_ne_zero k 1 one_pos)
      (by simpa [lam] using canon_nat_mul_I_add_pos_ne_zero k 2 two_pos)
  · exact canonicalComplexBilinearSystem_pencil_isUnit mu hmu1 hmu2
  · intro k _ h
    have him := congrArg Complex.im h
    simp [lam, mu] at him
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro i
    have htop : (ofScalars ℂ (fun k ↦ bil.phiCoeff lam 1 k i)).radius = ⊤ :=
      canon_ofScalars_radius_eq_top_of_eventually_zero (M := 3) fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [canonicalComplexBilinearSystem_phiCoeff_ge_three lam 1 h1 h2 h21 h22 m]
        rfl
    rw [htop]
    exact ENNReal.zero_lt_top
  · have htop : (ofScalars ℂ (bil.psiLeftCoeff lam 1 mu 1)).radius = ⊤ :=
      canon_ofScalars_radius_eq_top_of_eventually_zero (M := 4) fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        exact canonicalComplexBilinearSystem_psiLeftCoeff_ge_four lam 1 mu 1 h1 h2 h21 h22 m
    rw [htop]
    exact ENNReal.zero_lt_top
  · have htop : (ofScalars ℂ (bil.psiRightCoeff lam 1 mu 1)).radius = ⊤ :=
      canon_ofScalars_radius_eq_top_of_eventually_zero (M := 3) fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        exact canonicalComplexBilinearSystem_psiRightCoeff_ge_three lam 1 mu 1 h1 h2 h21 h22 m
    rw [htop]
    exact ENNReal.zero_lt_top
  · have hfun : (fun z : ℂ ↦
        loewnerFun (bil.controllabilityTrunc lam 1 1) (bil.observabilityLinear mu 1)
          (fun _ ↦ z) 0) = fun z : ℂ ↦ -((mu + 1)⁻¹ * (lam + 1)⁻¹) * z := by
      ext z
      dsimp only [bil]
      rw [loewnerFun_apply, Pi.neg_apply, BilinearSystem.observabilityLinear_apply,
        canonicalComplexBilinearSystem_pencil_inv mu hmu1 hmu2]
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        BilinearSystem.controllabilityTrunc_apply, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, BilinearSystem.phiCoeff_zero, Pi.zero_apply, zero_mul, pow_one,
        canonicalComplexBilinearSystem_phiCoeff_one lam 1 h1 h2]
      simp [canonicalComplexBilinearSystem]
      ring
    rw [hfun]
    have hderiv : deriv (fun z : ℂ ↦ -((mu + 1)⁻¹ * (lam + 1)⁻¹) * z) 0 =
        -((mu + 1)⁻¹ * (lam + 1)⁻¹) := by
      simp
    rw [hderiv]
    exact neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hmu1) (inv_ne_zero h1))
  · have hdet : (bil.blfReducedSystem (momentMatchingLeftTuple mu)
        (momentMatchingRightTuple lam (κ := 1))).E.det = (mu + 1)⁻¹ * (lam + 1)⁻¹ := by
      dsimp only [bil]
      rw [BilinearSystem.blfReducedSystem_E, canonicalComplexBilinearSystem_E_eq_one,
        Matrix.mul_one, Matrix.det_unique, Fin.default_eq_zero]
      simp only [Matrix.mul_apply, BilinearSystem.observabilityMatrix_apply,
        BilinearSystem.reachabilityMatrix_apply, momentMatchingLeftTuple_apply,
        momentMatchingRightTuple_apply, Fin.val_zero, zero_add, descendingMultiples_one,
        BilinearSystem.observabilityVec_singleton, BilinearSystem.reachabilityVec_singleton,
        BilinearSystem.resolvent_def, canonicalComplexBilinearSystem_E_eq_one,
        canonicalComplexBilinearSystem_pencil_inv mu hmu1 hmu2,
        canonicalComplexBilinearSystem_pencil_inv lam h1 h2]
      simp [canonicalComplexBilinearSystem, Matrix.vecMul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    rw [hdet]
    exact (mul_ne_zero (inv_ne_zero hmu1) (inv_ne_zero h1)).isUnit

/-- Multi-generator non-vacuity theorem: `canonicalComplexBilinearSystem` together with
$\Lambda = \mathrm{diag}(i, 2i)$ and $M = \mathrm{diag}(-i, -2i)$ satisfies all standing hypotheses
of Section 3.4 (Theorems 5 and 6) of `arXiv:2311.06125v2`. -/
theorem canonicalComplexBilinearSystem_multi_nonvacuity :
    let bil := canonicalComplexBilinearSystem
    let lam : Fin 2 → ℂ := ![Complex.I, 2 * Complex.I]
    let mu : Fin 2 → ℂ := ![-Complex.I, -2 * Complex.I]
    bil.E = 1 ∧ bil.N ≠ 0 ∧ (∀ i : Fin 2, (bil.A i i).re < 0) ∧
      (∀ j : Fin 2, (lam j).re = 0) ∧ lam 0 ≠ lam 1 ∧
      (∀ i : Fin 2, (mu i).re = 0) ∧ mu 0 ≠ mu 1 ∧
      (∀ (j : Fin 2) (k : ℕ), k ≠ 0 →
        IsUnit ((((k : ℕ) : ℂ) * lam j) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det) ∧
      (∀ i : Fin 2, IsUnit ((mu i) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bil.A).det) ∧
      (∀ (i j : Fin 2) (k : ℕ), k ≠ 0 → ((k : ℕ) : ℂ) * lam j - mu i ≠ 0) ∧
      (∀ (j x : Fin 2), 0 < (ofScalars ℂ (fun k ↦ bil.phiCoeff (lam j) 1 k x)).radius) := by
  intro bil lam mu
  obtain ⟨h1, h2, h21, h22, hmu1, hmu2⟩ := canon_imag_res_ne_zero
  have h41 : 2 * (2 * Complex.I) + 1 ≠ 0 := by
    have h4 : (2 : ℂ) * (2 * Complex.I) + 1 = ((4 : ℕ) : ℂ) * Complex.I + (1 : ℝ) := by
      simp; ring
    rw [h4]
    exact canon_nat_mul_I_add_pos_ne_zero 4 1 one_pos
  have h42 : 2 * (2 * Complex.I) + 2 ≠ 0 := by
    have h4 : (2 : ℂ) * (2 * Complex.I) + 2 = ((4 : ℕ) : ℂ) * Complex.I + (2 : ℝ) := by
      simp; ring
    rw [h4]
    exact canon_nat_mul_I_add_pos_ne_zero 4 2 two_pos
  refine ⟨canonicalComplexBilinearSystem_E_eq_one, canonicalComplexBilinearSystem_N_ne_zero,
    canonicalComplexBilinearSystem_hurwitz, fun j ↦ by fin_cases j <;> simp [lam], ?_,
    fun i ↦ by fin_cases i <;> simp [mu], ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have him := congrArg Complex.im h
    norm_num [lam] at him
  · intro h
    have him := congrArg Complex.im h
    norm_num [mu] at him
  · intro j k _
    fin_cases j
    · exact canonicalComplexBilinearSystem_pencil_isUnit _
        (by simpa [lam] using canon_nat_mul_I_add_pos_ne_zero k 1 one_pos)
        (by simpa [lam] using canon_nat_mul_I_add_pos_ne_zero k 2 two_pos)
    · have hcast : ((k : ℕ) : ℂ) * (2 * Complex.I) = (((2 * k : ℕ) : ℂ) * Complex.I) := by
        push_cast; ring
      have hp := canonicalComplexBilinearSystem_pencil_isUnit
        (((2 * k : ℕ) : ℂ) * Complex.I)
        (canon_nat_mul_I_add_pos_ne_zero (2 * k) 1 one_pos)
        (canon_nat_mul_I_add_pos_ne_zero (2 * k) 2 two_pos)
      rw [← hcast] at hp
      exact hp
  · intro i
    fin_cases i
    · exact canonicalComplexBilinearSystem_pencil_isUnit _ hmu1 hmu2
    · exact canonicalComplexBilinearSystem_pencil_isUnit _
        (by simpa [mu] using canon_imag_add_pos_ne_zero (-2) 1 one_pos)
        (by simpa [mu] using canon_imag_add_pos_ne_zero (-2) 2 two_pos)
  · intro i j k _ h
    have him := congrArg Complex.im h
    fin_cases i <;> fin_cases j <;>
      · simp [lam, mu] at him
        linarith [Nat.cast_nonneg (α := ℝ) k]
  · intro j x
    have htop : (ofScalars ℂ (fun k ↦ bil.phiCoeff (lam j) 1 k x)).radius = ⊤ := by
      refine canon_ofScalars_radius_eq_top_of_eventually_zero (M := 3) fun k hk ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      fin_cases j
      · exact congrFun
          (canonicalComplexBilinearSystem_phiCoeff_ge_three Complex.I 1 h1 h2 h21 h22 m) x
      · exact congrFun
          (canonicalComplexBilinearSystem_phiCoeff_ge_three (2 * Complex.I) 1
            h21 h22 h41 h42 m) x
    rw [htop]
    exact ENNReal.zero_lt_top

end

end Papers.arxiv_2311_06125
