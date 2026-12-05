module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Parhizkar, Victor Galitski, "A
   Generic Topological Criterion for Flat Bands in Two Dimensions", arXiv:2301.00824 (v2),
   https://arxiv.org/abs/2301.00824, DOI: https://doi.org/10.1103/PhysRevB.110.L121111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00824.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Dirac Clifford Algebra, Unitary Mapping $\Omega$, and Chiral Symmetries

Establishes the Pauli and $4 \times 4$ Dirac Clifford algebra relations, unitarity of $\Omega$,
exact operator and Lagrangian equivalence between the bilayer moiré Hamiltonian $h(\mathbf{r})$
and $(2+1)$D Dirac fermions coupled to chiral and spin gauge potentials $\mathcal{A}_\mu,
\mathcal{S}_\mu$, the non-Abelian field strength commutator $[D_\mu, D_\nu]$, the three chiral
symmetry criteria, the $(2+0)$D chiral action decomposition, $\{\slashed{D}_{2D}, \Gamma\}$, and
the general spectral pairing theorem.

## Main declarations

- `pauliX_conjTranspose`, `pauliX_mul_pauliX`, `pauliX_mul_pauliY`, etc.: Pauli algebra.
- `omegaMat_conjTranspose_mul_self`, `omegaMat_mem_unitaryGroup`: Unitarity of $\Omega$.
- `gamma0_mul_gamma0`, `gamma5_eq_volume`, `gammaChiral_mul_gammaChiral`, etc.: Clifford algebra.
- `chiralProj_idem`, `spinChiralProj_idem`, `chiralRotGamma_eq_exp`, `chiralRotGamma_two_pi`:
  Chiral projections and $2\pi$ chiral rotation.
- `omegaMat_conj_kineticX`, `omegaMat_conj_bilayerPotential`, `omegaMat_bilayerHamiltonianOp`,
  `bilayer_lagrangianDensity_eq`: Bilayer-to-Dirac unitary equivalence (Eqs. (1)–(5)).
- `covDeriv_comm`: Non-Abelian field strength commutator $[D_\mu, D_\nu]\psi$.
- `diracLagrangian3D_chiralGamma5_invariant`, `diracLagrangian2D_chiral_decomp`,
  `diracOp2D_anticomm_gammaChiral`, `spectralPairingEquiv`, `ker_chiral_isCompl`: Chiral
  symmetries, $(2+0)$D chiral decomposition, $\{\slashed{D}_{2D}, \Gamma\}$, and spectral pairing.

## Source correspondence

- `main.tex` (`arXiv:2301.00824v2`), Eqs. (1)–(6), (8)–(10), (15), and lines 152–248, 326.
-/

public section

namespace Papers.arxiv_2301_00824

open Complex Real Matrix

/-! ### Pauli Matrix Algebra & $2 \times 2$ Block Matrix Calculus -/

private theorem ext_fin2 {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

@[simp] theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  apply ext_fin2 <;> simp [conjTranspose_apply]
@[simp] theorem pauliY_conjTranspose : pauliYᴴ = pauliY := by
  apply ext_fin2 <;> simp [conjTranspose_apply]
@[simp] theorem pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  apply ext_fin2 <;> simp [conjTranspose_apply]
@[simp] theorem pauliX_mul_pauliX : pauliX * pauliX = 1 := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]
@[simp] theorem pauliY_mul_pauliY : pauliY * pauliY = 1 := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]
@[simp] theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]
@[simp] theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]
@[simp] theorem pauliY_mul_pauliX : pauliY * pauliX = -Complex.I • pauliZ := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]
@[simp] theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]
@[simp] theorem pauliZ_mul_pauliY : pauliZ * pauliY = -Complex.I • pauliX := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]
@[simp] theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]
@[simp] theorem pauliX_mul_pauliZ : pauliX * pauliZ = -Complex.I • pauliY := by
  apply ext_fin2 <;> simp [Matrix.mul_apply]

private theorem block2x2_zero : block2x2 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private theorem block2x2_one : block2x2 1 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private theorem block2x2_add (A B C D A' B' C' D' : Matrix (Fin 2) (Fin 2) ℂ) :
    block2x2 A B C D + block2x2 A' B' C' D' = block2x2 (A + A') (B + B') (C + C') (D + D') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private theorem block2x2_sub (A B C D A' B' C' D' : Matrix (Fin 2) (Fin 2) ℂ) :
    block2x2 A B C D - block2x2 A' B' C' D' = block2x2 (A - A') (B - B') (C - C') (D - D') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private theorem block2x2_neg (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    -block2x2 A B C D = block2x2 (-A) (-B) (-C) (-D) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private theorem block2x2_smul (c : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    c • block2x2 A B C D = block2x2 (c • A) (c • B) (c • C) (c • D) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private theorem block2x2_conjTranspose (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (block2x2 A B C D)ᴴ = block2x2 Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
private theorem block2x2_mul (A B C D A' B' C' D' : Matrix (Fin 2) (Fin 2) ℂ) :
    block2x2 A B C D * block2x2 A' B' C' D' =
      block2x2 (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private theorem block2x2_eq_zero_iff {A B C D : Matrix (Fin 2) (Fin 2) ℂ} :
    block2x2 A B C D = 0 ↔ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB, hC, hD⟩ ↦ by simp [hA, hB, hC, hD, block2x2_zero]⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    first
    | simpa using congr_fun (congr_fun h 0) 0 | simpa using congr_fun (congr_fun h 0) 1
    | simpa using congr_fun (congr_fun h 1) 0 | simpa using congr_fun (congr_fun h 1) 1
    | simpa using congr_fun (congr_fun h 0) 2 | simpa using congr_fun (congr_fun h 0) 3
    | simpa using congr_fun (congr_fun h 1) 2 | simpa using congr_fun (congr_fun h 1) 3
    | simpa using congr_fun (congr_fun h 2) 0 | simpa using congr_fun (congr_fun h 2) 1
    | simpa using congr_fun (congr_fun h 3) 0 | simpa using congr_fun (congr_fun h 3) 1
    | simpa using congr_fun (congr_fun h 2) 2 | simpa using congr_fun (congr_fun h 2) 3
    | simpa using congr_fun (congr_fun h 3) 2 | simpa using congr_fun (congr_fun h 3) 3

/-! ### Unitarity of $\Omega$ -/

private theorem inv_sqrt2_sq :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private theorem omegaMat_conjTranspose_eq :
    omegaMatᴴ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • block2x2 (-1) pauliZ 1 pauliZ := by
  rw [omegaMat_def, conjTranspose_smul, block2x2_conjTranspose]; simp [conjTranspose_one]

/-- $\Omega^\dagger \Omega = I_4$. -/
@[simp] theorem omegaMat_conjTranspose_mul_self : omegaMatᴴ * omegaMat = 1 := by
  rw [omegaMat_conjTranspose_eq, omegaMat_def, smul_mul_smul_comm, inv_sqrt2_sq, block2x2_mul]
  have h00 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) + pauliZ * pauliZ = (2 : ℂ) • 1 := by
    simp [two_smul]
  have h11 : (1 : Matrix (Fin 2) (Fin 2) ℂ) * 1 + pauliZ * pauliZ = (2 : ℂ) • 1 := by
    simp [two_smul]
  rw [h00, h11]; simp [block2x2_smul, smul_smul, block2x2_one]

/-- $\Omega \Omega^\dagger = I_4$. -/
@[simp] theorem omegaMat_mul_conjTranspose_self : omegaMat * omegaMatᴴ = 1 := by
  rw [omegaMat_conjTranspose_eq, omegaMat_def, smul_mul_smul_comm, inv_sqrt2_sq, block2x2_mul]
  have h00 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) + 1 * 1 = (2 : ℂ) • 1 := by simp [two_smul]
  have h11 : pauliZ * pauliZ + pauliZ * pauliZ = (2 : ℂ) • 1 := by simp [two_smul]
  rw [h00, h11]; simp [block2x2_smul, smul_smul, block2x2_one]

/-- $\Omega$ belongs to the $4 \times 4$ complex unitary group $U(4)$. -/
theorem omegaMat_mem_unitaryGroup : omegaMat ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; exact omegaMat_mul_conjTranspose_self

/-! ### Clifford Algebra & Composite Chiral Generator $\Gamma$ -/

@[simp] theorem gamma0_mul_gamma0 : gamma0 * gamma0 = 1 := by
  rw [gamma0_def, block2x2_mul]; simp [block2x2_one]
@[simp] theorem gamma1_mul_gamma1 : gamma1 * gamma1 = -1 := by
  rw [gamma1_def, block2x2_mul]; simp [← block2x2_one, block2x2_neg]
@[simp] theorem gamma2_mul_gamma2 : gamma2 * gamma2 = -1 := by
  rw [gamma2_def, block2x2_mul]; simp [← block2x2_one, block2x2_neg]
@[simp] theorem gamma3_mul_gamma3 : gamma3 * gamma3 = -1 := by
  rw [gamma3_def, block2x2_mul]; simp [← block2x2_one, block2x2_neg]
@[simp] theorem gamma5_mul_gamma5 : gamma5 * gamma5 = 1 := by
  rw [gamma5_def, block2x2_mul]; simp [block2x2_one]

theorem gamma0_mul_gamma1_add : gamma0 * gamma1 + gamma1 * gamma0 = 0 := by
  rw [gamma0_def, gamma1_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma0_mul_gamma2_add : gamma0 * gamma2 + gamma2 * gamma0 = 0 := by
  rw [gamma0_def, gamma2_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma0_mul_gamma3_add : gamma0 * gamma3 + gamma3 * gamma0 = 0 := by
  rw [gamma0_def, gamma3_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma1_mul_gamma2_add : gamma1 * gamma2 + gamma2 * gamma1 = 0 := by
  rw [gamma1_def, gamma2_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma1_mul_gamma3_add : gamma1 * gamma3 + gamma3 * gamma1 = 0 := by
  rw [gamma1_def, gamma3_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma2_mul_gamma3_add : gamma2 * gamma3 + gamma3 * gamma2 = 0 := by
  rw [gamma2_def, gamma3_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma0_mul_gamma5_add : gamma0 * gamma5 + gamma5 * gamma0 = 0 := by
  rw [gamma0_def, gamma5_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma1_mul_gamma5_add : gamma1 * gamma5 + gamma5 * gamma1 = 0 := by
  rw [gamma1_def, gamma5_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma2_mul_gamma5_add : gamma2 * gamma5 + gamma5 * gamma2 = 0 := by
  rw [gamma2_def, gamma5_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]
theorem gamma3_mul_gamma5_add : gamma3 * gamma5 + gamma5 * gamma3 = 0 := by
  rw [gamma3_def, gamma5_def, block2x2_mul, block2x2_mul, block2x2_add]; simp [block2x2_zero]

@[simp] theorem gamma0_conjTranspose : gamma0ᴴ = gamma0 := by
  rw [gamma0_def, block2x2_conjTranspose]; simp
@[simp] theorem gamma1_conjTranspose : gamma1ᴴ = -gamma1 := by
  rw [gamma1_def, block2x2_conjTranspose, block2x2_neg]; simp
@[simp] theorem gamma2_conjTranspose : gamma2ᴴ = -gamma2 := by
  rw [gamma2_def, block2x2_conjTranspose, block2x2_neg]; simp
@[simp] theorem gamma3_conjTranspose : gamma3ᴴ = -gamma3 := by
  rw [gamma3_def, block2x2_conjTranspose, block2x2_neg]; simp
@[simp] theorem gamma5_conjTranspose : gamma5ᴴ = gamma5 := by
  rw [gamma5_def, block2x2_conjTranspose]; simp

/-- Volume element identity $\gamma_5 = i \gamma^0 \gamma^1 \gamma^2 \gamma_3$. -/
theorem gamma5_eq_volume : gamma5 = Complex.I • (gamma0 * gamma1 * gamma2 * gamma3) := by
  rw [gamma5_def, gamma0_def, gamma1_def, gamma2_def, gamma3_def,
    block2x2_mul, block2x2_mul, block2x2_mul, block2x2_smul]
  simp [smul_smul, Complex.I_mul_I]

/-- Explicit block form $\Gamma = \gamma^0 \gamma_3 \gamma_5 = I_2 \otimes \sigma^z$. -/
theorem gammaChiral_eq_block : gammaChiral = block2x2 pauliZ 0 0 pauliZ := by
  rw [gammaChiral_def, gamma0_def, gamma3_def, gamma5_def, block2x2_mul, block2x2_mul]; simp

@[simp] theorem gammaChiral_mul_gammaChiral : gammaChiral * gammaChiral = 1 := by
  rw [gammaChiral_eq_block, block2x2_mul]; simp [block2x2_one]
@[simp] theorem gammaChiral_conjTranspose : gammaChiralᴴ = gammaChiral := by
  rw [gammaChiral_eq_block, block2x2_conjTranspose]; simp

theorem gammaChiral_comm_gamma5 : gammaChiral * gamma5 = gamma5 * gammaChiral := by
  rw [gammaChiral_eq_block, gamma5_def, block2x2_mul, block2x2_mul]; simp
theorem gammaChiral_comm_i_gamma3 :
    gammaChiral * (Complex.I • gamma3) = (Complex.I • gamma3) * gammaChiral := by
  rw [gammaChiral_eq_block, gamma3_def, block2x2_smul, block2x2_mul, block2x2_mul]; simp
theorem gamma0_comm_gammaChiral : gamma0 * gammaChiral = gammaChiral * gamma0 := by
  rw [gamma0_def, gammaChiral_eq_block, block2x2_mul, block2x2_mul]; simp
theorem gamma1_mul_gammaChiral_add : gamma1 * gammaChiral + gammaChiral * gamma1 = 0 := by
  rw [gamma1_def, gammaChiral_eq_block, block2x2_mul, block2x2_mul, block2x2_add]
  simp [block2x2_zero]
theorem gamma2_mul_gammaChiral_add : gamma2 * gammaChiral + gammaChiral * gamma2 = 0 := by
  rw [gamma2_def, gammaChiral_eq_block, block2x2_mul, block2x2_mul, block2x2_add]
  simp [block2x2_zero]

/-! ### Chiral Projections & Chiral Rotations -/

private theorem sign_sq_complex {s : ℤ} (hs : s = 1 ∨ s = -1) : (s : ℂ) * (s : ℂ) = 1 := by
  rcases hs with rfl | rfl <;> norm_num

private theorem i_gamma3_mul_self : (Complex.I • gamma3) * (Complex.I • gamma3) = 1 := by
  rw [smul_mul_smul_comm, gamma3_mul_gamma3, Complex.I_mul_I, neg_one_smul, neg_neg]

private theorem i_gamma3_conjTranspose : (Complex.I • gamma3)ᴴ = Complex.I • gamma3 := by
  rw [conjTranspose_smul, gamma3_conjTranspose, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg, neg_neg]

private theorem invol_proj_idem_half {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M * M = 1)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s : ℂ) • M)) *
      (((2 : ℂ)⁻¹) • (1 + (s : ℂ) • M)) =
    ((2 : ℂ)⁻¹) • (1 + (s : ℂ) • M) := by
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one,
    smul_mul_smul_comm, sign_sq_complex hs, hM, one_smul]
  have h : (1 : Matrix (Fin 4) (Fin 4) ℂ) + 1 * (s : ℂ) • M + ((s : ℂ) • M + 1) =
      (2 : ℂ) • (1 + (s : ℂ) • M) := by rw [one_mul, two_smul]; abel
  rw [h, smul_smul]; norm_num

private theorem invol_proj_orth_half {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M * M = 1)
    {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (hne : s ≠ s') :
    (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s : ℂ) • M)) *
      (((2 : ℂ)⁻¹) • (1 + (s' : ℂ) • M)) = 0 := by
  have hss' : s' = -s := by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp_all
  subst hss'
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, smul_mul_smul_comm,
    Int.cast_neg, mul_neg, sign_sq_complex hs, hM, neg_one_smul, neg_smul]
  have h0 : (1 : Matrix (Fin 4) (Fin 4) ℂ) + 1 * -((s : ℂ) • M) + ((s : ℂ) • M + -1) = 0 := by
    rw [one_mul]; abel
  rw [h0, smul_zero]

private theorem invol_proj_compl_half (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((1 : ℤ) : ℂ) • M) +
      ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((-1 : ℤ) : ℂ) • M) = 1 := by
  rw [← smul_add]; simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]
  have h2 : (1 : Matrix (Fin 4) (Fin 4) ℂ) + M + (1 + -M) = (2 : ℂ) • 1 := by rw [two_smul]; abel
  rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Idempotence $P_s^2 = P_s$ for $s \in \{-1, 1\}$. -/
theorem chiralProj_idem {s : ℤ} (hs : s = 1 ∨ s = -1) :
    chiralProj s * chiralProj s = chiralProj s := by
  rw [chiralProj_def]; exact invol_proj_idem_half gamma5_mul_gamma5 hs

/-- Hermiticity $P_s^\dagger = P_s$. -/
@[simp] theorem chiralProj_conjTranspose (s : ℤ) : (chiralProj s)ᴴ = chiralProj s := by
  rw [chiralProj_def, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
    conjTranspose_smul, gamma5_conjTranspose]; simp

/-- Orthogonality $P_+ P_- = 0$. -/
@[simp] theorem chiralProj_orth_one_neg_one : chiralProj 1 * chiralProj (-1) = 0 := by
  rw [chiralProj_def, chiralProj_def]
  exact invol_proj_orth_half gamma5_mul_gamma5 (Or.inl rfl) (Or.inr rfl) (by decide)

/-- Orthogonality $P_- P_+ = 0$. -/
@[simp] theorem chiralProj_orth_neg_one_one : chiralProj (-1) * chiralProj 1 = 0 := by
  rw [chiralProj_def, chiralProj_def]
  exact invol_proj_orth_half gamma5_mul_gamma5 (Or.inr rfl) (Or.inl rfl) (by decide)

/-- Completeness $P_+ + P_- = I_4$. -/
@[simp] theorem chiralProj_add_compl : chiralProj 1 + chiralProj (-1) = 1 := by
  rw [chiralProj_def, chiralProj_def]; exact invol_proj_compl_half gamma5

private theorem spinChiralProj_eq_prod (s3 sG : ℤ) :
    spinChiralProj s3 sG =
      (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3 : ℂ) • (Complex.I • gamma3))) *
        (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG : ℂ) • gammaChiral)) := by
  rw [spinChiralProj_def, smul_mul_smul_comm]; norm_num

private theorem proj3_comm_projG (s3 sG : ℤ) :
    (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG : ℂ) • gammaChiral)) *
      (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3 : ℂ) • (Complex.I • gamma3))) =
    (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3 : ℂ) • (Complex.I • gamma3))) *
      (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG : ℂ) • gammaChiral)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, add_mul, mul_add, mul_add, add_mul, mul_add,
    mul_add, one_mul, mul_one, one_mul, mul_one, one_mul,
    smul_mul_smul_comm, smul_mul_smul_comm, gammaChiral_comm_i_gamma3, mul_comm (sG : ℂ)]
  congr 1; abel

private theorem proj_prod_mul (s3 sG s3' sG' : ℤ) :
    spinChiralProj s3 sG * spinChiralProj s3' sG' =
      ((((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3 : ℂ) • (Complex.I • gamma3))) *
        (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3' : ℂ) • (Complex.I • gamma3)))) *
      ((((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG : ℂ) • gammaChiral)) *
        (((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG' : ℂ) • gammaChiral))) := by
  rw [spinChiralProj_eq_prod, spinChiralProj_eq_prod]
  let A := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3 : ℂ) • (Complex.I • gamma3))
  let B := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG : ℂ) • gammaChiral)
  let C := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (s3' : ℂ) • (Complex.I • gamma3))
  let D := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (sG' : ℂ) • gammaChiral)
  have hBC : B * C = C * B := proj3_comm_projG s3' sG
  change (A * B) * (C * D) = (A * C) * (B * D)
  calc (A * B) * (C * D) = A * (B * C) * D := by simp only [mul_assoc]
    _ = A * (C * B) * D := by rw [hBC]
    _ = (A * C) * (B * D) := by simp only [mul_assoc]

/-- Idempotence $P_{s_3, s_\Gamma}^2 = P_{s_3, s_\Gamma}$ for $s_3, s_\Gamma \in \{-1, 1\}$. -/
theorem spinChiralProj_idem {s3 sG : ℤ} (h3 : s3 = 1 ∨ s3 = -1) (hG : sG = 1 ∨ sG = -1) :
    spinChiralProj s3 sG * spinChiralProj s3 sG = spinChiralProj s3 sG := by
  rw [proj_prod_mul, invol_proj_idem_half i_gamma3_mul_self h3,
    invol_proj_idem_half gammaChiral_mul_gammaChiral hG, ← spinChiralProj_eq_prod]

/-- Hermiticity $P_{s_3, s_\Gamma}^\dagger = P_{s_3, s_\Gamma}$. -/
@[simp] theorem spinChiralProj_conjTranspose (s3 sG : ℤ) :
    (spinChiralProj s3 sG)ᴴ = spinChiralProj s3 sG := by
  rw [spinChiralProj_eq_prod, conjTranspose_mul, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_add, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    conjTranspose_smul, i_gamma3_conjTranspose, gammaChiral_conjTranspose]
  simp only [Complex.star_def, map_inv₀, map_ofNat, map_intCast]; exact proj3_comm_projG s3 sG

/-- Mutual orthogonality $P_{s_3, s_\Gamma} P_{s_3', s_\Gamma'} = 0$ for
$(s_3, s_\Gamma) \neq (s_3', s_\Gamma')$. -/
theorem spinChiralProj_orth {s3 sG s3' sG' : ℤ}
    (h3 : s3 = 1 ∨ s3 = -1) (hG : sG = 1 ∨ sG = -1)
    (h3' : s3' = 1 ∨ s3' = -1) (hG' : sG' = 1 ∨ sG' = -1)
    (hne : (s3, sG) ≠ (s3', sG')) :
    spinChiralProj s3 sG * spinChiralProj s3' sG' = 0 := by
  rw [proj_prod_mul]
  by_cases h3eq : s3 = s3'
  · rw [invol_proj_orth_half gammaChiral_mul_gammaChiral hG hG' (fun h ↦ hne (Prod.ext h3eq h)),
      mul_zero]
  · rw [invol_proj_orth_half i_gamma3_mul_self h3 h3' h3eq, zero_mul]

/-- Completeness
$\sum_{s_3 \in \{-1, 1\}} \sum_{s_\Gamma \in \{-1, 1\}} P_{s_3, s_\Gamma} = I_4$. -/
theorem spinChiralProj_compl :
    spinChiralProj 1 1 + spinChiralProj 1 (-1) +
      spinChiralProj (-1) 1 + spinChiralProj (-1) (-1) = 1 := by
  rw [spinChiralProj_eq_prod, spinChiralProj_eq_prod, spinChiralProj_eq_prod,
    spinChiralProj_eq_prod, add_assoc, ← mul_add, ← mul_add, invol_proj_compl_half gammaChiral,
    mul_one, mul_one, invol_proj_compl_half (Complex.I • gamma3)]

/-- Chiral rotation $R_M(\alpha) = \cos\alpha \, I_4 + i\sin\alpha \, M$ generated by an
involution $M^2 = I_4$. -/
noncomputable def chiralRot (M : Matrix (Fin 4) (Fin 4) ℂ) (α : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (Real.cos α : ℂ) • 1 + (Complex.I * Real.sin α) • M

theorem chiralRot_def (M : Matrix (Fin 4) (Fin 4) ℂ) (α : ℝ) :
    chiralRot M α = (Real.cos α : ℂ) • 1 + (Complex.I * Real.sin α) • M := by
  unfold chiralRot; rfl

@[simp] theorem chiralRot_apply (M : Matrix (Fin 4) (Fin 4) ℂ) (α : ℝ) (i j : Fin 4) :
    chiralRot M α i j = ((Real.cos α : ℂ) • 1 + (Complex.I * Real.sin α) • M) i j := by
  simp [chiralRot]

/-- Composite chiral rotation $e^{i\alpha\Gamma} = \cos\alpha \, I_4 + i\sin\alpha \, \Gamma$. -/
noncomputable def chiralRotGamma (α : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  chiralRot gammaChiral α

theorem chiralRotGamma_def (α : ℝ) : chiralRotGamma α = chiralRot gammaChiral α := by
  unfold chiralRotGamma; rfl

@[simp] theorem chiralRotGamma_apply (α : ℝ) (i j : Fin 4) :
    chiralRotGamma α i j = chiralRot gammaChiral α i j := by
  simp [chiralRotGamma]

private theorem exp_smul_idempotent {P : Matrix (Fin 4) (Fin 4) ℂ} (hP : P * P = P) (c : ℂ) :
    NormedSpace.exp (c • P) = (1 - P) + NormedSpace.exp c • P := by
  have hpow : ∀ n : ℕ, (c • P) ^ (n + 1) = c ^ (n + 1) • P := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, smul_mul_smul_comm, hP, ← pow_succ]
  have hterm :
      (fun n : ℕ ↦ (Nat.factorial (n + 1) : ℚ)⁻¹ • ((c • P) ^ (n + 1))) =
        fun n : ℕ ↦ ((Nat.factorial (n + 1) : ℚ)⁻¹ • (c ^ (n + 1))) • P := by
    ext n; rw [hpow n, smul_assoc]
  have hsum1 : Summable fun n : ℕ ↦ (Nat.factorial (n + 1) : ℚ)⁻¹ • (c ^ (n + 1)) :=
    (NormedSpace.expSeries_summable' c).comp_injective (add_left_injective 1)
  have hsumP : Summable fun n : ℕ ↦ (Nat.factorial n : ℚ)⁻¹ • ((c • P) ^ n) := by
    rw [← summable_nat_add_iff 1, hterm]; exact hsum1.smul_const P
  rw [NormedSpace.exp_eq_tsum ℚ]; dsimp only
  rw [hsumP.tsum_eq_zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  have hts :
      (∑' n : ℕ, ((Nat.factorial (n + 1) : ℚ)⁻¹ • (c ^ (n + 1))) • P) =
        (∑' n : ℕ, (Nat.factorial (n + 1) : ℚ)⁻¹ • (c ^ (n + 1))) • P :=
    ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) P).map_tsum hsum1).symm
  rw [hterm, hts]
  have hexp_c :
      NormedSpace.exp c = 1 + ∑' n : ℕ, (Nat.factorial (n + 1) : ℚ)⁻¹ • (c ^ (n + 1)) := by
    rw [NormedSpace.exp_eq_tsum ℚ]; dsimp only
    rw [(NormedSpace.expSeries_summable' c).tsum_eq_zero_add]; simp
  rw [hexp_c, add_smul, one_smul]; abel

/-- Euler-type matrix exponential identity
$\exp(i\alpha M) = \cos\alpha \, I_4 + i\sin\alpha \, M$ for any involution $M^2 = I_4$. -/
theorem chiralRot_eq_exp {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M * M = 1) (α : ℝ) :
    chiralRot M α = NormedSpace.exp ((Complex.I * (α : ℂ)) • M) := by
  have hPp0 := invol_proj_idem_half hM (Or.inl rfl)
  have hPm0 := invol_proj_idem_half hM (Or.inr rfl)
  have hPpm0 := invol_proj_orth_half hM (Or.inl rfl) (Or.inr rfl) (by decide)
  have hPmp0 := invol_proj_orth_half hM (Or.inr rfl) (Or.inl rfl) (by decide)
  have hsumP0 := invol_proj_compl_half M
  generalize hPp_def : ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((1 : ℤ) : ℂ) • M) = Pp
  generalize hPm_def : ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + ((-1 : ℤ) : ℂ) • M) = Pm
  rw [hPp_def] at hPp0 hPpm0 hPmp0 hsumP0
  rw [hPm_def] at hPm0 hPpm0 hPmp0 hsumP0
  have hsubP : Pp - Pm = M := by
    rw [← hPp_def, ← hPm_def, ← smul_sub]
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    have h2 : (1 : Matrix (Fin 4) (Fin 4) ℂ) + M - (1 + -M) = (2 : ℂ) • M := by
      rw [two_smul]; abel
    rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hcomm : Commute ((Complex.I * (α : ℂ)) • Pp) ((-Complex.I * (α : ℂ)) • Pm) := by
    simp [Commute, SemiconjBy, hPpm0, hPmp0]
  have hdecomp :
      (Complex.I * (α : ℂ)) • M =
        (Complex.I * (α : ℂ)) • Pp + (-Complex.I * (α : ℂ)) • Pm := by
    rw [← hsubP, smul_sub, neg_mul, neg_smul, sub_eq_add_neg]
  rw [hdecomp]
  change chiralRot M α =
    NormedSpace.exp ((Complex.I * (α : ℂ)) • Pp + (-Complex.I * (α : ℂ)) • Pm)
  have h11 : (1 - Pp) * (1 - Pm) = 0 := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPpm0, sub_zero, sub_sub,
      add_comm Pm Pp, hsumP0, sub_self]
  have h12 : (1 - Pp) * Pm = Pm := by rw [sub_mul, one_mul, hPpm0, sub_zero]
  have h21 : Pp * (1 - Pm) = Pp := by rw [mul_sub, mul_one, hPpm0, sub_zero]
  rw [Matrix.exp_add_of_commute _ _ hcomm, exp_smul_idempotent hPp0, exp_smul_idempotent hPm0,
    add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    h11, h12, h21, hPpm0]
  simp only [smul_zero, zero_add, add_zero]
  rw [add_comm (NormedSpace.exp (-Complex.I * (α : ℂ)) • Pm)]
  have hcomb :
      NormedSpace.exp (Complex.I * (α : ℂ)) • Pp +
        NormedSpace.exp (-Complex.I * (α : ℂ)) • Pm =
      ((NormedSpace.exp (Complex.I * (α : ℂ)) + NormedSpace.exp (-Complex.I * (α : ℂ))) *
        (2 : ℂ)⁻¹) • 1 +
      ((NormedSpace.exp (Complex.I * (α : ℂ)) - NormedSpace.exp (-Complex.I * (α : ℂ))) *
        (2 : ℂ)⁻¹) • M := by
    rw [← hPp_def, ← hPm_def]
    ext i j
    simp only [Int.cast_one, Int.cast_neg, one_smul, neg_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  rw [hcomb, chiralRot_def, ← Complex.exp_eq_exp_ℂ]
  have h1 : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := mul_comm _ _
  have h2 : -Complex.I * (α : ℂ) = -(α : ℂ) * Complex.I := by ring
  have hcos :
      (Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (-Complex.I * (α : ℂ))) *
        (2 : ℂ)⁻¹ = (Real.cos α : ℂ) := by
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos]
    ring
  have hsin :
      (Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (-Complex.I * (α : ℂ))) *
        (2 : ℂ)⁻¹ = Complex.I * (Real.sin α : ℂ) := by
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_sin]
    ring
  rw [hcos, hsin]

/-- Matrix exponential formula $e^{i\alpha\Gamma} = \cos\alpha \, I_4 + i\sin\alpha \, \Gamma$. -/
theorem chiralRotGamma_eq_exp (α : ℝ) :
    chiralRotGamma α = NormedSpace.exp ((Complex.I * (α : ℂ)) • gammaChiral) :=
  chiralRot_eq_exp gammaChiral_mul_gammaChiral α

/-- Group multiplication law $R_M(\alpha) R_M(\beta) = R_M(\alpha + \beta)$ for $M^2 = I_4$. -/
theorem chiralRot_add {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : M * M = 1) (α β : ℝ) :
    chiralRot M α * chiralRot M β = chiralRot M (α + β) := by
  rw [chiralRot_def, chiralRot_def, chiralRot_def, add_mul, mul_add, mul_add,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    one_mul, mul_one, one_mul, hM, Real.cos_add, Real.sin_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_mul]
  have hc : ((Real.cos α : ℂ) * (Real.cos β : ℂ) - (Real.sin α : ℂ) * (Real.sin β : ℂ)) •
      (1 : Matrix (Fin 4) (Fin 4) ℂ) =
      ((Real.cos α : ℂ) * (Real.cos β : ℂ)) • 1 +
        ((Complex.I * (Real.sin α : ℂ)) * (Complex.I * (Real.sin β : ℂ))) • 1 := by
    rw [← add_smul]; congr 1
    linear_combination -(Real.sin α : ℂ) * (Real.sin β : ℂ) * Complex.I_mul_I
  have hs : (Complex.I * ((Real.sin α : ℂ) * (Real.cos β : ℂ) +
      (Real.cos α : ℂ) * (Real.sin β : ℂ))) • M =
      ((Real.cos α : ℂ) * (Complex.I * (Real.sin β : ℂ))) • M +
        ((Complex.I * (Real.sin α : ℂ)) * (Real.cos β : ℂ)) • M := by
    rw [← add_smul]; congr 1; ring
  rw [hc, hs]; abel

/-- Group multiplication law $e^{i\alpha\Gamma} e^{i\beta\Gamma} = e^{i(\alpha+\beta)\Gamma}$. -/
theorem chiralRotGamma_add (α β : ℝ) :
    chiralRotGamma α * chiralRotGamma β = chiralRotGamma (α + β) :=
  chiralRot_add gammaChiral_mul_gammaChiral α β

@[simp] theorem chiralRotGamma_zero : chiralRotGamma 0 = 1 := by
  simp [chiralRotGamma_def, chiralRot_def]

/-- $2\pi$ chiral rotation identity $e^{i 2\pi \Gamma} = I_4$. -/
@[simp] theorem chiralRotGamma_two_pi : chiralRotGamma (2 * Real.pi) = 1 := by
  simp [chiralRotGamma_def, chiralRot_def]

/-- Action of $2\pi$ chiral rotation on positive-chirality spinors:
$e^{i2\pi\Gamma}\psi_+ = \psi_+$. -/
theorem chiralRotGamma_two_pi_mulVec (ψ : Fin 4 → ℂ) :
    chiralRotGamma (2 * Real.pi) *ᵥ (chiralProj 1 *ᵥ ψ) = chiralProj 1 *ᵥ ψ := by simp

/-! ### Exact Unitary Equivalence of Bilayer Hamiltonian & $(2+1)$D Dirac Gauge Coupling -/

/-- Kinetic conjugation along $x$:
$\Omega (\sigma^x \otimes I_2) \Omega^\dagger = -\gamma^0\gamma^1$. -/
theorem omegaMat_conj_kineticX :
    omegaMat * block2x2 pauliX 0 0 pauliX * omegaMatᴴ = -(gamma0 * gamma1) := by
  rw [omegaMat_conjTranspose_eq, omegaMat_def, smul_mul_assoc, smul_mul_smul_comm,
    inv_sqrt2_sq, block2x2_mul, block2x2_mul, gamma0_def, gamma1_def, block2x2_mul, block2x2_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Kinetic conjugation along $y$:
$\Omega (\sigma^y \otimes I_2) \Omega^\dagger = -\gamma^0\gamma^2$. -/
theorem omegaMat_conj_kineticY :
    omegaMat * block2x2 pauliY 0 0 pauliY * omegaMatᴴ = -(gamma0 * gamma2) := by
  rw [omegaMat_conjTranspose_eq, omegaMat_def, smul_mul_assoc, smul_mul_smul_comm,
    inv_sqrt2_sq, block2x2_mul, block2x2_mul, gamma0_def, gamma2_def, block2x2_mul, block2x2_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Exact unitary conjugation of the bilayer interlayer tunneling matrix.
Note that `gamma3` in `Defs.lean` is the contravariant matrix $\gamma^3 = i\sigma^y \otimes \sigma^z
= -\gamma_{\mathrm{cov},3}$, accounting for the sign of the $\mathcal{S}_a$ terms. -/
theorem omegaMat_conj_bilayerPotential (v u ν K_D ω θ : ℝ) (hν : ν ≠ 0) (r : Plane) :
    omegaMat * bilayerPotentialMat v u K_D ω θ r * omegaMatᴴ =
      -((ν : ℂ) * (gaugeA1 u ν K_D ω θ r : ℂ)) • (gamma0 * gamma1 * gamma5) -
      ((ν : ℂ) * (gaugeA2 u ν K_D ω θ r : ℂ)) • (gamma0 * gamma2 * gamma5) +
      ((ν : ℂ) * (gaugeS1 u ν K_D ω θ r : ℂ)) • (gamma0 * gamma1 * (Complex.I • gamma3)) +
      ((ν : ℂ) * (gaugeS2 u ν K_D ω θ r : ℂ)) • (gamma0 * gamma2 * (Complex.I • gamma3)) -
      ((ν : ℂ) * (gaugeA0 v ν K_D ω θ r : ℂ)) • gamma5 -
      ((ν : ℂ) * (gaugeS0 v ν K_D ω θ r : ℂ)) • (Complex.I • gamma3) := by
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have h2νC : (2 : ℂ) * (ν : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hνC
  have hA0 : (ν : ℂ) * (gaugeA0 v ν K_D ω θ r : ℂ) =
      -(v : ℂ) * ((tunnelingV K_D ω θ r).re : ℂ) := by
    rw [gaugeA0_def]; push_cast; field_simp [hνC]
  have hS0 : (ν : ℂ) * (gaugeS0 v ν K_D ω θ r : ℂ) =
      (v : ℂ) * ((tunnelingV K_D ω θ r).im : ℂ) := by
    rw [gaugeS0_def]; push_cast; field_simp [hνC]
  have hA1 : (ν : ℂ) * (gaugeA1 u ν K_D ω θ r : ℂ) =
      (2 : ℂ)⁻¹ * (u : ℂ) * ((tunnelingU K_D ω θ r + tunnelingU K_D ω θ (-r)).re : ℂ) := by
    rw [gaugeA1_def]; push_cast; field_simp [hνC, h2νC]
  have hA2 : (ν : ℂ) * (gaugeA2 u ν K_D ω θ r : ℂ) =
      (2 : ℂ)⁻¹ * (u : ℂ) * ((tunnelingU K_D ω θ r + tunnelingU K_D ω θ (-r)).im : ℂ) := by
    rw [gaugeA2_def]; push_cast; field_simp [hνC, h2νC]
  have hS1 : (ν : ℂ) * (gaugeS1 u ν K_D ω θ r : ℂ) =
      (2 : ℂ)⁻¹ * (u : ℂ) * ((tunnelingU K_D ω θ r - tunnelingU K_D ω θ (-r)).im : ℂ) := by
    rw [gaugeS1_def]; push_cast; field_simp [hνC, h2νC]
  have hS2 : (ν : ℂ) * (gaugeS2 u ν K_D ω θ r : ℂ) =
      (2 : ℂ)⁻¹ * (u : ℂ) * ((tunnelingU K_D ω θ (-r) - tunnelingU K_D ω θ r).re : ℂ) := by
    rw [gaugeS2_def]; push_cast; field_simp [hνC, h2νC]
  rw [omegaMat_conjTranspose_eq, omegaMat_def, bilayerPotentialMat_def,
    gamma0_def, gamma1_def, gamma2_def, gamma3_def, gamma5_def,
    smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul, inv_sqrt2_sq]
  simp only [mul_smul_comm, block2x2_mul, block2x2_smul,
    block2x2_add, block2x2_sub]
  rw [hA0, hS0, hA1, hA2, hS1, hS2]
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring)

/-- Spatial partial derivative $\partial_1 \psi(\mathbf{r})$ along $\hat{x}$. -/
noncomputable def partialX (ψ : Plane → (Fin 4 → ℂ)) (r : Plane) : Fin 4 → ℂ :=
  fderiv ℝ ψ r (mkPlane 1 0)

theorem partialX_def (ψ : Plane → (Fin 4 → ℂ)) (r : Plane) :
    partialX ψ r = fderiv ℝ ψ r (mkPlane 1 0) := by unfold partialX; rfl

/-- Spatial partial derivative $\partial_2 \psi(\mathbf{r})$ along $\hat{y}$. -/
noncomputable def partialY (ψ : Plane → (Fin 4 → ℂ)) (r : Plane) : Fin 4 → ℂ :=
  fderiv ℝ ψ r (mkPlane 0 1)

theorem partialY_def (ψ : Plane → (Fin 4 → ℂ)) (r : Plane) :
    partialY ψ r = fderiv ℝ ψ r (mkPlane 0 1) := by unfold partialY; rfl

/-- Dirac adjoint $\bar{\psi} = \psi^\dagger \gamma^0$. -/
def diracAdj (ψ : Fin 4 → ℂ) : Fin 4 → ℂ := star ψ ᵥ* gamma0

theorem diracAdj_def (ψ : Fin 4 → ℂ) : diracAdj ψ = star ψ ᵥ* gamma0 := by unfold diracAdj; rfl

/-- Bilayer moiré continuum Hamiltonian operator $h(\mathbf{r})\psi$. -/
noncomputable def bilayerHamiltonianOp (ν v u K_D ω θ : ℝ)
    (ψ : Plane → (Fin 4 → ℂ)) (r : Plane) : Fin 4 → ℂ :=
  (-Complex.I * (ν : ℂ)) •
      (block2x2 pauliX 0 0 pauliX *ᵥ partialX ψ r +
        block2x2 pauliY 0 0 pauliY *ᵥ partialY ψ r) +
    bilayerPotentialMat v u K_D ω θ r *ᵥ ψ r

theorem bilayerHamiltonianOp_def (ν v u K_D ω θ : ℝ)
    (ψ : Plane → (Fin 4 → ℂ)) (r : Plane) :
    bilayerHamiltonianOp ν v u K_D ω θ ψ r =
      (-Complex.I * (ν : ℂ)) •
          (block2x2 pauliX 0 0 pauliX *ᵥ partialX ψ r +
            block2x2 pauliY 0 0 pauliY *ᵥ partialY ψ r) +
        bilayerPotentialMat v u K_D ω θ r *ᵥ ψ r := by unfold bilayerHamiltonianOp; rfl

private def mulVecCLM (M : Matrix (Fin 4) (Fin 4) ℂ) : (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  { toLinearMap :=
      { toFun := fun v ↦ M *ᵥ v
        map_add' := Matrix.mulVec_add M
        map_smul' := fun c v ↦ by
          simp only [RingHom.id_apply]; exact Matrix.mulVec_smul M (c : ℂ) v }
    cont := by
      rw [continuous_pi_iff]; intro i
      simp only [Matrix.mulVec, dotProduct]; fun_prop }

private theorem mulVecCLM_fderiv (M : Matrix (Fin 4) (Fin 4) ℂ)
    (ψ : Plane → (Fin 4 → ℂ)) {r : Plane} (hψ : DifferentiableAt ℝ ψ r) (w : Plane) :
    fderiv ℝ (fun x ↦ M *ᵥ ψ x) r w = M *ᵥ fderiv ℝ ψ r w := by
  have hcomp : (fun x ↦ M *ᵥ ψ x) = (mulVecCLM M) ∘ ψ := rfl
  rw [hcomp, fderiv_comp r (mulVecCLM M).differentiableAt hψ, (mulVecCLM M).fderiv]; rfl

private theorem mulVec_conj_omega (M : Matrix (Fin 4) (Fin 4) ℂ) (w : Fin 4 → ℂ) :
    omegaMat *ᵥ (M *ᵥ w) = (omegaMat * M * omegaMatᴴ) *ᵥ (omegaMat *ᵥ w) := by
  rw [Matrix.mulVec_mulVec w (omegaMat * M * omegaMatᴴ) omegaMat,
    mul_assoc (omegaMat * M), omegaMat_conjTranspose_mul_self, mul_one, ← Matrix.mulVec_mulVec]

/-- Exact operator equivalence $\Omega (h(\mathbf{r})\psi)$ in terms of the transformed Dirac
spinor $\Psi = \Omega\psi$. -/
theorem omegaMat_bilayerHamiltonianOp (ν v u K_D ω θ : ℝ) (hν : ν ≠ 0)
    (ψ : Plane → (Fin 4 → ℂ)) {r : Plane} (hψ : DifferentiableAt ℝ ψ r) :
    let Ψ : Plane → (Fin 4 → ℂ) := fun x ↦ omegaMat *ᵥ ψ x
    omegaMat *ᵥ bilayerHamiltonianOp ν v u K_D ω θ ψ r =
      (Complex.I * (ν : ℂ)) •
          ((gamma0 * gamma1) *ᵥ partialX Ψ r + (gamma0 * gamma2) *ᵥ partialY Ψ r) -
        ((ν : ℂ) * (gaugeA1 u ν K_D ω θ r : ℂ)) • ((gamma0 * gamma1 * gamma5) *ᵥ Ψ r) -
        ((ν : ℂ) * (gaugeA2 u ν K_D ω θ r : ℂ)) • ((gamma0 * gamma2 * gamma5) *ᵥ Ψ r) +
        ((ν : ℂ) * (gaugeS1 u ν K_D ω θ r : ℂ)) •
          ((gamma0 * gamma1 * (Complex.I • gamma3)) *ᵥ Ψ r) +
        ((ν : ℂ) * (gaugeS2 u ν K_D ω θ r : ℂ)) •
          ((gamma0 * gamma2 * (Complex.I • gamma3)) *ᵥ Ψ r) -
        ((ν : ℂ) * (gaugeA0 v ν K_D ω θ r : ℂ)) • (gamma5 *ᵥ Ψ r) -
        ((ν : ℂ) * (gaugeS0 v ν K_D ω θ r : ℂ)) • ((Complex.I • gamma3) *ᵥ Ψ r) := by
  intro Ψ
  have hdX : partialX Ψ r = omegaMat *ᵥ partialX ψ r := by
    rw [partialX_def, partialX_def, mulVecCLM_fderiv omegaMat ψ hψ]
  have hdY : partialY Ψ r = omegaMat *ᵥ partialY ψ r := by
    rw [partialY_def, partialY_def, mulVecCLM_fderiv omegaMat ψ hψ]
  rw [bilayerHamiltonianOp_def, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add,
    mulVec_conj_omega (block2x2 pauliX 0 0 pauliX),
    mulVec_conj_omega (block2x2 pauliY 0 0 pauliY),
    mulVec_conj_omega (bilayerPotentialMat v u K_D ω θ r),
    omegaMat_conj_kineticX, omegaMat_conj_kineticY,
    omegaMat_conj_bilayerPotential v u ν K_D ω θ hν r, ← hdX, ← hdY]
  dsimp only [Ψ]
  simp only [Matrix.neg_mulVec, ← neg_add, smul_neg, ← neg_smul,
    show -(-Complex.I * (ν : ℂ)) = Complex.I * (ν : ℂ) by ring,
    Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
  simp only [neg_smul, sub_eq_add_neg]
  abel

private theorem star_mulVec (M : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    star (M *ᵥ v) = star v ᵥ* Mᴴ := by
  ext j; simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
    Matrix.conjTranspose_apply, star_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private theorem dotProduct_omega_unitary (u w : Fin 4 → ℂ) :
    star u ⬝ᵥ w = star (omegaMat *ᵥ u) ⬝ᵥ (omegaMat *ᵥ w) := by
  rw [star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    omegaMat_conjTranspose_mul_self, Matrix.vecMul_one]

private theorem dotProduct_diracAdj_gamma0 (u w : Fin 4 → ℂ) :
    star u ⬝ᵥ w = diracAdj u ⬝ᵥ (gamma0 *ᵥ w) := by
  rw [diracAdj_def, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, gamma0_mul_gamma0,
    Matrix.vecMul_one]

private theorem gamma0_mul_gamma0_mul (M : Matrix (Fin 4) (Fin 4) ℂ) :
    gamma0 * (gamma0 * M) = M := by
  rw [← mul_assoc, gamma0_mul_gamma0, one_mul]

/-- Exact Lagrangian density identity $\psi^\dagger (i\partial_t - h(\mathbf{r}))\psi =
\bar{\Psi} i \slashed{D} \Psi$ with $\Psi = \Omega\psi$ and $\bar{\Psi} = \Psi^\dagger\gamma^0$. -/
theorem bilayer_lagrangianDensity_eq (ν v u K_D ω θ : ℝ) (hν : ν ≠ 0)
    (ψ : Plane → (Fin 4 → ℂ)) {r : Plane} (hψ : DifferentiableAt ℝ ψ r)
    (dtψ : Fin 4 → ℂ) :
    let Ψ : Plane → (Fin 4 → ℂ) := fun x ↦ omegaMat *ᵥ ψ x
    let dtΨ : Fin 4 → ℂ := omegaMat *ᵥ dtψ
    star (ψ r) ⬝ᵥ (Complex.I • dtψ - bilayerHamiltonianOp ν v u K_D ω θ ψ r) =
      diracAdj (Ψ r) ⬝ᵥ
        (Complex.I • (gamma0 *ᵥ dtΨ) -
          (Complex.I * (ν : ℂ)) • (gamma1 *ᵥ partialX Ψ r + gamma2 *ᵥ partialY Ψ r) +
          ((ν : ℂ) * (gaugeA1 u ν K_D ω θ r : ℂ)) • ((gamma1 * gamma5) *ᵥ Ψ r) +
          ((ν : ℂ) * (gaugeA2 u ν K_D ω θ r : ℂ)) • ((gamma2 * gamma5) *ᵥ Ψ r) -
          ((ν : ℂ) * (gaugeS1 u ν K_D ω θ r : ℂ)) • ((gamma1 * (Complex.I • gamma3)) *ᵥ Ψ r) -
          ((ν : ℂ) * (gaugeS2 u ν K_D ω θ r : ℂ)) • ((gamma2 * (Complex.I • gamma3)) *ᵥ Ψ r) +
          ((ν : ℂ) * (gaugeA0 v ν K_D ω θ r : ℂ)) • ((gamma0 * gamma5) *ᵥ Ψ r) +
          ((ν : ℂ) * (gaugeS0 v ν K_D ω θ r : ℂ)) •
            ((gamma0 * (Complex.I • gamma3)) *ᵥ Ψ r)) := by
  intro Ψ dtΨ
  rw [dotProduct_omega_unitary (ψ r), Matrix.mulVec_sub, Matrix.mulVec_smul,
    omegaMat_bilayerHamiltonianOp ν v u K_D ω θ hν ψ hψ, dotProduct_diracAdj_gamma0]
  congr 1; dsimp only [Ψ, dtΨ]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.smul_mulVec, mul_smul_comm]
  rw [Matrix.mulVec_mulVec _ gamma0 (gamma0 * gamma1), gamma0_mul_gamma0_mul,
    Matrix.mulVec_mulVec _ gamma0 (gamma0 * gamma2), gamma0_mul_gamma0_mul,
    Matrix.mulVec_mulVec _ gamma0 (gamma0 * gamma1 * gamma5),
    ← mul_assoc gamma0 (gamma0 * gamma1) gamma5, gamma0_mul_gamma0_mul,
    Matrix.mulVec_mulVec _ gamma0 (gamma0 * gamma2 * gamma5),
    ← mul_assoc gamma0 (gamma0 * gamma2) gamma5, gamma0_mul_gamma0_mul,
    Matrix.mulVec_mulVec _ gamma0 (gamma0 * gamma1 * gamma3),
    ← mul_assoc gamma0 (gamma0 * gamma1) gamma3, gamma0_mul_gamma0_mul,
    Matrix.mulVec_mulVec _ gamma0 (gamma0 * gamma2 * gamma3),
    ← mul_assoc gamma0 (gamma0 * gamma2) gamma3, gamma0_mul_gamma0_mul,
    Matrix.mulVec_mulVec _ gamma0 gamma5, Matrix.mulVec_mulVec _ gamma0 gamma3]
  abel

/-! ### Non-Abelian Field Strength Commutator $[D_\mu, D_\nu]$ (Line 197) -/

/-- Gauge-covariant directional derivative
$D_e \psi = \partial_e \psi + (i A \gamma_5 + i S (i\gamma_3))\psi$. -/
noncomputable def covDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (A S : E → ℝ) (ψ : E → (Fin 4 → ℂ)) (x : E) : Fin 4 → ℂ :=
  fderiv ℝ ψ x e +
    (((Complex.I * (A x : ℂ)) • gamma5 +
      (Complex.I * (S x : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ x)

theorem covDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E) (A S : E → ℝ) (ψ : E → (Fin 4 → ℂ)) (x : E) :
    covDeriv e A S ψ x =
      fderiv ℝ ψ x e +
        (((Complex.I * (A x : ℂ)) • gamma5 +
          (Complex.I * (S x : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ x) := by unfold covDeriv; rfl

private theorem fderiv_ofReal_mul_I {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) {x : E} (hf : DifferentiableAt ℝ f x) (e : E) :
    fderiv ℝ (fun y ↦ Complex.I * (f y : ℂ)) x e = Complex.I * (fderiv ℝ f x e : ℂ) := by
  have h2 : (fun y ↦ Complex.I * (f y : ℂ)) =
      (ContinuousLinearMap.mul ℝ ℂ Complex.I) ∘ (Complex.ofRealCLM ∘ f) := rfl
  rw [h2, fderiv_comp x (ContinuousLinearMap.mul ℝ ℂ Complex.I).differentiableAt
      (Complex.ofRealCLM.differentiableAt.comp x hf),
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).fderiv,
    fderiv_comp x Complex.ofRealCLM.differentiableAt hf, Complex.ofRealCLM.fderiv]; rfl

private theorem fderiv_gauge_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A S : E → ℝ) (ψ : E → (Fin 4 → ℂ)) {x : E}
    (hA : DifferentiableAt ℝ A x) (hS : DifferentiableAt ℝ S x)
    (hψ : DifferentiableAt ℝ ψ x) (e : E) :
    fderiv ℝ (fun y ↦ (((Complex.I * (A y : ℂ)) • gamma5 +
        (Complex.I * (S y : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ y)) x e =
      (((Complex.I * (fderiv ℝ A x e : ℂ)) • gamma5 +
          (Complex.I * (fderiv ℝ S x e : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ x) +
        (((Complex.I * (A x : ℂ)) • gamma5 +
          (Complex.I * (S x : ℂ)) • (Complex.I • gamma3)) *ᵥ fderiv ℝ ψ x e) := by
  have hAC : DifferentiableAt ℝ (fun y ↦ Complex.I * (A y : ℂ)) x :=
    (differentiableAt_const Complex.I).mul (Complex.ofRealCLM.differentiableAt.comp x hA)
  have hSC : DifferentiableAt ℝ (fun y ↦ Complex.I * (S y : ℂ)) x :=
    (differentiableAt_const Complex.I).mul (Complex.ofRealCLM.differentiableAt.comp x hS)
  have hd5 : DifferentiableAt ℝ (fun y ↦ gamma5 *ᵥ ψ y) x :=
    (mulVecCLM gamma5).differentiableAt.comp x hψ
  have hd3 : DifferentiableAt ℝ (fun y ↦ (Complex.I • gamma3) *ᵥ ψ y) x :=
    (mulVecCLM (Complex.I • gamma3)).differentiableAt.comp x hψ
  have hfd5 : fderiv ℝ (fun y ↦ gamma5 *ᵥ ψ y) x e = gamma5 *ᵥ fderiv ℝ ψ x e := by
    have h1 : (fun y ↦ gamma5 *ᵥ ψ y) = (mulVecCLM gamma5) ∘ ψ := rfl
    rw [h1, fderiv_comp x (mulVecCLM gamma5).differentiableAt hψ, (mulVecCLM gamma5).fderiv]; rfl
  have hfd3 : fderiv ℝ (fun y ↦ (Complex.I • gamma3) *ᵥ ψ y) x e =
      (Complex.I • gamma3) *ᵥ fderiv ℝ ψ x e := by
    have h1 : (fun y ↦ (Complex.I • gamma3) *ᵥ ψ y) = (mulVecCLM (Complex.I • gamma3)) ∘ ψ := rfl
    rw [h1, fderiv_comp x (mulVecCLM (Complex.I • gamma3)).differentiableAt hψ,
      (mulVecCLM (Complex.I • gamma3)).fderiv]; rfl
  have hrew :
      (fun y ↦ (((Complex.I * (A y : ℂ)) • gamma5 +
          (Complex.I * (S y : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ y)) =
        ((fun y ↦ Complex.I * (A y : ℂ)) • (fun y ↦ gamma5 *ᵥ ψ y)) +
          ((fun y ↦ Complex.I * (S y : ℂ)) • (fun y ↦ (Complex.I • gamma3) *ᵥ ψ y)) := by
    ext y; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  rw [hrew, fderiv_add (hAC.smul hd5) (hSC.smul hd3),
    add_apply, fderiv_smul hAC hd5, fderiv_smul hSC hd3,
    add_apply, add_apply, smul_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_ofReal_mul_I A hA e, fderiv_ofReal_mul_I S hS e, hfd5, hfd3]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec]; abel

private theorem differentiableAt_gauge_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A S : E → ℝ) (ψ : E → (Fin 4 → ℂ)) {x : E}
    (hA : DifferentiableAt ℝ A x) (hS : DifferentiableAt ℝ S x)
    (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y ↦ (((Complex.I * (A y : ℂ)) • gamma5 +
        (Complex.I * (S y : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ y)) x := by
  have hAC : DifferentiableAt ℝ (fun y ↦ Complex.I * (A y : ℂ)) x :=
    (differentiableAt_const Complex.I).mul (Complex.ofRealCLM.differentiableAt.comp x hA)
  have hSC : DifferentiableAt ℝ (fun y ↦ Complex.I * (S y : ℂ)) x :=
    (differentiableAt_const Complex.I).mul (Complex.ofRealCLM.differentiableAt.comp x hS)
  have hrew :
      (fun y ↦ (((Complex.I * (A y : ℂ)) • gamma5 +
          (Complex.I * (S y : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ y)) =
        (fun y ↦ (Complex.I * (A y : ℂ)) • (gamma5 *ᵥ ψ y) +
          (Complex.I * (S y : ℂ)) • ((Complex.I • gamma3) *ᵥ ψ y)) := by
    ext y; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [hrew]
  exact (hAC.smul ((mulVecCLM gamma5).differentiableAt.comp x hψ)).add
    (hSC.smul ((mulVecCLM (Complex.I • gamma3)).differentiableAt.comp x hψ))

/-- Non-Abelian field strength commutator:
$[D_\mu, D_\nu]\psi = \left(i\gamma_5(\partial_\mu A_\nu - \partial_\nu A_\mu) -
\gamma_3(\partial_\mu S_\nu - \partial_\nu S_\mu) -
2i\gamma_5\gamma_3(A_\mu S_\nu - A_\nu S_\mu)\right)\psi$. -/
theorem covDeriv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e₁ e₂ : E) (A₁ A₂ S₁ S₂ : E → ℝ) (ψ : E → (Fin 4 → ℂ)) {x : E}
    (hA₁ : DifferentiableAt ℝ A₁ x) (hA₂ : DifferentiableAt ℝ A₂ x)
    (hS₁ : DifferentiableAt ℝ S₁ x) (hS₂ : DifferentiableAt ℝ S₂ x)
    (hψ : ContDiffAt ℝ 2 ψ x) :
    covDeriv e₁ A₁ S₁ (covDeriv e₂ A₂ S₂ ψ) x -
      covDeriv e₂ A₂ S₂ (covDeriv e₁ A₁ S₁ ψ) x =
      ((Complex.I * ((fderiv ℝ A₂ x e₁ - fderiv ℝ A₁ x e₂ : ℝ) : ℂ)) • gamma5 -
        (((fderiv ℝ S₂ x e₁ - fderiv ℝ S₁ x e₂ : ℝ) : ℂ)) • gamma3 -
        (2 * Complex.I * ((A₁ x * S₂ x - A₂ x * S₁ x : ℝ) : ℂ)) • (gamma5 * gamma3)) *ᵥ
        ψ x := by
  have hd0 : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by norm_num)
  have hd1 : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    (hψ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ ψ) x e₁ e₂ = fderiv ℝ (fderiv ℝ ψ) x e₂ e₁ :=
    hψ.isSymmSndFDerivAt (by simp) e₁ e₂
  have hfd_eval (e : E) :
      fderiv ℝ (fun y ↦ fderiv ℝ ψ y e) x =
        (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) e).comp (fderiv ℝ (fderiv ℝ ψ) x) := by
    have h1 : (fun y ↦ fderiv ℝ ψ y e) =
        (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) e) ∘ (fderiv ℝ ψ) := rfl
    rw [h1, fderiv_comp x (ContinuousLinearMap.apply ℝ (Fin 4 → ℂ) e).differentiableAt hd1,
      ContinuousLinearMap.fderiv]
  have hexpand (u₁ u₂ : E) (B₁ B₂ T₁ T₂ : E → ℝ)
      (hB₂ : DifferentiableAt ℝ B₂ x) (hT₂ : DifferentiableAt ℝ T₂ x) :
      covDeriv u₁ B₁ T₁ (covDeriv u₂ B₂ T₂ ψ) x =
        fderiv ℝ (fderiv ℝ ψ) x u₁ u₂ +
        (((Complex.I * (fderiv ℝ B₂ x u₁ : ℂ)) • gamma5 +
            (Complex.I * (fderiv ℝ T₂ x u₁ : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ x) +
        (((Complex.I * (B₂ x : ℂ)) • gamma5 +
            (Complex.I * (T₂ x : ℂ)) • (Complex.I • gamma3)) *ᵥ fderiv ℝ ψ x u₁) +
        (((Complex.I * (B₁ x : ℂ)) • gamma5 +
            (Complex.I * (T₁ x : ℂ)) • (Complex.I • gamma3)) *ᵥ fderiv ℝ ψ x u₂) +
        ((((Complex.I * (B₁ x : ℂ)) • gamma5 +
            (Complex.I * (T₁ x : ℂ)) • (Complex.I • gamma3)) *
          ((Complex.I * (B₂ x : ℂ)) • gamma5 +
            (Complex.I * (T₂ x : ℂ)) • (Complex.I • gamma3))) *ᵥ ψ x) := by
    have hfun : covDeriv u₂ B₂ T₂ ψ =
        (fun y ↦ fderiv ℝ ψ y u₂) +
          (fun y ↦ (((Complex.I * (B₂ y : ℂ)) • gamma5 +
            (Complex.I * (T₂ y : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ y)) := rfl
    rw [covDeriv_def, covDeriv_def, hfun,
      fderiv_add (hd1.clm_apply (differentiableAt_const u₂))
        (differentiableAt_gauge_mulVec B₂ T₂ ψ hB₂ hT₂ hd0),
      add_apply, hfd_eval u₂, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, fderiv_gauge_mulVec B₂ T₂ ψ hB₂ hT₂ hd0 u₁,
      Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; abel
  rw [hexpand e₁ e₂ A₁ A₂ S₁ S₂ hA₂ hS₂, hexpand e₂ e₁ A₂ A₁ S₂ S₁ hA₁ hS₁, hsymm]
  have hanti35 : gamma3 * gamma5 = -(gamma5 * gamma3) :=
    eq_neg_of_add_eq_zero_left gamma3_mul_gamma5_add
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_mul_I
  have hcommM :
      (((Complex.I * (A₁ x : ℂ)) • gamma5 +
          (Complex.I * (S₁ x : ℂ)) • (Complex.I • gamma3)) *
        ((Complex.I * (A₂ x : ℂ)) • gamma5 +
          (Complex.I * (S₂ x : ℂ)) • (Complex.I • gamma3))) -
      (((Complex.I * (A₂ x : ℂ)) • gamma5 +
          (Complex.I * (S₂ x : ℂ)) • (Complex.I • gamma3)) *
        ((Complex.I * (A₁ x : ℂ)) • gamma5 +
          (Complex.I * (S₁ x : ℂ)) • (Complex.I • gamma3))) =
      -((2 * Complex.I * ((A₁ x * S₂ x - A₂ x * S₁ x : ℝ) : ℂ)) • (gamma5 * gamma3)) := by
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
    simp only [mul_smul_comm, smul_mul_assoc,
      gamma5_mul_gamma5, gamma3_mul_gamma3, hanti35, smul_neg]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring_nf; simp only [hI3]; ring
  have hlin :
      (((Complex.I * (fderiv ℝ A₂ x e₁ : ℂ)) • gamma5 +
          (Complex.I * (fderiv ℝ S₂ x e₁ : ℂ)) • (Complex.I • gamma3)) -
        ((Complex.I * (fderiv ℝ A₁ x e₂ : ℂ)) • gamma5 +
          (Complex.I * (fderiv ℝ S₁ x e₂ : ℂ)) • (Complex.I • gamma3))) =
      (Complex.I * ((fderiv ℝ A₂ x e₁ - fderiv ℝ A₁ x e₂ : ℝ) : ℂ)) • gamma5 -
        (((fderiv ℝ S₂ x e₁ - fderiv ℝ S₁ x e₂ : ℝ) : ℂ)) • gamma3 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_sub]
    ring_nf; simp only [Complex.I_sq]; ring
  set D1 := (Complex.I * (fderiv ℝ A₂ x e₁ : ℂ)) • gamma5 +
      (Complex.I * (fderiv ℝ S₂ x e₁ : ℂ)) • (Complex.I • gamma3)
  set D2 := (Complex.I * (fderiv ℝ A₁ x e₂ : ℂ)) • gamma5 +
      (Complex.I * (fderiv ℝ S₁ x e₂ : ℂ)) • (Complex.I • gamma3)
  set M1 := (Complex.I * (A₁ x : ℂ)) • gamma5 +
      (Complex.I * (S₁ x : ℂ)) • (Complex.I • gamma3)
  set M2 := (Complex.I * (A₂ x : ℂ)) • gamma5 +
      (Complex.I * (S₂ x : ℂ)) • (Complex.I • gamma3)
  have hvec :
      (fderiv ℝ (fderiv ℝ ψ) x e₂ e₁ + D1 *ᵥ ψ x + M2 *ᵥ fderiv ℝ ψ x e₁ +
          M1 *ᵥ fderiv ℝ ψ x e₂ + (M1 * M2) *ᵥ ψ x) -
        (fderiv ℝ (fderiv ℝ ψ) x e₂ e₁ + D2 *ᵥ ψ x + M1 *ᵥ fderiv ℝ ψ x e₂ +
          M2 *ᵥ fderiv ℝ ψ x e₁ + (M2 * M1) *ᵥ ψ x) =
      ((D1 - D2) + (M1 * M2 - M2 * M1)) *ᵥ ψ x := by
    dsimp only [D1, D2, M1, M2]; simp only [Matrix.add_mulVec, Matrix.sub_mulVec]; abel
  rw [hvec, hlin, hcommM, ← sub_eq_add_neg]

/-! ### Chiral Symmetries, $(2+0)$D Action Splitting (Eq. (10)), & Spectral Pairing -/

/-- $(2+1)$D Dirac Lagrangian density $\bar{\psi} i \gamma^\mu (\partial_\mu +
i \mathcal{A}_\mu \gamma_5 + i \mathcal{S}_\mu i\gamma_3)\psi$. -/
def diracLagrangian3D (A0 A1 A2 S0 S1 S2 : ℝ)
    (ψBar ψ d0ψ d1ψ d2ψ : Fin 4 → ℂ) : ℂ :=
  ψBar ⬝ᵥ
    (Complex.I •
      (gamma0 *ᵥ (d0ψ + (((Complex.I * (A0 : ℂ)) • gamma5 +
          (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ)) +
        gamma1 *ᵥ (d1ψ + (((Complex.I * (A1 : ℂ)) • gamma5 +
          (Complex.I * (S1 : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ)) +
        gamma2 *ᵥ (d2ψ + (((Complex.I * (A2 : ℂ)) • gamma5 +
          (Complex.I * (S2 : ℂ)) • (Complex.I • gamma3)) *ᵥ ψ))))

private theorem chiralRot_conjTranspose {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : Mᴴ = M) (α : ℝ) :
    (chiralRot M α)ᴴ = chiralRot M (-α) := by
  rw [chiralRot_def, chiralRot_def, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_one, hM, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  have h1 : star (Real.cos α : ℂ) = (Real.cos α : ℂ) := Complex.conj_ofReal _
  have h2 : star (Complex.I * (Real.sin α : ℂ)) = Complex.I * -(Real.sin α : ℂ) := by
    rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [h1, h2]

private theorem chiralRot_anticomm {M G : Matrix (Fin 4) (Fin 4) ℂ}
    (hanti : M * G + G * M = 0) (α : ℝ) :
    chiralRot M α * G = G * chiralRot M (-α) := by
  have hMG : M * G = -(G * M) := eq_neg_of_add_eq_zero_left hanti
  rw [chiralRot_def, chiralRot_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hMG, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  simp only [mul_neg, smul_neg, neg_smul]

private theorem chiralRot_comm {M G : Matrix (Fin 4) (Fin 4) ℂ}
    (hcomm : M * G = G * M) (α : ℝ) :
    chiralRot M α * G = G * chiralRot M α := by
  rw [chiralRot_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]

private theorem chiralRot_conj_eq_self {M G : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : M * M = 1) (hanti : M * G + G * M = 0) (α : ℝ) :
    chiralRot M α * G * chiralRot M α = G := by
  rw [chiralRot_anticomm hanti α, mul_assoc, chiralRot_add hM (-α) α, neg_add_cancel,
    chiralRot_def]; simp

private theorem chiralRot_conj_comm_eq_self {M G K : Matrix (Fin 4) (Fin 4) ℂ}
    (hM : M * M = 1) (hanti : M * G + G * M = 0) (hcomm : M * K = K * M) (α : ℝ) :
    chiralRot M α * G * K * chiralRot M α = G * K := by
  calc chiralRot M α * G * K * chiralRot M α
    _ = (chiralRot M α * G) * (K * chiralRot M α) := by simp only [mul_assoc]
    _ = (G * chiralRot M (-α)) * (chiralRot M α * K) := by
        rw [chiralRot_anticomm hanti α, chiralRot_comm hcomm α]
    _ = G * ((chiralRot M (-α) * chiralRot M α) * K) := by simp only [mul_assoc]
    _ = G * K := by
        rw [chiralRot_add hM (-α) α, neg_add_cancel]; simp [chiralRot_def]

/-- Dirac adjoint transformation law $\overline{e^{i\alpha\gamma_5}\psi} =
\bar{\psi} e^{i\alpha\gamma_5}$. -/
theorem diracAdj_chiralRotGamma5 (α : ℝ) (ψ : Fin 4 → ℂ) :
    diracAdj (chiralRot gamma5 α *ᵥ ψ) = diracAdj ψ ᵥ* chiralRot gamma5 α := by
  have hanti : gamma5 * gamma0 + gamma0 * gamma5 = 0 := by
    rw [add_comm]; exact gamma0_mul_gamma5_add
  rw [diracAdj_def, diracAdj_def, star_mulVec, chiralRot_conjTranspose gamma5_conjTranspose,
    Matrix.vecMul_vecMul, chiralRot_anticomm hanti (-α), neg_neg, Matrix.vecMul_vecMul]

/-- Dirac adjoint transformation law $\overline{e^{i\alpha(i\gamma_3)}\psi} =
\bar{\psi} e^{i\alpha(i\gamma_3)}$. -/
theorem diracAdj_chiralRotGamma3 (α : ℝ) (ψ : Fin 4 → ℂ) :
    diracAdj (chiralRot (Complex.I • gamma3) α *ᵥ ψ) =
      diracAdj ψ ᵥ* chiralRot (Complex.I • gamma3) α := by
  have hanti : (Complex.I • gamma3) * gamma0 + gamma0 * (Complex.I • gamma3) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm, gamma0_mul_gamma3_add, smul_zero]
  rw [diracAdj_def, diracAdj_def, star_mulVec, chiralRot_conjTranspose i_gamma3_conjTranspose,
    Matrix.vecMul_vecMul, chiralRot_anticomm hanti (-α), neg_neg, Matrix.vecMul_vecMul]

/-- First chiral symmetry criterion: when $\mathcal{S}_\mu = 0$, the $(2+1)$D
Dirac Lagrangian is invariant under $(\bar{\psi}, \psi) \mapsto (\bar{\psi} e^{i\alpha\gamma_5},
e^{i\alpha\gamma_5}\psi)$. -/
theorem diracLagrangian3D_chiralGamma5_invariant (A0 A1 A2 : ℝ) (α : ℝ)
    (ψBar ψ d0ψ d1ψ d2ψ : Fin 4 → ℂ) :
    let U := chiralRot gamma5 α
    diracLagrangian3D A0 A1 A2 0 0 0
      (ψBar ᵥ* U) (U *ᵥ ψ) (U *ᵥ d0ψ) (U *ᵥ d1ψ) (U *ᵥ d2ψ) =
      diracLagrangian3D A0 A1 A2 0 0 0 ψBar ψ d0ψ d1ψ d2ψ := by
  intro U
  have h0 := chiralRot_conj_eq_self gamma5_mul_gamma5
    (add_comm (gamma5 * gamma0) (gamma0 * gamma5) ▸ gamma0_mul_gamma5_add) α
  have h1 := chiralRot_conj_eq_self gamma5_mul_gamma5
    (add_comm (gamma5 * gamma1) (gamma1 * gamma5) ▸ gamma1_mul_gamma5_add) α
  have h2 := chiralRot_conj_eq_self gamma5_mul_gamma5
    (add_comm (gamma5 * gamma2) (gamma2 * gamma5) ▸ gamma2_mul_gamma5_add) α
  have h05 := chiralRot_conj_comm_eq_self gamma5_mul_gamma5
    (add_comm (gamma5 * gamma0) (gamma0 * gamma5) ▸ gamma0_mul_gamma5_add) rfl α
  have h15 := chiralRot_conj_comm_eq_self gamma5_mul_gamma5
    (add_comm (gamma5 * gamma1) (gamma1 * gamma5) ▸ gamma1_mul_gamma5_add) rfl α
  have h25 := chiralRot_conj_comm_eq_self gamma5_mul_gamma5
    (add_comm (gamma5 * gamma2) (gamma2 * gamma5) ▸ gamma2_mul_gamma5_add) rfl α
  dsimp only [diracLagrangian3D]
  rw [← Matrix.dotProduct_mulVec]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_mul_assoc, mul_smul_comm]
  simp only [← mul_assoc U, ← mul_assoc (U * gamma0), ← mul_assoc (U * gamma1),
    ← mul_assoc (U * gamma2)]
  rw [h0, h1, h2, h05, h15, h25]

/-- Second chiral symmetry criterion: when $\mathcal{A}_\mu = 0$, the $(2+1)$D
Dirac Lagrangian is invariant under $(\bar{\psi}, \psi) \mapsto (\bar{\psi} e^{i\alpha i\gamma_3},
e^{i\alpha i\gamma_3}\psi)$. -/
theorem diracLagrangian3D_chiralGamma3_invariant (S0 S1 S2 : ℝ) (α : ℝ)
    (ψBar ψ d0ψ d1ψ d2ψ : Fin 4 → ℂ) :
    let U := chiralRot (Complex.I • gamma3) α
    diracLagrangian3D 0 0 0 S0 S1 S2
      (ψBar ᵥ* U) (U *ᵥ ψ) (U *ᵥ d0ψ) (U *ᵥ d1ψ) (U *ᵥ d2ψ) =
      diracLagrangian3D 0 0 0 S0 S1 S2 ψBar ψ d0ψ d1ψ d2ψ := by
  intro U
  have ha0 : (Complex.I • gamma3) * gamma0 + gamma0 * (Complex.I • gamma3) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm, gamma0_mul_gamma3_add, smul_zero]
  have ha1 : (Complex.I • gamma3) * gamma1 + gamma1 * (Complex.I • gamma3) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm, gamma1_mul_gamma3_add, smul_zero]
  have ha2 : (Complex.I • gamma3) * gamma2 + gamma2 * (Complex.I • gamma3) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, add_comm, gamma2_mul_gamma3_add, smul_zero]
  have hc3 : (Complex.I • gamma3) * gamma3 = gamma3 * (Complex.I • gamma3) := by
    rw [smul_mul_assoc, mul_smul_comm]
  have h0 := chiralRot_conj_eq_self i_gamma3_mul_self ha0 α
  have h1 := chiralRot_conj_eq_self i_gamma3_mul_self ha1 α
  have h2 := chiralRot_conj_eq_self i_gamma3_mul_self ha2 α
  have h03 := chiralRot_conj_comm_eq_self i_gamma3_mul_self ha0 hc3 α
  have h13 := chiralRot_conj_comm_eq_self i_gamma3_mul_self ha1 hc3 α
  have h23 := chiralRot_conj_comm_eq_self i_gamma3_mul_self ha2 hc3 α
  dsimp only [diracLagrangian3D]
  rw [← Matrix.dotProduct_mulVec]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, zero_add,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, smul_mul_assoc, mul_smul_comm]
  simp only [← mul_assoc U, ← mul_assoc (U * gamma0), ← mul_assoc (U * gamma1),
    ← mul_assoc (U * gamma2)]
  rw [h0, h1, h2, h03, h13, h23]

private theorem gammaChiral_comm_gamma3 : gammaChiral * gamma3 = gamma3 * gammaChiral := by
  rw [gammaChiral_eq_block, gamma3_def, block2x2_mul, block2x2_mul]; simp

/-- Third chiral symmetry criterion: in the $(2+0)$D timeless chiral limit
$\partial_0 \psi = 0$ and $\mathcal{A}_0 = \mathcal{S}_0 = 0$, the Dirac Lagrangian is
invariant under $(\bar{\psi}, \psi) \mapsto (\bar{\psi} e^{i\alpha\Gamma},
e^{i\alpha\Gamma}\psi)$. -/
theorem diracLagrangian3D_chiralGamma_invariant (A1 A2 S1 S2 : ℝ) (α : ℝ)
    (ψBar ψ d1ψ d2ψ : Fin 4 → ℂ) :
    let U := chiralRotGamma α
    diracLagrangian3D 0 A1 A2 0 S1 S2
      (ψBar ᵥ* U) (U *ᵥ ψ) 0 (U *ᵥ d1ψ) (U *ᵥ d2ψ) =
      diracLagrangian3D 0 A1 A2 0 S1 S2 ψBar ψ 0 d1ψ d2ψ := by
  intro U
  have h1 := chiralRot_conj_eq_self gammaChiral_mul_gammaChiral
    (add_comm (gammaChiral * gamma1) (gamma1 * gammaChiral) ▸ gamma1_mul_gammaChiral_add) α
  have h2 := chiralRot_conj_eq_self gammaChiral_mul_gammaChiral
    (add_comm (gammaChiral * gamma2) (gamma2 * gammaChiral) ▸ gamma2_mul_gammaChiral_add) α
  have h15 := chiralRot_conj_comm_eq_self gammaChiral_mul_gammaChiral
    (add_comm (gammaChiral * gamma1) (gamma1 * gammaChiral) ▸ gamma1_mul_gammaChiral_add)
    gammaChiral_comm_gamma5 α
  have h25 := chiralRot_conj_comm_eq_self gammaChiral_mul_gammaChiral
    (add_comm (gammaChiral * gamma2) (gamma2 * gammaChiral) ▸ gamma2_mul_gammaChiral_add)
    gammaChiral_comm_gamma5 α
  have h13 := chiralRot_conj_comm_eq_self gammaChiral_mul_gammaChiral
    (add_comm (gammaChiral * gamma1) (gamma1 * gammaChiral) ▸ gamma1_mul_gammaChiral_add)
    gammaChiral_comm_gamma3 α
  have h23 := chiralRot_conj_comm_eq_self gammaChiral_mul_gammaChiral
    (add_comm (gammaChiral * gamma2) (gamma2 * gammaChiral) ▸ gamma2_mul_gammaChiral_add)
    gammaChiral_comm_gamma3 α
  dsimp only [diracLagrangian3D, U, chiralRotGamma]
  rw [← Matrix.dotProduct_mulVec]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_smul, add_zero, zero_add,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm]
  simp only [← mul_assoc (chiralRot gammaChiral α),
    ← mul_assoc (chiralRot gammaChiral α * gamma1),
    ← mul_assoc (chiralRot gammaChiral α * gamma2)]
  rw [h1, h2, h15, h25, h13, h23]

/-- $(2+0)$D Euclideanized Dirac Lagrangian density. -/
def diracLagrangian2D (A1 A2 S1 S2 : ℝ) (ψBar ψ d1ψ d2ψ : Fin 4 → ℂ) : ℂ :=
  diracLagrangian3D 0 A1 A2 0 S1 S2 ψBar ψ 0 d1ψ d2ψ

/-- Dirac adjoint of a chirally projected spinor: $\overline{P_s \psi} = \bar{\psi} P_{-s}$. -/
theorem diracAdj_chiralProj (s : ℤ) (ψ : Fin 4 → ℂ) :
    diracAdj (chiralProj s *ᵥ ψ) = diracAdj ψ ᵥ* chiralProj (-s) := by
  have hcomm : chiralProj s * gamma0 = gamma0 * chiralProj (-s) := by
    rw [chiralProj_def, chiralProj_def, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      one_mul, mul_one, smul_mul_assoc, mul_smul_comm, Int.cast_neg]
    have hg : gamma5 * gamma0 = -(gamma0 * gamma5) :=
      eq_neg_of_add_eq_zero_left (add_comm (gamma5 * gamma0) (gamma0 * gamma5) ▸
        gamma0_mul_gamma5_add)
    rw [hg, smul_neg, neg_smul]
  rw [diracAdj_def, diracAdj_def, star_mulVec, chiralProj_conjTranspose, Matrix.vecMul_vecMul,
    hcomm, Matrix.vecMul_vecMul]

private theorem gamma1_mul_chiralProj (s : ℤ) :
    gamma1 * chiralProj s = chiralProj (-s) * gamma1 := by
  rw [chiralProj_def, chiralProj_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, one_mul, mul_smul_comm, smul_mul_assoc, Int.cast_neg]
  have hg : gamma1 * gamma5 = -(gamma5 * gamma1) :=
    eq_neg_of_add_eq_zero_left gamma1_mul_gamma5_add
  rw [hg, smul_neg, neg_smul]

private theorem gamma2_mul_chiralProj (s : ℤ) :
    gamma2 * chiralProj s = chiralProj (-s) * gamma2 := by
  rw [chiralProj_def, chiralProj_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    mul_one, one_mul, mul_smul_comm, smul_mul_assoc, Int.cast_neg]
  have hg : gamma2 * gamma5 = -(gamma5 * gamma2) :=
    eq_neg_of_add_eq_zero_left gamma2_mul_gamma5_add
  rw [hg, smul_neg, neg_smul]

private theorem chiralProj_one_eq_block : chiralProj 1 = block2x2 0 0 0 1 := by
  rw [chiralProj_def, ← block2x2_one, gamma5_def, Int.cast_one, one_smul, block2x2_add,
    block2x2_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem chiralProj_neg_one_eq_block : chiralProj (-1) = block2x2 1 0 0 0 := by
  rw [chiralProj_def, ← block2x2_one, gamma5_def, Int.cast_neg, Int.cast_one, neg_one_smul,
    block2x2_neg, block2x2_add, block2x2_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- $(2+0)$D chiral action decomposition: decomposing $\psi = \psi_+ + \psi_-$ with
$\psi_s = P_s \psi$ and $\bar{\psi}_s = \bar{\psi} P_{-s}$, the chiral gauge field $\mathcal{A}_a$
couples diagonally with opposite signs $\pm \mathcal{A}_a$ while the spin gauge field
$\mathcal{S}_a$ couples off-diagonally between opposite chiralities via the Euclidean Dirac
matrices $\tilde{\gamma}^a = \gamma^0 \gamma^a$. -/
theorem diracLagrangian2D_chiral_decomp (A1 A2 S1 S2 : ℝ)
    (ψ d1ψ d2ψ : Fin 4 → ℂ) :
    diracLagrangian2D A1 A2 S1 S2 (diracAdj ψ) ψ d1ψ d2ψ =
      ∑ s ∈ ({1, -1} : Finset ℤ),
        (diracAdj (chiralProj s *ᵥ ψ) ⬝ᵥ
          (Complex.I •
            (gamma1 *ᵥ (chiralProj s *ᵥ d1ψ +
              (Complex.I * (s : ℂ) * (A1 : ℂ)) • (chiralProj s *ᵥ ψ)) +
            gamma2 *ᵥ (chiralProj s *ᵥ d2ψ +
              (Complex.I * (s : ℂ) * (A2 : ℂ)) • (chiralProj s *ᵥ ψ)))) +
        (s : ℂ) * (diracAdj (chiralProj (-s) *ᵥ ψ) ⬝ᵥ
          ((S1 : ℂ) • ((gamma0 * gamma2) *ᵥ (chiralProj s *ᵥ ψ)) -
            (S2 : ℂ) • ((gamma0 * gamma1) *ᵥ (chiralProj s *ᵥ ψ))))) := by
  have h12 : ({1, -1} : Finset ℤ) = insert 1 {-1} := rfl
  rw [h12, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [diracAdj_chiralProj, neg_neg]
  dsimp only [diracLagrangian2D, diracLagrangian3D]
  simp only [Complex.ofReal_zero, mul_zero, zero_smul, add_zero,
    Matrix.zero_mulVec, Matrix.mulVec_zero, zero_add]
  have hkin (G : Matrix (Fin 4) (Fin 4) ℂ)
      (hG : ∀ s : ℤ, G * chiralProj s = chiralProj (-s) * G) :
      G = ∑ s ∈ ({1, -1} : Finset ℤ), chiralProj (-s) * G * chiralProj s := by
    have hGm1 : chiralProj 1 * G = G * chiralProj (-1) := by simpa using (hG (-1)).symm
    rw [h12, Finset.sum_insert (by decide), Finset.sum_singleton, neg_neg,
      ← hG 1, mul_assoc G (chiralProj 1), chiralProj_idem (Or.inl rfl),
      hGm1, mul_assoc G (chiralProj (-1)), chiralProj_idem (Or.inr rfl),
      ← mul_add, chiralProj_add_compl, mul_one]
  have hdecomp :
      gamma1 * ((Complex.I * (A1 : ℂ)) • gamma5 + (Complex.I * (S1 : ℂ)) • (Complex.I • gamma3)) +
      gamma2 * ((Complex.I * (A2 : ℂ)) • gamma5 + (Complex.I * (S2 : ℂ)) • (Complex.I • gamma3)) =
      ∑ s ∈ ({1, -1} : Finset ℤ),
        (chiralProj (-s) * (gamma1 * ((Complex.I * (s : ℂ) * (A1 : ℂ)) • chiralProj s) +
          gamma2 * ((Complex.I * (s : ℂ) * (A2 : ℂ)) • chiralProj s)) +
        (-Complex.I * (s : ℂ)) • (chiralProj s *
          ((S1 : ℂ) • (gamma0 * gamma2 * chiralProj s) -
            (S2 : ℂ) • (gamma0 * gamma1 * chiralProj s)))) := by
    rw [h12, Finset.sum_insert (by decide), Finset.sum_singleton, neg_neg,
      chiralProj_one_eq_block, chiralProj_neg_one_eq_block,
      gamma0_def, gamma1_def, gamma2_def, gamma3_def, gamma5_def]
    simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, mul_one, mul_neg,
      neg_smul, block2x2_smul, block2x2_mul, block2x2_add, block2x2_sub]
    ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four])
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hk1 := congrArg (fun M ↦ diracAdj ψ ⬝ᵥ (Complex.I • (M *ᵥ d1ψ)))
    (hkin gamma1 gamma1_mul_chiralProj)
  have hk2 := congrArg (fun M ↦ diracAdj ψ ⬝ᵥ (Complex.I • (M *ᵥ d2ψ)))
    (hkin gamma2 gamma2_mul_chiralProj)
  have hpot := congrArg (fun M ↦ diracAdj ψ ⬝ᵥ (Complex.I • (M *ᵥ ψ))) hdecomp
  rw [h12, Finset.sum_insert (by decide), Finset.sum_singleton] at hk1 hk2 hpot
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add,
    dotProduct_add, dotProduct_smul] at hk1 hk2 hpot
  have hgoal := congrArg₂ (· + ·) (congrArg₂ (· + ·) hk1 hk2) hpot
  simp only [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_add]
  rw [show Complex.I • (diracAdj ψ ⬝ᵥ gamma1 *ᵥ d1ψ) +
        Complex.I • (diracAdj ψ ⬝ᵥ (gamma1 * ((Complex.I * (A1 : ℂ)) • gamma5 +
          (Complex.I * (S1 : ℂ)) • (Complex.I • gamma3))) *ᵥ ψ) +
        (Complex.I • (diracAdj ψ ⬝ᵥ gamma2 *ᵥ d2ψ) +
        Complex.I • (diracAdj ψ ⬝ᵥ (gamma2 * ((Complex.I * (A2 : ℂ)) • gamma5 +
          (Complex.I * (S2 : ℂ)) • (Complex.I • gamma3))) *ᵥ ψ)) =
      (Complex.I • (diracAdj ψ ⬝ᵥ gamma1 *ᵥ d1ψ) +
        Complex.I • (diracAdj ψ ⬝ᵥ gamma2 *ᵥ d2ψ)) +
      (Complex.I • (diracAdj ψ ⬝ᵥ (gamma1 * ((Complex.I * (A1 : ℂ)) • gamma5 +
          (Complex.I * (S1 : ℂ)) • (Complex.I • gamma3))) *ᵥ ψ) +
        Complex.I • (diracAdj ψ ⬝ᵥ (gamma2 * ((Complex.I * (A2 : ℂ)) • gamma5 +
          (Complex.I * (S2 : ℂ)) • (Complex.I • gamma3))) *ᵥ ψ)) by abel, hgoal]
  simp only [Int.cast_one, Int.cast_neg, neg_neg, mul_add, mul_sub, mul_smul_comm,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_assoc]
  ring_nf
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

/-- Matrix part of the $(2+0)$D Dirac operator $\slashed{D}_{2D}$. -/
noncomputable def diracGaugeMat2D (A0 A1 A2 S0 S1 S2 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  gamma0 * ((Complex.I * (A0 : ℂ)) • gamma5 +
      (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3)) +
    gamma1 * ((Complex.I * (A1 : ℂ)) • gamma5 +
      (Complex.I * (S1 : ℂ)) • (Complex.I • gamma3)) +
    gamma2 * ((Complex.I * (A2 : ℂ)) • gamma5 +
      (Complex.I * (S2 : ℂ)) • (Complex.I • gamma3))

/-- Spatial $(2+0)$D Dirac operator
$\slashed{D}_{2D}\psi = \gamma^a D_a\psi + \gamma^0(iA_0\gamma_5 + iS_0 i\gamma_3)\psi$. -/
noncomputable def diracOp2D (A0 A1 A2 S0 S1 S2 : Plane → ℝ)
    (ψ : Plane → (Fin 4 → ℂ)) (r : Plane) : Fin 4 → ℂ :=
  gamma1 *ᵥ partialX ψ r + gamma2 *ᵥ partialY ψ r +
    diracGaugeMat2D (A0 r) (A1 r) (A2 r) (S0 r) (S1 r) (S2 r) *ᵥ ψ r

private theorem gaugeTerm_comm_gammaChiral (a s : ℝ) :
    ((Complex.I * (a : ℂ)) • gamma5 +
      (Complex.I * (s : ℂ)) • (Complex.I • gamma3)) * gammaChiral =
    gammaChiral * ((Complex.I * (a : ℂ)) • gamma5 +
      (Complex.I * (s : ℂ)) • (Complex.I • gamma3)) := by
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    gammaChiral_comm_gamma5, gammaChiral_comm_i_gamma3]

private theorem gaugeTerm_anticomm_gammaChiral {G : Matrix (Fin 4) (Fin 4) ℂ}
    (hG : G * gammaChiral + gammaChiral * G = 0) (a s : ℝ) :
    G * ((Complex.I * (a : ℂ)) • gamma5 +
        (Complex.I * (s : ℂ)) • (Complex.I • gamma3)) * gammaChiral +
      gammaChiral * (G * ((Complex.I * (a : ℂ)) • gamma5 +
        (Complex.I * (s : ℂ)) • (Complex.I • gamma3))) = 0 := by
  rw [mul_assoc G, gaugeTerm_comm_gammaChiral a s, ← mul_assoc G, ← mul_assoc gammaChiral,
    ← add_mul, hG, zero_mul]

/-- Anticommutator of the gauge matrix part with $\Gamma$:
$\{M_{\text{gauge}}, \Gamma\} = 2\gamma^0(i A_0 \gamma_5 + i S_0 i\gamma_3)\Gamma$. -/
theorem diracGaugeMat2D_anticomm_gammaChiral (A0 A1 A2 S0 S1 S2 : ℝ) :
    diracGaugeMat2D A0 A1 A2 S0 S1 S2 * gammaChiral +
      gammaChiral * diracGaugeMat2D A0 A1 A2 S0 S1 S2 =
      (2 : ℂ) • (gamma0 * ((Complex.I * (A0 : ℂ)) • gamma5 +
        (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3)) * gammaChiral) := by
  have h0 : gamma0 * ((Complex.I * (A0 : ℂ)) • gamma5 +
        (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3)) * gammaChiral +
      gammaChiral * (gamma0 * ((Complex.I * (A0 : ℂ)) • gamma5 +
        (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3))) =
      (2 : ℂ) • (gamma0 * ((Complex.I * (A0 : ℂ)) • gamma5 +
        (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3)) * gammaChiral) := by
    rw [mul_assoc gamma0, gaugeTerm_comm_gammaChiral A0 S0, ← mul_assoc gamma0,
      ← mul_assoc gammaChiral, gamma0_comm_gammaChiral, mul_assoc gammaChiral, ← two_smul ℂ]
  dsimp only [diracGaugeMat2D]
  set T0 := gamma0 * ((Complex.I * (A0 : ℂ)) • gamma5 +
      (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3))
  set T1 := gamma1 * ((Complex.I * (A1 : ℂ)) • gamma5 +
      (Complex.I * (S1 : ℂ)) • (Complex.I • gamma3))
  set T2 := gamma2 * ((Complex.I * (A2 : ℂ)) • gamma5 +
      (Complex.I * (S2 : ℂ)) • (Complex.I • gamma3))
  calc (T0 + T1 + T2) * gammaChiral + gammaChiral * (T0 + T1 + T2)
    _ = (T0 * gammaChiral + gammaChiral * T0) +
          (T1 * gammaChiral + gammaChiral * T1) +
          (T2 * gammaChiral + gammaChiral * T2) := by
        rw [add_mul, add_mul, mul_add, mul_add]; abel
    _ = _ := by
        rw [h0, gaugeTerm_anticomm_gammaChiral gamma1_mul_gammaChiral_add A1 S1,
          gaugeTerm_anticomm_gammaChiral gamma2_mul_gammaChiral_add A2 S2, add_zero, add_zero]

/-- Anticommutator $\{\slashed{D}_{2D}, \Gamma\}\psi = 2\gamma^0(i A_0 \gamma_5 +
i S_0 i\gamma_3)\Gamma\psi$. -/
theorem diracOp2D_anticomm_gammaChiral (A0 A1 A2 S0 S1 S2 : Plane → ℝ)
    (ψ : Plane → (Fin 4 → ℂ)) {r : Plane} (hψ : DifferentiableAt ℝ ψ r) :
    diracOp2D A0 A1 A2 S0 S1 S2 (fun x ↦ gammaChiral *ᵥ ψ x) r +
      gammaChiral *ᵥ diracOp2D A0 A1 A2 S0 S1 S2 ψ r =
      ((2 : ℂ) • (gamma0 * ((Complex.I * (A0 r : ℂ)) • gamma5 +
        (Complex.I * (S0 r : ℂ)) • (Complex.I • gamma3)) * gammaChiral)) *ᵥ ψ r := by
  have hdX : partialX (fun x ↦ gammaChiral *ᵥ ψ x) r = gammaChiral *ᵥ partialX ψ r := by
    rw [partialX_def, partialX_def, mulVecCLM_fderiv gammaChiral ψ hψ]
  have hdY : partialY (fun x ↦ gammaChiral *ᵥ ψ x) r = gammaChiral *ᵥ partialY ψ r := by
    rw [partialY_def, partialY_def, mulVecCLM_fderiv gammaChiral ψ hψ]
  dsimp only [diracOp2D]
  rw [hdX, hdY]
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  calc _ = ((gamma1 * gammaChiral + gammaChiral * gamma1) *ᵥ partialX ψ r) +
        ((gamma2 * gammaChiral + gammaChiral * gamma2) *ᵥ partialY ψ r) +
        ((diracGaugeMat2D (A0 r) (A1 r) (A2 r) (S0 r) (S1 r) (S2 r) * gammaChiral +
          gammaChiral * diracGaugeMat2D (A0 r) (A1 r) (A2 r) (S0 r) (S1 r) (S2 r)) *ᵥ ψ r) := by
        simp only [Matrix.add_mulVec]; abel
    _ = _ := by
        rw [gamma1_mul_gammaChiral_add, gamma2_mul_gammaChiral_add,
          diracGaugeMat2D_anticomm_gammaChiral, Matrix.zero_mulVec, Matrix.zero_mulVec,
          zero_add, zero_add]

/-- $\{\slashed{D}_{2D}, \Gamma\} = 0$ if and only if $A_0 = S_0 = 0$. -/
theorem diracGaugeMat2D_anticomm_gammaChiral_eq_zero_iff (A0 A1 A2 S0 S1 S2 : ℝ) :
    diracGaugeMat2D A0 A1 A2 S0 S1 S2 * gammaChiral +
      gammaChiral * diracGaugeMat2D A0 A1 A2 S0 S1 S2 = 0 ↔ A0 = 0 ∧ S0 = 0 := by
  rw [diracGaugeMat2D_anticomm_gammaChiral]
  refine ⟨fun h ↦ ?_, fun ⟨hA, hS⟩ ↦ by simp [hA, hS]⟩
  have h1 : gamma0 * ((Complex.I * (A0 : ℂ)) • gamma5 +
      (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3)) * gammaChiral = 0 := by
    simpa [smul_smul] using congrArg (fun M ↦ (2 : ℂ)⁻¹ • M) h
  have h2 : (Complex.I * (A0 : ℂ)) • gamma5 +
      (Complex.I * (S0 : ℂ)) • (Complex.I • gamma3) = 0 := by
    simpa [← mul_assoc, mul_assoc _ gammaChiral gammaChiral, gamma0_mul_gamma0,
      gammaChiral_mul_gammaChiral] using congrArg (fun M ↦ gamma0 * M * gammaChiral) h1
  rw [gamma5_def, gamma3_def, block2x2_smul, block2x2_smul, block2x2_smul, block2x2_add,
    block2x2_eq_zero_iff] at h2
  rcases h2 with ⟨h00, h01, _, _⟩
  exact ⟨by simpa [Complex.I_ne_zero, Complex.ofReal_eq_zero] using congr_fun (congr_fun h00 0) 0,
    by simpa [Complex.I_ne_zero, Complex.ofReal_eq_zero] using congr_fun (congr_fun h01 0) 0⟩

/-- In the bilayer model ($\nu \neq 0$), $\{\slashed{D}_{2D}, \Gamma\}$ vanishes identically
across $\mathbb{R}^2$ if and only if $v = 0$. -/
theorem bilayer_diracOp2D_anticomm_vanishes_iff (v u ν K_D ω θ : ℝ) (hν : ν ≠ 0) :
    (∀ r : Plane,
      diracGaugeMat2D (gaugeA0 v ν K_D ω θ r) (gaugeA1 u ν K_D ω θ r)
        (gaugeA2 u ν K_D ω θ r) (gaugeS0 v ν K_D ω θ r)
        (gaugeS1 u ν K_D ω θ r) (gaugeS2 u ν K_D ω θ r) * gammaChiral +
      gammaChiral * diracGaugeMat2D (gaugeA0 v ν K_D ω θ r) (gaugeA1 u ν K_D ω θ r)
        (gaugeA2 u ν K_D ω θ r) (gaugeS0 v ν K_D ω θ r)
        (gaugeS1 u ν K_D ω θ r) (gaugeS2 u ν K_D ω θ r) = 0) ↔ v = 0 := by
  simp_rw [diracGaugeMat2D_anticomm_gammaChiral_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun hv r ↦ by simp [hv, gaugeA0_def, gaugeS0_def]⟩
  have h0 := (h 0).1
  rw [gaugeA0_def, tunnelingV_def] at h0
  simpa [hν] using h0

/-! ### General Spectral Pairing Theorem -/

/-- Spectral pairing isomorphism: for any $\mathbb{C}$-linear operator $D$ and involution
$\Gamma$ ($\Gamma^2 = 1$) satisfying $D \circ \Gamma = -\Gamma \circ D$, $\Gamma$ induces a
$\mathbb{C}$-linear isomorphism between $\ker(D - \lambda I)$ and $\ker(D + \lambda I)$ for
every $\lambda \in \mathbb{C}$. -/
def spectralPairingEquiv {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D Γ : V →ₗ[ℂ] V) (hΓ : Γ.comp Γ = LinearMap.id) (hAnti : D.comp Γ = -Γ.comp D)
    (lam : ℂ) :
    LinearMap.ker (D - lam • LinearMap.id) ≃ₗ[ℂ] LinearMap.ker (D + lam • LinearMap.id) where
  toFun v := ⟨Γ v.1, by
    have hv : D v.1 = lam • v.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp v.2)
    have hD : D (Γ v.1) = -Γ (D v.1) := LinearMap.congr_fun hAnti v.1
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hD, hv, map_smul, neg_add_cancel]⟩
  invFun w := ⟨Γ w.1, by
    have hw : D w.1 = -(lam • w.1) := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp w.2)
    have hD : D (Γ w.1) = -Γ (D w.1) := LinearMap.congr_fun hAnti w.1
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hD, hw, map_neg, map_smul, neg_neg, sub_self]⟩
  left_inv v := Subtype.ext (LinearMap.congr_fun hΓ v.1)
  right_inv w := Subtype.ext (LinearMap.congr_fun hΓ w.1)
  map_add' u v := Subtype.ext (map_add Γ u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul Γ c v.1)

/-- Equal rank of opposite-eigenvalue eigenspaces $\ker(D - \lambda I)$ and
$\ker(D + \lambda I)$. -/
theorem spectralPairing_rank_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D Γ : V →ₗ[ℂ] V) (hΓ : Γ.comp Γ = LinearMap.id) (hAnti : D.comp Γ = -Γ.comp D)
    (lam : ℂ) :
    Module.rank ℂ (LinearMap.ker (D - lam • LinearMap.id)) =
      Module.rank ℂ (LinearMap.ker (D + lam • LinearMap.id)) :=
  (spectralPairingEquiv D Γ hΓ hAnti lam).rank_eq

/-- Equal finite dimension of opposite-eigenvalue eigenspaces $\ker(D - \lambda I)$ and
$\ker(D + \lambda I)$. -/
theorem spectralPairing_finrank_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D Γ : V →ₗ[ℂ] V) (hΓ : Γ.comp Γ = LinearMap.id) (hAnti : D.comp Γ = -Γ.comp D)
    (lam : ℂ) :
    Module.finrank ℂ (LinearMap.ker (D - lam • LinearMap.id)) =
      Module.finrank ℂ (LinearMap.ker (D + lam • LinearMap.id)) :=
  (spectralPairingEquiv D Γ hΓ hAnti lam).finrank_eq

/-- Restriction of the chiral involution $\Gamma$ to $\ker D$. -/
def kerChiralEndo {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D Γ : V →ₗ[ℂ] V) (hAnti : D.comp Γ = -Γ.comp D) :
    LinearMap.ker D →ₗ[ℂ] LinearMap.ker D where
  toFun v := ⟨Γ v.1, by
    have hv : D v.1 = 0 := LinearMap.mem_ker.mp v.2
    have hD : D (Γ v.1) = -Γ (D v.1) := LinearMap.congr_fun hAnti v.1
    rw [LinearMap.mem_ker, hD, hv, map_zero, neg_zero]⟩
  map_add' u v := Subtype.ext (map_add Γ u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul Γ c v.1)

/-- Direct-sum decomposition of $\ker D$ into $(\pm 1)$-eigenspaces of $\Gamma$:
$\ker D = \ker(\Gamma|_{\ker D} - I) \oplus \ker(\Gamma|_{\ker D} + I)$. -/
theorem ker_chiral_isCompl {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D Γ : V →ₗ[ℂ] V) (hΓ : Γ.comp Γ = LinearMap.id) (hAnti : D.comp Γ = -Γ.comp D) :
    IsCompl
      (LinearMap.ker (kerChiralEndo D Γ hAnti - LinearMap.id))
      (LinearMap.ker (kerChiralEndo D Γ hAnti + LinearMap.id)) := by
  let G := kerChiralEndo D Γ hAnti
  have hG2 : ∀ x : LinearMap.ker D, G (G x) = x :=
    fun x ↦ Subtype.ext (LinearMap.congr_fun hΓ x.1)
  rw [isCompl_iff]; refine ⟨?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]; intro x hx
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply] at hx
    have h1 : G x = x := sub_eq_zero.mp hx.1
    have h2 : G x = -x := eq_neg_of_add_eq_zero_left hx.2
    have h3 : (2 : ℂ) • x = 0 := by
      rw [two_smul]; nth_rw 1 [← h1]; rw [h2, neg_add_cancel]
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    refine Submodule.mem_sup.mpr ⟨((2 : ℂ)⁻¹) • (x + G x), ?_, ((2 : ℂ)⁻¹) • (x - G x), ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_smul, map_add, hG2,
        add_comm (G x) x, sub_self]
    · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_sub, hG2,
        ← smul_add]
      have h0 : (G x - x) + (x - G x) = 0 := by abel
      rw [h0, smul_zero]
    · rw [← smul_add]
      have h2 : (x + G x) + (x - G x) = (2 : ℂ) • x := by rw [two_smul]; abel
      rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

end Papers.arxiv_2301_00824
