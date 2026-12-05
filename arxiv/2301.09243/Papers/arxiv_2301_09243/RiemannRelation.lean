module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuhira Nagano, "On Riemann type relations
   for theta functions on bounded symmetric domains of type I", arXiv:2301.09243,
   https://arxiv.org/abs/2301.09243, DOI: https://doi.org/10.1016/j.laa.2023.05.003. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09243.ThetaSeries

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Riemann-Type Theta Relations on Type $\mathrm{I}$ Hermitian Upper Half-Spaces

This module formalizes Theorem 1.1 of Nagano (`arXiv:2301.09243`),
including both the sharp repaired identity for general imaginary quadratic fields and the sharp
$d = 1$ versus $d = 2$ analysis of the literal statement:

1. **$\mathrm{GL}_h(K)$-covariance of positive-definite Hermitian matrices**:
   `isHermitian_conjTranspose_mul_mul_mapImagQuadComplex` and
   `posDef_conjTranspose_mul_mul_mapImagQuadComplex` establish that
   $Q = T_{\mathbb{C}}^H P T_{\mathbb{C}}$ is positive-definite Hermitian whenever
   $T \in \mathrm{GL}_h(K)$ and $P$ is positive-definite Hermitian.
2. **Repaired Theorem 1.1 and integral-inverse specializations**:
   `hermitianThetaChar_riemannRel_repaired` proves the Riemann-type theta relation for every
   positive squarefree $d$ using the repaired dual scaling
   $\widetilde{B} = (\sqrt{-d})^{-1}\widehat{B}$ (`tildeMat d`) and character orthogonality on
   $G_2$ (`thetaGroupG2`). When $T^{-1} \in \mathrm{Mat}(h, h; \mathfrak{O}_K)$, $G_2$ collapses to
   $\{0\}$, yielding `hermitianThetaChar_riemannRel_of_inv_mem_intMat` and
   `hermitianThetaChar_riemannRel_zero_right_of_inv_mem_intMat`.
3. **Literal Theorem 1.1 for $d = 1$ vs. failure for $d = 2$**:
   `hermitianThetaChar_riemannRel_literal_one` proves the literal $\widehat{B}$ relation for
   $K = \mathbb{Q}(\sqrt{-1})$ via unit reindexing by $\omega = i \in \mathbb{Z}[i]^\times$, while
   `not_hermitianThetaChar_riemannRel_literal_two` refutes literal Theorem 1.1 for $d = 2$ at
   $g = h = 1$, $T = 2 I_1$, $P = I_1$, $A_0 = B_0 = 0$, $W = i I_1$.

## Main declarations

* `isHermitian_conjTranspose_mul_mul_mapImagQuadComplex`,
  `posDef_conjTranspose_mul_mul_mapImagQuadComplex`
* `riemannSummand_tilde_wellDef_left`, `riemannSummand_tilde_wellDef_right`,
  `hermitianThetaChar_riemannRel_repaired`,
  `hermitianThetaChar_riemannRel_of_inv_mem_intMat`,
  `hermitianThetaChar_riemannRel_zero_right_of_inv_mem_intMat`
* `riemannSummand_hat_wellDef_left`, `riemannSummand_hat_wellDef_right_one`,
  `hermitianThetaChar_riemannRel_literal_one`,
  `twoScalarGLTwo`, `riemannSummand_hat_wellDef_right_two_scale2`,
  `not_hermitianThetaChar_riemannRel_literal_two`

## Source correspondence

* Positive-definite covariance $Q = {}^t\overline{T} P T$ in `\label{ThmRiemannRel}`
  (lines 382–383): `isHermitian_conjTranspose_mul_mul_mapImagQuadComplex`,
  `posDef_conjTranspose_mul_mul_mapImagQuadComplex`.
* Theorem 1.1 (`\label{ThmRiemannRel}`, eq. `\label{RiemannRel}`, lines 372–459):
  `hermitianThetaChar_riemannRel_repaired`, `hermitianThetaChar_riemannRel_literal_one`,
  `not_hermitianThetaChar_riemannRel_literal_two`,
  `hermitianThetaChar_riemannRel_of_inv_mem_intMat`,
  `hermitianThetaChar_riemannRel_zero_right_of_inv_mem_intMat`.

## Formalization Notes

* **Erratum 2 (`\label{ThmRiemannRel}`, eq. (1.6), lines 372–395)**: Because Lemma 1.1 misses
  the factor $\sqrt{-d}$ for $d > 1$, the literal Riemann-type
  relation using $\widehat{B}$ (`hatMat d B`) holds for $d = 1$
  (`hermitianThetaChar_riemannRel_literal_one`) but fails for $d = 2$ at $g = h = 1$,
  $T = 2 I_1$, $P = I_1$, $A_0 = B_0 = 0$, $W = i I_1$
  (`not_hermitianThetaChar_riemannRel_literal_two`, where the LHS equals $\Theta(4 i)$ while the
  RHS sums over $\mathrm{Re}(n) \in 2\mathbb{Z}$ and equals $\Theta(2 i)$). Replacing
  $\widehat{B}$ with $\widetilde{B} = (\sqrt{-d})^{-1}\widehat{B}$ (`tildeMat d B`) restores
  Theorem 1.1 for every positive squarefree $d$ (`hermitianThetaChar_riemannRel_repaired`).
-/

public section

open Complex Filter Matrix NumberField Polynomial Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2301_09243

open scoped Papers.arxiv_2301_09243

/-! ### 1. Positive-Definite Covariance and Quotient-Group Helpers -/

section CovarianceAndHelpers

/-- For $T \in \mathrm{GL}_h(K)$ and Hermitian $P \in \mathrm{Mat}(h, h; \mathbb{C})$,
$Q = T_{\mathbb{C}}^H P T_{\mathbb{C}}$ is Hermitian. -/
theorem isHermitian_conjTranspose_mul_mul_mapImagQuadComplex (d : ℕ) {h : ℕ}
    (T : GL (Fin h) (ImagQuadField d)) {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.IsHermitian) :
    ((mapImagQuadComplex d T.val)ᴴ * P * mapImagQuadComplex d T.val).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul (mapImagQuadComplex d T.val) hP

/-- For $T \in \mathrm{GL}_h(K)$ and positive-definite Hermitian
$P \in \mathrm{Mat}(h, h; \mathbb{C})$, $Q = T_{\mathbb{C}}^H P T_{\mathbb{C}}$ is
positive-definite Hermitian. -/
theorem posDef_conjTranspose_mul_mul_mapImagQuadComplex (d : ℕ) {h : ℕ}
    (T : GL (Fin h) (ImagQuadField d)) {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef) :
    ((mapImagQuadComplex d T.val)ᴴ * P * mapImagQuadComplex d T.val).PosDef := by
  have hmul : mapImagQuadComplex d T⁻¹.val * mapImagQuadComplex d T.val = 1 := by
    rw [mapImagQuadComplex_mul, Units.inv_mul]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  refine hP.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h := congrArg (mapImagQuadComplex d T⁻¹.val).mulVec hxy
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec,
    Matrix.one_mulVec] at h

/-- `Fintype` instance on the finite quotient group `thetaGroupG1 d g h T`. -/
noncomputable instance instFintypeThetaGroupG1 (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) : Fintype (thetaGroupG1 d g h T) :=
  Fintype.ofFinite _

/-- `Fintype` instance on the finite quotient group `thetaGroupG2 d g h T`. -/
noncomputable instance instFintypeThetaGroupG2 (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) : Fintype (thetaGroupG2 d g h T) :=
  Fintype.ofFinite _

private lemma squarefree_one_nat : Squarefree (1 : ℕ) := squarefree_one

private lemma squarefree_two_nat : Squarefree (2 : ℕ) :=
  Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdvd ↦ by
    have := Nat.le_of_dvd (by decide) hdvd; have := hp.two_le; nlinarith

private lemma isIntegral_intCast_imagQuadField (d : ℕ) (k : ℤ) :
    IsIntegral ℤ (k : ImagQuadField d) := ⟨X - C k, monic_X_sub_C k, by simp⟩

private lemma isIntegral_omega_imagQuadField (d : ℕ) :
    IsIntegral ℤ (QuadraticAlgebra.omega : ImagQuadField d) := by
  have hsq : (QuadraticAlgebra.omega : ImagQuadField d) ^ 2 = ⟨-(d : ℚ), 0⟩ := by
    ext <;> simp [sq]
  exact ⟨X ^ 2 + C (d : ℤ), monic_X_pow_add_C (d : ℤ) (by decide), by simp [hsq]⟩

private lemma inv_natCast_imagQuadField (d n : ℕ) [NeZero d] [NeZero n] :
    ((n : ImagQuadField d)⁻¹ : ImagQuadField d) = ⟨(n : ℚ)⁻¹, 0⟩ := by
  have hn : (n : ImagQuadField d) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply mul_left_cancel₀ hn; rw [mul_inv_cancel₀ hn]; ext <;> simp

private lemma isIntegral_imagQuadField_iff_ne_one {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) (z : ImagQuadField d) :
    IsIntegral ℤ z ↔ (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b) := by
  rw [isIntegral_iff_exists_int_add_mul_imagQuadDelta hsf z,
    coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ?_⟩⟩
  · exact ⟨⟨a, by simp [hab]⟩, ⟨b, by simp [hab]⟩⟩
  · ext <;> simp [ha, hb]

private noncomputable def finOneRingOfIntegersEquiv (d : ℕ) [NeZero d] (hsf : Squarefree d) :
    (Fin 1 → 𝓞 (ImagQuadField d)) ≃ ℤ × ℤ :=
  (Equiv.funUnique (Fin 1) (𝓞 (ImagQuadField d))).trans
    (ringOfIntegersCoordEquiv d hsf).symm.toEquiv

private lemma finOneRingOfIntegersEquiv_symm_apply {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (hd4 : (-(d : ℤ)) % 4 ≠ 1) (p : ℤ × ℤ) :
    (((finOneRingOfIntegersEquiv d hsf).symm p 0 : 𝓞 (ImagQuadField d)) : ImagQuadField d) =
      ⟨(p.1 : ℚ), (p.2 : ℚ)⟩ := by
  change (((ringOfIntegersCoordEquiv d hsf) p : 𝓞 (ImagQuadField d)) : ImagQuadField d) = _
  ext <;> simp [ringOfIntegersCoordEquiv_apply, zsmul_eq_mul,
    coe_imagQuadDelta_of_mod_four_ne_one hsf hd4]

private lemma thetaGroupG1_out_eq {d g h : ℕ} [NeZero d] (T : GL (Fin h) (ImagQuadField d))
    (A : thetaGroupG1 d g h T) : thetaGroupG1Mk d g h T (Quotient.out A) = A := by
  change Quotient.mk'' (Quotient.out (A : Quotient _)) = (A : Quotient _)
  exact Quotient.out_eq' _

private lemma thetaGroupG2_out_eq {d g h : ℕ} [NeZero d] (T : GL (Fin h) (ImagQuadField d))
    (B : thetaGroupG2 d g h T) : thetaGroupG2Mk d g h T (Quotient.out B) = B := by
  change Quotient.mk'' (Quotient.out (B : Quotient _)) = (B : Quotient _)
  exact Quotient.out_eq' _

private lemma thetaGroupG1_liftOn'_mk {d g h : ℕ} [NeZero d]
    {T : GL (Fin h) (ImagQuadField d)} {α : Type*}
    (x : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ))
    (f : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) → α)
    (hf : ∀ a b, QuotientAddGroup.leftRel _ a b → f a = f b) :
    Quotient.liftOn' (thetaGroupG1Mk d g h T x) f hf = f x := rfl

private lemma thetaGroupG2_liftOn'_mk {d g h : ℕ} [NeZero d]
    {T : GL (Fin h) (ImagQuadField d)} {α : Type*}
    (x : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val))
    (f : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val) → α)
    (hf : ∀ a b, QuotientAddGroup.leftRel _ a b → f a = f b) :
    Quotient.liftOn' (thetaGroupG2Mk d g h T x) f hf = f x := rfl

/-- Induction principle on `thetaGroupG1 d g h T` along `thetaGroupG1Mk`. -/
theorem thetaGroupG1_inductionOn {d g h : ℕ} [NeZero d] {T : GL (Fin h) (ImagQuadField d)}
    {motive : thetaGroupG1 d g h T → Prop} (A : thetaGroupG1 d g h T)
    (h : ∀ x : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ),
      motive (thetaGroupG1Mk d g h T x)) : motive A :=
  Quotient.inductionOn' A h

/-- Induction principle on `thetaGroupG2 d g h T` along `thetaGroupG2Mk`. -/
theorem thetaGroupG2_inductionOn {d g h : ℕ} [NeZero d] {T : GL (Fin h) (ImagQuadField d)}
    {motive : thetaGroupG2 d g h T → Prop} (B : thetaGroupG2 d g h T)
    (h : ∀ x : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val),
      motive (thetaGroupG2Mk d g h T x)) : motive B :=
  Quotient.inductionOn' B h

/-- Congruence principle for `Quotient.liftOn'` on `thetaGroupG1 d g h T`. -/
theorem thetaGroupG1_liftOn_congr {d g h : ℕ} [NeZero d]
    {T : GL (Fin h) (ImagQuadField d)} {α : Type*}
    {f₁ f₂ : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) → α}
    {hf₁ : ∀ a b, QuotientAddGroup.leftRel _ a b → f₁ a = f₁ b}
    {hf₂ : ∀ a b, QuotientAddGroup.leftRel _ a b → f₂ a = f₂ b}
    (A : thetaGroupG1 d g h T) (h : ∀ x, f₁ x = f₂ x) :
    Quotient.liftOn' A f₁ hf₁ = Quotient.liftOn' A f₂ hf₂ :=
  Quotient.inductionOn' A h

private lemma exp_two_pi_I_ratCast_int (k : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ((k : ℚ) : ℂ)) = 1 := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℚ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I k

private lemma exp_int_mul_pi_mul_I (k : ℤ) :
    Complex.exp ((k : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I]
  | negSucc n =>
    rw [Int.cast_negSucc, zpow_negSucc]
    have harg : (-(n + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) =
        -((n + 1 : ℕ) * (Real.pi * Complex.I)) := by push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma re_dotProduct_imagQuadToComplex (d g : ℕ) (u v : Fin g → ImagQuadField d) :
    (star (fun i ↦ imagQuadToComplex d (u i)) ⬝ᵥ fun i ↦ imagQuadToComplex d (v i)).re =
      (((∑ i, star (u i) * v i).re : ℚ) : ℝ) := by
  have hdot : (star (fun i ↦ imagQuadToComplex d (u i)) ⬝ᵥ fun i ↦ imagQuadToComplex d (v i)) =
      imagQuadToComplex d (∑ i, star (u i) * v i) := by simp [dotProduct, map_sum]
  rw [hdot, re_imagQuadToComplex]

private lemma normSq_ofReal_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

private lemma star_mul_I_mul_ofReal_add_mul_I (x y : ℝ) :
    star ((x : ℂ) + (y : ℂ) * Complex.I) * (Complex.I * ((x : ℂ) + (y : ℂ) * Complex.I)) =
      Complex.I * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination -(y : ℂ) ^ 2 * Complex.I * Complex.I_sq

private lemma exp_two_pi_I_re_trace_tildeMat_eq_one_of_mem_sup_of_mem_inf {d g h : ℕ} [NeZero d]
    (hsf : Squarefree d) (T : GL (Fin h) (ImagQuadField d))
    {M C : Matrix (Fin g) (Fin h) (ImagQuadField d)}
    (hM : M ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h)
    (hC : C ∈ rightMulIntMatAddSubgroup d g h T⁻¹.val ⊓ intMatAddSubgroup d g h) :
    Complex.exp (2 * ↑Real.pi * Complex.I *
      ↑(Matrix.trace ((mapImagQuadComplex d M)ᴴ *
        mapImagQuadComplex d (tildeMat d C))).re) = 1 := by
  obtain ⟨k, hk⟩ := exists_int_re_trace_tildeMat_of_mem_sup_of_mem_inf hsf T hM hC
  rw [mapImagQuadComplex_def, mapImagQuadComplex_def, hk]
  exact_mod_cast exp_two_pi_I_ratCast_int k

/-- Left coset invariance of the repaired Theorem 1.1 summand on `G₁`. -/
theorem riemannSummand_tilde_wellDef_left {d g h : ℕ} [NeZero d]
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (P : Matrix (Fin h) (Fin h) ℂ)
    (W : Matrix (Fin g) (Fin g) ℂ) (T : GL (Fin h) (ImagQuadField d))
    (B' : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val))
    (A₁ A₂ : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ))
    (hA : QuotientAddGroup.leftRel
      ((intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h (T.val)ᴴ)) A₁ A₂) :
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
          mapImagQuadComplex d (tildeMat d B'.1))).re) *
      hermitianThetaChar d P (A₀ + A₁.1) (B₀ + tildeMat d B'.1) W =
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
          mapImagQuadComplex d (tildeMat d B'.1))).re) *
      hermitianThetaChar d P (A₀ + A₂.1) (B₀ + tildeMat d B'.1) W := by
  congr 1
  have hrel : -A₁.1 + A₂.1 ∈ intMatAddSubgroup d g h :=
    AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hA)
  have heq : (A₀ + A₁.1) - (A₀ + A₂.1) = -(-A₁.1 + A₂.1) := by abel
  exact hermitianThetaChar_congr_intMat d P (B₀ + tildeMat d B'.1) (heq ▸ neg_mem hrel) W

/-- Right coset invariance of the repaired Theorem 1.1 summand on `G₂`. -/
theorem riemannSummand_tilde_wellDef_right {d g h : ℕ} [NeZero d] (hsf : Squarefree d)
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (P : Matrix (Fin h) (Fin h) ℂ)
    (W : Matrix (Fin g) (Fin g) ℂ) (T : GL (Fin h) (ImagQuadField d))
    (A' : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ))
    (B₁ B₂ : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val))
    (hB : QuotientAddGroup.leftRel
      ((intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h T⁻¹.val)) B₁ B₂) :
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
          mapImagQuadComplex d (tildeMat d B₁.1))).re) *
      hermitianThetaChar d P (A₀ + A'.1) (B₀ + tildeMat d B₁.1) W =
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
          mapImagQuadComplex d (tildeMat d B₂.1))).re) *
      hermitianThetaChar d P (A₀ + A'.1) (B₀ + tildeMat d B₂.1) W := by
  rw [hermitianThetaChar_def, hermitianThetaChar_def, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  set N_K : Matrix (Fin g) (Fin h) (ImagQuadField d) :=
    N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))
  have hN_K : N_K ∈ intMatAddSubgroup d g h := by
    dsimp only [N_K]; rw [← coe_intMatAddEquiv_apply]; exact (intMatAddEquiv d g h N).2
  set M : Matrix (Fin g) (Fin h) (ImagQuadField d) := A'.1 + N_K
  have hM : M ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h :=
    AddSubgroup.add_mem_sup A'.2 hN_K
  set C : Matrix (Fin g) (Fin h) (ImagQuadField d) := -B₁.1 + B₂.1
  have hC : C ∈ rightMulIntMatAddSubgroup d g h T⁻¹.val ⊓ intMatAddSubgroup d g h :=
    ⟨add_mem (AddSubgroup.neg_mem _ B₁.2) B₂.2,
      AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hB)⟩
  rw [← mul_one (Complex.exp _ * hermitianThetaCharTerm _ _ _ _ _ _),
    ← exp_two_pi_I_re_trace_tildeMat_eq_one_of_mem_sup_of_mem_inf hsf T hM hC,
    hermitianThetaCharTerm_def, hermitianThetaCharTerm_def, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hX : N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d)) + (A₀ + A'.1) =
      M + A₀ := by simp only [M, N_K]; abel
  rw [hX]
  simp only [mapImagQuadComplex_def, re_trace_conjTranspose_mul_map_imagQuadToComplex, C,
    tildeMat_add, tildeMat_neg, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_neg, Matrix.trace_add, Matrix.trace_neg, QuadraticAlgebra.re_add,
    QuadraticAlgebra.re_neg]
  push_cast; ring

private noncomputable def rightMulConjTransposeEquiv (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) :
    Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)) ≃
      ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) where
  toFun N := ⟨(intMatAddEquiv d g h N).1 * (T.val)ᴴ,
    mem_rightMulIntMatAddSubgroup_iff.mpr ⟨(intMatAddEquiv d g h N).1,
      (intMatAddEquiv d g h N).2, rfl⟩⟩
  invFun M := (intMatAddEquiv d g h).symm
    ⟨M.1 * (T⁻¹.val)ᴴ, (mem_rightMulIntMatAddSubgroup_conjTranspose_iff T M.1).mp M.2⟩
  left_inv N := by
    have hmul : (T.val)ᴴ * (T⁻¹.val)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
    apply (intMatAddEquiv d g h).injective; apply Subtype.ext; dsimp only
    rw [AddEquiv.apply_symm_apply]; dsimp only; rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  right_inv M := by
    have hmul : (T⁻¹.val)ᴴ * (T.val)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]
    apply Subtype.ext; dsimp only; rw [AddEquiv.apply_symm_apply]; dsimp only
    rw [Matrix.mul_assoc, hmul, Matrix.mul_one]

private noncomputable def thetaGroupG1ProdIntMatEquivSup (d g h : ℕ) [NeZero d]
    (T : GL (Fin h) (ImagQuadField d)) :
    (thetaGroupG1 d g h T × Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) ≃
      ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h) where
  toFun p := ⟨(Quotient.out p.1).1 + (intMatAddEquiv d g h p.2).1,
    AddSubgroup.add_mem_sup (Quotient.out p.1).2 (intMatAddEquiv d g h p.2).2⟩
  invFun M :=
    let hex := AddSubgroup.mem_sup.mp M.2
    let x : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) := ⟨hex.choose, hex.choose_spec.1⟩
    let A : thetaGroupG1 d g h T := thetaGroupG1Mk d g h T x
    have hdiff : x.1 - (Quotient.out A).1 ∈ intMatAddSubgroup d g h :=
      (thetaGroupG1Mk_eq_iff T x (Quotient.out A)).mp (thetaGroupG1_out_eq T A).symm
    (A, (intMatAddEquiv d g h).symm ⟨hex.choose_spec.2.choose + (x.1 - (Quotient.out A).1),
      add_mem hex.choose_spec.2.choose_spec.1 hdiff⟩)
  left_inv p := by
    dsimp only
    set M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h) :=
      ⟨(Quotient.out p.1).1 + (intMatAddEquiv d g h p.2).1,
        AddSubgroup.add_mem_sup (Quotient.out p.1).2 (intMatAddEquiv d g h p.2).2⟩
    let hex := AddSubgroup.mem_sup.mp M.2
    let x : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) := ⟨hex.choose, hex.choose_spec.1⟩
    have hxy : x.1 + hex.choose_spec.2.choose =
        (Quotient.out p.1).1 + (intMatAddEquiv d g h p.2).1 := hex.choose_spec.2.choose_spec.2
    have hA : thetaGroupG1Mk d g h T x = p.1 := by
      have hsub : x.1 - (Quotient.out p.1).1 ∈ intMatAddSubgroup d g h := by
        have heq : x.1 - (Quotient.out p.1).1 =
            (intMatAddEquiv d g h p.2).1 - hex.choose_spec.2.choose := by
          calc x.1 - (Quotient.out p.1).1
              = (x.1 + hex.choose_spec.2.choose) - (Quotient.out p.1).1 -
                  hex.choose_spec.2.choose := by abel
            _ = (intMatAddEquiv d g h p.2).1 - hex.choose_spec.2.choose := by rw [hxy]; abel
        rw [heq]; exact sub_mem (intMatAddEquiv d g h p.2).2 hex.choose_spec.2.choose_spec.1
      rw [(thetaGroupG1Mk_eq_iff T x (Quotient.out p.1)).mpr hsub, thetaGroupG1_out_eq]
    refine Prod.ext hA ?_
    apply (intMatAddEquiv d g h).injective; apply Subtype.ext
    rw [AddEquiv.apply_symm_apply]; dsimp only; rw [hA]
    calc hex.choose_spec.2.choose + (x.1 - (Quotient.out p.1).1)
        = (x.1 + hex.choose_spec.2.choose) - (Quotient.out p.1).1 := by abel
      _ = (intMatAddEquiv d g h p.2).1 := by rw [hxy]; abel
  right_inv M := by
    dsimp only
    let hex := AddSubgroup.mem_sup.mp M.2
    let x : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) := ⟨hex.choose, hex.choose_spec.1⟩
    let A : thetaGroupG1 d g h T := thetaGroupG1Mk d g h T x
    apply Subtype.ext; dsimp only; rw [AddEquiv.apply_symm_apply]; dsimp only
    calc (Quotient.out A).1 + (hex.choose_spec.2.choose + (x.1 - (Quotient.out A).1))
        = x.1 + hex.choose_spec.2.choose := by abel
      _ = M.1 := hex.choose_spec.2.choose_spec.2

private lemma sum_thetaGroupG2_char {d g h : ℕ} [NeZero d] (hsf : Squarefree d)
    (T : GL (Fin h) (ImagQuadField d))
    (M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h))
    [Decidable (M.1 ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ)] :
    (∑ B : thetaGroupG2 d g h T,
      Complex.exp (2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex d M.1)ᴴ *
          mapImagQuadComplex d (tildeMat d (Quotient.out B).1))).re)) =
    if M.1 ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ then
      (Fintype.card (thetaGroupG2 d g h T) : ℂ)
    else 0 := by
  let ψ : thetaGroupG2 d g h T → ℂ := fun B ↦
    Complex.exp (2 * ↑Real.pi * Complex.I *
      ↑(Matrix.trace ((mapImagQuadComplex d M.1)ᴴ *
        mapImagQuadComplex d (tildeMat d (Quotient.out B).1))).re)
  change ∑ B : thetaGroupG2 d g h T, ψ B = _
  by_cases hM₁ : M.1 ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ
  · simp only [hM₁, ↓reduceIte]
    have hall : ∀ B : thetaGroupG2 d g h T, ψ B = 1 := fun B ↦ by
      obtain ⟨k, hk⟩ := (lemRingInt_repaired hsf T M.1).mpr hM₁
        (Quotient.out B).1 (Quotient.out B).2
      dsimp only [ψ]; rw [mapImagQuadComplex_def, mapImagQuadComplex_def, hk]
      exact_mod_cast exp_two_pi_I_ratCast_int k
    simp [hall]
  · simp only [hM₁, ↓reduceIte]
    have hmul : ∀ B₁ B₂ : thetaGroupG2 d g h T, ψ (B₁ + B₂) = ψ B₁ * ψ B₂ := fun B₁ B₂ ↦ by
      have hmk_add : thetaGroupG2Mk d g h T (Quotient.out B₁ + Quotient.out B₂) = B₁ + B₂ := by
        rw [map_add, thetaGroupG2_out_eq, thetaGroupG2_out_eq]
      have hsub : (Quotient.out (B₁ + B₂)).1 - (Quotient.out B₁ + Quotient.out B₂).1 ∈
          intMatAddSubgroup d g h :=
        (thetaGroupG2Mk_eq_iff T (Quotient.out (B₁ + B₂)) (Quotient.out B₁ + Quotient.out B₂)).mp
          ((thetaGroupG2_out_eq T (B₁ + B₂)).trans hmk_add.symm)
      have hsub' : -(Quotient.out (B₁ + B₂)).1 +
          ((Quotient.out B₁).1 + (Quotient.out B₂).1) ∈ intMatAddSubgroup d g h := by
        have heq : -(Quotient.out (B₁ + B₂)).1 + ((Quotient.out B₁).1 + (Quotient.out B₂).1) =
            -((Quotient.out (B₁ + B₂)).1 - (Quotient.out B₁ + Quotient.out B₂).1) := by
          simp only [AddSubgroup.coe_add]; abel
        rw [heq]; exact AddSubgroup.neg_mem _ hsub
      have hC : -(Quotient.out (B₁ + B₂)).1 +
          ((Quotient.out B₁).1 + (Quotient.out B₂).1) ∈
          rightMulIntMatAddSubgroup d g h T⁻¹.val ⊓ intMatAddSubgroup d g h :=
        ⟨add_mem (AddSubgroup.neg_mem _ (Quotient.out (B₁ + B₂)).2)
            (add_mem (Quotient.out B₁).2 (Quotient.out B₂).2), hsub'⟩
      dsimp only [ψ]
      rw [← mul_one (Complex.exp _),
        ← exp_two_pi_I_re_trace_tildeMat_eq_one_of_mem_sup_of_mem_inf hsf T M.2 hC,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [mapImagQuadComplex_def, re_trace_conjTranspose_mul_map_imagQuadToComplex,
        tildeMat_add, tildeMat_neg, Matrix.mul_add, Matrix.mul_neg, Matrix.trace_add,
        Matrix.trace_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg]
      push_cast; ring
    have hnotall : ¬ ∀ B' ∈ rightMulIntMatAddSubgroup d g h T⁻¹.val,
        ∃ k : ℤ,
          (Matrix.trace ((M.1.map (imagQuadToComplex d))ᴴ *
            (tildeMat d B').map (imagQuadToComplex d))).re = k :=
      fun h ↦ hM₁ ((lemRingInt_repaired hsf T M.1).mp h)
    rw [not_forall] at hnotall; obtain ⟨B', hB'⟩ := hnotall
    rw [not_imp, not_exists] at hB'; obtain ⟨hB', hB'_not_int⟩ := hB'
    let B₀ : thetaGroupG2 d g h T := thetaGroupG2Mk d g h T ⟨B', hB'⟩
    have hψB₀ : ψ B₀ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
      have hrel : QuotientAddGroup.leftRel
          ((intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h T⁻¹.val))
          (Quotient.out B₀) ⟨B', hB'⟩ := Quotient.exact' (thetaGroupG2_out_eq T B₀)
      have hC : -(Quotient.out B₀).1 + B' ∈
          rightMulIntMatAddSubgroup d g h T⁻¹.val ⊓ intMatAddSubgroup d g h :=
        ⟨add_mem (AddSubgroup.neg_mem _ (Quotient.out B₀).2) hB',
          AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hrel)⟩
      obtain ⟨k₂, hk₂⟩ := exists_int_re_trace_tildeMat_of_mem_sup_of_mem_inf hsf T M.2 hC
      rw [re_trace_conjTranspose_mul_map_imagQuadToComplex] at hk₂
      have hk_re : ((Matrix.trace ((mapImagQuadComplex d M.1)ᴴ *
          mapImagQuadComplex d (tildeMat d (Quotient.out B₀).1))).re : ℂ) = (k : ℂ) := by
        have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        apply mul_left_cancel₀ hpi; linear_combination hk
      have hk₁ : (((Matrix.trace (M.1ᴴ * tildeMat d (Quotient.out B₀).1)).re : ℚ) : ℝ) = k := by
        rw [mapImagQuadComplex_def, mapImagQuadComplex_def,
          re_trace_conjTranspose_mul_map_imagQuadToComplex] at hk_re
        exact_mod_cast hk_re
      refine hB'_not_int (k + k₂) ?_
      rw [re_trace_conjTranspose_mul_map_imagQuadToComplex]
      have halg : (Matrix.trace (M.1ᴴ * tildeMat d B')).re =
          (Matrix.trace (M.1ᴴ * tildeMat d (Quotient.out B₀).1)).re +
          (Matrix.trace (M.1ᴴ * tildeMat d (-(Quotient.out B₀).1 + B'))).re := by
        simp only [tildeMat_add, tildeMat_neg, Matrix.mul_add, Matrix.mul_neg, Matrix.trace_add,
          Matrix.trace_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg]; ring
      have hreal : (((Matrix.trace (M.1ᴴ * tildeMat d B')).re : ℚ) : ℝ) =
          (((Matrix.trace (M.1ᴴ * tildeMat d (Quotient.out B₀).1)).re : ℚ) : ℝ) +
          (((Matrix.trace (M.1ᴴ * tildeMat d (-(Quotient.out B₀).1 + B'))).re : ℚ) : ℝ) := by
        exact_mod_cast halg
      push_cast; linarith
    set S : ℂ := ∑ B : thetaGroupG2 d g h T, ψ B
    have hshift : S = ψ B₀ * S := by
      dsimp only [S]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft B₀) ψ]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun B _ ↦ hmul B₀ B
    have hzero : (ψ B₀ - 1) * S = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hψB₀)

end CovarianceAndHelpers

/-! ### 2. Repaired Theorem 1.1 and Integral-Inverse Specializations -/

section TheoremOneOne

private noncomputable def riemannBaseTerm (d : ℕ) {g h : ℕ}
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (P : Matrix (Fin h) (Fin h) ℂ)
    (W : Matrix (Fin g) (Fin g) ℂ) (M : Matrix (Fin g) (Fin h) (ImagQuadField d)) : ℂ :=
  let Y : Matrix (Fin g) (Fin h) ℂ := mapImagQuadComplex d (M + A₀)
  Complex.exp (↑Real.pi * Complex.I * Matrix.trace (Yᴴ * W * Y * P) +
    2 * ↑Real.pi * Complex.I * ↑(Matrix.trace (Yᴴ * mapImagQuadComplex d B₀)).re)

private lemma hermitianThetaChar_riemannRel_lhs {d : ℕ} [NeZero d] {g h : ℕ}
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (T : GL (Fin h) (ImagQuadField d))
    (P : Matrix (Fin h) (Fin h) ℂ) (W : Matrix (Fin g) (Fin g) ℂ) :
    hermitianThetaChar d ((mapImagQuadComplex d T.val)ᴴ * P * mapImagQuadComplex d T.val)
      (A₀ * (T⁻¹.val)ᴴ) (B₀ * T.val) W =
    ∑' M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ), riemannBaseTerm d A₀ B₀ P W M.1 := by
  rw [hermitianThetaChar_def, ← (rightMulConjTransposeEquiv d g h T).tsum_eq]
  refine tsum_congr fun N ↦ ?_
  rw [hermitianThetaCharTerm_def]
  have hN1 : (rightMulConjTransposeEquiv d g h T N).1 = (intMatAddEquiv d g h N).1 * (T.val)ᴴ := rfl
  dsimp only [riemannBaseTerm]
  rw [hN1]
  simp only [coe_intMatAddEquiv_apply]
  congr 1
  set N_K : Matrix (Fin g) (Fin h) (ImagQuadField d) :=
    N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))
  set M : Matrix (Fin g) (Fin h) (ImagQuadField d) := N_K * (T.val)ᴴ
  set Y : Matrix (Fin g) (Fin h) ℂ := mapImagQuadComplex d (M + A₀)
  set Tℂ : Matrix (Fin h) (Fin h) ℂ := mapImagQuadComplex d T.val
  set TinvHℂ : Matrix (Fin h) (Fin h) ℂ := mapImagQuadComplex d (T⁻¹.val)ᴴ
  have hX : mapImagQuadComplex d (N_K + A₀ * (T⁻¹.val)ᴴ) = Y * TinvHℂ := by
    have hmul : (T.val)ᴴ * (T⁻¹.val)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
    have hX_alg : N_K + A₀ * (T⁻¹.val)ᴴ = (M + A₀) * (T⁻¹.val)ᴴ := by
      rw [Matrix.add_mul]; dsimp only [M]; rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    rw [hX_alg, mapImagQuadComplex_mul]
  have hTTinv : Tℂ * TinvHℂᴴ = 1 := by
    dsimp only [Tℂ, TinvHℂ]
    rw [mapImagQuadComplex_conjTranspose, Matrix.conjTranspose_conjTranspose,
      mapImagQuadComplex_mul, Units.mul_inv]
    exact Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hTinvT : TinvHℂ * Tℂᴴ = 1 := by
    rw [← Matrix.conjTranspose_conjTranspose TinvHℂ, ← Matrix.conjTranspose_mul, hTTinv,
      Matrix.conjTranspose_one]
  have htr1 : Matrix.trace ((Y * TinvHℂ)ᴴ * W * (Y * TinvHℂ) * (Tℂᴴ * P * Tℂ)) =
      Matrix.trace (Yᴴ * W * Y * P) := by
    rw [Matrix.conjTranspose_mul]
    have hassoc : TinvHℂᴴ * Yᴴ * W * (Y * TinvHℂ) * (Tℂᴴ * P * Tℂ) =
        TinvHℂᴴ * (((Yᴴ * W * Y) * (TinvHℂ * Tℂᴴ)) * P * Tℂ) := by simp only [Matrix.mul_assoc]
    rw [hassoc, hTinvT, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, hTTinv,
      Matrix.mul_one]
  have htr2 : Matrix.trace ((Y * TinvHℂ)ᴴ * mapImagQuadComplex d (B₀ * T.val)) =
      Matrix.trace (Yᴴ * mapImagQuadComplex d B₀) := by
    have hBT : mapImagQuadComplex d (B₀ * T.val) = mapImagQuadComplex d B₀ * Tℂ :=
      Matrix.ext fun i j ↦ by
        simp [mapImagQuadComplex_apply, Matrix.mul_apply, map_sum, map_mul, Tℂ]
    rw [Matrix.conjTranspose_mul, hBT]
    have hassoc : TinvHℂᴴ * Yᴴ * (mapImagQuadComplex d B₀ * Tℂ) =
        TinvHℂᴴ * (Yᴴ * mapImagQuadComplex d B₀ * Tℂ) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hTTinv, Matrix.mul_one]
  rw [hX, htr1, htr2]

private lemma hermitianThetaChar_riemannRel_inner_sum {d : ℕ} [NeZero d] {g h : ℕ}
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (T : GL (Fin h) (ImagQuadField d))
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf)
    (B' : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val)) :
    (∑ A : thetaGroupG1 d g h T,
      Quotient.liftOn' A
        (fun A' ↦
          Complex.exp (-2 * ↑Real.pi * Complex.I *
              ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
                mapImagQuadComplex d (tildeMat d B'.1))).re) *
            hermitianThetaChar d P (A₀ + A'.1) (B₀ + tildeMat d B'.1) W)
        (fun A₁ A₂ hA ↦ riemannSummand_tilde_wellDef_left A₀ B₀ P W T B' A₁ A₂ hA)) =
    ∑' M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h),
      riemannBaseTerm d A₀ B₀ P W M.1 *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ↑(Matrix.trace ((mapImagQuadComplex d M.1)ᴴ *
            mapImagQuadComplex d (tildeMat d B'.1))).re) := by
  let termPair : (thetaGroupG1 d g h T × Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d))) → ℂ :=
    fun p ↦
      Complex.exp (-2 * ↑Real.pi * Complex.I *
          ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
            mapImagQuadComplex d (tildeMat d B'.1))).re) *
        hermitianThetaCharTerm d P (A₀ + (Quotient.out p.1).1) (B₀ + tildeMat d B'.1) W p.2
  have hsum_pair : Summable termPair := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun A ↦ ?_, Summable.of_finite⟩
    simpa only [termPair, norm_mul] using
      (summable_norm_hermitianThetaCharTerm d hP (A₀ + (Quotient.out A).1)
        (B₀ + tildeMat d B'.1) hW).mul_left _
  have hstep1 : (∑ A : thetaGroupG1 d g h T,
      Quotient.liftOn' A
        (fun A' ↦
          Complex.exp (-2 * ↑Real.pi * Complex.I *
              ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
                mapImagQuadComplex d (tildeMat d B'.1))).re) *
            hermitianThetaChar d P (A₀ + A'.1) (B₀ + tildeMat d B'.1) W)
        (fun A₁ A₂ hA ↦ riemannSummand_tilde_wellDef_left A₀ B₀ P W T B' A₁ A₂ hA)) =
      ∑' p : thetaGroupG1 d g h T × Matrix (Fin g) (Fin h) (𝓞 (ImagQuadField d)), termPair p := by
    rw [hsum_pair.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    conv_lhs => rw [← thetaGroupG1_out_eq T A]
    change Quotient.liftOn' (Quotient.mk'' (Quotient.out A)) _ _ = _
    rw [Quotient.liftOn'_mk'', hermitianThetaChar_def, tsum_mul_left]
  rw [hstep1, ← (thetaGroupG1ProdIntMatEquivSup d g h T).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hp1 : (thetaGroupG1ProdIntMatEquivSup d g h T p).1 =
      (Quotient.out p.1).1 + (intMatAddEquiv d g h p.2).1 := rfl
  dsimp only [termPair, riemannBaseTerm]
  rw [hp1, hermitianThetaCharTerm_def, ← Complex.exp_add, ← Complex.exp_add]
  simp only [coe_intMatAddEquiv_apply]
  congr 1
  set N_K : Matrix (Fin g) (Fin h) (ImagQuadField d) :=
    p.2.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))
  set M : Matrix (Fin g) (Fin h) (ImagQuadField d) := (Quotient.out p.1).1 + N_K
  have hX : N_K + (A₀ + (Quotient.out p.1).1) = M + A₀ := by simp only [M]; abel
  rw [hX]
  simp only [mapImagQuadComplex_def, re_trace_conjTranspose_mul_map_imagQuadToComplex,
    Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    QuadraticAlgebra.re_add]
  push_cast; ring

private lemma summable_riemannBaseTerm_mul_char {d : ℕ} [NeZero d] {g h : ℕ}
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (T : GL (Fin h) (ImagQuadField d))
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf)
    (B' : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val)) :
    Summable fun M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h) ↦
      riemannBaseTerm d A₀ B₀ P W M.1 *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ↑(Matrix.trace ((mapImagQuadComplex d M.1)ᴴ *
            mapImagQuadComplex d (tildeMat d B'.1))).re) := by
  rw [← (thetaGroupG1ProdIntMatEquivSup d g h T).summable_iff]
  refine Summable.of_norm ?_
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  refine ⟨fun A ↦ ?_, Summable.of_finite⟩
  refine (summable_norm_hermitianThetaCharTerm d hP (A₀ + (Quotient.out A).1)
    (B₀ + tildeMat d B'.1) hW).congr fun N ↦ ?_
  have hp1 : (thetaGroupG1ProdIntMatEquivSup d g h T (A, N)).1 =
      (Quotient.out A).1 + (intMatAddEquiv d g h N).1 := rfl
  dsimp only [Function.comp_apply, riemannBaseTerm]
  rw [hp1, hermitianThetaCharTerm_def, norm_mul, Complex.norm_exp, Complex.norm_exp,
    Complex.norm_exp]
  simp only [coe_intMatAddEquiv_apply]
  have hre1 : (2 * (Real.pi : ℂ) * Complex.I *
      ↑(Matrix.trace ((mapImagQuadComplex d ((Quotient.out A).1 +
        N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))))ᴴ *
        mapImagQuadComplex d (tildeMat d B'.1))).re).re = 0 := by simp [mul_assoc]
  rw [hre1, Real.exp_zero, mul_one]; congr 1
  set N_K : Matrix (Fin g) (Fin h) (ImagQuadField d) :=
    N.map (algebraMap (𝓞 (ImagQuadField d)) (ImagQuadField d))
  have hX : N_K + (A₀ + (Quotient.out A).1) = ((Quotient.out A).1 + N_K) + A₀ := by abel
  rw [hX]; simp [mul_assoc]

/-- **Theorem 1.1 (`\label{ThmRiemannRel}`, repaired)**: for positive squarefree $d$,
$T \in \mathrm{GL}_h(K)$, positive-definite Hermitian $P$, $W \in \mathbb{H}_{\mathrm{I}}^{(g)}$,
and $A_0, B_0 \in \mathrm{Mat}(g, h; K)$, with $Q = T_{\mathbb{C}}^H P T_{\mathbb{C}}$ and
$\widetilde{B} = (\sqrt{-d})^{-1}\widehat{B}$ (`tildeMat d B`),
$$\Theta^Q\begin{bmatrix} A_0 (T^{-1})^H \\ B_0 T \end{bmatrix}(W) =
\frac{1}{{}^\sharp G_2} \sum_{B \in G_2} \sum_{A \in G_1}
\exp\Bigl(-2\pi i\,\mathrm{Re}\,\mathrm{Tr}(A_{0,\mathbb{C}}^H \widetilde{B}_{\mathbb{C}})\Bigr)
\Theta^P\begin{bmatrix} A_0 + A \\ B_0 + \widetilde{B} \end{bmatrix}(W).$$ -/
theorem hermitianThetaChar_riemannRel_repaired {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {g h : ℕ} (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    (T : GL (Fin h) (ImagQuadField d))
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    let Tℂ := mapImagQuadComplex d T.val
    let Q := Tℂᴴ * P * Tℂ
    let TinvH := (T⁻¹.val)ᴴ
    hermitianThetaChar d Q (A₀ * TinvH) (B₀ * T.val) W =
      ((Fintype.card (thetaGroupG2 d g h T) : ℂ))⁻¹ *
        ∑ B : thetaGroupG2 d g h T, ∑ A : thetaGroupG1 d g h T,
          Quotient.liftOn' B
            (fun B' ↦ Quotient.liftOn' A
              (fun A' ↦
                Complex.exp (-2 * ↑Real.pi * Complex.I *
                    ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
                      mapImagQuadComplex d (tildeMat d B'.1))).re) *
                  hermitianThetaChar d P (A₀ + A'.1) (B₀ + tildeMat d B'.1) W)
              (fun A₁ A₂ hA ↦ riemannSummand_tilde_wellDef_left A₀ B₀ P W T B' A₁ A₂ hA))
            (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦
              riemannSummand_tilde_wellDef_right hsf A₀ B₀ P W T A' B₁ B₂ hB) := by
  classical
  dsimp only
  rw [hermitianThetaChar_riemannRel_lhs A₀ B₀ T P W]
  have hrew :
      (∑ B : thetaGroupG2 d g h T, ∑ A : thetaGroupG1 d g h T,
        Quotient.liftOn' B
          (fun B' ↦ Quotient.liftOn' A
            (fun A' ↦
              Complex.exp (-2 * ↑Real.pi * Complex.I *
                  ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
                    mapImagQuadComplex d (tildeMat d B'.1))).re) *
                hermitianThetaChar d P (A₀ + A'.1) (B₀ + tildeMat d B'.1) W)
            (fun A₁ A₂ hA ↦ riemannSummand_tilde_wellDef_left A₀ B₀ P W T B' A₁ A₂ hA))
          (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦
            riemannSummand_tilde_wellDef_right hsf A₀ B₀ P W T A' B₁ B₂ hB)) =
      ∑ B : thetaGroupG2 d g h T,
        ∑' M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h),
          riemannBaseTerm d A₀ B₀ P W M.1 *
            Complex.exp (2 * ↑Real.pi * Complex.I *
              ↑(Matrix.trace ((mapImagQuadComplex d M.1)ᴴ *
                mapImagQuadComplex d (tildeMat d (Quotient.out B).1))).re) := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hB_eq :
        (∑ A : thetaGroupG1 d g h T,
          Quotient.liftOn' B
            (fun B' ↦ Quotient.liftOn' A
              (fun A' ↦
                Complex.exp (-2 * ↑Real.pi * Complex.I *
                    ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
                      mapImagQuadComplex d (tildeMat d B'.1))).re) *
                  hermitianThetaChar d P (A₀ + A'.1) (B₀ + tildeMat d B'.1) W)
              (fun A₁ A₂ hA ↦ riemannSummand_tilde_wellDef_left A₀ B₀ P W T B' A₁ A₂ hA))
            (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦
              riemannSummand_tilde_wellDef_right hsf A₀ B₀ P W T A' B₁ B₂ hB)) =
        ∑ A : thetaGroupG1 d g h T,
          Quotient.liftOn' A
            (fun A' ↦
              Complex.exp (-2 * ↑Real.pi * Complex.I *
                  ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
                    mapImagQuadComplex d (tildeMat d (Quotient.out B).1))).re) *
                hermitianThetaChar d P (A₀ + A'.1) (B₀ + tildeMat d (Quotient.out B).1) W)
            (fun A₁ A₂ hA ↦
              riemannSummand_tilde_wellDef_left A₀ B₀ P W T (Quotient.out B) A₁ A₂ hA) := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      conv_lhs => rw [← thetaGroupG2_out_eq T B]
      rw [thetaGroupG2_liftOn'_mk]
    rw [hB_eq, hermitianThetaChar_riemannRel_inner_sum A₀ B₀ T hP hW (Quotient.out B)]
  rw [hrew]
  rw [← Summable.tsum_finsetSum (fun (B : thetaGroupG2 d g h T) _ ↦
    summable_riemannBaseTerm_mul_char A₀ B₀ T hP hW (Quotient.out B))]
  have hpoint : ∀ M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h),
      (∑ B : thetaGroupG2 d g h T,
        riemannBaseTerm d A₀ B₀ P W M.1 *
          Complex.exp (2 * ↑Real.pi * Complex.I *
            ↑(Matrix.trace ((mapImagQuadComplex d M.1)ᴴ *
              mapImagQuadComplex d (tildeMat d (Quotient.out B).1))).re)) =
      if M.1 ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ then
        (Fintype.card (thetaGroupG2 d g h T) : ℂ) * riemannBaseTerm d A₀ B₀ P W M.1
      else 0 := fun M ↦ by
    rw [← Finset.mul_sum, sum_thetaGroupG2_char hsf T M]; split_ifs <;> ring
  simp_rw [hpoint]
  let S_sub : Set ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h) :=
    {M | M.1 ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ}
  have hsupp : Function.support
      (fun M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ ⊔ intMatAddSubgroup d g h) ↦
        if M.1 ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ then
          (Fintype.card (thetaGroupG2 d g h T) : ℂ) * riemannBaseTerm d A₀ B₀ P W M.1
        else 0) ⊆ S_sub := by
    intro M hM; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hM
    exact hM.1
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  let eSub : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ) ≃ ↥S_sub :=
    { toFun := fun M ↦ ⟨⟨M.1, AddSubgroup.mem_sup_left M.2⟩, M.2⟩
      invFun := fun M ↦ ⟨M.1.1, M.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eSub.tsum_eq]
  have hsub_sum :
      (∑' M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ),
        if (eSub M).1.1 ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ then
          (Fintype.card (thetaGroupG2 d g h T) : ℂ) * riemannBaseTerm d A₀ B₀ P W (eSub M).1.1
        else 0) =
      (Fintype.card (thetaGroupG2 d g h T) : ℂ) *
        ∑' M : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ), riemannBaseTerm d A₀ B₀ P W M.1 := by
    rw [← tsum_mul_left]; refine tsum_congr fun M ↦ ?_
    have hM : M.1 ∈ rightMulIntMatAddSubgroup d g h (T.val)ᴴ := M.2; simp [eSub, hM]
  rw [hsub_sum]
  have hcard_ne : (Fintype.card (thetaGroupG2 d g h T) : ℂ) ≠ 0 := by
    have : Nonempty (thetaGroupG2 d g h T) := ⟨0⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel_left₀ hcard_ne]

/-- **Integral-inverse specialization of Theorem 1.1**: when $T^{-1} \in \mathrm{Mat}(h, h;
\mathfrak{O}_K)$, the group $G_2$ is trivial and Theorem 1.1 simplifies to a single sum over
$A \in G_1$. -/
theorem hermitianThetaChar_riemannRel_of_inv_mem_intMat {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {g h : ℕ} (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {T : GL (Fin h) (ImagQuadField d)} (hT : T⁻¹.val ∈ intMatAddSubgroup d h h)
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    let Tℂ := mapImagQuadComplex d T.val
    let Q := Tℂᴴ * P * Tℂ
    let TinvH := (T⁻¹.val)ᴴ
    hermitianThetaChar d Q (A₀ * TinvH) (B₀ * T.val) W =
      ∑ A : thetaGroupG1 d g h T,
        Quotient.liftOn' A
          (fun A' ↦ hermitianThetaChar d P (A₀ + A'.1) B₀ W)
          (fun A₁ A₂ hA ↦
            have hrel : -A₁.1 + A₂.1 ∈ intMatAddSubgroup d g h :=
              AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hA)
            have heq : (A₀ + A₁.1) - (A₀ + A₂.1) = -(-A₁.1 + A₂.1) := by abel
            hermitianThetaChar_congr_intMat d P B₀ (heq ▸ neg_mem hrel) W) := by
  dsimp only
  have hsub : Subsingleton (thetaGroupG2 d g h T) :=
    subsingleton_thetaGroupG2_of_inv_mem (g := g) hT
  have huniq : Unique (thetaGroupG2 d g h T) := uniqueOfSubsingleton 0
  rw [hermitianThetaChar_riemannRel_repaired hsf A₀ B₀ T hP hW]
  simp only [Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  have h0 : (default : thetaGroupG2 d g h T) = thetaGroupG2Mk d g h T 0 :=
    Subsingleton.elim _ _
  have h0_map : mapImagQuadComplex d (0 : Matrix (Fin g) (Fin h) (ImagQuadField d)) = 0 :=
    Matrix.ext fun _ _ ↦ by simp
  rw [h0, thetaGroupG2_liftOn'_mk]
  exact thetaGroupG1_liftOn_congr A fun A' ↦ by simp [h0_map]

/-- **Zero right-characteristic specialization of Theorem 1.1**: when $T^{-1} \in \mathrm{Mat}(h, h;
\mathfrak{O}_K)$ and $B_0 = 0$,
$\Theta^Q\begin{bmatrix} A_0 (T^{-1})^H \\ 0 \end{bmatrix}(W) = \sum_{A \in G_1}
\Theta^P\begin{bmatrix} A_0 + A \\ 0 \end{bmatrix}(W)$. -/
theorem hermitianThetaChar_riemannRel_zero_right_of_inv_mem_intMat {d : ℕ} [NeZero d]
    (hsf : Squarefree d) {g h : ℕ} (A₀ : Matrix (Fin g) (Fin h) (ImagQuadField d))
    {T : GL (Fin h) (ImagQuadField d)} (hT : T⁻¹.val ∈ intMatAddSubgroup d h h)
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    let Tℂ := mapImagQuadComplex d T.val
    let Q := Tℂᴴ * P * Tℂ
    let TinvH := (T⁻¹.val)ᴴ
    hermitianThetaChar d Q (A₀ * TinvH) 0 W =
      ∑ A : thetaGroupG1 d g h T,
        Quotient.liftOn' A
          (fun A' ↦ hermitianThetaChar d P (A₀ + A'.1) 0 W)
          (fun A₁ A₂ hA ↦
            have hrel : -A₁.1 + A₂.1 ∈ intMatAddSubgroup d g h :=
              AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hA)
            have heq : (A₀ + A₁.1) - (A₀ + A₂.1) = -(-A₁.1 + A₂.1) := by abel
            hermitianThetaChar_congr_intMat d P 0 (heq ▸ neg_mem hrel) W) := by
  simpa using hermitianThetaChar_riemannRel_of_inv_mem_intMat hsf A₀ 0 hT hP hW

end TheoremOneOne

/-! ### 3. Literal Theorem 1.1 for $d = 1$ and Counterexample for $d = 2$ -/

section LiteralAnalysis

private lemma isIntegral_omega_one : IsIntegral ℤ (QuadraticAlgebra.omega : ImagQuadField 1) :=
  isIntegral_omega_imagQuadField 1

/-- Left coset invariance of the literal `hatMat` summand on `G₁`. -/
theorem riemannSummand_hat_wellDef_left {d g h : ℕ} [NeZero d]
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField d)) (P : Matrix (Fin h) (Fin h) ℂ)
    (W : Matrix (Fin g) (Fin g) ℂ) (T : GL (Fin h) (ImagQuadField d))
    (B' : ↥(rightMulIntMatAddSubgroup d g h T⁻¹.val))
    (A₁ A₂ : ↥(rightMulIntMatAddSubgroup d g h (T.val)ᴴ))
    (hA : QuotientAddGroup.leftRel
      ((intMatAddSubgroup d g h).addSubgroupOf (rightMulIntMatAddSubgroup d g h (T.val)ᴴ)) A₁ A₂) :
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
          mapImagQuadComplex d (hatMat d B'.1))).re) *
      hermitianThetaChar d P (A₀ + A₁.1) (B₀ + hatMat d B'.1) W =
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex d A₀)ᴴ *
          mapImagQuadComplex d (hatMat d B'.1))).re) *
      hermitianThetaChar d P (A₀ + A₂.1) (B₀ + hatMat d B'.1) W := by
  congr 1
  have hrel : -A₁.1 + A₂.1 ∈ intMatAddSubgroup d g h :=
    AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hA)
  have heq : (A₀ + A₁.1) - (A₀ + A₂.1) = -(-A₁.1 + A₂.1) := by abel
  exact hermitianThetaChar_congr_intMat d P (B₀ + hatMat d B'.1) (heq ▸ neg_mem hrel) W

private lemma hatMat_one_eq_tildeMat_smul_omega {g h : ℕ}
    (B : Matrix (Fin g) (Fin h) (ImagQuadField 1)) :
    hatMat 1 B = tildeMat 1 ((QuadraticAlgebra.omega : ImagQuadField 1) • B) := by
  rw [tildeMat_def, hatMat_of_mod_four_ne_one (by decide : (-(1 : ℤ)) % 4 ≠ 1),
    hatMat_of_mod_four_ne_one (by decide : (-(1 : ℤ)) % 4 ≠ 1), smul_smul]
  have hinv : (QuadraticAlgebra.omega : ImagQuadField 1)⁻¹ * QuadraticAlgebra.omega = 1 :=
    inv_mul_cancel₀ (fun h0 ↦ by have := congrArg QuadraticAlgebra.im h0; simp at this)
  rw [hinv, one_smul]

private lemma omega_smul_mem_rightMul_one {g h : ℕ} (T : GL (Fin h) (ImagQuadField 1))
    {X : Matrix (Fin g) (Fin h) (ImagQuadField 1)}
    (hX : X ∈ rightMulIntMatAddSubgroup 1 g h T⁻¹.val) :
    (QuadraticAlgebra.omega : ImagQuadField 1) • X ∈ rightMulIntMatAddSubgroup 1 g h T⁻¹.val := by
  obtain ⟨N, hN, rfl⟩ := mem_rightMulIntMatAddSubgroup_iff.mp hX
  refine mem_rightMulIntMatAddSubgroup_iff.mpr ⟨(QuadraticAlgebra.omega : ImagQuadField 1) • N,
    mem_intMatAddSubgroup_iff.mpr fun i j ↦
      isIntegral_omega_one.mul (mem_intMatAddSubgroup_iff.mp hN i j),
    Matrix.smul_mul _ _ _⟩

/-- Right coset invariance of the literal `hatMat` summand on `G₂` for $d = 1$. -/
theorem riemannSummand_hat_wellDef_right_one {g h : ℕ}
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField 1)) (P : Matrix (Fin h) (Fin h) ℂ)
    (W : Matrix (Fin g) (Fin g) ℂ) (T : GL (Fin h) (ImagQuadField 1))
    (A' : ↥(rightMulIntMatAddSubgroup 1 g h (T.val)ᴴ))
    (B₁ B₂ : ↥(rightMulIntMatAddSubgroup 1 g h T⁻¹.val))
    (hB : QuotientAddGroup.leftRel
      ((intMatAddSubgroup 1 g h).addSubgroupOf (rightMulIntMatAddSubgroup 1 g h T⁻¹.val)) B₁ B₂) :
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
          mapImagQuadComplex 1 (hatMat 1 B₁.1))).re) *
      hermitianThetaChar 1 P (A₀ + A'.1) (B₀ + hatMat 1 B₁.1) W =
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
          mapImagQuadComplex 1 (hatMat 1 B₂.1))).re) *
      hermitianThetaChar 1 P (A₀ + A'.1) (B₀ + hatMat 1 B₂.1) W := by
  let B₁' : ↥(rightMulIntMatAddSubgroup 1 g h T⁻¹.val) :=
    ⟨(QuadraticAlgebra.omega : ImagQuadField 1) • B₁.1, omega_smul_mem_rightMul_one T B₁.2⟩
  let B₂' : ↥(rightMulIntMatAddSubgroup 1 g h T⁻¹.val) :=
    ⟨(QuadraticAlgebra.omega : ImagQuadField 1) • B₂.1, omega_smul_mem_rightMul_one T B₂.2⟩
  have hB' : QuotientAddGroup.leftRel
      ((intMatAddSubgroup 1 g h).addSubgroupOf
        (rightMulIntMatAddSubgroup 1 g h T⁻¹.val)) B₁' B₂' := by
    rw [QuotientAddGroup.leftRel_apply] at hB ⊢
    rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg] at hB ⊢
    have heq : -B₁'.1 + B₂'.1 =
        (QuadraticAlgebra.omega : ImagQuadField 1) • (-B₁.1 + B₂.1) := by
      dsimp only [B₁', B₂']; rw [← smul_neg, ← smul_add]
    rw [heq, mem_intMatAddSubgroup_iff]
    intro i j; exact isIntegral_omega_one.mul (mem_intMatAddSubgroup_iff.mp hB i j)
  rw [hatMat_one_eq_tildeMat_smul_omega B₁.1, hatMat_one_eq_tildeMat_smul_omega B₂.1]
  exact riemannSummand_tilde_wellDef_right squarefree_one_nat A₀ B₀ P W T A' B₁' B₂' hB'

private noncomputable def smulOmegaThetaGroupG2 (g h : ℕ) (T : GL (Fin h) (ImagQuadField 1)) :
    thetaGroupG2 1 g h T ≃ thetaGroupG2 1 g h T where
  toFun B := Quotient.liftOn' B
    (fun B' ↦ thetaGroupG2Mk 1 g h T ⟨(QuadraticAlgebra.omega : ImagQuadField 1) • B'.1,
      omega_smul_mem_rightMul_one T B'.2⟩)
    (fun B₁ B₂ hB ↦ by
      rw [thetaGroupG2Mk_eq_iff]
      have hrel := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hB)
      have heq : (QuadraticAlgebra.omega : ImagQuadField 1) • B₁.1 -
          (QuadraticAlgebra.omega : ImagQuadField 1) • B₂.1 =
          (-(QuadraticAlgebra.omega : ImagQuadField 1)) • (-B₁.1 + B₂.1) := by
        rw [neg_smul, smul_add, smul_neg]; abel
      rw [heq, mem_intMatAddSubgroup_iff]
      intro i j; exact isIntegral_omega_one.neg.mul (mem_intMatAddSubgroup_iff.mp hrel i j))
  invFun B := Quotient.liftOn' B
    (fun B' ↦ thetaGroupG2Mk 1 g h T ⟨(-(QuadraticAlgebra.omega : ImagQuadField 1)) • B'.1,
      by rw [neg_smul]; exact AddSubgroup.neg_mem _ (omega_smul_mem_rightMul_one T B'.2)⟩)
    (fun B₁ B₂ hB ↦ by
      rw [thetaGroupG2Mk_eq_iff]
      have hrel := AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hB)
      have heq : (-(QuadraticAlgebra.omega : ImagQuadField 1)) • B₁.1 -
          (-(QuadraticAlgebra.omega : ImagQuadField 1)) • B₂.1 =
          (QuadraticAlgebra.omega : ImagQuadField 1) • (-B₁.1 + B₂.1) := by
        rw [neg_smul, neg_smul, smul_add, smul_neg]; abel
      rw [heq, mem_intMatAddSubgroup_iff]
      intro i j; exact isIntegral_omega_one.mul (mem_intMatAddSubgroup_iff.mp hrel i j))
  left_inv B := Quotient.inductionOn' B fun B' ↦ by
    have hsq : (-(QuadraticAlgebra.omega : ImagQuadField 1)) * QuadraticAlgebra.omega = 1 := by
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    change Quotient.mk'' ⟨(-(QuadraticAlgebra.omega : ImagQuadField 1)) •
      ((QuadraticAlgebra.omega : ImagQuadField 1) • B'.1), _⟩ = Quotient.mk'' B'
    congr 1; apply Subtype.ext; dsimp only
    rw [smul_smul, hsq, one_smul]
  right_inv B := Quotient.inductionOn' B fun B' ↦ by
    have hsq : (QuadraticAlgebra.omega : ImagQuadField 1) *
        (-(QuadraticAlgebra.omega : ImagQuadField 1)) = 1 := by
      ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    change Quotient.mk'' ⟨(QuadraticAlgebra.omega : ImagQuadField 1) •
      ((-(QuadraticAlgebra.omega : ImagQuadField 1)) • B'.1), _⟩ = Quotient.mk'' B'
    congr 1; apply Subtype.ext; dsimp only
    rw [smul_smul, hsq, one_smul]

/-- **Literal Theorem 1.1 for $d = 1$ ($K = \mathbb{Q}(\sqrt{-1})$)**: since $\omega = i \in
\mathbb{Z}[i]^\times$, the literal $\widehat{B}$ relation holds unconditionally for all
$g, h, A_0, B_0, T, P, W$. -/
theorem hermitianThetaChar_riemannRel_literal_one {g h : ℕ}
    (A₀ B₀ : Matrix (Fin g) (Fin h) (ImagQuadField 1))
    (T : GL (Fin h) (ImagQuadField 1))
    {P : Matrix (Fin h) (Fin h) ℂ} (hP : P.PosDef)
    {W : Matrix (Fin g) (Fin g) ℂ} (hW : W.IsHermitianUpperHalf) :
    let Tℂ := mapImagQuadComplex 1 T.val
    let Q := Tℂᴴ * P * Tℂ
    let TinvH := (T⁻¹.val)ᴴ
    hermitianThetaChar 1 Q (A₀ * TinvH) (B₀ * T.val) W =
      ((Fintype.card (thetaGroupG2 1 g h T) : ℂ))⁻¹ *
        ∑ B : thetaGroupG2 1 g h T, ∑ A : thetaGroupG1 1 g h T,
          Quotient.liftOn' B
            (fun B' ↦ Quotient.liftOn' A
              (fun A' ↦
                Complex.exp (-2 * ↑Real.pi * Complex.I *
                    ↑(Matrix.trace ((mapImagQuadComplex 1 A₀)ᴴ *
                      mapImagQuadComplex 1 (hatMat 1 B'.1))).re) *
                  hermitianThetaChar 1 P (A₀ + A'.1) (B₀ + hatMat 1 B'.1) W)
              (fun A₁ A₂ hA ↦ riemannSummand_hat_wellDef_left A₀ B₀ P W T B' A₁ A₂ hA))
            (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦
              riemannSummand_hat_wellDef_right_one A₀ B₀ P W T A' B₁ B₂ hB) := by
  dsimp only
  rw [hermitianThetaChar_riemannRel_repaired squarefree_one_nat A₀ B₀ T hP hW]
  congr 1
  rw [← (smulOmegaThetaGroupG2 g h T).sum_comp]
  refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
  refine Quotient.inductionOn' B fun B' ↦ ?_
  change Quotient.liftOn' (thetaGroupG2Mk 1 g h T _) _ _ =
    Quotient.liftOn' (thetaGroupG2Mk 1 g h T B') _ _
  rw [thetaGroupG2_liftOn'_mk, thetaGroupG2_liftOn'_mk]
  simp_rw [hatMat_one_eq_tildeMat_smul_omega B'.1]

/-- The $1 \times 1$ scaling matrix $2 I_1 \in \mathrm{GL}_1(\mathbb{Q}(\sqrt{-2}))$ used to refute
literal Theorem 1.1 for $d = 2$. -/
def twoScalarGLTwo : GL (Fin 1) (ImagQuadField 2) where
  val := Matrix.of fun _ _ ↦ (2 : ImagQuadField 2)
  inv := Matrix.of fun _ _ ↦ (2 : ImagQuadField 2)⁻¹
  val_inv := Matrix.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, Matrix.one_apply_eq]
    exact mul_inv_cancel₀ (two_ne_zero : (2 : ImagQuadField 2) ≠ 0)
  inv_val := Matrix.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.of_apply, Matrix.one_apply_eq]
    exact inv_mul_cancel₀ (two_ne_zero : (2 : ImagQuadField 2) ≠ 0)

private lemma twoScalarGLTwo_val :
    twoScalarGLTwo.val =
      (2 : ImagQuadField 2) • (1 : Matrix (Fin 1) (Fin 1) (ImagQuadField 2)) :=
  Matrix.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [twoScalarGLTwo, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]

private lemma twoScalarGLTwo_inv_val :
    twoScalarGLTwo⁻¹.val =
      (2 : ImagQuadField 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) (ImagQuadField 2)) :=
  Matrix.ext fun i j ↦ by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [twoScalarGLTwo, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl

/-- Right coset invariance of the literal `hatMat` summand at $d = 2, g = h = 1, T = 2 I_1$. -/
theorem riemannSummand_hat_wellDef_right_two_scale2
    (P : Matrix (Fin 1) (Fin 1) ℂ) (W : Matrix (Fin 1) (Fin 1) ℂ)
    (A' : ↥(rightMulIntMatAddSubgroup 2 1 1 (twoScalarGLTwo.val)ᴴ))
    (B₁ B₂ : ↥(rightMulIntMatAddSubgroup 2 1 1 twoScalarGLTwo⁻¹.val))
    (hB : QuotientAddGroup.leftRel
      ((intMatAddSubgroup 2 1 1).addSubgroupOf
        (rightMulIntMatAddSubgroup 2 1 1 twoScalarGLTwo⁻¹.val)) B₁ B₂) :
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex 2 (0 : Matrix (Fin 1) (Fin 1) (ImagQuadField 2)))ᴴ *
          mapImagQuadComplex 2 (hatMat 2 B₁.1))).re) *
      hermitianThetaChar 2 P (0 + A'.1) (0 + hatMat 2 B₁.1) W =
    Complex.exp (-2 * ↑Real.pi * Complex.I *
        ↑(Matrix.trace ((mapImagQuadComplex 2 (0 : Matrix (Fin 1) (Fin 1) (ImagQuadField 2)))ᴴ *
          mapImagQuadComplex 2 (hatMat 2 B₂.1))).re) *
      hermitianThetaChar 2 P (0 + A'.1) (0 + hatMat 2 B₂.1) W := by
  have hrel : -B₁.1 + B₂.1 ∈ intMatAddSubgroup 2 1 1 :=
    AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.leftRel_apply.mp hB)
  have hA'_int : A'.1 ∈ intMatAddSubgroup 2 1 1 := by
    obtain ⟨M, hM, hMT⟩ := mem_rightMulIntMatAddSubgroup_iff.mp A'.2
    rw [← hMT, twoScalarGLTwo_val, Matrix.conjTranspose_smul, star_ofNat]
    refine mul_mem_intMatAddSubgroup hM (mem_intMatAddSubgroup_iff.mpr fun i j ↦ ?_)
    rw [Fin.eq_zero i, Fin.eq_zero j]; simpa using isIntegral_intCast_imagQuadField 2 2
  rw [hermitianThetaChar_def, hermitianThetaChar_def, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun N ↦ ?_
  set Y : Matrix (Fin 1) (Fin 1) (ImagQuadField 2) :=
    N.map (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)) + A'.1
  have hN_int : N.map (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)) ∈
      intMatAddSubgroup 2 1 1 := by
    rw [← coe_intMatAddEquiv_apply]; exact (intMatAddEquiv 2 1 1 N).2
  have hprod_int : IsIntegral ℤ ((Yᴴ * (-B₁.1 + B₂.1)) 0 0) :=
    mem_intMatAddSubgroup_iff.mp
      (mul_mem_intMatAddSubgroup
        (conjTranspose_mem_intMatAddSubgroup_iff.mpr (add_mem hN_int hA'_int)) hrel) 0 0
  obtain ⟨k, m, hm⟩ :=
    (isIntegral_iff_exists_int_add_mul_imagQuadDelta squarefree_two_nat _).mp hprod_int
  have hre_k : ((Yᴴ * (-B₁.1 + B₂.1)) 0 0).re = k := by
    have hre := congrArg QuadraticAlgebra.re hm
    rw [coe_imagQuadDelta_of_mod_four_ne_one squarefree_two_nat
      (by decide : (-(2 : ℤ)) % 4 ≠ 1)] at hre
    simpa using hre
  have hunit : Complex.exp (2 * ↑Real.pi * Complex.I *
      ↑(Matrix.trace ((mapImagQuadComplex 2 Y)ᴴ *
        mapImagQuadComplex 2 (-B₁.1 + B₂.1))).re) = 1 := by
    rw [mapImagQuadComplex_def, mapImagQuadComplex_def,
      re_trace_conjTranspose_mul_map_imagQuadToComplex]
    have htr : (Matrix.trace (Yᴴ * (-B₁.1 + B₂.1))).re = k := by
      simpa [Matrix.trace, Matrix.diag_apply] using hre_k
    rw [htr]; exact_mod_cast exp_two_pi_I_ratCast_int k
  rw [← mul_one (Complex.exp _ * hermitianThetaCharTerm _ _ _ _ _ _), ← hunit,
    hermitianThetaCharTerm_def, hermitianThetaCharTerm_def, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h0_map : mapImagQuadComplex 2 (0 : Matrix (Fin 1) (Fin 1) (ImagQuadField 2)) = 0 :=
    Matrix.ext fun _ _ ↦ by simp
  have hX : N.map (algebraMap (𝓞 (ImagQuadField 2)) (ImagQuadField 2)) + (0 + A'.1) = Y := by
    dsimp only [Y]; abel
  rw [h0_map, hatMat_of_mod_four_ne_one (by decide : (-(2 : ℤ)) % 4 ≠ 1),
    hatMat_of_mod_four_ne_one (by decide : (-(2 : ℤ)) % 4 ≠ 1), hX]
  simp only [Matrix.conjTranspose_zero, Matrix.trace_zero, Complex.zero_re,
    Complex.ofReal_zero, mul_zero, zero_add, zero_mul, mapImagQuadComplex_def,
    re_trace_conjTranspose_mul_map_imagQuadToComplex, Matrix.mul_add, Matrix.mul_neg,
    Matrix.trace_add, Matrix.trace_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg]
  push_cast; ring

private noncomputable def thetaGroupG2TwoScalarEquiv :
    Fin 2 × Fin 2 ≃ thetaGroupG2 2 1 1 twoScalarGLTwo :=
  have hinv2 : (2 : ImagQuadField 2)⁻¹ = ⟨(2 : ℚ)⁻¹, 0⟩ := inv_natCast_imagQuadField 2 2
  have hmem : ∀ p : Fin 2 × Fin 2,
      (Matrix.of fun _ _ : Fin 1 ↦
        (p.1.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ +
          (p.2.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ * QuadraticAlgebra.omega) ∈
        rightMulIntMatAddSubgroup 2 1 1 twoScalarGLTwo⁻¹.val := by
    intro p
    refine mem_rightMulIntMatAddSubgroup_iff.mpr
      ⟨Matrix.of fun _ _ : Fin 1 ↦
        (p.1.1 : ImagQuadField 2) + (p.2.1 : ImagQuadField 2) * QuadraticAlgebra.omega,
      mem_intMatAddSubgroup_iff.mpr fun i j ↦ ?_, ?_⟩
    · simp only [Matrix.of_apply]
      exact (isIntegral_natCast _).add ((isIntegral_natCast _).mul
        (isIntegral_omega_imagQuadField 2))
    · refine Matrix.ext fun i j ↦ ?_
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.of_apply, twoScalarGLTwo_inv_val, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one]
      ring
  { toFun := fun p ↦ thetaGroupG2Mk 2 1 1 twoScalarGLTwo ⟨_, hmem p⟩
    invFun := fun B ↦
      let N : Matrix (Fin 1) (Fin 1) (ImagQuadField 2) := (Quotient.out B).1 * twoScalarGLTwo.val
      have hN := (mem_rightMulIntMatAddSubgroup_inv_iff twoScalarGLTwo (Quotient.out B).1).mp
        (Quotient.out B).2
      have hcoords := (isIntegral_imagQuadField_iff_ne_one squarefree_two_nat
        (by decide : (-(2 : ℤ)) % 4 ≠ 1) (N 0 0)).mp (mem_intMatAddSubgroup_iff.mp hN 0 0)
      (⟨(hcoords.1.choose % 2).toNat, by omega⟩, ⟨(hcoords.2.choose % 2).toNat, by omega⟩)
    left_inv := fun p ↦ by
      dsimp only
      set B : thetaGroupG2 2 1 1 twoScalarGLTwo := thetaGroupG2Mk 2 1 1 twoScalarGLTwo ⟨_, hmem p⟩
      set N : Matrix (Fin 1) (Fin 1) (ImagQuadField 2) := (Quotient.out B).1 * twoScalarGLTwo.val
      have hN := (mem_rightMulIntMatAddSubgroup_inv_iff twoScalarGLTwo (Quotient.out B).1).mp
        (Quotient.out B).2
      have hcoords := (isIntegral_imagQuadField_iff_ne_one squarefree_two_nat
        (by decide : (-(2 : ℤ)) % 4 ≠ 1) (N 0 0)).mp (mem_intMatAddSubgroup_iff.mp hN 0 0)
      have hdiff := (thetaGroupG2Mk_eq_iff twoScalarGLTwo (Quotient.out B) ⟨_, hmem p⟩).mp
        (thetaGroupG2_out_eq twoScalarGLTwo B)
      have hdiff0 := (isIntegral_imagQuadField_iff_ne_one squarefree_two_nat
        (by decide : (-(2 : ℤ)) % 4 ≠ 1) _).mp (mem_intMatAddSubgroup_iff.mp hdiff 0 0)
      have hN00 : N 0 0 = 2 * (Quotient.out B).1 0 0 := by
        simp [N, twoScalarGLTwo_val]
      obtain ⟨k₁, hk₁⟩ := hdiff0.1; obtain ⟨k₂, hk₂⟩ := hdiff0.2
      simp only [Matrix.sub_apply, Matrix.of_apply] at hk₁ hk₂
      rw [hinv2] at hk₁ hk₂
      simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_omega,
        QuadraticAlgebra.im_omega, mul_zero, zero_mul, add_zero, zero_add, mul_one] at hk₁ hk₂
      have hu_eq : hcoords.1.choose = 2 * k₁ + (p.1.1 : ℤ) := by
        have h1 : ((Quotient.out B).1 0 0).re - (p.1.1 : ℚ) * 2⁻¹ = k₁ := by linarith
        have h2 : (hcoords.1.choose : ℚ) = 2 * ((Quotient.out B).1 0 0).re := by
          rw [← hcoords.1.choose_spec, hN00]
          simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
        have h3 : (hcoords.1.choose : ℚ) = 2 * (k₁ : ℚ) + (p.1.1 : ℚ) := by linarith
        exact_mod_cast h3
      have hv_eq : hcoords.2.choose = 2 * k₂ + (p.2.1 : ℤ) := by
        have h1 : ((Quotient.out B).1 0 0).im - (p.2.1 : ℚ) * 2⁻¹ = k₂ := by linarith
        have h2 : (hcoords.2.choose : ℚ) = 2 * ((Quotient.out B).1 0 0).im := by
          rw [← hcoords.2.choose_spec, hN00]
          simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
        have h3 : (hcoords.2.choose : ℚ) = 2 * (k₂ : ℚ) + (p.2.1 : ℚ) := by linarith
        exact_mod_cast h3
      have hp1 : hcoords.1.choose % 2 = (p.1.1 : ℤ) := by omega
      have hp2 : hcoords.2.choose % 2 = (p.2.1 : ℤ) := by omega
      ext <;> simp [hp1, hp2]
    right_inv := fun B ↦ by
      dsimp only
      set N : Matrix (Fin 1) (Fin 1) (ImagQuadField 2) := (Quotient.out B).1 * twoScalarGLTwo.val
      have hN := (mem_rightMulIntMatAddSubgroup_inv_iff twoScalarGLTwo (Quotient.out B).1).mp
        (Quotient.out B).2
      have hcoords := (isIntegral_imagQuadField_iff_ne_one squarefree_two_nat
        (by decide : (-(2 : ℤ)) % 4 ≠ 1) (N 0 0)).mp (mem_intMatAddSubgroup_iff.mp hN 0 0)
      set u := hcoords.1.choose; set v := hcoords.2.choose
      have hN00 : N 0 0 = 2 * (Quotient.out B).1 0 0 := by
        simp [N, twoScalarGLTwo_val]
      suffices hdiff :
          (Matrix.of fun _ _ : Fin 1 ↦
            ((((u % 2).toNat : ℕ) : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ +
              (((v % 2).toNat : ℕ) : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ *
                QuadraticAlgebra.omega)) - (Quotient.out B).1 ∈ intMatAddSubgroup 2 1 1 by
        rw [(thetaGroupG2Mk_eq_iff twoScalarGLTwo ⟨_, _⟩ (Quotient.out B)).mpr hdiff,
          thetaGroupG2_out_eq]
      rw [mem_intMatAddSubgroup_iff]; intro i j
      rw [Fin.eq_zero i, Fin.eq_zero j, isIntegral_imagQuadField_iff_ne_one squarefree_two_nat
        (by decide : (-(2 : ℤ)) % 4 ≠ 1)]
      refine ⟨⟨-(u / 2), ?_⟩, ⟨-(v / 2), ?_⟩⟩
      · rw [hinv2]
        simp only [Matrix.sub_apply, Matrix.of_apply, QuadraticAlgebra.re_sub,
          QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega]
        have h1 : (u : ℚ) = 2 * ((Quotient.out B).1 0 0).re := by
          rw [← hcoords.1.choose_spec, hN00]
          simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
        have h2 : ((u % 2).toNat : ℚ) = ((u % 2 : ℤ) : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg u (by decide))
        have h3 : (u : ℚ) = 2 * (u / 2 : ℤ) + (u % 2 : ℤ) := by
          exact_mod_cast (Int.mul_ediv_add_emod u 2).symm
        push_cast; linarith
      · rw [hinv2]
        simp only [Matrix.sub_apply, Matrix.of_apply, QuadraticAlgebra.im_sub,
          QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega]
        have h1 : (v : ℚ) = 2 * ((Quotient.out B).1 0 0).im := by
          rw [← hcoords.2.choose_spec, hN00]
          simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
        have h2 : ((v % 2).toNat : ℚ) = ((v % 2 : ℤ) : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg v (by decide))
        have h3 : (v : ℚ) = 2 * (v / 2 : ℤ) + (v % 2 : ℤ) := by
          exact_mod_cast (Int.mul_ediv_add_emod v 2).symm
        push_cast; linarith }

/-- **Counterexample to literal Theorem 1.1 for $d = 2$ ($K = \mathbb{Q}(\sqrt{-2})$)**: at
$g = h = 1$, $T = 2 I_1$, $P = I_1$, $A_0 = B_0 = 0$, $W = i I_1$, the left-hand side of literal
eq. (1.6) equals $\Theta(4 i)$ whereas the right-hand side equals $\Theta(2 i)$, which are unequal
by `re_hermitianThetaVec_zero_zero_ofReal_smul_I_smul_one_strictAnti`. -/
theorem not_hermitianThetaChar_riemannRel_literal_two :
    let T : GL (Fin 1) (ImagQuadField 2) := twoScalarGLTwo
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A₀ : Matrix (Fin 1) (Fin 1) (ImagQuadField 2) := 0
    let B₀ : Matrix (Fin 1) (Fin 1) (ImagQuadField 2) := 0
    let W : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • 1
    let Tℂ := mapImagQuadComplex 2 T.val
    let Q := Tℂᴴ * P * Tℂ
    let TinvH := (T⁻¹.val)ᴴ
    hermitianThetaChar 2 Q (A₀ * TinvH) (B₀ * T.val) W ≠
      ((Fintype.card (thetaGroupG2 2 1 1 T) : ℂ))⁻¹ *
        ∑ B : thetaGroupG2 2 1 1 T, ∑ A : thetaGroupG1 2 1 1 T,
          Quotient.liftOn' B
            (fun B' ↦ Quotient.liftOn' A
              (fun A' ↦
                Complex.exp (-2 * ↑Real.pi * Complex.I *
                    ↑(Matrix.trace ((mapImagQuadComplex 2 A₀)ᴴ *
                      mapImagQuadComplex 2 (hatMat 2 B'.1))).re) *
                  hermitianThetaChar 2 P (A₀ + A'.1) (B₀ + hatMat 2 B'.1) W)
              (fun A₁ A₂ hA ↦ riemannSummand_hat_wellDef_left A₀ B₀ P W T B' A₁ A₂ hA))
            (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦
              riemannSummand_hat_wellDef_right_two_scale2 P W A' B₁ B₂ hB) := by
  dsimp only
  have hd4 : (-(2 : ℤ)) % 4 ≠ 1 := by decide
  set T : GL (Fin 1) (ImagQuadField 2) := twoScalarGLTwo
  set W : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • 1
  have hW : W.IsHermitianUpperHalf := Matrix.IsHermitianUpperHalf.I_smul_one
  have hLHS : hermitianThetaChar 2 ((mapImagQuadComplex 2 T.val)ᴴ * 1 * mapImagQuadComplex 2 T.val)
      (0 * (T⁻¹.val)ᴴ) (0 * T.val) W =
      hermitianThetaVec 2 (g := 1) 0 0 (((4 : ℝ) : ℂ) • (Complex.I • 1)) := by
    have hQ : (mapImagQuadComplex 2 T.val)ᴴ * (1 : Matrix (Fin 1) (Fin 1) ℂ) *
        mapImagQuadComplex 2 T.val = (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
      simp only [T, twoScalarGLTwo_val, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.conjTranspose_apply,
        mapImagQuadComplex_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        map_ofNat]
      norm_num
    rw [Matrix.zero_mul, Matrix.zero_mul, hQ, hermitianThetaChar_fin_one_smul]
    have h4 : (4 : ℂ) • W = ((4 : ℝ) : ℂ) • (Complex.I • 1) := by simp [W]
    rw [h4]; rfl
  have hT_mem : T.val ∈ intMatAddSubgroup 2 1 1 := by
    rw [twoScalarGLTwo_val, mem_intMatAddSubgroup_iff]
    intro i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simpa using isIntegral_intCast_imagQuadField 2 2
  have hG1_sub : Subsingleton (thetaGroupG1 2 1 1 T) :=
    subsingleton_thetaGroupG1_of_mem (g := 1) hT_mem
  have hG1_uniq : Unique (thetaGroupG1 2 1 1 T) := uniqueOfSubsingleton 0
  have hcardG2 : Fintype.card (thetaGroupG2 2 1 1 T) = 4 := by
    rw [← Fintype.card_congr thetaGroupG2TwoScalarEquiv]; decide
  let coordEquiv := finOneRingOfIntegersEquiv 2 squarefree_two_nat
  have hcoord := finOneRingOfIntegersEquiv_symm_apply squarefree_two_nat hd4
  have hinv2 : (2 : ImagQuadField 2)⁻¹ = ⟨(2 : ℚ)⁻¹, 0⟩ := inv_natCast_imagQuadField 2 2
  have hRHS :
      (((Fintype.card (thetaGroupG2 2 1 1 T) : ℂ))⁻¹ *
        ∑ B : thetaGroupG2 2 1 1 T, ∑ A : thetaGroupG1 2 1 1 T,
          Quotient.liftOn' B
            (fun B' ↦ Quotient.liftOn' A
              (fun A' ↦
                Complex.exp (-2 * ↑Real.pi * Complex.I *
                    ↑(Matrix.trace ((mapImagQuadComplex 2
                      (0 : Matrix (Fin 1) (Fin 1) (ImagQuadField 2)))ᴴ *
                      mapImagQuadComplex 2 (hatMat 2 B'.1))).re) *
                  hermitianThetaChar 2 1 (0 + A'.1) (0 + hatMat 2 B'.1) W)
              (fun A₁ A₂ hA ↦ riemannSummand_hat_wellDef_left 0 0 1 W T B' A₁ A₂ hA))
            (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦
              riemannSummand_hat_wellDef_right_two_scale2 1 W A' B₁ B₂ hB)) =
      hermitianThetaVec 2 (g := 1) 0 0 (((2 : ℝ) : ℂ) • (Complex.I • 1)) := by
    rw [hcardG2, ← thetaGroupG2TwoScalarEquiv.sum_comp]
    have hinner : ∀ p : Fin 2 × Fin 2,
        (∑ A : thetaGroupG1 2 1 1 T,
          Quotient.liftOn' (thetaGroupG2TwoScalarEquiv p)
            (fun B' ↦ Quotient.liftOn' A
              (fun A' ↦
                Complex.exp (-2 * ↑Real.pi * Complex.I *
                    ↑(Matrix.trace ((mapImagQuadComplex 2
                      (0 : Matrix (Fin 1) (Fin 1) (ImagQuadField 2)))ᴴ *
                      mapImagQuadComplex 2 (hatMat 2 B'.1))).re) *
                  hermitianThetaChar 2 1 (0 + A'.1) (0 + hatMat 2 B'.1) W)
              (fun A₁ A₂ hA ↦ riemannSummand_hat_wellDef_left 0 0 1 W T B' A₁ A₂ hA))
            (fun B₁ B₂ hB ↦ thetaGroupG1_liftOn_congr A fun A' ↦
              riemannSummand_hat_wellDef_right_two_scale2 1 W A' B₁ B₂ hB)) =
        hermitianThetaVec 2 0
          (fun _ ↦ (p.1.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ +
            (p.2.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ * QuadraticAlgebra.omega) W := by
      intro p
      simp only [Finset.univ_unique, Finset.sum_singleton]
      have hA0 : (default : thetaGroupG1 2 1 1 T) = thetaGroupG1Mk 2 1 1 T 0 :=
        Subsingleton.elim _ _
      rw [hA0]
      dsimp only [thetaGroupG2TwoScalarEquiv, Equiv.coe_fn_mk]
      rw [thetaGroupG2_liftOn'_mk, thetaGroupG1_liftOn'_mk]
      have h0_map : mapImagQuadComplex 2 (0 : Matrix (Fin 1) (Fin 1) (ImagQuadField 2)) = 0 :=
        Matrix.ext fun _ _ ↦ by simp
      rw [h0_map, hatMat_of_mod_four_ne_one hd4, hermitianThetaChar_fin_one]
      simp [Matrix.conjTranspose_zero, Matrix.trace_zero]
      rfl
    rw [Finset.sum_congr rfl fun p _ ↦ (hinner p).trans (hermitianThetaVec_def _ _ _ _),
      ← Summable.tsum_finsetSum (fun p _ ↦ summable_hermitianThetaVecTerm 2 0 _ hW),
      ← Equiv.tsum_eq coordEquiv.symm]
    have hterm_sum : ∀ q : ℤ × ℤ,
        ((4 : ℕ) : ℂ)⁻¹ *
          ∑ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
            hermitianThetaVecTerm 2 0
              (fun _ ↦ (p.1.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ +
                (p.2.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ * QuadraticAlgebra.omega)
              W (coordEquiv.symm q) =
        if Even q.1 then
          Complex.exp (-↑Real.pi * ((q.1 : ℂ) ^ 2 + 2 * (q.2 : ℂ) ^ 2))
        else 0 := by
      intro q
      have hterm_p : ∀ p : Fin 2 × Fin 2,
          hermitianThetaVecTerm 2 0
            (fun _ ↦ (p.1.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ +
              (p.2.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ * QuadraticAlgebra.omega)
            W (coordEquiv.symm q) =
          Complex.exp (-↑Real.pi * ((q.1 : ℂ) ^ 2 + 2 * (q.2 : ℂ) ^ 2)) *
            (-1 : ℂ) ^ (q.1 * (p.1.1 : ℤ)) := by
        intro p
        rw [hermitianThetaVecTerm_def]
        have hq0 : ∀ i : Fin 1, coordEquiv.symm q i = coordEquiv.symm q 0 := fun i ↦ by
          rw [Fin.eq_zero i]
        have hquad : ↑Real.pi * Complex.I *
            (star (fun _ : Fin 1 ↦ imagQuadToComplex 2
              ((coordEquiv.symm q) 0 : ImagQuadField 2)) ⬝ᵥ
              (W *ᵥ fun _ : Fin 1 ↦ imagQuadToComplex 2
                ((coordEquiv.symm q) 0 : ImagQuadField 2))) =
            -↑Real.pi * ((q.1 : ℂ) ^ 2 + 2 * (q.2 : ℂ) ^ 2) := by
          simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, Pi.star_apply, mulVec, W, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, imagQuadToComplex_apply]
          rw [hcoord]
          have hsq2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
            exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          have hi4 : (Complex.I : ℂ) ^ 4 = 1 := by
            linear_combination ((Complex.I : ℂ) ^ 2 - 1) * Complex.I_sq
          dsimp only; push_cast
          simp only [mul_one, star_add, star_mul, Complex.star_def,
            map_intCast, Complex.conj_ofReal, Complex.conj_I]
          ring_nf
          rw [hi4, Complex.I_sq, hsq2]
          ring
        have hlin_re :
            (star (fun _ : Fin 1 ↦ imagQuadToComplex 2
              ((coordEquiv.symm q) 0 : ImagQuadField 2)) ⬝ᵥ
              fun _ : Fin 1 ↦ imagQuadToComplex 2
                ((p.1.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ +
                  (p.2.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ *
                    QuadraticAlgebra.omega)).re =
              (q.1 : ℝ) * (p.1.1 : ℝ) * 2⁻¹ + (q.2 : ℝ) * (p.2.1 : ℝ) := by
          rw [re_dotProduct_imagQuadToComplex]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
          rw [hcoord]
          simp [hinv2]
          ring
        have hlin : Complex.exp (2 * ↑Real.pi * Complex.I *
            ↑(star (fun _ : Fin 1 ↦ imagQuadToComplex 2
              ((coordEquiv.symm q) 0 : ImagQuadField 2)) ⬝ᵥ
              fun _ : Fin 1 ↦ imagQuadToComplex 2
                ((p.1.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ +
                  (p.2.1 : ImagQuadField 2) * (2 : ImagQuadField 2)⁻¹ *
                    QuadraticAlgebra.omega)).re) =
            (-1 : ℂ) ^ (q.1 * (p.1.1 : ℤ)) := by
          rw [hlin_re]
          have harg : 2 * (Real.pi : ℂ) * Complex.I *
              (((q.1 : ℝ) * (p.1.1 : ℝ) * 2⁻¹ + (q.2 : ℝ) * (p.2.1 : ℝ) : ℝ) : ℂ) =
              ((q.1 * (p.1.1 : ℤ) : ℤ) : ℂ) * (Real.pi * Complex.I) +
                ((q.2 * (p.2.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
            exp_int_mul_pi_mul_I]
        simp_rw [Pi.zero_apply, add_zero, hq0]
        rw [hquad, Complex.exp_add, hlin]
      simp_rw [hterm_p, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        mul_zero, mul_one, zpow_zero]
      rcases Int.even_or_odd q.1 with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hev : Even q.1 := ⟨k, hk⟩
        simp only [hev, ↓reduceIte, hev.neg_one_zpow]; ring
      · have hodd : Odd q.1 := ⟨k, hk⟩
        have hnev : ¬ Even q.1 := Int.not_even_iff_odd.mpr hodd
        simp only [hnev, ↓reduceIte, hodd.neg_one_zpow]; ring
    rw [← tsum_mul_left]; simp_rw [hterm_sum]
    let S_even : Set (ℤ × ℤ) := {q | Even q.1}
    have hsupp : Function.support (fun q : ℤ × ℤ ↦
        if Even q.1 then
          Complex.exp (-↑Real.pi * ((q.1 : ℂ) ^ 2 + 2 * (q.2 : ℂ) ^ 2))
        else 0) ⊆ S_even := by
      intro q hq; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq
      exact hq.1
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    let eEven : (ℤ × ℤ) ≃ ↥S_even :=
      { toFun := fun q ↦ ⟨(2 * q.1, q.2), ⟨q.1, by dsimp only; ring⟩⟩
        invFun := fun q ↦ (q.1.1 / 2, q.1.2)
        left_inv := fun q ↦ Prod.ext (Int.mul_ediv_cancel_left q.1 two_ne_zero) rfl
        right_inv := fun q ↦ by
          obtain ⟨k, hk⟩ := q.2; apply Subtype.ext; apply Prod.ext
          · change 2 * (q.1.1 / 2) = q.1.1; omega
          · rfl }
    rw [← Equiv.tsum_eq eEven]
    have hLHS2 : hermitianThetaVec 2 (g := 1) 0 0 (((2 : ℝ) : ℂ) • (Complex.I • 1)) =
        ∑' q : ℤ × ℤ, Complex.exp (-↑Real.pi * (2 * (q.1 : ℂ) ^ 2 + 4 * (q.2 : ℂ) ^ 2)) := by
      rw [hermitianThetaVec_def, ← Equiv.tsum_eq coordEquiv.symm]
      refine tsum_congr fun q ↦ ?_
      rw [hermitianThetaVecTerm_zero_ofReal_smul_I_smul_one, Complex.ofReal_exp]; congr 1
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply,
        add_zero, imagQuadToComplex_apply]
      rw [hcoord]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hsq2ℂ : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by exact_mod_cast hsq2
      have hnorm : ‖(q.1 : ℂ) + (q.2 : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I)‖ ^ 2 =
          (q.1 : ℝ) ^ 2 + ((q.2 : ℝ) * Real.sqrt 2) ^ 2 := by
        simpa [mul_assoc, Complex.ofReal_mul] using
          normSq_ofReal_add_mul_I (q.1 : ℝ) ((q.2 : ℝ) * Real.sqrt 2)
      have hnormℂ : (‖(q.1 : ℂ) + (q.2 : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I)‖ : ℂ) ^ 2 =
          (q.1 : ℂ) ^ 2 + ((q.2 : ℂ) * Real.sqrt 2) ^ 2 := by exact_mod_cast hnorm
      dsimp only; simp only [Nat.cast_ofNat]; push_cast; rw [hnormℂ]
      linear_combination (-(Real.pi : ℂ) * 2 * (q.2 : ℂ) ^ 2) * hsq2ℂ
    rw [hLHS2, ← Equiv.tsum_eq (Equiv.prodComm ℤ ℤ)]
    refine tsum_congr fun q ↦ ?_
    have he1 : (eEven q.swap).1.1 = 2 * q.2 := rfl
    have he2 : (eEven q.swap).1.2 = q.1 := rfl
    simp only [Equiv.prodComm_apply, he1, he2, even_two, Even.mul_right, ↓reduceIte]
    congr 1; push_cast; ring
  rw [hLHS, hRHS]
  intro heq
  exact absurd (congrArg Complex.re heq) (ne_of_lt
    (re_hermitianThetaVec_zero_zero_ofReal_smul_I_smul_one_strictAnti 2 (le_refl 1) zero_lt_two
      (by norm_num : (2 : ℝ) < 4)))

end LiteralAnalysis

end Papers.arxiv_2301_09243

end
