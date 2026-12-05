module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhana Kuncheva and Ognyan Kounchev,
"Spectral properties of the Laplacian of temporal networks following a constant block Jacobi
model", arXiv:2301.13159 (v1), https://arxiv.org/abs/2301.13159. Original paper copyright (c)
2023 Zhana Kuncheva and Ognyan Kounchev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_13159.BlockFourierTransform
public import Papers.arxiv_2301_13159.SupraLaplacianTheory

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Supra-Laplacian Spectral Decomposition, Block-Sinusoid Eigenvectors, and Multiplicity Sharpness

This module formalizes Section 3.2 of Kuncheva and Kounchev
(`arXiv:2301.13159v1`) inside `Papers.arxiv_2301_13159` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Supra-Laplacian spectrum and multiplicity corollaries**: characteristic polynomial
  factorization, complex and real spectrum unions, algebraic and geometric multiplicity sums, and
  eigenvalue multiset decomposition for `constBlockJacobiSupraLap G T ω`.
- **Complex and real block-sinusoid eigenvectors**:
  `blockExpVec`, `blockCosVec`, `blockSinVec`, eigenvector lifting for `periodicBlockJacobi` and
  `constBlockJacobiSupraLap`, zero-frequency mode `k = 0`, orthogonality, squared norms, linear
  independence, and two-dimensional real eigenspaces for paired frequencies (`0 < k.val` and
  `2 * k.val ≠ T`).
- **Kernel simplicity and `K₂` sharpness counterexamples**: one-dimensional kernel of
  `constBlockJacobiSupraLap G T ω` on connected graphs for `ω > 0`, concrete `K₂` witnesses at
  `T = 4` (even) and `T = 5` (odd, `k = 1`), and universal refutations of the two unpaired-mode
  omissions in lines 513–514 of `arXiv:2301.13159v1`.
-/

public section

namespace Papers.arxiv_2301_13159

open Finset Matrix Polynomial

/-! ### 1. Supra-Laplacian Spectrum and Multiplicity Corollaries -/

section SupraLapSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Characteristic polynomial factorization for `constBlockJacobiSupraLap G T ω`. -/
theorem charpoly_constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω : ℝ) :
    (constBlockJacobiSupraLap G T ω).charpoly =
      ∏ k : Fin T, (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k).charpoly := by
  rw [constBlockJacobiSupraLap_def, charpoly_periodicBlockJacobi]

/-- Complex spectrum decomposition of `(constBlockJacobiSupraLap G T ω).map Complex.ofReal` as the
union of the complex spectra of its Fourier fibers. -/
theorem spectrum_complex_constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω : ℝ) :
    spectrum ℂ ((constBlockJacobiSupraLap G T ω).map Complex.ofReal) =
      ⋃ k : Fin T,
        spectrum ℂ
          ((jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k).map Complex.ofReal) :=
  by rw [constBlockJacobiSupraLap_def, spectrum_complex_periodicBlockJacobi]

/-- Real spectrum decomposition of `constBlockJacobiSupraLap G T ω` as the union of the real
spectra of its Fourier fibers. -/
theorem spectrum_real_constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω : ℝ) :
    spectrum ℝ (constBlockJacobiSupraLap G T ω) =
      ⋃ k : Fin T,
        spectrum ℝ (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k) := by
  rw [constBlockJacobiSupraLap_def, spectrum_real_periodicBlockJacobi]

/-- Additive decomposition of algebraic multiplicity via `rootMultiplicity` for
`constBlockJacobiSupraLap G T ω` across all Fourier fibers. -/
theorem rootMultiplicity_charpoly_constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω μ : ℝ) :
    (constBlockJacobiSupraLap G T ω).charpoly.rootMultiplicity μ =
      ∑ k : Fin T,
        (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k).charpoly.rootMultiplicity
          μ := by
  rw [constBlockJacobiSupraLap_def, rootMultiplicity_charpoly_periodicBlockJacobi]

/-- Geometric multiplicity decomposition of the `μ`-eigenspace of `constBlockJacobiSupraLap G T ω`
across all Fourier fibers. -/
theorem finrank_eigenspace_constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (constBlockJacobiSupraLap G T ω)) μ) =
      ∑ k : Fin T,
        Module.finrank ℝ
          (Module.End.eigenspace
            (Matrix.toLin'
              (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k)) μ) := by
  rw [constBlockJacobiSupraLap_def]
  exact finrank_eigenspace_periodicBlockJacobi T (isSymm_jacobiDiagBlock G ω)
    (isSymm_jacobiOffDiagBlock G ω) μ

/-- Multiset equality of eigenvalues (with multiplicities) of `constBlockJacobiSupraLap G T ω`
across all Fourier fibers. -/
theorem multiset_eigenvalues_constBlockJacobiSupraLap (T : ℕ) [NeZero T] (ω : ℝ) :
    Finset.univ.val.map (isHermitian_constBlockJacobiSupraLap G T ω).eigenvalues =
      ∑ k : Fin T,
        Finset.univ.val.map (isHermitian_jacobiFiber_block G T ω k).eigenvalues :=
  multiset_eigenvalues_periodicBlockJacobi T (isHermitian_constBlockJacobiSupraLap G T ω)
    (isHermitian_jacobiFiber_block G T ω)

end SupraLapSpectrum

/-! ### 2. Complex and Real Block-Sinusoid Eigenvectors -/

section BlockSinusoidEigenvectors

variable {V : Type*}

/-- Complex block-exponential vector `q ↦ exp(I * q.1 * k * 2π / T) * v q.2` lifted from `v`. -/
@[expose] noncomputable def blockExpVec (T : ℕ) (k : Fin T) (v : V → ℝ) : Fin T × V → ℂ :=
  fun q ↦ Complex.exp (Complex.I * (q.1 : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) * (v q.2 : ℂ)

/-- Definitional expansion of `blockExpVec`. -/
theorem blockExpVec_def (T : ℕ) (k : Fin T) (v : V → ℝ) :
    blockExpVec T k v = fun q ↦
      Complex.exp (Complex.I * (q.1 : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) * (v q.2 : ℂ) := rfl

@[simp, grind =] theorem blockExpVec_apply (T : ℕ) (k : Fin T) (v : V → ℝ) (j : Fin T) (u : V) :
    blockExpVec T k v (j, u) =
      Complex.exp (Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) * (v u : ℂ) := rfl

/-- Real block-cosine vector `q ↦ cos(q.1 * k * 2π / T) * v q.2` lifted from `v : V → ℝ`. -/
@[expose] noncomputable def blockCosVec (T : ℕ) (k : Fin T) (v : V → ℝ) : Fin T × V → ℝ :=
  fun q ↦ Real.cos ((q.1 : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) * v q.2

/-- Definitional expansion of `blockCosVec`. -/
theorem blockCosVec_def (T : ℕ) (k : Fin T) (v : V → ℝ) :
    blockCosVec T k v =
      fun q ↦ Real.cos ((q.1 : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) * v q.2 := rfl

@[simp, grind =] theorem blockCosVec_apply (T : ℕ) (k : Fin T) (v : V → ℝ) (j : Fin T) (u : V) :
    blockCosVec T k v (j, u) =
      Real.cos ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) * v u := rfl

/-- Real block-sine vector `q ↦ sin(q.1 * k * 2π / T) * v q.2` lifted from `v : V → ℝ`. -/
@[expose] noncomputable def blockSinVec (T : ℕ) (k : Fin T) (v : V → ℝ) : Fin T × V → ℝ :=
  fun q ↦ Real.sin ((q.1 : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) * v q.2

/-- Definitional expansion of `blockSinVec`. -/
theorem blockSinVec_def (T : ℕ) (k : Fin T) (v : V → ℝ) :
    blockSinVec T k v =
      fun q ↦ Real.sin ((q.1 : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) * v q.2 := rfl

@[simp, grind =] theorem blockSinVec_apply (T : ℕ) (k : Fin T) (v : V → ℝ) (j : Fin T) (u : V) :
    blockSinVec T k v (j, u) =
      Real.sin ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) * v u := rfl

private lemma blockExpVec_eq_re_add_im_mul_I (T : ℕ) (k : Fin T) (v : V → ℝ) (q : Fin T × V) :
    blockExpVec T k v q = (blockCosVec T k v q : ℂ) + (blockSinVec T k v q : ℂ) * Complex.I := by
  have harg : Complex.I * (q.1 : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ)) =
      (((q.1 : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  change Complex.exp (Complex.I * (q.1 : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) * (v q.2 : ℂ) = _
  rw [harg, Complex.exp_mul_I]
  simp only [blockCosVec_def, blockSinVec_def, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.ofReal_mul]
  ring

private lemma blockExpVec_re (T : ℕ) (k : Fin T) (v : V → ℝ) (q : Fin T × V) :
    (blockExpVec T k v q).re = blockCosVec T k v q := by
  rw [blockExpVec_eq_re_add_im_mul_I]; simp

private lemma blockExpVec_im (T : ℕ) (k : Fin T) (v : V → ℝ) (q : Fin T × V) :
    (blockExpVec T k v q).im = blockSinVec T k v q := by
  rw [blockExpVec_eq_re_add_im_mul_I]; simp

/-- Lifting a real fiber eigenvector `jacobiFiber T B C k *ᵥ v = μ • v` to `blockExpVec T k v`. -/
theorem periodicBlockJacobi_map_mulVec_blockExpVec {T : ℕ} [NeZero T] [Fintype V]
    {B C : Matrix V V ℝ} {k : Fin T} {v : V → ℝ} {μ : ℝ}
    (hv : jacobiFiber T B C k *ᵥ v = μ • v) :
    (periodicBlockJacobi T B C).map Complex.ofReal *ᵥ blockExpVec T k v =
      (μ : ℂ) • blockExpVec T k v := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have hfib_c : (jacobiFiber T B C k).map Complex.ofReal *ᵥ (fun u ↦ (v u : ℂ)) =
      (μ : ℂ) • fun u ↦ (v u : ℂ) := funext fun u ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hv u)
  let φ : Fin T → V → ℂ := fun m ↦ (if m = k then (T : ℂ) else 0) • fun u ↦ (v u : ℂ)
  have hexp_inv : blockExpVec T k v = blockInvDFT T φ := by
    ext ⟨j, u⟩
    rw [blockExpVec_apply, blockInvDFT_apply,
      Finset.sum_eq_single k (fun m _ hmk ↦ by simp [φ, hmk])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
    simp only [φ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hT_ne, one_mul, mul_comm]
  rw [periodicBlockJacobi_map_mulVec_eq_smul_iff_blockDFT]
  intro m
  rw [hexp_inv, blockDFT_blockInvDFT]
  by_cases hmk : m = k
  · subst hmk; simp only [φ, ↓reduceIte, Matrix.mulVec_smul, hfib_c, smul_smul, mul_comm]
  · simp only [φ, hmk, ↓reduceIte, zero_smul, Matrix.mulVec_zero, smul_zero]

/-- Lifting a real fiber eigenvector `jacobiFiber T B C k *ᵥ v = μ • v` to `blockCosVec T k v`. -/
theorem periodicBlockJacobi_mulVec_blockCosVec {T : ℕ} [NeZero T] [Fintype V]
    {B C : Matrix V V ℝ} {k : Fin T} {v : V → ℝ} {μ : ℝ}
    (hv : jacobiFiber T B C k *ᵥ v = μ • v) :
    periodicBlockJacobi T B C *ᵥ blockCosVec T k v = μ • blockCosVec T k v := by
  have h := periodicBlockJacobi_map_mulVec_blockExpVec hv
  ext q
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
    Complex.re_sum, Complex.re_ofReal_mul, blockExpVec_re] using congrArg Complex.re (congrFun h q)

/-- Lifting a real fiber eigenvector `jacobiFiber T B C k *ᵥ v = μ • v` to `blockSinVec T k v`. -/
theorem periodicBlockJacobi_mulVec_blockSinVec {T : ℕ} [NeZero T] [Fintype V]
    {B C : Matrix V V ℝ} {k : Fin T} {v : V → ℝ} {μ : ℝ}
    (hv : jacobiFiber T B C k *ᵥ v = μ • v) :
    periodicBlockJacobi T B C *ᵥ blockSinVec T k v = μ • blockSinVec T k v := by
  have h := periodicBlockJacobi_map_mulVec_blockExpVec hv
  ext q
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
    Complex.im_sum, Complex.im_ofReal_mul, blockExpVec_im] using congrArg Complex.im (congrFun h q)

/-- Lifting a fiber eigenvector of `constBlockJacobiSupraLap G T ω` to `blockCosVec T k v`. -/
theorem constBlockJacobiSupraLap_mulVec_blockCosVec {T : ℕ} [NeZero T] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : ℝ} {k : Fin T} {v : V → ℝ} {μ : ℝ}
    (hv : jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k *ᵥ v = μ • v) :
    constBlockJacobiSupraLap G T ω *ᵥ blockCosVec T k v = μ • blockCosVec T k v :=
  periodicBlockJacobi_mulVec_blockCosVec hv

/-- Lifting a fiber eigenvector of `constBlockJacobiSupraLap G T ω` to `blockSinVec T k v`. -/
theorem constBlockJacobiSupraLap_mulVec_blockSinVec {T : ℕ} [NeZero T] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ω : ℝ} {k : Fin T} {v : V → ℝ} {μ : ℝ}
    (hv : jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k *ᵥ v = μ • v) :
    constBlockJacobiSupraLap G T ω *ᵥ blockSinVec T k v = μ • blockSinVec T k v :=
  periodicBlockJacobi_mulVec_blockSinVec hv

/-- At zero frequency `k = 0`, `blockCosVec T 0 v` replicates `v` constantly across all layers. -/
@[simp] theorem blockCosVec_zero (T : ℕ) [NeZero T] (v : V → ℝ) :
    blockCosVec T 0 v = fun q ↦ v q.2 := by
  ext ⟨j, u⟩; simp [blockCosVec_apply]

/-- At zero frequency `k = 0`, `blockSinVec T 0 v = 0`. -/
@[simp] theorem blockSinVec_zero (T : ℕ) [NeZero T] (v : V → ℝ) :
    blockSinVec T 0 v = 0 := by
  ext ⟨j, u⟩; simp [blockSinVec_apply]

/-- At zero frequency `k = 0`, `blockCosVec T 0 (sqrtPerturbedDegMatrix G ω *ᵥ 1)` lies in the
kernel of `constBlockJacobiSupraLap G T ω` whenever all perturbed degrees are positive. -/
theorem constBlockJacobiSupraLap_mulVec_blockCosVec_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℕ) [NeZero T] {ω : ℝ}
    (hpos : ∀ i, 0 < perturbedDeg G ω i) :
    constBlockJacobiSupraLap G T ω *ᵥ blockCosVec T 0 (sqrtPerturbedDegMatrix G ω *ᵥ 1) = 0 :=
  (constBlockJacobiSupraLap_mulVec_blockCosVec G
    ((jacobiFiber_zero_mulVec_sqrtPerturbedDeg G T hpos).trans (zero_smul ℝ _).symm)).trans
    (zero_smul ℝ _)

private lemma sum_cos_sin_twice_root_of_unity {T : ℕ} [NeZero T] (k : Fin T)
    (hk0 : 0 < k.val) (hk2 : 2 * k.val ≠ T) :
    (∑ j : Fin T, Real.cos (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)))) = 0) ∧
    (∑ j : Fin T, Real.sin (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)))) = 0) := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have hT_real : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  let ζ : ℂ := Complex.exp (Complex.I * (2 * (k : ℂ)) * (2 * (Real.pi : ℂ) / (T : ℂ)))
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
    have him := congrArg Complex.im hq
    rw [show Complex.I * (2 * (k : ℂ)) * (2 * (Real.pi : ℂ) / (T : ℂ)) =
        (((2 * (k : ℝ) * (2 * Real.pi / (T : ℝ)) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      show (q : ℂ) * (2 * Real.pi * Complex.I) =
        (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_I_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_re] at him
    have hmulT := congrArg (· * (T : ℝ)) him
    rw [show 2 * (k : ℝ) * (2 * Real.pi / (T : ℝ)) * (T : ℝ) =
        2 * (k : ℝ) * (2 * Real.pi) by field_simp [hT_real]] at hmulT
    have heq : (2 * (k : ℝ)) = (q : ℝ) * (T : ℝ) :=
      mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
    have hint : (2 * (k : ℤ) : ℤ) = q * (T : ℤ) :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    have hlt := k.isLt
    have hT0 : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr (NeZero.pos T)
    have hq1 : q = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h0 | h2
      · have : q ≤ 0 := by omega
        nlinarith
      · have : 2 ≤ q := by omega
        nlinarith
    subst hq1; omega
  have hpowT : ζ ^ T = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul,
      show (T : ℂ) * (Complex.I * (2 * (k : ℂ)) * (2 * (Real.pi : ℂ) / (T : ℂ))) =
        (((2 * (k : ℕ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hT_ne],
      Complex.exp_int_mul_two_pi_mul_I]
  have hsum : ∑ j : Fin T,
      Complex.exp (Complex.I * (2 * (k : ℂ)) * (j : ℂ) * (2 * Real.pi / (T : ℝ))) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
        Complex.exp (Complex.I * (2 * (k : ℂ)) * (j : ℂ) * (2 * Real.pi / (T : ℝ)))),
      Finset.sum_congr rfl fun (j : ℕ) _ ↦ show
        Complex.exp (Complex.I * (2 * (k : ℂ)) * (j : ℂ) * (2 * Real.pi / (T : ℝ))) = ζ ^ j by
        dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring,
      geom_sum_eq hζ_ne, hpowT, sub_self, zero_div]
  have heq (j : Fin T) :
      Complex.exp (Complex.I * (2 * (k : ℂ)) * (j : ℂ) * (2 * Real.pi / (T : ℝ))) =
        (Real.cos (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)))) : ℂ) +
          (Real.sin (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)))) : ℂ) * Complex.I := by
    rw [show Complex.I * (2 * (k : ℂ)) * (j : ℂ) * (2 * Real.pi / (T : ℝ)) =
        ((2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  simp_rw [heq] at hsum
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.re_sum, Complex.im_sum, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add,
    Complex.zero_re, Complex.zero_im] at hre him
  exact ⟨hre, him⟩

/-- For non-degenerate paired frequencies (`0 < k.val` and `2 * k.val ≠ T`), `blockCosVec T k v`
and `blockSinVec T k v` are orthogonal. -/
theorem dotProduct_blockCosVec_blockSinVec {T : ℕ} [NeZero T] [Fintype V] (k : Fin T)
    (hk0 : 0 < k.val) (hk2 : 2 * k.val ≠ T) (v : V → ℝ) :
    dotProduct (blockCosVec T k v) (blockSinVec T k v) = 0 := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  have hsin := (sum_cos_sin_twice_root_of_unity k hk0 hk2).2
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hterm (j : Fin T) :
      blockCosVec T k v (j, u) * blockSinVec T k v (j, u) =
        (v u ^ 2 / 2) * Real.sin (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)))) := by
    rw [blockCosVec_apply, blockSinVec_apply, Real.sin_two_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, hsin, mul_zero]

/-- Squared Euclidean norm of `blockCosVec T k v` for paired frequencies (`0 < k.val` and
`2 * k.val ≠ T`). -/
theorem dotProduct_blockCosVec_self {T : ℕ} [NeZero T] [Fintype V] (k : Fin T) (hk0 : 0 < k.val)
    (hk2 : 2 * k.val ≠ T) (v : V → ℝ) :
    dotProduct (blockCosVec T k v) (blockCosVec T k v) = ((T : ℝ) / 2) * dotProduct v v := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  have hcos := (sum_cos_sin_twice_root_of_unity k hk0 hk2).1
  have hinner (u : V) :
      ∑ j : Fin T, blockCosVec T k v (j, u) * blockCosVec T k v (j, u) =
        ((T : ℝ) / 2) * (v u * v u) := by
    have hterm (j : Fin T) :
        blockCosVec T k v (j, u) * blockCosVec T k v (j, u) =
          (v u * v u / 2) *
            (1 + Real.cos (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))))) := by
      rw [blockCosVec_apply]
      have hsq := Real.cos_two_mul ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)))
      have hc2 : Real.cos ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) ^ 2 =
          (1 + Real.cos (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))))) / 2 := by linarith
      calc _ = (v u * v u) * Real.cos ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) ^ 2 := by ring
        _ = _ := by rw [hc2]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hcos, add_zero]
    ring
  simp_rw [hinner, ← Finset.mul_sum, dotProduct]

/-- Squared Euclidean norm of `blockSinVec T k v` for paired frequencies (`0 < k.val` and
`2 * k.val ≠ T`). -/
theorem dotProduct_blockSinVec_self {T : ℕ} [NeZero T] [Fintype V] (k : Fin T) (hk0 : 0 < k.val)
    (hk2 : 2 * k.val ≠ T) (v : V → ℝ) :
    dotProduct (blockSinVec T k v) (blockSinVec T k v) = ((T : ℝ) / 2) * dotProduct v v := by
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  have hcos := (sum_cos_sin_twice_root_of_unity k hk0 hk2).1
  have hinner (u : V) :
      ∑ j : Fin T, blockSinVec T k v (j, u) * blockSinVec T k v (j, u) =
        ((T : ℝ) / 2) * (v u * v u) := by
    have hterm (j : Fin T) :
        blockSinVec T k v (j, u) * blockSinVec T k v (j, u) =
          (v u * v u / 2) *
            (1 - Real.cos (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))))) := by
      rw [blockSinVec_apply]
      have hsq := Real.cos_two_mul ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)))
      have hid := Real.sin_sq_add_cos_sq ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ)))
      have hs2 : Real.sin ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) ^ 2 =
          (1 - Real.cos (2 * ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))))) / 2 := by linarith
      calc _ = (v u * v u) * Real.sin ((j : ℝ) * (k : ℝ) * (2 * Real.pi / (T : ℝ))) ^ 2 := by ring
        _ = _ := by rw [hs2]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, hcos, sub_zero]
    ring
  simp_rw [hinner, ← Finset.mul_sum, dotProduct]

/-- For nonzero `v` and paired frequency `0 < k.val`, `2 * k.val ≠ T`, the real block-sinusoid
vectors `blockCosVec T k v` and `blockSinVec T k v` are linearly independent over `ℝ`. -/
theorem linearIndependent_blockCosVec_blockSinVec {T : ℕ} [NeZero T] [Finite V] (k : Fin T)
    (hk0 : 0 < k.val) (hk2 : 2 * k.val ≠ T) {v : V → ℝ} (hv : v ≠ 0) :
    LinearIndependent ℝ ![blockCosVec T k v, blockSinVec T k v] := by
  have := Fintype.ofFinite V
  have hvv : dotProduct v v ≠ 0 := mt dotProduct_self_eq_zero.mp hv
  have hvv_pos : 0 < dotProduct v v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) hvv.symm
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  have hnorm_sin : dotProduct (blockSinVec T k v) (blockSinVec T k v) ≠ 0 := by
    rw [dotProduct_blockSinVec_self k hk0 hk2 v]; positivity
  have hsin_ne : blockSinVec T k v ≠ 0 := fun h ↦ hnorm_sin (by simp [h])
  rw [linearIndependent_fin2]
  refine ⟨hsin_ne, fun a ha ↦ ?_⟩
  have hdot := congrArg (fun w ↦ dotProduct (blockSinVec T k v) w) ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct_smul, smul_eq_mul] at hdot
  rw [dotProduct_comm (blockSinVec T k v) (blockCosVec T k v),
    dotProduct_blockCosVec_blockSinVec k hk0 hk2 v] at hdot
  have ha0 : a = 0 := (mul_eq_zero.mp hdot).resolve_right hnorm_sin
  subst ha0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul] at ha
  have hnorm_cos : dotProduct (blockCosVec T k v) (blockCosVec T k v) ≠ 0 := by
    rw [dotProduct_blockCosVec_self k hk0 hk2 v]; positivity
  exact hnorm_cos (by rw [← ha, dotProduct_zero])

/-- For nonzero `v` and paired frequency `0 < k.val`, `2 * k.val ≠ T`, the real span of
`{blockCosVec T k v, blockSinVec T k v}` is two-dimensional. -/
theorem finrank_span_blockCosVec_blockSinVec {T : ℕ} [NeZero T] [Finite V] (k : Fin T)
    (hk0 : 0 < k.val) (hk2 : 2 * k.val ≠ T) {v : V → ℝ} (hv : v ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ ({blockCosVec T k v, blockSinVec T k v} : Set _)) = 2 := by
  have hlin := linearIndependent_blockCosVec_blockSinVec k hk0 hk2 hv
  rw [← Matrix.range_cons_cons_empty (blockCosVec T k v) (blockSinVec T k v) ![],
    finrank_span_eq_card hlin, Fintype.card_fin]

end BlockSinusoidEigenvectors

/-! ### 3. Kernel Simplicity on Connected Graphs and Multiplicity Parity Counterexamples -/

section KernelSimplicityAndCounterexamples

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma jacobiFiber_mulVec_eq_zero_of_ne_zero {T : ℕ} [NeZero T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ω : ℝ} (hω : 0 < ω)
    (hpos : ∀ i, 0 < perturbedDeg G ω i) {k : Fin T} (hk : k ≠ 0) {y : V → ℝ}
    (hy : jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k *ᵥ y = 0) :
    y = 0 := by
  have hquad : dotProduct y
      (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k *ᵥ y) = 0 := by
    rw [hy, dotProduct_zero]
  rw [dotProduct_jacobiFiber_mulVec G T hω.le k y] at hquad
  have hlap_nonneg : 0 ≤ dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ y)
      (G.lapMatrix ℝ *ᵥ (invSqrtPerturbedDegMatrix G ω *ᵥ y)) := by
    rw [G.dotProduct_lapMatrix_mulVec_eq_half_sum]; positivity
  have hθ_lt : (k : ℝ) * (2 * Real.pi / (T : ℝ)) < 2 * Real.pi := by
    have hk_lt : (k : ℝ) < (T : ℝ) := Nat.cast_lt.mpr k.isLt
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
    calc (k : ℝ) * (2 * Real.pi / (T : ℝ)) < (T : ℝ) * (2 * Real.pi / (T : ℝ)) := by gcongr
      _ = 2 * Real.pi := mul_div_cancel₀ _ hT_pos.ne'
  have hθ_pos : 0 < (k : ℝ) * (2 * Real.pi / (T : ℝ)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Fin.pos_iff_ne_zero.mpr hk)
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
    positivity
  have hcos_lt : Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))) < 1 :=
    lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ by
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hθ_lt] at h1; linarith
  have hfac_pos : 0 < 2 * ω * (1 - Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ)))) := by
    have h1sub : 0 < 1 - Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))) := sub_pos.mpr hcos_lt
    positivity
  have hnorm_nonneg : 0 ≤ dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ y)
      (invSqrtPerturbedDegMatrix G ω *ᵥ y) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hnorm0 : 2 * ω * (1 - Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ)))) *
      dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ y) (invSqrtPerturbedDegMatrix G ω *ᵥ y) = 0 :=
    ((add_eq_zero_iff_of_nonneg hlap_nonneg (mul_nonneg hfac_pos.le hnorm_nonneg)).mp hquad).2
  have hdot0 : dotProduct (invSqrtPerturbedDegMatrix G ω *ᵥ y)
      (invSqrtPerturbedDegMatrix G ω *ᵥ y) = 0 :=
    (mul_eq_zero.mp hnorm0).resolve_left hfac_pos.ne'
  ext v
  have hv0 := congrFun (dotProduct_self_eq_zero.mp hdot0) v
  rw [invSqrtPerturbedDegMatrix_mulVec_apply, Pi.zero_apply] at hv0
  exact (mul_eq_zero.mp hv0).resolve_left (inv_pos.mpr (Real.sqrt_pos.mpr (hpos v))).ne'

/-- On any connected simple graph over a nontrivial finite vertex set and for any `T` with
`[NeZero T]` and `0 < ω`, the kernel of `constBlockJacobiSupraLap G T ω` has dimension `1`. -/
theorem Connected.finrank_ker_constBlockJacobiSupraLap_eq_one {T : ℕ} [NeZero T]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nontrivial V] (hconn : G.Connected) {ω : ℝ}
    (hω : 0 < ω) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (constBlockJacobiSupraLap G T ω))) = 1 := by
  rw [← Module.End.eigenspace_zero, finrank_eigenspace_constBlockJacobiSupraLap G T ω 0,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin T))]
  have hker0 : Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin'
      (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) 0)) 0) = 1 := by
    rw [Module.End.eigenspace_zero]
    have hspan : LinearMap.ker (Matrix.toLin'
          (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) 0)) =
        Submodule.span ℝ {sqrtPerturbedDegMatrix G ω *ᵥ 1} := by
      ext y
      rw [LinearMap.mem_ker, Matrix.toLin'_apply,
        Connected.jacobiFiber_zero_mulVec_eq_zero_iff hconn hω.le y, Submodule.mem_span_singleton]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
    rw [hspan, finrank_span_singleton (Connected.sqrtPerturbedDeg_mulVec_one_ne_zero hconn hω.le)]
  have hrest : ∑ k ∈ (Finset.univ : Finset (Fin T)).erase 0,
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin'
        (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k)) 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Module.End.eigenspace_zero]
    have hbot : LinearMap.ker (Matrix.toLin'
        (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω) k)) = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro y hy
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hy
      exact jacobiFiber_mulVec_eq_zero_of_ne_zero hω
        (fun i ↦ perturbedDeg_pos_of_connected hconn hω.le i) (Finset.ne_of_mem_erase hk) hy
    rw [hbot, finrank_bot]
  rw [hker0, hrest, add_zero]

private lemma mem_spectrum_real_of_mulVec_eq_smul {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Matrix Q Q ℝ} {μ : ℝ} {v : Q → ℝ} (hv : v ≠ 0) (heig : M *ᵥ v = μ • v) :
    μ ∈ spectrum ℝ M := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  apply hv
  have hsub : (algebraMap ℝ (Matrix Q Q ℝ) μ - M) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      heig, sub_self]
  calc v = (1 : Matrix Q Q ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = ((↑u⁻¹ : Matrix Q Q ℝ) * (↑u : Matrix Q Q ℝ)) *ᵥ v := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : Matrix Q Q ℝ) *ᵥ ((algebraMap ℝ (Matrix Q Q ℝ) μ - M) *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, hu]
    _ = 0 := by rw [hsub, Matrix.mulVec_zero]

private lemma top_fin_two_connected : (⊤ : SimpleGraph (Fin 2)).Connected := by
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v ↦ (eq_or_ne u v).elim (fun h ↦ h ▸ SimpleGraph.Reachable.refl u)
    (fun h ↦ SimpleGraph.Adj.reachable (G := ⊤) h), ⟨0⟩⟩

private lemma jacobiFiber_top_fin_two_one_mulVec_ones (T : ℕ) (k : Fin T) :
    jacobiFiber T (jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1)
        (jacobiOffDiagBlock (⊤ : SimpleGraph (Fin 2)) 1) k *ᵥ (1 : Fin 2 → ℝ) =
      ((2 - 2 * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ)))) / 3) • (1 : Fin 2 → ℝ) := by
  have hdeg : ∀ i : Fin 2, perturbedDeg (⊤ : SimpleGraph (Fin 2)) 1 i = 3 := fun i ↦ by
    rw [perturbedDeg_def, show (⊤ : SimpleGraph (Fin 2)).degree i = 1 from
      SimpleGraph.IsRegularOfDegree.top.degree_eq i]
    norm_num
  have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hdiag : jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1 =
      Matrix.of ![![(1 : ℝ), -(1 / 3 : ℝ)], ![-(1 / 3 : ℝ), 1]] := by
    rw [jacobiDiagBlock_eq_one_sub (⊤ : SimpleGraph (Fin 2)) (fun i ↦ by rw [hdeg i]; norm_num),
      invSqrtPerturbedDegMatrix_def]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      hdeg, SimpleGraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [hsq]
  have hoff : jacobiOffDiagBlock (⊤ : SimpleGraph (Fin 2)) 1 =
      Matrix.of ![![-(1 / 3 : ℝ), 0], ![0, -(1 / 3 : ℝ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [jacobiOffDiagBlock_apply_self, hdeg]
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [jacobiFiber_apply, hdiag, hoff, Matrix.of_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  fin_cases i <;> simp <;> ring

/-- Counterexample for even layer count (`T = 4`): on `K₂ = (⊤ : SimpleGraph (Fin 2))` with
coupling `ω = 1 > 0`, `0` lies in the real spectrum of `constBlockJacobiSupraLap (⊤) 4 1` with odd
multiplicity (`1`), witnessing the unpaired `k = 0` mode. -/
theorem counterexample_even_layers_odd_multiplicity_fin2 :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (0 : ℝ) ∈ spectrum ℝ (constBlockJacobiSupraLap (⊤ : SimpleGraph (Fin 2)) 4 1) ∧
        ¬ Even (Module.finrank ℝ
          (Module.End.eigenspace
            (Matrix.toLin' (constBlockJacobiSupraLap (⊤ : SimpleGraph (Fin 2)) 4 1)) 0)) := by
  refine ⟨top_fin_two_connected, ?_, ?_⟩
  · rw [spectrum_real_constBlockJacobiSupraLap, Set.mem_iUnion]
    refine ⟨0, mem_spectrum_real_of_mulVec_eq_smul
      (Connected.sqrtPerturbedDeg_mulVec_one_ne_zero top_fin_two_connected zero_le_one) ?_⟩
    rw [zero_smul]
    exact jacobiFiber_zero_mulVec_sqrtPerturbedDeg (⊤ : SimpleGraph (Fin 2)) 4
      (fun i ↦ perturbedDeg_pos_of_connected top_fin_two_connected zero_le_one i)
  · rw [Module.End.eigenspace_zero,
      Connected.finrank_ker_constBlockJacobiSupraLap_eq_one top_fin_two_connected zero_lt_one]
    decide

/-- Universal refutation of the even-layer even-multiplicity claim: it is false that for every
connected simple graph on a finite nontrivial vertex set, every even `T ≥ 3`, and every `ω > 0`,
all real eigenvalues of `constBlockJacobiSupraLap G T ω` have even multiplicity. -/
theorem not_forall_even_multiplicity_even_layers :
    ¬ ∀ (T : ℕ) [NeZero T], 3 ≤ T → Even T →
        ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
          (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
          ∀ (ω : ℝ), 0 < ω →
            ∀ μ ∈ spectrum ℝ (constBlockJacobiSupraLap G T ω),
              Even (Module.finrank ℝ
                (Module.End.eigenspace (Matrix.toLin' (constBlockJacobiSupraLap G T ω)) μ)) := by
  intro h
  obtain ⟨hconn, hmem, hnot⟩ := counterexample_even_layers_odd_multiplicity_fin2
  exact hnot (h 4 (by omega) ⟨2, rfl⟩ (Fin 2) (⊤ : SimpleGraph (Fin 2)) hconn 1 zero_lt_one 0 hmem)

/-- Counterexample for odd layer count (`T = 5`) at `k = 1 = (T - 1) / 2 - 1`: on
`K₂ = (⊤ : SimpleGraph (Fin 2))` with coupling `ω = 1 > 0`, the eigenvalue
`μ = (2 - 2 cos(2π / 5)) / 3` of the `k = 1` Fourier fiber has eigenspace dimension at least `2`
in `constBlockJacobiSupraLap (⊤) 5 1`. -/
theorem counterexample_odd_layers_midpoint_not_unique_fin2 :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      ∃ μ ∈ spectrum ℝ
          (jacobiFiber 5 (jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1)
            (jacobiOffDiagBlock (⊤ : SimpleGraph (Fin 2)) 1) ⟨1, by omega⟩),
        2 ≤ Module.finrank ℝ
          (Module.End.eigenspace
            (Matrix.toLin' (constBlockJacobiSupraLap (⊤ : SimpleGraph (Fin 2)) 5 1)) μ) := by
  let k₁ : Fin 5 := ⟨1, by omega⟩
  let μ : ℝ := (2 - 2 * Real.cos ((k₁ : ℝ) * (2 * Real.pi / (5 : ℝ)))) / 3
  have hv_ne : (1 : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hfib : jacobiFiber 5 (jacobiDiagBlock (⊤ : SimpleGraph (Fin 2)) 1)
      (jacobiOffDiagBlock (⊤ : SimpleGraph (Fin 2)) 1) k₁ *ᵥ (1 : Fin 2 → ℝ) =
      μ • (1 : Fin 2 → ℝ) := jacobiFiber_top_fin_two_one_mulVec_ones 5 k₁
  refine ⟨top_fin_two_connected, μ, mem_spectrum_real_of_mulVec_eq_smul hv_ne hfib, ?_⟩
  have hspan_le : Submodule.span ℝ ({blockCosVec 5 k₁ (1 : Fin 2 → ℝ),
      blockSinVec 5 k₁ (1 : Fin 2 → ℝ)} : Set _) ≤
      Module.End.eigenspace
        (Matrix.toLin' (constBlockJacobiSupraLap (⊤ : SimpleGraph (Fin 2)) 5 1)) μ := by
    rw [Submodule.span_le]
    rintro w (rfl | rfl)
    · exact Module.End.mem_eigenspace_iff.mpr
        (constBlockJacobiSupraLap_mulVec_blockCosVec (⊤ : SimpleGraph (Fin 2)) hfib)
    · exact Module.End.mem_eigenspace_iff.mpr
        (constBlockJacobiSupraLap_mulVec_blockSinVec (⊤ : SimpleGraph (Fin 2)) hfib)
  calc 2 = Module.finrank ℝ (Submodule.span ℝ ({blockCosVec 5 k₁ (1 : Fin 2 → ℝ),
        blockSinVec 5 k₁ (1 : Fin 2 → ℝ)} : Set _)) :=
      (finrank_span_blockCosVec_blockSinVec k₁ (by decide) (by decide) hv_ne).symm
    _ ≤ Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (constBlockJacobiSupraLap (⊤ : SimpleGraph (Fin 2)) 5 1)) μ) :=
      Submodule.finrank_mono hspan_le

/-- Universal refutation of the odd-layer unique-eigenvalue claim at `k = (T - 1) / 2 - 1`: it is
false that for every odd `T ≥ 5`, every connected simple graph on a finite nontrivial vertex set,
and every `ω > 0`, every eigenvalue of the `k = (T - 1) / 2 - 1` Fourier fiber has multiplicity
`1` in `constBlockJacobiSupraLap G T ω`. -/
theorem not_simple_eigenvalues_at_odd_sub_one :
    ¬ ∀ (T : ℕ) [NeZero T] (hT : 5 ≤ T), Odd T →
        ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
          (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
          ∀ (ω : ℝ), 0 < ω →
            ∀ μ ∈ spectrum ℝ
                (jacobiFiber T (jacobiDiagBlock G ω) (jacobiOffDiagBlock G ω)
                  ⟨(T - 1) / 2 - 1, by omega⟩),
              Module.finrank ℝ
                (Module.End.eigenspace (Matrix.toLin' (constBlockJacobiSupraLap G T ω)) μ) = 1 :=
  by
  intro h
  obtain ⟨hconn, μ, hmem, hge⟩ := counterexample_odd_layers_midpoint_not_unique_fin2
  have heq := h 5 (by omega) ⟨2, rfl⟩ (Fin 2) (⊤ : SimpleGraph (Fin 2)) hconn 1 zero_lt_one μ hmem
  omega

end KernelSimplicityAndCounterexamples

end Papers.arxiv_2301_13159
