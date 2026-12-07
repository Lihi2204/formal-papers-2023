module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Guangji Chen, Kaitao Meng,
   Shaodan Ma, Chau Yuen, Hing Cheung So, "3D Multi-Target Localization Via Intelligent
   Reflecting Surface: Protocol and Analysis", arXiv:2310.15574 (v2),
   https://arxiv.org/abs/2310.15574v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Array, Channel, and Stage I/II Signal Model (`arXiv:2310.15574v2`)
ULA/UPA steering, Kronecker responses, derivatives, repaired matrix products, channels,
Stage-I MUSIC, Stage-II echo, beam gain, and Gaussian law under standard Lean axioms. -/

public section
noncomputable section
namespace Papers.arxiv_2310_15574
open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### ULA Steering Vector and Derivatives -/
/-- Centered ULA steering vector at spatial direction `φ` with `N` elements. -/
def steeringVector (φ : ℝ) (N : ℕ) : Fin N → ℂ := fun k ↦
  Complex.exp (Complex.I * (((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi * φ / 2 : ℝ) : ℂ))
theorem steeringVector_def (φ : ℝ) (N : ℕ) : steeringVector φ N = fun k : Fin N ↦ Complex.exp
    (Complex.I * (((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi * φ / 2 : ℝ) : ℂ)) := by rfl
@[simp] theorem steeringVector_apply (φ : ℝ) (N : ℕ) (k : Fin N) : steeringVector φ N k =
    Complex.exp (Complex.I * (((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi * φ / 2 : ℝ) : ℂ)) := by
  rfl
@[simp] theorem steeringVector_zero (N : ℕ) : steeringVector 0 N = fun _ ↦ 1 := by ext k; simp
theorem steeringVector_add (φ₁ φ₂ : ℝ) (N : ℕ) :
    steeringVector (φ₁ + φ₂) N = steeringVector φ₁ N * steeringVector φ₂ N := by
  ext k; simp only [Pi.mul_apply, steeringVector_apply, ← Complex.exp_add]; congr 1; push_cast
  ring
theorem star_steeringVector (φ : ℝ) (N : ℕ) :
    star (steeringVector φ N) = steeringVector (-φ) N := by
  ext k; simp only [Pi.star_apply, RCLike.star_def, steeringVector_apply, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 1; push_cast; ring
theorem norm_steeringVector_apply (φ : ℝ) (N : ℕ) (k : Fin N) :
    ‖steeringVector φ N k‖ = 1 := by rw [steeringVector_apply, Complex.norm_exp_I_mul_ofReal]
theorem norm_star_steeringVector_apply (φ : ℝ) (N : ℕ) (k : Fin N) :
    ‖star (steeringVector φ N) k‖ = 1 := by simpa using norm_steeringVector_apply φ N k
/-- Derivative of the ULA steering vector with respect to spatial direction `φ`. -/
def steeringDeriv (φ : ℝ) (N : ℕ) : Fin N → ℂ := fun k ↦
  Complex.I * (((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) * steeringVector φ N k
theorem steeringDeriv_def (φ : ℝ) (N : ℕ) : steeringDeriv φ N = fun k : Fin N ↦ Complex.I *
    (((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) * steeringVector φ N k := by rfl
@[simp] theorem steeringDeriv_apply (φ : ℝ) (N : ℕ) (k : Fin N) : steeringDeriv φ N k =
    Complex.I * (((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) *
      steeringVector φ N k := by rfl
private theorem hasDerivAt_cexp_aff {f : ℝ → ℂ} {d : ℂ} (a b x : ℝ)
    (hf : ∀ ψ, f ψ = Complex.exp (Complex.I * (((a * ψ + b : ℝ) : ℂ))))
    (hd : d = f x * (Complex.I * (a : ℂ))) : HasDerivAt f d x := by
  rw [hd, hf x]; simpa [funext hf] using
    ((((hasDerivAt_id x).const_mul a).add_const b).ofReal_comp.const_mul Complex.I).cexp
theorem hasDerivAt_steeringVector (N : ℕ) (k : Fin N) (φ : ℝ) :
    HasDerivAt (fun ψ ↦ steeringVector ψ N k) (steeringDeriv φ N k) φ :=
  hasDerivAt_cexp_aff ((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi / 2) 0 φ
    (fun ψ ↦ by simp only [steeringVector_apply]; congr 2; push_cast; ring)
    (by simp only [steeringDeriv_apply]; push_cast; ring)
theorem steeringVector_add_two (φ : ℝ) (N : ℕ) (hN : 0 < N) :
    steeringVector (φ + 2) N = (-1 : ℂ) ^ (N - 1) • steeringVector φ N := by
  ext k; simp only [Pi.smul_apply, smul_eq_mul, steeringVector_apply]
  have hinv : ((-1 : ℂ) ^ (N - 1))⁻¹ = (-1 : ℂ) ^ (N - 1) := by rw [← inv_pow, inv_neg, inv_one]
  rw [show Complex.I * (((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi * (φ + 2) / 2 : ℝ) : ℂ) =
      Complex.I * (((2 * (k : ℝ) - (N : ℝ) + 1) * Real.pi * φ / 2 : ℝ) : ℂ) +
        (↑(k : ℕ) * (2 * Real.pi * Complex.I) - ↑(N - 1) * (Real.pi * Complex.I)) by
      push_cast; rw [Nat.cast_sub hN, Nat.cast_one]; ring, Complex.exp_add, Complex.exp_sub,
    Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    one_div, hinv, mul_comm]
theorem steeringVector_sub_two (φ : ℝ) (N : ℕ) (hN : 0 < N) :
    steeringVector (φ - 2) N = (-1 : ℂ) ^ (N - 1) • steeringVector φ N := by
  have h := steeringVector_add_two (φ - 2) N hN; rw [sub_add_cancel] at h
  rw [h, smul_smul, ← mul_pow]; simp
theorem steeringVector_add_two_of_even (φ : ℝ) {N : ℕ} (hN_pos : 0 < N) (hN : Even N) :
    steeringVector (φ + 2) N = -steeringVector φ N := by
  rcases hN with ⟨m, _⟩
  rw [steeringVector_add_two φ N hN_pos, Odd.neg_one_pow ⟨m - 1, by omega⟩, neg_one_smul]
theorem steeringVector_add_two_of_odd (φ : ℝ) {N : ℕ} (hN : Odd N) : steeringVector (φ + 2) N =
    steeringVector φ N := by rcases hN with ⟨m, rfl⟩; rw [steeringVector_add_two φ (2 * m + 1)
      (by omega), Even.neg_one_pow ⟨m, by omega⟩, one_smul]
private theorem steeringVector_conj_mul (φ : ℝ) (N : ℕ) (k : Fin N) :
    (starRingEnd ℂ) (steeringVector φ N k) * steeringVector φ N k = 1 := by
  rw [← RCLike.star_def, ← Pi.star_apply, star_steeringVector, ← Pi.mul_apply,
    ← steeringVector_add, neg_add_cancel, steeringVector_zero]
theorem star_steeringVector_dotProduct_self (φ : ℝ) (N : ℕ) :
    star (steeringVector φ N) ⬝ᵥ steeringVector φ N = (N : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, steeringVector_conj_mul,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
private theorem sum_centered_linear (N : ℕ) : ∑ k : Fin N, (2 * (k : ℝ) - (N : ℝ) + 1) = 0 := by
  have hsum : ∑ k : Fin N, (2 * (k : ℝ) - (N : ℝ) + 1) =
      -(∑ k : Fin N, (2 * (k : ℝ) - (N : ℝ) + 1)) := by
    nth_rw 1 [← Equiv.sum_comp (Fin.revPerm : Fin N ≃ Fin N) fun k ↦ 2 * (k : ℝ) - (N : ℝ) + 1]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : ((k.rev : ℕ) : ℝ) + 1 + (k : ℝ) = (N : ℝ) := by
      exact_mod_cast show (k.rev : ℕ) + 1 + (k : ℕ) = N by have := Fin.val_rev k; omega
    simp only [Fin.revPerm_apply]; linarith
  linarith
theorem sum_centered_sq (N : ℕ) :
    ∑ k : Fin N, (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 3 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, show (2 * ((Fin.last N : Fin (N + 1)) : ℝ) -
        ((N + 1 : ℕ) : ℝ) + 1) ^ 2 = (N : ℝ) ^ 2 by simp [Fin.val_last]; ring,
      Finset.sum_congr rfl fun (k : Fin N) _ ↦ show (2 * ((k.castSucc : Fin (N + 1)) : ℝ) -
        ((N + 1 : ℕ) : ℝ) + 1) ^ 2 = (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 -
        2 * (2 * (k : ℝ) - (N : ℝ) + 1) + 1 by simp [Fin.val_castSucc]; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_centered_linear]
    simp [ih]; ring
/-- Squared Euclidean norm of a ULA steering derivative vector. -/
def ulaDerivNormSq (N : ℕ) : ℝ := Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12
theorem ulaDerivNormSq_def (N : ℕ) :
    ulaDerivNormSq N = Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 := by rfl
theorem ulaDerivNormSq_eq_sum (N : ℕ) : ulaDerivNormSq N =
    (Real.pi ^ 2 / 4) * ∑ k : Fin N, ((N : ℝ) - 2 * ((k : ℝ) + 1) + 1) ^ 2 := by
  rw [Finset.sum_congr rfl fun (k : Fin N) _ ↦ show ((N : ℝ) - 2 * ((k : ℝ) + 1) + 1) ^ 2 =
      (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 by ring, sum_centered_sq, ulaDerivNormSq_def]; ring
theorem ulaDerivNormSq_nonneg (N : ℕ) : 0 ≤ ulaDerivNormSq N := by
  rw [ulaDerivNormSq_eq_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
theorem star_steeringDeriv_dotProduct_self (φ : ℝ) (N : ℕ) :
    star (steeringDeriv φ N) ⬝ᵥ steeringDeriv φ N =
      ((Real.pi ^ 2 * (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 12 : ℝ) : ℂ) := by
  have hterm : ∀ k : Fin N, star (steeringDeriv φ N) k * steeringDeriv φ N k =
      ((Real.pi ^ 2 / 4 * (2 * (k : ℝ) - (N : ℝ) + 1) ^ 2 : ℝ) : ℂ) := fun k ↦ by
    simp only [Pi.star_apply, RCLike.star_def, steeringDeriv_apply, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    rw [mul_mul_mul_comm, steeringVector_conj_mul, mul_one, mul_assoc (-Complex.I),
      mul_left_comm _ Complex.I, ← mul_assoc (-Complex.I), neg_mul, Complex.I_mul_I, neg_neg,
      one_mul, ← sq]; push_cast; ring
  rw [dotProduct, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Complex.ofReal_sum,
    ← Finset.mul_sum, sum_centered_sq]; congr 1; ring
theorem star_steeringDeriv_dotProduct_self_eq_sum (φ : ℝ) (N : ℕ) :
    star (steeringDeriv φ N) ⬝ᵥ steeringDeriv φ N =
      (((Real.pi ^ 2 / 4) * ∑ k : Fin N, ((N : ℝ) - 2 * ((k : ℝ) + 1) + 1) ^ 2 : ℝ) : ℂ) := by
  rw [star_steeringDeriv_dotProduct_self, ← ulaDerivNormSq_def, ulaDerivNormSq_eq_sum]
theorem star_steeringDeriv_dotProduct_steeringVector (φ : ℝ) (N : ℕ) :
    star (steeringDeriv φ N) ⬝ᵥ steeringVector φ N = 0 := by
  have hterm : ∀ k : Fin N, star (steeringDeriv φ N) k * steeringVector φ N k =
      (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (((2 * (k : ℝ) - (N : ℝ) + 1 : ℝ) : ℂ)) :=
    fun k ↦ by
      simp only [Pi.star_apply, RCLike.star_def, steeringDeriv_apply, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      rw [mul_assoc _ ((starRingEnd ℂ) _), steeringVector_conj_mul, mul_one]; push_cast; ring
  rw [dotProduct, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_centered_linear, Complex.ofReal_zero, mul_zero]
theorem star_steeringVector_dotProduct_steeringDeriv (φ : ℝ) (N : ℕ) :
    star (steeringVector φ N) ⬝ᵥ steeringDeriv φ N = 0 := by
  have h := congrArg (starRingEnd ℂ) (star_steeringDeriv_dotProduct_steeringVector φ N)
  simp only [map_zero, dotProduct, map_sum, map_mul, Pi.star_apply, RCLike.star_def,
    starRingEnd_self_apply] at h
  simpa only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm] using h

/-! ### UPA Array Response, Kronecker Factorization, and Derivatives -/

/-- UPA array response vector as the Kronecker product of azimuth and elevation ULA vectors. -/
def upaResponse (μ ν : ℝ) (Ny Nz : ℕ) : Fin Ny × Fin Nz → ℂ := fun p ↦
  steeringVector μ Ny p.1 * steeringVector ν Nz p.2
theorem upaResponse_def (μ ν : ℝ) (Ny Nz : ℕ) : upaResponse μ ν Ny Nz =
    fun p ↦ steeringVector μ Ny p.1 * steeringVector ν Nz p.2 := by rfl
@[simp] theorem upaResponse_apply (μ ν : ℝ) (Ny Nz : ℕ) (p : Fin Ny × Fin Nz) :
    upaResponse μ ν Ny Nz p = steeringVector μ Ny p.1 * steeringVector ν Nz p.2 := by rfl
theorem upaResponse_eq_kronecker (μ ν : ℝ) (Ny Nz : ℕ) :
    Matrix.replicateCol (Unit × Unit) (upaResponse μ ν Ny Nz) =
      Matrix.replicateCol Unit (steeringVector μ Ny) ⊗ₖ
        Matrix.replicateCol Unit (steeringVector ν Nz) := by ext ⟨i, j⟩ ⟨u₁, u₂⟩; simp
theorem upaResponse_hadamard (μ₁ ν₁ μ₂ ν₂ : ℝ) (Ny Nz : ℕ) : upaResponse μ₁ ν₁ Ny Nz *
    upaResponse μ₂ ν₂ Ny Nz = upaResponse (μ₁ + μ₂) (ν₁ + ν₂) Ny Nz := by
  ext p; simp only [Pi.mul_apply, upaResponse_apply, steeringVector_add]; ring
theorem star_upaResponse (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaResponse μ ν Ny Nz) = upaResponse (-μ) (-ν) Ny Nz := by
  ext p; simp only [Pi.star_apply, upaResponse_apply, RCLike.star_def, map_mul]
  exact congrArg₂ (· * ·) (congrFun (star_steeringVector μ Ny) p.1)
    (congrFun (star_steeringVector ν Nz) p.2)
theorem norm_upaResponse_apply (μ ν : ℝ) (Ny Nz : ℕ) (p : Fin Ny × Fin Nz) :
    ‖upaResponse μ ν Ny Nz p‖ = 1 := by
  rw [upaResponse_apply, norm_mul, norm_steeringVector_apply, norm_steeringVector_apply, mul_one]
/-- Partial derivative of `upaResponse` with respect to spatial azimuth `μ`. -/
def upaDerivMu (μ ν : ℝ) (Ny Nz : ℕ) : Fin Ny × Fin Nz → ℂ := fun p ↦
  steeringDeriv μ Ny p.1 * steeringVector ν Nz p.2
theorem upaDerivMu_def (μ ν : ℝ) (Ny Nz : ℕ) : upaDerivMu μ ν Ny Nz =
    fun p ↦ steeringDeriv μ Ny p.1 * steeringVector ν Nz p.2 := by rfl
@[simp] theorem upaDerivMu_apply (μ ν : ℝ) (Ny Nz : ℕ) (p : Fin Ny × Fin Nz) :
    upaDerivMu μ ν Ny Nz p = steeringDeriv μ Ny p.1 * steeringVector ν Nz p.2 := by rfl
/-- Partial derivative of `upaResponse` with respect to spatial elevation `ν`. -/
def upaDerivNu (μ ν : ℝ) (Ny Nz : ℕ) : Fin Ny × Fin Nz → ℂ := fun p ↦
  steeringVector μ Ny p.1 * steeringDeriv ν Nz p.2
theorem upaDerivNu_def (μ ν : ℝ) (Ny Nz : ℕ) : upaDerivNu μ ν Ny Nz =
    fun p ↦ steeringVector μ Ny p.1 * steeringDeriv ν Nz p.2 := by rfl
@[simp] theorem upaDerivNu_apply (μ ν : ℝ) (Ny Nz : ℕ) (p : Fin Ny × Fin Nz) :
    upaDerivNu μ ν Ny Nz p = steeringVector μ Ny p.1 * steeringDeriv ν Nz p.2 := by rfl
theorem hasDerivAt_upaResponse_mu (μ ν : ℝ) (Ny Nz : ℕ) (p : Fin Ny × Fin Nz) :
    HasDerivAt (fun ψ ↦ upaResponse ψ ν Ny Nz p) (upaDerivMu μ ν Ny Nz p) μ := by
  simpa using (hasDerivAt_steeringVector Ny p.1 μ).mul_const (steeringVector ν Nz p.2)
theorem hasDerivAt_upaResponse_nu (μ ν : ℝ) (Ny Nz : ℕ) (p : Fin Ny × Fin Nz) :
    HasDerivAt (fun ψ ↦ upaResponse μ ψ Ny Nz p) (upaDerivNu μ ν Ny Nz p) ν := by
  simpa using (hasDerivAt_steeringVector Nz p.2 ν).const_mul (steeringVector μ Ny p.1)
private theorem dotProduct_kron_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u₁ u₂ : ι → ℂ) (v₁ v₂ : κ → ℂ) :
    (fun p : ι × κ ↦ u₁ p.1 * v₁ p.2) ⬝ᵥ (fun p : ι × κ ↦ u₂ p.1 * v₂ p.2) =
      (u₁ ⬝ᵥ u₂) * (v₁ ⬝ᵥ v₂) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
private theorem star_kron_pair {ι κ : Type*} (u : ι → ℂ) (v : κ → ℂ) :
    star (fun p : ι × κ ↦ u p.1 * v p.2) = fun p ↦ star u p.1 * star v p.2 := by ext p; simp
theorem star_upaDerivMu_dotProduct_self (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaDerivMu μ ν Ny Nz) ⬝ᵥ upaDerivMu μ ν Ny Nz =
      (((Nz : ℝ) * ulaDerivNormSq Ny : ℝ) : ℂ) := by
  rw [upaDerivMu_def, star_kron_pair, dotProduct_kron_pair, star_steeringDeriv_dotProduct_self,
    star_steeringVector_dotProduct_self, ulaDerivNormSq_def]; push_cast; ring
theorem star_upaDerivNu_dotProduct_self (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaDerivNu μ ν Ny Nz) ⬝ᵥ upaDerivNu μ ν Ny Nz =
      (((Ny : ℝ) * ulaDerivNormSq Nz : ℝ) : ℂ) := by
  rw [upaDerivNu_def, star_kron_pair, dotProduct_kron_pair, star_steeringVector_dotProduct_self,
    star_steeringDeriv_dotProduct_self, ulaDerivNormSq_def]; push_cast; ring
theorem star_upaDerivMu_dotProduct_upaDerivNu (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaDerivMu μ ν Ny Nz) ⬝ᵥ upaDerivNu μ ν Ny Nz = 0 := by
  rw [upaDerivMu_def, upaDerivNu_def, star_kron_pair, dotProduct_kron_pair,
    star_steeringDeriv_dotProduct_steeringVector, zero_mul]
theorem star_upaDerivMu_dotProduct_upaResponse (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaDerivMu μ ν Ny Nz) ⬝ᵥ upaResponse μ ν Ny Nz = 0 := by
  rw [upaDerivMu_def, upaResponse_def, star_kron_pair, dotProduct_kron_pair,
    star_steeringDeriv_dotProduct_steeringVector, zero_mul]
theorem star_upaResponse_dotProduct_upaDerivMu (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaResponse μ ν Ny Nz) ⬝ᵥ upaDerivMu μ ν Ny Nz = 0 := by
  rw [upaResponse_def, upaDerivMu_def, star_kron_pair, dotProduct_kron_pair,
    star_steeringVector_dotProduct_steeringDeriv, zero_mul]
theorem star_upaResponse_dotProduct_upaDerivNu (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaResponse μ ν Ny Nz) ⬝ᵥ upaDerivNu μ ν Ny Nz = 0 := by
  rw [upaResponse_def, upaDerivNu_def, star_kron_pair, dotProduct_kron_pair,
    star_steeringVector_dotProduct_steeringDeriv, mul_zero]
theorem star_upaDerivNu_dotProduct_upaResponse (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaDerivNu μ ν Ny Nz) ⬝ᵥ upaResponse μ ν Ny Nz = 0 := by
  rw [upaDerivNu_def, upaResponse_def, star_kron_pair, dotProduct_kron_pair,
    star_steeringDeriv_dotProduct_steeringVector, mul_zero]
theorem star_upaResponse_dotProduct_self (μ ν : ℝ) (Ny Nz : ℕ) :
    star (upaResponse μ ν Ny Nz) ⬝ᵥ upaResponse μ ν Ny Nz = ((Ny * Nz : ℕ) : ℂ) := by
  rw [upaResponse_def, star_kron_pair, dotProduct_kron_pair, star_steeringVector_dotProduct_self,
    star_steeringVector_dotProduct_self]; push_cast; rfl

/-! ### Outer-Product Array Matrix and Repaired Matrix Product Identities -/
/-- Rank-1 symmetric outer-product array matrix `a(μ, ν) a(μ, ν)ᵀ`. -/
def upaGramMatrix (μ ν : ℝ) (Ny Nz : ℕ) : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ :=
  Matrix.vecMulVec (upaResponse μ ν Ny Nz) (upaResponse μ ν Ny Nz)
theorem upaGramMatrix_def (μ ν : ℝ) (Ny Nz : ℕ) : upaGramMatrix μ ν Ny Nz =
    Matrix.vecMulVec (upaResponse μ ν Ny Nz) (upaResponse μ ν Ny Nz) := by rfl
@[simp] theorem upaGramMatrix_apply (μ ν : ℝ) (Ny Nz : ℕ) (p q : Fin Ny × Fin Nz) :
    upaGramMatrix μ ν Ny Nz p q = upaResponse μ ν Ny Nz p * upaResponse μ ν Ny Nz q := by rfl
/-- Azimuth partial derivative of `upaGramMatrix`: `ȧ_μ aᵀ + a ȧ_μᵀ`. -/
def upaGramDerivMu (μ ν : ℝ) (Ny Nz : ℕ) : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ :=
  Matrix.vecMulVec (upaDerivMu μ ν Ny Nz) (upaResponse μ ν Ny Nz) +
    Matrix.vecMulVec (upaResponse μ ν Ny Nz) (upaDerivMu μ ν Ny Nz)
theorem upaGramDerivMu_def (μ ν : ℝ) (Ny Nz : ℕ) : upaGramDerivMu μ ν Ny Nz =
    Matrix.vecMulVec (upaDerivMu μ ν Ny Nz) (upaResponse μ ν Ny Nz) +
      Matrix.vecMulVec (upaResponse μ ν Ny Nz) (upaDerivMu μ ν Ny Nz) := by rfl
@[simp] theorem upaGramDerivMu_apply (μ ν : ℝ) (Ny Nz : ℕ) (p q : Fin Ny × Fin Nz) :
    upaGramDerivMu μ ν Ny Nz p q = upaDerivMu μ ν Ny Nz p * upaResponse μ ν Ny Nz q +
      upaResponse μ ν Ny Nz p * upaDerivMu μ ν Ny Nz q := by rfl
/-- Elevation partial derivative of `upaGramMatrix`: `ȧ_ν aᵀ + a ȧ_νᵀ`. -/
def upaGramDerivNu (μ ν : ℝ) (Ny Nz : ℕ) : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ :=
  Matrix.vecMulVec (upaDerivNu μ ν Ny Nz) (upaResponse μ ν Ny Nz) +
    Matrix.vecMulVec (upaResponse μ ν Ny Nz) (upaDerivNu μ ν Ny Nz)
theorem upaGramDerivNu_def (μ ν : ℝ) (Ny Nz : ℕ) : upaGramDerivNu μ ν Ny Nz =
    Matrix.vecMulVec (upaDerivNu μ ν Ny Nz) (upaResponse μ ν Ny Nz) +
      Matrix.vecMulVec (upaResponse μ ν Ny Nz) (upaDerivNu μ ν Ny Nz) := by rfl
@[simp] theorem upaGramDerivNu_apply (μ ν : ℝ) (Ny Nz : ℕ) (p q : Fin Ny × Fin Nz) :
    upaGramDerivNu μ ν Ny Nz p q = upaDerivNu μ ν Ny Nz p * upaResponse μ ν Ny Nz q +
      upaResponse μ ν Ny Nz p * upaDerivNu μ ν Ny Nz q := by rfl
theorem hasDerivAt_upaGramMatrix_apply_mu (μ ν : ℝ) (Ny Nz : ℕ) (p q : Fin Ny × Fin Nz) :
    HasDerivAt (fun ψ ↦ upaGramMatrix ψ ν Ny Nz p q) (upaGramDerivMu μ ν Ny Nz p q) μ :=
  hasDerivAt_cexp_aff ((2 * (p.1 : ℝ) - (Ny : ℝ) + 1) * Real.pi / 2 +
      (2 * (q.1 : ℝ) - (Ny : ℝ) + 1) * Real.pi / 2)
    (((2 * (p.2 : ℝ) - (Nz : ℝ) + 1) + (2 * (q.2 : ℝ) - (Nz : ℝ) + 1)) * Real.pi * ν / 2) μ
    (fun ψ ↦ by
      simp only [upaGramMatrix_apply, upaResponse_apply, steeringVector_apply, ← Complex.exp_add]
      congr 1; push_cast; ring)
    (by simp only [upaGramMatrix_apply, upaGramDerivMu_apply, upaDerivMu_apply, upaResponse_apply,
      steeringDeriv_apply]; push_cast; ring)
theorem hasDerivAt_upaGramMatrix_apply_nu (μ ν : ℝ) (Ny Nz : ℕ) (p q : Fin Ny × Fin Nz) :
    HasDerivAt (fun ψ ↦ upaGramMatrix μ ψ Ny Nz p q) (upaGramDerivNu μ ν Ny Nz p q) ν :=
  hasDerivAt_cexp_aff ((2 * (p.2 : ℝ) - (Nz : ℝ) + 1) * Real.pi / 2 +
      (2 * (q.2 : ℝ) - (Nz : ℝ) + 1) * Real.pi / 2)
    (((2 * (p.1 : ℝ) - (Ny : ℝ) + 1) + (2 * (q.1 : ℝ) - (Ny : ℝ) + 1)) * Real.pi * μ / 2) ν
    (fun ψ ↦ by
      simp only [upaGramMatrix_apply, upaResponse_apply, steeringVector_apply, ← Complex.exp_add]
      congr 1; push_cast; ring)
    (by simp only [upaGramMatrix_apply, upaGramDerivNu_apply, upaDerivNu_apply, upaResponse_apply,
      steeringDeriv_apply]; push_cast; ring)
open scoped Matrix.Norms.Frobenius in
theorem hasDerivAt_upaGramMatrix_mu (μ ν : ℝ) (Ny Nz : ℕ) :
    HasDerivAt (fun ψ ↦ upaGramMatrix ψ ν Ny Nz) (upaGramDerivMu μ ν Ny Nz) μ :=
  (LinearMap.toContinuousLinearMap (LinearMap.id :
    _ →ₗ[ℝ] Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ)).hasFDerivAt.comp_hasDerivAt μ
    (hasDerivAt_pi.2 fun p ↦ hasDerivAt_pi.2 fun q ↦
      hasDerivAt_upaGramMatrix_apply_mu μ ν Ny Nz p q)
open scoped Matrix.Norms.Frobenius in
theorem hasDerivAt_upaGramMatrix_nu (μ ν : ℝ) (Ny Nz : ℕ) :
    HasDerivAt (fun ψ ↦ upaGramMatrix μ ψ Ny Nz) (upaGramDerivNu μ ν Ny Nz) ν :=
  (LinearMap.toContinuousLinearMap (LinearMap.id :
    _ →ₗ[ℝ] Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ)).hasFDerivAt.comp_hasDerivAt ν
    (hasDerivAt_pi.2 fun p ↦ hasDerivAt_pi.2 fun q ↦
      hasDerivAt_upaGramMatrix_apply_nu μ ν Ny Nz p q)
private theorem conjTranspose_vecMulVec_eq {m n : Type*} (u : m → ℂ) (v : n → ℂ) :
    (Matrix.vecMulVec u v)ᴴ = Matrix.vecMulVec (star v) (star u) := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
private theorem conjTranspose_add_vecMulVec_mul {m n p : Type*} [Fintype n]
    (a₁ a₂ c₁ c₂ : n → ℂ) (b₁ b₂ : m → ℂ) (d₁ d₂ : p → ℂ) :
    (Matrix.vecMulVec a₁ b₁ + Matrix.vecMulVec a₂ b₂)ᴴ *
        (Matrix.vecMulVec c₁ d₁ + Matrix.vecMulVec c₂ d₂) =
      (star a₁ ⬝ᵥ c₁) • Matrix.vecMulVec (star b₁) d₁ +
        (star a₁ ⬝ᵥ c₂) • Matrix.vecMulVec (star b₁) d₂ +
        (star a₂ ⬝ᵥ c₁) • Matrix.vecMulVec (star b₂) d₁ +
        (star a₂ ⬝ᵥ c₂) • Matrix.vecMulVec (star b₂) d₂ := by
  simp only [Matrix.conjTranspose_add, conjTranspose_vecMulVec_eq, Matrix.add_mul,
    Matrix.mul_add, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul, add_assoc]; abel
private theorem conjTranspose_add_vecMulVec_self {m n : Type*} [Fintype n] {a b : n → ℂ}
    {c : m → ℂ} (h : star a ⬝ᵥ b = 0) : (Matrix.vecMulVec a b + Matrix.vecMulVec b a)ᴴ *
      Matrix.vecMulVec b c = (star b ⬝ᵥ b) • Matrix.vecMulVec (star a) c := by
  ext i j; simp [Matrix.add_mul, Matrix.vecMulVec_mul_vecMulVec, h, Matrix.vecMulVec_apply]
/-- Repaired azimuth Gram-derivative product: `Ȧ_μᴴ Ȧ_μ = c_y a* aᵀ + N_BS ȧ_μ* ȧ_μᵀ`. -/
theorem conjTranspose_upaGramDerivMu_mul_self (μ ν : ℝ) (Ny Nz : ℕ) :
    (upaGramDerivMu μ ν Ny Nz)ᴴ * upaGramDerivMu μ ν Ny Nz =
      (((Nz : ℝ) * ulaDerivNormSq Ny : ℝ) : ℂ) •
          Matrix.vecMulVec (star (upaResponse μ ν Ny Nz)) (upaResponse μ ν Ny Nz) +
        ((Ny * Nz : ℕ) : ℂ) •
          Matrix.vecMulVec (star (upaDerivMu μ ν Ny Nz)) (upaDerivMu μ ν Ny Nz) := by
  rw [upaGramDerivMu_def, conjTranspose_add_vecMulVec_mul, star_upaDerivMu_dotProduct_self,
    star_upaDerivMu_dotProduct_upaResponse, star_upaResponse_dotProduct_upaDerivMu,
    star_upaResponse_dotProduct_self]; simp
/-- Repaired elevation Gram-derivative product: `Ȧ_νᴴ Ȧ_ν = c_z a* aᵀ + N_BS ȧ_ν* ȧ_νᵀ`. -/
theorem conjTranspose_upaGramDerivNu_mul_self (μ ν : ℝ) (Ny Nz : ℕ) :
    (upaGramDerivNu μ ν Ny Nz)ᴴ * upaGramDerivNu μ ν Ny Nz =
      (((Ny : ℝ) * ulaDerivNormSq Nz : ℝ) : ℂ) •
          Matrix.vecMulVec (star (upaResponse μ ν Ny Nz)) (upaResponse μ ν Ny Nz) +
        ((Ny * Nz : ℕ) : ℂ) •
          Matrix.vecMulVec (star (upaDerivNu μ ν Ny Nz)) (upaDerivNu μ ν Ny Nz) := by
  rw [upaGramDerivNu_def, conjTranspose_add_vecMulVec_mul, star_upaDerivNu_dotProduct_self,
    star_upaDerivNu_dotProduct_upaResponse, star_upaResponse_dotProduct_upaDerivNu,
    star_upaResponse_dotProduct_self]; simp
theorem conjTranspose_upaGramDerivMu_mul_upaGramDerivNu (μ ν : ℝ) (Ny Nz : ℕ) :
    (upaGramDerivMu μ ν Ny Nz)ᴴ * upaGramDerivNu μ ν Ny Nz = ((Ny * Nz : ℕ) : ℂ) •
      Matrix.vecMulVec (star (upaDerivMu μ ν Ny Nz)) (upaDerivNu μ ν Ny Nz) := by
  rw [upaGramDerivMu_def, upaGramDerivNu_def, conjTranspose_add_vecMulVec_mul,
    star_upaDerivMu_dotProduct_upaDerivNu, star_upaDerivMu_dotProduct_upaResponse,
    star_upaResponse_dotProduct_upaDerivNu, star_upaResponse_dotProduct_self]; simp
theorem conjTranspose_upaGramDerivMu_mul_upaGramMatrix (μ ν : ℝ) (Ny Nz : ℕ) :
    (upaGramDerivMu μ ν Ny Nz)ᴴ * upaGramMatrix μ ν Ny Nz = ((Ny * Nz : ℕ) : ℂ) •
      Matrix.vecMulVec (star (upaDerivMu μ ν Ny Nz)) (upaResponse μ ν Ny Nz) := by
  rw [upaGramDerivMu_def, upaGramMatrix_def,
    conjTranspose_add_vecMulVec_self (star_upaDerivMu_dotProduct_upaResponse μ ν Ny Nz),
    star_upaResponse_dotProduct_self]
theorem conjTranspose_upaGramDerivNu_mul_upaGramMatrix (μ ν : ℝ) (Ny Nz : ℕ) :
    (upaGramDerivNu μ ν Ny Nz)ᴴ * upaGramMatrix μ ν Ny Nz = ((Ny * Nz : ℕ) : ℂ) •
      Matrix.vecMulVec (star (upaDerivNu μ ν Ny Nz)) (upaResponse μ ν Ny Nz) := by
  rw [upaGramDerivNu_def, upaGramMatrix_def,
    conjTranspose_add_vecMulVec_self (star_upaDerivNu_dotProduct_upaResponse μ ν Ny Nz),
    star_upaResponse_dotProduct_self]
theorem conjTranspose_upaGramMatrix_mul_self (μ ν : ℝ) (Ny Nz : ℕ) :
    (upaGramMatrix μ ν Ny Nz)ᴴ * upaGramMatrix μ ν Ny Nz = ((Ny * Nz : ℕ) : ℂ) •
      Matrix.vecMulVec (star (upaResponse μ ν Ny Nz)) (upaResponse μ ν Ny Nz) := by
  rw [upaGramMatrix_def, conjTranspose_vecMulVec_eq, Matrix.vecMulVec_mul_vecMulVec,
    star_upaResponse_dotProduct_self, Matrix.vecMulVec_smul]

/-! ### Physical Channels, Stage-I Coherence, and MUSIC Identifiability -/
/-- Spatial azimuth angle from spacing `d`, wavelength `λ`, azimuth `φ`, and elevation `ϕ`. -/
def spatialAzimuth (d lam φ ϕ : ℝ) : ℝ := (2 * d / lam) * Real.cos ϕ * Real.sin φ
theorem spatialAzimuth_def (d lam φ ϕ : ℝ) :
    spatialAzimuth d lam φ ϕ = (2 * d / lam) * Real.cos ϕ * Real.sin φ := by rfl
/-- Spatial elevation angle from spacing `d`, wavelength `λ`, and elevation `ϕ`. -/
def spatialElevation (d lam ϕ : ℝ) : ℝ := (2 * d / lam) * Real.sin ϕ
theorem spatialElevation_def (d lam ϕ : ℝ) :
    spatialElevation d lam ϕ = (2 * d / lam) * Real.sin ϕ := by rfl
theorem abs_spatialAzimuth_le {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) (φ ϕ : ℝ) :
    |spatialAzimuth d lam φ ϕ| ≤ 2 * d / lam := by
  rw [spatialAzimuth_def, abs_mul, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  exact mul_le_of_le_one_right (by positivity) ((mul_le_mul (Real.abs_cos_le_one ϕ)
    (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
theorem abs_spatialElevation_le {d lam : ℝ} (hd : 0 ≤ d) (hlam : 0 < lam) (ϕ : ℝ) :
    |spatialElevation d lam ϕ| ≤ 2 * d / lam := by
  rw [spatialElevation_def, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one ϕ)
/-- Complex path gain for the BS–target–BS link. -/
def betaBTB (lam κ dB2T : ℝ) : ℂ :=
  ((Real.sqrt (lam ^ 2 * κ / (64 * Real.pi ^ 3 * dB2T ^ 4)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((4 * Real.pi / lam * dB2T : ℝ) : ℂ)))
theorem betaBTB_def (lam κ dB2T : ℝ) : betaBTB lam κ dB2T =
    ((Real.sqrt (lam ^ 2 * κ / (64 * Real.pi ^ 3 * dB2T ^ 4)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (((4 * Real.pi / lam * dB2T : ℝ) : ℂ))) := by rfl
/-- Complex path gain for the BS–IRS link. -/
def betaB2I (lam dB2I : ℝ) : ℂ :=
  ((Real.sqrt (lam ^ 2 / (16 * Real.pi ^ 2 * dB2I ^ 2)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((2 * Real.pi / lam * dB2I : ℝ) : ℂ)))
theorem betaB2I_def (lam dB2I : ℝ) : betaB2I lam dB2I =
    ((Real.sqrt (lam ^ 2 / (16 * Real.pi ^ 2 * dB2I ^ 2)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (((2 * Real.pi / lam * dB2I : ℝ) : ℂ))) := by rfl
/-- Complex path gain for the IRS–target–IRS link. -/
def betaITI (lam κ dI2T : ℝ) : ℂ :=
  ((Real.sqrt (lam ^ 2 * κ / (64 * Real.pi ^ 3 * dI2T ^ 4)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((4 * Real.pi / lam * dI2T : ℝ) : ℂ)))
theorem betaITI_def (lam κ dI2T : ℝ) : betaITI lam κ dI2T =
    ((Real.sqrt (lam ^ 2 * κ / (64 * Real.pi ^ 3 * dI2T ^ 4)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (((4 * Real.pi / lam * dI2T : ℝ) : ℂ))) := by rfl
/-- Complex path gain for the BS–target–IRS link. -/
def betaBTI (lam κ dB2T dI2T : ℝ) : ℂ :=
  ((Real.sqrt (lam ^ 2 * κ / (64 * Real.pi ^ 3 * dB2T ^ 2 * dI2T ^ 2)) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((2 * Real.pi / lam * (dB2T + dI2T) : ℝ) : ℂ)))
theorem betaBTI_def (lam κ dB2T dI2T : ℝ) : betaBTI lam κ dB2T dI2T =
    ((Real.sqrt (lam ^ 2 * κ / (64 * Real.pi ^ 3 * dB2T ^ 2 * dI2T ^ 2)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (((2 * Real.pi / lam * (dB2T + dI2T) : ℝ) : ℂ))) := by rfl
private theorem norm_sqrt_mul_exp_neg_I_sq {a : ℝ} (θ : ℝ) (ha : 0 ≤ a) :
    ‖((Real.sqrt a : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 = a := by
  rw [norm_mul, Complex.norm_exp]; simp [Complex.mul_re, Real.sq_sqrt ha]
theorem norm_betaBTB_sq {lam κ dB2T : ℝ} (hκ : 0 ≤ κ) : ‖betaBTB lam κ dB2T‖ ^ 2 =
    lam ^ 2 * κ / (64 * Real.pi ^ 3 * dB2T ^ 4) := norm_sqrt_mul_exp_neg_I_sq _ (by positivity)
theorem norm_betaB2I_sq (lam dB2I : ℝ) : ‖betaB2I lam dB2I‖ ^ 2 = lam ^ 2 /
    (16 * Real.pi ^ 2 * dB2I ^ 2) := norm_sqrt_mul_exp_neg_I_sq _ (by positivity)
theorem norm_betaITI_sq {lam κ dI2T : ℝ} (hκ : 0 ≤ κ) : ‖betaITI lam κ dI2T‖ ^ 2 =
    lam ^ 2 * κ / (64 * Real.pi ^ 3 * dI2T ^ 4) := norm_sqrt_mul_exp_neg_I_sq _ (by positivity)
theorem norm_betaBTI_sq {lam κ dB2T dI2T : ℝ} (hκ : 0 ≤ κ) :
    ‖betaBTI lam κ dB2T dI2T‖ ^ 2 = lam ^ 2 * κ / (64 * Real.pi ^ 3 * dB2T ^ 2 * dI2T ^ 2) :=
  norm_sqrt_mul_exp_neg_I_sq _ (by positivity)
theorem betaB2I_ne_zero {lam dB2I : ℝ} (hlam : 0 < lam) (hd : 0 < dB2I) :
    betaB2I lam dB2I ≠ 0 := fun h ↦
  ne_of_gt (by positivity : 0 < lam ^ 2 / (16 * Real.pi ^ 2 * dB2I ^ 2))
    (by simpa [h] using (norm_betaB2I_sq lam dB2I).symm)
theorem betaITI_ne_zero {lam κ dI2T : ℝ} (hlam : 0 < lam) (hκ : 0 < κ) (hd : 0 < dI2T) :
    betaITI lam κ dI2T ≠ 0 := fun h ↦
  ne_of_gt (by positivity : 0 < lam ^ 2 * κ / (64 * Real.pi ^ 3 * dI2T ^ 4))
    (by simpa [h] using (norm_betaITI_sq (lam := lam) (dI2T := dI2T) hκ.le).symm)
/-- BS–target–BS LoS channel matrix. -/
def channelBTB (βBTB : ℂ) (μB2T νB2T : ℝ) (NBSy NBSz : ℕ) :
    Matrix (Fin NBSy × Fin NBSz) (Fin NBSy × Fin NBSz) ℂ :=
  βBTB • Matrix.vecMulVec (upaResponse μB2T νB2T NBSy NBSz) (upaResponse μB2T νB2T NBSy NBSz)
theorem channelBTB_def (βBTB : ℂ) (μB2T νB2T : ℝ) (NBSy NBSz : ℕ) :
    channelBTB βBTB μB2T νB2T NBSy NBSz = βBTB • Matrix.vecMulVec
      (upaResponse μB2T νB2T NBSy NBSz) (upaResponse μB2T νB2T NBSy NBSz) := by rfl
@[simp] theorem channelBTB_apply (βBTB : ℂ) (μB2T νB2T : ℝ) (NBSy NBSz : ℕ)
    (p q : Fin NBSy × Fin NBSz) : channelBTB βBTB μB2T νB2T NBSy NBSz p q =
    βBTB * (upaResponse μB2T νB2T NBSy NBSz p * upaResponse μB2T νB2T NBSy NBSz q) := by rfl
/-- BS–IRS LoS channel matrix. -/
def channelB2I (βB2I : ℂ) (μA νA μD νD : ℝ) (Nry Nrz NBSy NBSz : ℕ) :
    Matrix (Fin Nry × Fin Nrz) (Fin NBSy × Fin NBSz) ℂ :=
  βB2I • Matrix.vecMulVec (upaResponse μA νA Nry Nrz) (upaResponse μD νD NBSy NBSz)
theorem channelB2I_def (βB2I : ℂ) (μA νA μD νD : ℝ) (Nry Nrz NBSy NBSz : ℕ) :
    channelB2I βB2I μA νA μD νD Nry Nrz NBSy NBSz =
      βB2I • Matrix.vecMulVec (upaResponse μA νA Nry Nrz) (upaResponse μD νD NBSy NBSz) := by rfl
@[simp] theorem channelB2I_apply (βB2I : ℂ) (μA νA μD νD : ℝ) (Nry Nrz NBSy NBSz : ℕ)
    (r : Fin Nry × Fin Nrz) (c : Fin NBSy × Fin NBSz) :
    channelB2I βB2I μA νA μD νD Nry Nrz NBSy NBSz r c =
      βB2I * (upaResponse μA νA Nry Nrz r * upaResponse μD νD NBSy NBSz c) := by rfl
/-- IRS–target–IRS channel matrix. -/
def channelITI (βITI : ℂ) (μI2T νI2T : ℝ) (Nry Nrz : ℕ) :
    Matrix (Fin Nry × Fin Nrz) (Fin Nry × Fin Nrz) ℂ :=
  βITI • Matrix.vecMulVec (upaResponse μI2T νI2T Nry Nrz) (upaResponse μI2T νI2T Nry Nrz)
theorem channelITI_def (βITI : ℂ) (μI2T νI2T : ℝ) (Nry Nrz : ℕ) :
    channelITI βITI μI2T νI2T Nry Nrz = βITI •
      Matrix.vecMulVec (upaResponse μI2T νI2T Nry Nrz) (upaResponse μI2T νI2T Nry Nrz) := by rfl
@[simp] theorem channelITI_apply (βITI : ℂ) (μI2T νI2T : ℝ) (Nry Nrz : ℕ)
    (r c : Fin Nry × Fin Nrz) : channelITI βITI μI2T νI2T Nry Nrz r c =
    βITI * (upaResponse μI2T νI2T Nry Nrz r * upaResponse μI2T νI2T Nry Nrz c) := by rfl
/-- BS–target–IRS channel matrix. -/
def channelBTI (βBTI : ℂ) (μI2T νI2T μB2T νB2T : ℝ) (Nry Nrz NBSy NBSz : ℕ) :
    Matrix (Fin Nry × Fin Nrz) (Fin NBSy × Fin NBSz) ℂ :=
  βBTI • Matrix.vecMulVec (upaResponse μI2T νI2T Nry Nrz) (upaResponse μB2T νB2T NBSy NBSz)
theorem channelBTI_def (βBTI : ℂ) (μI2T νI2T μB2T νB2T : ℝ) (Nry Nrz NBSy NBSz : ℕ) :
    channelBTI βBTI μI2T νI2T μB2T νB2T Nry Nrz NBSy NBSz = βBTI • Matrix.vecMulVec
      (upaResponse μI2T νI2T Nry Nrz) (upaResponse μB2T νB2T NBSy NBSz) := by rfl
@[simp] theorem channelBTI_apply (βBTI : ℂ) (μI2T νI2T μB2T νB2T : ℝ) (Nry Nrz NBSy NBSz : ℕ)
    (r : Fin Nry × Fin Nrz) (c : Fin NBSy × Fin NBSz) :
    channelBTI βBTI μI2T νI2T μB2T νB2T Nry Nrz NBSy NBSz r c =
      βBTI * (upaResponse μI2T νI2T Nry Nrz r * upaResponse μB2T νB2T NBSy NBSz c) := by rfl
/-- Sample coherence matrix `(T : ℂ)⁻¹ • (W * Wᴴ)`. -/
def sampleCoherence {n : Type*} {T : ℕ} (W : Matrix n (Fin T) ℂ) : Matrix n n ℂ :=
  ((T : ℂ)⁻¹) • (W * Wᴴ)
theorem sampleCoherence_def {n : Type*} {T : ℕ} (W : Matrix n (Fin T) ℂ) :
    sampleCoherence W = ((T : ℂ)⁻¹) • (W * Wᴴ) := by rfl
@[simp] theorem sampleCoherence_apply {n : Type*} {T : ℕ} (W : Matrix n (Fin T) ℂ) (i j : n) :
    sampleCoherence W i j = ((T : ℂ)⁻¹) * ∑ t : Fin T, W i t * star (W j t) := by
  simp [sampleCoherence_def, Matrix.mul_apply]
theorem posSemidef_sampleCoherence {n : Type*} [Finite n] {T : ℕ} (W : Matrix n (Fin T) ℂ) :
    (sampleCoherence W).PosSemidef := by
  simpa only [sampleCoherence_def, Complex.ofReal_inv, Complex.ofReal_natCast] using
    (Matrix.posSemidef_self_mul_conjTranspose W).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg T)))
theorem sampleCoherence_eq_sum {n : Type*} {T : ℕ} (W : Matrix n (Fin T) ℂ) :
    sampleCoherence W = ((T : ℂ)⁻¹) •
      ∑ t : Fin T, Matrix.vecMulVec (W.col t) (star (W.col t)) := by
  rw [sampleCoherence_def]; congr 1; ext i j
  simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.col_apply]
/-- Stage-I BS received echo matrix `β_BTB • A(μ, ν) * W + N`. -/
def stageISignalMatrix (βBTB : ℂ) (μ ν : ℝ) (NBSy NBSz T₁ : ℕ)
    (W N : Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ) :
    Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ := βBTB • upaGramMatrix μ ν NBSy NBSz * W + N
theorem stageISignalMatrix_def (βBTB : ℂ) (μ ν : ℝ) (NBSy NBSz T₁ : ℕ) (W N :
    Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ) : stageISignalMatrix βBTB μ ν NBSy NBSz T₁ W N =
      βBTB • upaGramMatrix μ ν NBSy NBSz * W + N := by rfl
theorem stageISignalMatrix_eq_channelBTB_mul_add (βBTB : ℂ) (μ ν : ℝ) (NBSy NBSz T₁ : ℕ)
    (W N : Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ) : stageISignalMatrix βBTB μ ν NBSy NBSz
      T₁ W N = channelBTB βBTB μ ν NBSy NBSz * W + N := by rfl
theorem stageISignalMatrix_col (βBTB : ℂ) (μ ν : ℝ) (NBSy NBSz T₁ : ℕ)
    (W N : Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ) (i : Fin T₁) :
    (stageISignalMatrix βBTB μ ν NBSy NBSz T₁ W N).col i =
      channelBTB βBTB μ ν NBSy NBSz *ᵥ W.col i + N.col i := by
  ext p; simp [stageISignalMatrix_eq_channelBTB_mul_add, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]
/-- Denominator `aᴴ U_n U_nᴴ a` of the MUSIC spectrum. -/
def musicDenominator {n κ : Type*} [Fintype n] [Fintype κ]
    (Un : Matrix n κ ℂ) (v : n → ℂ) : ℝ := Complex.re (star v ⬝ᵥ (Un * Unᴴ) *ᵥ v)
theorem musicDenominator_def {n κ : Type*} [Fintype n] [Fintype κ] (Un : Matrix n κ ℂ)
    (v : n → ℂ) : musicDenominator Un v = Complex.re (star v ⬝ᵥ (Un * Unᴴ) *ᵥ v) := by rfl
theorem musicDenominator_eq_norm_sq {n κ : Type*} [Fintype n] [Fintype κ]
    (Un : Matrix n κ ℂ) (v : n → ℂ) :
    musicDenominator Un v = ‖WithLp.toLp 2 (Unᴴ *ᵥ v)‖ ^ 2 := by
  rw [musicDenominator_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.conjTranspose_conjTranspose Un, ← Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]
theorem musicDenominator_nonneg {n κ : Type*} [Fintype n] [Fintype κ] (Un : Matrix n κ ℂ)
    (v : n → ℂ) : 0 ≤ musicDenominator Un v := musicDenominator_eq_norm_sq Un v ▸ sq_nonneg _
theorem musicDenominator_eq_zero_iff {n κ : Type*} [Fintype n] [Fintype κ]
    (Un : Matrix n κ ℂ) (v : n → ℂ) : musicDenominator Un v = 0 ↔ Unᴴ *ᵥ v = 0 := by
  rw [musicDenominator_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]; simp [WithLp.ext_iff]
/-- Noiseless MUSIC identifiability: any direction in `ker(U_nᴴ)` minimizes `musicDenominator`. -/
theorem musicDenominator_min_of_nullspace {Ny Nz : ℕ} {κ : Type*} [Fintype κ]
    (Un : Matrix (Fin Ny × Fin Nz) κ ℂ) {μ₀ ν₀ : ℝ}
    (hnull : Unᴴ *ᵥ upaResponse μ₀ ν₀ Ny Nz = 0) :
    musicDenominator Un (upaResponse μ₀ ν₀ Ny Nz) = 0 ∧ ∀ μ ν : ℝ,
      musicDenominator Un (upaResponse μ₀ ν₀ Ny Nz) ≤
        musicDenominator Un (upaResponse μ ν Ny Nz) :=
  have hz := (musicDenominator_eq_zero_iff Un _).2 hnull
  ⟨hz, fun _ _ ↦ hz ▸ musicDenominator_nonneg Un _⟩
/-- Exact rank-1 formula for the noiseless Stage-I signal covariance matrix. -/
theorem sampleCoherence_noiseless_stageI (βBTB : ℂ) (μ ν : ℝ) (NBSy NBSz T₁ : ℕ)
    (W : Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ) :
    sampleCoherence (stageISignalMatrix βBTB μ ν NBSy NBSz T₁ W 0) =
      (((‖βBTB‖ ^ 2 : ℝ) : ℂ) * (upaResponse μ ν NBSy NBSz ⬝ᵥ
          (sampleCoherence W *ᵥ star (upaResponse μ ν NBSy NBSz)))) •
        Matrix.vecMulVec (upaResponse μ ν NBSy NBSz) (star (upaResponse μ ν NBSy NBSz)) := by
  let a := upaResponse μ ν NBSy NBSz
  have hdot : (a ᵥ* W) ⬝ᵥ star (a ᵥ* W) = a ⬝ᵥ ((W * Wᴴ) *ᵥ star a) := by
    rw [Matrix.star_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec]
  rw [sampleCoherence_def, stageISignalMatrix_def, add_zero, upaGramMatrix_def, Matrix.smul_mul,
    Matrix.vecMulVec_mul, Matrix.conjTranspose_smul, conjTranspose_vecMulVec_eq,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
    smul_smul, smul_smul, smul_smul, mul_assoc ((T₁ : ℂ)⁻¹) βBTB (star βBTB),
    show βBTB * star βBTB = ((‖βBTB‖ ^ 2 : ℝ) : ℂ) by
      rw [RCLike.star_def, Complex.mul_conj']; push_cast; rfl, hdot]
  congr 1; simp only [sampleCoherence_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
/-- Noise-subspace orthogonality forces `U_nᴴ a(μ₀, ν₀) = 0` in the noiseless Stage-I model. -/
theorem nullspace_of_noiseless_stageI_orth {NBSy NBSz T₁ : ℕ} {κ : Type*}
    {βBTB : ℂ} {μ₀ ν₀ : ℝ} {W : Matrix (Fin NBSy × Fin NBSz) (Fin T₁) ℂ}
    {Un : Matrix (Fin NBSy × Fin NBSz) κ ℂ} (hβ : βBTB ≠ 0)
    (hpow : upaResponse μ₀ ν₀ NBSy NBSz ⬝ᵥ
      (sampleCoherence W *ᵥ star (upaResponse μ₀ ν₀ NBSy NBSz)) ≠ 0)
    (horth : Unᴴ * sampleCoherence (stageISignalMatrix βBTB μ₀ ν₀ NBSy NBSz T₁ W 0) * Un = 0) :
    Unᴴ *ᵥ upaResponse μ₀ ν₀ NBSy NBSz = 0 := by
  rw [sampleCoherence_noiseless_stageI, Matrix.mul_smul, Matrix.smul_mul] at horth
  have houter := (smul_eq_zero.mp horth).resolve_left <| mul_ne_zero (by simpa using hβ) hpow
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.conjTranspose_conjTranspose Un,
    ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose] at houter
  ext i; have hdiag := congrFun (congrFun houter i) i
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj',
    Matrix.zero_apply] at hdiag
  exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp hdiag))

/-! ### Stage-II Signal Reduction, Beam Gain, Problem (29), and Filtered Gaussian Law -/
/-- Effective IRS gain factor `b_rᵀ(μ_A, ν_A) diag(w_IRS) b_r(μ_D, ν_D)`. -/
def irsGainFactor (μA νA μD νD : ℝ) (Ny Nz : ℕ) (wIRS : Fin Ny × Fin Nz → ℂ) : ℂ :=
  (upaResponse μA νA Ny Nz * upaResponse μD νD Ny Nz) ⬝ᵥ wIRS
theorem irsGainFactor_def (μA νA μD νD : ℝ) (Ny Nz : ℕ) (wIRS : Fin Ny × Fin Nz → ℂ) :
    irsGainFactor μA νA μD νD Ny Nz wIRS =
      (upaResponse μA νA Ny Nz * upaResponse μD νD Ny Nz) ⬝ᵥ wIRS := by rfl
theorem irsGainFactor_eq_quadratic (μA νA μD νD : ℝ) (Ny Nz : ℕ)
    (wIRS : Fin Ny × Fin Nz → ℂ) : upaResponse μA νA Ny Nz ⬝ᵥ
      (Matrix.diagonal wIRS *ᵥ upaResponse μD νD Ny Nz) = irsGainFactor μA νA μD νD Ny Nz wIRS :=
  by simp only [irsGainFactor_def, dotProduct, Pi.mul_apply, Matrix.mulVec_diagonal]
     exact Finset.sum_congr rfl fun p _ ↦ by ring
theorem irsGainFactor_eq_sum_sep (μA νA μD νD : ℝ) (Ny Nz : ℕ) (wy : Fin Ny → ℂ)
    (wz : Fin Nz → ℂ) : irsGainFactor μA νA μD νD Ny Nz (fun p ↦ wy p.1 * wz p.2) =
      (steeringVector (μA + μD) Ny ⬝ᵥ wy) * (steeringVector (νA + νD) Nz ⬝ᵥ wz) := by
  rw [irsGainFactor_def, upaResponse_hadamard, upaResponse_def]
  exact dotProduct_kron_pair _ wy _ wz
private theorem diag_mul_vecMulVec {l m : Type*} [Fintype l] [DecidableEq l]
    (d u : l → ℂ) (v : m → ℂ) : Matrix.diagonal d * Matrix.vecMulVec u v =
      Matrix.vecMulVec (d * u) v := by ext i j; simp [Matrix.vecMulVec_apply, mul_assoc]
private theorem vecMulVec_diag_mul {l m n : Type*} [Fintype m] [DecidableEq m]
    (u : l → ℂ) (v₁ d v₂ : m → ℂ) (w : n → ℂ) :
    Matrix.vecMulVec u v₁ * (Matrix.diagonal d * Matrix.vecMulVec v₂ w) =
      (v₁ ⬝ᵥ (d * v₂)) • Matrix.vecMulVec u w := by
  rw [diag_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
/-- Exact Stage-II echo cancellation decomposition after removing BS–target–BS and BS–IRS–BS. -/
theorem stageII_echo_cancellation_decomposition (βB2I βITI βBTI : ℂ)
    (μA νA μI νI μI2T νI2T μT νT : ℝ) (Nry Nrz NBSy NBSz : ℕ)
    (wIRS : Fin Nry × Fin Nrz → ℂ) :
    let HB2I := channelB2I βB2I μA νA μI νI Nry Nrz NBSy NBSz
    let HITI := channelITI βITI μI2T νI2T Nry Nrz
    let HBTI := channelBTI βBTI μI2T νI2T μT νT Nry Nrz NBSy NBSz
    let Θ := Matrix.diagonal wIRS
    let q := irsGainFactor μA νA μI2T νI2T Nry Nrz wIRS
    let aI := upaResponse μI νI NBSy NBSz
    let aT := upaResponse μT νT NBSy NBSz
    HB2Iᵀ * Θ * HITI * Θ * HB2I + HB2Iᵀ * Θ * HBTI + HBTIᵀ * Θ * HB2I =
      (βITI * βB2I ^ 2 * q ^ 2) • Matrix.vecMulVec aI aI +
        (βBTI * βB2I * q) • (Matrix.vecMulVec aI aT + Matrix.vecMulVec aT aI) := by
  intro HB2I HITI HBTI Θ q aI aT
  have hq1 : upaResponse μA νA Nry Nrz ⬝ᵥ (wIRS * upaResponse μI2T νI2T Nry Nrz) = q := by
    simp only [q, irsGainFactor_def, dotProduct, Pi.mul_apply]; congr 1; ext p; ring
  have hq2 : upaResponse μI2T νI2T Nry Nrz ⬝ᵥ (wIRS * upaResponse μA νA Nry Nrz) = q := by
    simp only [q, irsGainFactor_def, dotProduct, Pi.mul_apply]; congr 1; ext p; ring
  simp only [HB2I, HITI, HBTI, Θ, channelB2I_def, channelITI_def, channelBTI_def,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, vecMulVec_diag_mul, hq1, hq2, smul_smul, smul_add, add_assoc]
  exact congrArg₂ (· + ·) (congrArg (· • _) (by ring))
    (congrArg₂ (· + ·) (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring)))
theorem problem2_upper_bound (μ : ℝ) (N : ℕ) (z : Fin N → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ‖steeringVector μ N ⬝ᵥ z‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
  have hnorm : ‖steeringVector μ N ⬝ᵥ z‖ ≤ (N : ℝ) := (norm_sum_le _ _).trans_eq <| by
    simp only [norm_mul, norm_steeringVector_apply, hz, mul_one, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
  nlinarith [norm_nonneg (steeringVector μ N ⬝ᵥ z)]
theorem problem2_achieved (μ : ℝ) (N : ℕ) :
    (∀ i : Fin N, ‖star (steeringVector μ N) i‖ = 1) ∧
      ‖steeringVector μ N ⬝ᵥ star (steeringVector μ N)‖ ^ 2 = (N : ℝ) ^ 2 :=
  ⟨norm_star_steeringVector_apply μ N, by
    rw [dotProduct_comm, star_steeringVector_dotProduct_self, Complex.norm_natCast]⟩
/-- BS transmit beamformer aligned toward the IRS spatial direction `(μ, ν)`. -/
def bsSenseBeam (PBS μ ν : ℝ) (Ny Nz : ℕ) : Fin Ny × Fin Nz → ℂ :=
  ((Real.sqrt (PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) • star (upaResponse μ ν Ny Nz)
theorem bsSenseBeam_def (PBS μ ν : ℝ) (Ny Nz : ℕ) : bsSenseBeam PBS μ ν Ny Nz =
    ((Real.sqrt (PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) • star (upaResponse μ ν Ny Nz) := by
  rfl
@[simp] theorem bsSenseBeam_apply (PBS μ ν : ℝ) (Ny Nz : ℕ) (p : Fin Ny × Fin Nz) :
    bsSenseBeam PBS μ ν Ny Nz p = ((Real.sqrt (PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) *
      star (upaResponse μ ν Ny Nz p) := by rfl
private theorem dotProduct_bsSenseBeam {Ny Nz : ℕ} (u : Fin Ny × Fin Nz → ℂ) (PBS μ ν : ℝ) :
    u ⬝ᵥ bsSenseBeam PBS μ ν Ny Nz =
      ((Real.sqrt (PBS / ((Ny * Nz : ℕ) : ℝ)) : ℝ) : ℂ) * (star (upaResponse μ ν Ny Nz) ⬝ᵥ u) :=
  by rw [bsSenseBeam_def, dotProduct_smul, smul_eq_mul, dotProduct_comm]
theorem norm_toLp_bsSenseBeam_sq {PBS : ℝ} (hP : 0 ≤ PBS) (μ ν : ℝ)
    {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz) :
    ‖WithLp.toLp 2 (bsSenseBeam PBS μ ν Ny Nz)‖ ^ 2 = PBS := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [bsSenseBeam_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), norm_star, norm_upaResponse_apply, mul_one,
    Real.sq_sqrt (div_nonneg hP (Nat.cast_nonneg _)), Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.mul_pos hNy hNz).ne']
theorem bsSenseBeam_power_le {PBS : ℝ} (μ ν : ℝ) (Ny Nz : ℕ)
    (w : Fin Ny × Fin Nz → ℂ) (hw : ‖WithLp.toLp 2 w‖ ^ 2 ≤ PBS) :
    ‖upaResponse μ ν Ny Nz ⬝ᵥ w‖ ^ 2 ≤ ((Ny * Nz : ℕ) : ℝ) * PBS := by
  have hcs : ‖upaResponse μ ν Ny Nz ⬝ᵥ w‖ ≤
      ‖WithLp.toLp 2 (star (upaResponse μ ν Ny Nz))‖ * ‖WithLp.toLp 2 w‖ := by
    simpa only [EuclideanSpace.inner_toLp_toLp, star_star, dotProduct_comm] using
      norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (star (upaResponse μ ν Ny Nz)))
        (WithLp.toLp 2 w)
  have hnorm_a : ‖WithLp.toLp 2 (star (upaResponse μ ν Ny Nz))‖ ^ 2 = ((Ny * Nz : ℕ) : ℝ) := by
    simp only [EuclideanSpace.norm_sq_eq, Pi.star_apply, norm_star, norm_upaResponse_apply,
      one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans <| by
    rw [mul_pow, hnorm_a]; exact mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
theorem bsSenseBeam_power_achieved {PBS : ℝ} (hP : 0 ≤ PBS) (μ ν : ℝ)
    {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz) :
    ‖upaResponse μ ν Ny Nz ⬝ᵥ bsSenseBeam PBS μ ν Ny Nz‖ ^ 2 = ((Ny * Nz : ℕ) : ℝ) * PBS := by
  rw [dotProduct_bsSenseBeam, star_upaResponse_dotProduct_self, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast, mul_pow,
    Real.sq_sqrt (div_nonneg hP (Nat.cast_nonneg _))]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.mul_pos hNy hNz).ne')]
/-- Exact matched-filtered Stage-II echo signal scalar after echo cancellation. -/
theorem stageII_matched_filter_signal (βB2I βITI βBTI : ℂ)
    (μA νA μI νI μI2T νI2T μT νT : ℝ) (Nry Nrz NBSy NBSz : ℕ)
    {PBS : ℝ} (hP : 0 ≤ PBS) (hNy : 0 < NBSy) (hNz : 0 < NBSz)
    (wIRS : Fin Nry × Fin Nrz → ℂ) (n : Fin NBSy × Fin NBSz → ℂ) :
    let HB2I := channelB2I βB2I μA νA μI νI Nry Nrz NBSy NBSz
    let HITI := channelITI βITI μI2T νI2T Nry Nrz
    let HBTI := channelBTI βBTI μI2T νI2T μT νT Nry Nrz NBSy NBSz
    let Θ := Matrix.diagonal wIRS
    let q := irsGainFactor μA νA μI2T νI2T Nry Nrz wIRS
    let aI := upaResponse μI νI NBSy NBSz
    let aT := upaResponse μT νT NBSy NBSz
    let wBS := bsSenseBeam PBS μI νI NBSy NBSz
    star aI ⬝ᵥ ((HB2Iᵀ * Θ * HITI * Θ * HB2I + HB2Iᵀ * Θ * HBTI + HBTIᵀ * Θ * HB2I) *ᵥ wBS +
        n) =
      βITI * βB2I ^ 2 * ((NBSy * NBSz : ℕ) : ℂ) *
          ((Real.sqrt (PBS * ((NBSy * NBSz : ℕ) : ℝ)) : ℝ) : ℂ) * q ^ 2 +
        2 * βBTI * βB2I * q * ((Real.sqrt (PBS / ((NBSy * NBSz : ℕ) : ℝ)) : ℝ) : ℂ) *
          ((NBSy * NBSz : ℕ) : ℂ) * (star aI ⬝ᵥ aT) + (star aI ⬝ᵥ n) := by
  intro HB2I HITI HBTI Θ q aI aT wBS
  rw [stageII_echo_cancellation_decomposition, dotProduct_add]; congr 1
  have hsqrtC : ((Real.sqrt (PBS / ((NBSy * NBSz : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((NBSy * NBSz : ℕ) : ℂ) = ((Real.sqrt (PBS * ((NBSy * NBSz : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; congr 1
    rw [Real.sqrt_div hP, Real.sqrt_mul hP, div_mul_eq_mul_div,
      div_eq_iff (Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.mul_pos hNy hNz)), mul_assoc,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, q, aI, aT, wBS]
  rw [dotProduct_bsSenseBeam, dotProduct_bsSenseBeam, star_upaResponse_dotProduct_self,
    ← hsqrtC]; ring
/-- Normalized UPA beam gain `f(Δμ, Δν) = (N_y N_z)⁻¹ |aᴴ(μ₁, ν₁) a(μ₂, ν₂)|`. -/
def normalizedBeamGain (dμ dν : ℝ) (Ny Nz : ℕ) : ℝ :=
  ((Ny * Nz : ℕ) : ℝ)⁻¹ *
    ‖(∑ k : Fin Ny, steeringVector dμ Ny k) * (∑ k : Fin Nz, steeringVector dν Nz k)‖
theorem normalizedBeamGain_def (dμ dν : ℝ) (Ny Nz : ℕ) :
    normalizedBeamGain dμ dν Ny Nz = ((Ny * Nz : ℕ) : ℝ)⁻¹ *
      ‖(∑ k : Fin Ny, steeringVector dμ Ny k) * (∑ k : Fin Nz, steeringVector dν Nz k)‖ := by
  rfl
theorem normalizedBeamGain_nonneg (dμ dν : ℝ) (Ny Nz : ℕ) :
    0 ≤ normalizedBeamGain dμ dν Ny Nz := by rw [normalizedBeamGain_def]; positivity
theorem normalizedBeamGain_le_one (dμ dν : ℝ) (Ny Nz : ℕ) :
    normalizedBeamGain dμ dν Ny Nz ≤ 1 := by
  rw [normalizedBeamGain_def]; by_cases hN : Ny * Nz = 0
  · simp [hN]
  have hsum : ∀ (d : ℝ) (N : ℕ), ‖∑ k : Fin N, steeringVector d N k‖ ≤ (N : ℝ) := fun d N ↦
    (norm_sum_le _ _).trans_eq <| by
      simp only [norm_steeringVector_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one]
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)), mul_one, norm_mul, Nat.cast_mul]
  exact mul_le_mul (hsum dμ Ny) (hsum dν Nz) (norm_nonneg _) (Nat.cast_nonneg _)
theorem normalizedBeamGain_zero_zero {Ny Nz : ℕ} (hNy : 0 < Ny) (hNz : 0 < Nz) :
    normalizedBeamGain 0 0 Ny Nz = 1 := by
  simp only [normalizedBeamGain_def, steeringVector_zero, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one, ← Nat.cast_mul, Complex.norm_natCast]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_pos hNy hNz).ne')
theorem normalizedBeamGain_eq_inner (μ₁ ν₁ μ₂ ν₂ : ℝ) (Ny Nz : ℕ) :
    normalizedBeamGain (μ₁ - μ₂) (ν₁ - ν₂) Ny Nz =
      ((Ny * Nz : ℕ) : ℝ)⁻¹ * ‖star (upaResponse μ₁ ν₁ Ny Nz) ⬝ᵥ upaResponse μ₂ ν₂ Ny Nz‖ := by
  have hconj : star (upaResponse μ₁ ν₁ Ny Nz) ⬝ᵥ upaResponse μ₂ ν₂ Ny Nz =
      star ((∑ i : Fin Ny, steeringVector (μ₁ - μ₂) Ny i) *
        (∑ j : Fin Nz, steeringVector (ν₁ - ν₂) Nz j)) := by
    rw [star_upaResponse, dotProduct, Fintype.sum_prod_type, star_mul, mul_comm]
    simp only [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hi := congrFun (star_steeringVector (μ₁ - μ₂) Ny) i
    have hj := congrFun (star_steeringVector (ν₁ - ν₂) Nz) j
    simp only [Pi.star_apply, neg_sub] at hi hj
    rw [upaResponse_apply, upaResponse_apply, hi, hj]
    simp only [sub_eq_neg_add, steeringVector_add, Pi.mul_apply]; ring
  rw [normalizedBeamGain_def, hconj, norm_star]
theorem normalizedBeamGain_eq_prod (dμ dν : ℝ) (Ny Nz : ℕ) :
    normalizedBeamGain dμ dν Ny Nz = ((Ny * Nz : ℕ) : ℝ)⁻¹ *
      ‖∑ i : Fin Ny, Complex.exp
        (Complex.I * (((((Ny : ℝ) - 2 * ((i : ℝ) + 1) + 1) * Real.pi * dμ / 2 : ℝ) : ℂ)))‖ *
      ‖∑ j : Fin Nz, Complex.exp
        (Complex.I * (((((Nz : ℝ) - 2 * ((j : ℝ) + 1) + 1) * Real.pi * dν / 2 : ℝ) : ℂ)))‖ := by
  have hsum : ∀ (d : ℝ) (N : ℕ), ‖∑ k : Fin N, Complex.exp (Complex.I * (((((N : ℝ) -
      2 * ((k : ℝ) + 1) + 1) * Real.pi * d / 2 : ℝ) : ℂ)))‖ =
      ‖∑ k : Fin N, steeringVector d N k‖ := fun d N ↦ by
    rw [← norm_star (∑ k : Fin N, steeringVector d N k), star_sum]
    refine congrArg norm (Finset.sum_congr rfl fun k _ ↦ ?_)
    have h := congrFun (star_steeringVector d N) k; simp only [Pi.star_apply] at h
    rw [h, steeringVector_apply]; congr 1; push_cast; ring
  rw [normalizedBeamGain_def, norm_mul, hsum dμ Ny, hsum dν Nz, mul_assoc]
/-- Matched-filtered proper complex Gaussian noise has variance scaled by `Ny * Nz`. -/
theorem hasLaw_matchedFilter_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} (μ ν : ℝ) (Ny Nz : ℕ) (σ : ℝ)
    {n : Ω → Fin Ny × Fin Nz → ℂ}
    (hn : ProbabilityTheory.HasLaw n
      (TauCeti.Probability.properComplexGaussianMeasure 0 (((σ ^ 2 : ℝ) : ℂ) • 1)) P) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ fun _ : Unit ↦ star (upaResponse μ ν Ny Nz) ⬝ᵥ n ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((((Ny * Nz : ℕ) * σ ^ 2 : ℝ) : ℂ) • 1)) P := by
  let L := Matrix.replicateRow Unit (star (upaResponse μ ν Ny Nz))
  have hcov : L * (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin Ny × Fin Nz) (Fin Ny × Fin Nz) ℂ)) *
      Lᴴ = ((((Ny * Nz : ℕ) * σ ^ 2 : ℝ) : ℂ) • (1 : Matrix Unit Unit ℂ)) := by
    ext ⟨⟩ ⟨⟩
    have hs := star_upaResponse_dotProduct_self μ ν Ny Nz
    simp only [L, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.conjTranspose_apply, Pi.star_apply, star_star, mul_assoc, ← Finset.mul_sum]
    simp only [dotProduct, Pi.star_apply] at hs; rw [hs]; push_cast; ring
  have hlaw := hn.affine_properComplexGaussianMeasure
    (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sq_nonneg σ))) L 0
  rw [show (fun ω ↦ L *ᵥ n ω + 0) = fun ω _ ↦ star (upaResponse μ ν Ny Nz) ⬝ᵥ n ω by
      ext ω _; simp only [L, Pi.add_apply, Pi.zero_apply, add_zero, Matrix.mulVec,
        Matrix.replicateRow_apply],
    show L *ᵥ (0 : Fin Ny × Fin Nz → ℂ) + 0 = 0 by simp, hcov] at hlaw
  exact hlaw

end Papers.arxiv_2310_15574
