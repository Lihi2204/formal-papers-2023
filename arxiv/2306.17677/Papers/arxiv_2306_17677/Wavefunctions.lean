module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tigran Hakobyan, "Dunkl symplectic algebra
   in generalized Calogero models", arXiv:2306.17677 (v1), https://arxiv.org/abs/2306.17677,
   DOI: https://doi.org/10.1088/1751-8121/adaf85. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17677.ConformalSubalgebra
public import Papers.arxiv_2306_17677.DeformedHarmonics
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spherical Wavefunctions, Radial Separation, and Conformal `sl(2, ℝ)` Ladders

Formalizes Sections 3.2–3.3 of `arXiv:2306.17677v1` (L937–1234, `\eqref{phihn}`–`\eqref{sbeta}`
and Cartesian Fock ladders): angular eigenstates, radial similarity `\eqref{Hshift}` to the 1D
singular oscillator `\eqref{Ek}`, spherical wavefunctions, conformal ladders, and L1185–1188 /
L1194 statement disproofs and sharp repairs.

## Source correspondence
- `main.tex`, Sections 3.2 and 3.3 (L937–1234).
-/

noncomputable section
public section
namespace Papers.arxiv_2306_17677
open Polynomial (C X)
private lemma charZero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    CharZero K := ⟨fun _ _ h ↦ Nat.cast_injective ((algebraMap ℝ K).injective (by simpa using h))⟩
private lemma two_ne_zero_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (2 : K) ≠ 0 := by let _ := charZero_K K; norm_num
private lemma two_mul_half_K (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    (2 : K) * (1 / 2 : K) = 1 := mul_one_div_cancel (two_ne_zero_K K)
private def orderedPairs (N : ℕ) := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
private lemma sum_erase_eq_sum_pairs {N : ℕ} {M : Type*} [AddCommMonoid M]
    (F : Fin N → Fin N → M) : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ p ∈ orderedPairs N, F p.1 p.2 + ∑ p ∈ orderedPairs N, F p.2 p.1 := by
  have hr (i : Fin N) : ∑ j ∈ Finset.univ.erase i, F i j = (∑ j : Fin N, if i < j then
      F i j else 0) + ∑ j : Fin N, if j < i then F i j else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by rcases lt_trichotomy i j with h | rfl | h <;>
      first | simp [h, h.asymm] | exact absurd rfl (Finset.mem_erase.mp hj).1
  simp_rw [hr, Finset.sum_add_distrib, orderedPairs, Finset.sum_filter,
    ← Finset.univ_product_univ, Finset.sum_product]; congr 1; exact Finset.sum_comm

section OpHelpers
variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma mulOp_rSqFun : mulOp (rSqFun (N := N) K) = ∑ i : Fin N, coordMulOp K i ^ 2 := by
  ext f x; simp [rSqFun_def, Finset.sum_mul, pow_two, mul_assoc]
private lemma sum_coordMulOp_mul_dunklOp (g : K) :
    ∑ i : Fin N, coordMulOp K i * dunklOp K g i = radialDerivOp K + exchangeSum K g := by
  have heq : ∑ i : Fin N, coordMulOp K i * (∑ j ∈ Finset.univ.erase i, invDiffMulOp K i j *
      swapOp K i j) = ∑ p ∈ orderedPairs N, swapOp K p.1 p.2 := by
    simp_rw [Finset.mul_sum]; rw [sum_erase_eq_sum_pairs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [swapOp_comm K p.2 p.1, invDiffMulOp_swap K p.1 p.2, neg_mul, mul_neg]; ext f x
    have hc := congrArg (· x) (coord_sub_mul_invDiffFun (N := N) K (Finset.mem_filter.mp hp).2.ne)
    simp [-swapOp_apply, mul_apply_eq_comp] at hc ⊢
    linear_combination (norm := ring) (swapOp K p.1 p.2 f x) * hc
  simp_rw [dunklOp_def, mul_sub, mul_smul_comm, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [← radialDerivOp_def, heq, exchangeSum_eq, orderedPairs, sub_eq_add_neg, ← neg_smul]
private lemma dunklOp_mul_of_symm_left (g : K) (i : Fin N) {φ : SmoothConfigFun N K}
    (hφ : ∀ a b : Fin N, swapOp K a b φ = φ) (f : SmoothConfigFun N K) :
    dunklOp K g i (φ * f) = partialDerivOp i φ * f + φ * dunklOp K g i f := by
  rw [dunklOp_apply, dunklOp_apply, partialDerivOp_mul]; simp_rw [swapOp_mul_apply, hφ,
    mul_left_comm (invDiffFun K i _), ← Finset.mul_sum, ← mul_smul_comm, mul_sub]; ring
private lemma exchangeSum_mul_of_symm_left (g : K) {φ : SmoothConfigFun N K}
    (hφ : ∀ a b : Fin N, swapOp K a b φ = φ) (f : SmoothConfigFun N K) :
    exchangeSum (N := N) K g (φ * f) = φ * exchangeSum (N := N) K g f := by
  simp [exchangeSum_eq, Finset.mul_sum, swapOp_mul_apply, hφ]
private lemma radialDerivOp_comm_rPowFun (hN : 2 ≤ N) (a : ℝ) : radialDerivOp K * mulOp
    (rPowFun hN a K) = mulOp (rPowFun hN a K) * (radialDerivOp K + algebraMap ℝ K a • 1) := by
  ext f x; simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, mulOp_apply,
    one_apply_eq_self, radialDerivOp_mul, radialDerivOp_rPowFun, add_apply,
    smul_apply, mul_apply]; ring
private lemma dunklOp_sq_symm_mul (g : K) (i : Fin N) {φ ψ : SmoothConfigFun N K}
    (hφ : ∀ a b : Fin N, swapOp K a b φ = φ) (hψ : ∀ a b : Fin N, swapOp K a b ψ = ψ)
    (hder : partialDerivOp i φ = coordFun K i * ψ) (f : SmoothConfigFun N K) :
    (dunklOp K g i ^ 2) (φ * f) = coordFun K i * (partialDerivOp i ψ * f + ψ * dunklOp K g i f)
      + exchangeMat K g i i (ψ * f) + coordFun K i * (ψ * dunklOp K g i f) +
      φ * (dunklOp K g i ^ 2) f := by
  have hc := LinearMap.congr_fun (dunklOp_comm_coordMulOp (K := K) (g := g) i i) (ψ * f)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, coordMulOp_apply,
    sub_eq_iff_eq_add] at hc
  rw [pow_two, mul_apply_eq_comp, dunklOp_mul_of_symm_left g i hφ, map_add, hder,
    dunklOp_mul_of_symm_left g i hφ, hder, mul_assoc (coordFun K i), hc,
    dunklOp_mul_of_symm_left g i hψ]; simp only [mul_add, mul_assoc]; abel
private lemma vandermonde_mul_rad (g : ℝ) {m : ℝ} {F : SmoothConfigFun N K}
    (hF : radialDerivOp K F = algebraMap ℝ K m • F) : radialDerivOp K (vandermondeFun g K * F) =
      (algebraMap ℝ K (groundEnergy N g + m - 1) - (N : K) / 2 + 1) •
        (vandermondeFun g K * F) := by
  rw [radialDerivOp_mul, radialDerivOp_vandermondeFun, hF, smul_mul_assoc, mul_smul_comm,
    ← add_smul, groundEnergy_def]
  congr 1; simp only [map_sub, map_add, map_div₀, map_mul, map_natCast, map_ofNat, map_one]; ring
private lemma vandermonde_mul_harm (g : ℝ) {F : SmoothConfigFun N K}
    (hF : (∑ i : Fin N, shiftedDunklOp K (algebraMap ℝ K g) i ^ 2) F = 0) :
    (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2) (vandermondeFun g K * F) = 0 := by
  rw [LinearMap.sum_apply]; simp_rw [pow_two, mul_apply_eq_comp, dunklOp_mul_vandermondeFun_apply,
    ← mul_apply_eq_comp, ← pow_two, ← Finset.mul_sum, ← LinearMap.sum_apply, hF, mul_zero]
end OpHelpers

section AngularEigenstatesAndRadialSimilarity
variable {N : ℕ}
/-- Eigenvalue `\mathcal{E}_\beta = \beta^2 - (N / 2 - 1)^2` of `H_\Omega`. -/
def angularEig (N : ℕ) (β : ℝ) : ℝ := β ^ 2 - ((N : ℝ) / 2 - 1) ^ 2
theorem angularEig_def (N : ℕ) (β : ℝ) : angularEig N β = β ^ 2 - ((N : ℝ) / 2 - 1) ^ 2 := by rfl
/-- Angular index `\beta = E_0 + \sum_i n_i - 1` for `\Psi_{{\bf n}, k}`. -/
def deformedBeta (N : ℕ) (g : ℝ) (n : Fin N → ℕ) : ℝ :=
  groundEnergy N g + (∑ i : Fin N, (n i : ℝ)) - 1
theorem deformedBeta_def (N : ℕ) (g : ℝ) (n : Fin N → ℕ) :
    deformedBeta N g n = groundEnergy N g + (∑ i : Fin N, (n i : ℝ)) - 1 := by rfl
/-- Angular index `\alpha = E_0 + k_1 + \sum_{l=3}^N l k_l - 1` for `\Psi^{\mathrm{sym}}_{\bf k}`.
-/
def symDeformedAlpha (N : ℕ) (g : ℝ) (k : Fin N → ℕ) : ℝ := groundEnergy N g +
  (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1), ((l.1 + 1 : ℕ) : ℝ) * (k l : ℝ)) - 1
theorem symDeformedAlpha_def (N : ℕ) (g : ℝ) (k : Fin N → ℕ) : symDeformedAlpha N g k =
    groundEnergy N g + (∑ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1),
      ((l.1 + 1 : ℕ) : ℝ) * (k l : ℝ)) - 1 := by rfl
/-- Similarity centrifugal shift `\varepsilon' = \frac{1}{4}(N - 1)(N - 3)`. -/
def radialShiftConst (N : ℕ) : ℝ := ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4
theorem radialShiftConst_def (N : ℕ) :
    radialShiftConst N = ((N : ℝ) - 1) * ((N : ℝ) - 3) / 4 := by rfl
/-- Combined centrifugal shift identity `\mathcal{E}_\beta + \varepsilon' = \beta^2 - \frac{1}{4}`.
-/
theorem angularEig_add_radialShiftConst (N : ℕ) (β : ℝ) :
    angularEig N β + radialShiftConst N = β ^ 2 - 1 / 4 := by
  rw [angularEig_def, radialShiftConst_def]; ring
/-- Conformal spin `s = \frac{1}{2}(\alpha + 1)`. -/
def conformalSpin (α : ℝ) : ℝ := (α + 1) / 2
theorem conformalSpin_def (α : ℝ) : conformalSpin α = (α + 1) / 2 := by rfl
/-- Casimir eigenvalue expressed via conformal spin: `-s(s - 1) = -\frac{1}{4}(\alpha^2 - 1)`. -/
theorem conformalSpin_casimir_eq (α : ℝ) :
    -(conformalSpin α * (conformalSpin α - 1)) = -((α ^ 2 - 1) / 4) := by
  rw [conformalSpin_def]; ring
/-- Radial projection `x \mapsto x / r` onto the unit `(N - 1)`-sphere in `configOpens N`. -/
def unitSpherePoint (hN : 2 ≤ N) (x : configOpens N) : configOpens N :=
  ⟨(Real.sqrt (∑ i : Fin N, (x.1 i) ^ 2))⁻¹ • x.1, mem_configSpace_iff.mpr fun _ _ hij ↦
    mem_configSpace_iff.mp x.2 (mul_left_cancel₀ (inv_ne_zero (Real.sqrt_ne_zero'.mpr
      (rSqFun_pos hN x))) hij)⟩
theorem unitSpherePoint_def (hN : 2 ≤ N) (x : configOpens N) : unitSpherePoint hN x =
    ⟨(Real.sqrt (∑ i : Fin N, (x.1 i) ^ 2))⁻¹ • x.1, mem_configSpace_iff.mpr fun _ _ hij ↦
      mem_configSpace_iff.mp x.2 (mul_left_cancel₀ (inv_ne_zero (Real.sqrt_ne_zero'.mpr
        (rSqFun_pos hN x))) hij)⟩ := by rfl
@[simp] theorem unitSpherePoint_coord (hN : 2 ≤ N) (x : configOpens N) (i : Fin N) :
    (unitSpherePoint hN x).1 i = (Real.sqrt (∑ m : Fin N, (x.1 m) ^ 2))⁻¹ * x.1 i := by rfl
/-- Angular direction cosine `u_i = x_i / r` on `configOpens N` for `2 ≤ N`. -/
def angularCoordFun (hN : 2 ≤ N) (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (i : Fin N) : SmoothConfigFun N K := rPowFun hN (-1) K * coordFun K i
theorem angularCoordFun_def (hN : 2 ≤ N) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (i : Fin N) : angularCoordFun hN K i =
      rPowFun hN (-1) K * coordFun K i := by rfl
section UnitSphereAndAngular
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
theorem rSqFun_unitSpherePoint (hN : 2 ≤ N) (x : configOpens N) :
    rSqFun K (unitSpherePoint hN x) = 1 := by
  have hs := rSqFun_pos hN x; rw [rSqFun_apply_eq_algebraMap, ← map_one (algebraMap ℝ K)]
  congr 1; simp [unitSpherePoint_coord, mul_pow, ← Finset.mul_sum, inv_pow, hs.le, hs.ne']
theorem rPowFun_unitSpherePoint (hN : 2 ≤ N) (a : ℝ) (x : configOpens N) :
    rPowFun hN a K (unitSpherePoint hN x) = 1 := by
  rw [rPowFun_apply, show ∑ i : Fin N, ((unitSpherePoint hN x).1 i) ^ 2 = 1 by
    simpa [rSqFun_apply_eq_algebraMap] using rSqFun_unitSpherePoint (K := ℝ) hN x,
    Real.one_rpow, map_one]
@[simp] theorem angularCoordFun_apply (hN : 2 ≤ N) (i : Fin N) (x : configOpens N) :
    angularCoordFun hN K i x = algebraMap ℝ K
      ((Real.sqrt (∑ m : Fin N, (x.1 m) ^ 2))⁻¹ * x.1 i) := by
  have hs := rSqFun_pos hN x; rw [angularCoordFun_def, mul_apply, rPowFun_apply,
    coordFun_apply, ← map_mul, show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hs.le,
    ← Real.sqrt_eq_rpow]
theorem angularCoordFun_apply_eq_coordFun (hN : 2 ≤ N) (i : Fin N) (x : configOpens N) :
    angularCoordFun hN K i x = coordFun K i (unitSpherePoint hN x) := by simp
theorem vandermondeFun_unitSpherePoint (hN : 2 ≤ N) (g : ℝ) (x : configOpens N) :
    vandermondeFun g K x =
      rPowFun hN (g * N * (N - 1) / 2) K x * vandermondeFun g K (unitSpherePoint hN x) := by
  have hs := rSqFun_pos hN x; have hsqrt := Real.sqrt_pos.mpr hs
  rw [vandermondeFun_apply, vandermondeFun_apply, rPowFun_apply, ← map_mul]; congr 1
  change ∏ p ∈ orderedPairs N, _ = _; simp_rw [unitSpherePoint_coord, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hsqrt), Real.mul_rpow (inv_nonneg.mpr hsqrt.le) (abs_nonneg _),
    Finset.prod_mul_distrib, Finset.prod_const, ← mul_assoc]; nth_rw 1 [← one_mul (∏ p ∈ _, _)]
  congr 1; rw [Real.inv_rpow hsqrt.le, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← div_eq_mul_inv, ← Real.rpow_sub hs]
  nth_rw 1 [← Real.rpow_zero (∑ m : Fin N, (x.1 m) ^ 2)]; congr 1
  have hc := (sum_erase_eq_sum_pairs (fun _ _ : Fin N ↦ (1 : ℝ))).symm
  simp [orderedPairs, Finset.card_erase_of_mem (Finset.mem_univ _),
    Nat.cast_sub (by omega : 1 ≤ N), ← two_mul] at hc; linear_combination (g / 4) * hc
private lemma vandermonde_mul_poly_unitSpherePoint (hN : 2 ≤ N) (g : ℝ) {d : ℕ}
    {p : MvPolynomial (Fin N) K} (hp : p.IsHomogeneous d) (x : configOpens N) :
    vandermondeFun g K x * polyToSmooth K p x = rPowFun hN (g * N * (N - 1) / 2 + d) K x *
      (vandermondeFun g K (unitSpherePoint hN x) * polyToSmooth K p (unitSpherePoint hN x)) := by
  have hs := rSqFun_pos hN x; have hsqrt := Real.sqrt_pos.mpr hs
  have hc : rPowFun hN 1 K x * algebraMap ℝ K (Real.sqrt (∑ m : Fin N, (x.1 m) ^ 2))⁻¹ = 1 := by
    rw [rPowFun_apply, ← Real.sqrt_eq_rpow, ← map_mul, mul_inv_cancel₀ hsqrt.ne', map_one]
  have h1 : rPowFun hN (d : ℝ) K x = rPowFun hN 1 K x ^ d := by
    rw [rPowFun_apply, rPowFun_apply, ← map_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 2; ring
  have hpoly : polyToSmooth K p x = rPowFun hN (d : ℝ) K x *
      polyToSmooth K p (unitSpherePoint hN x) := by
    rw [polyToSmooth_apply, polyToSmooth_apply, MvPolynomial.eval_eq, MvPolynomial.eval_eq,
      Finset.mul_sum, h1]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [mul_left_comm (rPowFun hN 1 K x ^ d), mul_comm (rPowFun hN 1 K x ^ d)]; congr 1
    rw [← (Classical.byContradiction fun hne ↦ MvPolynomial.mem_support_iff.mp ht
      (hp.coeff_eq_zero hne) : ∑ i ∈ t.support, t i = d), ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [unitSpherePoint_coord, map_mul, ← mul_pow,
      mul_right_comm, mul_comm _ (rPowFun hN 1 K x), hc, one_mul]
  rw [vandermondeFun_unitSpherePoint hN g x, hpoly, mul_mul_mul_comm, ← mul_apply,
    ← rPowFun_add]
/-- Radial-angular factorization of `\phi(x) h_{\bf n}(x)` onto the unit sphere. -/
theorem vandermonde_mul_deformedHarmonic_unitSpherePoint (hN : 2 ≤ N) (g : ℝ) (n : Fin N → ℕ)
    (x : configOpens N) : vandermondeFun g K x * deformedHarmonicPoly hN g K n x = rPowFun hN
      (deformedBeta N g n - (N : ℝ) / 2 + 1) K x * (vandermondeFun g K (unitSpherePoint hN x) *
        deformedHarmonicPoly hN g K n (unitSpherePoint hN x)) := by
  obtain ⟨p, hp_hom, hp_eq⟩ := deformedHarmonicPoly_isPoly hN g K n (N := N)
  rw [hp_eq, vandermonde_mul_poly_unitSpherePoint hN g hp_hom x, deformedBeta_def,
    groundEnergy_def]; congr 3; push_cast; ring
/-- Radial-angular factorization of `\phi(x) h_{\bf k}^{\mathrm{sym}}(x)` onto the unit sphere.
-/
theorem vandermonde_mul_symDeformedHarmonic_unitSpherePoint (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ)
    (x : configOpens N) : vandermondeFun g K x * symDeformedHarmonicPoly hN g K k x =
      rPowFun hN (symDeformedAlpha N g k - (N : ℝ) / 2 + 1) K x * (vandermondeFun g K
        (unitSpherePoint hN x) * symDeformedHarmonicPoly hN g K k (unitSpherePoint hN x)) := by
  obtain ⟨p, hp_hom, hp_eq⟩ := symDeformedHarmonicPoly_isPoly hN g K k (N := N)
  rw [hp_eq, vandermonde_mul_poly_unitSpherePoint hN g hp_hom x, symDeformedAlpha_def,
    groundEnergy_def]; congr 3; push_cast; ring
end UnitSphereAndAngular
theorem angularCalogeroHam_vandermonde_mul_of_harm (g : ℝ) {m : ℝ} {F : SmoothConfigFun N ℂ}
    (hF_rad : radialDerivOp ℂ F = (m : ℂ) • F) (hF_harm : (∑ i : Fin N, shiftedDunklOp ℂ (g : ℂ)
      i ^ 2) F = 0) : angularCalogeroHam (g : ℂ) (vandermondeFun g ℂ * F) = (angularEig N
      (groundEnergy N g + m - 1) : ℂ) • (vandermondeFun g ℂ * F) := by
  have hD := vandermonde_mul_rad g (K := ℂ) (by simpa using hF_rad)
  rw [angularCalogeroHam_eq_radial, LinearMap.add_apply, mul_apply_eq_comp,
    show (∑ i : Fin N, dunklOp ℂ (g : ℂ) i ^ 2) (vandermondeFun g ℂ * F) = 0 by
      simpa using vandermonde_mul_harm g (K := ℂ) (by simpa using hF_harm),
    map_zero, zero_add, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, hD, ← add_smul, map_smul, hD, smul_smul, angularEig_def]
  congr 1; simp only [Complex.coe_algebraMap]; push_cast; ring
/-- Angular Calogero eigenfunction equation `H_\Omega (\phi h_{\bf n}) =
\mathcal{E}_\beta (\phi h_{\bf n})`. -/
theorem angularCalogeroHam_vandermonde_mul_deformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ)
    (n : Fin N → ℕ) : angularCalogeroHam (g : ℂ) (vandermondeFun g ℂ *
      deformedHarmonicPoly hN g ℂ n) = (angularEig N (deformedBeta N g n) : ℂ) •
      (vandermondeFun g ℂ * deformedHarmonicPoly hN g ℂ n) := by
  simpa [deformedBeta_def] using angularCalogeroHam_vandermonde_mul_of_harm g
    (by convert radialDerivOp_deformedHarmonicPoly (K := ℂ) hN g n using 2; push_cast; rfl)
    (shiftedLaplacian_deformedHarmonicPoly (K := ℂ) hN g n)
/-- Angular Calogero eigenfunction equation for symmetric deformed harmonics
`h_{\bf k}^{\mathrm{sym}}`. -/
theorem angularCalogeroHam_vandermonde_mul_symDeformedHarmonicPoly (hN : 2 ≤ N) (g : ℝ)
    (k : Fin N → ℕ) : angularCalogeroHam (g : ℂ) (vandermondeFun g ℂ *
      symDeformedHarmonicPoly hN g ℂ k) = (angularEig N (symDeformedAlpha N g k) : ℂ) •
      (vandermondeFun g ℂ * symDeformedHarmonicPoly hN g ℂ k) := by
  simpa [symDeformedAlpha_def] using angularCalogeroHam_vandermonde_mul_of_harm g
    (by convert radialDerivOp_symDeformedHarmonicPoly (K := ℂ) hN g k using 2; push_cast; rfl)
    (shiftedLaplacian_symDeformedHarmonicPoly (K := ℂ) hN g k)
/-- First-order radial derivative `\partial_r = r^{-1} (r \partial_r)` for `2 ≤ N`. -/
def radialFirstDerivOp (hN : 2 ≤ N) (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    ConfigOp N K := mulOp (rPowFun hN (-1) K) * radialDerivOp K
theorem radialFirstDerivOp_def (hN : 2 ≤ N) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] : radialFirstDerivOp hN K = mulOp (rPowFun hN (-1) K) * radialDerivOp K
    := by rfl
@[simp] theorem radialFirstDerivOp_apply (hN : 2 ≤ N) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (f : SmoothConfigFun N K) : radialFirstDerivOp hN K f =
      rPowFun hN (-1) K * radialDerivOp K f := by
  rw [radialFirstDerivOp_def, mul_apply_eq_comp, mulOp_apply]
theorem radialFirstDerivOp_sq (hN : 2 ≤ N) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] : radialFirstDerivOp hN K ^ 2 =
      mulOp (rPowFun hN (-2) K) * ((radialDerivOp K - 1) * radialDerivOp K) := by
  rw [pow_two, radialFirstDerivOp_def, mul_assoc, ← mul_assoc (radialDerivOp K),
    radialDerivOp_comm_rPowFun hN (-1), mul_assoc (mulOp (rPowFun hN (-1) K)),
    ← mul_assoc (mulOp (rPowFun hN (-1) K)), ← mulOp_mul, ← rPowFun_add hN,
    show (-1 : ℝ) + -1 = -2 by ring, map_neg, map_one, neg_one_smul, sub_eq_add_neg]

/-- Radial-angular decomposition of the free generalized Calogero-Moser Hamiltonian
`H_0 = -\frac{1}{2} \partial_r^2 - \frac{N - 1}{2 r} \partial_r + \frac{H_\Omega}{2 r^2}`
(Eq. `\eqref{H0}`). -/
theorem calogeroFreeHam_eq_radial (hN : 2 ≤ N) (g : ℂ) :
    calogeroFreeHam (N := N) ℂ g =
      -(1 / 2 : ℂ) • radialFirstDerivOp hN ℂ ^ 2 -
        (((N : ℂ) - 1) / 2) • (mulOp (rPowFun hN (-1) ℂ) * radialFirstDerivOp hN ℂ) +
        (1 / 2 : ℂ) • (mulOp (rPowFun hN (-2) ℂ) * angularCalogeroHam g) := by
  let D := radialDerivOp (N := N) ℂ
  let R2 := mulOp (rPowFun hN (-2) ℂ)
  have h1 : mulOp (rPowFun hN (-1) ℂ) * radialFirstDerivOp hN ℂ = R2 * D := by
    rw [radialFirstDerivOp_def, ← mul_assoc, ← mulOp_mul, ← rPowFun_add hN,
      show (-1 : ℝ) + -1 = -2 by ring]
  have h2 : R2 * mulOp (rSqFun ℂ) = 1 := by
    rw [← mulOp_mul, ← rPowFun_two hN, rPowFun_neg_mul, mulOp_one]
  rw [calogeroFreeHam_def, radialFirstDerivOp_sq, h1, angularCalogeroHam_eq_radial]
  change -(1 / 2 : ℂ) • ∑ i : Fin N, dunklOp ℂ g i ^ 2 =
    -(1 / 2 : ℂ) • (R2 * ((D - 1) * D)) - (((N : ℂ) - 1) / 2) • (R2 * D) +
      (1 / 2 : ℂ) • (R2 * (-mulOp (rSqFun ℂ) * ∑ i : Fin N, dunklOp ℂ g i ^ 2 +
        D * (D + ((N : ℂ) - 2) • 1)))
  rw [mul_add, neg_mul, mul_neg, ← mul_assoc R2 (mulOp (rSqFun ℂ)), h2, one_mul,
    smul_add, smul_neg, ← neg_smul (1 / 2 : ℂ) (∑ i : Fin N, dunklOp ℂ g i ^ 2)]
  have hzero : -(1 / 2 : ℂ) • ((D - 1) * D) - (((N : ℂ) - 1) / 2) • D +
      (1 / 2 : ℂ) • (D * (D + ((N : ℂ) - 2) • 1)) = 0 := by
    rw [sub_mul, one_mul, mul_add, mul_smul_comm, mul_one, smul_sub, smul_add, smul_smul]
    have hDD : -(1 / 2 : ℂ) • (D * D) + (1 / 2 : ℂ) • (D * D) = 0 := by
      rw [← add_smul, neg_add_cancel, zero_smul]
    have hD1 : -(-(1 / 2 : ℂ) • D) - (((N : ℂ) - 1) / 2) • D +
        ((1 / 2 : ℂ) * ((N : ℂ) - 2)) • D = 0 := by
      rw [neg_smul, neg_neg, sub_eq_add_neg, ← neg_smul, ← add_smul, ← add_smul,
        show (1 / 2 : ℂ) + -(((N : ℂ) - 1) / 2) + (1 / 2 : ℂ) * ((N : ℂ) - 2) = 0 by ring,
        zero_smul]
    calc
      -(1 / 2 : ℂ) • (D * D) - -(1 / 2 : ℂ) • D - (((N : ℂ) - 1) / 2) • D +
          ((1 / 2 : ℂ) • (D * D) + ((1 / 2 : ℂ) * ((N : ℂ) - 2)) • D)
        = (-(1 / 2 : ℂ) • (D * D) + (1 / 2 : ℂ) • (D * D)) +
            (-(-(1 / 2 : ℂ) • D) - (((N : ℂ) - 1) / 2) • D +
              ((1 / 2 : ℂ) * ((N : ℂ) - 2)) • D) := by abel
      _ = 0 := by rw [hDD, hD1, add_zero]
  have hR2 : R2 * (-(1 / 2 : ℂ) • ((D - 1) * D) - (((N : ℂ) - 1) / 2) • D +
      (1 / 2 : ℂ) • (D * (D + ((N : ℂ) - 2) • 1))) = 0 := by rw [hzero, mul_zero]
  have hsplit : -(1 / 2 : ℂ) • (R2 * ((D - 1) * D)) - (((N : ℂ) - 1) / 2) • (R2 * D) +
      (-(1 / 2 : ℂ) • ∑ i : Fin N, dunklOp ℂ g i ^ 2 +
        (1 / 2 : ℂ) • (R2 * (D * (D + ((N : ℂ) - 2) • 1)))) =
      -(1 / 2 : ℂ) • ∑ i : Fin N, dunklOp ℂ g i ^ 2 +
        R2 * (-(1 / 2 : ℂ) • ((D - 1) * D) - (((N : ℂ) - 1) / 2) • D +
          (1 / 2 : ℂ) • (D * (D + ((N : ℂ) - 2) • 1))) := by
    simp only [mul_add, mul_sub, mul_smul_comm]; abel
  rw [hsplit, hR2, add_zero]

private lemma commute_angularCalogeroHam_rPowFun (hN : 2 ≤ N) (g : ℂ) (a : ℝ) :
    Commute (angularCalogeroHam (N := N) g) (mulOp (rPowFun hN a ℂ)) := by
  have hL (i j : Fin N) : Commute (dunklAngMom (N := N) g i j) (mulOp (rPowFun hN a ℂ)) := by
    rw [Commute, SemiconjBy]; ext f x; simp only [mul_apply_eq_comp, mulOp_apply,
      dunklAngMom_eq_coord_dunkl, LinearMap.smul_apply, LinearMap.sub_apply, coordMulOp_apply,
      dunklOp_mul_of_symm_left _ _ (swapOp_rPowFun hN a), partialDerivOp_rPowFun, smul_mul_assoc,
      smul_apply, sub_apply, add_apply,
      mul_apply]; ring
  rw [angularCalogeroHam_def, dunklAngMomSq_def]
  refine (Commute.sum_left _ _ _ fun p _ ↦ (hL p.1 p.2).pow_left 2).add_left ?_
  have hS : Commute (exchangeSum (N := N) ℂ g) (mulOp (rPowFun hN a ℂ)) := by
    rw [Commute, SemiconjBy]; ext f x; simp [mul_apply_eq_comp, mulOp_apply,
      exchangeSum_mul_of_symm_left g (swapOp_rPowFun hN a)]
  exact hS.mul_left (hS.sub_left (Commute.smul_left (Commute.one_left _) _))
/-- Radial similarity separation `r^{(N - 1)/2} H r^{-(N - 1)/2}` (Eq. `\eqref{Hshift}`). -/
theorem calogeroHam_radial_similarity (hN : 2 ≤ N) (g : ℂ) :
    mulOp (rPowFun hN (((N : ℝ) - 1) / 2) ℂ) * calogeroHam (N := N) ℂ g *
        mulOp (rPowFun hN (-(((N : ℝ) - 1) / 2)) ℂ) =
      -(1 / 2 : ℂ) • radialFirstDerivOp hN ℂ ^ 2 + (1 / 2 : ℂ) • mulOp (rSqFun ℂ) +
        (1 / 2 : ℂ) • (mulOp (rPowFun hN (-2) ℂ) *
          (angularCalogeroHam g + (radialShiftConst N : ℂ) • 1)) := by
  set c : ℝ := ((N : ℝ) - 1) / 2; set D := radialDerivOp (N := N) ℂ
  set U := mulOp (rPowFun hN c ℂ); set V := mulOp (rPowFun hN (-c) ℂ)
  have hUV : U * V = 1 := by
    rw [← mulOp_mul, ← rPowFun_add, add_neg_cancel, rPowFun_zero, mulOp_one]
  have hH_eq : calogeroHam (N := N) ℂ g = (1 / 2 : ℂ) • (mulOp (rSqFun ℂ) +
      mulOp (rPowFun hN (-2) ℂ) * (angularCalogeroHam g - D * (D + ((N : ℂ) - 2) • 1))) := by
    rw [calogeroHam_def, ← mulOp_rSqFun, sub_eq_add_neg]; congr 1
    rw [mul_sub, angularCalogeroHam_eq_radial, mul_add, neg_mul, mul_neg, ← mul_assoc,
      ← mulOp_mul, ← rPowFun_two hN, rPowFun_neg_mul, mulOp_one, one_mul]; abel
  have hDV : D * V = V * (D - (c : ℂ) • 1) := by
    simpa [D, V, sub_eq_add_neg] using radialDerivOp_comm_rPowFun (K := ℂ) hN (-c)
  have hDD : U * (D * (D + ((N : ℂ) - 2) • 1)) * V =
      (D - 1) * D - (radialShiftConst N : ℂ) • 1 := by
    rw [mul_assoc U, mul_assoc D, add_mul, hDV,
      show ((N : ℂ) - 2) • 1 * V = V * ((N : ℂ) - 2) • 1 by simp,
      ← mul_add, sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul,
      show -(c : ℂ) + ((N : ℂ) - 2) = c - 1 by simp only [c]; push_cast; ring,
      ← mul_assoc D, hDV, ← mul_assoc U, ← mul_assoc U, hUV, one_mul, sub_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
    rw [show ((c : ℂ) - 1) * c = radialShiftConst N by
        rw [radialShiftConst_def]; simp only [c]; push_cast; ring,
      sub_smul, one_smul, sub_mul, one_mul]; abel
  rw [hH_eq, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mulOp_comm (rPowFun hN c ℂ),
    mul_assoc (mulOp (rSqFun ℂ)), hUV, mul_one, ← mul_assoc U,
    mulOp_comm (rPowFun hN c ℂ) (rPowFun hN (-2) ℂ), mul_assoc (mulOp (rPowFun hN (-2) ℂ)),
    mul_assoc (mulOp (rPowFun hN (-2) ℂ)), mul_sub, sub_mul,
    ← (commute_angularCalogeroHam_rPowFun hN g c).eq, mul_assoc (angularCalogeroHam g), hUV,
    mul_one, hDD, mul_sub, mul_sub, ← radialFirstDerivOp_sq, mul_add]
  simp only [smul_add, smul_sub, neg_smul]; abel
/-- Radial 1D singular oscillator Hamiltonian (`\eqref{Hshift}` on an `\mathcal{E}_\beta`
eigenspace). -/
def singularOscillatorHam (hN : 2 ≤ N) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (β : ℝ) : ConfigOp N K :=
  -(1 / 2 : K) • radialFirstDerivOp hN K ^ 2 + (1 / 2 : K) • mulOp (rSqFun K) +
    algebraMap ℝ K ((β ^ 2 - 1 / 4) / 2) • mulOp (rPowFun hN (-2) K)
theorem singularOscillatorHam_def (hN : 2 ≤ N) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (β : ℝ) : singularOscillatorHam hN K β = -(1 / 2 : K) •
      radialFirstDerivOp hN K ^ 2 + (1 / 2 : K) • mulOp (rSqFun K) +
      algebraMap ℝ K ((β ^ 2 - 1 / 4) / 2) • mulOp (rPowFun hN (-2) K) := by rfl
@[simp] theorem singularOscillatorHam_apply (hN : 2 ≤ N) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (β : ℝ) (f : SmoothConfigFun N K) :
    singularOscillatorHam hN K β f = -(1 / 2 : K) • (radialFirstDerivOp hN K ^ 2) f +
      (1 / 2 : K) • (rSqFun K * f) + algebraMap ℝ K ((β ^ 2 - 1 / 4) / 2) •
      (rPowFun hN (-2) K * f) := by simp [singularOscillatorHam_def]
private lemma radialDerivOp_gaussian_rPow_compRSq (hN : 2 ≤ N) {K : Type*}
    [NormedField K] [NormedAlgebra ℝ K] (a : ℝ) (P : Polynomial K) :
    radialDerivOp K (gaussianFun K * rPowFun hN a K * compRSqFun P) = gaussianFun K *
      rPowFun hN a K * compRSqFun (C 2 * (X * P.derivative) + (C (algebraMap ℝ K a) - X) * P)
    := by
  rw [radialDerivOp_mul, radialDerivOp_mul, radialDerivOp_gaussianFun, radialDerivOp_rPowFun,
    radialDerivOp_compRSqFun]
  simp only [compRSqFun_def, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.smul_def, map_ofNat]; ring
private lemma singularOscillator_poly_ode {K : Type*} [Field K] [CharZero K] (β k_s a : K)
    (ha : a = β + 1 / 2) (P : Polynomial K) (hode : X * P.derivative.derivative +
      (C (β + 1) - X) * P.derivative + C k_s * P = 0) :
    let Q := C 2 * (X * P.derivative) + (C a - X) * P;
    let R := C 2 * (X * Q.derivative) + (C (a - 1) - X) * Q;
    -(1 / 2 : K) • R + (1 / 2 : K) • (X ^ 2 * P) + C ((β ^ 2 - 1 / 4) / 2) * P =
      X * (C (β + 2 * k_s + 1) * P) := by
  intro Q R; subst ha
  have hQ2 : C (2 : K) * Q = C 4 * (X * P.derivative) + (C (2 * β + 1) - C 2 * X) * P := by
    simp only [Q, mul_add, mul_sub, ← mul_assoc]
    rw [show C (2 : K) * C (β + 1 / 2) = C (2 * β + 1) by rw [← map_mul]; congr 1; ring]
    simp only [map_add, map_mul, map_ofNat, map_one]; ring
  have hR4 : C (4 : K) * R = C 4 * (X * (C 2 * Q).derivative) +
      (C (2 * β - 1) - C 2 * X) * (C 2 * Q) := by
    dsimp only [R]; rw [show (C (2 : K) * Q).derivative = C 2 * Q.derivative by simp,
      show 2 * β - 1 = (2 : K) * (β + 1 / 2 - 1) by ring]
    simp only [map_sub, map_mul, map_ofNat, map_one]; ring
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (by norm_num : (8 : K) ≠ 0))
  simp only [Algebra.smul_def, Polynomial.algebraMap_eq, mul_add, ← mul_assoc, ← map_mul]
  rw [show (8 : K) * -(1 / 2 : K) = -4 by norm_num, show (8 : K) * (1 / 2 : K) = 4 by norm_num,
    show (8 : K) * ((β ^ 2 - 1 / 4) / 2) = 4 * β ^ 2 - 1 by ring,
    show C (-4 : K) = -C 4 by rw [map_neg, map_ofNat], neg_mul, hR4, hQ2]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_X, one_mul]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at hode ⊢
  linear_combination (norm := ring) (-16 * X) * hode
/-- Radial eigenfunction equation for `singularOscillatorHam` (Eq. `\eqref{Ek}`). -/
theorem singularOscillatorHam_radialWavefun (hN : 2 ≤ N) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (β : ℝ) (k : ℕ) :
    let ψ : SmoothConfigFun N K := gaussianFun K * rPowFun hN (β + 1 / 2) K *
      compRSqFun ((Polynomial.genLaguerre ℝ β k).map (algebraMap ℝ K));
    singularOscillatorHam hN K β ψ = algebraMap ℝ K (β + 2 * k + 1) • ψ := by
  intro ψ; let _ := charZero_K K; set a : ℝ := β + 1 / 2; set βK : K := algebraMap ℝ K β
  set P := Polynomial.genLaguerre K βK k; set ψ₀ := gaussianFun K * rPowFun hN a K
  dsimp only [ψ]; rw [Polynomial.map_genLaguerre (algebraMap ℝ K) β k]
  set Q := C 2 * (X * P.derivative) + (C (algebraMap ℝ K a) - X) * P
  set R := C 2 * (X * Q.derivative) + (C (algebraMap ℝ K a - 1) - X) * Q
  have hD2 : (((radialDerivOp (N := N) K - 1) * radialDerivOp K : ConfigOp N K))
      (ψ₀ * compRSqFun P) = ψ₀ * compRSqFun R := by
    rw [mul_apply_eq_comp, radialDerivOp_gaussian_rPow_compRSq hN a P, LinearMap.sub_apply,
      one_apply_eq_self, radialDerivOp_gaussian_rPow_compRSq hN a Q]
    simp only [R, Q, compRSqFun_def, map_add, map_mul, map_sub, Polynomial.aeval_C, map_one]; ring
  have hc : -(1 / 2 : K) • compRSqFun (N := N) R + (1 / 2 : K) • (rSqFun K ^ 2 * compRSqFun P) +
      algebraMap ℝ K ((β ^ 2 - 1 / 4) / 2) • compRSqFun P =
      rSqFun K * (algebraMap ℝ K (β + 2 * k + 1) • compRSqFun P) := by
    simpa only [R, Q, compRSqFun_def, map_add, map_sub, map_mul, map_pow, map_div₀, map_natCast,
      map_one, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.smul_def, Polynomial.algebraMap_eq,
      βK, map_ofNat] using congrArg (compRSqFun (N := N) (K := K)) (singularOscillator_poly_ode
        βK (k : K) (algebraMap ℝ K a) (by simp [a, βK, map_ofNat]) P
        (Polynomial.genLaguerre_ode K βK k))
  have hmul := congrArg ((rPowFun hN (-2) K * ψ₀) * ·) hc
  rw [singularOscillatorHam_apply, radialFirstDerivOp_sq, mul_apply_eq_comp, mulOp_apply, hD2]
  simp only [Algebra.smul_def, map_neg] at hmul ⊢
  linear_combination (norm := ring) hmul + (-(algebraMap K (SmoothConfigFun N K) (1 / 2 : K) *
    (ψ₀ * rSqFun K * compRSqFun P)) + algebraMap K (SmoothConfigFun N K)
    (algebraMap ℝ K (β + 2 * k + 1)) * (ψ₀ * compRSqFun P)) *
    (by rw [← rPowFun_two hN (K := K), rPowFun_neg_mul] :
      (rPowFun hN (-2) K * rSqFun K : SmoothConfigFun N K) = 1)
/-- Classical 1D singular oscillator ODE on `(0, ∞)` (Eq. `\eqref{Ek}`). -/
theorem singularOscillator_1d_ode (β : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    let ψ : ℝ → ℝ := fun t ↦
      Real.exp (-t ^ 2 / 2) * t ^ (β + 1 / 2) * (Polynomial.genLaguerre ℝ β k).eval (t ^ 2);
    -(1 / 2 : ℝ) * deriv (deriv ψ) r + (1 / 2 : ℝ) * r ^ 2 * ψ r +
        ((β ^ 2 - 1 / 4) / (2 * r ^ 2)) * ψ r = (β + 2 * k + 1) * ψ r := by
  intro ψ; set a : ℝ := β + 1 / 2; set P := Polynomial.genLaguerre ℝ β k
  set Q := C 2 * (X * P.derivative) + (C a - X) * P
  set R := C 2 * (X * Q.derivative) + (C (a - 1) - X) * Q
  have hstep (b : ℝ) (S : Polynomial ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (fun s ↦ Real.exp
      (-s ^ 2 / 2) * s ^ b * S.eval (s ^ 2)) (Real.exp (-t ^ 2 / 2) * t ^ (b - 1) *
      (C 2 * (X * S.derivative) + (C b - X) * S).eval (t ^ 2)) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t :=
      (((hasDerivAt_pow 2 t).neg.div_const 2).exp).congr_deriv (by simp; ring)
    have hpoly : HasDerivAt (fun s ↦ S.eval (s ^ 2)) (2 * t * S.derivative.eval (t ^ 2)) t := by
      simpa [Function.comp_def, mul_comm] using (S.hasDerivAt (t ^ 2)).comp t (hasDerivAt_pow 2 t)
    convert (hexp.mul (Real.hasDerivAt_rpow_const (Or.inl ht.ne'))).mul hpoly using 1
    dsimp only [Pi.mul_apply]; rw [Real.rpow_sub_one ht.ne']
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X]; field_simp; ring
  have hd2 : HasDerivAt (deriv ψ) (Real.exp (-r ^ 2 / 2) * r ^ (a - 2) * R.eval (r ^ 2)) r := by
    simpa [R, show a - 1 - 1 = a - 2 by ring] using (hstep (a - 1) Q hr).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hr) fun _ ht ↦ (hstep a P ht).deriv)
  have hpoly := congrArg (Polynomial.eval (r ^ 2)) (singularOscillator_poly_ode β (k : ℝ) a rfl P
    (Polynomial.genLaguerre_ode ℝ β k))
  set w := Real.exp (-r ^ 2 / 2) * r ^ (a - 2); rw [hd2.deriv]; dsimp only [ψ]
  rw [show r ^ (β + 1 / 2) = r ^ 2 * r ^ (a - 2) by
        rw [← Real.rpow_two, ← Real.rpow_add hr]; congr 1; simp only [a]; ring,
    div_eq_mul_inv ((β ^ 2 - 1 / 4) : ℝ), mul_inv]
  simp only [R, Q, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hpoly ⊢
  linear_combination w * hpoly + (w * P.eval (r ^ 2) * ((β ^ 2 - 1 / 4) / 2)) *
    mul_inv_cancel₀ (pow_ne_zero 2 hr.ne')
end AngularEigenstatesAndRadialSimilarity

section SphericalWavefunctionsAndSpectra
variable {N : ℕ}
/-- Nonsymmetric spherical-coordinate Calogero eigenfunction `\Psi_{{\bf n}, k}`
(Eqs. `\eqref{psik}`, `\eqref{psik'}`). -/
def sphericalWavefun (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) (k : ℕ) : SmoothConfigFun N K :=
  gaussianFun K * compRSqFun ((Polynomial.genLaguerre ℝ (deformedBeta N g n) k).map
    (algebraMap ℝ K)) * (vandermondeFun g K * deformedHarmonicPoly hN g K n)
theorem sphericalWavefun_def (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) (k : ℕ) : sphericalWavefun hN g K n k = gaussianFun K *
      compRSqFun ((Polynomial.genLaguerre ℝ (deformedBeta N g n) k).map (algebraMap ℝ K)) *
      (vandermondeFun g K * deformedHarmonicPoly hN g K n) := by rfl
@[simp] theorem sphericalWavefun_apply (hN : 2 ≤ N) (g : ℝ) {K : Type*}
    [NormedField K] [NormedAlgebra ℝ K] (n : Fin N → ℕ) (k : ℕ) (x : configSpace N) :
    sphericalWavefun hN g K n k x = gaussianFun K x * compRSqFun ((Polynomial.genLaguerre ℝ
      (deformedBeta N g n) k).map (algebraMap ℝ K)) x *
      (vandermondeFun g K x * deformedHarmonicPoly hN g K n x) := by
  change sphericalWavefun hN g K n k (⟨x.1, x.2⟩ : configOpens N) =
    gaussianFun K (⟨x.1, x.2⟩ : configOpens N) * compRSqFun ((Polynomial.genLaguerre ℝ
      (deformedBeta N g n) k).map (algebraMap ℝ K)) (⟨x.1, x.2⟩ : configOpens N) *
    (vandermondeFun g K (⟨x.1, x.2⟩ : configOpens N) *
      deformedHarmonicPoly hN g K n (⟨x.1, x.2⟩ : configOpens N))
  generalize (⟨x.1, x.2⟩ : configOpens N) = y
  simp [sphericalWavefun_def]
theorem sphericalWavefun_eq_genLaguerre (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] [CharZero K] (n : Fin N → ℕ) (k : ℕ) :
    sphericalWavefun hN g K n k = gaussianFun K * compRSqFun (Polynomial.genLaguerre K
      (algebraMap ℝ K (deformedBeta N g n)) k) *
      (vandermondeFun g K * deformedHarmonicPoly hN g K n) := by
  rw [sphericalWavefun_def, Polynomial.map_genLaguerre]
theorem sphericalWavefun_zero (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) : sphericalWavefun hN g K n 0 =
      gaussianFun K * (vandermondeFun g K * deformedHarmonicPoly hN g K n) := by
  rw [sphericalWavefun_def, Polynomial.genLaguerre_zero, Polynomial.map_one, compRSqFun_def,
    map_one, mul_one]
theorem sphericalWavefun_eq_unitSphere (hN : 2 ≤ N) (g : ℝ) {K : Type*}
    [NormedField K] [NormedAlgebra ℝ K] (n : Fin N → ℕ) (k : ℕ) (x : configSpace N) :
    sphericalWavefun hN g K n k x =
      gaussianFun K x * rPowFun hN (deformedBeta N g n - (N : ℝ) / 2 + 1) K x * compRSqFun
        ((Polynomial.genLaguerre ℝ (deformedBeta N g n) k).map (algebraMap ℝ K)) x *
        (vandermondeFun g K (unitSpherePoint hN x) *
          deformedHarmonicPoly hN g K n (unitSpherePoint hN x)) := by
  change sphericalWavefun hN g K n k (⟨x.1, x.2⟩ : configOpens N) =
    gaussianFun K (⟨x.1, x.2⟩ : configOpens N) *
      rPowFun hN (deformedBeta N g n - (N : ℝ) / 2 + 1) K (⟨x.1, x.2⟩ : configOpens N) *
      compRSqFun ((Polynomial.genLaguerre ℝ (deformedBeta N g n) k).map (algebraMap ℝ K))
        (⟨x.1, x.2⟩ : configOpens N) *
      (vandermondeFun g K (unitSpherePoint hN (⟨x.1, x.2⟩ : configOpens N)) *
        deformedHarmonicPoly hN g K n (unitSpherePoint hN (⟨x.1, x.2⟩ : configOpens N)))
  generalize (⟨x.1, x.2⟩ : configOpens N) = y
  simp only [sphericalWavefun_def, mul_apply]
  rw [vandermonde_mul_deformedHarmonic_unitSpherePoint]
  ring
theorem sphericalWavefun_linearDep (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) (k : ℕ) :
    ∑ i : Fin N, sphericalWavefun hN g K (n + Pi.single i 2) k = 0 := by
  simp_rw [sphericalWavefun_def, show ∀ i : Fin N, deformedBeta N g (n + Pi.single i 2) =
    deformedBeta N g n + 2 by intro i; simp [deformedBeta_def, Pi.single_apply,
      Finset.sum_add_distrib]; ring, ← mul_assoc, ← Finset.mul_sum,
    deformedHarmonicPoly_linearDep, mul_zero]
/-- Bosonic symmetric spherical Calogero eigenfunction `\Psi_{\bf k}^{\mathrm{sym}}`
(Eq. `\eqref{psisym}`). -/
def symSphericalWavefun (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) : SmoothConfigFun N K :=
  gaussianFun K * compRSqFun ((Polynomial.genLaguerre ℝ (symDeformedAlpha N g k)
    (k ⟨1, by omega⟩)).map (algebraMap ℝ K)) *
    (vandermondeFun g K * symDeformedHarmonicPoly hN g K k)
theorem symSphericalWavefun_def (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) : symSphericalWavefun hN g K k = gaussianFun K *
      compRSqFun ((Polynomial.genLaguerre ℝ (symDeformedAlpha N g k) (k ⟨1, by omega⟩)).map
        (algebraMap ℝ K)) * (vandermondeFun g K * symDeformedHarmonicPoly hN g K k) := by rfl
@[simp] theorem symSphericalWavefun_apply (hN : 2 ≤ N) (g : ℝ) {K : Type*}
    [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ) (x : configSpace N) :
    symSphericalWavefun hN g K k x = gaussianFun K x * compRSqFun ((Polynomial.genLaguerre ℝ
      (symDeformedAlpha N g k) (k ⟨1, by omega⟩)).map (algebraMap ℝ K)) x *
      (vandermondeFun g K x * symDeformedHarmonicPoly hN g K k x) := by
  change symSphericalWavefun hN g K k (⟨x.1, x.2⟩ : configOpens N) =
    gaussianFun K (⟨x.1, x.2⟩ : configOpens N) * compRSqFun ((Polynomial.genLaguerre ℝ
      (symDeformedAlpha N g k) (k ⟨1, by omega⟩)).map (algebraMap ℝ K))
      (⟨x.1, x.2⟩ : configOpens N) *
    (vandermondeFun g K (⟨x.1, x.2⟩ : configOpens N) *
      symDeformedHarmonicPoly hN g K k (⟨x.1, x.2⟩ : configOpens N))
  generalize (⟨x.1, x.2⟩ : configOpens N) = y
  simp [symSphericalWavefun_def]
theorem symSphericalWavefun_eq_genLaguerre (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] [CharZero K] (k : Fin N → ℕ) :
    symSphericalWavefun hN g K k = gaussianFun K * compRSqFun (Polynomial.genLaguerre K
      (algebraMap ℝ K (symDeformedAlpha N g k)) (k ⟨1, by omega⟩)) *
      (vandermondeFun g K * symDeformedHarmonicPoly hN g K k) := by
  rw [symSphericalWavefun_def, Polynomial.map_genLaguerre]
theorem symSphericalWavefun_eq_unitSphere (hN : 2 ≤ N) (g : ℝ) {K : Type*}
    [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ) (x : configSpace N) :
    symSphericalWavefun hN g K k x =
      gaussianFun K x * rPowFun hN (symDeformedAlpha N g k - (N : ℝ) / 2 + 1) K x * compRSqFun
        ((Polynomial.genLaguerre ℝ (symDeformedAlpha N g k) (k ⟨1, by omega⟩)).map
          (algebraMap ℝ K)) x * (vandermondeFun g K (unitSpherePoint hN x) *
          symDeformedHarmonicPoly hN g K k (unitSpherePoint hN x)) := by
  change symSphericalWavefun hN g K k (⟨x.1, x.2⟩ : configOpens N) =
    gaussianFun K (⟨x.1, x.2⟩ : configOpens N) *
      rPowFun hN (symDeformedAlpha N g k - (N : ℝ) / 2 + 1) K (⟨x.1, x.2⟩ : configOpens N) *
      compRSqFun ((Polynomial.genLaguerre ℝ (symDeformedAlpha N g k) (k ⟨1, by omega⟩)).map
        (algebraMap ℝ K)) (⟨x.1, x.2⟩ : configOpens N) *
      (vandermondeFun g K (unitSpherePoint hN (⟨x.1, x.2⟩ : configOpens N)) *
        symDeformedHarmonicPoly hN g K k (unitSpherePoint hN (⟨x.1, x.2⟩ : configOpens N)))
  generalize (⟨x.1, x.2⟩ : configOpens N) = y
  simp only [symSphericalWavefun_def, mul_apply]
  rw [vandermonde_mul_symDeformedHarmonic_unitSpherePoint]
  ring
theorem symSphericalWavefun_zero (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] : symSphericalWavefun hN g K 0 = groundState g K := by
  rw [symSphericalWavefun_def, Pi.zero_apply, Polynomial.genLaguerre_zero, Polynomial.map_one,
    compRSqFun_def, map_one, mul_one, symDeformedHarmonicPoly_zero, mul_one, groundState_def]
theorem permOp_symSphericalWavefun (hN : 2 ≤ N) (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (σ : Equiv.Perm (Fin N)) (k : Fin N → ℕ) :
    permOp K σ (symSphericalWavefun hN g K k) = symSphericalWavefun hN g K k := by
  rw [symSphericalWavefun_def, permOp_mul_apply, permOp_mul_apply, permOp_mul_apply,
    permOp_gaussianFun, permOp_compRSqFun, permOp_vandermondeFun, permOp_symDeformedHarmonicPoly]
theorem swapOp_symSphericalWavefun (hN : 2 ≤ N) (g : ℝ) {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (a b : Fin N) (k : Fin N → ℕ) :
    swapOp K a b (symSphericalWavefun hN g K k) = symSphericalWavefun hN g K k := by
  rw [symSphericalWavefun_def, swapOp_mul_apply, swapOp_mul_apply, swapOp_mul_apply,
    swapOp_gaussianFun, swapOp_compRSqFun, swapOp_vandermondeFun, swapOp_symDeformedHarmonicPoly]
theorem symDeformedAlpha_update_one (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ) (m : ℕ) :
    symDeformedAlpha N g (Function.update k ⟨1, by omega⟩ m) = symDeformedAlpha N g k := by
  rw [symDeformedAlpha_def, symDeformedAlpha_def]; congr 2; exact Finset.sum_congr rfl fun l hl ↦
    by rw [Function.update_of_ne fun h ↦ (Finset.mem_filter.mp hl).2 (by simp [h])]
theorem symDeformedHarmonicPoly_update_one (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ) (m : ℕ) :
    symDeformedHarmonicPoly hN g K (Function.update k ⟨1, by omega⟩ m) =
      symDeformedHarmonicPoly hN g K k := by
  have hup : ∀ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1),
      Function.update k ⟨1, by omega⟩ m l = k l := fun l hl ↦
    Function.update_of_ne (fun h ↦ (Finset.mem_filter.mp hl).2 (by simp [h])) m k
  rw [symDeformedHarmonicPoly_def, symDeformedHarmonicPoly_def,
    Finset.sum_congr rfl fun l hl ↦ by rw [hup l hl]]; congr 2
  exact Finset.noncommProd_congr rfl (fun l hl ↦ by rw [hup l hl]) _

section RadialHarmonicAction
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma smul_gaussian_compRSq_mul (c : K) (P : Polynomial K) (u : SmoothConfigFun N K) :
    c • (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun (C c * P) * u := by
  simp only [compRSqFun_def, map_mul, Polynomial.aeval_C, Algebra.smul_def]; ring
private lemma add_gaussian_compRSq_mul (P Q : Polynomial K) (u : SmoothConfigFun N K) :
    gaussianFun K * compRSqFun P * u + gaussianFun K * compRSqFun Q * u =
      gaussianFun K * compRSqFun (P + Q) * u := by simp only [compRSqFun_def, map_add]; ring
private lemma sub_gaussian_compRSq_mul (P Q : Polynomial K) (u : SmoothConfigFun N K) :
    gaussianFun K * compRSqFun P * u - gaussianFun K * compRSqFun Q * u =
      gaussianFun K * compRSqFun (P - Q) * u := by simp only [compRSqFun_def, map_sub]; ring
private lemma rSq_gaussian_compRSq_mul (P : Polynomial K) (u : SmoothConfigFun N K) :
    rSqFun K * (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun (X * P) * u := by
  simp only [compRSqFun_def, map_mul, Polynomial.aeval_X]; ring
private lemma swapOp_gaussian_compRSq (P : Polynomial K) (a b : Fin N) : swapOp K a b
    (gaussianFun K * compRSqFun (N := N) P) = gaussianFun K * compRSqFun P := by
  rw [swapOp_mul_apply, swapOp_gaussianFun, swapOp_compRSqFun]
private lemma partialDerivOp_gaussian_compRSq (P : Polynomial K) (i : Fin N) :
    partialDerivOp (N := N) i (gaussianFun K * compRSqFun P) =
      coordFun K i * (gaussianFun K * compRSqFun (C 2 * P.derivative - P)) := by
  rw [partialDerivOp_mul, partialDerivOp_gaussianFun, partialDerivOp_compRSqFun]
  simp only [compRSqFun_def, map_sub, map_mul, Algebra.smul_def, map_ofNat]; ring
private lemma C_two_mul_half : C (2 : K) * C (1 / 2 : K) = 1 := by
  rw [← map_mul, two_mul_half_K, map_one]
private lemma gaussian_compRSq_eq_of_two_mul {u : SmoothConfigFun N K} {P Q : Polynomial K}
    (h : C (2 : K) * P = C (2 : K) * Q) :
    gaussianFun K * compRSqFun P * u = gaussianFun K * compRSqFun Q * u := by
  rw [mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (two_ne_zero_K K)) h]
/-- Dunkl Laplacian action `\sum_i \nabla_i^2` on `e^{-r^2/2} P(r^2) u` for harmonic `u`. -/
theorem sum_dunklOp_sq_gaussian_compRSq_mul (g βK : K) (P : Polynomial K)
    {u : SmoothConfigFun N K} (hu_rad : radialDerivOp K u = (βK - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K g i ^ 2) u = 0) :
    (∑ i : Fin N, dunklOp K g i ^ 2) (gaussianFun K * compRSqFun P * u) = gaussianFun K *
      compRSqFun (Polynomial.C 4 * (Polynomial.X * P.derivative.derivative +
        (Polynomial.C (βK + 1) - Polynomial.X) * P.derivative) +
        (Polynomial.X - Polynomial.C (2 * (βK + 1))) * P) * u := by
  let S1 := C 2 * P.derivative - P; let S2 := C 2 * S1.derivative - S1
  let ψ := gaussianFun K * compRSqFun (N := N) S1; set u0 := gaussianFun K * compRSqFun (N := N) P
  have hsq (i : Fin N) : (dunklOp K g i ^ 2) (u0 * u) = coordFun K i *
      (coordFun K i * (gaussianFun K * compRSqFun S2) * u) + exchangeMat K g i i (ψ * u) +
      (2 : K) • (coordFun K i * (ψ * dunklOp K g i u)) + u0 * (dunklOp K g i ^ 2) u := by
    rw [dunklOp_sq_symm_mul g i (swapOp_gaussian_compRSq P) (swapOp_gaussian_compRSq S1)
      (partialDerivOp_gaussian_compRSq P i) u, partialDerivOp_gaussian_compRSq S1 i, two_smul K]
    simp only [mul_add]; abel
  have h1 : ∑ i : Fin N, coordFun K i * (coordFun K i * (gaussianFun K * compRSqFun S2) * u) =
      gaussianFun K * compRSqFun (X * S2) * u := by
    simp_rw [mul_assoc (coordFun K _) (gaussianFun K * compRSqFun S2) u,
      ← mul_assoc (coordFun K _), ← Finset.sum_mul, ← rSqFun_def, compRSqFun_def, map_mul,
      Polynomial.aeval_X]; ring
  have h23 : ∑ i : Fin N, exchangeMat K g i i (ψ * u) + ∑ i : Fin N,
      (2 : K) • (coordFun K i * (ψ * dunklOp K g i u)) = (2 * (βK + 1)) • (ψ * u) := by
    rw [← LinearMap.sum_apply, sum_exchangeMat_self, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, one_apply_eq_self, exchangeSum_mul_of_symm_left g
      (swapOp_gaussian_compRSq S1) u]
    simp_rw [mul_left_comm (coordFun K _) ψ, ← coordMulOp_apply,
      ← mul_apply_eq_comp (coordMulOp K _), ← Finset.smul_sum, ← Finset.mul_sum,
      ← LinearMap.sum_apply, sum_coordMulOp_mul_dunklOp, LinearMap.add_apply, hu_rad, mul_add,
      smul_add]; dsimp only [ψ]; rw [sub_add_add_cancel, mul_smul_comm, smul_smul, ← add_smul]
    congr 1; field_simp [two_ne_zero_K K]; ring
  rw [LinearMap.sum_apply]; simp_rw [hsq, Finset.sum_add_distrib]
  rw [h1, show ∑ i : Fin N, u0 * (dunklOp K g i ^ 2) u = 0 by
      rw [← Finset.mul_sum, ← LinearMap.sum_apply, hu_harm, mul_zero], add_zero, add_assoc, h23,
    smul_gaussian_compRSq_mul, add_gaussian_compRSq_mul]; congr 3
  dsimp only [S2]; rw [show S1.derivative = C 2 * P.derivative.derivative - P.derivative by
    simp [S1]]; simp only [S1, map_add, map_mul, map_ofNat, map_one]; ring
/-- Calogero Hamiltonian action on radial Laguerre-harmonic products `e^{-r^2/2} P(r^2) u`. -/
theorem calogeroHam_gaussian_compRSq_mul (g βK : K) (P : Polynomial K) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (βK - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K g i ^ 2) u = 0) : calogeroHam (N := N) K g
      (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun (-Polynomial.C 2 *
        (Polynomial.X * P.derivative.derivative + (Polynomial.C (βK + 1) - Polynomial.X) *
        P.derivative) + Polynomial.C (βK + 1) * P) * u := by
  rw [calogeroHam_def, LinearMap.smul_apply, LinearMap.sub_apply, ← mulOp_rSqFun, mulOp_apply,
    rSq_gaussian_compRSq_mul, sum_dunklOp_sq_gaussian_compRSq_mul g βK P hu_rad hu_harm,
    sub_gaussian_compRSq_mul, smul_gaussian_compRSq_mul]; refine gaussian_compRSq_eq_of_two_mul ?_
  simp only [mul_sub, mul_add, ← mul_assoc, C_two_mul_half (K := K), one_mul]
  simp only [map_add, map_mul, map_ofNat, map_one]; ring
/-- Conformal Cartan `K_3` action on `e^{-r^2/2} P(r^2) u`. -/
theorem conformalK3_gaussian_compRSq_mul (g βK : K) (P : Polynomial K) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (βK - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K g i ^ 2) u = 0) : conformalK3 (N := N) K g
      (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun (-(Polynomial.X *
        P.derivative.derivative + (Polynomial.C (βK + 1) - Polynomial.X) * P.derivative) +
        Polynomial.C ((βK + 1) / 2) * P) * u := by
  rw [conformalK3_apply, calogeroHam_gaussian_compRSq_mul g βK P hu_rad hu_harm,
    smul_gaussian_compRSq_mul]; refine gaussian_compRSq_eq_of_two_mul ?_
  simp only [mul_add, ← mul_assoc, C_two_mul_half (K := K), one_mul, ← map_mul,
    mul_div_cancel₀ _ (two_ne_zero_K K)]; simp only [map_add, map_ofNat, map_one]; ring
/-- Conformal Lorentz `K_1` action on `e^{-r^2/2} P(r^2) u`. -/
theorem conformalK1_gaussian_compRSq_mul (g βK : K) (P : Polynomial K) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (βK - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K g i ^ 2) u = 0) : conformalK1 (N := N) K g
      (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun ((Polynomial.X *
        P.derivative.derivative + (Polynomial.C (βK + 1) - Polynomial.X) * P.derivative) +
        Polynomial.C (1 / 2 : K) * (Polynomial.X - Polynomial.C (βK + 1)) * P) * u := by
  rw [conformalK1_eq_radial, LinearMap.smul_apply, LinearMap.sub_apply, mulOp_apply,
    rSq_gaussian_compRSq_mul, calogeroHam_gaussian_compRSq_mul g βK P hu_rad hu_harm,
    sub_gaussian_compRSq_mul, smul_gaussian_compRSq_mul]; refine gaussian_compRSq_eq_of_two_mul ?_
  simp only [mul_sub, mul_add, ← mul_assoc, C_two_mul_half (K := K), one_mul]
  simp only [map_add, map_ofNat, map_one]; ring
/-- Conformal Lorentz `K_2` action on `e^{-r^2/2} P(r^2) u`. -/
theorem conformalK2_gaussian_compRSq_mul (g βK : K) (P : Polynomial K) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (βK - (N : K) / 2 + 1) • u) : conformalK2 (N := N) K g
      (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun (-(Polynomial.X *
        P.derivative) + Polynomial.C (1 / 2 : K) * (Polynomial.X - Polynomial.C (βK + 1)) * P) *
      u := by
  have hrad : radialDerivOp K (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun
      (C 2 * (X * P.derivative) + (C (βK - (N : K) / 2 + 1) - X) * P) * u := by
    rw [radialDerivOp_mul, radialDerivOp_mul, radialDerivOp_gaussianFun, radialDerivOp_compRSqFun,
      hu_rad]; simp only [compRSqFun_def, map_add, map_mul, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.smul_def, map_ofNat]; ring
  rw [conformalK2_eq_radial, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    one_apply_eq_self, hrad, smul_gaussian_compRSq_mul, smul_gaussian_compRSq_mul,
    sub_gaussian_compRSq_mul]; refine gaussian_compRSq_eq_of_two_mul ?_
  simp only [map_neg, mul_neg, mul_sub, mul_add, ← mul_assoc, C_two_mul_half (K := K), one_mul,
    show C (2 : K) * C ((N : K) / 4) = C ((N : K) / 2) by
      let _ := charZero_K K; rw [← map_mul]; congr 1; field_simp; ring]
  simp only [map_sub, map_add, map_ofNat, map_one]; ring
/-- Conformal raising `K_+` action on `e^{-r^2/2} P(r^2) u`. -/
theorem conformalKPlus_gaussian_compRSq_mul (g βK : K) (P : Polynomial K)
    {u : SmoothConfigFun N K} (hu_rad : radialDerivOp K u = (βK - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K g i ^ 2) u = 0) : conformalKPlus (N := N) K g
      (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun ((Polynomial.X *
        P.derivative.derivative + (Polynomial.C (βK + 1) - Polynomial.X) * P.derivative) -
        Polynomial.X * P.derivative + (Polynomial.X - Polynomial.C (βK + 1)) * P) * u := by
  rw [conformalKPlus_eq_add, LinearMap.add_apply, conformalK1_gaussian_compRSq_mul g βK P hu_rad
    hu_harm, conformalK2_gaussian_compRSq_mul g βK P hu_rad, add_gaussian_compRSq_mul]; congr 3
  linear_combination (norm := ring) ((X - C (βK + 1)) * P) *
    (by rw [← map_add, ← two_mul, two_mul_half_K, map_one] : C (1 / 2 : K) + C (1 / 2 : K) = 1)
/-- Conformal lowering `K_-` action on `e^{-r^2/2} P(r^2) u`. -/
theorem conformalKMinus_gaussian_compRSq_mul (g βK : K) (P : Polynomial K)
    {u : SmoothConfigFun N K} (hu_rad : radialDerivOp K u = (βK - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K g i ^ 2) u = 0) : conformalKMinus (N := N) K g
      (gaussianFun K * compRSqFun P * u) = gaussianFun K * compRSqFun ((Polynomial.X *
        P.derivative.derivative + (Polynomial.C (βK + 1) - Polynomial.X) * P.derivative) +
        Polynomial.X * P.derivative) * u := by
  rw [conformalKMinus_eq_sub, LinearMap.sub_apply, conformalK1_gaussian_compRSq_mul g βK P hu_rad
    hu_harm, conformalK2_gaussian_compRSq_mul g βK P hu_rad, sub_gaussian_compRSq_mul]
  exact congrArg (fun Q : Polynomial K ↦ gaussianFun K * compRSqFun (N := N) Q * u) (by ring)
end RadialHarmonicAction

section HarmonicRadHelpers
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private abbrev lagRad (β : ℝ) (k : ℕ) (u : SmoothConfigFun N K) : SmoothConfigFun N K :=
  gaussianFun K * compRSqFun ((Polynomial.genLaguerre ℝ β k).map (algebraMap ℝ K)) * u
private lemma deformedHarmonic_rad (hN : 2 ≤ N) (g : ℝ) (n : Fin N → ℕ) :
    radialDerivOp K (vandermondeFun g K * deformedHarmonicPoly hN g K n) = (algebraMap ℝ K
      (deformedBeta N g n) - (N : K) / 2 + 1) • (vandermondeFun g K * deformedHarmonicPoly hN g K
      n) := deformedBeta_def N g n ▸ vandermonde_mul_rad g (by
        convert radialDerivOp_deformedHarmonicPoly (K := K) hN g n using 2; push_cast; rfl)
private lemma symDeformedHarmonic_rad (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ) :
    radialDerivOp K (vandermondeFun g K * symDeformedHarmonicPoly hN g K k) = (algebraMap ℝ K
      (symDeformedAlpha N g k) - (N : K) / 2 + 1) • (vandermondeFun g K * symDeformedHarmonicPoly
      hN g K k) := symDeformedAlpha_def N g k ▸ vandermonde_mul_rad g (by
        convert radialDerivOp_symDeformedHarmonicPoly (K := K) hN g k using 2; push_cast; rfl)
private lemma deformedHarmonic_harm (hN : 2 ≤ N) (g : ℝ) (n : Fin N → ℕ) :
    (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2)
      (vandermondeFun g K * deformedHarmonicPoly hN g K n) = 0 :=
  vandermonde_mul_harm g (shiftedLaplacian_deformedHarmonicPoly hN g n)
private lemma symDeformedHarmonic_harm (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ) :
    (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2)
      (vandermondeFun g K * symDeformedHarmonicPoly hN g K k) = 0 :=
  vandermonde_mul_harm g (shiftedLaplacian_symDeformedHarmonicPoly hN g k)
private lemma calogeroHam_genLaguerre (g β : ℝ) (k : ℕ) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (algebraMap ℝ K β - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2) u = 0) :
    calogeroHam (N := N) K (algebraMap ℝ K g) (lagRad β k u) =
      algebraMap ℝ K (β + 2 * k + 1) • lagRad β k u := by
  let _ := charZero_K K; set βK : K := algebraMap ℝ K β; dsimp only [lagRad]
  rw [Polynomial.map_genLaguerre (algebraMap ℝ K), calogeroHam_gaussian_compRSq_mul
    (algebraMap ℝ K g) βK _ hu_rad hu_harm, add_eq_zero_iff_eq_neg.mp
    (Polynomial.genLaguerre_ode K βK k), smul_gaussian_compRSq_mul]; congr 3
  simp only [βK, map_add, map_mul, map_natCast, map_ofNat, map_one]; ring
end HarmonicRadHelpers
private lemma symDeformedAlpha_add_two_k2_add_one (hN : 2 ≤ N) (g : ℝ) (k : Fin N → ℕ) :
    symDeformedAlpha N g k + 2 * (k ⟨1, by omega⟩ : ℝ) + 1 =
      groundEnergy N g + ∑ l : Fin N, (((l.1 + 1) * k l : ℕ) : ℝ) := by
  rw [symDeformedAlpha_def, show Finset.univ.filter (fun l : Fin N ↦ l.1 ≠ 1) =
    Finset.univ.erase ⟨1, by omega⟩ by ext l; simp [Fin.ext_iff],
    ← Finset.add_sum_erase (Finset.univ : Finset (Fin N)) (fun l ↦ (((l.1 + 1) * k l : ℕ) : ℝ))
      (Finset.mem_univ ⟨1, by omega⟩)]
  simp [Nat.cast_mul, Nat.cast_add, mul_comm, one_add_one_eq_two]; ring
/-- Energy eigenvalue equation `H \Psi_{{\bf n}, k} = (\beta + 2k + 1) \Psi_{{\bf n}, k}`. -/
theorem calogeroHam_sphericalWavefun (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (n : Fin N → ℕ) (k : ℕ) : calogeroHam (N := N) K (algebraMap ℝ K g)
      (sphericalWavefun hN g K n k) = algebraMap ℝ K (deformedBeta N g n + 2 * k + 1) •
      sphericalWavefun hN g K n k :=
  calogeroHam_genLaguerre g _ k (deformedHarmonic_rad hN g n) (deformedHarmonic_harm hN g n)
theorem calogeroHam_sphericalWavefun_eq_energy (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (n : Fin N → ℕ) (k : ℕ) :
    calogeroHam (N := N) K (algebraMap ℝ K g) (sphericalWavefun hN g K n k) =
      algebraMap ℝ K (groundEnergy N g + (∑ i : Fin N, (n i : ℝ)) + 2 * k) •
        sphericalWavefun hN g K n k := by
  rw [calogeroHam_sphericalWavefun, deformedBeta_def]; congr 2; ring
/-- Energy eigenvalue equation `H \Psi_{\bf k}^{\mathrm{sym}} =
(\alpha + 2 k_2 + 1) \Psi_{\bf k}^{\mathrm{sym}}`. -/
theorem calogeroHam_symSphericalWavefun (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ) :
    calogeroHam (N := N) K (algebraMap ℝ K g) (symSphericalWavefun hN g K k) =
      algebraMap ℝ K (symDeformedAlpha N g k + 2 * (k ⟨1, by omega⟩ : ℝ) + 1) •
        symSphericalWavefun hN g K k :=
  calogeroHam_genLaguerre g _ _ (symDeformedHarmonic_rad hN g k) (symDeformedHarmonic_harm hN g k)
theorem calogeroHam_symSphericalWavefun_eq_energy (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ) :
    calogeroHam (N := N) K (algebraMap ℝ K g) (symSphericalWavefun hN g K k) =
      algebraMap ℝ K (groundEnergy N g + ∑ l : Fin N, (((l.1 + 1) * k l : ℕ) : ℝ)) •
        symSphericalWavefun hN g K k := by
  rw [calogeroHam_symSphericalWavefun, symDeformedAlpha_add_two_k2_add_one hN]
end SphericalWavefunctionsAndSpectra

section LaguerreRecurrencesAndConformalLadders
/-- Laguerre differential-shift recurrence
`(z \partial_z - k) L_k^\alpha(z) = -(\alpha + k) L_{k-1}^\alpha(z)` (`k ≥ 1`). -/
theorem X_mul_derivative_sub_genLaguerre {K : Type*} [Field K] [CharZero K] (α : K) {k : ℕ}
    (hk : 1 ≤ k) : Polynomial.X * (Polynomial.genLaguerre K α k).derivative -
      Polynomial.C (k : K) * Polynomial.genLaguerre K α k =
      -Polynomial.C (α + k) * Polynomial.genLaguerre K α (k - 1) := by
  rcases k with _ | m; · omega
  rw [Polynomial.X_mul_derivative_genLaguerre_succ]; simp only [Nat.succ_sub_one, Nat.cast_succ,
    map_add, map_one]; ring
/-- Laguerre raising recurrence
`(z \partial_z - z + \alpha + k) L_{k-1}^\alpha(z) = k L_k^\alpha(z)` (`k ≥ 1`). -/
theorem X_mul_derivative_sub_X_add_genLaguerre {K : Type*} [Field K] [CharZero K] (α : K) {k : ℕ}
    (hk : 1 ≤ k) : Polynomial.X * (Polynomial.genLaguerre K α (k - 1)).derivative -
      Polynomial.X * Polynomial.genLaguerre K α (k - 1) +
      Polynomial.C (α + k) * Polynomial.genLaguerre K α (k - 1) =
      Polynomial.C (k : K) * Polynomial.genLaguerre K α k := by
  rcases k with _ | _ | n; · omega
  · simp [Polynomial.genLaguerre_zero, Polynomial.genLaguerre_one]; ring
  · rw [Nat.add_sub_cancel, Polynomial.X_mul_derivative_genLaguerre_succ]
    have h2 := Polynomial.genLaguerre_mul_add_two (K := K) α n
    simp only [Nat.cast_succ, map_add, map_mul, map_ofNat, map_one] at h2 ⊢
    linear_combination -h2
section GenericLaguerreLadders
variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma conformalKMinus_genLaguerre_zero (g β : ℝ) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (algebraMap ℝ K β - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2) u = 0) :
    conformalKMinus (N := N) K (algebraMap ℝ K g) (lagRad β 0 u) = 0 := by
  rw [lagRad, Polynomial.genLaguerre_zero, Polynomial.map_one,
    conformalKMinus_gaussian_compRSq_mul _ (algebraMap ℝ K β) 1 hu_rad hu_harm]
  simp [compRSqFun_def]
private lemma conformalKMinus_genLaguerre_of_one_le (g β : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (algebraMap ℝ K β - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2) u = 0) :
    conformalKMinus (N := N) K (algebraMap ℝ K g) (lagRad β k u) =
      (-algebraMap ℝ K (β + k)) • lagRad β (k - 1) u := by
  let _ := charZero_K K; set βK : K := algebraMap ℝ K β
  rw [lagRad, lagRad, Polynomial.map_genLaguerre, Polynomial.map_genLaguerre,
    conformalKMinus_gaussian_compRSq_mul _ βK _ hu_rad hu_harm,
    add_eq_zero_iff_eq_neg.mp (Polynomial.genLaguerre_ode K βK k), neg_add_eq_sub,
    X_mul_derivative_sub_genLaguerre βK hk, ← map_neg, ← smul_gaussian_compRSq_mul,
    ← map_natCast (algebraMap ℝ K) k, ← map_add]
private lemma conformalKPlus_genLaguerre (g β : ℝ) (k : ℕ) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (algebraMap ℝ K β - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2) u = 0) :
    conformalKPlus (N := N) K (algebraMap ℝ K g) (lagRad β k u) =
      (-((k + 1 : ℕ) : K)) • lagRad β (k + 1) u := by
  let _ := charZero_K K; set βK : K := algebraMap ℝ K β
  rw [lagRad, lagRad, Polynomial.map_genLaguerre, Polynomial.map_genLaguerre,
    conformalKPlus_gaussian_compRSq_mul _ βK _ hu_rad hu_harm,
    add_eq_zero_iff_eq_neg.mp (Polynomial.genLaguerre_ode K βK k), smul_gaussian_compRSq_mul]
  congr 3; have hrec := X_mul_derivative_sub_X_add_genLaguerre βK (Nat.succ_pos k)
  simp only [Nat.succ_sub_one, Nat.cast_succ, map_add, map_one, map_neg, neg_mul] at hrec ⊢
  linear_combination -hrec
private lemma conformalK3_genLaguerre (g β : ℝ) (k : ℕ) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (algebraMap ℝ K β - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2) u = 0) :
    conformalK3 (N := N) K (algebraMap ℝ K g) (lagRad β k u) =
      algebraMap ℝ K ((β + 2 * k + 1) / 2) • lagRad β k u := by
  rw [conformalK3_apply, calogeroHam_genLaguerre g β k hu_rad hu_harm, smul_smul]; congr 1
  rw [map_div₀, map_ofNat]; ring
private lemma conformalCasimir_genLaguerre (g β : ℝ) (k : ℕ) {u : SmoothConfigFun N K}
    (hu_rad : radialDerivOp K u = (algebraMap ℝ K β - (N : K) / 2 + 1) • u)
    (hu_harm : (∑ i : Fin N, dunklOp K (algebraMap ℝ K g) i ^ 2) u = 0) :
    conformalCasimir (N := N) K (algebraMap ℝ K g) (lagRad β k u) =
      algebraMap ℝ K (-((β ^ 2 - 1) / 4)) • lagRad β k u := by
  let _ := charZero_K K
  have hpm : conformalKPlus (N := N) K (algebraMap ℝ K g) (conformalKMinus K (algebraMap ℝ K g)
      (lagRad β k u)) = ((k : K) * algebraMap ℝ K (β + k)) • lagRad β k u := by
    rcases k with _ | m; · simp [conformalKMinus_genLaguerre_zero g β hu_rad hu_harm]
    rw [conformalKMinus_genLaguerre_of_one_le g β (Nat.succ_pos m) hu_rad hu_harm,
      Nat.succ_sub_one, map_smul, conformalKPlus_genLaguerre g β m hu_rad hu_harm, smul_smul,
      Nat.cast_succ]; congr 1; ring
  rw [conformalCasimir_eq_anticomm]; simp only [LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.add_apply, mul_apply_eq_comp, pow_two, hpm, conformalKPlus_genLaguerre g β k hu_rad
    hu_harm, map_smul, conformalKMinus_genLaguerre_of_one_le g β (Nat.succ_pos k) hu_rad hu_harm,
    Nat.succ_sub_one, conformalK3_genLaguerre g β k hu_rad hu_harm, smul_smul, ← add_smul,
    ← sub_smul]; congr 1; simp [Nat.cast_succ, map_ofNat]; field_simp; ring
end GenericLaguerreLadders
variable {N : ℕ} (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
private lemma symSphericalWavefun_update_one (k : Fin N → ℕ) (m : ℕ) :
    symSphericalWavefun hN g K (Function.update k ⟨1, by omega⟩ m) = lagRad
      (symDeformedAlpha N g k) m (vandermondeFun g K * symDeformedHarmonicPoly hN g K k) := by
  rw [symSphericalWavefun_def, Function.update_self, symDeformedAlpha_update_one hN,
    symDeformedHarmonicPoly_update_one hN]
/-- Lowest-weight condition `K_- \Psi_{k_1 0 k_3 \dots}^{\mathrm{sym}} = 0`. -/
theorem conformalKMinus_symSphericalWavefun_zero {k : Fin N → ℕ} (hk2 : k ⟨1, by omega⟩ = 0) :
    conformalKMinus (N := N) K (algebraMap ℝ K g) (symSphericalWavefun hN g K k) = 0 :=
  symSphericalWavefun_def hN g K k ▸ hk2 ▸ conformalKMinus_genLaguerre_zero g
    (symDeformedAlpha N g k) (symDeformedHarmonic_rad hN g k) (symDeformedHarmonic_harm hN g k)
/-- Conformal lowering `K_- \Psi^{\mathrm{sym}}_{\dots k_2 \dots} =
-(\alpha + k_2) \Psi^{\mathrm{sym}}_{\dots k_2 - 1 \dots}` (`\eqref{K-psi}`). -/
theorem conformalKMinus_symSphericalWavefun_of_one_le {k : Fin N → ℕ}
    (hk2 : 1 ≤ k ⟨1, by omega⟩) :
    conformalKMinus (N := N) K (algebraMap ℝ K g) (symSphericalWavefun hN g K k) =
      (-algebraMap ℝ K (symDeformedAlpha N g k + (k ⟨1, by omega⟩ : ℝ))) • symSphericalWavefun
        hN g K (Function.update k ⟨1, by omega⟩ (k ⟨1, by omega⟩ - 1)) := by
  rw [symSphericalWavefun_def, symSphericalWavefun_update_one]; exact
    conformalKMinus_genLaguerre_of_one_le g _ hk2 (symDeformedHarmonic_rad hN g k)
    (symDeformedHarmonic_harm hN g k)
/-- Conformal raising `K_+ \Psi^{\mathrm{sym}}_{\dots k_2 \dots} =
-(k_2 + 1) \Psi^{\mathrm{sym}}_{\dots k_2 + 1 \dots}` (`\eqref{K+psi}`). -/
theorem conformalKPlus_symSphericalWavefun (k : Fin N → ℕ) : conformalKPlus (N := N) K
    (algebraMap ℝ K g) (symSphericalWavefun hN g K k) = (-((k ⟨1, by omega⟩ + 1 : ℕ) : K)) •
      symSphericalWavefun hN g K (Function.update k ⟨1, by omega⟩ (k ⟨1, by omega⟩ + 1)) := by
  rw [symSphericalWavefun_def, symSphericalWavefun_update_one]; exact conformalKPlus_genLaguerre
    g _ _ (symDeformedHarmonic_rad hN g k) (symDeformedHarmonic_harm hN g k)
theorem conformalKPlus_symSphericalWavefun_pred {k : Fin N → ℕ} (hk2 : 1 ≤ k ⟨1, by omega⟩) :
    conformalKPlus (N := N) K (algebraMap ℝ K g) (symSphericalWavefun hN g K (Function.update k
      ⟨1, by omega⟩ (k ⟨1, by omega⟩ - 1))) = (-((k ⟨1, by omega⟩ : ℕ) : K)) •
      symSphericalWavefun hN g K k := by
  rw [conformalKPlus_symSphericalWavefun, Function.update_self, Nat.sub_add_cancel hk2,
    Function.update_idem, Function.update_eq_self]
/-- Conformal Cartan eigenvalue `K_3 \Psi_{\bf k}^{\mathrm{sym}} =
(s + k_2) \Psi_{\bf k}^{\mathrm{sym}}` (`\eqref{K3psi}`, `\eqref{s}`). -/
theorem conformalK3_symSphericalWavefun (k : Fin N → ℕ) : conformalK3 (N := N) K
    (algebraMap ℝ K g) (symSphericalWavefun hN g K k) = algebraMap ℝ K (conformalSpin
      (symDeformedAlpha N g k) + (k ⟨1, by omega⟩ : ℝ)) • symSphericalWavefun hN g K k := by
  rw [symSphericalWavefun_def, conformalK3_genLaguerre g _ _ (symDeformedHarmonic_rad hN g k)
    (symDeformedHarmonic_harm hN g k), conformalSpin_def]; congr 2; ring
theorem conformalK3_symSphericalWavefun_eq_energy (k : Fin N → ℕ) : conformalK3 (N := N) K
    (algebraMap ℝ K g) (symSphericalWavefun hN g K k) = algebraMap ℝ K ((groundEnergy N g +
      ∑ l : Fin N, (((l.1 + 1) * k l : ℕ) : ℝ)) / 2) • symSphericalWavefun hN g K k := by
  rw [conformalK3_symSphericalWavefun, conformalSpin_def,
    ← symDeformedAlpha_add_two_k2_add_one hN]; congr 2; ring
theorem conformalK3_symSphericalWavefun_zero {k : Fin N → ℕ} (hk2 : k ⟨1, by omega⟩ = 0) :
    conformalK3 (N := N) K (algebraMap ℝ K g) (symSphericalWavefun hN g K k) = algebraMap ℝ K
      (conformalSpin (symDeformedAlpha N g k)) • symSphericalWavefun hN g K k := by
  rw [conformalK3_symSphericalWavefun, hk2, Nat.cast_zero, add_zero]
/-- Conformal Casimir eigenvalue `K^2 \Psi_{\bf k}^{\mathrm{sym}} =
-\frac{1}{4}(\alpha^2 - 1) \Psi_{\bf k}^{\mathrm{sym}}` (`\eqref{Ksq}`). -/
theorem conformalCasimir_symSphericalWavefun (k : Fin N → ℕ) : conformalCasimir (N := N) K
    (algebraMap ℝ K g) (symSphericalWavefun hN g K k) = algebraMap ℝ K (-((symDeformedAlpha N g k
      ^ 2 - 1) / 4)) • symSphericalWavefun hN g K k :=
  symSphericalWavefun_def hN g K k ▸ conformalCasimir_genLaguerre g _ _
    (symDeformedHarmonic_rad hN g k) (symDeformedHarmonic_harm hN g k)
theorem conformalCasimir_symSphericalWavefun_eq_conformalSpin (k : Fin N → ℕ) :
    conformalCasimir (N := N) K (algebraMap ℝ K g) (symSphericalWavefun hN g K k) = algebraMap ℝ K
      (-(conformalSpin (symDeformedAlpha N g k) * (conformalSpin (symDeformedAlpha N g k) - 1))) •
      symSphericalWavefun hN g K k := by
  rw [conformalCasimir_symSphericalWavefun, conformalSpin_casimir_eq]
/-- Lowest-weight condition `K_- \Psi_{{\bf n}, 0} = 0`. -/
theorem conformalKMinus_sphericalWavefun_zero (n : Fin N → ℕ) :
    conformalKMinus (N := N) K (algebraMap ℝ K g) (sphericalWavefun hN g K n 0) = 0 :=
  sphericalWavefun_def hN g K n 0 ▸ conformalKMinus_genLaguerre_zero g _
    (deformedHarmonic_rad hN g n) (deformedHarmonic_harm hN g n)
/-- Nonsymmetric conformal lowering `K_- \Psi_{{\bf n}, k} = -(\beta + k) \Psi_{{\bf n}, k - 1}`
(L1220). -/
theorem conformalKMinus_sphericalWavefun_of_one_le (n : Fin N → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    conformalKMinus (N := N) K (algebraMap ℝ K g) (sphericalWavefun hN g K n k) =
      (-algebraMap ℝ K (deformedBeta N g n + k)) • sphericalWavefun hN g K n (k - 1) :=
  sphericalWavefun_def hN g K n k ▸ conformalKMinus_genLaguerre_of_one_le g _ hk
    (deformedHarmonic_rad hN g n) (deformedHarmonic_harm hN g n)
/-- Nonsymmetric conformal raising `K_+ \Psi_{{\bf n}, k} = -(k + 1) \Psi_{{\bf n}, k + 1}`
(L1222). -/
theorem conformalKPlus_sphericalWavefun (n : Fin N → ℕ) (k : ℕ) : conformalKPlus (N := N) K
    (algebraMap ℝ K g) (sphericalWavefun hN g K n k) = (-((k + 1 : ℕ) : K)) •
      sphericalWavefun hN g K n (k + 1) :=
  sphericalWavefun_def hN g K n k ▸ conformalKPlus_genLaguerre g _ k
    (deformedHarmonic_rad hN g n) (deformedHarmonic_harm hN g n)
theorem conformalKPlus_sphericalWavefun_pred (n : Fin N → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    conformalKPlus (N := N) K (algebraMap ℝ K g) (sphericalWavefun hN g K n (k - 1)) =
      (-(k : K)) • sphericalWavefun hN g K n k := by
  simpa [Nat.sub_add_cancel hk] using conformalKPlus_sphericalWavefun hN g K n (k - 1)
/-- Nonsymmetric conformal Cartan eigenvalue `K_3 \Psi_{{\bf n}, k} =
(s + k) \Psi_{{\bf n}, k}` (`\eqref{sbeta}`, L1225). -/
theorem conformalK3_sphericalWavefun (n : Fin N → ℕ) (k : ℕ) : conformalK3 (N := N) K
    (algebraMap ℝ K g) (sphericalWavefun hN g K n k) = algebraMap ℝ K (conformalSpin
      (deformedBeta N g n) + k) • sphericalWavefun hN g K n k := by
  rw [sphericalWavefun_def, conformalK3_genLaguerre g _ k (deformedHarmonic_rad hN g n)
    (deformedHarmonic_harm hN g n), conformalSpin_def]; congr 2; ring
theorem conformalK3_sphericalWavefun_eq_energy (n : Fin N → ℕ) (k : ℕ) : conformalK3 (N := N) K
    (algebraMap ℝ K g) (sphericalWavefun hN g K n k) = algebraMap ℝ K ((groundEnergy N g +
      (∑ i : Fin N, (n i : ℝ)) + 2 * k) / 2) • sphericalWavefun hN g K n k := by
  rw [conformalK3_sphericalWavefun, conformalSpin_def, deformedBeta_def]; congr 2; ring
theorem conformalK3_sphericalWavefun_zero (n : Fin N → ℕ) : conformalK3 (N := N) K
    (algebraMap ℝ K g) (sphericalWavefun hN g K n 0) = algebraMap ℝ K (conformalSpin
      (deformedBeta N g n)) • sphericalWavefun hN g K n 0 := by
  rw [conformalK3_sphericalWavefun, Nat.cast_zero, add_zero]
theorem conformalCasimir_sphericalWavefun (n : Fin N → ℕ) (k : ℕ) : conformalCasimir (N := N) K
    (algebraMap ℝ K g) (sphericalWavefun hN g K n k) = algebraMap ℝ K (-((deformedBeta N g n ^ 2 -
      1) / 4)) • sphericalWavefun hN g K n k :=
  sphericalWavefun_def hN g K n k ▸ conformalCasimir_genLaguerre g _ k
    (deformedHarmonic_rad hN g n) (deformedHarmonic_harm hN g n)
theorem conformalCasimir_sphericalWavefun_eq_conformalSpin (n : Fin N → ℕ) (k : ℕ) :
    conformalCasimir (N := N) K (algebraMap ℝ K g) (sphericalWavefun hN g K n k) = algebraMap ℝ K
      (-(conformalSpin (deformedBeta N g n) * (conformalSpin (deformedBeta N g n) - 1))) •
      sphericalWavefun hN g K n k := by
  rw [conformalCasimir_sphericalWavefun, conformalSpin_casimir_eq]
end LaguerreRecurrencesAndConformalLadders

section CartesianSymmetricFockLaddersAndErrata
variable {N : ℕ}
/-- Conformal raising on symmetric Fock states:
`K_+ |{\bf k}\rangle_{\mathrm{sym}} = \frac{1}{2} |{\bf k} + {\bf e}_2\rangle_{\mathrm{sym}}`
(L1179). -/
theorem conformalKPlus_symFockState (hN : 2 ≤ N) (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) : conformalKPlus (N := N) K (algebraMap ℝ K g)
      (symFockState g K k) = (1 / 2 : K) • symFockState g K (k + Pi.single ⟨1, by omega⟩ 1) := by
  let idx1 : Fin N := ⟨1, by omega⟩; let P (f : Fin N → ℕ) (l : Fin N) :=
    powerSumCreate (N := N) K (algebraMap ℝ K g) (l.1 + 1) ^ f l
  have hc (f : Fin N → ℕ) (a b : Fin N) : Commute (P f a) (P f b) :=
    Commute.pow_pow (powerSumCreate_mul_comm _ _) _ _
  rw [conformalKPlus_eq_powerSumCreate, LinearMap.smul_apply, symFockState_def, symFockState_def,
    ← mul_apply_eq_comp]; congr 2; rw [← Finset.mul_noncommProd_erase _ (Finset.mem_univ idx1)
    _ (fun a _ b _ _ ↦ hc k a b), ← Finset.mul_noncommProd_erase _ (Finset.mem_univ idx1) _
    (fun a _ b _ _ ↦ hc (k + Pi.single idx1 1) a b), ← mul_assoc]
  exact congrArg₂ (· * ·) (by simp [P, idx1, pow_succ']) (Finset.noncommProd_congr rfl
    (fun l hl ↦ by simp [P, idx1, Pi.single_eq_of_ne (Finset.mem_erase.mp hl).1])
    (fun a _ b _ _ ↦ hc k a b))
/-- Conformal Cartan eigenvalue on symmetric Fock states:
`K_3 |{\bf k}\rangle_{\mathrm{sym}} = \frac{1}{2} E_{\bf k} |{\bf k}\rangle_{\mathrm{sym}}`
(L1181). -/
theorem conformalK3_symFockState (g : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] (k : Fin N → ℕ) : conformalK3 (N := N) K (algebraMap ℝ K g)
      (symFockState g K k) = algebraMap ℝ K ((groundEnergy N g +
      ∑ l : Fin N, (((l.1 + 1) * k l : ℕ) : ℝ)) / 2) • symFockState g K k := by
  rw [conformalK3_apply, calogeroHam_symFockState, smul_smul]; congr 1
  rw [map_div₀, map_ofNat]; ring
section TwoModeFockHelpers
private abbrev psc (N : ℕ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (g : ℝ) (m : ℕ) : ConfigOp N K := powerSumCreate K (algebraMap ℝ K g) m
variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
private lemma lie_comm_mul {A : Type*} [Ring A] {x y z : A} (h : ⁅x, y⁆ = z) :
    x * y = y * x + z := by rwa [Ring.lie_def, sub_eq_iff_eq_add, add_comm] at h
private lemma powerSumCreate_two_eq (g : K) :
    powerSumCreate (N := N) K g 2 = (2 : K) • conformalKPlus K g := by
  rw [conformalKPlus_eq_powerSumCreate, smul_smul, two_mul_half_K, one_smul]
private lemma update_single_self {M : ℕ} (i : Fin M) (m n : ℕ) :
    Function.update (Pi.single i m : Fin M → ℕ) i n = Pi.single i n := by
  ext j; by_cases hj : j = i <;> simp [hj]
private lemma smul_pow_pred_mul (c : ℕ) (A : ConfigOp N K) :
    (c : K) • (A ^ (c - 1) * A) = (c : K) • A ^ c := by
  rcases c with _ | r <;> [simp; rw [Nat.succ_sub_one, ← pow_succ]]
private lemma symFockState_two_mode (hN : 2 ≤ N) (g : ℝ) (q : Fin N → ℕ)
    (hq : ∀ l : Fin N, 2 ≤ l.1 → q l = 0) : symFockState g K q =
      (psc N K g 1 ^ q ⟨0, by omega⟩ * psc N K g 2 ^ q ⟨1, by omega⟩) (groundState g K) := by
  let idx0 : Fin N := ⟨0, by omega⟩; let idx1 : Fin N := ⟨1, by omega⟩
  let P (l : Fin N) := psc N K g (l.1 + 1) ^ q l
  have hc (a b : Fin N) : Commute (P a) (P b) := Commute.pow_pow (powerSumCreate_mul_comm _ _) _ _
  rw [symFockState_def, ← Finset.mul_noncommProd_erase _ (Finset.mem_univ idx0) P
    (fun a _ b _ _ ↦ hc a b), ← Finset.mul_noncommProd_erase _ (Finset.mem_erase.mpr
      ⟨by simp [idx0, idx1, Fin.ext_iff], Finset.mem_univ idx1⟩) P (fun a _ b _ _ ↦ hc a b),
    Finset.noncommProd_eq_pow_card _ P (fun a _ b _ _ ↦ hc a b) 1 fun l hl ↦ by
      rcases Finset.mem_erase.mp hl with ⟨h1, h0⟩
      simp [P, psc, hq l (by rcases l with ⟨_ | _ | _, _⟩ <;> simp_all [idx0, idx1])],
    one_pow, mul_one]
private lemma conformalKMinus_comm_powerSumCreate_one_pow (hN : 2 ≤ N) (g : ℝ) :
    ∀ m : ℕ, ⁅conformalKMinus (N := N) K (algebraMap ℝ K g), psc N K g 1 ^ m⁆ =
      (m : K) • (psc N K g 1 ^ (m - 1) * powerSumAnnihil K (algebraMap ℝ K g) 1) +
        ((N : K) * (m : K) * ((m : K) - 1) / 2) • psc N K g 1 ^ (m - 2)
  | 0 => by simp [Ring.lie_def]
  | m + 1 => by
    set gK := algebraMap ℝ K g; set Km := conformalKMinus (N := N) K gK
    set A1 := psc N K g 1; set B1 := powerSumAnnihil (N := N) K gK 1
    set c2 : K := (N : K) * (m : K) * ((m : K) - 1) / 2
    have hcom : ⁅Km, A1⁆ = B1 := by
      have h := congrArg (-·) (comCreateOp_comm_conformalKMinus (N := N) (K := K) gK)
      rw [neg_neg, comCreateOp_def, comAnnihilOp_def, ← powerSumCreate_one, ← powerSumAnnihil_one,
        Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_neg, neg_sub,
        ← Ring.lie_def] at h
      exact smul_right_injective _ ((map_ne_zero _).mpr (by positivity)) h
    have h2 : c2 • (A1 ^ (m - 2) * A1) = c2 • A1 ^ (m - 1) := by
      rcases m with _ | _ | r <;> [simp [c2]; simp [c2];
        rw [show r + 1 + 1 - 2 = r by rfl, Nat.add_sub_cancel, ← pow_succ]]
    rw [pow_succ A1 m, show ⁅Km, A1 ^ m * A1⁆ = ⁅Km, A1 ^ m⁆ * A1 + A1 ^ m * ⁅Km, A1⁆ by
        simp only [Ring.lie_def]; noncomm_ring,
      conformalKMinus_comm_powerSumCreate_one_pow hN g m, hcom, add_mul, smul_mul_assoc,
      smul_mul_assoc, mul_assoc _ B1, lie_comm_mul (powerSumAnnihil_one_comm_powerSumCreate_one
        (N := N)), mul_add, smul_add, ← mul_assoc _ A1, ← smul_mul_assoc,
      show psc N K g 1 = A1 from rfl, smul_pow_pred_mul, smul_mul_assoc, mul_smul_comm, mul_one,
      smul_smul, h2, Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega, Nat.cast_add_one,
      show (N : K) * ((m : K) + 1) * ((m : K) + 1 - 1) / 2 = (m : K) * (N : K) + c2 by
        simp only [c2]; field_simp [two_ne_zero_K K]; ring, add_smul, add_smul, one_smul]; abel
private lemma conformalK3_powerSumCreate_two_pow_groundState (g : ℝ) : ∀ n : ℕ,
    conformalK3 (N := N) K (algebraMap ℝ K g) ((psc N K g 2 ^ n) (groundState g K)) =
      algebraMap ℝ K (groundEnergy N g / 2 + (n : ℝ)) • ((psc N K g 2 ^ n) (groundState g K))
  | 0 => by rw [pow_zero, one_apply_eq_self, conformalK3_apply, calogeroHam_groundState,
      smul_smul, Nat.cast_zero, add_zero, map_div₀, map_ofNat]; congr 1; ring
  | n + 1 => by
    set gK := algebraMap ℝ K g; set A2 := psc N K g 2
    have hcom : conformalK3 (N := N) K gK * A2 = A2 * conformalK3 K gK + A2 := by
      dsimp only [A2]; rw [psc, powerSumCreate_two_eq, mul_smul_comm,
        lie_comm_mul (conformalK3_comm_conformalKPlus (N := N) _), smul_mul_assoc, ← smul_add]
    rw [pow_succ', ← mul_apply_eq_comp, ← mul_assoc, hcom, add_mul, LinearMap.add_apply,
      mul_assoc A2, mul_apply_eq_comp A2, mul_apply_eq_comp,
      conformalK3_powerSumCreate_two_pow_groundState g n, map_smul, ← mul_apply_eq_comp A2,
      ← pow_succ', Nat.cast_add, Nat.cast_one, ← add_assoc, RingHom.map_add (algebraMap ℝ K) _ 1,
      map_one, add_smul, one_smul]
private lemma conformalKMinus_powerSumCreate_two_pow_groundState (g : ℝ) : ∀ n : ℕ,
    conformalKMinus (N := N) K (algebraMap ℝ K g) ((psc N K g 2 ^ n) (groundState g K)) =
      algebraMap ℝ K (2 * (n : ℝ) * (groundEnergy N g + (n : ℝ) - 1)) •
        ((psc N K g 2 ^ (n - 1)) (groundState g K))
  | 0 => by
    rw [pow_zero, one_apply_eq_self, conformalKMinus_eq_powerSumAnnihil, LinearMap.smul_apply,
      powerSumAnnihil_def, LinearMap.sum_apply, Finset.sum_eq_zero fun i _ ↦ by
        rw [pow_two, mul_apply_eq_comp, annihilOp_groundState, map_zero], smul_zero]; simp
  | n + 1 => by
    set gK := algebraMap ℝ K g; set A2 := psc N K g 2
    have hcom : conformalKMinus (N := N) K gK * A2 =
        A2 * conformalKMinus K gK + (4 : K) • conformalK3 K gK := by
      dsimp only [A2]; rw [psc, powerSumCreate_two_eq, mul_smul_comm, lie_comm_mul
        (conformalKMinus_comm_conformalKPlus (N := N) (K := K) _), smul_mul_assoc, smul_add,
        smul_smul, show (2 : K) * 2 = 4 by norm_num]
    rw [pow_succ', ← mul_apply_eq_comp, ← mul_assoc, hcom, add_mul, LinearMap.add_apply,
      mul_assoc A2, mul_apply_eq_comp A2, mul_apply_eq_comp,
      conformalKMinus_powerSumCreate_two_pow_groundState g n, map_smul, smul_mul_assoc,
      LinearMap.smul_apply, mul_apply_eq_comp (conformalK3 K gK),
      conformalK3_powerSumCreate_two_pow_groundState g n, smul_smul, Nat.succ_sub_one]
    rcases n with _ | r
    · simp [map_div₀, map_ofNat]; congr 1; field_simp [two_ne_zero_K K]; ring
    · rw [Nat.succ_sub_one, ← mul_apply_eq_comp A2, ← pow_succ', ← add_smul,
        ← map_ofNat (algebraMap ℝ K) 4, ← map_mul, ← map_add]; congr 2; push_cast; ring
private lemma powerSumAnnihil_one_powerSumCreate_two_pow_groundState (g : ℝ) : ∀ n : ℕ,
    powerSumAnnihil (N := N) K (algebraMap ℝ K g) 1 ((psc N K g 2 ^ n) (groundState g K)) =
      (2 * (n : K)) • ((psc N K g 1 * psc N K g 2 ^ (n - 1)) (groundState g K))
  | 0 => by rw [pow_zero, one_apply_eq_self, powerSumAnnihil_one, LinearMap.sum_apply,
      Finset.sum_eq_zero fun i _ ↦ annihilOp_groundState g i]; simp
  | n + 1 => by
    set gK := algebraMap ℝ K g; set A1 := psc N K g 1; set A2 := psc N K g 2
    have hcom : powerSumAnnihil (N := N) K gK 1 * A2 =
        A2 * powerSumAnnihil K gK 1 + (2 : K) • A1 := by
      simpa [Nat.cast_ofNat] using
        lie_comm_mul (powerSumAnnihil_one_comm_powerSumCreate (g := gK) (by decide : 1 ≤ 2))
    rw [pow_succ', ← mul_apply_eq_comp, ← mul_assoc, hcom, add_mul, LinearMap.add_apply,
      mul_assoc A2, mul_apply_eq_comp A2, mul_apply_eq_comp (powerSumAnnihil K gK 1),
      powerSumAnnihil_one_powerSumCreate_two_pow_groundState g n, map_smul, ← mul_apply_eq_comp,
      ← mul_assoc, (powerSumCreate_mul_comm (N := N) (K := K) (g := gK) 1 2).symm, mul_assoc A1]
    rcases n with _ | r; · simp [A1]
    · rw [Nat.succ_sub_one, ← pow_succ', smul_mul_assoc, LinearMap.smul_apply, ← add_smul]
      congr 1; push_cast; ring
end TwoModeFockHelpers

/-- Sharp L1185–1188 conformal lowering formula on two-mode symmetric Fock states
`|k_1, k_2\rangle_{\mathrm{sym}}` (`k_l = 0` for `l ≥ 3`), retaining the exact `N k_1(k_1 - 1)/2`
coefficient in the `|k_1 - 2, k_2\rangle_{\mathrm{sym}}` term. -/
theorem conformalKMinus_symFockState_two (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (k : Fin N → ℕ)
    (hk : ∀ l : Fin N, 2 ≤ l.1 → k l = 0) : conformalKMinus (N := N) K (algebraMap ℝ K g)
      (symFockState g K k) = algebraMap ℝ K (2 * (k ⟨1, by omega⟩ : ℝ) * (symDeformedAlpha N g k +
      (k ⟨1, by omega⟩ : ℝ))) • symFockState g K (k - Pi.single ⟨1, by omega⟩ 1) + algebraMap ℝ K
      ((N : ℝ) * (k ⟨0, by omega⟩ : ℝ) * ((k ⟨0, by omega⟩ : ℝ) - 1) / 2) • symFockState g K
      (k - Pi.single ⟨0, by omega⟩ 2) := by
  let idx0 : Fin N := ⟨0, by omega⟩; let idx1 : Fin N := ⟨1, by omega⟩
  have hα : symDeformedAlpha N g k = groundEnergy N g + (k idx0 : ℝ) - 1 := by
    rw [symDeformedAlpha_def, Finset.sum_eq_single idx0 (fun l hl hne ↦ by
      have : l.1 ≠ 0 := fun h ↦ hne (Fin.ext h); have := (Finset.mem_filter.mp hl).2
      simp [hk l (by omega)]) (by simp [idx0])]; simp [idx0]
  rw [symFockState_two_mode hN g k hk, ← mul_apply_eq_comp, ← mul_assoc (conformalKMinus _ _),
    lie_comm_mul (conformalKMinus_comm_powerSumCreate_one_pow hN g (k idx0))]
  simp only [add_mul, LinearMap.add_apply, smul_mul_assoc, LinearMap.smul_apply,
    mul_apply_eq_comp, conformalKMinus_powerSumCreate_two_pow_groundState,
    powerSumAnnihil_one_powerSumCreate_two_pow_groundState, map_smul, smul_smul, ← add_assoc]
  congr 1
  · rcases hk1 : k idx1 with _ | s; · simp
    have hpow (v) : (k idx0 : K) • (psc N K g 1 ^ (k idx0 - 1)) (psc N K g 1 v) =
        (k idx0 : K) • (psc N K g 1 ^ k idx0) v := by rw [← mul_apply_eq_comp,
      ← LinearMap.smul_apply, smul_pow_pred_mul, LinearMap.smul_apply]
    rw [mul_comm (k idx0 : K), ← smul_smul, hpow, smul_smul, ← add_smul, symFockState_two_mode
        hN g _ fun l hl ↦ by simp [hk l hl], mul_apply_eq_comp (psc N K g 1 ^ _)]
    simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, idx0, idx1, hk1]
    congr 1; rw [hα]; simp [map_ofNat]; ring
  · rcases hk0 : k idx0 with _ | _ | r <;> [simp; simp; skip]
    rw [symFockState_two_mode hN g _ fun l hl ↦ by simp [hk l hl], mul_apply_eq_comp]
    simp [Pi.sub_apply, Fin.ext_iff, idx0, hk0]; congr 1; simp [map_ofNat]
/-- Standard-axiom disproof showing the literal L1185–1188 coefficient `(k_1 - 1)` in
`K_- |k_1, k_2\rangle_{\mathrm{sym}}` fails for all `2 ≤ N` at `k_1 = 2, k_2 = 0`. -/
theorem erratum_L1188_conformalKMinus_symFockState_disproof (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] :
    let k : Fin N → ℕ := Pi.single ⟨0, by omega⟩ 2;
    conformalKMinus (N := N) K (algebraMap ℝ K g) (symFockState g K k) ≠ algebraMap ℝ K (2 *
      (k ⟨1, by omega⟩ : ℝ) * (symDeformedAlpha N g k + (k ⟨1, by omega⟩ : ℝ))) •
      symFockState g K (k - Pi.single ⟨1, by omega⟩ 1) + algebraMap ℝ K
      ((k ⟨0, by omega⟩ : ℝ) - 1) • symFockState g K (k - Pi.single ⟨0, by omega⟩ 2) := by
  intro k heq; let _ := charZero_K K; obtain ⟨x, hx⟩ := exists_groundState_ne_zero N g K
  have heq' : (N : K) * groundState g K x = 1 * groundState g K x := by
    have h0 := congrArg (· x) heq
    rw [conformalKMinus_symFockState_two hN g K k (fun l hl ↦ Pi.single_eq_of_ne (fun h ↦ by
      simp [h] at hl) 2), show k - Pi.single ⟨0, by omega⟩ 2 = 0 by ext i; simp [k],
      symFockState_zero] at h0
    simpa [k, Fin.ext_iff, map_ofNat, (show (N : K) * 2 * (2 - 1) / 2 = N by
      field_simp [two_ne_zero_K K]; ring), (show (2 : K) - 1 = 1 by norm_num)] using h0
  have hN1 := Nat.cast_injective ((mul_right_cancel₀ hx heq').trans Nat.cast_one.symm); omega
/-- Exact normalization between pure-`k_2` Cartesian symmetric Fock states and spherical
wavefunctions: `|0, k_2\rangle_{\mathrm{sym}} = (-2)^{k_2} k_2! \Psi^{\mathrm{sym}}_{0, k_2}`
(repairing the missing `2^{k_2}` factor in L1194). -/
theorem symFockState_eq_symSphericalWavefun_of_only_k2 (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] (m : ℕ) :
    symFockState g K (Pi.single ⟨1, by omega⟩ m) = ((-2 : K) ^ m * ((Nat.factorial m : ℕ) : K)) •
      symSphericalWavefun hN g K (Pi.single ⟨1, by omega⟩ m) := by
  let idx1 : Fin N := ⟨1, by omega⟩; induction m with
  | zero => simp [symFockState_zero, symSphericalWavefun_zero]
  | succ m ih =>
    have hK := congrArg ((2 : K) • ·) (conformalKPlus_symFockState hN g K (Pi.single idx1 m))
    rw [smul_smul, two_mul_half_K, one_smul, ← Pi.single_add] at hK
    rw [← hK, ih, map_smul, conformalKPlus_symSphericalWavefun, Pi.single_eq_same,
      update_single_self idx1 m (m + 1), smul_smul, smul_smul]
    congr 1; rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
/-- Non-vacuity witness showing `\Psi^{\mathrm{sym}}_{0, 1} \ne 0` for all `2 ≤ N`, `g`, `K`. -/
theorem symSphericalWavefun_single_one_ne_zero (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] :
    symSphericalWavefun hN g K (Pi.single ⟨1, by omega⟩ 1) ≠ 0 := by
  let idx1 : Fin N := ⟨1, by omega⟩; let c : ℝ := |groundEnergy N g| + 1
  let x0 : configOpens N := ⟨fun i ↦ c * (i : ℝ), mem_configSpace_iff.mpr fun _ _ h ↦
    Fin.ext (Nat.cast_injective (mul_left_cancel₀ (by positivity : (0 : ℝ) < c).ne' h))⟩
  have hrsq : groundEnergy N g < ∑ i : Fin N, (x0.1 i) ^ 2 := by
    have hle : c ^ 2 ≤ ∑ i : Fin N, (x0.1 i) ^ 2 := by
      simpa [x0, idx1] using Finset.single_le_sum (fun i _ ↦ sq_nonneg (x0.1 i))
        (Finset.mem_univ idx1)
    nlinarith [le_abs_self (groundEnergy N g), abs_nonneg (groundEnergy N g)]
  intro h0; have hev : gaussianFun K x0 * algebraMap ℝ K (groundEnergy N g -
      ∑ i : Fin N, (x0.1 i) ^ 2) * vandermondeFun g K x0 = 0 := by
    have hev0 := congrArg (fun φ : SmoothConfigFun N K ↦ φ x0) h0
    simp only [symSphericalWavefun_def, mul_apply] at hev0
    rw [← update_single_self idx1 0 1, Pi.single_zero,
      symDeformedAlpha_update_one hN, symDeformedHarmonicPoly_update_one hN,
      symDeformedHarmonicPoly_zero, Function.update_self] at hev0
    simpa [symDeformedAlpha_def, Polynomial.genLaguerre_one] using hev0
  exact mul_ne_zero (mul_ne_zero (gaussianFun_ne_zero x0) fun hz ↦ (sub_ne_zero.mpr hrsq.ne)
    ((algebraMap ℝ K).injective (hz.trans (map_zero _).symm))) (vandermondeFun_ne_zero g x0) hev
/-- Standard-axiom disproof showing the literal L1194 similarity map
`|k_1, k_2\rangle_{\mathrm{sym}} \to (-1)^{k_2} k_2! \Psi^{\mathrm{sym}}_{\dots k_2 \dots}`
neither equals `|0, 1\rangle_{\mathrm{sym}}` nor intertwines `K_+` for any `2 ≤ N`, `g`, `K`. -/
theorem erratum_L1194_similarity_disproof (hN : 2 ≤ N) (g : ℝ) (K : Type*)
    [NormedField K] [NormedAlgebra ℝ K] :
    (symFockState g K (Pi.single ⟨1, by omega⟩ 1) ≠ ((-1 : K) ^ 1 * ((Nat.factorial 1 : ℕ) : K))
      • symSphericalWavefun hN g K (Pi.single ⟨1, by omega⟩ 1)) ∧
    (let T : ℕ → SmoothConfigFun N K := fun m ↦ ((-1 : K) ^ m * ((Nat.factorial m : ℕ) : K)) •
        symSphericalWavefun hN g K (Pi.single ⟨1, by omega⟩ m);
      conformalKPlus (N := N) K (algebraMap ℝ K g) (T 0) ≠ (1 / 2 : K) • T 1) := by
  let _ := charZero_K K; have hne := symSphericalWavefun_single_one_ne_zero hN g K
  refine ⟨fun heq ↦ hne ?_, fun heq ↦ hne ?_⟩
  · rw [symFockState_eq_symSphericalWavefun_of_only_k2 hN g K 1, ← sub_eq_zero, ← sub_smul] at heq
    exact (smul_eq_zero.mp heq).resolve_left (by norm_num)
  · dsimp only at heq; rw [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_smul,
      conformalKPlus_symSphericalWavefun, Pi.single_eq_same, zero_add, update_single_self,
      pow_one, Nat.factorial_one, Nat.cast_one, mul_one, smul_smul, ← sub_eq_zero,
      ← sub_smul] at heq
    exact (smul_eq_zero.mp heq).resolve_left (by norm_num)
end CartesianSymmetricFockLaddersAndErrata
end Papers.arxiv_2306_17677
