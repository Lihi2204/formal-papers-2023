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

public import Papers.arxiv_2306_17677.ConfigSpace
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial Operators, Ground-State Factors, and Polynomial Embeddings on Configuration Space

This module develops the smooth radial, Gaussian, Vandermonde, radial-power, and polynomial
functions on `configSpace N` together with the Euler operator `radialDerivOp` (`r ∂_r`) and
Euclidean Laplacian `laplacianOp` (`∂^2`), and establishes the injectivity of `polyToSmooth`.

## Main declarations

- `Papers.arxiv_2306_17677.rSqFun`: squared radial function `r^2 = ∑ i, x_i^2`.
- `Papers.arxiv_2306_17677.radialDerivOp`, `Papers.arxiv_2306_17677.laplacianOp`:
  Euler operator `r ∂_r` and Laplacian `∂^2`.
- `Papers.arxiv_2306_17677.gaussianFun`: Gaussian factor `exp (-r^2 / 2)`.
- `Papers.arxiv_2306_17677.vandermondeFun`: smooth Vandermonde weight `∏_{i < j} |x_i - x_j|^g`.
- `Papers.arxiv_2306_17677.rPowFun`: radial power `r^a = (∑ i, x_i^2)^(a / 2)` for `2 ≤ N`.
- `Papers.arxiv_2306_17677.compRSqFun`: univariate polynomial evaluated on `rSqFun`.
- `Papers.arxiv_2306_17677.polyToSmooth_injective`: injectivity of `polyToSmooth`.

## Source correspondence

- `main.tex`, Sections 1.3 (`\eqref{psi0}`, L354–363),
  2.4 (`\eqref{Kradial}`, L767–775), 3.1 (`\eqref{phi}`, `\eqref{hn}`, L834–892),
  3.2 (`\eqref{psik'}`, L1029–1065), and Appendix B (`\eqref{a}`, L1664–1691).

## Formalization notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2306_17677

section CalculusHelpers

variable {N : ℕ}

private def realToKCLM (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    ℝ →L[ℝ] K :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : K)

private lemma realToKCLM_apply (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (r : ℝ) : realToKCLM K r = algebraMap ℝ K r := by
  simp [realToKCLM, Algebra.smul_def]

private lemma swapOp_eq_permOp (K : Type*) [NormedField K] [NormedAlgebra ℝ K]
    (i j : Fin N) :
    swapOp K i j = permOp K (Equiv.swap i j) := by
  ext f x; simp [swapOp_apply, permOp_apply]

private lemma contDiff_coord_real (i : Fin N) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin N → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) i : (Fin N → ℝ) →L[ℝ] ℝ).contDiff

private lemma contDiff_sumSq :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : Fin N → ℝ ↦ ∑ i : Fin N, (x i) ^ 2) :=
  ContDiff.sum fun i _ ↦ (contDiff_coord_real i).pow 2

private lemma hasDerivAt_line_coord (x : Fin N → ℝ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ ↦ (x + t • (Pi.single i 1 : Fin N → ℝ)) j)
      ((Pi.single i 1 : Fin N → ℝ) j) 0 := by
  have heq : (fun t : ℝ ↦ (x + t • (Pi.single i 1 : Fin N → ℝ)) j) =
      fun t : ℝ ↦ x j + t * (Pi.single i 1 : Fin N → ℝ) j := by
    ext t; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single i 1 : Fin N → ℝ) j)).const_add (x j)
  simpa using h1

private lemma hasDerivAt_line_sumSq (x : Fin N → ℝ) (i : Fin N) :
    HasDerivAt (fun t : ℝ ↦ ∑ j : Fin N, ((x + t • (Pi.single i 1 : Fin N → ℝ)) j) ^ 2)
      (2 * x i) 0 := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun t : ℝ ↦ ((x + t • (Pi.single i 1 : Fin N → ℝ)) j) ^ 2)
        (2 * x j * (Pi.single i 1 : Fin N → ℝ) j) 0 := by
    intro j _
    simpa [zero_smul, add_zero, pow_one] using ((hasDerivAt_line_coord x i j).fun_pow 2)
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  simp [Pi.single_apply]

private lemma partialDerivOp_ofGlobal_algebraMap {K : Type*} [NormedField K]
    [NormedAlgebra ℝ K] (φ : SmoothConfigFun N K) (F : (Fin N → ℝ) → ℝ)
    (hφ : ∀ y : configOpens N, φ y = algebraMap ℝ K (F y))
    (hF : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin N → ℝ ↦ algebraMap ℝ K (F y)) (configOpens N))
    (i : Fin N) (x : configOpens N) {df : ℝ}
    (hdf : HasDerivAt (fun t : ℝ ↦ F (x.1 + t • (Pi.single i 1 : Fin N → ℝ))) df 0) :
    partialDerivOp i φ x = algebraMap ℝ K df := by
  have hcd :
      partialDerivOp i φ x =
        fderiv ℝ (fun y ↦ algebraMap ℝ K (F y)) x.1 (Pi.single i 1) := by
    rw [partialDerivOp_apply, ← SmoothMap.fderivWithin_extend_eq_fderiv φ x.2,
      SmoothMap.fderivWithin_extend_eq_of_eqOn φ (g := fun y ↦ algebraMap ℝ K (F y))
        (fun y ↦ (hφ y).symm) x.2,
      fderivWithin_of_isOpen (configOpens N).isOpen x.2]
  rw [hcd]
  have hdiff : DifferentiableAt ℝ (fun y : Fin N → ℝ ↦ algebraMap ℝ K (F y)) x.1 :=
    (hF.contDiffAt ((configOpens N).isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have h0 : x.1 + (0 : ℝ) • (Pi.single i 1 : Fin N → ℝ) = x.1 := by simp
  have hline :
      HasDerivAt (fun t : ℝ ↦ x.1 + t • (Pi.single i 1 : Fin N → ℝ))
        (Pi.single i 1 : Fin N → ℝ) 0 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • (Pi.single i 1 : Fin N → ℝ))
        ((1 : ℝ) • (Pi.single i 1 : Fin N → ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin N → ℝ)
    simpa using hsm.const_add x.1
  have h1 :
      HasDerivAt (fun t : ℝ ↦ algebraMap ℝ K (F (x.1 + t • (Pi.single i 1 : Fin N → ℝ))))
        (fderiv ℝ (fun y ↦ algebraMap ℝ K (F y)) x.1 (Pi.single i 1 : Fin N → ℝ)) 0 := by
    have hdiff0 : DifferentiableAt ℝ (fun y : Fin N → ℝ ↦ algebraMap ℝ K (F y))
        (x.1 + (0 : ℝ) • (Pi.single i 1 : Fin N → ℝ)) := by simpa [h0] using hdiff
    simpa [Function.comp_def, h0] using hdiff0.hasFDerivAt.comp_hasDerivAt 0 hline
  have h2 :
      HasDerivAt (fun t : ℝ ↦ algebraMap ℝ K (F (x.1 + t • (Pi.single i 1 : Fin N → ℝ))))
        (algebraMap ℝ K df) 0 := by
    have heq :
        (fun t : ℝ ↦ algebraMap ℝ K (F (x.1 + t • (Pi.single i 1 : Fin N → ℝ)))) =
          fun t ↦ realToKCLM K (F (x.1 + t • (Pi.single i 1 : Fin N → ℝ))) := by
      ext t; simp [realToKCLM_apply]
    rw [heq, ← realToKCLM_apply]
    exact (realToKCLM K).hasFDerivAt.comp_hasDerivAt 0 hdf
  exact h1.unique h2

private lemma partialDerivOp_prod {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {ι : Type*} [DecidableEq ι] (k : Fin N) (s : Finset ι)
    (f : ι → SmoothConfigFun N K) :
    partialDerivOp k (∏ p ∈ s, f p) =
      ∑ p ∈ s, partialDerivOp k (f p) * ∏ q ∈ s.erase p, f q := by
  induction s using Finset.induction with
  | empty =>
    simpa using partialDerivOp_const (N := N) (1 : K) k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, partialDerivOp_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpa : a ≠ p := fun h ↦ ha (h ▸ hp)
    rw [Finset.erase_insert_of_ne hpa,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
    ring

private lemma smooth_pow_apply {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    (f : SmoothConfigFun N K) (n : ℕ) (x : configOpens N) :
    (f ^ n) x = f x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

end CalculusHelpers

section RadialAndDifferentialOps

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

/-- Squared radial function `r^2 = ∑ i, x_i^2` on `configSpace N`. -/
def rSqFun : SmoothConfigFun N K :=
  ∑ i : Fin N, coordFun K i * coordFun K i

theorem rSqFun_def :
    rSqFun (N := N) K = ∑ i : Fin N, coordFun K i * coordFun K i := by
  rfl

@[simp]
theorem rSqFun_apply (x : configOpens N) :
    rSqFun K x = ∑ i : Fin N, algebraMap ℝ K (x.1 i) ^ 2 := by
  simp [rSqFun_def, pow_two]

theorem rSqFun_apply_eq_algebraMap (x : configOpens N) :
    rSqFun K x = algebraMap ℝ K (∑ i : Fin N, (x.1 i) ^ 2) := by
  simp [map_sum]

/-- For `2 ≤ N`, the squared radial sum `∑ i, x_i^2` is strictly positive on `configSpace N`. -/
theorem rSqFun_pos {N : ℕ} (hN : 2 ≤ N) (x : configOpens N) :
    0 < ∑ i : Fin N, (x.1 i) ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun hzero ↦ ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (x.1 i)).mp hzero.symm
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have h0 : x.1 i0 = 0 := sq_eq_zero_iff.mp (hall i0 (Finset.mem_univ _))
  have h1 : x.1 i1 = 0 := sq_eq_zero_iff.mp (hall i1 (Finset.mem_univ _))
  exact absurd (congrArg Fin.val ((mem_configSpace_iff.mp x.2) (h0.trans h1.symm)))
    (by simp [i0, i1])

/-- For `2 ≤ N`, `rSqFun K x ≠ 0` at every point of `configSpace N`. -/
theorem rSqFun_ne_zero (hN : 2 ≤ N) (x : configOpens N) : rSqFun K x ≠ 0 := by
  rw [rSqFun_apply_eq_algebraMap]
  intro h0
  exact (rSqFun_pos hN x).ne' ((RingHom.injective (algebraMap ℝ K)) (h0.trans (map_zero _).symm))

/-- Euler radial derivative operator `r ∂_r = ∑ i, x_i ∂_i` on `SmoothConfigFun N K`. -/
def radialDerivOp : ConfigOp N K :=
  ∑ i : Fin N, coordMulOp K i * partialDerivOp i

theorem radialDerivOp_def :
    radialDerivOp (N := N) K = ∑ i : Fin N, coordMulOp K i * partialDerivOp i := by
  rfl

@[simp]
theorem radialDerivOp_apply (f : SmoothConfigFun N K) :
    radialDerivOp K f = ∑ i : Fin N, coordFun K i * partialDerivOp i f := by
  simp [radialDerivOp_def]

/-- Euclidean Laplacian `∂^2 = ∑ i, ∂_i^2` on `SmoothConfigFun N K`. -/
def laplacianOp : ConfigOp N K :=
  ∑ i : Fin N, partialDerivOp i * partialDerivOp i

theorem laplacianOp_def :
    laplacianOp (N := N) K = ∑ i : Fin N, partialDerivOp i * partialDerivOp i := by
  rfl

@[simp]
theorem laplacianOp_apply (f : SmoothConfigFun N K) :
    laplacianOp K f = ∑ i : Fin N, partialDerivOp i (partialDerivOp i f) := by
  simp [laplacianOp_def]

variable {K}

/-- Leibniz product rule for the Euler operator `r ∂_r`. -/
theorem radialDerivOp_mul (f g : SmoothConfigFun N K) :
    radialDerivOp K (f * g) = radialDerivOp K f * g + f * radialDerivOp K g := by
  simp only [radialDerivOp_apply, partialDerivOp_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem radialDerivOp_const (c : K) :
    radialDerivOp K (algebraMap K (SmoothConfigFun N K) c) = 0 := by
  simp only [radialDerivOp_apply, partialDerivOp_const, mul_zero, Finset.sum_const_zero]

theorem radialDerivOp_coordFun (i : Fin N) :
    radialDerivOp K (coordFun K i) = coordFun K i := by
  simp only [radialDerivOp_apply, partialDerivOp_coordFun, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coordinate derivative `∂_i (r^2) = 2 x_i`. -/
theorem partialDerivOp_rSqFun (i : Fin N) :
    partialDerivOp i (rSqFun K) = (2 : K) • coordFun K i := by
  rw [rSqFun_def, map_sum]
  have hterm : ∀ j : Fin N, partialDerivOp i (coordFun K j * coordFun K j) =
      if i = j then (2 : K) • coordFun K j else 0 := fun j ↦ by
    rw [partialDerivOp_mul, partialDerivOp_coordFun]; split_ifs <;> simp [two_smul]
  simp [hterm]

/-- Euler homogeneity `(r ∂_r)(r^2) = 2 r^2`. -/
theorem radialDerivOp_rSqFun :
    radialDerivOp K (rSqFun (N := N) K) = (2 : K) • rSqFun K := by
  simp_rw [radialDerivOp_apply, partialDerivOp_rSqFun, mul_smul_comm, ← Finset.smul_sum,
    rSqFun_def]

/-- Euler homogeneity identity `(r ∂_r) p = d • p` for homogeneous polynomials of degree `d`. -/
theorem radialDerivOp_polyToSmooth_of_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin N) K}
    (hp : p.IsHomogeneous d) :
    radialDerivOp K (polyToSmooth K p) = (d : K) • polyToSmooth K p := by
  rw [radialDerivOp_apply]
  simp_rw [partialDerivOp_polyToSmooth, ← polyToSmooth_X (N := N) K, ← map_mul, ← map_sum]
  rw [hp.sum_X_mul_pderiv, map_nsmul, Nat.cast_smul_eq_nsmul]

theorem permOp_rSqFun (σ : Equiv.Perm (Fin N)) :
    permOp K σ (rSqFun K) = rSqFun K := by
  rw [rSqFun_def, map_sum]
  simp_rw [permOp_mul_apply, permOp_coordFun]
  exact Equiv.sum_comp σ fun i ↦ coordFun K i * coordFun K i

theorem swapOp_rSqFun (i j : Fin N) :
    swapOp K i j (rSqFun K) = rSqFun K := by
  rw [swapOp_eq_permOp]; exact permOp_rSqFun (Equiv.swap i j)

/-- Permutation invariance `[s_σ, r ∂_r] = 0` of the Euler radial derivative. -/
theorem permOp_radialDerivOp (σ : Equiv.Perm (Fin N)) :
    permOp K σ * radialDerivOp K = radialDerivOp K * permOp K σ := by
  ext f x
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  simp only [radialDerivOp_apply, map_sum, permOp_mul_apply, permOp_coordFun]
  have hcomm : ∀ i : Fin N, permOp K σ (partialDerivOp i f) =
      partialDerivOp (σ i) (permOp K σ f) := fun i ↦ by
    simpa [mul_apply_eq_comp] using
      congrFun (congrArg DFunLike.coe (permOp_mul_partialDerivOp K σ i)) f
  simp_rw [hcomm]
  exact congrArg (fun g : SmoothConfigFun N K ↦ g x)
    (Equiv.sum_comp σ fun i ↦ coordFun K i * partialDerivOp i (permOp K σ f))

theorem swapOp_radialDerivOp (i j : Fin N) :
    swapOp K i j * radialDerivOp K = radialDerivOp K * swapOp K i j := by
  rw [swapOp_eq_permOp]; exact permOp_radialDerivOp (Equiv.swap i j)

/-- Permutation invariance `[s_σ, ∂^2] = 0` of the Euclidean Laplacian. -/
theorem permOp_laplacianOp (σ : Equiv.Perm (Fin N)) :
    permOp K σ * laplacianOp K = laplacianOp K * permOp K σ := by
  rw [laplacianOp_def, Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ i : Fin N, permOp K σ * (partialDerivOp i * partialDerivOp i) =
      (partialDerivOp (σ i) * partialDerivOp (σ i)) * permOp K σ := fun i ↦ by
    rw [← mul_assoc, permOp_mul_partialDerivOp, mul_assoc, permOp_mul_partialDerivOp, ← mul_assoc]
  simp_rw [hterm]
  exact Equiv.sum_comp σ fun i ↦ (partialDerivOp i * partialDerivOp i) * permOp K σ

theorem swapOp_laplacianOp (i j : Fin N) :
    swapOp K i j * laplacianOp K = laplacianOp K * swapOp K i j := by
  rw [swapOp_eq_permOp]; exact permOp_laplacianOp (Equiv.swap i j)

end RadialAndDifferentialOps

section GaussianFactor

variable {N : ℕ} (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

private lemma contDiff_gaussian_global :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Fin N → ℝ ↦ algebraMap ℝ K (Real.exp (-(∑ i : Fin N, (x i) ^ 2) / 2))) := by
  have heq :
      (fun x : Fin N → ℝ ↦ algebraMap ℝ K (Real.exp (-(∑ i : Fin N, (x i) ^ 2) / 2))) =
        fun x ↦ realToKCLM K (Real.exp (-(∑ i : Fin N, (x i) ^ 2) / 2)) := by
    ext x; simp [realToKCLM_apply]
  rw [heq]
  exact (realToKCLM K).contDiff.comp (Real.contDiff_exp.comp (contDiff_sumSq.neg.div_const 2))

/-- Gaussian ground-state factor `exp (-r^2 / 2)` on `configSpace N`. -/
def gaussianFun : SmoothConfigFun N K :=
  SmoothMap.ofContDiff
    (fun x : Fin N → ℝ ↦ algebraMap ℝ K (Real.exp (-(∑ i : Fin N, (x i) ^ 2) / 2)))
    (contDiff_gaussian_global K)

variable {K}

@[simp]
theorem gaussianFun_apply (x : configOpens N) :
    gaussianFun K x = algebraMap ℝ K (Real.exp (-(∑ i : Fin N, (x.1 i) ^ 2) / 2)) := by
  rfl

/-- Pointwise non-vanishing of the Gaussian factor `exp (-r^2 / 2)` on `configSpace N`. -/
theorem gaussianFun_ne_zero (x : configOpens N) : gaussianFun K x ≠ 0 := by
  rw [gaussianFun_apply]; intro h0
  exact Real.exp_ne_zero _
    ((RingHom.injective (algebraMap ℝ K)) (h0.trans (map_zero _).symm))

/-- Permutation invariance of the Gaussian factor `exp (-r^2 / 2)`. -/
theorem permOp_gaussianFun (σ : Equiv.Perm (Fin N)) :
    permOp K σ (gaussianFun K) = gaussianFun K := by
  ext x; simp only [permOp_apply, gaussianFun_apply, Function.comp_apply]
  rw [Equiv.sum_comp σ fun i ↦ (x.1 i) ^ 2]

theorem swapOp_gaussianFun (i j : Fin N) :
    swapOp K i j (gaussianFun K) = gaussianFun K := by
  rw [swapOp_eq_permOp]; exact permOp_gaussianFun (Equiv.swap i j)

/-- Coordinate derivative `∂_i (exp (-r^2 / 2)) = -x_i exp (-r^2 / 2)`. -/
theorem partialDerivOp_gaussianFun (i : Fin N) :
    partialDerivOp i (gaussianFun K) = -(coordFun K i * gaussianFun K) := by
  ext x
  have hdf :
      HasDerivAt
        (fun t : ℝ ↦
          Real.exp (-(∑ j : Fin N, ((x.1 + t • (Pi.single i 1 : Fin N → ℝ)) j) ^ 2) / 2))
        (-(x.1 i * Real.exp (-(∑ j : Fin N, (x.1 j) ^ 2) / 2))) 0 := by
    have h := ((hasDerivAt_line_sumSq x.1 i).neg.div_const 2).exp
    convert h using 1; simp only [Pi.neg_apply, zero_smul, add_zero]; ring
  have hpart := partialDerivOp_ofGlobal_algebraMap (gaussianFun K)
    (fun y : Fin N → ℝ ↦ Real.exp (-(∑ j : Fin N, (y j) ^ 2) / 2))
    (fun y ↦ gaussianFun_apply y) (contDiff_gaussian_global K).contDiffOn i x hdf
  rw [hpart]; simp [map_neg, map_mul]

/-- Radial derivative `(r ∂_r)(exp (-r^2 / 2)) = -r^2 exp (-r^2 / 2)`. -/
theorem radialDerivOp_gaussianFun :
    radialDerivOp K (gaussianFun (N := N) K) = -(rSqFun K * gaussianFun K) := by
  simp_rw [radialDerivOp_apply, partialDerivOp_gaussianFun, mul_neg, Finset.sum_neg_distrib,
    ← mul_assoc, ← Finset.sum_mul, ← rSqFun_def]

end GaussianFactor

section VandermondeWeight

variable {N : ℕ}

private def orderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

private lemma abs_rpow_eq_sq_rpow (u g : ℝ) : |u| ^ g = (u ^ 2) ^ (g / 2) := by
  by_cases hu : u = 0
  · subst hu
    by_cases hg : g = 0 <;> simp [hg]
  · have hpos : 0 < |u| := abs_pos.mpr hu
    calc
      |u| ^ g = |u| ^ ((2 : ℝ) * (g / 2)) := by ring_nf
      _ = (|u| ^ (2 : ℝ)) ^ (g / 2) := Real.rpow_mul hpos.le 2 (g / 2)
      _ = (u ^ 2) ^ (g / 2) := by norm_cast; rw [sq_abs]

section
variable (K : Type*) [NormedField K] [NormedAlgebra ℝ K]

private lemma contDiffOn_pairAbsPow (g : ℝ) {i j : Fin N} (hij : i ≠ j) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Fin N → ℝ ↦ algebraMap ℝ K (((x i - x j) ^ 2) ^ (g / 2))) (configOpens N) := by
  intro x hx
  have hsq_ne : (x i - x j) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero_of_mem_configSpace hx hij)
  have hsq : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin N → ℝ ↦ (y i - y j) ^ 2) x :=
    (((contDiff_coord_real i).sub (contDiff_coord_real j)).pow 2).contDiffAt
  have hrpow := ((Real.contDiffAt_rpow_const_of_ne (p := g / 2) hsq_ne).comp x hsq)
  simpa [Function.comp_def, realToKCLM_apply] using
    ((realToKCLM K).contDiff.contDiffAt.comp x hrpow).contDiffWithinAt

private def pairAbsPowFun (g : ℝ) (i j : Fin N) : SmoothConfigFun N K :=
  if hij : i = j then 1
  else
    SmoothMap.ofContDiffOn (fun x : Fin N → ℝ ↦ algebraMap ℝ K (((x i - x j) ^ 2) ^ (g / 2)))
      (contDiffOn_pairAbsPow K g hij)

private lemma pairAbsPowFun_apply_of_ne (g : ℝ) {i j : Fin N} (hij : i ≠ j) (x : configOpens N) :
    pairAbsPowFun K g i j x = algebraMap ℝ K (((x.1 i - x.1 j) ^ 2) ^ (g / 2)) := by
  simp [pairAbsPowFun, hij]

private lemma partialDerivOp_pairAbsPowFun (g : ℝ) (k : Fin N) {i j : Fin N} (hij : i ≠ j) :
    partialDerivOp k (pairAbsPowFun K g i j) =
      (if k = i then algebraMap ℝ K g • invDiffFun K i j
        else if k = j then algebraMap ℝ K g • invDiffFun K j i else 0) *
          pairAbsPowFun K g i j := by
  ext x
  have hu : x.1 i - x.1 j ≠ 0 := sub_ne_zero_of_mem_configSpace x.2 hij
  have hsq : 0 < (x.1 i - x.1 j) ^ 2 := sq_pos_of_ne_zero hu
  have hdf_base :
      HasDerivAt (fun t : ℝ ↦ (((x.1 + t • (Pi.single k 1 : Fin N → ℝ)) i -
          (x.1 + t • (Pi.single k 1 : Fin N → ℝ)) j) ^ 2) ^ (g / 2))
        (2 * (x.1 i - x.1 j) *
          ((Pi.single k 1 : Fin N → ℝ) i - (Pi.single k 1 : Fin N → ℝ) j) *
          (g / 2) * ((x.1 i - x.1 j) ^ 2) ^ (g / 2 - 1)) 0 := by
    have hdiff := (hasDerivAt_line_coord x.1 k i).fun_sub (hasDerivAt_line_coord x.1 k j)
    have hpow : HasDerivAt (fun t : ℝ ↦ ((x.1 + t • (Pi.single k 1 : Fin N → ℝ)) i -
        (x.1 + t • (Pi.single k 1 : Fin N → ℝ)) j) ^ 2)
        (2 * (x.1 i - x.1 j) *
          ((Pi.single k 1 : Fin N → ℝ) i - (Pi.single k 1 : Fin N → ℝ) j)) 0 := by
      simpa [zero_smul, add_zero, pow_one] using hdiff.fun_pow 2
    simpa [zero_smul, add_zero] using
      hpow.rpow_const (Or.inl (by simpa [zero_smul] using hsq.ne'))
  have hval :
      2 * (x.1 i - x.1 j) * ((Pi.single k 1 : Fin N → ℝ) i - (Pi.single k 1 : Fin N → ℝ) j) *
        (g / 2) * ((x.1 i - x.1 j) ^ 2) ^ (g / 2 - 1) =
        g * ((Pi.single k 1 : Fin N → ℝ) i - (Pi.single k 1 : Fin N → ℝ) j) *
          (x.1 i - x.1 j)⁻¹ * ((x.1 i - x.1 j) ^ 2) ^ (g / 2) := by
    rw [Real.rpow_sub hsq, Real.rpow_one]
    field_simp [hu]
  rw [hval] at hdf_base
  have hpart := partialDerivOp_ofGlobal_algebraMap (pairAbsPowFun K g i j)
    (fun y : Fin N → ℝ ↦ ((y i - y j) ^ 2) ^ (g / 2))
    (fun y ↦ pairAbsPowFun_apply_of_ne K g hij y) (contDiffOn_pairAbsPow K g hij) k x hdf_base
  rw [hpart, mul_apply, pairAbsPowFun_apply_of_ne K g hij]
  by_cases hki : k = i
  · subst hki
    simp [hij, invDiffFun_apply_of_ne K hij, Algebra.smul_def, mul_assoc]
  · by_cases hkj : k = j
    · subst hkj
      have hji : k ≠ i := Ne.symm hij
      simp only [hki, ↓reduceIte, smul_apply, invDiffFun_apply_of_ne K hji,
        Pi.single_eq_of_ne (Ne.symm hki), Pi.single_eq_same, zero_sub]
      rw [smul_eq_mul, ← map_inv₀, ← map_mul, ← map_mul]
      congr 1
      have hneg : (x.1 i - x.1 k)⁻¹ * (-1 : ℝ) = (x.1 k - x.1 i)⁻¹ := by
        rw [mul_neg_one, ← inv_neg, neg_sub]
      calc
        g * -1 * (x.1 i - x.1 k)⁻¹ * ((x.1 i - x.1 k) ^ 2) ^ (g / 2)
            = g * ((x.1 i - x.1 k)⁻¹ * (-1 : ℝ)) * ((x.1 i - x.1 k) ^ 2) ^ (g / 2) := by ring
        _ = g * (x.1 k - x.1 i)⁻¹ * ((x.1 i - x.1 k) ^ 2) ^ (g / 2) := by rw [hneg]
    · simp [hki, hkj]

end

/-- Smooth Vandermonde weight `∏_{i < j} |x_i - x_j|^g` on `configSpace N`. -/
def vandermondeFun (g : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    SmoothConfigFun N K :=
  ∏ p ∈ orderedPairs N, pairAbsPowFun K g p.1 p.2

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

@[simp]
theorem vandermondeFun_apply (g : ℝ) (x : configOpens N) :
    vandermondeFun g K x =
      algebraMap ℝ K (∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        |x.1 p.1 - x.1 p.2| ^ g) := by
  simp only [vandermondeFun, prod_apply, map_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rw [pairAbsPowFun_apply_of_ne K g (ne_of_lt hp_lt), abs_rpow_eq_sq_rpow]

theorem vandermondeFun_zero : vandermondeFun (N := N) 0 K = 1 := by
  ext x; simp

/-- Multiplicative exponent additivity for the Vandermonde weight `ϕ`. -/
theorem vandermondeFun_add (g h : ℝ) :
    vandermondeFun (N := N) (g + h) K = vandermondeFun g K * vandermondeFun h K := by
  ext x
  simp only [vandermondeFun_apply, mul_apply, ← map_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hne : x.1 p.1 - x.1 p.2 ≠ 0 :=
    sub_ne_zero_of_mem_configSpace x.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
  exact Real.rpow_add (abs_pos.mpr hne) g h

/-- Inverse relation `ϕ(g) * ϕ(-g) = 1` on `configSpace N`. -/
theorem vandermondeFun_mul_neg (g : ℝ) :
    vandermondeFun (N := N) g K * vandermondeFun (-g) K = 1 := by
  rw [← vandermondeFun_add, add_neg_cancel, vandermondeFun_zero]

/-- Pointwise non-vanishing of the Vandermonde weight `ϕ` on `configSpace N`. -/
theorem vandermondeFun_ne_zero (g : ℝ) (x : configOpens N) :
    vandermondeFun g K x ≠ 0 := by
  rw [vandermondeFun_apply]
  intro h0
  have hprod :
      ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        |x.1 p.1 - x.1 p.2| ^ g = 0 :=
    (RingHom.injective (algebraMap ℝ K)) (h0.trans (map_zero _).symm)
  obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hne : x.1 p.1 - x.1 p.2 ≠ 0 :=
    sub_ne_zero_of_mem_configSpace x.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hne) g).ne' hp0

/-- Permutation invariance of the Vandermonde weight `ϕ`. -/
theorem permOp_vandermondeFun (g : ℝ) (σ : Equiv.Perm (Fin N)) :
    permOp K σ (vandermondeFun g K) = vandermondeFun g K := by
  ext x
  simp only [permOp_apply, vandermondeFun_apply, Function.comp_apply]
  congr 1
  refine Finset.prod_bij (fun p _ ↦ if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1))
    ?_ ?_ ?_ ?_
  · intro p hp
    have hne : σ p.1 ≠ σ p.2 := σ.injective.ne (ne_of_lt (Finset.mem_filter.mp hp).2)
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    split_ifs with hσ <;> [exact hσ; exact lt_of_le_of_ne (not_lt.mp hσ) hne.symm]
  · intro p hp q hq hpq
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    split_ifs at hpq with hσp hσq
    · exact Prod.ext (σ.injective (congrArg Prod.fst hpq)) (σ.injective (congrArg Prod.snd hpq))
    · have h1 := σ.injective (congrArg Prod.fst hpq)
      have h2 := σ.injective (congrArg Prod.snd hpq)
      exact absurd (h1 ▸ h2 ▸ hp_lt) (lt_asymm hq_lt)
    · have h1 := σ.injective (congrArg Prod.fst hpq)
      have h2 := σ.injective (congrArg Prod.snd hpq)
      exact absurd (h1 ▸ h2 ▸ hp_lt) (lt_asymm hq_lt)
    · exact Prod.ext (σ.injective (congrArg Prod.snd hpq)) (σ.injective (congrArg Prod.fst hpq))
  · intro q hq
    have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hne : σ.symm q.1 ≠ σ.symm q.2 := σ.symm.injective.ne (ne_of_lt hlt)
    by_cases hsym : σ.symm q.1 < σ.symm q.2
    · exact ⟨(σ.symm q.1, σ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsym⟩,
        by simp [hlt]⟩
    · exact ⟨(σ.symm q.2, σ.symm q.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hsym) hne.symm⟩,
        by simp [not_lt.mpr hlt.le]⟩
  · intro p _; split_ifs <;> simp [abs_sub_comm]

theorem swapOp_vandermondeFun (g : ℝ) (i j : Fin N) :
    swapOp K i j (vandermondeFun g K) = vandermondeFun g K := by
  rw [swapOp_eq_permOp]; exact permOp_vandermondeFun g (Equiv.swap i j)

/-- Logarithmic derivative `∂_i ϕ = g (∑_{j ≠ i} (x_i - x_j)⁻¹) ϕ` of the Vandermonde weight. -/
theorem partialDerivOp_vandermondeFun (g : ℝ) (i : Fin N) :
    partialDerivOp i (vandermondeFun g K) =
      (algebraMap ℝ K g • ∑ j ∈ Finset.univ.erase i, invDiffFun K i j) * vandermondeFun g K := by
  classical
  rw [vandermondeFun, partialDerivOp_prod]
  have hterm :
      ∑ p ∈ orderedPairs N,
        partialDerivOp i (pairAbsPowFun K g p.1 p.2) *
          ∏ q ∈ (orderedPairs N).erase p, pairAbsPowFun K g q.1 q.2 =
      (∑ p ∈ orderedPairs N,
        (if i = p.1 then algebraMap ℝ K g • invDiffFun K p.1 p.2
          else if i = p.2 then algebraMap ℝ K g • invDiffFun K p.2 p.1 else 0)) *
        vandermondeFun g K := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [partialDerivOp_pairAbsPowFun K g i (ne_of_lt (Finset.mem_filter.mp hp).2), mul_assoc,
      Finset.mul_prod_erase (orderedPairs N) (fun q ↦ pairAbsPowFun K g q.1 q.2) hp]
    rfl
  rw [hterm]
  congr 1
  have hsplit :
      (∑ p ∈ orderedPairs N,
        (if i = p.1 then algebraMap ℝ K g • invDiffFun K p.1 p.2
          else if i = p.2 then algebraMap ℝ K g • invDiffFun K p.2 p.1 else 0)) =
      (∑ p ∈ orderedPairs N, if i = p.1 then algebraMap ℝ K g • invDiffFun K p.1 p.2 else 0) +
      (∑ p ∈ orderedPairs N, if i = p.2 then algebraMap ℝ K g • invDiffFun K p.2 p.1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.mp hp).2
    by_cases h1 : i = p.1
    · simp only [h1, hne, ↓reduceIte, add_zero]
    · simp only [h1, ↓reduceIte, zero_add]
  have h1 :
      (∑ p ∈ orderedPairs N, if i = p.1 then algebraMap ℝ K g • invDiffFun K p.1 p.2 else 0) =
      ∑ j ∈ Finset.univ.filter (i < ·), algebraMap ℝ K g • invDiffFun K i j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.2)
      (fun p hp ↦ by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, hp.2 ▸ (Finset.mem_filter.mp hp.1).2⟩)
      (fun p hp q hq hpq ↦ by
        rw [Finset.mem_filter] at hp hq; exact Prod.ext (hp.2.symm.trans hq.2) hpq)
      (fun j hj ↦ ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [← (Finset.mem_filter.mp hp).2])
  have h2 :
      (∑ p ∈ orderedPairs N, if i = p.2 then algebraMap ℝ K g • invDiffFun K p.2 p.1 else 0) =
      ∑ j ∈ Finset.univ.filter (· < i), algebraMap ℝ K g • invDiffFun K i j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p hp ↦ by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, hp.2 ▸ (Finset.mem_filter.mp hp.1).2⟩)
      (fun p hp q hq hpq ↦ by
        rw [Finset.mem_filter] at hp hq; exact Prod.ext hpq (hp.2.symm.trans hq.2))
      (fun j hj ↦ ⟨(j, i), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩, rfl⟩)
      (fun p hp ↦ by rw [← (Finset.mem_filter.mp hp).2])
  rw [hsplit, h1, h2, ← Finset.sum_union]
  · have hunion : Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) =
        Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
    rw [hunion, ← Finset.smul_sum]
  · rw [Finset.disjoint_filter]; exact fun j _ hlt hgt ↦ lt_asymm hlt hgt

/-- Euler homogeneity `(r ∂_r) ϕ = \frac{1}{2} g N (N - 1) ϕ` of the Vandermonde weight. -/
theorem radialDerivOp_vandermondeFun (g : ℝ) :
    radialDerivOp K (vandermondeFun (N := N) g K) =
      algebraMap ℝ K (g * (N : ℝ) * ((N : ℝ) - 1) / 2) • vandermondeFun g K := by
  classical
  rw [radialDerivOp_apply]
  simp_rw [partialDerivOp_vandermondeFun, smul_mul_assoc, mul_smul_comm, ← Finset.smul_sum,
    ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  have hS :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coordFun K i * invDiffFun K i j =
      algebraMap ℝ K (((N : ℝ) * ((N : ℝ) - 1)) / 2) • (1 : SmoothConfigFun N K) := by
    let S : SmoothConfigFun N K :=
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coordFun K i * invDiffFun K i j
    have h_erase : ∀ (f : Fin N → Fin N → SmoothConfigFun N K) (i : Fin N),
        ∑ j ∈ Finset.univ.erase i, f i j = ∑ j : Fin N, if j = i then 0 else f i j := by
      intro f i
      rw [← Finset.add_sum_erase _ (fun j ↦ if j = i then (0 : SmoothConfigFun N K) else f i j)
        (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      exact (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]).symm
    have hS_swap : S =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, coordFun K j * invDiffFun K j i := by
      dsimp [S]
      rw [Finset.sum_congr rfl fun i _ ↦ h_erase (fun i j ↦ coordFun K i * invDiffFun K i j) i,
        Finset.sum_congr rfl fun i _ ↦ h_erase (fun i j ↦ coordFun K j * invDiffFun K j i) i,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : j = i <;> [simp [hij]; simp [hij, Ne.symm hij]]
    have h2S : algebraMap ℝ K 2 • S =
        ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : SmoothConfigFun N K) := by
      calc algebraMap ℝ K 2 • S = S + S := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one, add_smul, one_smul]
        _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              (coordFun K i * invDiffFun K i j + coordFun K j * invDiffFun K j i) := by
          nth_rw 2 [hS_swap]; simp only [S, ← Finset.sum_add_distrib]
        _ = ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : SmoothConfigFun N K) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          rw [invDiffFun_swap, mul_neg, neg_add_eq_sub, ← sub_mul,
            coord_sub_mul_invDiffFun K (Finset.mem_erase.mp hj).1]
    have hcard :
        (∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (1 : SmoothConfigFun N K)) =
        algebraMap ℝ K ((N : ℝ) * ((N : ℝ) - 1)) • (1 : SmoothConfigFun N K) := by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rcases eq_or_ne N 0 with rfl | hN0
      · simp
      · ext x; simp [Algebra.smul_def, Nat.cast_sub (Nat.pos_of_ne_zero hN0)]
    rw [hcard] at h2S
    calc S = (1 : K) • S := (one_smul K S).symm
      _ = (algebraMap ℝ K 2⁻¹ * algebraMap ℝ K 2) • S := by
        rw [← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), map_one]
      _ = algebraMap ℝ K 2⁻¹ • (algebraMap ℝ K 2 • S) := mul_smul _ _ _
      _ = algebraMap ℝ K 2⁻¹ •
            (algebraMap ℝ K ((N : ℝ) * ((N : ℝ) - 1)) • (1 : SmoothConfigFun N K)) := by rw [h2S]
      _ = algebraMap ℝ K (((N : ℝ) * ((N : ℝ) - 1)) / 2) • (1 : SmoothConfigFun N K) := by
        rw [smul_smul, ← map_mul]; congr 2; ring
  rw [hS, smul_mul_assoc, one_mul, smul_smul, ← map_mul]
  congr 2; ring

end VandermondeWeight

section RadialPowers

variable {N : ℕ}

private lemma contDiffOn_rPow (hN : 2 ≤ N) (a : ℝ) (K : Type*) [NormedField K]
    [NormedAlgebra ℝ K] :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : Fin N → ℝ ↦ algebraMap ℝ K ((∑ i : Fin N, (x i) ^ 2) ^ (a / 2)))
      (configOpens N) := by
  intro x hx
  have hne : (∑ i : Fin N, (x i) ^ 2) ≠ 0 := (rSqFun_pos hN ⟨x, hx⟩).ne'
  have hrpow :=
    (Real.contDiffAt_rpow_const_of_ne (p := a / 2) hne).comp x contDiff_sumSq.contDiffAt
  simpa [Function.comp_def, realToKCLM_apply] using
    ((realToKCLM K).contDiff.contDiffAt.comp x hrpow).contDiffWithinAt

/-- Smooth radial power `r^a = (∑ i, x_i^2)^(a / 2)` on `configSpace N` for `2 ≤ N`. -/
def rPowFun (hN : 2 ≤ N) (a : ℝ) (K : Type*) [NormedField K] [NormedAlgebra ℝ K] :
    SmoothConfigFun N K :=
  SmoothMap.ofContDiffOn
    (fun x : Fin N → ℝ ↦ algebraMap ℝ K ((∑ i : Fin N, (x i) ^ 2) ^ (a / 2)))
    (contDiffOn_rPow hN a K)

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

@[simp]
theorem rPowFun_apply (hN : 2 ≤ N) (a : ℝ) (x : configOpens N) :
    rPowFun hN a K x = algebraMap ℝ K ((∑ i : Fin N, (x.1 i) ^ 2) ^ (a / 2)) := by
  rfl

theorem rPowFun_ne_zero (hN : 2 ≤ N) (a : ℝ) (x : configOpens N) :
    rPowFun hN a K x ≠ 0 := by
  rw [rPowFun_apply]
  intro h0
  exact (Real.rpow_pos_of_pos (rSqFun_pos hN x) (a / 2)).ne'
    ((RingHom.injective (algebraMap ℝ K)) (h0.trans (map_zero _).symm))

/-- Zero-exponent identity `r^0 = 1` for radial powers (`2 ≤ N`). -/
theorem rPowFun_zero (hN : 2 ≤ N) :
    rPowFun hN 0 K = 1 := by
  ext x; simp

/-- Square identity `r^2 = ∑_i x_i^2` for radial powers (`2 ≤ N`). -/
theorem rPowFun_two (hN : 2 ≤ N) :
    rPowFun hN 2 K = rSqFun K := by
  ext x; simp

/-- Multiplicative exponent additivity `r^(a + b) = r^a * r^b` (`2 ≤ N`). -/
theorem rPowFun_add (hN : 2 ≤ N) (a b : ℝ) :
    rPowFun hN (a + b) K = rPowFun hN a K * rPowFun hN b K := by
  ext x
  simp only [rPowFun_apply, mul_apply, ← map_mul]
  congr 1
  rw [add_div]
  exact Real.rpow_add (rSqFun_pos hN x) (a / 2) (b / 2)

/-- Inverse identity `r^(-a) * r^a = 1` for radial powers (`2 ≤ N`). -/
theorem rPowFun_neg_mul (hN : 2 ≤ N) (a : ℝ) :
    rPowFun hN (-a) K * rPowFun hN a K = 1 := by
  rw [← rPowFun_add, neg_add_cancel, rPowFun_zero]

theorem permOp_rPowFun (hN : 2 ≤ N) (a : ℝ) (σ : Equiv.Perm (Fin N)) :
    permOp K σ (rPowFun hN a K) = rPowFun hN a K := by
  ext x
  simp only [permOp_apply, rPowFun_apply, Function.comp_apply]
  rw [Equiv.sum_comp σ fun i ↦ (x.1 i) ^ 2]

theorem swapOp_rPowFun (hN : 2 ≤ N) (a : ℝ) (i j : Fin N) :
    swapOp K i j (rPowFun hN a K) = rPowFun hN a K := by
  rw [swapOp_eq_permOp]; exact permOp_rPowFun hN a (Equiv.swap i j)

/-- Coordinate derivative `∂_i (r^a) = a x_i r^(a - 2)` for `2 ≤ N`. -/
theorem partialDerivOp_rPowFun (hN : 2 ≤ N) (a : ℝ) (i : Fin N) :
    partialDerivOp i (rPowFun hN a K) =
      algebraMap ℝ K a • (coordFun K i * rPowFun hN (a - 2) K) := by
  ext x
  have hpos := rSqFun_pos hN x
  have hdf :
      HasDerivAt
        (fun t : ℝ ↦
          (∑ j : Fin N, ((x.1 + t • (Pi.single i 1 : Fin N → ℝ)) j) ^ 2) ^ (a / 2))
        (a * (x.1 i * (∑ j : Fin N, (x.1 j) ^ 2) ^ ((a - 2) / 2))) 0 := by
    have h := (hasDerivAt_line_sumSq x.1 i).rpow_const (p := a / 2)
      (Or.inl (by simpa [zero_smul] using hpos.ne'))
    convert h using 1
    simp only [zero_smul, add_zero]
    rw [show a / 2 - 1 = (a - 2) / 2 by ring]
    ring
  have hpart := partialDerivOp_ofGlobal_algebraMap (rPowFun hN a K)
    (fun y : Fin N → ℝ ↦ (∑ j : Fin N, (y j) ^ 2) ^ (a / 2))
    (fun y ↦ rPowFun_apply hN a y) (contDiffOn_rPow hN a K) i x hdf
  rw [hpart]; simp [Algebra.smul_def]

/-- Euler homogeneity `(r ∂_r)(r^a) = a r^a` for `2 ≤ N`. -/
theorem radialDerivOp_rPowFun (hN : 2 ≤ N) (a : ℝ) :
    radialDerivOp K (rPowFun hN a K) = algebraMap ℝ K a • rPowFun hN a K := by
  rw [radialDerivOp_apply]
  simp_rw [partialDerivOp_rPowFun, mul_smul_comm, ← mul_assoc, ← Finset.smul_sum,
    ← Finset.sum_mul, ← rSqFun_def]
  rw [← rPowFun_two hN (K := K), ← rPowFun_add hN, show (2 : ℝ) + (a - 2) = a by ring]

/-- Radial Laplacian formula `∂^2 (r^a) = a (a + N - 2) r^(a - 2)` for `2 ≤ N`. -/
theorem laplacianOp_rPowFun (hN : 2 ≤ N) (a : ℝ) :
    laplacianOp K (rPowFun hN a K) =
      algebraMap ℝ K (a * (a + N - 2)) • rPowFun hN (a - 2) K := by
  rw [laplacianOp_apply]
  simp_rw [partialDerivOp_rPowFun, map_smul, partialDerivOp_mul, partialDerivOp_coordFun]
  simp only [reduceIte, one_mul, ← Finset.smul_sum, Finset.sum_add_distrib]
  have hsum1 : ∑ _i : Fin N, rPowFun hN (a - 2) K =
      algebraMap ℝ K (N : ℝ) • rPowFun hN (a - 2) K := by
    simp [Algebra.smul_def, Finset.sum_const]
  have hsum2 : ∑ i : Fin N, coordFun K i * partialDerivOp i (rPowFun hN (a - 2) K) =
      algebraMap ℝ K (a - 2) • rPowFun hN (a - 2) K := by
    rw [← radialDerivOp_apply, radialDerivOp_rPowFun]
  rw [hsum1, hsum2, ← add_smul, smul_smul, ← map_add, ← map_mul]
  congr 2; ring

end RadialPowers

section PolynomialFunctionsAndInjectivity

variable {N : ℕ} {K : Type*} [NormedField K] [NormedAlgebra ℝ K]

/-- Composition `P(r^2)` of a univariate polynomial with the squared radial function. -/
def compRSqFun (P : Polynomial K) : SmoothConfigFun N K :=
  Polynomial.aeval (rSqFun K) P

theorem compRSqFun_def (P : Polynomial K) :
    compRSqFun (N := N) P = Polynomial.aeval (rSqFun K) P := by
  rfl

@[simp]
theorem compRSqFun_apply (P : Polynomial K) (x : configOpens N) :
    compRSqFun (N := N) P x = P.eval (rSqFun K x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [compRSqFun_def, map_add, add_apply, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n a =>
    simp only [compRSqFun_def, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_apply, smooth_pow_apply, smul_eq_mul,
      Polynomial.eval_monomial]

private lemma permOp_pow (σ : Equiv.Perm (Fin N)) (f : SmoothConfigFun N K) (n : ℕ) :
    permOp K σ (f ^ n) = (permOp K σ f) ^ n := by
  induction n with
  | zero => simp [permOp_one_apply]
  | succ n ih => simp [pow_succ, permOp_mul_apply, ih]

/-- Permutation invariance of radial polynomial compositions `P(r^2)`. -/
theorem permOp_compRSqFun (σ : Equiv.Perm (Fin N)) (P : Polynomial K) :
    permOp K σ (compRSqFun P) = compRSqFun P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [compRSqFun_def, map_add] at hp hq ⊢; rw [hp, hq]
  | monomial n a =>
    simp only [compRSqFun_def, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_smul, permOp_pow, permOp_rSqFun]

theorem swapOp_compRSqFun (i j : Fin N) (P : Polynomial K) :
    swapOp K i j (compRSqFun P) = compRSqFun P := by
  rw [swapOp_eq_permOp]; exact permOp_compRSqFun (Equiv.swap i j) P

private lemma partialDerivOp_pow (i : Fin N) (f : SmoothConfigFun N K) (n : ℕ) :
    partialDerivOp i (f ^ (n + 1)) = ((n + 1 : ℕ) : K) • (partialDerivOp i f * f ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, partialDerivOp_mul, ih]; ext x
    simp only [add_apply, mul_apply, smul_apply, smooth_pow_apply, Nat.cast_add, Nat.cast_one]
    ring

/-- Chain rule `∂_i (P(r^2)) = 2 x_i P'(r^2)` for radial polynomial compositions. -/
theorem partialDerivOp_compRSqFun (i : Fin N) (P : Polynomial K) :
    partialDerivOp i (compRSqFun P) =
      (2 : K) • (coordFun K i * compRSqFun P.derivative) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [compRSqFun_def, map_add] at hp hq ⊢; rw [hp, hq, mul_add, smul_add]
  | monomial n a =>
    cases n with
    | zero =>
      simp only [compRSqFun_def, Polynomial.monomial_zero_left, Polynomial.aeval_C,
        partialDerivOp_const, Polynomial.derivative_C, map_zero, mul_zero, smul_zero]
    | succ n =>
      simp only [compRSqFun_def, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, partialDerivOp_pow, partialDerivOp_rSqFun,
        Polynomial.derivative_monomial, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      ext x; simp only [smul_apply, mul_apply, smooth_pow_apply]; ring

/-- Radial chain rule `(r ∂_r)(P(r^2)) = 2 r^2 P'(r^2)`. -/
theorem radialDerivOp_compRSqFun (P : Polynomial K) :
    radialDerivOp K (compRSqFun (N := N) P) = (2 : K) • (rSqFun K * compRSqFun P.derivative) := by
  rw [radialDerivOp_apply]
  simp_rw [partialDerivOp_compRSqFun, mul_smul_comm, ← Finset.smul_sum, ← mul_assoc,
    ← Finset.sum_mul, ← rSqFun_def]

variable (K)

/-- The canonical polynomial embedding `polyToSmooth : MvPolynomial (Fin N) K →ₐ[K] ...`
is injective on `configSpace N`. -/
theorem polyToSmooth_injective :
    Function.Injective (polyToSmooth (N := N) K) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  let s : Fin N → Set ℝ := fun i ↦ Set.Ioo ((i : ℝ) - 1 / 4) ((i : ℝ) + 1 / 4)
  let t : Fin N → Set K := fun i ↦ (algebraMap ℝ K) '' s i
  have ht_inf : ∀ i : Fin N, (t i).Infinite := fun i ↦
    (Set.Ioo_infinite (by linarith)).image (RingHom.injective (algebraMap ℝ K)).injOn
  have hpi_sub : ∀ x ∈ Set.pi Set.univ s, x ∈ configSpace N := by
    intro x hx; rw [mem_configSpace_iff]
    intro i j _; by_contra hij
    have hi := hx i (Set.mem_univ i); have hj := hx j (Set.mem_univ j)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hi.2, hj.1, (by exact_mod_cast hlt : (i : ℝ) + 1 ≤ j)]
    · linarith [hi.1, hj.2, (by exact_mod_cast hgt : (j : ℝ) + 1 ≤ i)]
  refine MvPolynomial.funext_set t ht_inf fun y hy ↦ ?_
  choose x hx_mem hx_eq using fun i ↦ hy i (Set.mem_univ i)
  have hval := congrArg (fun f : SmoothConfigFun N K ↦ f ⟨x, hpi_sub x fun i _ ↦ hx_mem i⟩) hp
  rw [polyToSmooth_apply, zero_apply] at hval
  simpa [hx_eq] using hval

end PolynomialFunctionsAndInjectivity

end Papers.arxiv_2306_17677
