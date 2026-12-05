module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Chakrabarti, Isaac Cinzori, Ishani
   Gaidhane, Jonathan Gregory, Mary Wright, "Bergman kernels of monomial polyhedra",
   arXiv:2308.05834, https://arxiv.org/abs/2308.05834, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127723. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Divisibility.Units
public import Papers.arxiv_2308_05834.DeckAlgebra
public import Papers.arxiv_2308_05834.PolydiscBergman

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Main Theorem: Explicit Rational Formula and Canonicity of the Bergman Kernel of $\mathcal{U}_B$

Proof of the main theorem of Chakrabarti–Cinzori–Gaidhane–Gregory–Wright (Section 2.4 and
Sections 4.1, 4.6): Bell's transformation formula for the quotient covering
$\phi_{\mathrm{adj}\, B} : \Omega \to \mathcal{U}_B$, the explicit rational Bergman kernel
formula (Eq. (2.9)) on all of $\mathcal{U}_B \times \mathcal{U}_B$, canonicity
(coprimality of the numerator and denominator polynomials in $\mathbb{C}[t_1, \dots, t_n]$), and
an intended-domain joint non-vacuity witness with $n = 2$ and $\det B = 2$.

## Main declarations

* `monomialKernelFormula`: the rational candidate Bergman kernel expression of Eq. (2.9).
* `bergmanKernel_monomialPolyhedron`, `bergmanKernel_monomialPolyhedron_tsum`: the explicit Bergman
  kernel formula (Eq. (2.9)) in polynomial and $\mathbb{N}^n$-series forms on all of
  $\mathcal{U}_B \times \mathcal{U}_B$.
* `bell_transformation_monomialPolyhedron`: Bell's transformation identity (Eqs. (4.2), (4.6)–(4.7))
  for $\phi_{\mathrm{adj}\, B}$ on $\Omega \cap (\mathbb{C}^*)^n$.
* `isRelPrime_monomialNumeratorPoly_monomialDenominatorPoly`: canonicity (coprimality of numerator
  and denominator in `MvPolynomial (Fin n) ℂ`).
* `bergmanKernel_monomialPolyhedron_main`, `nonUnimodularWitnessMatrix`,
  `exists_mainTheorem_intended_witness`: bundled unnumbered Main Theorem (Section 2.4) and concrete
  intended-domain witness with $n = 2$ and $\det B = 2$.

## Source correspondence (`main.tex`)

* Eqs. (4.2), (4.6), (4.7): `bell_transformation_monomialPolyhedron`.
* Eqs. (2.9)–(2.12) and Section 4.6 (canonicity): `bergmanKernel_monomialPolyhedron`,
  `bergmanKernel_monomialPolyhedron_tsum`,
  `isRelPrime_monomialNumeratorPoly_monomialDenominatorPoly`,
  `bergmanKernel_monomialPolyhedron_main`.
-/

public section

open Complex Filter Function MeasureTheory Metric Set
open scoped BigOperators ComplexConjugate Matrix Topology

namespace Papers.arxiv_2308_05834

/-! ### 1. Bell's transformation law and the explicit Bergman kernel formula -/

section BergmanKernelProof

/-- The candidate rational Bergman kernel expression of Eq. (2.9) on
$\mathcal{U}_B \times \mathcal{U}_B$. -/
noncomputable def monomialKernelFormula {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (p q : EuclideanSpace ℂ (Fin n)) : ℂ :=
  (1 / ((Real.pi : ℂ) ^ n * (B.det : ℂ) ^ (n - 1))) *
    (MvPolynomial.aeval (sesquiProd p q) (monomialNumeratorPoly B) /
      MvPolynomial.aeval (sesquiProd p q) (monomialDenominatorPoly B))

theorem monomialKernelFormula_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (p q : EuclideanSpace ℂ (Fin n)) :
    monomialKernelFormula B p q =
      (1 / ((Real.pi : ℂ) ^ n * (B.det : ℂ) ^ (n - 1))) *
        (MvPolynomial.aeval (sesquiProd p q) (monomialNumeratorPoly B) /
          MvPolynomial.aeval (sesquiProd p q) (monomialDenominatorPoly B)) := by rfl

private lemma det_monomialAdjugateNat_ne_zero' {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det) :
    ((monomialAdjugateNat B).map (Nat.cast : ℕ → ℤ)).det ≠ 0 := by
  rw [det_monomialAdjugateNat hB hdet]
  exact (pow_pos hdet (n - 1)).ne'

private lemma sesquiProd_monomialMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (z ζ : EuclideanSpace ℂ (Fin n)) :
    sesquiProd (monomialMap A z) (monomialMap A ζ) = monomialMap A (sesquiProd z ζ) := by
  ext j
  rw [sesquiProd_apply, monomialMap_apply, monomialMap_apply, monomialMap_apply, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [sesquiProd_apply, map_pow, mul_pow]

private lemma memLp_finset_sum_complex {ι : Type*} {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp
  | insert a s ha ih =>
      have h1 : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
      have h2 : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hadd := h1.add h2
      refine hadd.ae_eq (Filter.Eventually.of_forall fun x ↦ ?_)
      simp [Finset.sum_insert ha]

private lemma integrable_finset_sum_complex {ι : Type*} {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      exact (h1.add h2).congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_complex {ι : Type*} {E : Type*} [MeasurableSpace E]
    {μ : Measure E} (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have h2 : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
        integrable_finset_sum_complex s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma monomialKernelFormula_pullback_eq_sum {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {z ζ : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ monomialCoverDomain B ∩ complexTorus n)
    (hζ : ζ ∈ monomialCoverDomain B ∩ complexTorus n) :
    LinearMap.det (fderiv ℂ (monomialMap (monomialAdjugateNat B)) z).toLinearMap *
        conj (LinearMap.det (fderiv ℂ (monomialMap (monomialAdjugateNat B)) ζ).toLinearMap) *
        monomialKernelFormula B (monomialMap (monomialAdjugateNat B) z)
          (monomialMap (monomialAdjugateNat B) ζ) =
      ∑' γ : monomialDeckSubgroup (monomialAdjugateNat B),
        (∏ j : Fin n, conj (γ.1 j : ℂ)) *
          bergmanKernel volume (monomialCoverDomain B) z (γ • ζ) := by
  set A := monomialAdjugateNat B
  set E := sesquiProd z ζ
  have hz_poly : ∀ j : Fin n, ‖z j‖ < 1 := fun j ↦ by
    have hj := mem_monomialCoverDomain_iff.mp hz.1 j
    rcases monomialCoverFactor_eq_ball_or_punctured B j with h | h <;> rw [h] at hj
    · exact mem_ball_zero_iff.mp hj
    · exact mem_ball_zero_iff.mp hj.1
  have hζ_poly : ∀ j : Fin n, ‖ζ j‖ < 1 := fun j ↦ by
    have hj := mem_monomialCoverDomain_iff.mp hζ.1 j
    rcases monomialCoverFactor_eq_ball_or_punctured B j with h | h <;> rw [h] at hj
    · exact mem_ball_zero_iff.mp hj
    · exact mem_ball_zero_iff.mp hj.1
  have hE_torus : E ∈ complexTorus n := mem_complexTorus_iff.mpr fun j ↦ by
    rw [sesquiProd_apply]
    exact mul_ne_zero (mem_complexTorus_iff.mp hz.2 j)
      ((map_ne_zero (starRingEnd ℂ)).mpr (mem_complexTorus_iff.mp hζ.2 j))
  have hden_E : ∀ γ : monomialDeckSubgroup A, ∀ j : Fin n, 1 - conj (γ.1 j : ℂ) * E j ≠ 0 := by
    intro γ j
    have hlt : ‖conj (γ.1 j : ℂ) * E j‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul, sesquiProd_apply, norm_mul,
        Complex.norm_conj]
      nlinarith [norm_nonneg (z j), norm_nonneg (ζ j), hz_poly j, hζ_poly j]
    intro h0
    have heq : conj (γ.1 j : ℂ) * E j = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hden_t : MvPolynomial.aeval (monomialMap A E) (monomialDenominatorPoly B) ≠ 0 := by
    rw [← sesquiProd_monomialMap]
    exact aeval_monomialDenominatorPoly_sesquiProd_ne_zero
      (mapsTo_monomialMap_monomialCoverDomain hB hdet hz.1)
      (mapsTo_monomialMap_monomialCoverDomain hB hdet hζ.1)
  have hrat := monomialDeckSum_eq_rational hB hdet hE_torus hden_E hden_t
  rw [monomialKernelFormula_def, sesquiProd_monomialMap, ← hrat]
  have hdetA_C : (A.map (Nat.cast : ℕ → ℂ)).det = (B.det : ℂ) ^ (n - 1) := by
    have hZ := det_monomialAdjugateNat hB hdet
    have hmap : A.map (Nat.cast : ℕ → ℂ) =
        (Int.castRingHom ℂ).mapMatrix (A.map (Nat.cast : ℕ → ℤ)) := by ext j k; simp
    rw [hmap, ← RingHom.map_det, hZ]; simp
  have hjac_prod :
      LinearMap.det (fderiv ℂ (monomialMap A) z).toLinearMap *
        conj (LinearMap.det (fderiv ℂ (monomialMap A) ζ).toLinearMap) =
      ((B.det : ℂ) ^ (n - 1)) ^ 2 *
        vecZPow (monomialMap A E) (fun _ ↦ (1 : ℤ)) *
        vecZPow E (fun _ ↦ (-1 : ℤ)) := by
    rw [det_fderiv_monomialMap A z, det_fderiv_monomialMap A ζ, hdetA_C, map_mul]
    have hconj_det : conj ((B.det : ℂ) ^ (n - 1)) = (B.det : ℂ) ^ (n - 1) := by
      rw [map_pow, map_intCast]
    rw [hconj_det]
    have hconj_zpow : conj (vecZPow ζ (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1)) =
        vecZPow (WithLp.toLp 2 fun k ↦ conj (ζ k)) (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) := by
      rw [vecZPow_def, vecZPow_def, map_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [map_zpow₀]
    rw [hconj_zpow]
    have hhad : E = hadamardProd z (WithLp.toLp 2 fun k ↦ conj (ζ k)) := by
      ext k; simp [E]
    have hprod_E : vecZPow z (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) *
        vecZPow (WithLp.toLp 2 fun k ↦ conj (ζ k)) (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) =
        vecZPow (monomialMap A E) (fun _ ↦ (1 : ℤ)) * vecZPow E (fun _ ↦ (-1 : ℤ)) := by
      rw [← vecZPow_hadamardProd, ← hhad, vecZPow_monomialMap A hE_torus,
        ← vecZPow_add (mem_complexTorus_iff.mp hE_torus)]
      congr 1; ext k; simp [sub_eq_add_neg]
    calc (B.det : ℂ) ^ (n - 1) * vecZPow z (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) *
            ((B.det : ℂ) ^ (n - 1) *
              vecZPow (WithLp.toLp 2 fun k ↦ conj (ζ k))
                (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1))
        = ((B.det : ℂ) ^ (n - 1)) ^ 2 *
            (vecZPow z (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) *
              vecZPow (WithLp.toLp 2 fun k ↦ conj (ζ k))
                (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1)) := by ring
      _ = ((B.det : ℂ) ^ (n - 1)) ^ 2 *
            vecZPow (monomialMap A E) (fun _ ↦ (1 : ℤ)) *
            vecZPow E (fun _ ↦ (-1 : ℤ)) := by rw [hprod_E, mul_assoc]
  rw [hjac_prod]
  have ht_one_inv : vecZPow (monomialMap A E) (fun _ ↦ (1 : ℤ)) *
      vecZPow (monomialMap A E) (fun _ ↦ (-1 : ℤ)) = 1 := by
    rw [← vecZPow_add (mem_complexTorus_iff.mp (mapsTo_monomialMap_complexTorus A hE_torus))]
    have hzero : (fun _ : Fin n ↦ (1 : ℤ)) + (fun _ : Fin n ↦ (-1 : ℤ)) = 0 := by
      ext k; simp
    rw [hzero, vecZPow_zero]
  have hdet_ne : ((B.det : ℂ) ^ (n - 1)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero _ (Int.cast_ne_zero.mpr hdet.ne'))
  have hlhs_simp : ((B.det : ℂ) ^ (n - 1)) ^ 2 *
      vecZPow (monomialMap A E) (fun _ ↦ (1 : ℤ)) *
      vecZPow E (fun _ ↦ (-1 : ℤ)) *
      (vecZPow (monomialMap A E) (fun _ ↦ (-1 : ℤ)) /
        ((Real.pi : ℂ) ^ n * ((B.det : ℂ) ^ (n - 1)) ^ 2) * monomialDeckSum B E) =
      (1 / (Real.pi : ℂ) ^ n) * vecZPow E (fun _ ↦ (-1 : ℤ)) * monomialDeckSum B E := by
    have hpi_ne : (Real.pi : ℂ) ^ n ≠ 0 :=
      pow_ne_zero n (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    calc _ = (((B.det : ℂ) ^ (n - 1)) ^ 2 / ((B.det : ℂ) ^ (n - 1)) ^ 2) *
          (vecZPow (monomialMap A E) (fun _ ↦ (1 : ℤ)) *
            vecZPow (monomialMap A E) (fun _ ↦ (-1 : ℤ))) *
          ((1 / (Real.pi : ℂ) ^ n) * vecZPow E (fun _ ↦ (-1 : ℤ)) * monomialDeckSum B E) := by
          field_simp [hpi_ne, hdet_ne]
      _ = (1 / (Real.pi : ℂ) ^ n) * vecZPow E (fun _ ↦ (-1 : ℤ)) * monomialDeckSum B E := by
          rw [div_self hdet_ne, ht_one_inv, one_mul, one_mul]
  rw [hlhs_simp, monomialDeckSum_def, ← tsum_mul_left]
  refine tsum_congr fun γ ↦ ?_
  have hz_mem : z ∈ {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ monomialCoverFactor B j} :=
    mem_monomialCoverDomain_iff.mp hz.1
  have hγζ_mem : (γ • ζ) ∈ {x : EuclideanSpace ℂ (Fin n) | ∀ j, x j ∈ monomialCoverFactor B j} :=
    mem_monomialCoverDomain_iff.mp (mapsTo_smul_monomialCoverDomain γ hζ.1)
  rw [monomialCoverDomain_def,
    bergmanKernel_mixedPolydisc (monomialCoverFactor_eq_ball_or_punctured B) hz_mem hγζ_mem]
  have hprod_E : vecZPow E (fun _ ↦ (-1 : ℤ)) *
      ∏ j : Fin n, (conj (γ.1 j : ℂ) * E j) / (1 - conj (γ.1 j : ℂ) * E j) ^ 2 =
      (∏ j : Fin n, conj (γ.1 j : ℂ)) *
        ∏ j : Fin n, 1 / (1 - z j * conj ((γ • ζ) j)) ^ 2 := by
    rw [vecZPow_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hEj_ne : E j ≠ 0 := mem_complexTorus_iff.mp hE_torus j
    have hsmul_j : z j * conj ((γ • ζ) j) = conj (γ.1 j : ℂ) * E j := by
      rw [monomialDeckSubgroup_smul_def, hadamardProd_apply, circleToEuclidean_apply, map_mul,
        sesquiProd_apply]; ring
    rw [hsmul_j, zpow_neg_one]
    field_simp [hEj_ne]
  calc (1 / (Real.pi : ℂ) ^ n) * vecZPow E (fun _ ↦ (-1 : ℤ)) *
          ∏ j : Fin n, (conj (γ.1 j : ℂ) * E j) / (1 - conj (γ.1 j : ℂ) * E j) ^ 2
      = (1 / (Real.pi : ℂ) ^ n) * (vecZPow E (fun _ ↦ (-1 : ℤ)) *
          ∏ j : Fin n, (conj (γ.1 j : ℂ) * E j) / (1 - conj (γ.1 j : ℂ) * E j) ^ 2) := by ring
    _ = (1 / (Real.pi : ℂ) ^ n) * ((∏ j : Fin n, conj (γ.1 j : ℂ)) *
          ∏ j : Fin n, 1 / (1 - z j * conj ((γ • ζ) j)) ^ 2) := by rw [hprod_E]
    _ = (∏ j : Fin n, conj (γ.1 j : ℂ)) *
          ((1 / (Real.pi : ℂ) ^ n) *
            ∏ j : Fin n, 1 / (1 - z j * conj ((γ • ζ) j)) ^ 2) := by ring

private lemma differentiable_aeval_sesquiProd {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (q : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℂ
      (fun p : EuclideanSpace ℂ (Fin n) ↦ MvPolynomial.aeval (sesquiProd p q) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp [differentiable_const]
  | add f g hf hg =>
      simp only [map_add]
      exact hf.fun_add hg
  | mul_X f i hf =>
      have hcoord : Differentiable ℂ (fun p : EuclideanSpace ℂ (Fin n) ↦ sesquiProd p q i) := by
        simp_rw [sesquiProd_apply]
        exact (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) i).differentiable.fun_mul
          (differentiable_const (conj (q i)))
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hf.fun_mul hcoord

private lemma differentiableOn_monomialKernelFormula_left {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {q : EuclideanSpace ℂ (Fin n)} (hq : q ∈ monomialPolyhedron B) :
    DifferentiableOn ℂ (fun p ↦ monomialKernelFormula B p q) (monomialPolyhedron B) := by
  simp_rw [monomialKernelFormula_def, div_eq_mul_inv]
  refine (differentiableOn_const _).fun_mul fun p hp ↦ ?_
  exact ((differentiable_aeval_sesquiProd (monomialNumeratorPoly B) q p).fun_mul
    ((differentiableAt_inv (aeval_monomialDenominatorPoly_sesquiProd_ne_zero hp hq)).comp p
      (differentiable_aeval_sesquiProd (monomialDenominatorPoly B) q p))).differentiableWithinAt

private lemma differentiable_det_fderiv_monomialMap {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hdet : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0) :
    Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦
      LinearMap.det (fderiv ℂ (monomialMap A) z).toLinearMap) := by
  have hcol_pos : ∀ k : Fin n, 1 ≤ ∑ j : Fin n, A j k := fun k ↦ by
    by_contra hlt; push Not at hlt
    exact hdet <| Matrix.det_eq_zero_of_column_eq_zero k fun j ↦ by
      have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (A i k)) (Finset.mem_univ j)
      have h0 : A j k = 0 := by omega
      simp [h0]
  let α : Fin n → ℕ := fun k ↦ (∑ j : Fin n, A j k) - 1
  have hfun : (fun z : EuclideanSpace ℂ (Fin n) ↦
      LinearMap.det (fderiv ℂ (monomialMap A) z).toLinearMap) =
      fun z ↦ (A.map (Nat.cast : ℕ → ℂ)).det * ∏ k : Fin n, z k ^ α k := by
    ext z
    rw [det_fderiv_monomialMap A z, show (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) =
        fun k ↦ (α k : ℤ) by
      ext k; dsimp only [α]; rw [← Nat.cast_sum]; have := hcol_pos k; omega,
      vecZPow_natCast, vecPow_def]
  rw [hfun]
  refine (differentiable_const _).fun_mul ?_
  have hprod : ∀ s : Finset (Fin n),
      Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ k ∈ s, z k ^ α k) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp [differentiable_const]
    | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (Differentiable.pow (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin n ↦ ℂ) a).differentiable
          (α a)).fun_mul ih
  exact hprod Finset.univ

private lemma det_fderiv_monomialMap_ne_zero_of_mem_torus {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {ζ : EuclideanSpace ℂ (Fin n)} (hζ : ζ ∈ complexTorus n) :
    LinearMap.det (fderiv ℂ (monomialMap (monomialAdjugateNat B)) ζ).toLinearMap ≠ 0 := by
  rw [det_fderiv_monomialMap, vecZPow_def]
  refine mul_ne_zero (det_cast_ne_zero_of_int (det_monomialAdjugateNat_ne_zero' hB hdet)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ zpow_ne_zero _ (mem_complexTorus_iff.mp hζ k)

private lemma det_fderiv_monomialMap_smul_deck {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (γ : monomialDeckSubgroup A) (ζ : EuclideanSpace ℂ (Fin n)) :
    LinearMap.det (fderiv ℂ (monomialMap A) (γ • ζ)).toLinearMap =
      (∏ k : Fin n, conj (γ.1 k : ℂ)) *
        LinearMap.det (fderiv ℂ (monomialMap A) ζ).toLinearMap := by
  rw [det_fderiv_monomialMap A (γ • ζ), det_fderiv_monomialMap A ζ,
    monomialDeckSubgroup_smul_def, vecZPow_hadamardProd]
  have hγ_ne : ∀ k : Fin n, (γ.1 k : ℂ) ≠ 0 := fun k ↦ Circle.coe_ne_zero (γ.1 k)
  have hrow : ∀ j : Fin n, (∏ k : Fin n, (γ.1 k : ℂ) ^ A j k) = 1 := fun j ↦ by
    have hj := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v j)
      (mem_monomialDeckSubgroup_iff.mp γ.2)
    simpa [monomialMap_apply, circleToEuclidean_apply, onesEuclidean_apply] using hj
  have hγ_pow : vecZPow (circleToEuclidean γ.1) (fun k ↦ (∑ j : Fin n, (A j k : ℤ)) - 1) =
      ∏ k : Fin n, conj (γ.1 k : ℂ) := by
    rw [vecZPow_def]
    have hsplit : (∏ k : Fin n, (γ.1 k : ℂ) ^ ((∑ j : Fin n, (A j k : ℤ)) - 1)) =
        (∏ k : Fin n, (γ.1 k : ℂ) ^ (∑ j : Fin n, (A j k : ℤ))) *
          (∏ k : Fin n, (γ.1 k : ℂ) ^ (-1 : ℤ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [sub_eq_add_neg, zpow_add₀ (hγ_ne k)]
    have hA_one : (∏ k : Fin n, (γ.1 k : ℂ) ^ (∑ j : Fin n, (A j k : ℤ))) = 1 := by
      have hfac : ∀ k : Fin n, (γ.1 k : ℂ) ^ (∑ j : Fin n, (A j k : ℤ)) =
          ∏ j : Fin n, (γ.1 k : ℂ) ^ A j k := fun k ↦ by
        rw [← Nat.cast_sum, zpow_natCast, Finset.prod_pow_eq_pow_sum]
      simp_rw [hfac]
      rw [Finset.prod_comm]
      exact Finset.prod_eq_one fun j _ ↦ hrow j
    have hinv : (∏ k : Fin n, (γ.1 k : ℂ) ^ (-1 : ℤ)) = ∏ k : Fin n, conj (γ.1 k : ℂ) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [zpow_neg_one, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    simp_rw [circleToEuclidean_apply]
    rw [hsplit, hA_one, one_mul, hinv]
  rw [hγ_pow]; ring

private lemma bergmanKernel_monomialPolyhedron_of_mem_torus_right {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {p q : EuclideanSpace ℂ (Fin n)} (hp : p ∈ monomialPolyhedron B)
    (hq : q ∈ monomialPolyhedron B ∩ complexTorus n) :
    bergmanKernel volume (monomialPolyhedron B) p q = monomialKernelFormula B p q := by
  set A := monomialAdjugateNat B
  set Ω := monomialCoverDomain B
  set U := monomialPolyhedron B
  set Ω' := Ω ∩ complexTorus n
  set U' := U ∩ complexTorus n
  have hdetA : (A.map (Nat.cast : ℕ → ℤ)).det ≠ 0 := det_monomialAdjugateNat_ne_zero' hB hdet
  have hfin : Finite (monomialDeckSubgroup A) := finite_monomialDeckSubgroup hdetA
  let _ := Fintype.ofFinite (monomialDeckSubgroup A)
  have hcont_smul : ∀ γ : monomialDeckSubgroup A,
      Continuous (fun x : EuclideanSpace ℂ (Fin n) ↦
        @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMulActionMonomialDeckSubgroup A).toSMul) γ x) :=
    fun γ ↦ by
      have hfun : (fun x : EuclideanSpace ℂ (Fin n) ↦
          @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMulActionMonomialDeckSubgroup A).toSMul) γ x) =
          fun x ↦ WithLp.toLp 2 (fun k ↦ (γ.1 k : ℂ) * x.ofLp k) := by
        ext x k
        change (hadamardProd (circleToEuclidean γ.1) x) k = (γ.1 k : ℂ) * x k
        rw [hadamardProd_apply, circleToEuclidean_apply]
      rw [hfun]
      exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun k ↦ continuous_const.mul (PiLp.continuous_apply 2 _ k))
  obtain ⟨ζ, hζ, hζ_eq⟩ := surjOn_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet hq
  have hJζ_ne : LinearMap.det (fderiv ℂ (monomialMap A) ζ).toLinearMap ≠ 0 :=
    det_fderiv_monomialMap_ne_zero_of_mem_torus hB hdet hζ.2
  have hΩ_open : IsOpen Ω := isOpen_monomialCoverDomain B
  have hU_open : IsOpen U := isOpen_monomialPolyhedron B
  have hΩ'_open : IsOpen Ω' := hΩ_open.inter (isOpen_complexTorus n)
  have hU'_open : IsOpen U' := hU_open.inter (isOpen_complexTorus n)
  have hmaps' := mapsTo_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet
  have hsurj' := surjOn_monomialMap_monomialCoverDomain_inter_complexTorus hB hdet
  have hcov' := isCoveringMap_monomialMap_monomialCoverDomain hB hdet
  have hsmul_eq : ∀ (γ : monomialDeckSubgroup A) (x : EuclideanSpace ℂ (Fin n)),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMulActionMonomialDeckSubgroup A).toSMul) γ x =
        γ • x := fun γ x ↦ by
    ext k
    change (hadamardProd (circleToEuclidean γ.1) x) k = (γ.1 k : ℂ) * x k
    rw [hadamardProd_apply, circleToEuclidean_apply]
  have hG_maps : ∀ γ : monomialDeckSubgroup A,
      MapsTo (fun x ↦ @HSMul.hSMul _ _ _
        (@instHSMul _ _ (instMulActionMonomialDeckSubgroup A).toSMul) γ x) Ω' Ω' := fun γ z hz ↦ by
    dsimp only; rw [hsmul_eq]
    exact ⟨mapsTo_smul_monomialCoverDomain γ hz.1, mapsTo_smul_complexTorus γ hz.2⟩
  have hfib : ∀ x ∈ Ω', ∀ y ∈ Ω', monomialMap A x = monomialMap A y ↔
      ∃ γ : monomialDeckSubgroup A,
        y = @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMulActionMonomialDeckSubgroup A).toSMul)
          γ x := fun x hx y hy ↦ by
    simp_rw [hsmul_eq]
    exact monomialMap_eq_iff_exists_deck hdetA hx.2 hy.2
  have hfree : ∀ γ : monomialDeckSubgroup A, ∀ x ∈ Ω',
      @HSMul.hSMul _ _ _ (@instHSMul _ _ (instMulActionMonomialDeckSubgroup A).toSMul) γ x = x →
        γ = 1 := fun γ x hx h ↦ by
    rw [hsmul_eq] at h
    exact (smul_eq_self_iff_of_mem_complexTorus γ hx.2).mp h
  let hq_fn : EuclideanSpace ℂ (Fin n) → ℂ := fun x ↦ monomialKernelFormula B x q
  let J : EuclideanSpace ℂ (Fin n) → ℂ :=
    fun z ↦ LinearMap.det (fderiv ℂ (monomialMap A) z).toLinearMap
  have hpull : ∀ z ∈ Ω', hq_fn (monomialMap A z) * J z =
      (conj (J ζ))⁻¹ * ∑ γ : monomialDeckSubgroup A,
        (∏ j : Fin n, conj (γ.1 j : ℂ)) * bergmanKernel volume Ω z (γ • ζ) := fun z hz ↦ by
    have hkey := monomialKernelFormula_pullback_eq_sum hB hdet hz hζ
    rw [tsum_fintype, hζ_eq] at hkey
    have hconj_ne : conj (J ζ) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hJζ_ne
    apply mul_left_cancel₀ hconj_ne
    rw [mul_inv_cancel_left₀ hconj_ne]
    linear_combination hkey
  have hdiff : DifferentiableOn ℂ hq_fn U := differentiableOn_monomialKernelFormula_left hq.1
  have hmemLp : MemLp hq_fn 2 (volume.restrict U) := by
    rw [← volume_restrict_inter_complexTorus U]
    have haesm : AEStronglyMeasurable hq_fn (volume.restrict U') :=
      (hdiff.mono inter_subset_left).continuousOn.aestronglyMeasurable hU'_open.measurableSet
    rw [memLp_two_iff_integrable_sq_norm haesm]
    have hsum_memLp : MemLp (fun z ↦ (conj (J ζ))⁻¹ * ∑ γ : monomialDeckSubgroup A,
        (∏ j : Fin n, conj (γ.1 j : ℂ)) * bergmanKernel volume Ω z (γ • ζ)) 2
        (volume.restrict Ω) := by
      refine MemLp.const_mul ?_ _
      exact memLp_finset_sum_complex Finset.univ fun γ _ ↦
        (memLp_bergmanKernel_left hΩ_open (mapsTo_smul_monomialCoverDomain γ hζ.1)).const_mul _
    rw [← volume_restrict_inter_complexTorus Ω] at hsum_memLp
    have hpull_memLp : MemLp (fun z ↦ hq_fn (monomialMap A z) * J z) 2 (volume.restrict Ω') := by
      refine hsum_memLp.ae_eq ?_
      filter_upwards [ae_restrict_mem hΩ'_open.measurableSet] with z hz
      exact (hpull z hz).symm
    have hsq_Ω' : IntegrableOn (fun z ↦ ((‖J z‖ ^ 2 : ℝ) : ℂ) * ((‖hq_fn (monomialMap A z)‖ ^ 2 :
        ℝ) : ℂ)) Ω' volume := by
      have hreal : IntegrableOn (fun z ↦ ((‖hq_fn (monomialMap A z) * J z‖ ^ 2 : ℝ) : ℂ))
          Ω' volume :=
        ((memLp_two_iff_integrable_sq_norm hpull_memLp.aestronglyMeasurable).mp hpull_memLp).ofReal
      refine hreal.congr_fun (fun z _ ↦ ?_) hΩ'_open.measurableSet
      dsimp only
      rw [norm_mul, mul_pow, mul_comm, Complex.ofReal_mul]
    have hsq_U' := (@integrableOn_covering_iff n Ω' U' hΩ'_open hU'_open (monomialMap A)
      (differentiable_monomialMap A).differentiableOn hmaps' hsurj' hcov'
      (monomialDeckSubgroup A) _ _ (instMulActionMonomialDeckSubgroup A)
      hcont_smul hG_maps hfib hfree
      (fun y ↦ ((‖hq_fn y‖ ^ 2 : ℝ) : ℂ))).mpr hsq_Ω'
    have hre : IntegrableOn (fun y ↦ Complex.reCLM ((‖hq_fn y‖ ^ 2 : ℝ) : ℂ)) U' volume :=
      Complex.reCLM.integrable_comp hsq_U'
    exact hre.congr_fun (fun y _ ↦ by dsimp only; rw [Complex.reCLM_apply, Complex.ofReal_re])
      hU'_open.measurableSet
  have hrep : ∀ f : EuclideanSpace ℂ (Fin n) → ℂ, DifferentiableOn ℂ f U →
      MemLp f 2 (volume.restrict U) → ∫ x in U, conj (hq_fn x) * f x ∂volume = f q := by
    intro f hf hfm
    have hH_int : IntegrableOn (fun x ↦ conj (hq_fn x) * f x) U' volume := by
      have hconj_memLp : MemLp (fun x ↦ conj (hq_fn x)) 2 (volume.restrict U') := by
        rw [volume_restrict_inter_complexTorus U]
        have haesm : AEStronglyMeasurable (fun x ↦ conj (hq_fn x)) (volume.restrict U) :=
          Complex.continuous_conj.comp_aestronglyMeasurable hmemLp.aestronglyMeasurable
        rw [memLp_two_iff_integrable_sq_norm haesm]
        have hbase : IntegrableOn (fun x ↦ ‖hq_fn x‖ ^ 2) U volume :=
          (memLp_two_iff_integrable_sq_norm hmemLp.aestronglyMeasurable).mp hmemLp
        exact hbase.congr_fun (fun x _ ↦ by simp) hU_open.measurableSet
      have hfm' : MemLp f 2 (volume.restrict U') := by
        rwa [volume_restrict_inter_complexTorus U]
      exact hconj_memLp.integrable_mul hfm'
    have hcov_int := @setIntegral_covering_eq n Ω' U' hΩ'_open hU'_open (monomialMap A)
      (differentiable_monomialMap A).differentiableOn hmaps' hsurj' hcov'
      (monomialDeckSubgroup A) _ _ (instMulActionMonomialDeckSubgroup A)
      hcont_smul hG_maps hfib hfree _ hH_int
    let g : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ f (monomialMap A z) * J z
    have hg_diff : DifferentiableOn ℂ g Ω :=
      (hf.comp (differentiable_monomialMap A).differentiableOn
        (mapsTo_monomialMap_monomialCoverDomain hB hdet)).fun_mul
        (differentiable_det_fderiv_monomialMap hdetA).differentiableOn
    have hg_memLp : MemLp g 2 (volume.restrict Ω) := by
      rw [← volume_restrict_inter_complexTorus Ω]
      have hfm' : MemLp f 2 (volume.restrict U') := by
        rwa [volume_restrict_inter_complexTorus U]
      exact @memLp_pullback_covering n Ω' U' hΩ'_open hU'_open (monomialMap A)
        (differentiable_monomialMap A).differentiableOn hmaps' hsurj' hcov'
        (monomialDeckSubgroup A) _ _ (instMulActionMonomialDeckSubgroup A)
        hcont_smul hG_maps hfib hfree _ (hf.mono inter_subset_left) hfm'
    have hrhs_eq : (∫ z in Ω', ((‖J z‖ ^ 2 : ℝ) : ℂ) * (conj (hq_fn (monomialMap A z)) *
          f (monomialMap A z)) ∂volume) =
        (Fintype.card (monomialDeckSubgroup A) : ℂ) * f q := by
      have hcongr : (∫ z in Ω', ((‖J z‖ ^ 2 : ℝ) : ℂ) * (conj (hq_fn (monomialMap A z)) *
            f (monomialMap A z)) ∂volume) =
          ∫ z in Ω', (J ζ)⁻¹ * ∑ γ : monomialDeckSubgroup A,
            (∏ j : Fin n, (γ.1 j : ℂ)) * (bergmanKernel volume Ω (γ • ζ) z * g z) ∂volume := by
        refine setIntegral_congr_fun hΩ'_open.measurableSet fun z hz ↦ ?_
        have hnorm2 : ((‖J z‖ ^ 2 : ℝ) : ℂ) = conj (J z) * J z := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hconj_pull := congrArg conj (hpull z hz)
        rw [map_mul, map_mul, map_inv₀, Complex.conj_conj, map_sum] at hconj_pull
        have hsum_conj : (∑ γ : monomialDeckSubgroup A,
            conj ((∏ j : Fin n, conj (γ.1 j : ℂ)) * bergmanKernel volume Ω z (γ • ζ))) =
            ∑ γ : monomialDeckSubgroup A,
              (∏ j : Fin n, (γ.1 j : ℂ)) * bergmanKernel volume Ω (γ • ζ) z := by
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [map_mul, map_prod, ← bergmanKernel_conj_symm]
          simp only [Complex.conj_conj]
        rw [hsum_conj] at hconj_pull
        calc ((‖J z‖ ^ 2 : ℝ) : ℂ) * (conj (hq_fn (monomialMap A z)) * f (monomialMap A z))
            = conj (hq_fn (monomialMap A z)) * conj (J z) * (f (monomialMap A z) * J z) := by
                rw [hnorm2]; ring
          _ = ((J ζ)⁻¹ * ∑ γ : monomialDeckSubgroup A,
                (∏ j : Fin n, (γ.1 j : ℂ)) * bergmanKernel volume Ω (γ • ζ) z) * g z := by
                rw [hconj_pull]
          _ = (J ζ)⁻¹ * ∑ γ : monomialDeckSubgroup A,
                (∏ j : Fin n, (γ.1 j : ℂ)) * (bergmanKernel volume Ω (γ • ζ) z * g z) := by
                rw [mul_assoc, Finset.sum_mul]
                congr 1; exact Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [hcongr, volume_restrict_inter_complexTorus Ω, integral_const_mul]
      have hterm_int : ∀ γ : monomialDeckSubgroup A,
          Integrable (fun z ↦ (∏ j : Fin n, (γ.1 j : ℂ)) *
            (bergmanKernel volume Ω (γ • ζ) z * g z)) (volume.restrict Ω) := fun γ ↦ by
        have hk_memLp : MemLp (fun z ↦ bergmanKernel volume Ω (γ • ζ) z) 2 (volume.restrict Ω) := by
          have hk0 : MemLp (fun z ↦ bergmanKernel volume Ω z (γ • ζ)) 2 (volume.restrict Ω) :=
            memLp_bergmanKernel_left hΩ_open (mapsTo_smul_monomialCoverDomain γ hζ.1)
          have hconj : MemLp (fun z ↦ conj (bergmanKernel volume Ω z (γ • ζ))) 2
              (volume.restrict Ω) := by
            have haesm := Complex.continuous_conj.comp_aestronglyMeasurable hk0.aestronglyMeasurable
            rw [memLp_two_iff_integrable_sq_norm haesm]
            have hbase : IntegrableOn (fun z ↦ ‖bergmanKernel volume Ω z (γ • ζ)‖ ^ 2) Ω volume :=
              (memLp_two_iff_integrable_sq_norm hk0.aestronglyMeasurable).mp hk0
            exact hbase.congr_fun (fun z _ ↦ by simp) hΩ_open.measurableSet
          exact hconj.ae_eq (Filter.Eventually.of_forall fun z ↦
            (bergmanKernel_conj_symm volume Ω z (γ • ζ)).symm)
        exact (hk_memLp.integrable_mul hg_memLp).const_mul _
      rw [integral_finset_sum_complex Finset.univ fun γ _ ↦ hterm_int γ]
      have heval : ∀ γ : monomialDeckSubgroup A,
          (∫ z in Ω, (∏ j : Fin n, (γ.1 j : ℂ)) *
            (bergmanKernel volume Ω (γ • ζ) z * g z) ∂volume) = J ζ * f q := fun γ ↦ by
        rw [integral_const_mul,
          integral_bergmanKernel_mul_eq hΩ_open (mapsTo_smul_monomialCoverDomain γ hζ.1)
            hg_diff hg_memLp]
        dsimp only [g, J]
        rw [monomialMap_smul_deck γ ζ, hζ_eq, det_fderiv_monomialMap_smul_deck γ ζ]
        have hcancel : (∏ j : Fin n, (γ.1 j : ℂ)) * (∏ k : Fin n, conj (γ.1 k : ℂ)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun k _ ↦ ?_
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
            Complex.ofReal_one]
        calc (∏ j : Fin n, (γ.1 j : ℂ)) *
                (f q * ((∏ k : Fin n, conj (γ.1 k : ℂ)) *
                  LinearMap.det (fderiv ℂ (monomialMap A) ζ).toLinearMap))
            = ((∏ j : Fin n, (γ.1 j : ℂ)) * (∏ k : Fin n, conj (γ.1 k : ℂ))) *
                (LinearMap.det (fderiv ℂ (monomialMap A) ζ).toLinearMap * f q) := by ring
          _ = LinearMap.det (fderiv ℂ (monomialMap A) ζ).toLinearMap * f q := by
                rw [hcancel, one_mul]
      simp_rw [heval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [mul_left_comm (J ζ)⁻¹, ← mul_assoc (J ζ)⁻¹, inv_mul_cancel₀ hJζ_ne, one_mul]
    rw [hrhs_eq] at hcov_int
    have hcard_ne : (Fintype.card (monomialDeckSubgroup A) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← volume_restrict_inter_complexTorus U]
    exact mul_left_cancel₀ hcard_ne hcov_int
  exact eq_bergmanKernel_of_reproducing hU_open hq.1 hdiff hmemLp hrep p hp

private lemma conj_monomialKernelFormula {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (p q : EuclideanSpace ℂ (Fin n)) :
    conj (monomialKernelFormula B p q) = monomialKernelFormula B q p := by
  have hsesq : ∀ k : Fin n, conj (sesquiProd p q k) = sesquiProd q p k := fun k ↦ by
    simp [sesquiProd_apply, mul_comm]
  have hnum : conj (MvPolynomial.aeval (sesquiProd p q) (monomialNumeratorPoly B)) =
      MvPolynomial.aeval (sesquiProd q p) (monomialNumeratorPoly B) := by
    rw [aeval_monomialNumeratorPoly, aeval_monomialNumeratorPoly, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_mul, map_intCast, vecPow_def, vecPow_def, map_prod]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, hsesq k]
  have hden : conj (MvPolynomial.aeval (sesquiProd p q) (monomialDenominatorPoly B)) =
      MvPolynomial.aeval (sesquiProd q p) (monomialDenominatorPoly B) := by
    rw [aeval_monomialDenominatorPoly, aeval_monomialDenominatorPoly, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_pow, map_sub, vecPow_def, vecPow_def, vecPow_def, vecPow_def, map_prod, map_prod]
    congr 1; congr 1
    · exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, hsesq k]
    · exact Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, hsesq k]
  rw [monomialKernelFormula_def, monomialKernelFormula_def, map_mul, map_div₀, map_div₀, map_one,
    map_mul, map_pow, map_pow, Complex.conj_ofReal, map_intCast, hnum, hden]

/-- **Main Bergman kernel formula** (Eq. (2.9)): for any bounded monomial polyhedron
$\mathcal{U}_B \subset \mathbb{C}^n$ with $\det B > 0$,
$$K_{\mathcal{U}_B}(p, q) = \frac{1}{\pi^n (\det B)^{n-1}}
\frac{N_B(p \odot \overline{q})}{D_B(p \odot \overline{q})}$$
for all $p, q \in \mathcal{U}_B$. -/
theorem bergmanKernel_monomialPolyhedron {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {p q : EuclideanSpace ℂ (Fin n)} (hp : p ∈ monomialPolyhedron B)
    (hq : q ∈ monomialPolyhedron B) :
    bergmanKernel volume (monomialPolyhedron B) p q =
      (1 / ((Real.pi : ℂ) ^ n * (B.det : ℂ) ^ (n - 1))) *
        (MvPolynomial.aeval (sesquiProd p q) (monomialNumeratorPoly B) /
          MvPolynomial.aeval (sesquiProd p q) (monomialDenominatorPoly B)) := by
  rw [← monomialKernelFormula_def]
  have htorus_left : ∀ x ∈ monomialPolyhedron B ∩ complexTorus n,
      bergmanKernel volume (monomialPolyhedron B) x q = monomialKernelFormula B x q := fun x hx ↦ by
    rw [bergmanKernel_conj_symm,
      bergmanKernel_monomialPolyhedron_of_mem_torus_right hB hdet hq hx,
      conj_monomialKernelFormula]
  have hU_open : IsOpen (monomialPolyhedron B) := isOpen_monomialPolyhedron B
  have hcont_lhs : ContinuousAt (fun x ↦ bergmanKernel volume (monomialPolyhedron B) x q) p :=
    ((differentiableOn_bergmanKernel_left hU_open hq).continuousOn).continuousAt
      (hU_open.mem_nhds hp)
  have hcont_rhs : ContinuousAt (fun x ↦ monomialKernelFormula B x q) p :=
    (differentiableOn_monomialKernelFormula_left hq).continuousOn.continuousAt (hU_open.mem_nhds hp)
  have hp_cl : p ∈ closure (monomialPolyhedron B ∩ complexTorus n) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hw1, hw2⟩ := (dense_complexTorus n).inter_open_nonempty
      (Metric.ball p ε ∩ monomialPolyhedron B) (isOpen_ball.inter hU_open)
      ⟨p, Metric.mem_ball_self hε, hp⟩
    exact ⟨w, ⟨hw1.2, hw2⟩, by rw [dist_comm]; exact Metric.mem_ball.mp hw1.1⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hp_cl
  have hlim_lhs : Tendsto (fun m ↦ bergmanKernel volume (monomialPolyhedron B) (u m) q) atTop
      (𝓝 (bergmanKernel volume (monomialPolyhedron B) p q)) := hcont_lhs.tendsto.comp hu_lim
  have hlim_rhs : Tendsto (fun m ↦ monomialKernelFormula B (u m) q) atTop
      (𝓝 (monomialKernelFormula B p q)) := hcont_rhs.tendsto.comp hu_lim
  have heq_seq : (fun m ↦ bergmanKernel volume (monomialPolyhedron B) (u m) q) =
      fun m ↦ monomialKernelFormula B (u m) q := funext fun m ↦ htorus_left (u m) (hu_mem m)
  rw [heq_seq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- **Bell's transformation formula** (Eqs. (4.2), (4.6), (4.7))
for the quotient covering $\phi_{\mathrm{adj}\, B} : \Omega \to \mathcal{U}_B$ on
$\Omega \cap (\mathbb{C}^*)^n$. -/
theorem bell_transformation_monomialPolyhedron {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {z ζ : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ monomialCoverDomain B ∩ complexTorus n)
    (hζ : ζ ∈ monomialCoverDomain B ∩ complexTorus n) :
    LinearMap.det (fderiv ℂ (monomialMap (monomialAdjugateNat B)) z).toLinearMap *
        conj (LinearMap.det (fderiv ℂ (monomialMap (monomialAdjugateNat B)) ζ).toLinearMap) *
        bergmanKernel volume (monomialPolyhedron B)
          (monomialMap (monomialAdjugateNat B) z) (monomialMap (monomialAdjugateNat B) ζ) =
      ∑' γ : monomialDeckSubgroup (monomialAdjugateNat B),
        (∏ j : Fin n, conj (γ.1 j : ℂ)) *
          bergmanKernel volume (unitPolydisc n) z (γ • ζ) := by
  rw [bergmanKernel_monomialPolyhedron hB hdet
      (mapsTo_monomialMap_monomialCoverDomain hB hdet hz.1)
      (mapsTo_monomialMap_monomialCoverDomain hB hdet hζ.1),
    ← monomialKernelFormula_def, monomialKernelFormula_pullback_eq_sum hB hdet hz hζ]
  refine tsum_congr fun γ ↦ ?_
  congr 1
  rw [monomialCoverDomain_def]
  exact bergmanKernel_mixedPolydisc_eq_unitPolydisc
    (monomialCoverFactor_eq_ball_or_punctured B) (mem_monomialCoverDomain_iff.mp hz.1)
    (mem_monomialCoverDomain_iff.mp (mapsTo_smul_monomialCoverDomain γ hζ.1))

/-- **`tsum` form of the main Bergman kernel formula** (Eq. (2.9)):
$$K_{\mathcal{U}_B}(p, q) = \frac{1}{\pi^n (\det B)^{n-1}}
\frac{\sum_{\nu \in \mathbb{N}^n} C_B(\nu) t^\nu}
{\prod_{j=1}^n (t^{(b_-)^j} - t^{(b_+)^j})^2}.$$ -/
theorem bergmanKernel_monomialPolyhedron_tsum {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    {p q : EuclideanSpace ℂ (Fin n)} (hp : p ∈ monomialPolyhedron B)
    (hq : q ∈ monomialPolyhedron B) :
    bergmanKernel volume (monomialPolyhedron B) p q =
      (1 / ((Real.pi : ℂ) ^ n * (B.det : ℂ) ^ (n - 1))) *
        ((∑' ν : Fin n → ℕ,
            (monomialKernelCoeff B (fun j ↦ (ν j : ℤ)) : ℂ) * vecPow (sesquiProd p q) ν) /
          ∏ j : Fin n,
            (vecPow (sesquiProd p q) (matrixNegPart B j) -
              vecPow (sesquiProd p q) (matrixPosPart B j)) ^ 2) := by
  rw [bergmanKernel_monomialPolyhedron hB hdet hp hq,
    tsum_monomialKernelCoeff_nat hdet (sesquiProd p q), aeval_monomialDenominatorPoly]

end BergmanKernelProof

/-! ### 2. Canonicity of the rational representation (Section 4.6) -/

section Canonicity

/-- **Canonicity of the rational representation** (Section 4.6): under $\det B > 0$ and unit row
greatest common divisors, the numerator polynomial `monomialNumeratorPoly B` and the denominator
polynomial `monomialDenominatorPoly B` have no common non-unit factor in `MvPolynomial (Fin n) ℂ`.
-/
theorem isRelPrime_monomialNumeratorPoly_monomialDenominatorPoly {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    (hgcd : ∀ j : Fin n, rowGcd B j = 1) :
    IsRelPrime (monomialNumeratorPoly B) (monomialDenominatorPoly B) := by
  rw [monomialDenominatorPoly_def]
  refine IsRelPrime.prod_right fun k _ ↦ ?_
  have hirr : Irreducible (monomialFaceFactor B k) := irreducible_monomialFaceFactor (hgcd k)
  have hndvd : ¬ monomialFaceFactor B k ∣ monomialNumeratorPoly B := by
    rintro ⟨g, hg⟩
    have hev := congrArg (MvPolynomial.aeval (fun _ : Fin n ↦ (1 : ℂ))) hg
    rw [aeval_ones_monomialNumeratorPoly hB hdet, map_mul, monomialFaceFactor_def, map_sub,
      map_prod, map_prod] at hev
    simp only [map_pow, MvPolynomial.aeval_X, one_pow, Finset.prod_const_one, sub_self,
      zero_mul] at hev
    exact pow_ne_zero (n + 1) (Int.cast_ne_zero.mpr hdet.ne') hev
  have hrp : IsRelPrime (monomialNumeratorPoly B) (monomialFaceFactor B k) :=
    (hirr.isRelPrime_iff_not_dvd.mpr hndvd).symm
  rw [sq]
  exact hrp.mul_right hrp

/-- **Main Theorem** (unnumbered Theorem, Section 2.4; Eq. (2.9)): for every bounded monomial
polyhedron $\mathcal{U}_B \subset \mathbb{C}^n$ with $\det B > 0$ and $\gcd(b^j) = 1$ for all $j$:
1. $K_{\mathcal{U}_B}(p, q)$ equals the explicit rational function of Eq. (2.9) in both
   polynomial and $\mathbb{N}^n$-series forms for all $p, q \in \mathcal{U}_B$;
2. $C_B(\nu) = 0$ outside the integer box
   $-1 + \xi_j \le \nu_j \le 2 \sum_k |b^k_j| - 1 - \xi_j$ (Eq. (2.11));
3. the numerator and denominator polynomials are relatively prime in $\mathbb{C}[t_1, \dots, t_n]$.
-/
theorem bergmanKernel_monomialPolyhedron_main {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : IsMonomialPolyhedronMatrix B) (hdet : 0 < B.det)
    (hgcd : ∀ j : Fin n, rowGcd B j = 1) :
    (∀ p ∈ monomialPolyhedron B, ∀ q ∈ monomialPolyhedron B,
        bergmanKernel volume (monomialPolyhedron B) p q =
          (1 / ((Real.pi : ℂ) ^ n * (B.det : ℂ) ^ (n - 1))) *
            (MvPolynomial.aeval (sesquiProd p q) (monomialNumeratorPoly B) /
              MvPolynomial.aeval (sesquiProd p q) (monomialDenominatorPoly B)) ∧
        bergmanKernel volume (monomialPolyhedron B) p q =
          (1 / ((Real.pi : ℂ) ^ n * (B.det : ℂ) ^ (n - 1))) *
            ((∑' ν : Fin n → ℕ,
                (monomialKernelCoeff B (fun j ↦ (ν j : ℤ)) : ℂ) * vecPow (sesquiProd p q) ν) /
              ∏ j : Fin n,
                (vecPow (sesquiProd p q) (matrixNegPart B j) -
                  vecPow (sesquiProd p q) (matrixPosPart B j)) ^ 2)) ∧
      (∀ ν : Fin n → ℤ,
        (∃ j : Fin n, ¬ (-1 + monomialSupportBound B j ≤ ν j ∧
          ν j ≤ 2 * (∑ k : Fin n, (matrixAbs B k j : ℤ)) - 1 - monomialSupportBound B j)) →
        monomialKernelCoeff B ν = 0) ∧
      IsRelPrime (monomialNumeratorPoly B) (monomialDenominatorPoly B) :=
  ⟨fun _ hp _ hq ↦
      ⟨bergmanKernel_monomialPolyhedron hB hdet hp hq,
        bergmanKernel_monomialPolyhedron_tsum hB hdet hp hq⟩,
    fun _ hnot ↦ monomialKernelCoeff_eq_zero_of_not_bounds hdet hnot,
    isRelPrime_monomialNumeratorPoly_monomialDenominatorPoly hB hdet hgcd⟩

end Canonicity

/-! ### 3. Intended-domain joint non-vacuity witness -/

section NonVacuity

/-- Concrete non-unimodular $2 \times 2$ witness matrix $B = \begin{pmatrix} 2 & -1 \\ 0 & 1
\end{pmatrix}$ defining the generalized Hartogs triangle $\{|z_1|^2 < |z_2| < 1\}$ with
$\det B = 2 > 1$. -/
def nonUnimodularWitnessMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else -1) else (if j = 1 then 1 else 0)

theorem nonUnimodularWitnessMatrix_def : nonUnimodularWitnessMatrix =
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else -1) else (if j = 1 then 1 else 0) := by
  rfl

/-- Intended-domain joint non-vacuity check for `bergmanKernel_monomialPolyhedron_main`: the
non-unimodular $2 \times 2$ matrix $B = \begin{pmatrix} 2 & -1 \\ 0 & 1 \end{pmatrix}$ satisfies
`IsMonomialPolyhedronMatrix B`, `1 < B.det`, `∀ j, rowGcd B j = 1`, and admits an explicit
interior point $p \in \mathcal{U}_B$. -/
theorem exists_mainTheorem_intended_witness :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℤ) (p : EuclideanSpace ℂ (Fin 2)),
      IsMonomialPolyhedronMatrix B ∧ 1 < B.det ∧ (∀ j : Fin 2, rowGcd B j = 1) ∧
        p ∈ monomialPolyhedron B := by
  have h00 : nonUnimodularWitnessMatrix 0 0 = 2 := by rw [nonUnimodularWitnessMatrix_def]; decide
  have h01 : nonUnimodularWitnessMatrix 0 1 = -1 := by rw [nonUnimodularWitnessMatrix_def]; decide
  have h10 : nonUnimodularWitnessMatrix 1 0 = 0 := by rw [nonUnimodularWitnessMatrix_def]; decide
  have h11 : nonUnimodularWitnessMatrix 1 1 = 1 := by rw [nonUnimodularWitnessMatrix_def]; decide
  have hmem : ∀ z : EuclideanSpace ℂ (Fin 2), z ∈ monomialPolyhedron nonUnimodularWitnessMatrix ↔
      ‖z 0‖ ^ 2 < ‖z 1‖ ∧ ‖z 1‖ < 1 := fun z ↦ by
    rw [mem_monomialPolyhedron_iff]
    refine ⟨fun ⟨hnz, hlt⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hz1 : z 1 ≠ 0 := hnz 0 1 (by rw [h01]; decide)
      have h0 := hlt 0; have h1 := hlt 1
      rw [Fin.prod_univ_two, h00, h01, zpow_neg_one] at h0
      rw [Fin.prod_univ_two, h10, h11, zpow_zero, one_mul, zpow_one] at h1
      have hnz1 : 0 < ‖z 1‖ := norm_pos_iff.mpr hz1
      refine ⟨?_, h1⟩
      rw [show ‖z 0‖ ^ (2 : ℤ) = ‖z 0‖ ^ 2 from rfl, ← div_eq_mul_inv, div_lt_one hnz1] at h0
      exact h0
    · have hnz1 : 0 < ‖z 1‖ := lt_of_le_of_lt (sq_nonneg _) h1
      refine ⟨fun i k hik ↦ ?_, fun i ↦ ?_⟩
      · match i, k with
        | 0, 0 => rw [h00] at hik; omega
        | 0, 1 => exact norm_pos_iff.mp hnz1
        | 1, 0 => rw [h10] at hik; omega
        | 1, 1 => rw [h11] at hik; omega
      · match i with
        | 0 =>
          rw [Fin.prod_univ_two, h00, h01, zpow_neg_one,
            show ‖z 0‖ ^ (2 : ℤ) = ‖z 0‖ ^ 2 from rfl, ← div_eq_mul_inv, div_lt_one hnz1]
          exact h1
        | 1 =>
          rw [Fin.prod_univ_two, h10, h11, zpow_zero, one_mul, zpow_one]
          exact h2
  refine ⟨nonUnimodularWitnessMatrix, WithLp.toLp 2 fun j : Fin 2 ↦
    if j = 0 then ((1 / 4 : ℝ) : ℂ) else ((1 / 2 : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
  · have hbdd : Bornology.IsBounded (monomialPolyhedron nonUnimodularWitnessMatrix) :=
      (isMonomialPolyhedronMatrix_iff.mp (isMonomialPolyhedronMatrix_one 2)).2.2.subset
        fun z hz ↦ by
          obtain ⟨h1, h2⟩ := (hmem z).mp hz
          rw [monomialPolyhedron_one]; intro k; fin_cases k
          · change ‖z 0‖ < 1; nlinarith [norm_nonneg (z 0)]
          · exact h2
    have hconn : IsConnected (monomialPolyhedron nonUnimodularWitnessMatrix) := by
      have himg : monomialPolyhedron nonUnimodularWitnessMatrix =
          (fun w : ℂ × ℂ ↦ WithLp.toLp 2 ![w.1, w.2]) ''
            {w : ℂ × ℂ | ‖w.1‖ ^ 2 < ‖w.2‖ ∧ ‖w.2‖ < 1} := by
        ext z; rw [hmem]
        refine ⟨fun hz ↦ ⟨(z 0, z 1), hz, by ext k; fin_cases k <;> rfl⟩, ?_⟩
        rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa using hab
      have hψ : {w : ℂ × ℂ | ‖w.1‖ ^ 2 < ‖w.2‖ ∧ ‖w.2‖ < 1} =
          (fun q : ℂ × ℂ ↦ (q.1 * q.2, q.2 ^ 2)) ''
            (Metric.ball (0 : ℂ) 1 ×ˢ (Metric.ball (0 : ℂ) 1 \ {0})) := by
        ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, mem_image, mem_prod, mem_ball_zero_iff,
          Set.mem_sdiff, mem_singleton_iff, Prod.exists, Prod.mk.injEq]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
        · have hb_pos : 0 < ‖b‖ := lt_of_le_of_lt (sq_nonneg _) h1
          let s : ℂ := ((Real.sqrt ‖b‖ : ℝ) : ℂ) *
            Complex.exp ((Complex.arg b / 2 : ℝ) * Complex.I)
          have hs2 : s ^ 2 = b := by
            dsimp only [s]
            rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hb_pos.le, ← Complex.exp_nat_mul]
            have harg : (2 : ℕ) * ((Complex.arg b / 2 : ℝ) * Complex.I) =
                (Complex.arg b : ℂ) * Complex.I := by push_cast; ring
            rw [harg]; exact Complex.norm_mul_exp_arg_mul_I b
          have hns : ‖s‖ = Real.sqrt ‖b‖ := by
            dsimp only [s]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hs_ne : s ≠ 0 := by
            rw [← norm_ne_zero_iff, hns]; exact (Real.sqrt_pos.mpr hb_pos).ne'
          refine ⟨a / s, s, ⟨?_, ?_, hs_ne⟩, div_mul_cancel₀ a hs_ne, hs2⟩
          · rw [norm_div, hns, div_lt_one (Real.sqrt_pos.mpr hb_pos)]
            have : ‖a‖ ^ 2 < (Real.sqrt ‖b‖) ^ 2 := by rwa [Real.sq_sqrt hb_pos.le]
            nlinarith [norm_nonneg a, Real.sqrt_nonneg ‖b‖]
          · rw [hns, Real.sqrt_lt' zero_lt_one]; linarith
        · rintro ⟨u, v, ⟨hu, hv, hv0⟩, rfl, rfl⟩
          rw [norm_mul, mul_pow, norm_pow]
          have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv0) 2
          have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
          exact ⟨by nlinarith, by nlinarith [norm_nonneg v]⟩
      have hpunct : IsConnected (Metric.ball (0 : ℂ) 1 \ {0}) := by
        let ψ : ℝ × ℝ → ℂ := fun q ↦ (Real.exp q.1 : ℂ) * Complex.exp (q.2 * Complex.I)
        rw [show Metric.ball (0 : ℂ) 1 \ {0} = ψ '' (Iio (0 : ℝ) ×ˢ (univ : Set ℝ)) by
          ext w; simp only [mem_image, mem_prod, mem_Iio, mem_univ, and_true, Prod.exists,
            Set.mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, ψ]
          refine ⟨fun ⟨hw1, hw0⟩ ↦ ?_, fun ⟨r, _, hr, h⟩ ↦ h ▸ ?_⟩
          · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            exact ⟨Real.log ‖w‖, Complex.arg w, Real.log_neg hnw_pos hw1, by
              rw [Real.exp_log hnw_pos]; exact Complex.norm_mul_exp_arg_mul_I w⟩
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact ⟨Real.exp_lt_one_iff.mpr hr,
              mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero r))
                (Complex.exp_ne_zero _)⟩]
        exact (isConnected_Iio.prod isConnected_univ).image ψ
          (by fun_prop : Continuous ψ).continuousOn
      rw [himg, hψ]
      have hconn1 : IsConnected ((fun q : ℂ × ℂ ↦ (q.1 * q.2, q.2 ^ 2)) ''
          (Metric.ball (0 : ℂ) 1 ×ˢ (Metric.ball (0 : ℂ) 1 \ {0}))) :=
        ((convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self zero_lt_one⟩).prod hpunct
          |>.image _ (by fun_prop : Continuous fun q : ℂ × ℂ ↦ (q.1 * q.2, q.2 ^ 2)).continuousOn
      exact hconn1.image _ ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ by
        fin_cases k <;> [exact continuous_fst; exact continuous_snd])).continuousOn
    exact isMonomialPolyhedronMatrix_iff.mpr ⟨isOpen_monomialPolyhedron _, hconn, hbdd⟩
  · rw [Matrix.det_fin_two, nonUnimodularWitnessMatrix_def]; decide
  · intro j; rw [rowGcd_def, nonUnimodularWitnessMatrix_def]; fin_cases j <;> decide
  · rw [hmem]; norm_num

end NonVacuity

end Papers.arxiv_2308_05834
