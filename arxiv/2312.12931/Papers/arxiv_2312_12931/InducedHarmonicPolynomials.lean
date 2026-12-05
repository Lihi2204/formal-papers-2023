module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12931.RealSphericalHarmonics
public import Papers.arxiv_2312_12931.SphericalHarmonicLaplacian
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Induced Harmonic Polynomials of Complex Spherical Harmonics

Formalization of `\label{lem:inducedharmonicpolynomial}` (`l.1110–1120`) and the real-restriction
and spherical-shadow eigenfunction remarks (`l.1123–1125`) of Annika Moucha, *Spectral synthesis
of the invariant Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`), proved under
standard Lean axioms: explicit harmonic $m$-homogeneous polynomials `harmonicPfmPoly m n` in
$\mathbb{C}[z_1, z_2, z_3]$ matching $\hat{G}$ on `complexNormSqDomain`, and their restriction to
$\mathbb{R}^3$ and $\mathbb{S}_{\mathbb{R}}^2$.

## Main declarations

* `Papers.arxiv_2312_12931.harmonicPfmPoly`, `isHomogeneous_harmonicPfmPoly`,
  `eval_harmonicPfmPoly_eq_hat`, `complexLaplacian3_eval_mvPolynomial`,
  `harmonicPfmPoly_mem_harmonicSubmodule`, `exists_harmonicSubmodule_eq_hat`.
* `Papers.arxiv_2312_12931.realLaplacian_eval_mvPolynomial`,
  `Papers.arxiv_2312_12931.realHomog_and_realLaplacian_eq_zero_of_mem_harmonicSubmodule`,
  `Papers.arxiv_2312_12931.inducedHarmonicPoly_real_and_sphere_shadow`.

## Source correspondence

* `\label{lem:inducedharmonicpolynomial}` (`l.1110–1120`): `harmonicPfmPoly`,
  `exists_harmonicSubmodule_eq_hat`.
* Real and $\widehat{\mathbb{C}}$ remarks (`l.1123–1125`):
  `inducedHarmonicPoly_real_and_sphere_shadow`.

## Formalization Notes

* `l.1124`(ii) prints $\Delta_{\widehat{\mathbb{C}}} f = 4m(m+1) f$ instead of
  $\Delta_{\widehat{\mathbb{C}}}^{\mathrm{unscaled}} f = -m(m+1) f$ (or $-4m(m+1)f$ for the
  factor-$4$ spherical Laplacian).
-/

public section

open Filter Finset Function Metric Set TopologicalSpace
open scoped ContDiff Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

private lemma coeff_comp_neg_X (P : Polynomial ℂ) (j : ℕ) :
    (P.comp (-Polynomial.X)).coeff j = (-1 : ℂ) ^ j * P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq]; ring
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.X_pow_comp,
      show (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1 : ℂ) * Polynomial.X from by
        simp,
      mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : j = n
    · subst h; simp [mul_comm]
    · simp [h]

private lemma jacobiPoly_symm_coeff_eq_zero {d r j : ℕ} (hodd : ¬ Even (r - j)) :
    (Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) r).coeff j = 0 := by
  by_cases hjr : r < j
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Polynomial.natDegree_jacobiPoly_le ℂ (d : ℂ) (d : ℂ) r).trans_lt hjr)
  · have hcomp := congrArg (fun Q : Polynomial ℂ ↦ Q.coeff j)
      (Polynomial.jacobiPoly_comp_neg_X ℂ (d : ℂ) (d : ℂ) r)
    rw [coeff_comp_neg_X, Polynomial.coeff_C_mul] at hcomp
    have hparity : (-1 : ℂ) ^ j = -((-1 : ℂ) ^ r) := by
      have hod : Odd (r - j) := Nat.not_even_iff_odd.mp hodd
      rcases hod with ⟨k, hk⟩
      have hr : r = j + (2 * k + 1) := by omega
      rw [hr, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]; ring
    rw [hparity] at hcomp
    have h2 : (2 : ℂ) * (-1 : ℂ) ^ r *
        (Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) r).coeff j = 0 := by
      linear_combination -hcomp
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero r (by norm_num)))

/-- Radial symmetric Jacobi factor polynomial $|\mathbf{z}|_{\mathbb{C}}^{r}
P_r^{(d, d)}(z_3 / |\mathbf{z}|_{\mathbb{C}})$ as an element of $\mathbb{C}[z_1, z_2, z_3]$. -/
def radialJacobiMvPoly (d r : ℕ) : MvPolynomial (Fin 3) ℂ :=
  let P := Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) r
  ∑ j ∈ Finset.range (r + 1),
    if Even (r - j) then
      MvPolynomial.C (P.coeff j) *
        (MvPolynomial.normSq (Fin 3) ℂ) ^ ((r - j) / 2) * (MvPolynomial.X 2) ^ j
    else 0

theorem radialJacobiMvPoly_def (d r : ℕ) :
    radialJacobiMvPoly d r =
      let P := Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) r
      ∑ j ∈ Finset.range (r + 1),
        if Even (r - j) then
          MvPolynomial.C (P.coeff j) *
            (MvPolynomial.normSq (Fin 3) ℂ) ^ ((r - j) / 2) * (MvPolynomial.X 2) ^ j
        else 0 := by
  rw [radialJacobiMvPoly]

private lemma isHomogeneous_radialJacobiMvPoly (d r : ℕ) :
    (radialJacobiMvPoly d r).IsHomogeneous r := by
  rw [radialJacobiMvPoly_def, ← MvPolynomial.mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hev : Even (r - j)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, MvPolynomial.mem_homogeneousSubmodule]
    have hdeg : 2 * ((r - j) / 2) + j = r := by rcases hev with ⟨k, hk⟩; omega
    have hnorm : ((MvPolynomial.normSq (Fin 3) ℂ) ^ ((r - j) / 2)).IsHomogeneous
        (2 * ((r - j) / 2)) :=
      (MvPolynomial.isHomogeneous_normSq (Fin 3) ℂ).pow ((r - j) / 2)
    have h1 := (hnorm.C_mul ((Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) r).coeff j)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow j)
    simpa only [one_mul, hdeg] using h1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hev]; exact Submodule.zero_mem _

private lemma eval_radialJacobiMvPoly (d r : ℕ) {z : Fin 3 → ℂ} (hz : z ∈ complexNormSqDomain) :
    MvPolynomial.eval z (radialJacobiMvPoly d r) =
      complexLength z ^ r *
        (Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) r).eval (z 2 / complexLength z) := by
  have hr0 := complexLength_ne_zero hz
  have hnorm : MvPolynomial.eval z (MvPolynomial.normSq (Fin 3) ℂ) = complexLength z ^ 2 := by
    rw [MvPolynomial.eval_normSq, Fin.sum_univ_three, complexLength_sq hz]
  rw [radialJacobiMvPoly_def]
  dsimp only
  rw [map_sum]
  have hdeg : (Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) r).natDegree ≤ r :=
    Polynomial.natDegree_jacobiPoly_le ℂ _ _ _
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hev : Even (r - j)
  · simp only [hev, ↓reduceIte, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      hnorm, div_pow]
    have hexp : 2 * ((r - j) / 2) = r - j := by rcases hev with ⟨k, hk⟩; omega
    rw [← pow_mul, hexp]
    have hsplit : complexLength z ^ r = complexLength z ^ (r - j) * complexLength z ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjr]
    rw [hsplit]
    have hjp : complexLength z ^ j ≠ 0 := pow_ne_zero j hr0
    field_simp [hjp]
  · simp only [hev, ↓reduceIte, map_zero, jacobiPoly_symm_coeff_eq_zero hev, zero_mul, mul_zero]

/-- Explicit $m$-homogeneous polynomial in $\mathbb{C}[z_1, z_2, z_3]$ corresponding to the complex
spherical harmonic $\hat{G}$ for $F = P_n^{-m}$ (`\label{lem:inducedharmonicpolynomial}`, `l.1110`,
and `\label{eq:CSHJacobi}`, `l.1118`). -/
def harmonicPfmPoly (m : ℕ) (n : ℤ) : MvPolynomial (Fin 3) ℂ :=
  if n.natAbs ≤ m then
    MvPolynomial.C ((-1 : ℂ) ^ m) *
      ((if 0 ≤ n then
          MvPolynomial.C (-1 : ℂ) * MvPolynomial.X 0 +
            MvPolynomial.C Complex.I * MvPolynomial.X 1
        else
          MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) *
        MvPolynomial.C (2⁻¹ : ℂ)) ^ n.natAbs *
      radialJacobiMvPoly n.natAbs (m - n.natAbs)
  else 0

theorem harmonicPfmPoly_def (m : ℕ) (n : ℤ) :
    harmonicPfmPoly m n =
      if n.natAbs ≤ m then
        MvPolynomial.C ((-1 : ℂ) ^ m) *
          ((if 0 ≤ n then
              MvPolynomial.C (-1 : ℂ) * MvPolynomial.X 0 +
                MvPolynomial.C Complex.I * MvPolynomial.X 1
            else
              MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1) *
            MvPolynomial.C (2⁻¹ : ℂ)) ^ n.natAbs *
          radialJacobiMvPoly n.natAbs (m - n.natAbs)
      else 0 := by
  rw [harmonicPfmPoly]

theorem isHomogeneous_harmonicPfmPoly (m : ℕ) (n : ℤ) :
    (harmonicPfmPoly m n).IsHomogeneous m := by
  rw [harmonicPfmPoly_def]
  by_cases hn : n.natAbs ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    let lin : MvPolynomial (Fin 3) ℂ :=
      if 0 ≤ n then
        MvPolynomial.C (-1 : ℂ) * MvPolynomial.X 0 +
          MvPolynomial.C Complex.I * MvPolynomial.X 1
      else
        MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
    have hx0 : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)
    have hx1 : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)
    have hlin : lin.IsHomogeneous 1 := by
      dsimp only [lin]
      by_cases hn0 : 0 ≤ n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn0 h]
        exact (hx0.C_mul (-1 : ℂ)).add (hx1.C_mul Complex.I)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
        exact hx0.add (hx1.C_mul Complex.I)
    have hC2 : (MvPolynomial.C (2⁻¹ : ℂ) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 :=
      @MvPolynomial.isHomogeneous_C (Fin 3) ℂ _ (2⁻¹ : ℂ)
    have hfac : (lin * MvPolynomial.C (2⁻¹ : ℂ)).IsHomogeneous 1 := by
      simpa only [add_zero] using hlin.mul hC2
    have hpow : ((lin * MvPolynomial.C (2⁻¹ : ℂ)) ^ n.natAbs).IsHomogeneous n.natAbs := by
      simpa only [one_mul] using hfac.pow n.natAbs
    have h1 := (hpow.C_mul ((-1 : ℂ) ^ m)).mul
      (isHomogeneous_radialJacobiMvPoly n.natAbs (m - n.natAbs))
    simpa only [Nat.add_sub_cancel' hn] using h1
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem eval_harmonicPfmPoly_eq_hat (m : ℕ) (n : ℤ) {z : Fin 3 → ℂ}
    (hz : z ∈ complexNormSqDomain) :
    MvPolynomial.eval z (harmonicPfmPoly m n) =
      complexSphericalHarmonicHat m (pfmOmega m n) z := by
  classical
  by_cases hn : n.natAbs ≤ m
  · let σ : ComplexTwoSphere := ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
      (div_complexLength_mem_complexTwoSphereSet hz)
    have hhat : complexSphericalHarmonicHat m (pfmOmega m n) z =
        complexLength z ^ m *
          complexSphericalHarmonicHat m (pfmOmega m n) (σ : Fin 3 → ℂ) := by
      rw [complexSphericalHarmonicHat_def, dite_eq_left_of_eq_true (eq_true hz),
        complexSphericalHarmonicHat_of_mem_sphere]
    have hr0 := complexLength_ne_zero hz
    rw [hhat, harmonicPfmPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h, map_mul, map_mul,
      MvPolynomial.eval_C, map_pow, eval_radialJacobiMvPoly _ _ hz]
    rcases Int.eq_nat_or_neg n with ⟨d, rfl | rfl⟩
    · have hd : d ≤ m := by simpa using hn
      have hpowd : complexLength z ^ d * complexLength z ^ (m - d) = complexLength z ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hd]
      rw [complexSphericalHarmonicHat_pfmOmega_nonneg_of_mem_sphere hd σ]
      simp only [Int.natAbs_natCast, Int.natCast_nonneg, ↓reduceIte, map_mul, map_add,
        MvPolynomial.eval_C, MvPolynomial.eval_X, σ, ComplexTwoSphere.val_mk]
      have hfac : ((-1 : ℂ) * z 0 + Complex.I * z 1) * 2⁻¹ =
          complexLength z * ((-(z 0 / complexLength z) +
            Complex.I * (z 1 / complexLength z)) / 2) := by
        field_simp [hr0]
      rw [hfac, mul_pow]
      calc (-1 : ℂ) ^ m * (complexLength z ^ d *
              ((-(z 0 / complexLength z) + Complex.I * (z 1 / complexLength z)) / 2) ^ d) *
            (complexLength z ^ (m - d) *
              (Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) (m - d)).eval (z 2 / complexLength z))
          = (complexLength z ^ d * complexLength z ^ (m - d)) *
              ((-1 : ℂ) ^ m *
                ((-(z 0 / complexLength z) + Complex.I * (z 1 / complexLength z)) / 2) ^ d *
                (Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) (m - d)).eval
                  (z 2 / complexLength z)) := by ring
        _ = _ := by rw [hpowd]
    · by_cases hd0 : d = 0
      · subst hd0
        have hzero : (-((0 : ℕ) : ℤ)) = (0 : ℤ) := by norm_num
        have hcs := complexSphericalHarmonicHat_pfmOmega_nonneg_of_mem_sphere (Nat.zero_le m) σ
        rw [CharP.cast_eq_zero] at hcs
        rw [hzero, hcs]
        simp only [Int.natAbs_zero, Nat.cast_zero, pow_zero, mul_one, tsub_zero, σ,
          ComplexTwoSphere.val_mk]
        ring
      · have hd : d ≤ m := by simpa using hn
        have hpowd : complexLength z ^ d * complexLength z ^ (m - d) = complexLength z ^ m := by
          rw [← pow_add, Nat.add_sub_cancel' hd]
        have hneg : ¬ (0 ≤ -(d : ℤ)) := by omega
        have hn' : (-(d : ℤ)).natAbs = d := Int.natAbs_neg d
        have hcs := complexSphericalHarmonicHat_pfmOmega_neg_of_mem_sphere (m := m) (n := d) hd σ
        simp only [hn', hneg, ↓reduceIte, map_mul, map_add, MvPolynomial.eval_C,
          MvPolynomial.eval_X, σ, ComplexTwoSphere.val_mk] at hcs ⊢
        rw [hcs]
        have hfac : (z 0 + Complex.I * z 1) * 2⁻¹ =
            complexLength z * ((z 0 / complexLength z + Complex.I * (z 1 / complexLength z)) /
              2) := by
          field_simp [hr0]
        rw [hfac, mul_pow]
        calc (-1 : ℂ) ^ m * (complexLength z ^ d *
                ((z 0 / complexLength z + Complex.I * (z 1 / complexLength z)) / 2) ^ d) *
              (complexLength z ^ (m - d) *
                (Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) (m - d)).eval
                  (z 2 / complexLength z))
            = (complexLength z ^ d * complexLength z ^ (m - d)) *
                ((-1 : ℂ) ^ m *
                  ((z 0 / complexLength z + Complex.I * (z 1 / complexLength z)) / 2) ^ d *
                  (Polynomial.jacobiPoly ℂ (d : ℂ) (d : ℂ) (m - d)).eval
                    (z 2 / complexLength z)) := by ring
          _ = _ := by rw [hpowd]
  · have hlt : m < n.natAbs := not_le.mp hn
    rw [harmonicPfmPoly_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn, map_zero,
      pfmOmega_eq_zero_of_lt hlt, complexSphericalHarmonicHat_def,
      dite_eq_left_of_eq_true (eq_true hz)]
    simp

private lemma hasFDerivAt_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (z : Fin d → ℂ) :
    HasFDerivAt (fun w : Fin d → ℂ ↦ MvPolynomial.eval w P)
      (∑ i : Fin d, MvPolynomial.eval z (MvPolynomial.pderiv i P) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i) z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa [MvPolynomial.eval_C, MvPolynomial.pderiv_C] using hasFDerivAt_const a z
  | add p q ihp ihq =>
    have hev : (fun w ↦ MvPolynomial.eval w (p + q)) =
        fun w ↦ MvPolynomial.eval w p + MvPolynomial.eval w q := by ext w; simp
    rw [hev]
    refine (ihp.add ihq).congr_fderiv ?_
    ext v; simp [Finset.sum_add_distrib, add_mul]
  | mul_X p j ihp =>
    have hev : (fun w ↦ MvPolynomial.eval w (p * MvPolynomial.X j)) =
        fun w ↦ MvPolynomial.eval w p * w j := by ext w; simp
    rw [hev]
    have hmul := ihp.mul
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).hasFDerivAt
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X,
      Pi.single_apply, apply_ite (MvPolynomial.eval z), map_one, map_zero]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hsum1 : (∑ i : Fin d, MvPolynomial.eval z (MvPolynomial.pderiv i p) * (z j * v i)) =
        ∑ x : Fin d, z j * (MvPolynomial.eval z (MvPolynomial.pderiv x p) * v x) := by
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum2 : (∑ i : Fin d, MvPolynomial.eval z p *
          ((if j = i then (1 : ℂ) else 0) * v i)) = MvPolynomial.eval z p * v j := by
      simp [mul_ite]
    rw [hsum1, hsum2, add_comm]

/-- Complex Euclidean Laplacian of a polynomial evaluates via `MvPolynomial.laplacian`. -/
theorem complexLaplacian3_eval_mvPolynomial (P : MvPolynomial (Fin 3) ℂ) (z : Fin 3 → ℂ) :
    complexLaplacian3 (fun w ↦ MvPolynomial.eval w P) z =
      MvPolynomial.eval z (MvPolynomial.laplacian P) := by
  rw [complexLaplacian3_def, MvPolynomial.laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hev : (fun w ↦ fderiv ℂ (fun u ↦ MvPolynomial.eval u P) w (Pi.single k 1)) =
      fun w ↦ MvPolynomial.eval w (MvPolynomial.pderiv k P) := by
    ext w
    rw [(hasFDerivAt_mvPolynomial_eval P w).fderiv]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  rw [complexSecondPartial_def, hev,
    (hasFDerivAt_mvPolynomial_eval (MvPolynomial.pderiv k P) z).fderiv]
  simp [Pi.single_apply, Finset.sum_ite_eq']

private lemma mvPolynomial_eq_zero_of_eval_eq_zero_on_pi {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) (s : Fin d → Set ℂ) (hs : ∀ i : Fin d, (s i).Infinite)
    (heval : ∀ z : Fin d → ℂ, (∀ i, z i ∈ s i) → MvPolynomial.eval z P = 0) : P = 0 := by
  induction d with
  | zero =>
    have hC : ∀ Q : MvPolynomial (Fin 0) ℂ, Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add]; rw [← hp, ← hq]
      | mul_X p j _ => exact Fin.elim0 j
    rw [hC P, heval Fin.elim0 fun i ↦ Fin.elim0 i, map_zero]
  | succ k ih =>
    let Q := MvPolynomial.finSuccEquiv ℂ k P
    have hQ : Q = 0 := by
      rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
      intro j
      rw [Polynomial.coeff_zero]
      refine ih (Q.coeff j) (fun i ↦ s i.succ) (fun i ↦ hs i.succ) fun y hy ↦ ?_
      have hpoly : Polynomial.map (MvPolynomial.eval y) Q = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hs 0).mono fun x hx ↦ ?_)
        change (Polynomial.map (MvPolynomial.eval y) Q).IsRoot x
        rw [Polynomial.IsRoot.def, ← MvPolynomial.eval_eq_eval_mv_eval' y x P]
        exact heval (Fin.cons x y) (Fin.cases hx hy)
      have hc := congrArg (fun R : Polynomial ℂ ↦ R.coeff j) hpoly
      simpa using hc
    exact (MvPolynomial.finSuccEquiv ℂ k).injective (by simpa [Q] using hQ)

private lemma laplacian_eq_zero_of_complexLaplacian3_eq_zero {P : MvPolynomial (Fin 3) ℂ}
    (h : ∀ z ∈ complexNormSqDomain, complexLaplacian3 (fun w ↦ MvPolynomial.eval w P) z = 0) :
    MvPolynomial.laplacian P = 0 := by
  let s : Fin 3 → Set ℂ := fun _ ↦ (fun r : ℝ ↦ (r : ℂ)) '' Set.Ioi (1 : ℝ)
  have hs : ∀ i : Fin 3, (s i).Infinite := fun _ ↦
    Set.Ioi_infinite (1 : ℝ) |>.image Complex.ofReal_injective.injOn
  refine mvPolynomial_eq_zero_of_eval_eq_zero_on_pi (MvPolynomial.laplacian P) s hs fun z hz ↦ ?_
  have hz' : ∀ i : Fin 3, ∃ r : ℝ, 1 < r ∧ (r : ℂ) = z i := fun i ↦ by
    simpa only [s, Set.mem_image, Set.mem_Ioi] using hz i
  choose r hr hzr using hz'
  have hmem : z ∈ complexNormSqDomain := by
    rw [mem_complexNormSqDomain_iff, Complex.mem_slitPlane_iff]
    left
    have heq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = ((r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 : ℝ) : ℂ) := by
      rw [← hzr 0, ← hzr 1, ← hzr 2]; push_cast; ring
    rw [heq, Complex.ofReal_re]
    nlinarith [hr 0, hr 1, hr 2]
  rw [← complexLaplacian3_eval_mvPolynomial]
  exact h z hmem

theorem harmonicPfmPoly_mem_harmonicSubmodule (m : ℕ) (n : ℤ) :
    harmonicPfmPoly m n ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ m := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff]
  refine ⟨isHomogeneous_harmonicPfmPoly m n, laplacian_eq_zero_of_complexLaplacian3_eq_zero ?_⟩
  intro z hz
  have hev : (fun w ↦ MvPolynomial.eval w (harmonicPfmPoly m n)) =ᶠ[𝓝 z]
      complexSphericalHarmonicHat m (pfmOmega m n) := by
    filter_upwards [isOpen_complexNormSqDomain.mem_nhds hz] with w hw
    exact eval_harmonicPfmPoly_eq_hat m n hw
  have h1 : complexLaplacian3 (fun w ↦ MvPolynomial.eval w (harmonicPfmPoly m n)) z =
      complexLaplacian3 (complexSphericalHarmonicHat m (pfmOmega m n)) z := by
    rw [complexLaplacian3_def, complexLaplacian3_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [complexSecondPartial_def, complexSecondPartial_def]
    have hfd : (fun w ↦ fderiv ℂ (fun u ↦ MvPolynomial.eval u (harmonicPfmPoly m n)) w
        (Pi.single k 1)) =ᶠ[𝓝 z]
        fun w ↦ fderiv ℂ (complexSphericalHarmonicHat m (pfmOmega m n)) w (Pi.single k 1) := by
      filter_upwards [hev.eventuallyEq_nhds] with w hw; rw [hw.fderiv_eq]
    rw [hfd.fderiv_eq]
  rw [h1]
  exact (complexLaplacian3_complexSphericalHarmonicHat_eq_zero_iff m (pfmOmega m n)).mpr
    (pfmOmega_mem_eigenspaceOmega m n) z hz

/-- Induced harmonic $m$-homogeneous polynomial theorem (`\label{lem:inducedharmonicpolynomial}`,
`l.1110`): for every $m \in \mathbb{N}_0$ and $F \in X_{4m(m+1)}(\Omega)$, there is a harmonic
$m$-homogeneous polynomial $P \in \mathrm{harmonicSubmodule}\ (\mathrm{Fin}\ 3)\ \mathbb{C}\ m$
agreeing with $\hat{G}$ on `complexNormSqDomain` (and in particular on the right-half-plane radial
domain `rightHalfPlaneRadialDomain`). -/
theorem exists_harmonicSubmodule_eq_hat (m : ℕ) {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ m,
      ∀ z ∈ complexNormSqDomain, complexSphericalHarmonicHat m F z = MvPolynomial.eval z P := by
  rw [eigenspaceOmega_eq_span_pfm, Finsupp.mem_span_range_iff_exists_finsupp] at hF
  rcases hF with ⟨c, rfl⟩
  let P : MvPolynomial (Fin 3) ℂ := c.sum fun n a ↦ a • harmonicPfmPoly m n.1
  refine ⟨P, Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (harmonicPfmPoly_mem_harmonicSubmodule m n.1), fun z hz ↦ ?_⟩
  classical
  rw [complexSphericalHarmonicHat_def, dite_eq_left_of_eq_true (eq_true hz)]
  have hsum_eval : MvPolynomial.eval z P =
      ∑ x ∈ c.support, c x * MvPolynomial.eval z (harmonicPfmPoly m x.1) := by
    simp only [P, Finsupp.sum, map_sum, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C]
  rw [hsum_eval]
  have hLHS : complexLength z ^ m *
      ((c.sum fun n a ↦ a • pfmOmega m n.1 : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ))
        (complexSphereToOmega
          (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
            (div_complexLength_mem_complexTwoSphereSet hz))) =
      ∑ x ∈ c.support, c x * (complexLength z ^ m *
        ((pfmOmega m x.1 : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ))
          (complexSphereToOmega
            (ComplexTwoSphere.mk (fun i ↦ z i / complexLength z)
              (div_complexLength_mem_complexTwoSphereSet hz)))) := by
    simp only [Finsupp.sum]
    have heval_sum : ∀ p : OmegaDomain,
        ((∑ x ∈ c.support, c x • pfmOmega m x.1 : holomorphicFunctionsOmega) :
          C(OmegaDomain, ℂ)) p =
        ∑ x ∈ c.support, c x * ((pfmOmega m x.1 : holomorphicFunctionsOmega) :
          C(OmegaDomain, ℂ)) p := fun p ↦ by
      simp [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]
    rw [heval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hLHS]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [eval_harmonicPfmPoly_eq_hat m n.1 hz, complexSphericalHarmonicHat_def,
    dite_eq_left_of_eq_true (eq_true hz)]

private lemma hasFDerivAt_mvPolynomial_eval_real {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (x : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) P)
      (∑ i : Fin d, MvPolynomial.eval (fun k ↦ (x k : ℂ)) (MvPolynomial.pderiv i P) •
        (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i))) x := by
  let incl : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) :=
    ContinuousLinearMap.pi fun i ↦
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
  have heq : (fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) P) =
      (fun w : Fin d → ℂ ↦ MvPolynomial.eval w P) ∘ incl := by
    ext y; simp [incl]
  rw [heq]
  have h1 := ((hasFDerivAt_mvPolynomial_eval P (incl x)).restrictScalars ℝ).comp x incl.hasFDerivAt
  refine h1.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    smul_apply, sum_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    incl]
  rfl

/-- Real Euclidean Laplacian of the real restriction of a polynomial `P : MvPolynomial (Fin d) ℂ`
equals the evaluation of `MvPolynomial.laplacian P`. -/
theorem realLaplacian_eval_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (x : Fin d → ℝ) :
    realLaplacian (fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) P) x =
      MvPolynomial.eval (fun k ↦ (x k : ℂ)) (MvPolynomial.laplacian P) := by
  rw [realLaplacian_def, MvPolynomial.laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hev : (fun y : Fin d → ℝ ↦
      fderiv ℝ (fun u : Fin d → ℝ ↦ MvPolynomial.eval (fun j ↦ (u j : ℂ)) P) y (Pi.single k 1)) =
      fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) (MvPolynomial.pderiv k P) := by
    ext y
    rw [(hasFDerivAt_mvPolynomial_eval_real P y).fderiv]
    simp [Pi.single_apply, apply_ite Complex.ofReal]
  rw [realSecondPartial_def, hev,
    (hasFDerivAt_mvPolynomial_eval_real (MvPolynomial.pderiv k P) x).fderiv]
  simp [Pi.single_apply, apply_ite Complex.ofReal]

private lemma isHomogeneous_eval_smul {d m : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous m) (c : ℂ) (x : Fin d → ℂ) :
    MvPolynomial.eval (fun k ↦ c * x k) P = c ^ m * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ i : Fin d, e i = m := by
    have hne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP hne
  have hprod : (∏ i : Fin d, (c * x i) ^ e i) = c ^ m * ∏ i : Fin d, x i ^ e i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

/-- Property `(i)` (`l.1123`): every $P \in \mathrm{harmonicSubmodule}\ (\mathrm{Fin}\ d)\
\mathbb{C}\ m$ restricts to an $m$-homogeneous polynomial on $\mathbb{R}^d$ satisfying
$\Delta_{\mathbb{R}^d} P = 0$. -/
theorem realHomog_and_realLaplacian_eq_zero_of_mem_harmonicSubmodule {d m : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℂ m) :
    (∀ (r : ℝ) (x : Fin d → ℝ),
      MvPolynomial.eval (fun k ↦ ((r * x k : ℝ) : ℂ)) P =
        (r : ℂ) ^ m * MvPolynomial.eval (fun k ↦ (x k : ℂ)) P) ∧
      ∀ x : Fin d → ℝ,
        realLaplacian (fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) P) x = 0 := by
  rcases MvPolynomial.mem_harmonicSubmodule_iff.mp hP with ⟨hhom, hlap⟩
  refine ⟨fun r x ↦ ?_, fun x ↦ ?_⟩
  · simpa only [Complex.ofReal_mul] using isHomogeneous_eval_smul hhom (r : ℂ) (fun k ↦ (x k : ℂ))
  · rw [realLaplacian_eval_mvPolynomial, hlap, map_zero]

private lemma contDiff_mvPolynomial_eval_real {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    ContDiff ℝ 2 (fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq =>
    have heq : (fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) (p + q)) =
        fun y ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) p +
          MvPolynomial.eval (fun k ↦ (y k : ℂ)) q := by
      ext y; simp
    rw [heq]; exact hp.add hq
  | mul_X p j hp =>
    have hX : ContDiff ℝ 2 (fun y : Fin d → ℝ ↦ (y j : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).contDiff
    have heq : (fun y : Fin d → ℝ ↦
        MvPolynomial.eval (fun k ↦ (y k : ℂ)) (p * MvPolynomial.X j)) =
        fun y ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) p * (y j : ℂ) := by
      ext y; simp
    rw [heq]; exact hp.mul hX

private lemma contDiffAt_ofReal_norm_pow_three (m : ℕ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ (realEuclidNorm y : ℂ) ^ m) x := by
  have hsum : ∀ s : Finset (Fin 3), ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ ∑ k ∈ s, y k ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        a).contDiff.pow 2).add ih
  have hsq : ContDiff ℝ 2 (realEuclidNormSq (d := 3)) := by
    rw [show (realEuclidNormSq (d := 3)) = fun y : Fin 3 → ℝ ↦ ∑ k : Fin 3, y k ^ 2 from
      funext realEuclidNormSq_def]
    exact hsum Finset.univ
  have hsqrt : ContDiffAt ℝ 2 (realEuclidNorm (d := 3)) x := by
    rw [show (realEuclidNorm (d := 3)) = fun y : Fin 3 → ℝ ↦ Real.sqrt (realEuclidNormSq y) from
      funext realEuclidNorm_def]
    exact (contDiffAt_id.sqrt (realEuclidNormSq_pos_iff.mpr hx).ne').comp x hsq.contDiffAt
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hsqrt).pow m

/-- Combined properties `(i)–(ii)` (`l.1123–1125`): for every $F \in X_{4m(m+1)}(\Omega)$,
(i) $\hat{G}$ restricts from `complexNormSqDomain` to an $m$-homogeneous $\Delta_{\mathbb{R}^3}$-
harmonic polynomial on $\mathbb{R}^3$ whose real-sphere restriction satisfies
$\Delta_{\mathbb{S}_{\mathbb{R}}^2} q = -m(m+1) q$; and
(ii) the spherical shadow $f(z) = F(z, -\bar{z})$ is an eigenfunction of
$\Delta_{\widehat{\mathbb{C}}}$ (with eigenvalue $-4 m (m + 1)$ for the factor-$4$ normalization
and $-m(m+1)$ for the unscaled normalization), while
$S^{-1}(\mathbb{S}_{\mathbb{R}}^2) = \mathrm{L}_{\widehat{\mathbb{C}}}$. -/
theorem inducedHarmonicPoly_real_and_sphere_shadow (m : ℕ) {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    (∃ P ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ m,
      (∀ z ∈ complexNormSqDomain, complexSphericalHarmonicHat m F z = MvPolynomial.eval z P) ∧
      (∀ x : Fin 3 → ℝ,
        realLaplacian (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) P) x = 0) ∧
      (∀ σ : RealTwoSphere,
        realSphericalLaplacian (fun τ : RealTwoSphere ↦
          (F : C(OmegaDomain, ℂ)) (complexSphereToOmega (realToComplexSphere τ))) σ =
          -((m : ℂ) * ((m : ℂ) + 1)) *
            (F : C(OmegaDomain, ℂ)) (complexSphereToOmega (realToComplexSphere σ)))) ∧
    (sphericalLaplaceSphere (shadowSphereFun F) =
        (-(4 * (m : ℂ) * ((m : ℂ) + 1))) • shadowSphereFun F ∧
      (∀ z : ℂ, sphericalLaplaceUnscaled (fun u : ℂ ↦ shadowSphereFun F u) z =
        (-(m : ℂ) * ((m : ℂ) + 1)) * shadowSphereFun F z) ∧
      complexSphereToOmega '' Set.range realToComplexSphere = rotDiagonal) := by
  obtain ⟨P, hP, hPeq⟩ := exists_harmonicSubmodule_eq_hat m hF
  obtain ⟨hPhom, hPlap⟩ := realHomog_and_realLaplacian_eq_zero_of_mem_harmonicSubmodule hP
  let q : RealTwoSphere → ℂ := fun τ ↦
    (F : C(OmegaDomain, ℂ)) (complexSphereToOmega (realToComplexSphere τ))
  have hP_q : ∀ x : Fin 3 → ℝ, x ≠ 0 →
      radialHomogExt m q x = MvPolynomial.eval (fun k ↦ (x k : ℂ)) P := by
    intro x hx
    let r : ℝ := realEuclidNorm x
    have hr : 0 < r := realEuclidNorm_pos_iff.mpr hx
    let τ : RealTwoSphere := ⟨r⁻¹ • WithLp.toLp 2 x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        ← realEuclidNorm_withLp (WithLp.toLp 2 x)]
      exact inv_mul_cancel₀ hr.ne'⟩
    have hx_eq : x = r • fun k ↦ (τ : EuclideanSpace ℝ (Fin 3)) k := by
      ext k
      change x k = r * (r⁻¹ * x k)
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    have hqτ : q τ = MvPolynomial.eval (fun k ↦ ((τ : EuclideanSpace ℝ (Fin 3)) k : ℂ)) P := by
      have hmem := complexTwoSphereSet_subset_complexNormSqDomain
        (realToComplexSphere τ).mem_complexTwoSphereSet
      have hval := hPeq _ hmem
      rw [complexSphericalHarmonicHat_of_mem_sphere] at hval
      have heval_eq : MvPolynomial.eval (realToComplexSphere τ : Fin 3 → ℂ) P =
          MvPolynomial.eval (fun k ↦ ((τ : EuclideanSpace ℝ (Fin 3)) k : ℂ)) P :=
        congrArg (fun x ↦ MvPolynomial.eval x P) (funext (coe_realToComplexSphere_apply τ))
      exact hval.trans heval_eq
    calc radialHomogExt m q x
        = radialHomogExt m q (r • fun k ↦ (τ : EuclideanSpace ℝ (Fin 3)) k) := by rw [← hx_eq]
      _ = (r : ℂ) ^ m * q τ := by
          rw [radialHomogExt_def, radialZeroExt_of_pos_smul q hr, radialZeroExt_sphere,
            realEuclidNorm_smul_real, abs_of_pos hr,
            show realEuclidNorm (fun k ↦ (τ : EuclideanSpace ℝ (Fin 3)) k) = 1 by
              rw [realEuclidNorm_withLp, mem_sphere_zero_iff_norm.mp τ.2], mul_one]
      _ = (r : ℂ) ^ m * MvPolynomial.eval (fun k ↦ ((τ : EuclideanSpace ℝ (Fin 3)) k : ℂ)) P := by
          rw [hqτ]
      _ = MvPolynomial.eval (fun k ↦ ((r * (τ : EuclideanSpace ℝ (Fin 3)) k : ℝ) : ℂ)) P :=
          (hPhom r _).symm
      _ = MvPolynomial.eval (fun k ↦ (x k : ℂ)) P := by rw [hx_eq]; rfl
  have hq_cd : ∀ σ : RealTwoSphere,
      ContDiffAt ℝ 2 (radialZeroExt q) (fun k ↦ (σ : EuclideanSpace ℝ (Fin 3)) k) := by
    intro σ
    let x₀ : Fin 3 → ℝ := fun k ↦ (σ : EuclideanSpace ℝ (Fin 3)) k
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hn : realEuclidNorm x₀ = 1 := by
        rw [realEuclidNorm_withLp, mem_sphere_zero_iff_norm.mp σ.2]
      rw [h0, show realEuclidNorm (0 : Fin 3 → ℝ) = 0 by simp [realEuclidNorm_def,
        realEuclidNormSq_def]] at hn
      exact one_ne_zero hn.symm
    have hev : radialZeroExt q =ᶠ[𝓝 x₀]
        fun y : Fin 3 → ℝ ↦
          ((realEuclidNorm y : ℂ) ^ m)⁻¹ * MvPolynomial.eval (fun k ↦ (y k : ℂ)) P := by
      filter_upwards [isOpen_ne.mem_nhds hx₀_ne] with y hy
      have hy_ne : (realEuclidNorm y : ℂ) ^ m ≠ 0 :=
        pow_ne_zero m (Complex.ofReal_ne_zero.mpr (realEuclidNorm_pos_iff.mpr hy).ne')
      rw [← hP_q y hy, radialHomogExt_def, ← mul_assoc, inv_mul_cancel₀ hy_ne, one_mul]
    have hpoly_cd : ContDiff ℝ 2
        (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval (fun k ↦ (y k : ℂ)) P) :=
      contDiff_mvPolynomial_eval_real P
    have hinv_cd : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ ↦ ((realEuclidNorm y : ℂ) ^ m)⁻¹) x₀ :=
      (contDiffAt_ofReal_norm_pow_three m hx₀_ne).inv
        (pow_ne_zero m (Complex.ofReal_ne_zero.mpr (realEuclidNorm_pos_iff.mpr hx₀_ne).ne'))
    exact (hinv_cd.mul hpoly_cd.contDiffAt).congr_of_eventuallyEq hev
  have hsph : ∀ σ : RealTwoSphere,
      realSphericalLaplacian q σ = -((m : ℂ) * ((m : ℂ) + 1)) * q σ := by
    have h0 : ∀ x : Fin 3 → ℝ, x ≠ 0 → realLaplacian (radialHomogExt m q) x = 0 := by
      intro x hx
      rw [realLaplacian_def]
      have hsec : ∀ k : Fin 3, realSecondPartial k (radialHomogExt m q) x =
          realSecondPartial k (fun y : Fin 3 → ℝ ↦ MvPolynomial.eval (fun j ↦ (y j : ℂ)) P) x :=
        fun k ↦ by
        have hev : (fun y ↦ fderiv ℝ (radialHomogExt m q) y (Pi.single k 1)) =ᶠ[𝓝 x]
            fun y ↦ fderiv ℝ (fun u ↦ MvPolynomial.eval (fun j ↦ (u j : ℂ)) P) y
              (Pi.single k 1) := by
          filter_upwards [eventually_eventually_nhds.mpr (isOpen_ne.mem_nhds hx)] with y hy
          have hloc : radialHomogExt m q =ᶠ[𝓝 y]
              fun u ↦ MvPolynomial.eval (fun j ↦ (u j : ℂ)) P := by
            filter_upwards [hy] with u hu; exact hP_q u hu
          rw [hloc.fderiv_eq]
        rw [realSecondPartial_def, realSecondPartial_def, hev.fderiv_eq]
      simp_rw [hsec, ← realLaplacian_def, hPlap x]
    have h1 := (realLaplacian_radialHomogExt_eq_zero_iff (d := 3) (m := m) q hq_cd).mp h0
    intro σ
    have hσ := h1 σ
    rwa [show ((3 : ℕ) : ℂ) = 3 from by norm_num,
      show (m : ℂ) + 3 - 2 = (m : ℂ) + 1 by ring] at hσ
  refine ⟨⟨P, hP, hPeq, hPlap, hsph⟩, ?_⟩
  rcases sphericalLaplaceSphere_shadowSphereFun_degree m hF with ⟨h1, h2⟩
  exact ⟨h1, h2, image_complexSphereToOmega_range_realToComplexSphere⟩

end

end Papers.arxiv_2312_12931

end
