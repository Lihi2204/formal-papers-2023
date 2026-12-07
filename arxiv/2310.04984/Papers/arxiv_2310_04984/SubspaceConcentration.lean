module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Berk, Simone Brugiapaglia, Yaniv
   Plan, Matthew Scott, Xia Sheng, Ozgur Yilmaz, "Model-adapted Fourier sampling for generative
   compressed sensing", arXiv:2310.04984 (v2), https://arxiv.org/abs/2310.04984. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04984.RIPRecovery

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2310_04984.HermitianMatrixBernstein

/-!
# Subspace Restricted Isometry Concentration via Matrix Bernstein

Formalizes `supp.tex` Lemma 3, bounding the restricted-isometry deviation of
$\frac{1}{\sqrt{m}} S D F$ on a linear subspace $\mathcal{U} \subseteq \mathbb{R}^n$ when $S$ is
a random sampling matrix associated with $\boldsymbol{p} \in \Delta^{n-1}$ and $F \in
\mathbb{C}^{n \times n}$ is unitary.

## Main declarations

- `Papers.arxiv_2310_04984.subsampled_precond_subspace_rip_tail`: exponential tail bound on
  the failure probability of `HasRIPOn ((1 / √m) • S D F) U δ` for `δ > 0` with prefactor
  $2 \dim \mathcal{U}$.
- `Papers.arxiv_2310_04984.subsampled_precond_subspace_deviation`: Lemma 3, establishing
  that `HasRIPOn ((1 / √m) • S D F) U δ` holds with probability at least $1 - 2 \exp(-t^2)$
  for $\delta = \sqrt{6}\,\frac{\mu_{\mathcal{U}}(F, \boldsymbol{p})}{\sqrt{m}}
  \sqrt{\log(\dim \mathcal{U}) + t^2}$.

## Source correspondence

- `supp.tex`: Lemma 3 (`supp.tex:88-96`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_04984

open MeasureTheory ProbabilityTheory

private def outerProd {r : ℕ} (v : Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b ↦ v a * star (v b)

@[simp]
private lemma outerProd_apply {r : ℕ} (v : Fin r → ℂ) (a b : Fin r) :
    outerProd v a b = v a * star (v b) := rfl

private lemma outerProd_isHermitian {r : ℕ} (v : Fin r → ℂ) :
    (outerProd v).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, outerProd_apply, mul_comm]

private lemma outerProd_sq {r : ℕ} (v : Fin r → ℂ) :
    (outerProd v) ^ 2 = ((∑ a : Fin r, ‖v a‖ ^ 2 : ℝ) : ℂ) • outerProd v := by
  ext a b
  rw [sq, Matrix.mul_apply, Matrix.smul_apply, outerProd_apply, smul_eq_mul]
  simp_rw [outerProd_apply]
  have hsum : (∑ c : Fin r, (v a * star (v c)) * (v c * star (v b))) =
      (∑ c : Fin r, star (v c) * v c) * (v a * star (v b)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hsum]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma dotProduct_outerProd_mulVec {r : ℕ} (v u : Fin r → ℂ) :
    star u ⬝ᵥ (outerProd v).mulVec u =
      ((‖∑ a : Fin r, star (u a) * v a‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct]
  have h1 : (∑ a : Fin r, star u a * (outerProd v).mulVec u a) =
      (∑ a : Fin r, star (u a) * v a) * star (∑ b : Fin r, star (u b) * v b) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [star_mul, star_star, outerProd_apply]
    change star (u a) * (v a * star (v b) * u b) = (star (u a) * v a) * (star (v b) * u b)
    ring
  rw [h1, RCLike.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma quad_outerProd_sub_one_sq {r : ℕ} (v z : Fin r → ℂ) :
    (star z ⬝ᵥ ((outerProd v - 1) ^ 2).mulVec z).re =
      ((∑ a : Fin r, ‖v a‖ ^ 2) - 2) * ‖∑ a : Fin r, star (z a) * v a‖ ^ 2 +
        ∑ a : Fin r, ‖z a‖ ^ 2 := by
  have hmat : (outerProd v - 1) ^ 2 =
      (((∑ a : Fin r, ‖v a‖ ^ 2 : ℝ) - 2 : ℝ) : ℂ) • outerProd v + 1 := by
    calc (outerProd v - 1) ^ 2
      _ = outerProd v ^ 2 - outerProd v * 1 - 1 * outerProd v + 1 ^ 2 := by
          noncomm_ring
      _ = ((∑ a : Fin r, ‖v a‖ ^ 2 : ℝ) : ℂ) • outerProd v -
            (2 : ℂ) • outerProd v + 1 := by
          rw [outerProd_sq, mul_one, one_mul, one_pow, two_smul]
          abel_nf
      _ = (((∑ a : Fin r, ‖v a‖ ^ 2 : ℝ) - 2 : ℝ) : ℂ) • outerProd v + 1 := by
          push_cast
          rw [sub_smul]
  rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_outerProd_mulVec, smul_eq_mul]
  have hstar_self : (star z ⬝ᵥ z).re = ∑ a : Fin r, ‖z a‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hstar_self]

private lemma norm_outerProd_sub_one_le {r : ℕ} (v : Fin r → ℂ) {B : ℝ}
    (hB : ∑ a : Fin r, ‖v a‖ ^ 2 ≤ B) :
    ‖outerProd v - 1‖ ≤ B + 1 := by
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB
  have hH : (outerProd v - 1).IsHermitian :=
    (outerProd_isHermitian v).sub Matrix.isHermitian_one
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun z ↦ ?_
  have hmap : (Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) (outerProd v - 1)) z =
      WithLp.toLp 2 ((outerProd v - 1).mulVec z.ofLp) := rfl
  rw [hmap]
  have hsq :
      ‖(WithLp.toLp 2 ((outerProd v - 1).mulVec z.ofLp) : EuclideanSpace ℂ (Fin r))‖ ^ 2 ≤
        ((B + 1) * ‖z‖) ^ 2 := by
    have hnorm_sq_quad :
        ((‖(WithLp.toLp 2 ((outerProd v - 1).mulVec z.ofLp) : EuclideanSpace ℂ (Fin r))‖ ^ 2 :
          ℝ) : ℂ) = star z.ofLp ⬝ᵥ ((outerProd v - 1) ^ 2).mulVec z.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]
      conv_rhs => rw [sq]
      have hconj : star ((outerProd v - 1).mulVec z.ofLp) =
          star z.ofLp ᵥ* (outerProd v - 1) := by
        rw [Matrix.star_mulVec, hH.eq]
      have hvec : ((outerProd v - 1) * (outerProd v - 1)).mulVec z.ofLp =
          (outerProd v - 1).mulVec ((outerProd v - 1).mulVec z.ofLp) :=
        (Matrix.mulVec_mulVec z.ofLp (outerProd v - 1) (outerProd v - 1)).symm
      conv_rhs => rw [hvec, Matrix.dotProduct_mulVec, ← hconj, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hre := congrArg Complex.re hnorm_sq_quad
    simp only [Complex.ofReal_re, quad_outerProd_sub_one_sq] at hre
    rw [← EuclideanSpace.norm_sq_eq z] at hre
    have hcs : ‖∑ a : Fin r, star (z.ofLp a) * v a‖ ^ 2 ≤
        (∑ a : Fin r, ‖v a‖ ^ 2) * ‖z‖ ^ 2 := by
      have h1 := norm_sum_le (Finset.univ : Finset (Fin r)) fun a ↦ star (z.ofLp a) * v a
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin r))
        (fun a ↦ ‖z.ofLp a‖) (fun a ↦ ‖v a‖)
      have h3 : ∑ a : Fin r, ‖star (z.ofLp a) * v a‖ ≤
          Real.sqrt (∑ a : Fin r, ‖z.ofLp a‖ ^ 2) * Real.sqrt (∑ a : Fin r, ‖v a‖ ^ 2) := by
        simpa [norm_mul, norm_star] using h2
      have h4 : ‖∑ a : Fin r, star (z.ofLp a) * v a‖ ≤
          ‖z‖ * Real.sqrt (∑ a : Fin r, ‖v a‖ ^ 2) := by
        have hzn : Real.sqrt (∑ a : Fin r, ‖z.ofLp a‖ ^ 2) = ‖z‖ := by
          rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg z)]
        exact h1.trans (hzn ▸ h3)
      have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_comm] at h5
      exact h5
    set S_v : ℝ := ∑ a : Fin r, ‖v a‖ ^ 2
    set Q : ℝ := ‖∑ a : Fin r, star (z.ofLp a) * v a‖ ^ 2
    have hS0 : 0 ≤ S_v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hQ0 : 0 ≤ Q := sq_nonneg _
    have hterm_le : (S_v - 2) * Q ≤ B * (B * ‖z‖ ^ 2) := by
      rcases le_total S_v 2 with hle2 | hgt2
      · have hnonpos : (S_v - 2) * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hQ0
        have hrhs : 0 ≤ B * (B * ‖z‖ ^ 2) := by positivity
        linarith
      · have h1 : (S_v - 2) * Q ≤ B * Q :=
          mul_le_mul_of_nonneg_right (by linarith) hQ0
        have h2 : B * Q ≤ B * (B * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))) hB0
        linarith
    have hfinal : (S_v - 2) * Q + ‖z‖ ^ 2 ≤ ((B + 1) * ‖z‖) ^ 2 := by
      have hexp : ((B + 1) * ‖z‖) ^ 2 = B * (B * ‖z‖ ^ 2) + 2 * B * ‖z‖ ^ 2 + ‖z‖ ^ 2 := by ring
      have h2B : 0 ≤ 2 * B * ‖z‖ ^ 2 := by positivity
      linarith
    linarith
  nlinarith [norm_nonneg (WithLp.toLp 2 ((outerProd v - 1).mulVec z.ofLp)),
    mul_nonneg (by linarith : 0 ≤ B + 1) (norm_nonneg z)]

private lemma norm_sq_sum_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} {e : Fin r → E} (he : Orthonormal ℝ e) (c : Fin r → ℝ) :
    ‖∑ a : Fin r, c a • e a‖ ^ 2 = ∑ a : Fin r, c a ^ 2 := by
  rw [← @real_inner_self_eq_norm_sq E, sum_inner]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_smul_left, inner_sum, Finset.sum_eq_single a]
  · rw [real_inner_smul_right, (orthonormal_iff_ite.mp he) a a]
    simp [← sq]
  · intro b _ hba
    rw [real_inner_smul_right, (orthonormal_iff_ite.mp he) a b]
    simp [Ne.symm hba]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

private lemma sum_norm_sq_inner_orthonormal_le {n r : ℕ}
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (b : OrthonormalBasis (Fin r) ℝ U) (φ : EuclideanSpace ℂ (Fin n)) :
    ∑ a : Fin r, ‖inner ℂ φ (ofRealVec (b a).1)‖ ^ 2 ≤
      2 * (localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ) ^ 2 := by
  have he : Orthonormal ℝ (fun a : Fin r ↦ (b a).1) := by
    rw [orthonormal_iff_ite]
    intro a c
    exact orthonormal_iff_ite.mp b.orthonormal a c
  let α : Fin r → ℝ := fun a ↦ (inner ℂ φ (ofRealVec (b a).1)).re
  let β : Fin r → ℝ := fun a ↦ (inner ℂ φ (ofRealVec (b a).1)).im
  have hsplit : ∑ a : Fin r, ‖inner ℂ φ (ofRealVec (b a).1)‖ ^ 2 =
      (∑ a : Fin r, α a ^ 2) + (∑ a : Fin r, β a ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hα_bound : ∑ a : Fin r, α a ^ 2 ≤
      (localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ) ^ 2 := by
    let u : EuclideanSpace ℝ (Fin n) := ∑ a : Fin r, α a • (b a).1
    have hu_mem : u ∈ (U : Set (EuclideanSpace ℝ (Fin n))) :=
      U.sum_mem fun a _ ↦ U.smul_mem _ (b a).2
    have hu_exp : u ∈ piecewiseLinearExpansion (U : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [piecewiseLinearExpansion_submodule]
      exact hu_mem
    have hu_norm_sq : ‖u‖ ^ 2 = ∑ a : Fin r, α a ^ 2 := norm_sq_sum_orthonormal he α
    have hinner_re : (inner ℂ φ (ofRealVec u)).re = ∑ a : Fin r, α a ^ 2 := by
      have hvec : ofRealVec u = ∑ a : Fin r, (α a : ℂ) • ofRealVec (b a).1 := by
        ext j
        simp [u, Finset.sum_apply]
      rw [hvec, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, sq]
    have hle : ∑ a : Fin r, α a ^ 2 ≤
        localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ * ‖u‖ := by
      calc ∑ a : Fin r, α a ^ 2
        _ = (inner ℂ φ (ofRealVec u)).re := hinner_re.symm
        _ ≤ ‖inner ℂ φ (ofRealVec u)‖ := Complex.re_le_norm _
        _ ≤ localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ * ‖u‖ :=
            norm_inner_le_localCoherence_mul_norm φ hu_exp
    have hsq : (∑ a : Fin r, α a ^ 2) * (∑ a : Fin r, α a ^ 2) ≤
        localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ ^ 2 * (∑ a : Fin r, α a ^ 2) := by
      calc (∑ a : Fin r, α a ^ 2) * (∑ a : Fin r, α a ^ 2)
        _ ≤ (localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ * ‖u‖) *
              (localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ * ‖u‖) :=
            mul_self_le_mul_self (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle
        _ = localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ ^ 2 * ‖u‖ ^ 2 := by ring
        _ = localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ ^ 2 * (∑ a : Fin r, α a ^ 2) := by
            rw [hu_norm_sq]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ sq_nonneg (α a)) with
      h0 | hpos
    · rw [← h0]
      exact sq_nonneg _
    · exact le_of_mul_le_mul_right hsq hpos
  have hβ_bound : ∑ a : Fin r, β a ^ 2 ≤
      (localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ) ^ 2 := by
    let u : EuclideanSpace ℝ (Fin n) := ∑ a : Fin r, β a • (b a).1
    have hu_mem : u ∈ (U : Set (EuclideanSpace ℝ (Fin n))) :=
      U.sum_mem fun a _ ↦ U.smul_mem _ (b a).2
    have hu_exp : u ∈ piecewiseLinearExpansion (U : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [piecewiseLinearExpansion_submodule]
      exact hu_mem
    have hu_norm_sq : ‖u‖ ^ 2 = ∑ a : Fin r, β a ^ 2 := norm_sq_sum_orthonormal he β
    have hinner_im : (inner ℂ φ (ofRealVec u)).im = ∑ a : Fin r, β a ^ 2 := by
      have hvec : ofRealVec u = ∑ a : Fin r, (β a : ℂ) • ofRealVec (b a).1 := by
        ext j
        simp [u, Finset.sum_apply]
      rw [hvec, inner_sum, Complex.im_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_smul_right, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sq]
    have hle : ∑ a : Fin r, β a ^ 2 ≤
        localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ * ‖u‖ := by
      calc ∑ a : Fin r, β a ^ 2
        _ = (inner ℂ φ (ofRealVec u)).im := hinner_im.symm
        _ ≤ ‖inner ℂ φ (ofRealVec u)‖ := Complex.im_le_norm _
        _ ≤ localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ * ‖u‖ :=
            norm_inner_le_localCoherence_mul_norm φ hu_exp
    have hsq : (∑ a : Fin r, β a ^ 2) * (∑ a : Fin r, β a ^ 2) ≤
        localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ ^ 2 * (∑ a : Fin r, β a ^ 2) := by
      calc (∑ a : Fin r, β a ^ 2) * (∑ a : Fin r, β a ^ 2)
        _ ≤ (localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ * ‖u‖) *
              (localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ * ‖u‖) :=
            mul_self_le_mul_self (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle
        _ = localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ ^ 2 * ‖u‖ ^ 2 := by ring
        _ = localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) φ ^ 2 * (∑ a : Fin r, β a ^ 2) := by
            rw [hu_norm_sq]
    rcases eq_or_lt_of_le (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ sq_nonneg (β a)) with
      h0 | hpos
    · rw [← h0]
      exact sq_nonneg _
    · exact le_of_mul_le_mul_right hsq hpos
  linarith

private lemma abs_sub_one_ge_imp_abs_sq_sub_one_ge {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (h : δ ≤ |a - 1|) : max δ (δ ^ 2) ≤ |a ^ 2 - 1| := by
  have hdiff : a ^ 2 - 1 = (a - 1) * (a + 1) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + 1)]
  rcases le_or_gt 1 a with ha1 | ha1
  · have h1 : δ ≤ a - 1 := by rwa [abs_of_nonneg (by linarith : 0 ≤ a - 1)] at h
    have h2 : 2 + δ ≤ a + 1 := by linarith
    have hprod : δ * (2 + δ) ≤ (a - 1) * (a + 1) :=
      mul_le_mul h1 h2 (by positivity) (by linarith)
    refine max_le ?_ ?_
    · nlinarith
    · nlinarith
  · have h1 : δ ≤ 1 - a := by
      rw [abs_of_nonpos (by linarith : a - 1 ≤ 0), neg_sub] at h
      exact h
    have hδ1 : δ ≤ 1 := by linarith
    have habs : |a - 1| = 1 - a := by
      rw [abs_of_nonpos (by linarith : a - 1 ≤ 0), neg_sub]
    rw [habs]
    have hprod : δ * 1 ≤ (1 - a) * (a + 1) :=
      mul_le_mul h1 (by linarith) zero_le_one (by linarith)
    refine max_le ?_ ?_
    · linarith
    · nlinarith

private lemma sq_div_two_add_ge {δ : ℝ} (hδ : 0 < δ) :
    (1 / 3 : ℝ) * δ ^ 2 ≤ (max δ (δ ^ 2)) ^ 2 / (2 + max δ (δ ^ 2)) := by
  set y := max δ (δ ^ 2)
  have hy_pos : 0 < y := lt_of_lt_of_le hδ (le_max_left _ _)
  rw [le_div_iff₀ (by linarith)]
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · have hy : y = δ := max_eq_left (by nlinarith)
    rw [hy]
    nlinarith
  · have hy : y = δ ^ 2 := max_eq_right (by nlinarith)
    rw [hy]
    nlinarith [sq_nonneg δ, sq_nonneg (δ - 1)]

private lemma ae_row_eq_single_and_integral {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E]
    {n : ℕ} {row : Ω → (Fin n → ℝ)} (hrow_meas : AEMeasurable row P)
    {p : Fin n → ℝ} (hp : p ∈ probSimplex n)
    (hprob : ∀ j : Fin n, P.real {ω | row ω = Pi.single j (1 : ℝ)} = p j) :
    (∀ᵐ ω ∂P, ∃ j : Fin n, row ω = Pi.single j (1 : ℝ)) ∧
      ∀ (g : (Fin n → ℝ) → E), Measurable g →
        ∫ ω, g (row ω) ∂P = ∑ j : Fin n, p j • g (Pi.single j (1 : ℝ)) := by
  let row' : Ω → (Fin n → ℝ) := hrow_meas.mk row
  have hrow_ae : row =ᵐ[P] row' := hrow_meas.ae_eq_mk
  have hrow'_meas : Measurable row' := hrow_meas.measurable_mk
  let Eset : Fin n → Set Ω := fun j ↦ {ω | row' ω = Pi.single j (1 : ℝ)}
  have hE_meas : ∀ j, MeasurableSet (Eset j) := fun j ↦
    hrow'_meas (measurableSet_singleton _)
  have hE_disj : Pairwise (Function.onFun Disjoint Eset) := by
    intro j₁ j₂ hne
    change Disjoint (Eset j₁) (Eset j₂)
    rw [Set.disjoint_left]
    intro ω h1 h2
    have heq : (Pi.single j₁ (1 : ℝ) : Fin n → ℝ) = Pi.single j₂ (1 : ℝ) := h1.symm.trans h2
    have hval := congr_fun heq j₁
    simp [hne] at hval
  have hE_prob : ∀ j, P.real (Eset j) = p j := by
    intro j
    have hset_ae : ({ω | row ω = Pi.single j (1 : ℝ)} : Set Ω) =ᵐ[P] Eset j := by
      filter_upwards [hrow_ae] with ω hω
      simp [Eset, hω]
    rw [← measureReal_congr hset_ae, hprob j]
  have hE_meas_val : ∀ j, P (Eset j) = ENNReal.ofReal (p j) := by
    intro j
    rw [← hE_prob j, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P (Eset j))]
  have hunion_one : P (⋃ j : Fin n, Eset j) = 1 := by
    rw [measure_iUnion hE_disj hE_meas, tsum_fintype]
    simp_rw [hE_meas_val]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ ((mem_probSimplex_iff p).mp hp).1 j),
      ((mem_probSimplex_iff p).mp hp).2, ENNReal.ofReal_one]
  have hae_union : ∀ᵐ ω ∂P, ∃ j : Fin n, row ω = Pi.single j (1 : ℝ) := by
    have hcompl : P ((⋃ j : Fin n, Eset j)ᶜ) = 0 := by
      rw [measure_compl (MeasurableSet.iUnion hE_meas) (measure_ne_top P _),
        measure_univ, hunion_one, tsub_self]
    have hae_E : ∀ᵐ ω ∂P, ω ∈ ⋃ j : Fin n, Eset j :=
      ae_iff.mpr hcompl
    filter_upwards [hae_E, hrow_ae] with ω hωE hωeq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hωE
    exact ⟨j, hωeq.trans hj⟩
  refine ⟨hae_union, fun g _ ↦ ?_⟩
  have hg_ae : (fun ω ↦ g (row ω)) =ᵐ[P]
      fun ω ↦ ∑ j : Fin n, (Eset j).indicator (fun _ ↦ g (Pi.single j (1 : ℝ))) ω := by
    filter_upwards [hae_union, hrow_ae] with ω ⟨j₀, hj₀⟩ hωeq
    have hωE₀ : ω ∈ Eset j₀ := hωeq.symm.trans hj₀
    rw [hj₀, Finset.sum_eq_single j₀]
    · simp [Set.indicator_of_mem hωE₀]
    · intro j _ hjj₀
      have hnot : ω ∉ Eset j := fun hmem ↦
        Set.disjoint_left.mp (hE_disj hjj₀) hmem hωE₀
      simp [Set.indicator_of_notMem hnot]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  have hint_ind : ∀ j : Fin n,
      Integrable (fun ω ↦ (Eset j).indicator (fun _ ↦ g (Pi.single j (1 : ℝ))) ω) P := fun j ↦
    (integrableOn_const (hs := measure_ne_top P (Eset j))).integrable_indicator (hE_meas j)
  have hint_sum : ∀ s : Finset (Fin n),
      Integrable (fun ω ↦ ∑ j ∈ s, (Eset j).indicator (fun _ ↦ g (Pi.single j (1 : ℝ))) ω) P ∧
      ∫ ω, (∑ j ∈ s, (Eset j).indicator (fun _ ↦ g (Pi.single j (1 : ℝ))) ω) ∂P =
        ∑ j ∈ s, ∫ ω, (Eset j).indicator (fun _ ↦ g (Pi.single j (1 : ℝ))) ω ∂P := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint_ind a).add ih.1, by rw [integral_add (hint_ind a) ih.1, ih.2]⟩
  rw [integral_congr_ae hg_ae, (hint_sum Finset.univ).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_indicator_const _ (hE_meas j), hE_prob j]

/-- Almost surely, every realization of a sampling matrix `S` is a row-selection matrix
`rowSelectionMatrix f` for some index map `f : Fin m → Fin n`. -/
theorem ae_exists_rowSelectionMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ}
    (S : Ω → Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ)
    (hS_meas : AEMeasurable S P) (hS : IsSamplingMatrix P S p) :
    ∀ᵐ ω ∂P, ∃ f : Fin m → Fin n, S ω = rowSelectionMatrix f := by
  obtain ⟨hp_simplex, _, hS_prob⟩ := (isSamplingMatrix_def P S p).mp hS
  have hrow : ∀ i : Fin m, ∀ᵐ ω ∂P, ∃ j : Fin n, (S ω).row i = Pi.single j (1 : ℝ) := by
    intro i
    have hcont : Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.row i :=
      continuous_pi fun j ↦ continuous_apply_apply i j
    exact (ae_row_eq_single_and_integral (E := ℝ) (hcont.measurable.comp_aemeasurable hS_meas)
      hp_simplex (hS_prob i)).1
  filter_upwards [ae_all_iff.mpr hrow] with ω hω
  choose f hf using hω
  refine ⟨f, ?_⟩
  ext i j
  have hi := congr_fun (hf i) j
  simpa [Matrix.row_apply, rowSelectionMatrix_apply, Pi.single_apply, eq_comm] using hi

/-- **Subspace RIP tail bound**: for any unitary matrix $F \in \mathbb{C}^{n \times n}$, any
sampling matrix $S \in \mathbb{R}^{m \times n}$ ($m \ge 1$) with probability vector $\boldsymbol{p}
\in \Delta^{n-1}$, any linear subspace $\mathcal{U} \subseteq \mathbb{R}^n$ of dimension $r$ with
finite subsampled coherence $\mu = \mu_{\mathcal{U}}(F, \boldsymbol{p})$, and any $\delta > 0$,
$$\mathbb{P}\left\{\neg\,\mathrm{HasRIPOn}\!\left(\frac{1}{\sqrt{m}} S D F, \mathcal{U},
\delta\right)\right\} \le 2 r \exp\!\left(-\frac{m \delta^2}{6 \mu^2}\right).$$ -/
theorem subsampled_precond_subspace_rip_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} (hm : 1 ≤ m)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (S : Ω → Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ)
    (hS_meas : AEMeasurable S P) (hS : IsSamplingMatrix P S p)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hp_fin : subsampledCoherence (U : Set (EuclideanSpace ℝ (Fin n))) F p ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    let r := Module.finrank ℝ U
    let μ := subsampledCoherenceReal (U : Set (EuclideanSpace ℝ (Fin n))) F p
    P.real {ω | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
      (realMatToComplex (S ω) * realMatToComplex (precondDiag p) * F))
      (U : Set (EuclideanSpace ℝ (Fin n))) δ} ≤
      2 * (r : ℝ) * Real.exp (-(m : ℝ) * δ ^ 2 / (6 * μ ^ 2)) := by
  intro r μ
  obtain ⟨hp_simplex, hS_indep, hS_prob⟩ := (isSamplingMatrix_def P S p).mp hS
  have hp_nonneg : ∀ j, 0 ≤ p j := (mem_probSimplex_iff p).mp hp_simplex |>.1
  have hp_sum : ∑ j, p j = 1 := (mem_probSimplex_iff p).mp hp_simplex |>.2
  have hS_row_meas : ∀ i : Fin m, AEMeasurable (fun ω ↦ (S ω).row i) P := by
    intro i
    have hcont : Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.row i :=
      continuous_pi fun j ↦ continuous_apply_apply i j
    exact hcont.measurable.comp_aemeasurable hS_meas
  rcases eq_or_ne r 0 with hr0 | hr_ne0
  · have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hempty :
        {ω | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
          (realMatToComplex (S ω) * realMatToComplex (precondDiag p) * F))
          (U : Set (EuclideanSpace ℝ (Fin n))) δ} = ∅ := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, hasRIPOn_def]
      intro u hu hu1
      rw [hbot, Submodule.bot_coe, Set.mem_singleton_iff] at hu
      subst hu
      simp at hu1
    rw [hempty, measureReal_empty]
    positivity
  · have hne_bot : U ≠ ⊥ := fun h ↦ by
      have : r = 0 := by simp [r, h]
      exact hr_ne0 this
    have hne_vec : ∃ u ∈ (U : Set (EuclideanSpace ℝ (Fin n))), u ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hne_exp : ∃ u ∈ piecewiseLinearExpansion (U : Set (EuclideanSpace ℝ (Fin n))), u ≠ 0 := by
      obtain ⟨u, hu, hu0⟩ := hne_vec
      exact ⟨u, subset_piecewiseLinearExpansion (fun _ hx _ _ ↦ U.smul_mem _ hx) hu, hu0⟩
    have hμ_ge1_enn : 1 ≤ subsampledCoherence (U : Set (EuclideanSpace ℝ (Fin n))) F p :=
      one_le_subsampledCoherence hF hp_simplex hne_exp
    have hμ_ge1 : 1 ≤ μ := by
      have h1 := ENNReal.toReal_mono hp_fin hμ_ge1_enn
      rw [ENNReal.toReal_one, ← subsampledCoherenceReal_def] at h1
      exact h1
    have hμ_sq_ge1 : 1 ≤ μ ^ 2 := by nlinarith
    have hμ_pos : 0 < μ := by linarith
    let b : OrthonormalBasis (Fin r) ℝ U := stdOrthonormalBasis ℝ U
    let atom : Fin n → (Fin r → ℂ) := fun j a ↦
      (precondDiag p j j : ℂ) * inner ℂ (unitaryRow F j) (ofRealVec (b a).1)
    let rowToVec : (Fin n → ℝ) → (Fin r → ℂ) := fun row a ↦
      ∑ j : Fin n, (row j : ℂ) * atom j a
    let v : Fin m → Ω → (Fin r → ℂ) := fun i ω ↦ rowToVec ((S ω).row i)
    let X : Fin m → Ω → Matrix (Fin r) (Fin r) ℂ := fun i ω ↦ outerProd (v i ω) - 1
    have hrowToVec_cont : Continuous rowToVec := by
      refine continuous_pi fun a ↦ ?_
      change Continuous fun row : Fin n → ℝ ↦ ∑ j : Fin n, (row j : ℂ) * atom j a
      fun_prop
    have houter_cont : Continuous (fun w : Fin r → ℂ ↦ outerProd w - 1) := by
      refine continuous_pi fun a ↦ continuous_pi fun c ↦ ?_
      change Continuous fun w : Fin r → ℂ ↦ w a * star (w c) - (1 : Matrix (Fin r) (Fin r) ℂ) a c
      fun_prop
    have hX_ind : iIndepFun X P :=
      hS_indep.comp (fun _ row ↦ outerProd (rowToVec row) - 1) fun _ ↦
        (houter_cont.comp hrowToVec_cont).measurable
    have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦
      (houter_cont.comp hrowToVec_cont).measurable.comp_aemeasurable (hS_row_meas i)
    have hrow_single : ∀ j : Fin n, rowToVec (Pi.single j (1 : ℝ)) = atom j := by
      intro j
      ext a
      simp only [rowToVec]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    have hatom_norm_sq : ∀ j : Fin n, ∑ a : Fin r, ‖atom j a‖ ^ 2 ≤ 2 * μ ^ 2 := by
      intro j
      rcases le_or_gt (p j) 0 with hpj | hpj
      · have hzero : precondDiag p j j = 0 := precondDiag_apply_of_nonpos hpj
        simp only [atom, hzero, Complex.ofReal_zero, zero_mul, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
        positivity
      · have hdiag : precondDiag p j j = 1 / Real.sqrt (p j) := precondDiag_apply_of_pos hpj
        have hsqrt_pos : 0 < Real.sqrt (p j) := Real.sqrt_pos.mpr hpj
        have hsum_eq : ∑ a : Fin r, ‖atom j a‖ ^ 2 =
            (1 / p j) * ∑ a : Fin r, ‖inner ℂ (unitaryRow F j) (ofRealVec (b a).1)‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only [atom]
          rw [hdiag, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            mul_pow, one_div, inv_pow, Real.sq_sqrt hpj.le]
          simp only [one_div]
        rw [hsum_eq]
        have hcoh := div_sqrt_le_subsampledCoherenceReal hp_fin j
        have hcoh_sq : (coherenceVec (U : Set (EuclideanSpace ℝ (Fin n))) F j) ^ 2 ≤
            μ ^ 2 * p j := by
          have h1 : (coherenceVec (U : Set (EuclideanSpace ℝ (Fin n))) F j / Real.sqrt (p j)) ^ 2 ≤
              μ ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (coherenceVec_nonneg _ F j) hsqrt_pos.le) hcoh 2
          rw [div_pow, Real.sq_sqrt hpj.le] at h1
          exact (div_le_iff₀ hpj).mp h1
        calc (1 / p j) * ∑ a : Fin r, ‖inner ℂ (unitaryRow F j) (ofRealVec (b a).1)‖ ^ 2
          _ ≤ (1 / p j) * (2 * (coherenceVec (U : Set (EuclideanSpace ℝ (Fin n))) F j) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [coherenceVec_apply] using sum_norm_sq_inner_orthonormal_le U b (unitaryRow F j)
          _ ≤ (1 / p j) * (2 * (μ ^ 2 * p j)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoh_sq zero_le_two)
                (by positivity)
          _ = 2 * μ ^ 2 := by
              field_simp [hpj.ne']
    have hrow_law : ∀ i : Fin m,
        (∀ᵐ ω ∂P, ∃ j : Fin n, (S ω).row i = Pi.single j (1 : ℝ)) ∧
          ∀ (g : (Fin n → ℝ) → Matrix (Fin r) (Fin r) ℂ), Measurable g →
            ∫ ω, g ((S ω).row i) ∂P = ∑ j : Fin n, p j • g (Pi.single j (1 : ℝ)) := by
      intro i
      exact ae_row_eq_single_and_integral (hS_row_meas i) hp_simplex (hS_prob i)
    have hX_herm : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂P, (X i ω).IsHermitian :=
      fun i _ ↦ Filter.Eventually.of_forall fun ω ↦
        (outerProd_isHermitian (v i ω)).sub Matrix.isHermitian_one
    have hX_bdd : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ ω ∂P, ‖X i ω‖ ≤ 3 * μ ^ 2 := by
      intro i _
      filter_upwards [(hrow_law i).1] with ω ⟨j, hj⟩
      have hv_eq : v i ω = atom j := by
        dsimp only [v]
        rw [hj, hrow_single]
      have hnorm : ‖X i ω‖ ≤ 2 * μ ^ 2 + 1 := by
        dsimp only [X]
        rw [hv_eq]
        exact norm_outerProd_sub_one_le (atom j) (hatom_norm_sq j)
      linarith
    have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, X i ω ∂P = 0 := by
      intro i _
      rw [(hrow_law i).2 (fun row ↦ outerProd (rowToVec row) - 1)
        (houter_cont.comp hrowToVec_cont).measurable]
      simp_rw [hrow_single, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp_sum,
        one_smul]
      rw [sub_eq_zero]
      ext a c
      rw [Matrix.sum_apply]
      simp only [Matrix.smul_apply, outerProd_apply]
      have hterm : ∀ j : Fin n,
          p j • (atom j a * star (atom j c)) =
            inner ℂ (unitaryRow F j) (ofRealVec (b a).1) *
              star (inner ℂ (unitaryRow F j) (ofRealVec (b c).1)) := by
        intro j
        change (p j : ℂ) * (atom j a * star (atom j c)) = _
        rcases eq_or_lt_of_le (hp_nonneg j) with hp0 | hp_pos
        · have hcoh0 : coherenceVec (U : Set (EuclideanSpace ℝ (Fin n))) F j = 0 :=
            (subsampledCoherence_ne_top_iff (U : Set (EuclideanSpace ℝ (Fin n))) F
              hp_nonneg).mp hp_fin j hp0.symm
          have hinner0 : inner ℂ (unitaryRow F j) (ofRealVec (b a).1) = 0 := by
            have hb_exp :
                (b a).1 ∈ piecewiseLinearExpansion (U : Set (EuclideanSpace ℝ (Fin n))) := by
              rw [piecewiseLinearExpansion_submodule]
              exact (b a).2
            have hle := norm_inner_le_localCoherence_mul_norm (unitaryRow F j) hb_exp
            have hcoh0' :
                localCoherence (U : Set (EuclideanSpace ℝ (Fin n))) (unitaryRow F j) = 0 := by
              simpa [coherenceVec_apply] using hcoh0
            rw [hcoh0', zero_mul, norm_le_zero_iff] at hle
            exact hle
          simp [hp0.symm, hinner0]
        · have hdiag : precondDiag p j j = 1 / Real.sqrt (p j) :=
            precondDiag_apply_of_pos hp_pos
          have hscale :
              (p j : ℂ) * ((precondDiag p j j : ℂ) * star (precondDiag p j j : ℂ)) = 1 := by
            rw [hdiag, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              ← Complex.ofReal_mul, Complex.ofReal_eq_one]
            have hsq : Real.sqrt (p j) * Real.sqrt (p j) = p j := Real.mul_self_sqrt hp_pos.le
            calc p j * ((1 / Real.sqrt (p j)) * (1 / Real.sqrt (p j)))
              _ = p j / (Real.sqrt (p j) * Real.sqrt (p j)) := by ring
              _ = p j / p j := by rw [hsq]
              _ = 1 := div_self hp_pos.ne'
          calc (p j : ℂ) * (atom j a * star (atom j c))
            _ = ((p j : ℂ) * ((precondDiag p j j : ℂ) * star (precondDiag p j j : ℂ))) *
                  (inner ℂ (unitaryRow F j) (ofRealVec (b a).1) *
                    star (inner ℂ (unitaryRow F j) (ofRealVec (b c).1))) := by
                simp only [atom, star_mul]
                ring
            _ = inner ℂ (unitaryRow F j) (ofRealVec (b a).1) *
                  star (inner ℂ (unitaryRow F j) (ofRealVec (b c).1)) := by
                rw [hscale, one_mul]
      set rhs1 := (1 : Matrix (Fin r) (Fin r) ℂ) a c
      have hconj_real : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun x ↦ Complex.conj_ofReal x
      simp_rw [hterm, inner_unitaryRow_ofRealVec]
      simp only [star_sum, star_mul, hconj_real, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap :
          (∑ t : Fin n, ∑ j : Fin n, ∑ s : Fin n,
            (F j s * ((b a).1 s : ℂ)) * (((b c).1 t : ℂ) * star (F j t))) =
          ∑ s : Fin n, ∑ t : Fin n,
            ((b a).1 s : ℂ) * ((b c).1 t : ℂ) * (star F * F) t s := by
        calc (∑ t : Fin n, ∑ j : Fin n, ∑ s : Fin n,
              (F j s * ((b a).1 s : ℂ)) * (((b c).1 t : ℂ) * star (F j t)))
          _ = ∑ j : Fin n, ∑ t : Fin n, ∑ s : Fin n,
              (F j s * ((b a).1 s : ℂ)) * (((b c).1 t : ℂ) * star (F j t)) :=
              Finset.sum_comm
          _ = ∑ j : Fin n, ∑ s : Fin n, ∑ t : Fin n,
              (F j s * ((b a).1 s : ℂ)) * (((b c).1 t : ℂ) * star (F j t)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s : Fin n, ∑ j : Fin n, ∑ t : Fin n,
              (F j s * ((b a).1 s : ℂ)) * (((b c).1 t : ℂ) * star (F j t)) :=
              Finset.sum_comm
          _ = ∑ s : Fin n, ∑ t : Fin n, ∑ j : Fin n,
              (F j s * ((b a).1 s : ℂ)) * (((b c).1 t : ℂ) * star (F j t)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ s : Fin n, ∑ t : Fin n,
              ((b a).1 s : ℂ) * ((b c).1 t : ℂ) * (star F * F) t s := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Matrix.mul_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Matrix.star_apply, RCLike.star_def]
              ring
      rw [hswap, Matrix.mem_unitaryGroup_iff'.mp hF]
      have hdiag_sum :
          (∑ s : Fin n, ∑ t : Fin n,
            ((b a).1 s : ℂ) * ((b c).1 t : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) t s) =
          ((∑ s : Fin n, (b a).1 s * (b c).1 s : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · simp [mul_comm]
        · intro t _ hts
          rw [Matrix.one_apply_ne hts]
          ring
        · intro hmem
          exact absurd (Finset.mem_univ s) hmem
      rw [hdiag_sum]
      have hinner_real : ∑ s : Fin n, (b a).1 s * (b c).1 s = if a = c then (1 : ℝ) else 0 := by
        have h1 : inner ℝ (b a).1 (b c).1 = ∑ s : Fin n, (b a).1 s * (b c).1 s := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp [mul_comm]
        rw [← h1]
        change inner ℝ (b a) (b c) = _
        rw [orthonormal_iff_ite.mp b.orthonormal]
      rw [hinner_real]
      dsimp only [rhs1]
      by_cases hac : a = c
      · subst hac
        simp
      · simp [hac]
    let vVar : ℝ := 2 * (m : ℝ) * μ ^ 2
    have hV_sum_eq : ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (X i ω) ^ 2 ∂P =
        (m : ℂ) • ∑ j : Fin n, p j • (outerProd (atom j) - 1) ^ 2 := by
      have hsq_cont : Continuous (fun row : Fin n → ℝ ↦ (outerProd (rowToVec row) - 1) ^ 2) :=
        (houter_cont.comp hrowToVec_cont).pow 2
      have hsingle_i : ∀ i : Fin m, ∫ ω, (X i ω) ^ 2 ∂P =
          ∑ j : Fin n, p j • (outerProd (atom j) - 1) ^ 2 := by
        intro i
        change ∫ ω, (fun row : Fin n → ℝ ↦ (outerProd (rowToVec row) - 1) ^ 2) ((S ω).row i) ∂P = _
        rw [(hrow_law i).2 _ hsq_cont.measurable]
        simp_rw [hrow_single]
      ext a c
      simp [Matrix.sum_apply, Matrix.smul_apply, hsingle_i, smul_eq_mul]
    have hV_herm : ((vVar : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (X i ω) ^ 2 ∂P).IsHermitian := by
      rw [hV_sum_eq]
      refine (Matrix.isHermitian_one.smul (Complex.conj_ofReal vVar)).sub ?_
      have hsum_herm : (∑ j : Fin n, p j • (outerProd (atom j) - 1) ^ 2).IsHermitian := by
        ext a c
        simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
          RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, star_sum, star_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj1 : (outerProd (atom j) - 1).IsHermitian :=
          (outerProd_isHermitian (atom j)).sub Matrix.isHermitian_one
        have hjH : ((outerProd (atom j) - 1) ^ 2).IsHermitian := by
          rw [Matrix.IsHermitian, sq, Matrix.conjTranspose_mul, hj1]
        have hEntry :
            star (((outerProd (atom j) - 1) ^ 2 : Matrix (Fin r) (Fin r) ℂ) c a) =
              ((outerProd (atom j) - 1) ^ 2 : Matrix (Fin r) (Fin r) ℂ) a c :=
          congr_fun (congr_fun hjH a) c
        have hp_conj : star (algebraMap ℝ ℂ (p j)) = algebraMap ℝ ℂ (p j) :=
          Complex.conj_ofReal (p j)
        rw [hEntry, hp_conj, mul_comm]
      exact hsum_herm.smul (Complex.conj_ofReal (m : ℝ))
    have hV_quad : ∀ z : Fin r → ℂ,
        0 ≤ (star z ⬝ᵥ (((vVar : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
          ∑ i ∈ (Finset.univ : Finset (Fin m)), ∫ ω, (X i ω) ^ 2 ∂P).mulVec z)).re := by
      intro z
      rw [hV_sum_eq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg]
      have hre_alg : ∀ x : ℝ, (algebraMap ℝ ℂ x).re = x := fun _ ↦ rfl
      have him_alg : ∀ x : ℝ, (algebraMap ℝ ℂ x).im = 0 := fun _ ↦ rfl
      have hlhs_re : (star z ⬝ᵥ ((vVar : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).mulVec z).re =
          vVar * ∑ a : Fin r, ‖z a‖ ^ 2 := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 1
        rw [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      have hrhs_re :
          (star z ⬝ᵥ ((m : ℂ) • ∑ j : Fin n, p j • (outerProd (atom j) - 1) ^ 2).mulVec z).re =
            (m : ℝ) * ∑ j : Fin n, p j *
              (((∑ a : Fin r, ‖atom j a‖ ^ 2) - 2) *
                ‖∑ a : Fin r, star (z a) * atom j a‖ ^ 2 + ∑ a : Fin r, ‖z a‖ ^ 2) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        congr 1
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, Complex.mul_re, quad_outerProd_sub_one_sq]
        simp only [hre_alg, him_alg, zero_mul, sub_zero]
      have hsum_Q : ∑ j : Fin n, p j * ‖∑ a : Fin r, star (z a) * atom j a‖ ^ 2 =
          ∑ a : Fin r, ‖z a‖ ^ 2 := by
        have h1_id : ∑ j : Fin n, p j • outerProd (atom j) =
            (1 : Matrix (Fin r) (Fin r) ℂ) := by
          have hmean0 := hX_mean ⟨0, hm⟩ (Finset.mem_univ _)
          rw [(hrow_law ⟨0, hm⟩).2 (fun row ↦ outerProd (rowToVec row) - 1)
            (houter_cont.comp hrowToVec_cont).measurable] at hmean0
          simp_rw [hrow_single, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            hp_sum, one_smul] at hmean0
          exact sub_eq_zero.mp hmean0
        have hquad1 := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ (star z ⬝ᵥ M.mulVec z).re) h1_id
        rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.one_mulVec] at hquad1
        have hlhs1 : (∑ j : Fin n, (star z ⬝ᵥ (p j • outerProd (atom j)).mulVec z).re) =
            ∑ j : Fin n, p j * ‖∑ a : Fin r, star (z a) * atom j a‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mulVec, dotProduct_smul,
            smul_eq_mul, Complex.mul_re, dotProduct_outerProd_mulVec]
          simp only [hre_alg, him_alg, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hrhs1 : (star z ⬝ᵥ z).re = ∑ a : Fin r, ‖z a‖ ^ 2 := by
          rw [dotProduct, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_re]
        linarith
      have hinner_bound :
          ∑ j : Fin n, p j *
            (((∑ a : Fin r, ‖atom j a‖ ^ 2) - 2) *
              ‖∑ a : Fin r, star (z a) * atom j a‖ ^ 2 + ∑ a : Fin r, ‖z a‖ ^ 2) ≤
          2 * μ ^ 2 * ∑ a : Fin r, ‖z a‖ ^ 2 := by
        calc ∑ j : Fin n, p j *
              (((∑ a : Fin r, ‖atom j a‖ ^ 2) - 2) *
                ‖∑ a : Fin r, star (z a) * atom j a‖ ^ 2 + ∑ a : Fin r, ‖z a‖ ^ 2)
          _ ≤ ∑ j : Fin n, p j *
                ((2 * μ ^ 2 - 2) * ‖∑ a : Fin r, star (z a) * atom j a‖ ^ 2 +
                  ∑ a : Fin r, ‖z a‖ ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (hp_nonneg j)
              have hS_le := hatom_norm_sq j
              nlinarith [sq_nonneg ‖∑ a : Fin r, star (z a) * atom j a‖]
          _ = (2 * μ ^ 2 - 2) *
                (∑ j : Fin n, p j * ‖∑ a : Fin r, star (z a) * atom j a‖ ^ 2) +
                (∑ j : Fin n, p j) * (∑ a : Fin r, ‖z a‖ ^ 2) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (2 * μ ^ 2 - 1) * ∑ a : Fin r, ‖z a‖ ^ 2 := by
              rw [hsum_Q, hp_sum, one_mul]
              ring
          _ ≤ 2 * μ ^ 2 * ∑ a : Fin r, ‖z a‖ ^ 2 := by
              nlinarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ sq_nonneg ‖z a‖]
      rw [hlhs_re, hrhs_re]
      dsimp only [vVar]
      have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    let sThr : ℝ := (m : ℝ) * max δ (δ ^ 2)
    have hsThr_pos : 0 < sThr := mul_pos hm_pos (lt_of_lt_of_le hδ (le_max_left _ _))
    have hsubset :
        {ω | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
          (realMatToComplex (S ω) * realMatToComplex (precondDiag p) * F))
          (U : Set (EuclideanSpace ℝ (Fin n))) δ} ⊆
        {ω | sThr ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin m)), X i ω‖} := by
      intro ω hnot
      rw [Set.mem_ofPred_eq, hasRIPOn_def, not_forall] at hnot
      rw [Set.mem_ofPred_eq]
      obtain ⟨x, hx⟩ := hnot
      rw [not_forall] at hx
      obtain ⟨hxU, hx⟩ := hx
      rw [not_forall] at hx
      obtain ⟨hx1, hnot_le⟩ := hx
      have hgt := lt_of_not_ge hnot_le
      let u : EuclideanSpace ℂ (Fin r) :=
        WithLp.toLp 2 (fun a ↦ (inner ℝ (b a).1 x : ℂ))
      have hu_norm : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hx_exp : x = ∑ a : Fin r, inner ℝ (b a).1 x • (b a).1 := by
            have h1 := b.sum_repr ⟨x, hxU⟩
            simpa [b.repr_apply_apply] using congrArg Subtype.val h1.symm
          have he : Orthonormal ℝ (fun a : Fin r ↦ (b a).1) := by
            rw [orthonormal_iff_ite]
            intro a c
            exact orthonormal_iff_ite.mp b.orthonormal a c
          have hparseval : ‖x‖ ^ 2 = ∑ a : Fin r, (inner ℝ (b a).1 x) ^ 2 := by
            conv_lhs => rw [hx_exp]
            exact norm_sq_sum_orthonormal he (fun a ↦ inner ℝ (b a).1 x)
          rw [hx1, one_pow] at hparseval
          rw [hparseval]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [u]
        nlinarith [norm_nonneg u]
      let A : Matrix (Fin m) (Fin n) ℂ :=
        ((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
          (realMatToComplex (S ω) * realMatToComplex (precondDiag p) * F)
      have hcoord : ∀ i : Fin m,
          complexMulVec A (ofRealVec x) i =
            ((Real.sqrt (m : ℝ))⁻¹ : ℂ) * ∑ a : Fin r, v i ω a * u.ofLp a := by
        intro i
        dsimp only [A]
        rw [smul_complexMulVec, PiLp.smul_apply, smul_eq_mul]
        congr 1
        rw [complexMulVec_mul, complexMulVec_mul]
        have hx_exp : x = ∑ a : Fin r, inner ℝ (b a).1 x • (b a).1 := by
          have h1 := b.sum_repr ⟨x, hxU⟩
          simpa [b.repr_apply_apply] using congrArg Subtype.val h1.symm
        have hFx : ∀ j : Fin n,
            complexMulVec F (ofRealVec x) j =
              ∑ a : Fin r, (u.ofLp a) * inner ℂ (unitaryRow F j) (ofRealVec (b a).1) := by
          intro j
          rw [complexMulVec_ofRealVec_apply]
          have hvec : ofRealVec x = ∑ a : Fin r, (u.ofLp a) • ofRealVec (b a).1 := by
            conv_lhs => rw [hx_exp]
            ext k
            simp [u, Finset.sum_apply]
          rw [hvec, inner_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_smul_right]
        rw [complexMulVec_apply]
        have hS_entry : ∀ a c, realMatToComplex (S ω) a c = ((S ω) a c : ℂ) := fun a c ↦
          realMatToComplex_apply (S ω) a c
        have hD_entry : ∀ a c, realMatToComplex (precondDiag p) a c = (precondDiag p a c : ℂ) :=
          fun a c ↦ realMatToComplex_apply (precondDiag p) a c
        have hinner_sum : ∀ j : Fin n,
            complexMulVec (realMatToComplex (precondDiag p)) (complexMulVec F (ofRealVec x)) j =
              (precondDiag p j j : ℂ) * complexMulVec F (ofRealVec x) j := by
          intro j
          rw [complexMulVec_apply, Finset.sum_eq_single j]
          · rw [hD_entry]
          · intro k _ hkj
            rw [hD_entry, precondDiag_def]
            simp [Matrix.diagonal_apply_ne _ hkj.symm]
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem
        calc ∑ j : Fin n, realMatToComplex (S ω) i j *
              complexMulVec (realMatToComplex (precondDiag p)) (complexMulVec F (ofRealVec x)) j
          _ = ∑ j : Fin n, ((S ω) i j : ℂ) *
                ((precondDiag p j j : ℂ) *
                  ∑ a : Fin r, u.ofLp a * inner ℂ (unitaryRow F j) (ofRealVec (b a).1)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hS_entry, hinner_sum j, hFx j]
          _ = ∑ j : Fin n, ∑ a : Fin r,
                (((S ω) i j : ℂ) * atom j a) * u.ofLp a := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              dsimp only [atom]
              ring
          _ = ∑ a : Fin r, v i ω a * u.ofLp a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              dsimp only [v, rowToVec]
              rw [Finset.sum_mul]
              rfl
      have hquad_id :
          ((‖complexMulVec A (ofRealVec x)‖ ^ 2 - 1 : ℝ) : ℂ) =
            ((m : ℝ)⁻¹ : ℂ) *
              (star u.ofLp ⬝ᵥ (∑ i ∈ (Finset.univ : Finset (Fin m)), X i ω).mulVec u.ofLp) := by
        rw [EuclideanSpace.norm_sq_eq]
        push_cast
        have hterm_i : ∀ i : Fin m,
            (‖complexMulVec A (ofRealVec x) i‖ : ℂ) ^ 2 =
              ((m : ℝ)⁻¹ : ℂ) * (star u.ofLp ⬝ᵥ (outerProd (v i ω)).mulVec u.ofLp) := by
          intro i
          rw [hcoord i, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.ofReal_mul, mul_pow,
            Complex.ofReal_inv, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hm_pos.le]
          push_cast
          rw [dotProduct_outerProd_mulVec]
          push_cast
          have hcomm : (∑ a : Fin r, v i ω a * u.ofLp a) =
              ∑ a : Fin r, star (u.ofLp a) * v i ω a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp [u, mul_comm]
          rw [hcomm]
        simp_rw [hterm_i, ← Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum]
        have hu_self : star u.ofLp ⬝ᵥ u.ofLp = (1 : ℂ) := by
          have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hu_norm]; norm_num
          rw [← h1, EuclideanSpace.norm_sq_eq]
          push_cast
          rw [dotProduct]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hsum_X :
            (∑ i : Fin m, star u.ofLp ⬝ᵥ (X i ω).mulVec u.ofLp) =
              (∑ i : Fin m, star u.ofLp ⬝ᵥ (outerProd (v i ω)).mulVec u.ofLp) - (m : ℂ) := by
          have hxi : ∀ i : Fin m,
              star u.ofLp ⬝ᵥ (X i ω).mulVec u.ofLp =
                star u.ofLp ⬝ᵥ (outerProd (v i ω)).mulVec u.ofLp - 1 := by
            intro i
            dsimp only [X]
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hu_self]
          simp_rw [hxi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [hsum_X, mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
        push_cast
        rfl
      have hquad_bound :
          |‖complexMulVec A (ofRealVec x)‖ ^ 2 - 1| ≤
            (m : ℝ)⁻¹ * ‖∑ i ∈ (Finset.univ : Finset (Fin m)), X i ω‖ := by
        have hnorm_eq := congrArg norm hquad_id
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hm_pos.le] at hnorm_eq
        rw [hnorm_eq]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm_pos.le)
        set Msum := ∑ i ∈ (Finset.univ : Finset (Fin m)), X i ω
        have hcs : ‖star u.ofLp ⬝ᵥ Msum.mulVec u.ofLp‖ ≤
            ‖u‖ * ‖(WithLp.toLp 2 (Msum.mulVec u.ofLp) : EuclideanSpace ℂ (Fin r))‖ := by
          have h1 := norm_sum_le (Finset.univ : Finset (Fin r)) fun a ↦
            star (u.ofLp a) * Msum.mulVec u.ofLp a
          have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin r))
            (fun a ↦ ‖u.ofLp a‖) (fun a ↦ ‖Msum.mulVec u.ofLp a‖)
          have h3 : ∑ a : Fin r, ‖star (u.ofLp a) * Msum.mulVec u.ofLp a‖ ≤
              Real.sqrt (∑ a : Fin r, ‖u.ofLp a‖ ^ 2) *
                Real.sqrt (∑ a : Fin r, ‖Msum.mulVec u.ofLp a‖ ^ 2) := by
            simpa [norm_mul, norm_star] using h2
          have hu1 : Real.sqrt (∑ a : Fin r, ‖u.ofLp a‖ ^ 2) = ‖u‖ := by
            rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg u)]
          have hw1 : Real.sqrt (∑ a : Fin r, ‖Msum.mulVec u.ofLp a‖ ^ 2) =
              ‖(WithLp.toLp 2 (Msum.mulVec u.ofLp) : EuclideanSpace ℂ (Fin r))‖ := by
            rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (Msum.mulVec u.ofLp) :
              EuclideanSpace ℂ (Fin r)))]
            congr 1
            rw [EuclideanSpace.norm_sq_eq]
          exact h1.trans (hu1 ▸ hw1 ▸ h3)
        have hop := Matrix.l2_opNorm_mulVec Msum u
        have hop' : ‖(WithLp.toLp 2 (Msum.mulVec u.ofLp) : EuclideanSpace ℂ (Fin r))‖ ≤
            ‖Msum‖ * ‖u‖ := by
          simpa using hop
        calc ‖star u.ofLp ⬝ᵥ Msum.mulVec u.ofLp‖
          _ ≤ ‖u‖ * ‖(WithLp.toLp 2 (Msum.mulVec u.ofLp) : EuclideanSpace ℂ (Fin r))‖ := hcs
          _ ≤ ‖u‖ * (‖Msum‖ * ‖u‖) := mul_le_mul_of_nonneg_left hop' (norm_nonneg u)
          _ = ‖Msum‖ := by rw [hu_norm]; ring
      have hsq_ge : max δ (δ ^ 2) ≤ |‖complexMulVec A (ofRealVec x)‖ ^ 2 - 1| :=
        abs_sub_one_ge_imp_abs_sq_sub_one_ge (norm_nonneg _) hδ hgt.le
      have hle_inv : max δ (δ ^ 2) ≤
          (m : ℝ)⁻¹ * ‖∑ i ∈ (Finset.univ : Finset (Fin m)), X i ω‖ :=
        hsq_ge.trans hquad_bound
      dsimp only [sThr]
      exact (le_inv_mul_iff₀ hm_pos).mp hle_inv
    have hmb := hermitian_matrix_bernstein_norm_of_pos hX_ind hX_meas
      (by positivity : 0 ≤ 3 * μ ^ 2) hX_herm hX_mean hX_bdd (by positivity : 0 ≤ vVar)
      hV_herm hV_quad hsThr_pos
    have hexp_simpl :
        Real.exp (-(sThr ^ 2 / 2) / (vVar + 3 * μ ^ 2 * sThr / 3)) ≤
          Real.exp (-(m : ℝ) * δ ^ 2 / (6 * μ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      set y := max δ (δ ^ 2)
      have hy_pos : 0 < y := lt_of_lt_of_le hδ (le_max_left _ _)
      have hident :
          -(sThr ^ 2 / 2) / (vVar + 3 * μ ^ 2 * sThr / 3) =
            -((m : ℝ) * (y ^ 2 / (2 + y)) / (2 * μ ^ 2)) := by
        dsimp only [sThr, vVar]
        field_simp [hm_pos.ne', hμ_pos.ne', (show (2 + y) ≠ 0 by linarith)]
        ring
      rw [hident]
      have hquad_y := sq_div_two_add_ge hδ
      have hbound :
          (m : ℝ) * ((1 / 3 : ℝ) * δ ^ 2) / (2 * μ ^ 2) ≤
            (m : ℝ) * (y ^ 2 / (2 + y)) / (2 * μ ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hquad_y hm_pos.le
      have hrhs_eq :
          -(m : ℝ) * δ ^ 2 / (6 * μ ^ 2) =
            -((m : ℝ) * ((1 / 3 : ℝ) * δ ^ 2) / (2 * μ ^ 2)) := by ring
      rw [hrhs_eq]
      linarith
    calc P.real {ω | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
          (realMatToComplex (S ω) * realMatToComplex (precondDiag p) * F))
          (U : Set (EuclideanSpace ℝ (Fin n))) δ}
      _ ≤ P.real {ω | sThr ≤ ‖∑ i ∈ (Finset.univ : Finset (Fin m)), X i ω‖} :=
          measureReal_mono hsubset
      _ ≤ 2 * (r : ℝ) * Real.exp (-(sThr ^ 2 / 2) / (vVar + 3 * μ ^ 2 * sThr / 3)) := hmb
      _ ≤ 2 * (r : ℝ) * Real.exp (-(m : ℝ) * δ ^ 2 / (6 * μ ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp_simpl (by positivity)

/-- **Lemma 3** (`deviation_of_unevenly_subsampled_basis_measurements_with_replacement` +
`_on_incoherent_subspace_from_matrix_bernstein`): for any $t > 0$, setting
$\delta = \sqrt{6}\,\frac{\mu_{\mathcal{U}}(F, \boldsymbol{p})}{\sqrt{m}}
\sqrt{\log(\dim \mathcal{U}) + t^2}$, the operator $\frac{1}{\sqrt{m}} S D F$ satisfies
`HasRIPOn` on $\mathcal{U}$ with constant $\delta$ with probability at least $1 - 2 \exp(-t^2)$. -/
theorem subsampled_precond_subspace_deviation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} (hm : 1 ≤ m)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (S : Ω → Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ)
    (hS_meas : AEMeasurable S P) (hS : IsSamplingMatrix P S p)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hp_fin : subsampledCoherence (U : Set (EuclideanSpace ℝ (Fin n))) F p ≠ ⊤)
    {t : ℝ} (ht : 0 < t) :
    let r := Module.finrank ℝ U
    let μ := subsampledCoherenceReal (U : Set (EuclideanSpace ℝ (Fin n))) F p
    let δ := Real.sqrt (6 * μ ^ 2 * (Real.log (r : ℝ) + t ^ 2) / (m : ℝ))
    P.real {ω | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
      (realMatToComplex (S ω) * realMatToComplex (precondDiag p) * F))
      (U : Set (EuclideanSpace ℝ (Fin n))) δ} ≤
      2 * Real.exp (-t ^ 2) := by
  intro r μ δ
  obtain ⟨hp_simplex, _, _⟩ := (isSamplingMatrix_def P S p).mp hS
  rcases eq_or_ne r 0 with hr0 | hr_ne0
  · have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hr0
    have hempty :
        {ω | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
          (realMatToComplex (S ω) * realMatToComplex (precondDiag p) * F))
          (U : Set (EuclideanSpace ℝ (Fin n))) δ} = ∅ := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, hasRIPOn_def]
      intro u hu hu1
      rw [hbot, Submodule.bot_coe, Set.mem_singleton_iff] at hu
      subst hu
      simp at hu1
    rw [hempty, measureReal_empty]
    positivity
  · have hne_bot : U ≠ ⊥ := fun h ↦ by
      have : r = 0 := by simp [r, h]
      exact hr_ne0 this
    have hne_vec : ∃ u ∈ (U : Set (EuclideanSpace ℝ (Fin n))), u ≠ 0 :=
      Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hne_exp : ∃ u ∈ piecewiseLinearExpansion (U : Set (EuclideanSpace ℝ (Fin n))), u ≠ 0 := by
      obtain ⟨u, hu, hu0⟩ := hne_vec
      exact ⟨u, subset_piecewiseLinearExpansion (fun _ hx _ _ ↦ U.smul_mem _ hx) hu, hu0⟩
    have hμ_ge1_enn : 1 ≤ subsampledCoherence (U : Set (EuclideanSpace ℝ (Fin n))) F p :=
      one_le_subsampledCoherence hF hp_simplex hne_exp
    have hμ_ge1 : 1 ≤ μ := by
      have h1 := ENNReal.toReal_mono hp_fin hμ_ge1_enn
      rw [ENNReal.toReal_one, ← subsampledCoherenceReal_def] at h1
      exact h1
    have hμ_pos : 0 < μ := by linarith
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne0
    have hr_ge1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr_pos
    have hlog_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr_ge1
    have harg_pos : 0 < Real.log (r : ℝ) + t ^ 2 := by positivity
    have hδ_sq : δ ^ 2 = 6 * μ ^ 2 * (Real.log (r : ℝ) + t ^ 2) / (m : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have htail := subsampled_precond_subspace_rip_tail hm F hF S p hS_meas hS U hp_fin hδ_pos
    have hexp_eq :
        2 * (r : ℝ) * Real.exp (-(m : ℝ) * δ ^ 2 / (6 * μ ^ 2)) =
          2 * Real.exp (-t ^ 2) := by
      have harg : -(m : ℝ) * δ ^ 2 / (6 * μ ^ 2) = -Real.log (r : ℝ) + (-t ^ 2) := by
        rw [hδ_sq]
        field_simp [hm_pos.ne', hμ_pos.ne']
        ring
      rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith)]
      field_simp [(show (r : ℝ) ≠ 0 by linarith)]
    exact htail.trans_eq hexp_eq

end Papers.arxiv_2310_04984
