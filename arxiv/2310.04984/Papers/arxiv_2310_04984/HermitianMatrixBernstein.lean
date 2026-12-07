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

public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Complex Hermitian Matrix Bernstein Inequality

Formalizes the two-sided $\ell^2$ operator-norm Matrix Bernstein tail bound for independent
centered bounded Hermitian $r \times r$ complex random matrices (`supp.tex` Lemma 5), derived
via real blockification (`Matrix.realify`) from the real symmetric Matrix Bernstein inequality.

## Main declarations

- `Papers.arxiv_2310_04984.l2_opNorm_realify_eq`: equality of $\ell^2$ operator norms
  $\|A_{\mathbb{R}}\| = \|A\|$ for $A \in \mathbb{C}^{r \times r}$.
- `Papers.arxiv_2310_04984.hermitian_matrix_bernstein_norm`: two-sided operator norm tail
  bound $\mathbb{P}\{\|\sum_{i \in s} X_i\| \ge t\} \le 2 r \exp(-(t^2 / 2) / (v + M t / 3))$ for
  $r \ge 1$ and $t \ge 0$.
- `Papers.arxiv_2310_04984.hermitian_matrix_bernstein_norm_of_pos`: empty-dimension-safe
  variant for all $r \in \mathbb{N}$ and $t > 0$.

## Source correspondence

- `supp.tex`: Lemma 5 (`supp.tex:189-194`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2310_04984

open MeasureTheory ProbabilityTheory

private noncomputable def realifyEuclidean {r : ℕ} (z : EuclideanSpace ℂ (Fin r)) :
    EuclideanSpace ℝ (Fin r ⊕ Fin r) :=
  WithLp.toLp 2 (Sum.elim (fun a ↦ (z a).re) (fun a ↦ (z a).im))

private noncomputable def unRealifyEuclidean {r : ℕ} (w : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 (fun a ↦ (w (Sum.inl a) : ℂ) + (w (Sum.inr a) : ℂ) * Complex.I)

private lemma realifyEuclidean_unRealifyEuclidean {r : ℕ}
    (w : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    realifyEuclidean (unRealifyEuclidean w) = w := by
  apply WithLp.ofLp_injective 2
  ext x
  cases x with
  | inl a => simp [realifyEuclidean, unRealifyEuclidean]
  | inr a => simp [realifyEuclidean, unRealifyEuclidean]

private lemma norm_realifyEuclidean {r : ℕ} (z : EuclideanSpace ℂ (Fin r)) :
    ‖realifyEuclidean z‖ = ‖z‖ := by
  have hsq : ‖realifyEuclidean z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [realifyEuclidean, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  nlinarith [norm_nonneg (realifyEuclidean z), norm_nonneg z]

private lemma realify_mulVec_realifyEuclidean {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (z : EuclideanSpace ℂ (Fin r)) :
    WithLp.toLp 2 (A.realify.mulVec (realifyEuclidean z).ofLp) =
      realifyEuclidean (WithLp.toLp 2 (A.mulVec z.ofLp)) := by
  apply WithLp.ofLp_injective 2
  ext x
  cases x with
  | inl a =>
      simp only [realifyEuclidean, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
        RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_sum, Complex.mul_re]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
  | inr a =>
      simp only [realifyEuclidean, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
        RCLike.re_to_complex, RCLike.im_to_complex, Complex.im_sum, Complex.mul_im]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring

/-- Realification preserves the $\ell^2$ operator norm: $\|A_{\mathbb{R}}\| = \|A\|$. -/
theorem l2_opNorm_realify_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    ‖A.realify‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
    let z : EuclideanSpace ℂ (Fin r) := unRealifyEuclidean w
    have hw : realifyEuclidean z = w := realifyEuclidean_unRealifyEuclidean w
    calc ‖(Matrix.toEuclideanCLM (n := Fin r ⊕ Fin r) (𝕜 := ℝ) A.realify) w‖
      _ = ‖WithLp.toLp 2 (A.realify.mulVec w.ofLp)‖ := rfl
      _ = ‖WithLp.toLp 2 (A.realify.mulVec (realifyEuclidean z).ofLp)‖ := by rw [hw]
      _ = ‖realifyEuclidean (WithLp.toLp 2 (A.mulVec z.ofLp))‖ := by
          rw [realify_mulVec_realifyEuclidean]
      _ = ‖(WithLp.toLp 2 (A.mulVec z.ofLp) : EuclideanSpace ℂ (Fin r))‖ :=
          norm_realifyEuclidean _
      _ ≤ ‖A‖ * ‖z‖ := by
          simpa using Matrix.l2_opNorm_mulVec A z
      _ = ‖A‖ * ‖w‖ := by
          rw [← hw, norm_realifyEuclidean]
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A.realify) fun z ↦ ?_
    calc ‖(Matrix.toEuclideanCLM (n := Fin r) (𝕜 := ℂ) A) z‖
      _ = ‖(WithLp.toLp 2 (A.mulVec z.ofLp) : EuclideanSpace ℂ (Fin r))‖ := rfl
      _ = ‖realifyEuclidean (WithLp.toLp 2 (A.mulVec z.ofLp))‖ :=
          (norm_realifyEuclidean _).symm
      _ = ‖WithLp.toLp 2 (A.realify.mulVec (realifyEuclidean z).ofLp)‖ := by
          rw [realify_mulVec_realifyEuclidean]
      _ ≤ ‖A.realify‖ * ‖realifyEuclidean z‖ := by
          simpa using Matrix.l2_opNorm_mulVec A.realify (realifyEuclidean z)
      _ = ‖A.realify‖ * ‖z‖ := by
          rw [norm_realifyEuclidean]

private lemma realify_posSemidef_of_hermitian_quad {r : ℕ} (H : Matrix (Fin r) (Fin r) ℂ)
    (hH : H.IsHermitian) (hquad : ∀ z : Fin r → ℂ, 0 ≤ (star z ⬝ᵥ H.mulVec z).re) :
    H.realify.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH.isSymm_realify fun w ↦ ?_
  let z : Fin r → ℂ := fun a ↦ (w (Sum.inl a) : ℂ) + (w (Sum.inr a) : ℂ) * Complex.I
  have hw : Sum.elim (fun a ↦ RCLike.re (z a)) (fun a ↦ RCLike.im (z a)) = w := by
    ext x
    cases x <;> simp [z]
  have hdot := Matrix.dotProduct_realify_mulVec H z
  rw [hw] at hdot
  rw [star_trivial, hdot]
  exact hquad z

private noncomputable def rotRealify {r : ℕ} (w : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    EuclideanSpace ℝ (Fin r ⊕ Fin r) :=
  WithLp.toLp 2 (Sum.elim (fun a ↦ -w (Sum.inr a)) (fun a ↦ w (Sum.inl a)))

private lemma norm_rotRealify {r : ℕ} (w : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    ‖rotRealify w‖ = ‖w‖ := by
  have hsq : ‖rotRealify w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [rotRealify, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [add_comm]
  nlinarith [norm_nonneg (rotRealify w), norm_nonneg w]

private lemma inner_self_rotRealify {r : ℕ} (w : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    inner ℝ w (rotRealify w) = 0 := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [rotRealify, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ ↦ by ring

private lemma rotRealify_eq_realifyEuclidean_I {r : ℕ}
    (w : EuclideanSpace ℝ (Fin r ⊕ Fin r)) :
    rotRealify w = realifyEuclidean (Complex.I • unRealifyEuclidean w) := by
  apply WithLp.ofLp_injective 2
  ext x
  cases x with
  | inl a => simp [rotRealify, realifyEuclidean, unRealifyEuclidean]
  | inr a => simp [rotRealify, realifyEuclidean, unRealifyEuclidean]

private lemma realify_mulVec_rotRealify_eq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (w : EuclideanSpace ℝ (Fin r ⊕ Fin r)) {lam : ℝ}
    (hw : A.realify.mulVec w.ofLp = lam • w.ofLp) :
    A.realify.mulVec (rotRealify w).ofLp = lam • (rotRealify w).ofLp := by
  let z : EuclideanSpace ℂ (Fin r) := unRealifyEuclidean w
  have hwz : realifyEuclidean z = w := realifyEuclidean_unRealifyEuclidean w
  have hrot : rotRealify w = realifyEuclidean (Complex.I • z) := rotRealify_eq_realifyEuclidean_I w
  have hmul1 : WithLp.toLp 2 (A.realify.mulVec (rotRealify w).ofLp) =
      realifyEuclidean (WithLp.toLp 2 (A.mulVec (Complex.I • z).ofLp)) := by
    rw [hrot, realify_mulVec_realifyEuclidean]
  have hmul2 : WithLp.toLp 2 (A.mulVec (Complex.I • z).ofLp) =
      Complex.I • WithLp.toLp 2 (A.mulVec z.ofLp) := by
    apply WithLp.ofLp_injective 2
    ext a
    simp [Matrix.mulVec_smul]
  have hmul3 : ∀ u : EuclideanSpace ℂ (Fin r),
      rotRealify (realifyEuclidean u) = realifyEuclidean (Complex.I • u) := by
    intro u
    apply WithLp.ofLp_injective 2
    ext x
    cases x <;> simp [rotRealify, realifyEuclidean]
  have hmul3' : realifyEuclidean (Complex.I • WithLp.toLp 2 (A.mulVec z.ofLp)) =
      rotRealify (WithLp.toLp 2 (A.realify.mulVec w.ofLp)) := by
    rw [← hwz, realify_mulVec_realifyEuclidean, hmul3]
  have htot := hmul1.trans (by rw [hmul2, hmul3'])
  have hlam : WithLp.toLp 2 (A.realify.mulVec w.ofLp) = lam • w := by
    apply WithLp.ofLp_injective 2
    exact hw
  rw [hlam] at htot
  have hrot_smul : rotRealify (lam • w) = lam • rotRealify w := by
    apply WithLp.ofLp_injective 2
    ext x
    cases x <;> simp [rotRealify]
  rw [hrot_smul] at htot
  exact congrArg WithLp.ofLp htot

private lemma exp_mulVec_of_mulVec_eq_smul {d : Type*} [Fintype d] [DecidableEq d]
    (B : Matrix d d ℝ) (v : d → ℝ) {θ lam : ℝ} (hv : B.mulVec v = lam • v) :
    let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
    (NormedSpace.exp (θ • B)).mulVec v = Real.exp (θ * lam) • v := by
  let _ : NormedAlgebra ℝ (Matrix d d ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix d d ℝ) := .restrictScalars ℚ ℝ (Matrix d d ℝ)
  have hpow : ∀ k : ℕ, ((θ • B) ^ k).mulVec v = (θ * lam) ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, hv, smul_smul]
      change ((θ • B) ^ k).mulVecLin ((θ * lam) • v) = _
      rw [map_smul, Matrix.mulVecLin_apply, ih, smul_smul]
      congr 1
      ring
  let Tlin : Matrix d d ℝ →ₗ[ℝ] (d → ℝ) :=
    { toFun := fun M ↦ M.mulVec v
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun c M ↦ by ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
  have hsum : Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (θ • B) ^ k) := by
    have hs := NormedSpace.expSeries_summable (𝕂 := ℝ) (θ • B)
    simpa [NormedSpace.expSeries_apply_eq] using hs
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hmap : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • (θ • B) ^ k).mulVec v =
      ∑' k : ℕ, ((k.factorial : ℝ)⁻¹ • (θ • B) ^ k).mulVec v :=
    Tlin.toContinuousLinearMap.map_tsum hsum
  rw [hmap]
  have hterm : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (θ • B) ^ k).mulVec v) =
      fun k : ℕ ↦ ((θ * lam) ^ k / (k.factorial : ℝ)) • v := by
    ext k i
    rw [Matrix.smul_mulVec, hpow k]
    simp [div_eq_inv_mul, mul_assoc]
  rw [hterm]
  have hs_real : Summable fun k : ℕ ↦ (θ * lam) ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial (θ * lam)
  let S : ℝ →L[ℝ] (d → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun c : ℝ ↦ c • v
      map_add' := fun a b ↦ add_smul a b v
      map_smul' := fun a b ↦ mul_smul a b v }
  have hmap_real := (S.map_tsum hs_real).symm
  simpa [S, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div] using hmap_real

private lemma bessel_two_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w₁ w₂ : E} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1) (horth : inner ℝ w₁ w₂ = 0) (x : E) :
    (inner ℝ w₁ x) ^ 2 + (inner ℝ w₂ x) ^ 2 ≤ ‖x‖ ^ 2 := by
  let c₁ := inner ℝ w₁ x
  let c₂ := inner ℝ w₂ x
  let r := x - c₁ • w₁ - c₂ • w₂
  have hr_nonneg : 0 ≤ inner ℝ r r := real_inner_self_nonneg
  have h1 : inner ℝ w₁ w₁ = 1 := by rw [real_inner_self_eq_norm_sq, hw₁, one_pow]
  have h2 : inner ℝ w₂ w₂ = 1 := by rw [real_inner_self_eq_norm_sq, hw₂, one_pow]
  have horth' : inner ℝ w₂ w₁ = 0 := by rw [real_inner_comm, horth]
  have hx1 : inner ℝ x w₁ = c₁ := (real_inner_comm x w₁).symm
  have hx2 : inner ℝ x w₂ = c₂ := (real_inner_comm x w₂).symm
  have hexp : inner ℝ r r = ‖x‖ ^ 2 - c₁ ^ 2 - c₂ ^ 2 := by
    dsimp only [r]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, h1, h2, horth, horth', hx1, hx2]
    ring
  linarith

private lemma two_mul_exp_lambdaMax_le_trace_exp_realify {r : ℕ} (hr : 1 ≤ r)
    (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.IsHermitian) {θ : ℝ} :
    let _ : NormedAlgebra ℝ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
      Matrix.l2OpNormedAlgebraReal
    2 * Real.exp (θ * A.realify.lambdaMax) ≤ (NormedSpace.exp (θ • A.realify)).trace := by
  let _ : NormedAlgebra ℝ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
    .restrictScalars ℚ ℝ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)
  let _ : Nonempty (Fin r ⊕ Fin r) := ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero (by omega)⟩⟩
  let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := A.realify
  have hB_symm : B.IsSymm := hA.isSymm_realify
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
  obtain ⟨i₀, hi₀⟩ := hB_herm.exists_eigenvalues_eq_lambdaMax
  let w : EuclideanSpace ℝ (Fin r ⊕ Fin r) := hB_herm.eigenvectorBasis i₀
  have hw_norm : ‖w‖ = 1 := hB_herm.eigenvectorBasis.orthonormal.norm_eq_one i₀
  have hw_eig : B.mulVec w.ofLp = B.lambdaMax • w.ofLp := by
    have h := hB_herm.mulVec_eigenvectorBasis i₀
    rwa [hi₀] at h
  let w' : EuclideanSpace ℝ (Fin r ⊕ Fin r) := rotRealify w
  have hw'_norm : ‖w'‖ = 1 := (norm_rotRealify w).trans hw_norm
  have horth : inner ℝ w w' = 0 := inner_self_rotRealify w
  have hw'_eig : B.mulVec w'.ofLp = B.lambdaMax • w'.ofLp :=
    realify_mulVec_rotRealify_eq A w hw_eig
  let E : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := NormedSpace.exp (θ • B)
  have hEw : E.mulVec w.ofLp = Real.exp (θ * B.lambdaMax) • w.ofLp :=
    exp_mulVec_of_mulVec_eq_smul B w.ofLp hw_eig
  have hEw' : E.mulVec w'.ofLp = Real.exp (θ * B.lambdaMax) • w'.ofLp :=
    exp_mulVec_of_mulVec_eq_smul B w'.ofLp hw'_eig
  let M : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := NormedSpace.exp ((θ / 2) • B)
  have hM_cfc : cfc Real.exp ((θ / 2) • B) = M :=
    CFC.real_exp_eq_normedSpace_exp
      (Matrix.isHermitian_iff_isSymm.mpr (hB_symm.smul (θ / 2))).isSelfAdjoint
  have hM_herm : M.IsHermitian := by
    rw [← hM_cfc]
    exact Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _)
  have hE_sq : E = Mᴴ * M := by
    rw [hM_herm.eq]
    have hcomm : Commute ((θ / 2) • B) ((θ / 2) • B) := Commute.refl _
    have hadd := NormedSpace.exp_add_of_commute hcomm
    have hsum : (θ / 2) • B + (θ / 2) • B = θ • B := by
      rw [← add_smul, add_halves]
    rw [hsum] at hadd
    exact hadd
  have hE_psd : E.PosSemidef := by
    rw [hE_sq]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  have hE_herm : E.IsHermitian := hE_psd.isHermitian
  let b := hE_herm.eigenvectorBasis
  have hquad_spec : ∀ v : EuclideanSpace ℝ (Fin r ⊕ Fin r),
      inner ℝ v (WithLp.toLp 2 (E.mulVec v.ofLp)) =
        ∑ i : Fin r ⊕ Fin r, hE_herm.eigenvalues i * (inner ℝ (b i) v) ^ 2 := by
    intro v
    have hv_exp : v = ∑ i : Fin r ⊕ Fin r, (inner ℝ (b i) v) • b i :=
      (b.sum_repr' v).symm
    have hEv : WithLp.toLp 2 (E.mulVec v.ofLp) =
        ∑ i : Fin r ⊕ Fin r, (hE_herm.eigenvalues i * inner ℝ (b i) v) • b i := by
      apply WithLp.ofLp_injective 2
      have hv_ofLp : v.ofLp = ∑ i : Fin r ⊕ Fin r, (inner ℝ (b i) v) • (b i).ofLp := by
        conv_lhs => rw [hv_exp]
        simp
      change E.mulVecLin v.ofLp = _
      rw [hv_ofLp, map_sum, WithLp.ofLp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb_eig : E.mulVec (b i).ofLp = hE_herm.eigenvalues i • (b i).ofLp :=
        hE_herm.mulVec_eigenvectorBasis i
      rw [map_smul, Matrix.mulVecLin_apply, hb_eig, smul_smul, WithLp.ofLp_smul, mul_comm]
    rw [hEv, inner_sum]
    conv_lhs =>
      arg 2
      ext i
      rw [inner_smul_right, ← real_inner_comm v (b i)]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hww : inner ℝ w (WithLp.toLp 2 (E.mulVec w.ofLp)) = Real.exp (θ * B.lambdaMax) := by
    have h1 : WithLp.toLp 2 (E.mulVec w.ofLp) = Real.exp (θ * B.lambdaMax) • w := by
      apply WithLp.ofLp_injective 2
      exact hEw
    rw [h1, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
  have hw'w' : inner ℝ w' (WithLp.toLp 2 (E.mulVec w'.ofLp)) = Real.exp (θ * B.lambdaMax) := by
    have h1 : WithLp.toLp 2 (E.mulVec w'.ofLp) = Real.exp (θ * B.lambdaMax) • w' := by
      apply WithLp.ofLp_injective 2
      exact hEw'
    rw [h1, inner_smul_right, real_inner_self_eq_norm_sq, hw'_norm, one_pow, mul_one]
  calc 2 * Real.exp (θ * B.lambdaMax)
    _ = inner ℝ w (WithLp.toLp 2 (E.mulVec w.ofLp)) +
          inner ℝ w' (WithLp.toLp 2 (E.mulVec w'.ofLp)) := by rw [hww, hw'w']; ring
    _ = ∑ i : Fin r ⊕ Fin r,
          hE_herm.eigenvalues i * ((inner ℝ (b i) w) ^ 2 + (inner ℝ (b i) w') ^ 2) := by
        rw [hquad_spec w, hquad_spec w', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : Fin r ⊕ Fin r, hE_herm.eigenvalues i * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hE_psd.eigenvalues_nonneg i)
        have hbi_norm : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
        have hbessel := bessel_two_orthonormal hw_norm hw'_norm horth (b i)
        have hc1 : inner ℝ w (b i) = inner ℝ (b i) w := real_inner_comm _ _
        have hc2 : inner ℝ w' (b i) = inner ℝ (b i) w' := real_inner_comm _ _
        rw [hc1, hc2, hbi_norm, one_pow] at hbessel
        exact hbessel
    _ = E.trace := by
        simp only [mul_one]
        exact hE_herm.trace_eq_sum_eigenvalues.symm

private lemma hermitian_matrix_bernstein_lambdaMax {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    {X : ι → Ω → Matrix (Fin r) (Fin r) ℂ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {v : ℝ} (hv : 0 ≤ v)
    (hV_herm : ((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
      ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).IsHermitian)
    (hV_quad : ∀ z : Fin r → ℂ,
      0 ≤ (star z ⬝ᵥ (((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).mulVec z)).re)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i ∈ s, X i ω).realify.lambdaMax} ≤
      (r : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
    .restrictScalars ℚ ℝ (Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)
  let _ : Nonempty (Fin r ⊕ Fin r) := ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero (by omega)⟩⟩
  let Z : ι → Ω → Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := fun i ω ↦ (X i ω).realify
  have hrealify_cont : Continuous (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) :=
    LinearMap.continuous_of_finiteDimensional _
  have hrealify_fn :
      (fun A : Matrix (Fin r) (Fin r) ℂ ↦ A.realify) =
        Matrix.realifyLinearMap (Fin r) (Fin r) ℂ :=
    funext fun A ↦ (Matrix.realifyLinearMap_apply A).symm
  have hrealify_meas : Measurable (fun A : Matrix (Fin r) (Fin r) ℂ ↦ A.realify) := by
    rw [hrealify_fn]
    exact hrealify_cont.measurable
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp (fun _ A ↦ A.realify) fun _ ↦ hrealify_meas
  have hZ_meas : ∀ i, AEMeasurable (Z i) μ := fun i ↦
    hrealify_meas.comp_aemeasurable (hX_meas i)
  have hZ_symm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (Z i ω).IsSymm := fun i hi ↦ by
    filter_upwards [hX_herm i hi] with ω hω
    exact hω.isSymm_realify
  have hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 0 := fun i hi ↦ by
    have hint : Integrable (X i) μ :=
      Integrable.of_bound (hX_meas i).aestronglyMeasurable M (hX_bdd i hi)
    have hmap : ∫ ω, (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) (X i ω) ∂μ =
        (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) (∫ ω, X i ω ∂μ) :=
      ContinuousLinearMap.integral_comp_comm
        (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ).toContinuousLinearMap hint
    simpa [Z, Matrix.realifyLinearMap_apply, hX_mean i hi] using hmap
  have hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖Z i ω‖ ≤ M := fun i hi ↦ by
    filter_upwards [hX_bdd i hi] with ω hω
    simpa [Z, l2_opNorm_realify_eq] using hω
  let V : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := v • 1
  have hV_le : ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ V := by
    have hsq_eq : ∀ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ = (∫ ω, (X i ω) ^ 2 ∂μ).realify := by
      intro i hi
      have hsq_meas : AEMeasurable (fun ω ↦ (X i ω) ^ 2) μ :=
        (continuous_pow 2).measurable.comp_aemeasurable (hX_meas i)
      have hint2 : Integrable (fun ω ↦ (X i ω) ^ 2) μ := by
        refine Integrable.of_bound hsq_meas.aestronglyMeasurable (M ^ 2) ?_
        filter_upwards [hX_bdd i hi] with ω hω
        calc ‖(X i ω) ^ 2‖
          _ = ‖X i ω * X i ω‖ := by rw [sq]
          _ ≤ ‖X i ω‖ * ‖X i ω‖ := norm_mul_le _ _
          _ ≤ M * M := mul_le_mul hω hω (norm_nonneg _) hM
          _ = M ^ 2 := (sq M).symm
      have hmap : ∫ ω, (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) ((X i ω) ^ 2) ∂μ =
          (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) (∫ ω, (X i ω) ^ 2 ∂μ) :=
        ContinuousLinearMap.integral_comp_comm
          (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ).toContinuousLinearMap hint2
      have hZsq : (fun ω ↦ (Z i ω) ^ 2) =
          fun ω ↦ (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) ((X i ω) ^ 2) := by
        ext ω : 1
        simp [Z, sq, Matrix.realify_mul, Matrix.realifyLinearMap_apply]
      rw [hZsq, hmap, Matrix.realifyLinearMap_apply]
    have hsum_realify :
        ∑ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ = (∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).realify := by
      rw [Finset.sum_congr rfl hsq_eq, ← Matrix.realifyLinearMap_apply,
        map_sum (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) _ s]
      simp [Matrix.realifyLinearMap_apply]
    rw [hsum_realify]
    have hV_realify : V = ((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).realify := by
      ext x y
      cases x with
      | inl a =>
        cases y with
        | inl b => by_cases hab : a = b <;> simp [V, hab, Matrix.realify_apply_inl_inl]
        | inr b => by_cases hab : a = b <;> simp [V, hab, Matrix.realify_apply_inl_inr]
      | inr a =>
        cases y with
        | inl b => by_cases hab : a = b <;> simp [V, hab, Matrix.realify_apply_inr_inl]
        | inr b => by_cases hab : a = b <;> simp [V, hab, Matrix.realify_apply_inr_inr]
    rw [hV_realify]
    have hsub_realify :
        ((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ)).realify -
          (∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).realify =
        ((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
          ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).realify := by
      rw [← Matrix.realifyLinearMap_apply, ← Matrix.realifyLinearMap_apply,
        ← Matrix.realifyLinearMap_apply, map_sub]
    rw [Matrix.le_iff, hsub_realify]
    exact realify_posSemidef_of_hermitian_quad _ hV_herm hV_quad
  have hV_symm : V.IsSymm := by
    change Vᵀ = V
    simp [V, Matrix.transpose_smul, Matrix.transpose_one]
  have h1_eq : ‖(1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)‖ = 1 := by
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    let i0 : Fin r ⊕ Fin r := Sum.inl ⟨0, Nat.pos_of_ne_zero (by omega)⟩
    let e0 : EuclideanSpace ℝ (Fin r ⊕ Fin r) := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e0, Pi.single_apply]
      nlinarith [norm_nonneg e0]
    have hmul := Matrix.l2_opNorm_mulVec (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) e0
    have h1e0 : (EuclideanSpace.equiv (Fin r ⊕ Fin r) ℝ).symm
        ((1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ).mulVec e0.ofLp) = e0 := by
      ext x
      simp [e0, Matrix.one_apply, Pi.single_apply]
    rw [h1e0, he0, mul_one] at hmul
    exact hmul
  have hV_eq : ‖V‖ = v := by
    dsimp only [V]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv, h1_eq, mul_one]
  have hsum_herm : ∀ (t : Finset ι) (f : ι → Matrix (Fin r) (Fin r) ℂ),
      (∀ i ∈ t, (f i).IsHermitian) → (∑ i ∈ t, f i).IsHermitian := by
    intro t f hf
    classical
    induction t using Finset.induction with
    | empty => simp [Matrix.isHermitian_zero]
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  let Y : Ω → Matrix (Fin r) (Fin r) ℂ := fun ω ↦ ∑ i ∈ s, X i ω
  have hY_herm : ∀ᵐ ω ∂μ, (Y ω).IsHermitian := by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, (X i ω).IsHermitian :=
      (ae_ball_iff s.countable_toSet).mpr hX_herm
    filter_upwards [hall] with ω hω
    exact hsum_herm s (fun i ↦ X i ω) hω
  have hY_realify : ∀ ω, (Y ω).realify = ∑ i ∈ s, Z i ω := fun ω ↦ by
    rw [← Matrix.realifyLinearMap_apply,
      map_sum (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) (fun i ↦ X i ω) s]
    simp [Z, Matrix.realifyLinearMap_apply]
  have hZ_sum_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ := by
    have hsum_m : ∀ t : Finset ι, AEMeasurable (fun ω ↦ ∑ i ∈ t, Z i ω) μ := by
      intro t
      classical
      induction t using Finset.induction with
      | empty => exact aemeasurable_const
      | @insert a s' ha ih =>
        have hadd : (fun ω ↦ ∑ i ∈ insert a s', Z i ω) =
            fun ω ↦ Z a ω + ∑ i ∈ s', Z i ω := by
          ext ω : 1
          exact Finset.sum_insert ha
        rw [hadd]
        exact (hZ_meas a).add ih
    exact hsum_m s
  have hY_bdd : ∀ᵐ ω ∂μ, ‖∑ i ∈ s, Z i ω‖ ≤ (s.card : ℝ) * M := by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, ‖Z i ω‖ ≤ M :=
      (ae_ball_iff s.countable_toSet).mpr hZ_bdd
    filter_upwards [hall] with ω hω
    exact (norm_sum_le s fun i ↦ Z i ω).trans
      ((Finset.sum_le_sum fun i hi ↦ hω i hi).trans (by simp))
  have hY_symm : ∀ᵐ ω ∂μ, (∑ i ∈ s, Z i ω).IsSymm := by
    filter_upwards [hY_herm] with ω hω
    rw [← hY_realify ω]
    exact hω.isSymm_realify
  have hmarkov : ∀ {θ : ℝ}, 0 ≤ θ → θ * M < 3 →
      μ.real {ω | t ≤ (Y ω).realify.lambdaMax} ≤
        (r : ℝ) * Real.exp ((θ ^ 2 / (2 * (1 - θ * M / 3))) * v - θ * t) := by
    intro θ hθ hθM
    set g : ℝ := θ ^ 2 / (2 * (1 - θ * M / 3))
    have hg : 0 ≤ g := div_nonneg (sq_nonneg θ) (by linarith)
    have hcont_tr : Continuous (Matrix.trace : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ → ℝ) := by
      change Continuous fun A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ ↦ ∑ i, A i i
      fun_prop
    have hcont_exp : Continuous (NormedSpace.exp :
        Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ → Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) :=
      NormedSpace.exp_continuous
    have hexp_int : Integrable (fun ω ↦ (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω)).trace) μ := by
      have hc : Continuous fun A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ ↦
          (NormedSpace.exp (θ • A)).trace :=
        hcont_tr.comp (hcont_exp.comp (continuous_const_smul θ))
      refine Integrable.of_bound
        (hc.measurable.comp_aemeasurable hZ_sum_meas).aestronglyMeasurable
        ((Fintype.card (Fin r ⊕ Fin r) : ℝ) * Real.exp (θ * ((s.card : ℝ) * M))) ?_
      filter_upwards [hY_symm, hY_bdd] with ω hs hb
      refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left ?_
        (Nat.cast_nonneg _))
      have hH : (θ • ∑ i ∈ s, Z i ω).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (hs.smul θ)
      rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
      refine norm_cfc_le (Real.exp_nonneg _) fun x hx ↦ ?_
      rw [hH.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      have hle_op : |hH.eigenvalues i| ≤ ‖θ • ∑ i ∈ s, Z i ω‖ := by
        rw [hH.l2_opNorm_eq_norm_eigenvalues]
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
      refine hle_op.trans ?_
      simpa only [norm_smul, Real.norm_of_nonneg hθ] using mul_le_mul_of_nonneg_left hb hθ
    have hsub : {ω | t ≤ (Y ω).realify.lambdaMax} ⊆
        {ω | 2 * Real.exp (θ * t) ≤ (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω)).trace} ∪
          {ω | ¬ (Y ω).IsHermitian} := by
      intro ω hω
      by_cases hH : (Y ω).IsHermitian
      · refine Or.inl ?_
        dsimp only [Set.mem_ofPred_eq]
        rw [← hY_realify ω]
        have h1 : 2 * Real.exp (θ * t) ≤ 2 * Real.exp (θ * (Y ω).realify.lambdaMax) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ))
            (by norm_num)
        exact h1.trans (two_mul_exp_lambdaMax_le_trace_exp_realify hr (Y ω) hH)
      · exact Or.inr hH
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω)).trace := by
      filter_upwards [hY_symm] with ω hω
      have hH : (θ • ∑ i ∈ s, Z i ω).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (hω.smul θ)
      rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint, hH.trace_cfc]
      exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
    have hmeas : 2 * Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).realify.lambdaMax} ≤
        ∫ ω, (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ := by
      calc 2 * Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).realify.lambdaMax}
        _ ≤ 2 * Real.exp (θ * t) *
              μ.real {ω | 2 * Real.exp (θ * t) ≤
                (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω)).trace} := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq ?_)
            simp [Measure.real, ae_iff.mp hY_herm]
        _ ≤ ∫ ω, (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ :=
            mul_meas_ge_le_integral_of_nonneg hnn hexp_int (2 * Real.exp (θ * t))
    have hmgf := Matrix.integral_trace_exp_sum_sub_one_le hZ_ind hZ_meas hZ_symm hZ_mean hZ_bdd
      hV_le hθ hθM
    have htr_eq : ∫ ω, (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω) - 1).trace ∂μ =
        (∫ ω, (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ) -
          (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ).trace := by
      simp_rw [Matrix.trace_sub]
      rw [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hmgf_add : ∫ ω, (NormedSpace.exp (θ • ∑ i ∈ s, Z i ω)).trace ∂μ ≤
        (NormedSpace.exp (g • V)).trace := by
      rw [htr_eq, Matrix.trace_sub] at hmgf
      linarith
    have hV_tr : (NormedSpace.exp (g • V)).trace ≤ 2 * (r : ℝ) * Real.exp (g * v) := by
      have hHV : (g • V).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (hV_symm.smul g)
      have hV_herm' : V.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hV_symm
      rw [← CFC.real_exp_eq_normedSpace_exp hHV.isSelfAdjoint,
        ← cfc_comp_smul g Real.exp V Real.continuous_exp.continuousOn hV_herm'.isSelfAdjoint,
        hV_herm'.trace_cfc]
      have hcard : (Fintype.card (Fin r ⊕ Fin r) : ℝ) = 2 * (r : ℝ) := by
        simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
        ring
      have hle_eig : ∀ i : Fin r ⊕ Fin r,
          Real.exp (g * hV_herm'.eigenvalues i) ≤ Real.exp (g * v) := fun i ↦ by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hg)
        have h1 : hV_herm'.eigenvalues i ≤ V.lambdaMax := hV_herm'.le_lambdaMax_eigenvalues i
        have h2 : V.lambdaMax ≤ ‖V‖ := hV_symm.lambdaMax_le_norm
        linarith [hV_eq]
      refine (Finset.sum_le_sum fun i _ ↦ hle_eig i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have hprod : 2 * Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).realify.lambdaMax} ≤
        2 * (r : ℝ) * Real.exp (g * v) :=
      hmeas.trans (hmgf_add.trans hV_tr)
    have hprod2 : Real.exp (θ * t) * μ.real {ω | t ≤ (Y ω).realify.lambdaMax} ≤
        (r : ℝ) * Real.exp (g * v) := by linarith
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos (θ * t)), mul_comm _ (Real.exp _)]
    exact hprod2
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  rcases ht.eq_or_lt with rfl | htpos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      mul_zero, add_zero, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans hr1
  · by_cases hv0 : v = 0
    · rcases hM.eq_or_lt with rfl | hMpos
      · simp only [hv0, zero_mul, zero_div, add_zero, div_zero, Real.exp_zero, mul_one]
        exact measureReal_le_one.trans hr1
      · set θ : ℝ := 3 / (2 * M)
        have hθ : 0 ≤ θ := by positivity
        have hθM : θ * M < 3 := by
          rw [show θ * M = 3 / 2 by simp only [θ]; field_simp [hMpos.ne']]
          norm_num
        have hm := hmarkov hθ hθM
        rwa [hv0, mul_zero, zero_sub,
          show -(θ * t) = -(t ^ 2 / 2) / (v + M * t / 3) by
            rw [hv0, zero_add]
            simp only [θ]
            field_simp [hMpos.ne', htpos.ne']] at hm
    · have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      set denom : ℝ := v + M * t / 3
      have hdenom : 0 < denom := by positivity
      set θ : ℝ := t / denom
      have hθ : 0 ≤ θ := by positivity
      have hθM : θ * M < 3 := by
        rw [show θ * M = t * M / denom by simp only [θ, div_mul_eq_mul_div], div_lt_iff₀ hdenom]
        dsimp only [denom]
        linarith
      have h1sub : 1 - θ * M / 3 = v / denom := by
        simp only [θ, denom]
        field_simp [hdenom.ne']
        ring
      have hm := hmarkov hθ hθM
      rwa [show (θ ^ 2 / (2 * (1 - θ * M / 3))) * v - θ * t = -(t ^ 2 / 2) / denom by
        rw [h1sub]
        simp only [θ, denom]
        field_simp [hdenom.ne', hvpos.ne']
        ring] at hm

/-- **Complex Hermitian Matrix Bernstein inequality**: for independent centered bounded Hermitian
$r \times r$ complex random matrices $X_i$ ($i \in s$) with $r \ge 1$ and variance sum dominated in
quadratic form by $v I_r$, for every $t \ge 0$,
$$\mathbb{P}\left\{\left\|\sum_{i \in s} X_i\right\| \ge t\right\} \le
2 r \exp\left(-\frac{t^2 / 2}{v + M t / 3}\right).$$ -/
theorem hermitian_matrix_bernstein_norm {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    {X : ι → Ω → Matrix (Fin r) (Fin r) ℂ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {v : ℝ} (hv : 0 ≤ v)
    (hV_herm : ((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
      ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).IsHermitian)
    (hV_quad : ∀ z : Fin r → ℂ,
      0 ≤ (star z ⬝ᵥ (((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).mulVec z)).re)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * (r : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
  have hpos := hermitian_matrix_bernstein_lambdaMax hr hX_ind hX_meas hM hX_herm hX_mean hX_bdd
    hv hV_herm hV_quad ht
  let negX : ι → Ω → Matrix (Fin r) (Fin r) ℂ := fun i ω ↦ -(X i ω)
  have hneg_ind : iIndepFun negX μ :=
    hX_ind.comp (fun _ A ↦ -A) fun _ ↦ continuous_neg.measurable
  have hneg_meas : ∀ i, AEMeasurable (negX i) μ := fun i ↦
    continuous_neg.measurable.comp_aemeasurable (hX_meas i)
  have hneg_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (negX i ω).IsHermitian := fun i hi ↦ by
    filter_upwards [hX_herm i hi] with ω hω
    exact hω.neg
  have hneg_mean : ∀ i ∈ s, ∫ ω, negX i ω ∂μ = 0 := fun i hi ↦ by
    simp [negX, integral_neg, hX_mean i hi]
  have hneg_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖negX i ω‖ ≤ M := fun i hi ↦ by
    filter_upwards [hX_bdd i hi] with ω hω
    simpa [negX] using hω
  have hneg_sq : (∑ i ∈ s, ∫ ω, (negX i ω) ^ 2 ∂μ) = ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [negX]
  have hneg := hermitian_matrix_bernstein_lambdaMax hr hneg_ind hneg_meas hM hneg_herm hneg_mean
    hneg_bdd hv (by simpa [hneg_sq] using hV_herm) (by simpa [hneg_sq] using hV_quad) ht
  have hsum_herm : ∀ (t : Finset ι) (f : ι → Matrix (Fin r) (Fin r) ℂ),
      (∀ i ∈ t, (f i).IsHermitian) → (∑ i ∈ t, f i).IsHermitian := by
    intro t f hf
    classical
    induction t using Finset.induction with
    | empty => simp [Matrix.isHermitian_zero]
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s')).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hY_herm : ∀ᵐ ω ∂μ, (∑ i ∈ s, X i ω).IsHermitian := by
    have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, (X i ω).IsHermitian :=
      (ae_ball_iff s.countable_toSet).mpr hX_herm
    filter_upwards [hall] with ω hω
    exact hsum_herm s (fun i ↦ X i ω) hω
  have hsub : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ⊆
      ({ω | t ≤ (∑ i ∈ s, X i ω).realify.lambdaMax} ∪
        {ω | t ≤ (∑ i ∈ s, negX i ω).realify.lambdaMax}) ∪
        {ω | ¬ (∑ i ∈ s, X i ω).IsHermitian} := by
    intro ω hω
    by_cases hH : (∑ i ∈ s, X i ω).IsHermitian
    · refine Or.inl ?_
      dsimp only [Set.mem_ofPred_eq] at hω
      rw [← l2_opNorm_realify_eq] at hω
      have hsymm : (∑ i ∈ s, X i ω).realify.IsSymm := hH.isSymm_realify
      rw [hsymm.l2_opNorm_eq_max_lambdaMax, le_max_iff] at hω
      rcases hω with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        have hneg_real : (∑ i ∈ s, negX i ω).realify = -(∑ i ∈ s, X i ω).realify := by
          simp only [negX, Finset.sum_neg_distrib, ← Matrix.realifyLinearMap_apply, map_neg]
        simpa [hneg_real] using h
    · exact Or.inr hH
  calc μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖}
    _ ≤ μ.real ({ω | t ≤ (∑ i ∈ s, X i ω).realify.lambdaMax} ∪
          {ω | t ≤ (∑ i ∈ s, negX i ω).realify.lambdaMax}) +
          μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsHermitian} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ μ.real {ω | t ≤ (∑ i ∈ s, X i ω).realify.lambdaMax} +
          μ.real {ω | t ≤ (∑ i ∈ s, negX i ω).realify.lambdaMax} := by
        have hzero : μ.real {ω | ¬ (∑ i ∈ s, X i ω).IsHermitian} = 0 := by
          simp [Measure.real, ae_iff.mp hY_herm]
        rw [hzero, add_zero]
        exact measureReal_union_le _ _
    _ ≤ (r : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) +
          (r : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := add_le_add hpos hneg
    _ = 2 * (r : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by ring

/-- Empty-dimension-safe **Complex Hermitian Matrix Bernstein inequality** assuming `0 < t`. -/
theorem hermitian_matrix_bernstein_norm_of_pos {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {r : ℕ}
    {X : ι → Ω → Matrix (Fin r) (Fin r) ℂ}
    (hX_ind : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} {M : ℝ} (hM : 0 ≤ M)
    (hX_herm : ∀ i ∈ s, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hX_mean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hX_bdd : ∀ i ∈ s, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ M)
    {v : ℝ} (hv : 0 ≤ v)
    (hV_herm : ((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
      ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).IsHermitian)
    (hV_quad : ∀ z : Fin r → ℂ,
      0 ≤ (star z ⬝ᵥ (((v : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) -
        ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ).mulVec z)).re)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤
      2 * (r : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
  by_cases hr : r = 0
  · subst hr
    have hemp : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hzero : ∑ i ∈ s, X i ω = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact ht
    simp [hemp]
  · exact hermitian_matrix_bernstein_norm (Nat.pos_of_ne_zero hr) hX_ind hX_meas hM hX_herm
      hX_mean hX_bdd hv hV_herm hV_quad ht.le

end Papers.arxiv_2310_04984
