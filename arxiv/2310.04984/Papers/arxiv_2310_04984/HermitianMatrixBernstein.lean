module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Berk, Simone Brugiapaglia, Yaniv
   Plan, Matthew Scott, Xia Sheng, Ozgur Yilmaz, "Model-adapted Fourier sampling for generative
   compressed sensing", arXiv:2310.04984 (v1), https://arxiv.org/abs/2310.04984. Original paper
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

/-!
# Complex Hermitian Matrix Bernstein Inequality

Formalizes the two-sided $\ell^2$ operator-norm Matrix Bernstein tail bound for independent
centered bounded Hermitian $r \times r$ complex random matrices (Lemma A.5), derived via real
blockification (`Matrix.realify`) from the real symmetric Matrix Bernstein inequality.

## Main declarations

- `Papers.arxiv_2310_04984.l2_opNorm_realify_eq`: equality of $\ell^2$ operator norms
  $\|A_{\mathbb{R}}\| = \|A\|$ for $A \in \mathbb{C}^{r \times r}$.
- `Papers.arxiv_2310_04984.hermitian_matrix_bernstein_norm`: two-sided operator norm tail
  bound $\mathbb{P}\{\|\sum_{i \in s} X_i\| \ge t\} \le 4 r \exp(-(t^2 / 2) / (v + M t / 3))$.

## Source correspondence

- `supp.tex`: Lemma `\label{matrix_bernstein}`.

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

/-- **Complex Hermitian Matrix Bernstein inequality**: for independent centered bounded Hermitian
$r \times r$ complex random matrices $X_i$ ($i \in s$) with variance sum dominated in quadratic
form by $v I_r$, for every $t > 0$,
$$\mathbb{P}\left\{\left\|\sum_{i \in s} X_i\right\| \ge t\right\} \le
4 r \exp\left(-\frac{t^2 / 2}{v + M t / 3}\right).$$ -/
theorem hermitian_matrix_bernstein_norm {ι Ω : Type*} [MeasurableSpace Ω]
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
      4 * (r : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by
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
        | inl b =>
          by_cases hab : a = b <;> simp [V, hab, Matrix.realify_apply_inl_inl]
        | inr b =>
          by_cases hab : a = b <;> simp [V, hab, Matrix.realify_apply_inl_inr]
      | inr a =>
        cases y with
        | inl b =>
          by_cases hab : a = b <;> simp [V, hab, Matrix.realify_apply_inr_inl]
        | inr b =>
          by_cases hab : a = b <;> simp [V, hab, Matrix.realify_apply_inr_inr]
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
  have hV_norm : ‖V‖ ≤ v := by
    have h1 : ‖(1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    calc ‖V‖
      _ = |v| * ‖(1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)‖ := by
          dsimp only [V]
          rw [norm_smul, Real.norm_eq_abs]
      _ = v * ‖(1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)‖ := by
          rw [abs_of_nonneg hv]
      _ ≤ v * 1 := mul_le_mul_of_nonneg_left h1 hv
      _ = v := mul_one v
  have hmb := Matrix.matrix_bernstein_norm_of_pos hZ_ind hZ_meas hM hZ_symm hZ_mean hZ_bdd hV_le ht
  have hset : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} := by
    ext ω
    have hsum : ∑ i ∈ s, Z i ω = (∑ i ∈ s, X i ω).realify := by
      rw [← Matrix.realifyLinearMap_apply,
        map_sum (Matrix.realifyLinearMap (Fin r) (Fin r) ℂ) (fun i ↦ X i ω) s]
      simp [Z, Matrix.realifyLinearMap_apply]
    simp [hsum, l2_opNorm_realify_eq]
  have hcard : 2 * (Fintype.card (Fin r ⊕ Fin r) : ℝ) = 4 * (r : ℝ) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    ring
  by_cases hr : r = 0
  · subst hr
    have hemp : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hzero : ∑ i ∈ s, X i ω = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact ht
    simp [hemp]
  have h1_eq : ‖(1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ)‖ = 1 := by
    refine le_antisymm Matrix.l2_opNorm_one_le ?_
    let i0 : Fin r ⊕ Fin r := Sum.inl ⟨0, Nat.pos_of_ne_zero hr⟩
    let e0 : EuclideanSpace ℝ (Fin r ⊕ Fin r) :=
      WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e0, Pi.single_apply]
      nlinarith [norm_nonneg e0]
    have hmul := Matrix.l2_opNorm_mulVec
      (1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) e0
    have h1e0 : (EuclideanSpace.equiv (Fin r ⊕ Fin r) ℝ).symm
        ((1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ).mulVec e0.ofLp) = e0 := by
      ext x
      simp [e0, Matrix.one_apply, Pi.single_apply]
    rw [h1e0, he0, mul_one] at hmul
    exact hmul
  have hV_eq : ‖V‖ = v := by
    dsimp only [V]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hv, h1_eq, mul_one]
  rw [hset]
  rw [hV_eq] at hmb
  calc μ.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖}
    _ ≤ 2 * (Fintype.card (Fin r ⊕ Fin r) : ℝ) *
          Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := hmb
    _ = 4 * (r : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + M * t / 3)) := by rw [hcard]

end Papers.arxiv_2310_04984
