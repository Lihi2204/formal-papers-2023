module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Feldman, "On a characterization of
   shifts of Haar distributions on compact open subgroups of a compact Abelian group",
   arXiv:2304.00417v1, https://arxiv.org/abs/2304.00417. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_00417/README.md.
-/

public import Papers.arxiv_2304_00417.CondSymmetry
public import PaperLib.Probability.Gaussian.GaussianCharacterization.CramerDecomposition
public import PaperLib.Probability.Gaussian.GaussianCharacterization.HeydeNonneg
public import PaperLib.Probability.Gaussian.GaussianCharacterization.HeydeQuadratic

/-!
# Euclidean–LCA Gaussian Bridge, Product Decomposition, and Nonnegative Heyde Lemma

This module bridges the locally compact Abelian (LCA) group harmonic analysis of
`Papers.arxiv_2304_00417.CondSymmetry` with the Euclidean Gaussian characterization leaves
under `PaperLib.Probability.Gaussian.GaussianCharacterization` (`arXiv:2304.00417v1`, Section 4).

## Main declarations

* `Papers.arxiv_2304_00417.isLCAGaussian_piReal_iff_isGaussian`,
  `Papers.arxiv_2304_00417.isSymmetricLCAGaussian_piReal_iff`: equivalence between
  Parthasarathy LCA Gaussian distributions (`IsLCAGaussian` / `IsSymmetricLCAGaussian`) and
  `ProbabilityTheory.IsGaussian` (with `IsNegInvariant`) on $\mathbb{R}^n$.
* `Papers.arxiv_2304_00417.embedFstMeasure`,
  `Papers.arxiv_2304_00417.isCompact_bot_prod`,
  `Papers.arxiv_2304_00417.embedFstMeasure_conv_subgroupHaar_bot_prod`: embedding a measure into
  the first factor of $E \times G$ and identifying $\gamma * m_{\{0\} \times K}$ with
  $\gamma \times m_K$.
* `Papers.arxiv_2304_00417.exists_gaussian_conv_subgroupHaar_of_symmetrizeMeasure`: recovery of
  a shifted product decomposition $\mu = \lambda * m_K * E_{(0, g)}$ with $\lambda$ Gaussian on
  $\mathbb{R}^n$ from $\mu * \bar{\mu} = \gamma * m_K$.
* `Papers.arxiv_2304_00417.isSymmetricLCAGaussian_of_nonneg_charFun_piReal`: Feldman's
  nonnegative Heyde functional equation lemma on $\mathbb{R}^n$.

## Source correspondence

* Section 4 (`arXiv:2304.00417v1`, lines 579–603):
  `exists_gaussian_conv_subgroupHaar_of_symmetrizeMeasure`,
  `isSymmetricLCAGaussian_of_nonneg_charFun_piReal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal MeasureTheory NNReal Pointwise ProbabilityTheory Topology

namespace Papers.arxiv_2304_00417

/-! ### 1. Equivalence of `IsLCAGaussian` and `ProbabilityTheory.IsGaussian` on `Fin n → ℝ` -/

section PiRealGaussianBridge

private lemma coe_charPair_piRealDualEquiv {n : ℕ} (x ξ : Fin n → ℝ) :
    (charPair x (piRealDualEquiv n ξ) : ℂ) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ ξ : ℝ) : ℂ)) := by
  rw [charPair_piRealDualEquiv, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have hdot : (∑ i : Fin n, ξ i * x i) = x ⬝ᵥ ξ :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm (ξ i) (x i)
  rw [hdot]
  push_cast
  congr 1
  ring

private lemma lcaCharFun_piRealDualEquiv {n : ℕ} (μ : Measure (Fin n → ℝ)) (ξ : Fin n → ℝ) :
    lcaCharFun μ (piRealDualEquiv n ξ) =
      ∫ x : Fin n → ℝ, Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ ξ : ℝ) : ℂ)) ∂μ := by
  rw [lcaCharFun_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact coe_charPair_piRealDualEquiv x ξ

private lemma lcaCharFun_piRealDualEquiv_symm {n : ℕ} (μ : Measure (Fin n → ℝ))
    (y : DualGroup (Fin n → ℝ)) :
    lcaCharFun μ y =
      ∫ x : Fin n → ℝ,
        Complex.exp (2 * ↑Real.pi * Complex.I * ((x ⬝ᵥ (piRealDualEquiv n).symm y : ℝ) : ℂ))
          ∂μ := by
  conv_lhs => rw [← (piRealDualEquiv n).apply_symm_apply y]
  exact lcaCharFun_piRealDualEquiv μ ((piRealDualEquiv n).symm y)

private lemma global_quad_eq_of_parallelogram {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hpar : ∀ u v : E, g (u + v) + g (u - v) = 2 * g u + 2 * g v)
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hball : ∀ s ∈ ball (0 : E) 1, g s = B s s) :
    ∀ s : E, g s = B s s := by
  have hg0 : g 0 = 0 := by
    have h := hpar 0 0
    simp only [add_zero, sub_zero] at h
    linarith
  have hdouble : ∀ z : E, g ((2 : ℝ) • z) = 4 * g z := fun z ↦ by
    have h := hpar z z
    rw [sub_self, hg0, ← two_smul ℝ z] at h
    linarith
  have hpow : ∀ (k : ℕ) (z : E), g ((2 : ℝ) ^ k • z) = (4 : ℝ) ^ k * g z := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ', mul_smul, hdouble, ih, pow_succ']
      ring
  intro s
  obtain ⟨k, hk⟩ := exists_nat_gt ‖s‖
  have h2k_gt : ‖s‖ < (2 : ℝ) ^ k := hk.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let z : E := ((2 : ℝ) ^ k)⁻¹ • s
  have hz_mem : z ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2k_pos)]
    exact (inv_mul_lt_one₀ h2k_pos).mpr (by simpa [mul_comm] using h2k_gt)
  have hs_eq : s = (2 : ℝ) ^ k • z := by
    dsimp only [z]
    rw [smul_smul, mul_inv_cancel₀ h2k_pos.ne', one_smul]
  calc g s = g ((2 : ℝ) ^ k • z) := by rw [hs_eq]
    _ = (4 : ℝ) ^ k * g z := hpow k z
    _ = (4 : ℝ) ^ k * B z z := by rw [hball z hz_mem]
    _ = B ((2 : ℝ) ^ k • z) ((2 : ℝ) ^ k • z) := by
        simp only [map_smul, smul_apply, smul_eq_mul]
        rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]
        ring
    _ = B s s := by rw [← hs_eq]

private lemma continuous_quadForm_dual {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun y : DualGroup (Fin n → ℝ) ↦
      (piRealDualEquiv n).symm y ⬝ᵥ Q.mulVec ((piRealDualEquiv n).symm y)) := by
  unfold dotProduct Matrix.mulVec
  fun_prop

/-- **Equivalence of Parthasarathy LCA Gaussianity and `ProbabilityTheory.IsGaussian` on
$\mathbb{R}^n$**: a Borel probability measure `μ` on `Fin n → ℝ` satisfies `IsLCAGaussian μ` if and
only if it satisfies `ProbabilityTheory.IsGaussian μ`. -/
theorem isLCAGaussian_piReal_iff_isGaussian {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] :
    IsLCAGaussian μ ↔ ProbabilityTheory.IsGaussian μ := by
  classical
  refine ⟨fun ⟨_, x₀, φ, hcont, hnn, hpar, hcf⟩ ↦ ?_, fun hG ↦ ?_⟩
  · let g : (Fin n → ℝ) → ℝ := fun s ↦ φ (piRealDualEquiv n s)
    have hg_cont : ContinuousOn g (ball (0 : Fin n → ℝ) 1) :=
      (hcont.comp (piRealDualEquiv n).continuous).continuousOn
    have hg_nn : ∀ s ∈ ball (0 : Fin n → ℝ) 1, 0 ≤ g s := fun s _ ↦ hnn _
    have hg_par : ∀ u v : Fin n → ℝ, g (u + v) + g (u - v) = 2 * g u + 2 * g v := fun u v ↦ by
      dsimp only [g]
      rw [map_add, map_sub, hpar]
      ring
    have hg_par_ball : ∀ x y : Fin n → ℝ,
        x + y ∈ ball (0 : Fin n → ℝ) 1 → x - y ∈ ball (0 : Fin n → ℝ) 1 →
        x ∈ ball (0 : Fin n → ℝ) 1 → y ∈ ball (0 : Fin n → ℝ) 1 →
        g (x + y) + g (x - y) = 2 * g x + 2 * g y := fun x y _ _ _ _ ↦ hg_par x y
    obtain ⟨B, hB_psd, hB_ball⟩ :=
      PaperLib.ProbabilityTheory.exists_posSemidef_of_local_parallelogram
        zero_lt_one hg_cont hg_nn hg_par_ball
    have hg_eq : ∀ s : Fin n → ℝ, g s = B s s :=
      global_quad_eq_of_parallelogram hg_par hB_ball
    let Q : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of fun i j ↦ B (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
    have hB_dot : ∀ u v : Fin n → ℝ, u ⬝ᵥ Q.mulVec v = B u v := by
      intro u v
      have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : B u v = ∑ i : Fin n, u i * B (Pi.single i (1 : ℝ)) v := by
        conv_lhs => rw [hu]
        rw [map_sum]
        simp only [sum_apply, map_smul, smul_apply, smul_eq_mul]
      have h2 : ∀ i : Fin n, B (Pi.single i (1 : ℝ)) v = ∑ j : Fin n, v j * Q i j := by
        intro i
        conv_lhs => rw [hv]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, Q, Matrix.of_apply]
      rw [h1]
      simp_rw [h2, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hQ_psd : Q.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v ↦ ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, Q]
        exact hB_psd.isSymm.eq _ _
      · rw [star_trivial, hB_dot v v]
        exact hB_psd.nonneg v
    rw [PaperLib.ProbabilityTheory.isGaussian_pi_iff_fourier_dotProduct]
    refine ⟨x₀, Q, hQ_psd, fun s ↦ ?_⟩
    rw [← lcaCharFun_piRealDualEquiv, hcf (piRealDualEquiv n s),
      coe_charPair_piRealDualEquiv x₀ s]
    have hexp_eq : ((Real.exp (-φ (piRealDualEquiv n s)) : ℝ) : ℂ) =
        Complex.exp (-((s ⬝ᵥ Q.mulVec s : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      rw [show φ (piRealDualEquiv n s) = g s from rfl, hg_eq s, ← hB_dot s s]
    rw [hexp_eq, ← Complex.exp_add, ← sub_eq_add_neg]
  · obtain ⟨x₀, Q, hQ_psd, hcf⟩ :=
      (PaperLib.ProbabilityTheory.isGaussian_pi_iff_fourier_dotProduct μ).mp hG
    let φ : DualGroup (Fin n → ℝ) → ℝ := fun y ↦
      (piRealDualEquiv n).symm y ⬝ᵥ Q.mulVec ((piRealDualEquiv n).symm y)
    have hφ_cont : Continuous φ := continuous_quadForm_dual Q
    have hφ_nn : ∀ y : DualGroup (Fin n → ℝ), 0 ≤ φ y := fun y ↦ by
      dsimp only [φ]
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ_psd).2 ((piRealDualEquiv n).symm y)
    have hφ_par : ∀ u v : DualGroup (Fin n → ℝ), φ (u + v) + φ (u - v) = 2 * (φ u + φ v) := by
      intro u v
      dsimp only [φ]
      rw [map_add, map_sub]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub]
      ring
    refine ⟨inferInstance, x₀, φ, hφ_cont, hφ_nn, hφ_par, fun y ↦ ?_⟩
    rw [lcaCharFun_piRealDualEquiv_symm, hcf ((piRealDualEquiv n).symm y), sub_eq_add_neg,
      Complex.exp_add]
    have hy : y = piRealDualEquiv n ((piRealDualEquiv n).symm y) :=
      ((piRealDualEquiv n).apply_symm_apply y).symm
    have hpair : (charPair x₀ y : ℂ) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((x₀ ⬝ᵥ (piRealDualEquiv n).symm y : ℝ) : ℂ)) := by
      conv_lhs => rw [hy, coe_charPair_piRealDualEquiv]
    rw [hpair, Complex.ofReal_exp]
    simp [φ]

/-- **Equivalence of symmetric Parthasarathy LCA Gaussianity and centered reflection-invariant
`ProbabilityTheory.IsGaussian` on $\mathbb{R}^n$**. -/
theorem isSymmetricLCAGaussian_piReal_iff {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] :
    IsSymmetricLCAGaussian μ ↔ ProbabilityTheory.IsGaussian μ ∧ μ.IsNegInvariant := by
  refine ⟨fun hsym ↦ ?_, fun ⟨hG, hneg⟩ ↦ ?_⟩
  · have hG : ProbabilityTheory.IsGaussian μ :=
      (isLCAGaussian_piReal_iff_isGaussian μ).mp hsym.isLCAGaussian
    rcases hsym with ⟨_, φ, _, _, _, hcf⟩
    have hneg : μ.IsNegInvariant := by
      refine ⟨?_⟩
      change reflectMeasure μ = μ
      refine eq_of_lcaCharFun_eq (funext fun y ↦ ?_)
      rw [lcaCharFun_reflectMeasure, hcf y, Complex.conj_ofReal]
    exact ⟨hG, hneg⟩
  · obtain ⟨x₀, Q, hQ_psd, hcf⟩ :=
      (PaperLib.ProbabilityTheory.isGaussian_pi_iff_fourier_dotProduct μ).mp hG
    have him0 : ∀ y : DualGroup (Fin n → ℝ), (lcaCharFun μ y).im = 0 := fun y ↦ by
      have hconj : conj (lcaCharFun μ y) = lcaCharFun μ y := by
        rw [← lcaCharFun_reflectMeasure, reflectMeasure_def, ← Measure.neg_def, hneg.neg_eq_self]
      have him := congrArg Complex.im hconj
      rw [Complex.conj_im] at him
      linarith
    have hx0_zero : x₀ = 0 := by
      by_contra hne
      have hne_coord : ∃ i : Fin n, x₀ i ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hne (funext hnone)
      obtain ⟨i, hi⟩ := hne_coord
      let s : Fin n → ℝ := (1 / (4 * x₀ i)) • Pi.single i (1 : ℝ)
      have hdot : x₀ ⬝ᵥ s = 1 / 4 := by
        simp only [s, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]
        field_simp [hi]
      have him_s := him0 (piRealDualEquiv n s)
      rw [lcaCharFun_piRealDualEquiv, hcf s, sub_eq_add_neg, Complex.exp_add] at him_s
      have hre_factor : Complex.exp (-((s ⬝ᵥ Q.mulVec s : ℝ) : ℂ)) =
          ((Real.exp (-(s ⬝ᵥ Q.mulVec s)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]
        simp
      have him_arg :
          (Complex.exp (2 * ↑Real.pi * Complex.I * ((x₀ ⬝ᵥ s : ℝ) : ℂ))).re = 0 ∧
          (Complex.exp (2 * ↑Real.pi * Complex.I * ((x₀ ⬝ᵥ s : ℝ) : ℂ))).im = 1 := by
        have hrew : (2 * ↑Real.pi * Complex.I * ((x₀ ⬝ᵥ s : ℝ) : ℂ)) =
            (((2 * Real.pi * (x₀ ⬝ᵥ s) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [hrew, hdot, show (2 * Real.pi * (1 / 4 : ℝ)) = Real.pi / 2 by ring]
        exact ⟨by rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two],
          by rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two]⟩
      rw [hre_factor, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        him_arg.1, him_arg.2] at him_s
      simp only [mul_zero, zero_add, one_mul] at him_s
      exact (Real.exp_pos _).ne' him_s
    let φ : DualGroup (Fin n → ℝ) → ℝ := fun y ↦
      (piRealDualEquiv n).symm y ⬝ᵥ Q.mulVec ((piRealDualEquiv n).symm y)
    have hφ_cont : Continuous φ := continuous_quadForm_dual Q
    have hφ_nn : ∀ y : DualGroup (Fin n → ℝ), 0 ≤ φ y := fun y ↦ by
      dsimp only [φ]
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ_psd).2 ((piRealDualEquiv n).symm y)
    have hφ_par : ∀ u v : DualGroup (Fin n → ℝ), φ (u + v) + φ (u - v) = 2 * (φ u + φ v) := by
      intro u v
      dsimp only [φ]
      rw [map_add, map_sub]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub]
      ring
    refine ⟨inferInstance, φ, hφ_cont, hφ_nn, hφ_par, fun y ↦ ?_⟩
    rw [lcaCharFun_piRealDualEquiv_symm, hcf ((piRealDualEquiv n).symm y), hx0_zero]
    simp [φ, Complex.ofReal_exp]

end PiRealGaussianBridge

/-! ### 2. Product / Embedded Convolution Helpers on `E × G` -/

section ProductSubgroupHaar

/-- Embed a measure `γ` on `E` into the first coordinate factor `E × {0}` of `E × G`. -/
def embedFstMeasure (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    {E : Type*} [MeasurableSpace E] (γ : Measure E) : Measure (E × G) :=
  γ.map (fun x : E ↦ (x, (0 : G)))

lemma embedFstMeasure_def (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    {E : Type*} [MeasurableSpace E] (γ : Measure E) :
    embedFstMeasure G γ = γ.map (fun x : E ↦ (x, (0 : G))) := rfl

instance instIsFiniteMeasureEmbedFstMeasure (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    {E : Type*} [MeasurableSpace E] (γ : Measure E) [IsFiniteMeasure γ] :
    IsFiniteMeasure (embedFstMeasure G γ) :=
  Measure.isFiniteMeasure_map γ (fun x : E ↦ (x, (0 : G)))

instance instIsProbabilityMeasureEmbedFstMeasure (G : Type*) [AddCommGroup G] [MeasurableSpace G]
    {E : Type*} [MeasurableSpace E] (γ : Measure E) [IsProbabilityMeasure γ] :
    IsProbabilityMeasure (embedFstMeasure G γ) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_id.prodMk (measurable_const (a := (0 : G)))).aemeasurable).mpr inferInstance

/-- Characteristic function of `embedFstMeasure G γ` evaluates `lcaCharFun γ` at the first
component of `dualProdEquiv E G`. -/
@[simp, grind =]
theorem lcaCharFun_embedFstMeasure {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [MeasurableSpace E] [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace (E × G)] (γ : Measure E) (χ : DualGroup (E × G)) :
    lcaCharFun (embedFstMeasure G γ) χ = lcaCharFun γ (dualProdEquiv E G χ).1 := by
  have hmap := integral_map (μ := γ) (φ := fun x : E ↦ (x, (0 : G)))
    (measurable_id.prodMk (measurable_const (a := (0 : G)))).aemeasurable
    (f := fun p : E × G ↦ (charPair p χ : ℂ))
    (continuous_subtype_val.comp (continuous_charPair_left χ)).aestronglyMeasurable
  rw [embedFstMeasure_def, lcaCharFun_def, hmap, lcaCharFun_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [charPair_fst_dualProdEquiv]

/-- Compactness of `{0} × K` in `E × G` for a compact subgroup `K ≤ G`. -/
theorem isCompact_bot_prod {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [AddCommGroup G] [TopologicalSpace G] {K : AddSubgroup G} (hK : IsCompact (K : Set G)) :
    IsCompact (((⊥ : AddSubgroup E).prod K : AddSubgroup (E × G)) : Set (E × G)) := by
  have heq : (((⊥ : AddSubgroup E).prod K : AddSubgroup (E × G)) : Set (E × G)) =
      (fun g : G ↦ ((0 : E), g)) '' (K : Set G) := by
    ext ⟨x, g⟩
    simp only [SetLike.mem_coe, AddSubgroup.mem_prod, AddSubgroup.mem_bot, Set.mem_image]
    constructor
    · rintro ⟨rfl, hg⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g', hg', heq⟩
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨rfl, hg'⟩
  rw [heq]
  exact hK.image (continuous_const.prodMk continuous_id)

instance instCompactSpaceBotProd {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [AddCommGroup G] [TopologicalSpace G] (K : AddSubgroup G) [CompactSpace K] :
    CompactSpace ↥((⊥ : AddSubgroup E).prod K) :=
  isCompact_iff_compactSpace.mp
    (isCompact_bot_prod (isCompact_iff_compactSpace.mpr inferInstance))

/-- Identification of the embedded convolution $\gamma * m_{\{0\} \times K}$ with the product
measure $\gamma \times m_K$ on $E \times G$. -/
theorem embedFstMeasure_conv_subgroupHaar_bot_prod {E G : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyCompactSpace E] [T2Space E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (γ : Measure E) [IsFiniteMeasure γ] (K : AddSubgroup G) [CompactSpace K] :
    embedFstMeasure G γ ∗ subgroupHaar ((⊥ : AddSubgroup E).prod K) =
      γ.prod (subgroupHaar K) := by
  refine eq_of_lcaCharFun_eq (funext fun χ ↦ ?_)
  obtain ⟨⟨s, h⟩, rfl⟩ := (dualProdEquiv E G).symm.surjective χ
  have hann : (dualProdEquiv E G).symm (s, h) ∈ annihilatorDual ((⊥ : AddSubgroup E).prod K) ↔
      h ∈ annihilatorDual K := by
    simp only [mem_annihilatorDual, AddSubgroup.mem_prod, AddSubgroup.mem_bot, Prod.forall,
      charPair_dualProdEquiv_symm]
    refine ⟨fun H k hk ↦ ?_, fun H x k ⟨hx, hk⟩ ↦ ?_⟩
    · have h1 := H 0 k ⟨rfl, hk⟩
      simpa using h1
    · rw [hx, charPair_zero_left, one_mul]
      exact H k hk
  rw [lcaCharFun_conv, lcaCharFun_embedFstMeasure, (dualProdEquiv E G).apply_symm_apply,
    lcaCharFun_prod]
  dsimp only
  by_cases hh : h ∈ annihilatorDual K
  · rw [(lcaCharFun_subgroupHaar ((⊥ : AddSubgroup E).prod K) _).1 (hann.mpr hh),
      (lcaCharFun_subgroupHaar K h).1 hh]
  · rw [(lcaCharFun_subgroupHaar ((⊥ : AddSubgroup E).prod K) _).2 (mt hann.mp hh),
      (lcaCharFun_subgroupHaar K h).2 hh]

end ProductSubgroupHaar

/-! ### 3. Lemma 4.2: Recovery of Shifted Product $\lambda * m_K * E_{(0, g)}$ -/

section Lemma42

private lemma map_continuousAddMonoidHom_conv {X Z : Type*} [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [AddCommGroup Z] [TopologicalSpace Z]
    [IsTopologicalAddGroup Z] [LocallyCompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] (f : X →+ Z) (hf : Continuous f)
    (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    (μ₁ ∗ μ₂).map f = (μ₁.map f) ∗ (μ₂.map f) := by
  refine eq_of_lcaCharFun_eq (funext fun z ↦ ?_)
  rw [lcaCharFun_conv, lcaCharFun_map_continuousAddMonoidHom f hf,
    lcaCharFun_map_continuousAddMonoidHom f hf, lcaCharFun_map_continuousAddMonoidHom f hf,
    lcaCharFun_conv]

private lemma map_continuousAddMonoidHom_symmetrizeMeasure {X Z : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [AddCommGroup Z]
    [TopologicalSpace Z] [IsTopologicalAddGroup Z] [LocallyCompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] (f : X →+ Z)
    (hf : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] :
    (symmetrizeMeasure μ).map f = symmetrizeMeasure (μ.map f) := by
  rw [symmetrizeMeasure_def, symmetrizeMeasure_def, map_continuousAddMonoidHom_conv f hf]
  congr 1
  rw [reflectMeasure_def, reflectMeasure_def,
    Measure.map_map hf.measurable continuous_neg.measurable,
    Measure.map_map continuous_neg.measurable hf.measurable]
  congr 1
  ext x
  exact map_neg f x

private lemma map_fst_symmetrizeMeasure {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure (E × G)) [IsFiniteMeasure μ] :
    (symmetrizeMeasure μ).map Prod.fst = symmetrizeMeasure (μ.map Prod.fst) :=
  map_continuousAddMonoidHom_symmetrizeMeasure (AddMonoidHom.fst E G) continuous_fst μ

private lemma map_snd_symmetrizeMeasure {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure (E × G)) [IsFiniteMeasure μ] :
    (symmetrizeMeasure μ).map Prod.snd = symmetrizeMeasure (μ.map Prod.snd) :=
  map_continuousAddMonoidHom_symmetrizeMeasure (AddMonoidHom.snd E G) continuous_snd μ

private lemma lcaCharFun_map_fst {E G : Type*} [AddCommGroup E] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace (E × G)] (μ : Measure (E × G)) (s : DualGroup E) :
    lcaCharFun (μ.map Prod.fst) s = lcaCharFun μ ((dualProdEquiv E G).symm (s, 0)) := by
  have hmap := integral_map (μ := μ) continuous_fst.measurable.aemeasurable
    (f := fun x : E ↦ (charPair x s : ℂ))
    (continuous_subtype_val.comp (continuous_charPair_left s)).aestronglyMeasurable
  rw [lcaCharFun_def, hmap, lcaCharFun_def]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  rw [charPair_dualProdEquiv_symm, charPair_zero_right, mul_one]

/-- **Lemma 4.2 (`\label{le21.1}`, product form)**: if a Borel probability measure `μ` on
`(Fin n → ℝ) × G` satisfies `symmetrizeMeasure μ = γ.prod (subgroupHaar K)` where `γ` is a
symmetric Gaussian distribution on `Fin n → ℝ` and `K ≤ G` is compact, then there exist a
Gaussian probability measure `lam` on `Fin n → ℝ` and `g : G` such that
`μ = (lam.prod (subgroupHaar K)) ∗ Measure.dirac (0, g)`. -/
theorem exists_gaussian_prod_subgroupHaar_conv_dirac_of_symmetrizeMeasure {n : ℕ}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (K : AddSubgroup G) [CompactSpace K]
    (μ : Measure ((Fin n → ℝ) × G)) [IsProbabilityMeasure μ]
    {γ : Measure (Fin n → ℝ)} (hγ : IsSymmetricLCAGaussian γ) :
    symmetrizeMeasure μ = γ.prod (subgroupHaar K) →
      ∃ (lam : Measure (Fin n → ℝ)) (g : G),
        IsProbabilityMeasure lam ∧ IsLCAGaussian lam ∧ ProbabilityTheory.IsGaussian lam ∧
        μ = (lam.prod (subgroupHaar K)) ∗ Measure.dirac ((0 : Fin n → ℝ), g) := by
  intro hsym
  have _ : IsProbabilityMeasure γ := hγ.1
  have hγ_gauss : ProbabilityTheory.IsGaussian γ :=
    (isLCAGaussian_piReal_iff_isGaussian γ).mp hγ.isLCAGaussian
  have hsym_snd : symmetrizeMeasure (μ.map Prod.snd) = subgroupHaar K := by
    have hmap := congrArg (Measure.map Prod.snd) hsym
    rw [← map_snd_symmetrizeMeasure μ, hmap, Measure.map_snd_prod, measure_univ, one_smul]
  have _ : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff continuous_snd.measurable.aemeasurable).mpr inferInstance
  obtain ⟨g, hg⟩ := exists_eq_subgroupHaar_conv_dirac K (μ.map Prod.snd) hsym_snd
  let μ' : Measure ((Fin n → ℝ) × G) := μ ∗ Measure.dirac ((0 : Fin n → ℝ), -g)
  have _ : IsProbabilityMeasure μ' := inferInstance
  have hμ'_snd : μ'.map Prod.snd = subgroupHaar K := by
    refine eq_of_lcaCharFun_eq (funext fun h ↦ ?_)
    have hdirac_snd : (Measure.dirac ((0 : Fin n → ℝ), -g)).map Prod.snd = Measure.dirac (-g) :=
      Measure.map_dirac' continuous_snd.measurable _
    have hconv_snd : μ'.map Prod.snd = (μ.map Prod.snd) ∗ Measure.dirac (-g) := by
      dsimp only [μ']
      change (μ ∗ Measure.dirac ((0 : Fin n → ℝ), -g)).map (AddMonoidHom.snd (Fin n → ℝ) G) = _
      rw [map_continuousAddMonoidHom_conv (AddMonoidHom.snd (Fin n → ℝ) G) continuous_snd,
        ← hdirac_snd]
      rfl
    rw [hconv_snd, hg, lcaCharFun_conv, lcaCharFun_conv, lcaCharFun_dirac, lcaCharFun_dirac,
      mul_assoc, ← Circle.coe_mul, charPair_neg_left, mul_inv_cancel, Circle.coe_one, mul_one]
  have hK_closed : IsClosed (K : Set G) :=
    (Subtype.range_coe (s := (K : Set G)) ▸ isCompact_range continuous_subtype_val).isClosed
  have hK_meas : MeasurableSet (K : Set G) := hK_closed.measurableSet
  have hmK_compl : (subgroupHaar K) (K : Set G)ᶜ = 0 := by
    rw [subgroupHaar_def,
      Measure.map_apply (f := (K.subtype : K → G)) continuous_subtype_val.measurable hK_meas.compl]
    have hempty : K.subtype ⁻¹' (K : Set G)ᶜ = ∅ := by ext k; simp
    rw [hempty, measure_empty]
  have haeK : ∀ᵐ p : (Fin n → ℝ) × G ∂μ', p.2 ∈ K := by
    rw [ae_iff]
    have hpre : {p : (Fin n → ℝ) × G | p.2 ∉ K} = Prod.snd ⁻¹' (K : Set G)ᶜ := rfl
    rw [hpre, ← Measure.map_apply continuous_snd.measurable hK_meas.compl, hμ'_snd]
    exact hmK_compl
  have hsym_μ' : symmetrizeMeasure μ' = γ.prod (subgroupHaar K) := by
    rw [← hsym]
    refine eq_of_lcaCharFun_eq (funext fun χ ↦ ?_)
    dsimp only [μ']
    rw [lcaCharFun_symmetrizeMeasure, lcaCharFun_symmetrizeMeasure, lcaCharFun_conv,
      lcaCharFun_dirac, norm_mul, Circle.norm_coe, mul_one]
  let lam : Measure (Fin n → ℝ) := μ'.map Prod.fst
  have hprob_lam : IsProbabilityMeasure lam :=
    (Measure.isProbabilityMeasure_map_iff continuous_fst.measurable.aemeasurable).mpr inferInstance
  have hsym_lam : symmetrizeMeasure lam = γ := by
    dsimp only [lam]
    rw [← map_fst_symmetrizeMeasure μ', hsym_μ', Measure.map_fst_prod, measure_univ, one_smul]
  have hlam_gauss : ProbabilityTheory.IsGaussian lam := by
    have hG_sym : ProbabilityTheory.IsGaussian (lam ∗ reflectMeasure lam) := by
      rw [← symmetrizeMeasure_def, hsym_lam]
      exact hγ_gauss
    exact PaperLib.ProbabilityTheory.IsGaussian.of_conv_left hG_sym
  have hlam_lca : IsLCAGaussian lam :=
    (isLCAGaussian_piReal_iff_isGaussian lam).mpr hlam_gauss
  have hμ'_eq : μ' = lam.prod (subgroupHaar K) := by
    refine eq_of_lcaCharFun_eq (funext fun χ ↦ ?_)
    obtain ⟨⟨s, h⟩, rfl⟩ := (dualProdEquiv (Fin n → ℝ) G).symm.surjective χ
    rw [lcaCharFun_prod]
    dsimp only
    by_cases hh : h ∈ annihilatorDual K
    · rw [(lcaCharFun_subgroupHaar K h).1 hh, mul_one, lcaCharFun_def]
      have hcongr : ∀ᵐ p : (Fin n → ℝ) × G ∂μ',
          (charPair p ((dualProdEquiv (Fin n → ℝ) G).symm (s, h)) : ℂ) =
            (charPair p ((dualProdEquiv (Fin n → ℝ) G).symm (s, 0)) : ℂ) :=
        haeK.mono fun p hp ↦ by
          rw [charPair_dualProdEquiv_symm, charPair_dualProdEquiv_symm, hh p.2 hp,
            charPair_zero_right]
      rw [integral_congr_ae hcongr, ← lcaCharFun_def, ← lcaCharFun_map_fst]
    · rw [(lcaCharFun_subgroupHaar K h).2 hh, mul_zero]
      have hsq : ((‖lcaCharFun μ' ((dualProdEquiv (Fin n → ℝ) G).symm (s, h))‖ ^ 2 : ℝ) : ℂ) =
          0 := by
        rw [← lcaCharFun_symmetrizeMeasure, hsym_μ', lcaCharFun_prod,
          (lcaCharFun_subgroupHaar K h).2 hh, mul_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hsq))
  have hμ_eq : μ = (lam.prod (subgroupHaar K)) ∗ Measure.dirac ((0 : Fin n → ℝ), g) := by
    rw [← hμ'_eq]
    refine eq_of_lcaCharFun_eq (funext fun χ ↦ ?_)
    dsimp only [μ']
    rw [lcaCharFun_conv, lcaCharFun_conv, lcaCharFun_dirac, lcaCharFun_dirac,
      mul_assoc, ← Circle.coe_mul, ← charPair_add_left, Prod.mk_add_mk, add_zero, neg_add_cancel,
      Prod.mk_zero_zero, charPair_zero_left, Circle.coe_one, mul_one]
  exact ⟨lam, g, hprob_lam, hlam_lca, hlam_gauss, hμ_eq⟩

/-- **Lemma 4.2 (`\label{le21.1}`, Feldman convolution form)**: if a Borel probability measure `μ`
on `(Fin n → ℝ) × G` satisfies
`symmetrizeMeasure μ = embedFstMeasure G γ ∗ subgroupHaar ((⊥ : AddSubgroup (Fin n → ℝ)).prod K)`
where `γ` is a symmetric Gaussian distribution on `Fin n → ℝ` and `K ≤ G` is compact, then there
exist a Gaussian probability measure `lam` on `Fin n → ℝ` and `g : G` such that
`μ = (embedFstMeasure G lam ∗ subgroupHaar ((⊥ : AddSubgroup (Fin n → ℝ)).prod K)) ∗
  Measure.dirac (0, g)`. -/
theorem exists_gaussian_conv_subgroupHaar_of_symmetrizeMeasure {n : ℕ}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (K : AddSubgroup G) [CompactSpace K]
    (μ : Measure ((Fin n → ℝ) × G)) [IsProbabilityMeasure μ]
    {γ : Measure (Fin n → ℝ)} (hγ : IsSymmetricLCAGaussian γ) :
    symmetrizeMeasure μ =
        embedFstMeasure G γ ∗ subgroupHaar ((⊥ : AddSubgroup (Fin n → ℝ)).prod K) →
      ∃ (lam : Measure (Fin n → ℝ)) (g : G),
        IsProbabilityMeasure lam ∧ IsLCAGaussian lam ∧ ProbabilityTheory.IsGaussian lam ∧
        μ = (embedFstMeasure G lam ∗ subgroupHaar ((⊥ : AddSubgroup (Fin n → ℝ)).prod K)) ∗
          Measure.dirac ((0 : Fin n → ℝ), g) := by
  have _ : IsProbabilityMeasure γ := hγ.1
  rw [embedFstMeasure_conv_subgroupHaar_bot_prod]
  intro hsym
  obtain ⟨lam, g, hprob_lam, hlam_lca, hlam_gauss, hμ_eq⟩ :=
    exists_gaussian_prod_subgroupHaar_conv_dirac_of_symmetrizeMeasure K μ hγ hsym
  refine ⟨lam, g, hprob_lam, hlam_lca, hlam_gauss, ?_⟩
  rwa [embedFstMeasure_conv_subgroupHaar_bot_prod]

end Lemma42

/-! ### 4. Lemma 4.4: Feldman's Nonnegative Heyde Lemma on `Fin n → ℝ` -/

section Lemma44

/-- **Lemma 4.4**: let `α : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ)` be a topological
automorphism such that `x ↦ x + α x` is a topological automorphism (`IsTopAut`), and let `γ₁, γ₂`
be Borel probability measures on `Fin n → ℝ` whose `lcaCharFun` are everywhere real and nonnegative
and satisfy `CharFunFunctionalEq α γ₁ γ₂`. Then both `γ₁` and `γ₂` are symmetric Gaussian
distributions (`IsSymmetricLCAGaussian`, equivalently `ProbabilityTheory.IsGaussian` and
`IsNegInvariant`). -/
theorem isSymmetricLCAGaussian_of_nonneg_charFun_piReal {n : ℕ}
    {α : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ)} (hIα : IsTopAut (fun x : Fin n → ℝ ↦ x + α x))
    {γ₁ γ₂ : Measure (Fin n → ℝ)} [IsProbabilityMeasure γ₁] [IsProbabilityMeasure γ₂]
    (hnn₁ : ∀ y : DualGroup (Fin n → ℝ),
      (lcaCharFun γ₁ y).im = 0 ∧ 0 ≤ (lcaCharFun γ₁ y).re)
    (hnn₂ : ∀ y : DualGroup (Fin n → ℝ),
      (lcaCharFun γ₂ y).im = 0 ∧ 0 ≤ (lcaCharFun γ₂ y).re)
    (hheyde : CharFunFunctionalEq α γ₁ γ₂) :
    IsSymmetricLCAGaussian γ₁ ∧ IsSymmetricLCAGaussian γ₂ ∧
      ProbabilityTheory.IsGaussian γ₁ ∧ ProbabilityTheory.IsGaussian γ₂ ∧
      γ₁.IsNegInvariant ∧ γ₂.IsNegInvariant := by
  let β : (Fin n → ℝ) ≃ₜ+ (Fin n → ℝ) :=
    ((piRealDualEquiv n).trans (adjointAut α)).trans (piRealDualEquiv n).symm
  let αDual : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv β
  have hβ_eq : ∀ s : Fin n → ℝ,
      piRealDualEquiv n (αDual s) = adjointAut α (piRealDualEquiv n s) := fun s ↦ by
    change piRealDualEquiv n (PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv β s) =
      adjointAut α (piRealDualEquiv n s)
    rw [PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv_apply]
    simp [β]
  have hαDual : ∀ x s : Fin n → ℝ, α x ⬝ᵥ s = x ⬝ᵥ αDual s := by
    intro x s
    by_contra hne
    let d : ℝ := α x ⬝ᵥ s - x ⬝ᵥ αDual s
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
    let t : ℝ := (2 * d)⁻¹
    have hαL : α (t • x) = t • α x := by
      simpa only [PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv_apply] using
        (PaperLib.ContinuousAddEquiv.toContinuousLinearEquiv α).map_smul t x
    have hchar_eq : charPair (α (t • x)) (piRealDualEquiv n s) =
        charPair (t • x) (piRealDualEquiv n (αDual s)) := by
      rw [hβ_eq s, charPair_adjointAut]
    have hdot_sum (a b : Fin n → ℝ) : (∑ i : Fin n, b i * a i) = a ⬝ᵥ b :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hadd_eq : ((α (t • x) ⬝ᵥ s : ℝ) : AddCircle (1 : ℝ)) =
        ((t • x ⬝ᵥ αDual s : ℝ) : AddCircle (1 : ℝ)) := by
      apply AddCircle.injective_toCircle one_ne_zero
      simpa only [charPair_piRealDualEquiv, hdot_sum] using hchar_eq
    have hd_zero : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have hhalf : (1 / 2 : ℝ) = α (t • x) ⬝ᵥ s - (t • x) ⬝ᵥ αDual s := by
        rw [hαL, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        dsimp only [t, d]
        field_simp [hd_ne]
      rw [hhalf, QuotientAddGroup.mk_sub, hadd_eq, sub_self]
    have hcirc : (AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = 1 := by
      rw [hd_zero, AddCircle.toCircle_zero, Circle.coe_one]
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show ((2 * Real.pi / 1 * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
        push_cast; ring,
      Complex.exp_pi_mul_I] at hcirc
    norm_num at hcirc
  have hIα_bij : Function.Bijective (fun x : Fin n → ℝ ↦ x + α x) := by
    rw [← hIα.coe_equiv]
    exact hIα.equiv.bijective
  obtain ⟨hG₁, hG₂, hneg₁, hneg₂⟩ :=
    PaperLib.ProbabilityTheory.isGaussian_and_isNegInvariant_of_nonneg_fourier_heyde_pi
      hIα_bij hαDual
      (fun s ↦ by
        rw [← lcaCharFun_piRealDualEquiv]
        exact hnn₁ (piRealDualEquiv n s))
      (fun s ↦ by
        rw [← lcaCharFun_piRealDualEquiv]
        exact hnn₂ (piRealDualEquiv n s))
      (fun u v ↦ by
        have h1 := hheyde (piRealDualEquiv n u) (piRealDualEquiv n v)
        simp only [← map_add, ← map_sub, ← hβ_eq v, lcaCharFun_piRealDualEquiv] at h1
        exact h1)
  exact ⟨(isSymmetricLCAGaussian_piReal_iff γ₁).mpr ⟨hG₁, hneg₁⟩,
    (isSymmetricLCAGaussian_piReal_iff γ₂).mpr ⟨hG₂, hneg₂⟩, hG₁, hG₂, hneg₁, hneg₂⟩

end Lemma44

end Papers.arxiv_2304_00417
