module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Pesenson, "Exact positive cubature
   formulas via generalized sampling on combinatorial graphs", arXiv:2307.14610,
   https://arxiv.org/abs/2307.14610. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14610.GraphSignals
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Spectral Poincaré Inequalities on Finite Graphs and Hilbert Frames

This module formalizes Section 3 and Section 7 of Isaac
Pesenson's paper *Exact positive cubature formulas via generalized sampling on combinatorial
graphs* (`arXiv:2307.14610`):

1. **Abstract Hilbert-space spectral Poincaré lemma** (Lemma 3.2, proved in
   Section 7.1): for a bounded linear operator `T : H →L[ℂ] H` with an
   orthonormal Hilbert basis `{φ_k}` (`b : HilbertBasis ι ℂ H`, no finiteness restriction on `ι`)
   and real eigenvalues `μ` satisfying `μ i₀ = 0` and `0 ≤ λ₁ ≤ μ i` for all `i ≠ i₀`, any
   `f ⊥ ψ` (`ψ ≠ 0`) satisfies `λ₁^2 * (‖⟪ψ, φ_{i₀}⟫‖^2 / ‖ψ‖^2) * ‖f‖^2 ≤ ‖T f‖^2`.
2. **Graph spectral gap and Poincaré inequalities**: the first nonzero Laplacian eigenvalue
   `WeightedGraph.firstNonzeroEigenvalue` ($\lambda_1 > 0$ for connected graphs with $|V| > 1$),
   the Poincaré ratio `poincareRatio G ψ` ($\theta$), Theorem 3.1 (Eq. (3.1),
   `WeightedGraph.norm_sq_le_of_inner_eq_zero`), Corollary 3.1
   (`WeightedGraph.norm_sub_proj_sq_le`), the elementary quadratic inequality (Eq. (3.6),
   `norm_sq_le_one_add_mul_sub_sq`), and Theorem 3.3 (Eq. (3.5),
   `WeightedGraph.norm_sq_le_gradNorm_sq_add_inner_sq`).
3. **Hilbert frames and Parseval frames** (Section 7.2): `IsHilbertFrame`, `IsParsevalFrame`
   (reusing `InnerProductSpace.IsHilbertFrame` and `InnerProductSpace.IsParsevalFrame` for
   arbitrary index types `ι`), dual-frame and Parseval reconstruction formulas
   (`IsHilbertFrame.hasSum_dual_inner_smul_eq`, `IsParsevalFrame.hasSum_inner_smul_eq`,
   `IsParsevalFrame.tsum_inner_smul_eq`, `IsParsevalFrame.sum_inner_smul_eq`), and the canonical
   three-vector Parseval frame in `EuclideanSpace ℝ (Fin 2)` with angles `2π / 3` and lengths
   `√(2 / 3)`.

## Main declarations

- `Papers.arxiv_2307_14610.spectral_poincare_orth_of_eigenbasis`: Lemma 3.2,
  spectral Poincaré inequality in a Hilbert space with an orthonormal Hilbert basis.
- `Papers.arxiv_2307_14610.WeightedGraph.firstNonzeroEigenvalue`,
  `Papers.arxiv_2307_14610.WeightedGraph.firstNonzeroEigenvalue_pos`: first nonzero eigenvalue
  $\lambda_1(G)$ of the weighted Laplacian and its positivity on connected graphs with $|V| > 1$.
- `Papers.arxiv_2307_14610.poincareRatio`: the Poincaré constant
  $\theta = \|\psi\|^2 / |\langle \varphi_0, \psi \rangle|^2$.
- `Papers.arxiv_2307_14610.WeightedGraph.norm_sq_le_of_inner_eq_zero`: Theorem 3.1.
- `Papers.arxiv_2307_14610.WeightedGraph.norm_sub_proj_sq_le`: Corollary 3.1.
- `Papers.arxiv_2307_14610.WeightedGraph.norm_sq_le_gradNorm_sq_add_inner_sq`: Theorem 3.3.
- `Papers.arxiv_2307_14610.IsHilbertFrame`, `Papers.arxiv_2307_14610.IsParsevalFrame`,
  `Papers.arxiv_2307_14610.mercedesBenzFrame`,
  `Papers.arxiv_2307_14610.isParsevalFrame_mercedesBenzFrame`: Hilbert frames, Parseval frames,
  and the three-vector Parseval frame in $\mathbb{R}^2$.

## Source correspondence

- Section 3 and Section 7.1:
  - Lemma 3.2: `spectral_poincare_orth_of_eigenbasis`.
  - Theorem 3.1: `WeightedGraph.norm_sq_le_of_inner_eq_zero`.
  - Corollary 3.1: `WeightedGraph.norm_sub_proj_sq_le`.
  - Eq. (3.6): `norm_sq_le_one_add_mul_sub_sq`.
  - Theorem 3.3: `WeightedGraph.norm_sq_le_gradNorm_sq_add_inner_sq`.
- Section 7.2:
  - Hilbert frame definition and Parseval frame: `IsHilbertFrame`, `IsParsevalFrame`,
    `IsHilbertFrame.hasSum_dual_inner_smul_eq`, `IsParsevalFrame.hasSum_inner_smul_eq`,
    `IsParsevalFrame.tsum_inner_smul_eq`, `IsParsevalFrame.sum_inner_smul_eq`.
  - Three-vector Parseval frame in $\mathbb{R}^2$: `mercedesBenzFrame`,
    `isParsevalFrame_mercedesBenzFrame`.

## Formalization Notes

- In Section 3 (`main.tex` line 166), the paper writes $\Psi(f) = \langle \psi, f \rangle$ with
  $\langle f, g \rangle = \sum_v f(v) \overline{g(v)}$, while simultaneously treating $\Psi$ as a
  $\mathbb{C}$-linear functional in Corollary 3.1, Section 6 (`f_j = \langle f,
  \zeta_j \rangle`), and Section 7.1 (`0 = \Psi(f) = c_0(f) \Psi(\varphi_0) + \sum_{k \ge 1}
  c_k(f) \Psi(\varphi_k)`). Under Mathlib's convention where `⟪f, ψ⟫_ℂ = ∑ v, ψ v * star (f v)` is
  conjugate-linear in `f` and linear in `ψ`, `⟪ψ, f⟫_ℂ = ∑ v, f v * star (ψ v)` is the
  $\mathbb{C}$-linear functional in `f` (matching `TauCeti.analysisMap`). All results are
  formalized with the $\mathbb{C}$-linear functional `f ↦ ⟪ψ, f⟫_ℂ`.
- In Lemma 3.2 (`main.tex` line 211), Eq. (3.4) prints $\lambda_1$ instead of $\lambda_1^2$,
  whereas the Appendix proof (`main.tex` line 725) derives $\lambda_1^2$ and `main.tex` line 221
  applies the lemma to $L^{1/2}$ with eigenvalues $\lambda_k^{1/2}$. Formalized with `lam1 ^ 2`.
-/

public section

open scoped InnerProductSpace Real lp ComplexConjugate
open ContinuousLinearMap

namespace Papers.arxiv_2307_14610

/-! ### Abstract Spectral Poincaré Inequality (Lemma 3.2 / Appendix 7.1) -/

section AbstractSpectralPoincare

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma hilbertBasis_repr_apply_of_eigenbasis (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    {μ : ι → ℝ} (hT : ∀ i : ι, T (b i) = (μ i : ℂ) • b i) (f : H) (i : ι) :
    b.repr (T f) i = (μ i : ℂ) * b.repr f i := by
  classical
  rw [b.repr_apply_apply]
  have hTf : HasSum (fun j : ι ↦ T (b.repr f j • b j)) (T f) :=
    (b.hasSum_repr f).map T T.continuous
  have hinner : HasSum (fun j : ι ↦ ⟪b i, T (b.repr f j • b j)⟫_ℂ) ⟪b i, T f⟫_ℂ :=
    hTf.map (innerSL ℂ (b i)) (innerSL ℂ (b i)).continuous
  have hterm : (fun j : ι ↦ ⟪b i, T (b.repr f j • b j)⟫_ℂ) =
      fun j : ι ↦ if j = i then (μ i : ℂ) * b.repr f i else 0 := by
    ext j
    rw [T.map_smul, hT j, inner_smul_right, inner_smul_right]
    by_cases hij : j = i
    · subst hij
      simp [b.orthonormal.1 j, mul_comm]
    · simp [hij, b.orthonormal.2 (Ne.symm hij)]
  rw [hterm] at hinner
  exact hinner.unique (hasSum_ite_eq i ((μ i : ℂ) * b.repr f i))

private lemma tsum_norm_sq_repr (b : HilbertBasis ι ℂ H) (x : H) :
    Summable (fun i : ι ↦ ‖b.repr x i‖ ^ 2) ∧ ∑' i : ι, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
  have hs_c : Summable (fun i : ι ↦ ⟪b.repr x i, b.repr x i⟫_ℂ) :=
    lp.summable_inner (𝕜 := ℂ) (b.repr x) (b.repr x)
  have hterm_re : ∀ i : ι, RCLike.reCLM ⟪b.repr x i, b.repr x i⟫_ℂ = ‖b.repr x i‖ ^ 2 := fun i ↦
    (norm_sq_eq_re_inner (𝕜 := ℂ) (b.repr x i)).symm
  have hs : Summable (fun i : ι ↦ ‖b.repr x i‖ ^ 2) :=
    (hs_c.hasSum.map RCLike.reCLM RCLike.reCLM.continuous).summable.congr hterm_re
  have hsum : ∑' i : ι, ‖b.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner := lp.inner_eq_tsum (𝕜 := ℂ) (b.repr x) (b.repr x)
    have hre := congrArg RCLike.reCLM hinner
    rw [b.repr.inner_map_map, RCLike.reCLM.map_tsum hs_c] at hre
    have hlhs : RCLike.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hlhs] at hre
    rw [hre]
    exact tsum_congr fun i ↦ (hterm_re i).symm
  exact ⟨hs, hsum⟩

/-- **Lemma 3.2 (Eq. (3.4), proved in Section 7.1)**:
Let `T : H →L[ℂ] H` be a bounded linear operator on a Hilbert space `H` with an orthonormal
Hilbert basis `b : HilbertBasis ι ℂ H` (for an arbitrary, possibly countably infinite index type
`ι`) and real eigenvalues `μ : ι → ℝ` satisfying `μ i₀ = 0` and `0 ≤ λ₁ ≤ μ i` for all `i ≠ i₀`.
If `ψ ∈ H` is nonzero and `f ∈ H` satisfies `⟪ψ, f⟫_ℂ = 0`, then
`λ₁ ^ 2 * (‖⟪ψ, b i₀⟫_ℂ‖ ^ 2 / ‖ψ‖ ^ 2) * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2`.
(Applying this to `T = L^{1/2}` with eigenvalues `√λ_k` yields Theorem 3.1.) -/
theorem spectral_poincare_orth_of_eigenbasis (T : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    {μ : ι → ℝ} (hT : ∀ i : ι, T (b i) = (μ i : ℂ) • b i)
    {i₀ : ι} (hμ₀ : μ i₀ = 0) {lam1 : ℝ} (hlam1_nonneg : 0 ≤ lam1)
    (hlam1 : ∀ i : ι, i ≠ i₀ → lam1 ≤ μ i)
    {ψ : H} (hψ : ψ ≠ 0) {f : H} (hfψ : ⟪ψ, f⟫_ℂ = 0) :
    lam1 ^ 2 * (‖⟪ψ, b i₀⟫_ℂ‖ ^ 2 / ‖ψ‖ ^ 2) * ‖f‖ ^ 2 ≤ ‖T f‖ ^ 2 := by
  classical
  have hψ_sq_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  obtain ⟨hs_f, hnorm_f⟩ := tsum_norm_sq_repr b f
  obtain ⟨hs_ψ, hnorm_ψ⟩ := tsum_norm_sq_repr b ψ
  obtain ⟨hs_Tf, hnorm_Tf⟩ := tsum_norm_sq_repr b (T f)
  have hs_inner : Summable (fun i : ι ↦ star (b.repr ψ i) * b.repr f i) := by
    simpa [RCLike.inner_apply, mul_comm] using lp.summable_inner (𝕜 := ℂ) (b.repr ψ) (b.repr f)
  let tail : Type _ := {i : ι // i ≠ i₀}
  have hs_f_tail : Summable (fun i : tail ↦ ‖b.repr f i.1‖ ^ 2) :=
    hs_f.subtype _
  have hs_ψ_tail : Summable (fun i : tail ↦ ‖b.repr ψ i.1‖ ^ 2) :=
    hs_ψ.subtype _
  have hs_inner_tail : Summable (fun i : tail ↦ star (b.repr ψ i.1) * b.repr f i.1) :=
    hs_inner.subtype _
  have hsplit_f : ‖f‖ ^ 2 = ‖b.repr f i₀‖ ^ 2 + ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := by
    rw [← hnorm_f, ← hs_f.tsum_subtype_add_tsum_subtype_compl ({i₀} : Set ι)]
    have h0 : ∑' i : ({i₀} : Set ι), ‖b.repr f i.1‖ ^ 2 = ‖b.repr f i₀‖ ^ 2 := by
      rw [tsum_fintype]
      simp
    rw [h0]
    rfl
  have hsplit_ψ : ‖ψ‖ ^ 2 = ‖b.repr ψ i₀‖ ^ 2 + ∑' i : tail, ‖b.repr ψ i.1‖ ^ 2 := by
    rw [← hnorm_ψ, ← hs_ψ.tsum_subtype_add_tsum_subtype_compl ({i₀} : Set ι)]
    have h0 : ∑' i : ({i₀} : Set ι), ‖b.repr ψ i.1‖ ^ 2 = ‖b.repr ψ i₀‖ ^ 2 := by
      rw [tsum_fintype]
      simp
    rw [h0]
    rfl
  have hinner_expand : ⟪ψ, f⟫_ℂ =
      star (b.repr ψ i₀) * b.repr f i₀ + ∑' i : tail, star (b.repr ψ i.1) * b.repr f i.1 := by
    rw [← b.repr.inner_map_map ψ f, lp.inner_eq_tsum]
    have heq : (fun i : ι ↦ ⟪b.repr ψ i, b.repr f i⟫_ℂ) =
        fun i : ι ↦ star (b.repr ψ i) * b.repr f i := by
      ext i
      simp [RCLike.inner_apply, mul_comm]
    rw [heq, ← hs_inner.tsum_subtype_add_tsum_subtype_compl ({i₀} : Set ι)]
    have h0 : ∑' i : ({i₀} : Set ι), star (b.repr ψ i.1) * b.repr f i.1 =
        star (b.repr ψ i₀) * b.repr f i₀ := by
      rw [tsum_fintype]
      simp
    rw [h0]
    rfl
  have h0_eq : star (b.repr ψ i₀) * b.repr f i₀ =
      -(∑' i : tail, star (b.repr ψ i.1) * b.repr f i.1) := by
    have h0 := hfψ
    rw [hinner_expand] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- Parseval + Cauchy–Schwarz bound on the `i ≠ i₀` tail via `Finset` approximations.
  have hcs : ‖∑' i : tail, star (b.repr ψ i.1) * b.repr f i.1‖ ^ 2 ≤
      (∑' i : tail, ‖b.repr ψ i.1‖ ^ 2) * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := by
    have hfin : ∀ s : Finset tail,
        ‖∑ i ∈ s, star (b.repr ψ i.1) * b.repr f i.1‖ ^ 2 ≤
          (∑' i : tail, ‖b.repr ψ i.1‖ ^ 2) * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := fun s ↦ by
      calc ‖∑ i ∈ s, star (b.repr ψ i.1) * b.repr f i.1‖ ^ 2
          ≤ (∑ i ∈ s, ‖star (b.repr ψ i.1) * b.repr f i.1‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ i ∈ s, ‖b.repr ψ i.1‖ * ‖b.repr f i.1‖) ^ 2 := by
              simp only [norm_mul, norm_star]
        _ ≤ (∑ i ∈ s, ‖b.repr ψ i.1‖ ^ 2) * ∑ i ∈ s, ‖b.repr f i.1‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖b.repr ψ i.1‖) (fun i ↦ ‖b.repr f i.1‖)
        _ ≤ (∑' i : tail, ‖b.repr ψ i.1‖ ^ 2) * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := by
              gcongr
              · exact hs_ψ_tail.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
              · exact hs_f_tail.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
    exact le_of_tendsto (hs_inner_tail.hasSum.norm.pow 2) (Filter.Eventually.of_forall hfin)
  have hparseval_step : ‖⟪ψ, b i₀⟫_ℂ‖ ^ 2 * ‖f‖ ^ 2 ≤
      ‖ψ‖ ^ 2 * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := by
    have hψi₀ : ‖⟪ψ, b i₀⟫_ℂ‖ = ‖b.repr ψ i₀‖ := by
      rw [← inner_conj_symm, ← b.repr_apply_apply, RCLike.norm_conj]
    rw [hψi₀, hsplit_f, mul_add]
    have hterm0 : ‖b.repr ψ i₀‖ ^ 2 * ‖b.repr f i₀‖ ^ 2 ≤
        (∑' i : tail, ‖b.repr ψ i.1‖ ^ 2) * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := by
      calc ‖b.repr ψ i₀‖ ^ 2 * ‖b.repr f i₀‖ ^ 2
          = ‖star (b.repr ψ i₀) * b.repr f i₀‖ ^ 2 := by simp [mul_pow]
        _ = ‖∑' i : tail, star (b.repr ψ i.1) * b.repr f i.1‖ ^ 2 := by rw [h0_eq, norm_neg]
        _ ≤ (∑' i : tail, ‖b.repr ψ i.1‖ ^ 2) * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := hcs
    calc ‖b.repr ψ i₀‖ ^ 2 * ‖b.repr f i₀‖ ^ 2 +
          ‖b.repr ψ i₀‖ ^ 2 * ∑' i : tail, ‖b.repr f i.1‖ ^ 2
        ≤ (∑' i : tail, ‖b.repr ψ i.1‖ ^ 2) * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 +
            ‖b.repr ψ i₀‖ ^ 2 * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := by gcongr
      _ = ‖ψ‖ ^ 2 * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 := by
            rw [hsplit_ψ]
            ring
  -- Eigenvalue lower bound on the `i ≠ i₀` tail: `lam1^2 * ∑' (i : tail), ‖c_i(f)‖^2 ≤ ‖T f‖^2`.
  have hTf_terms : (fun i : ι ↦ ‖b.repr (T f) i‖ ^ 2) =
      fun i : ι ↦ μ i ^ 2 * ‖b.repr f i‖ ^ 2 := by
    ext i
    rw [hilbertBasis_repr_apply_of_eigenbasis T b hT f i, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hs_Tf_tail : Summable (fun i : tail ↦ μ i.1 ^ 2 * ‖b.repr f i.1‖ ^ 2) :=
    (hs_Tf.subtype _).congr fun i ↦ congrFun hTf_terms i.1
  have hTf_sq : ‖T f‖ ^ 2 = ∑' i : tail, μ i.1 ^ 2 * ‖b.repr f i.1‖ ^ 2 := by
    rw [← hnorm_Tf, ← hs_Tf.tsum_subtype_add_tsum_subtype_compl ({i₀} : Set ι)]
    have h0 : ∑' i : ({i₀} : Set ι), ‖b.repr (T f) i.1‖ ^ 2 = 0 := by
      rw [tsum_fintype]
      simp [hilbertBasis_repr_apply_of_eigenbasis T b hT f i₀, hμ₀]
    rw [h0, zero_add]
    exact tsum_congr fun i ↦ congrFun hTf_terms i.1
  have htail_bound : lam1 ^ 2 * ∑' i : tail, ‖b.repr f i.1‖ ^ 2 ≤ ‖T f‖ ^ 2 := by
    rw [hTf_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i ↦ ?_) (hs_f_tail.mul_left _) hs_Tf_tail
    have hle : lam1 ^ 2 ≤ μ i.1 ^ 2 :=
      (sq_le_sq₀ hlam1_nonneg (hlam1_nonneg.trans (hlam1 i.1 i.2))).mpr (hlam1 i.1 i.2)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  -- Combine the two bounds.
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hψ_sq_pos]
  calc lam1 ^ 2 * ‖⟪ψ, b i₀⟫_ℂ‖ ^ 2 * ‖f‖ ^ 2
      = lam1 ^ 2 * (‖⟪ψ, b i₀⟫_ℂ‖ ^ 2 * ‖f‖ ^ 2) := by ring
    _ ≤ lam1 ^ 2 * (‖ψ‖ ^ 2 * ∑' i : tail, ‖b.repr f i.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hparseval_step (sq_nonneg _)
    _ = ‖ψ‖ ^ 2 * (lam1 ^ 2 * ∑' i : tail, ‖b.repr f i.1‖ ^ 2) := by ring
    _ ≤ ‖ψ‖ ^ 2 * ‖T f‖ ^ 2 := mul_le_mul_of_nonneg_left htail_bound hψ_sq_pos.le
    _ = ‖T f‖ ^ 2 * ‖ψ‖ ^ 2 := by ring

end AbstractSpectralPoincare

/-! ### Spectral Gap $\lambda_1(G)$ and Poincaré Inequalities on Finite Graphs -/

namespace WeightedGraph

variable {V : Type*} [Fintype V] (G : WeightedGraph V)

/-- The first nonzero eigenvalue $\lambda_1(G)$ of the weighted Laplacian `G.laplacian` when
`2 ≤ Fintype.card V` (and `0` otherwise). Since `LinearMap.IsSymmetric.eigenvalues` is sorted
non-increasingly, `λ₁(G)` is at index `Fintype.card V - 2`. -/
@[expose]
noncomputable def firstNonzeroEigenvalue : ℝ :=
  if h : 2 ≤ Fintype.card V then
    G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace ⟨Fintype.card V - 2, by omega⟩
  else 0

theorem firstNonzeroEigenvalue_def :
    G.firstNonzeroEigenvalue =
      if h : 2 ≤ Fintype.card V then
        G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace ⟨Fintype.card V - 2, by omega⟩
      else 0 :=
  rfl

theorem firstNonzeroEigenvalue_of_two_le (hcard : 2 ≤ Fintype.card V) :
    G.firstNonzeroEigenvalue =
      G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace
        ⟨Fintype.card V - 2, by omega⟩ := by
  simp [firstNonzeroEigenvalue_def, hcard]

/-- Every eigenvalue of `G.laplacian` is nonnegative. -/
theorem eigenvalue_laplacian_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace i := by
  have hpos := G.isPositive_laplacian.2
    (G.isSymmetric_laplacian.eigenvectorBasis finrank_euclideanSpace i)
  rw [G.isSymmetric_laplacian.apply_eigenvectorBasis finrank_euclideanSpace i,
    inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
    (G.isSymmetric_laplacian.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 i] at hpos
  simpa using hpos

theorem firstNonzeroEigenvalue_nonneg : 0 ≤ G.firstNonzeroEigenvalue := by
  rw [firstNonzeroEigenvalue_def]
  split_ifs
  · exact G.eigenvalue_laplacian_nonneg _
  · exact le_rfl

/-- For any graph with at least one vertex, the smallest eigenvalue of `G.laplacian` (at index
`Fintype.card V - 1`) is `0`. -/
theorem last_eigenvalue_laplacian_eq_zero [Nonempty V] :
    G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ = 0 := by
  let b := G.isSymmetric_laplacian.eigenvectorBasis finrank_euclideanSpace
  let μ := G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace
  have h0 : RCLike.re ⟪G.laplacian (zeroEigenfunction V), zeroEigenfunction V⟫_ℂ = 0 := by
    simp
  rw [G.isSymmetric_laplacian.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
    finrank_euclideanSpace] at h0
  have hnotall : ¬ ∀ i : Fin (Fintype.card V), 0 < μ i := by
    intro hall
    have hpos_sum : 0 < ∑ i : Fin (Fintype.card V),
        μ i * ‖b.repr (zeroEigenfunction V) i‖ ^ 2 := by
      have hnorm : ∑ i : Fin (Fintype.card V), ‖b.repr (zeroEigenfunction V) i‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map, norm_zeroEigenfunction, one_pow]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith :
        ∑ i : Fin (Fintype.card V), ‖b.repr (zeroEigenfunction V) i‖ ^ 2 ≠ 0)
      refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (G.eigenvalue_laplacian_nonneg i) (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀,
          mul_pos (hall i₀) (lt_of_le_of_ne (sq_nonneg _) hi₀.symm)⟩
    linarith
  push Not at hnotall
  obtain ⟨i₀, hi₀⟩ := hnotall
  have hle : μ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ ≤ μ i₀ :=
    G.isSymmetric_laplacian.eigenvalues_antitone finrank_euclideanSpace (Nat.le_sub_one_of_lt i₀.2)
  linarith [G.eigenvalue_laplacian_nonneg ⟨Fintype.card V - 1,
    Nat.sub_lt Fintype.card_pos zero_lt_one⟩]

/-- On a connected weighted graph with `2 ≤ Fintype.card V`, the first nonzero eigenvalue
`G.firstNonzeroEigenvalue` is strictly positive (`0 < λ₁`). -/
theorem firstNonzeroEigenvalue_pos (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    0 < G.firstNonzeroEigenvalue := by
  simp only [firstNonzeroEigenvalue, hcard, ↓reduceDIte]
  let b := G.isSymmetric_laplacian.eigenvectorBasis finrank_euclideanSpace
  let μ := G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace
  let i₁ : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  let i₀ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hne_idx : i₁ ≠ i₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [i₁, i₀] at hv
    omega
  refine lt_of_le_of_ne (G.eigenvalue_laplacian_nonneg i₁) fun heq0 ↦ ?_
  have hμ₁ : μ i₁ = 0 := heq0.symm
  have hμ₀ : μ i₀ = 0 := by
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact G.last_eigenvalue_laplacian_eq_zero
  have hL₁ : G.laplacian (b i₁) = 0 := by
    rw [G.isSymmetric_laplacian.apply_eigenvectorBasis finrank_euclideanSpace i₁]
    dsimp only [μ] at hμ₁
    rw [hμ₁]
    simp
  have hL₀ : G.laplacian (b i₀) = 0 := by
    rw [G.isSymmetric_laplacian.apply_eigenvectorBasis finrank_euclideanSpace i₀]
    dsimp only [μ] at hμ₀
    rw [hμ₀]
    simp
  have hc₁ := (WeightedGraph.Connected.laplacian_eq_zero_iff_const G hG (b i₁)).mp hL₁
  have hc₀ := (WeightedGraph.Connected.laplacian_eq_zero_iff_const G hG (b i₀)).mp hL₀
  have horth : ⟪b i₁, b i₀⟫_ℂ = 0 := b.orthonormal.2 hne_idx
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hinner_val : ⟪b i₁, b i₀⟫_ℂ =
      ((Fintype.card V : ℝ) : ℂ) * (b i₀ v₀ * star (b i₁ v₀)) := by
    rw [PiLp.inner_apply]
    have hterm : ∀ v : V, ⟪b i₁ v, b i₀ v⟫_ℂ = b i₀ v₀ * star (b i₁ v₀) := fun v ↦ by
      rw [RCLike.inner_apply, hc₁ v v₀, hc₀ v v₀]
      rfl
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    rfl
  rw [hinner_val, mul_eq_zero, mul_eq_zero] at horth
  have hcard_ne : ((Fintype.card V : ℝ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  rcases horth with hcard0 | hb0 | hb1
  · exact hcard_ne hcard0
  · have hnorm0 : b i₀ = 0 := by
      ext v
      rw [hc₀ v v₀, hb0, PiLp.zero_apply]
    exact b.orthonormal.ne_zero i₀ hnorm0
  · have hnorm1 : b i₁ = 0 := by
      ext v
      rw [hc₁ v v₀, star_eq_zero.mp hb1, PiLp.zero_apply]
    exact b.orthonormal.ne_zero i₁ hnorm1

/-- Poincaré inequality on the orthogonal complement of the constant eigenfunction `φ₀`:
if `G` is connected, `2 ≤ Fintype.card V`, and `⟪zeroEigenfunction V, f⟫_ℂ = 0`, then
`λ₁ * ‖f‖^2 ≤ ‖∇ f‖^2`. -/
theorem firstNonzeroEigenvalue_mul_norm_sq_le_gradNorm_sq (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {f : EuclideanSpace ℂ V}
    (hf0 : ⟪zeroEigenfunction V, f⟫_ℂ = 0) :
    G.firstNonzeroEigenvalue * ‖f‖ ^ 2 ≤ G.gradNorm f ^ 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let b := G.isSymmetric_laplacian.eigenvectorBasis finrank_euclideanSpace
  let μ := G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace
  let i₀ : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  rw [← G.re_inner_laplacian_self_eq_gradNorm_sq,
    G.isSymmetric_laplacian.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace,
    ← b.repr.norm_map, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    have hLi₀ : G.laplacian (b i₀) = 0 := by
      rw [G.isSymmetric_laplacian.apply_eigenvectorBasis finrank_euclideanSpace i₀,
        G.last_eigenvalue_laplacian_eq_zero]
      simp
    have hconst := (WeightedGraph.Connected.laplacian_eq_zero_iff_const G hG (b i₀)).mp hLi₀
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hbi₀ : b i₀ = ((b i₀ v₀ * Real.sqrt (Fintype.card V : ℝ))) • zeroEigenfunction V := by
      ext v
      have hcard_ne : (Real.sqrt (Fintype.card V : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      simp only [PiLp.smul_apply, zeroEigenfunction_apply, smul_eq_mul, one_div,
        Complex.ofReal_inv]
      rw [mul_assoc, mul_inv_cancel₀ hcard_ne, mul_one, hconst v v₀]
    have hrepr0 : b.repr f i₀ = 0 := by
      rw [b.repr_apply_apply, hbi₀, inner_smul_left, hf0, mul_zero]
    dsimp only [b] at hrepr0 ⊢
    simp [hrepr0]
  · have hi_ne : i.1 ≠ Fintype.card V - 1 := fun h ↦ hi (Fin.ext h)
    have hle_idx : i.1 ≤ Fintype.card V - 2 := by
      have hi_lt := i.2
      omega
    have hle_eig : G.firstNonzeroEigenvalue ≤ μ i := by
      simp only [firstNonzeroEigenvalue, hcard, ↓reduceDIte]
      exact G.isSymmetric_laplacian.eigenvalues_antitone finrank_euclideanSpace hle_idx
    exact mul_le_mul_of_nonneg_right hle_eig (sq_nonneg _)

end WeightedGraph

/-! ### Graph Poincaré Inequalities (Theorems 3.1, 3.3, and Corollary 3.1) -/

section GraphPoincare

variable {V : Type*} [Fintype V]

/-- The Poincaré ratio $\theta = \|\psi\|_{\ell^2(G)}^2 / |\langle \psi, \varphi_0 \rangle|^2$
for a functional vector `ψ : EuclideanSpace ℂ V`. -/
@[expose]
noncomputable def poincareRatio (ψ : EuclideanSpace ℂ V) : ℝ :=
  ‖ψ‖ ^ 2 / ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2

theorem poincareRatio_def (ψ : EuclideanSpace ℂ V) :
    poincareRatio ψ = ‖ψ‖ ^ 2 / ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2 :=
  rfl

theorem poincareRatio_nonneg (ψ : EuclideanSpace ℂ V) : 0 ≤ poincareRatio ψ :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Theorem 3.1**:
Let `G` be a finite connected weighted graph with `2 ≤ Fintype.card V`, and let
`ψ : EuclideanSpace ℂ V` satisfy `⟪ψ, zeroEigenfunction V⟫_ℂ ≠ 0`. Then for every
`f : EuclideanSpace ℂ V` in the kernel of `g ↦ ⟪ψ, g⟫_ℂ` (`⟪ψ, f⟫_ℂ = 0`),
`‖f‖^2 ≤ (θ / λ₁) * ‖∇ f‖^2`. -/
theorem WeightedGraph.norm_sq_le_of_inner_eq_zero (G : WeightedGraph V) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {ψ : EuclideanSpace ℂ V}
    (hψ0 : ⟪ψ, zeroEigenfunction V⟫_ℂ ≠ 0) {f : EuclideanSpace ℂ V} (hfψ : ⟪ψ, f⟫_ℂ = 0) :
    ‖f‖ ^ 2 ≤ (poincareRatio ψ / G.firstNonzeroEigenvalue) * G.gradNorm f ^ 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hlam1_pos : 0 < G.firstNonzeroEigenvalue := G.firstNonzeroEigenvalue_pos hG hcard
  have hden_pos : 0 < ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ0)
  -- Orthogonal decomposition `f = c₀ • φ₀ + f_orth` and `ψ = d₀ • φ₀ + ψ_orth`.
  let φ₀ : EuclideanSpace ℂ V := zeroEigenfunction V
  let c₀ : ℂ := ⟪φ₀, f⟫_ℂ
  let d₀ : ℂ := ⟪φ₀, ψ⟫_ℂ
  let f_orth : EuclideanSpace ℂ V := f - c₀ • φ₀
  let ψ_orth : EuclideanSpace ℂ V := ψ - d₀ • φ₀
  have hφ₀_norm : ‖φ₀‖ = 1 := norm_zeroEigenfunction V
  have hf_orth : ⟪φ₀, f_orth⟫_ℂ = 0 := by
    simp [f_orth, c₀, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ₀_norm]
  have hψ_orth : ⟪φ₀, ψ_orth⟫_ℂ = 0 := by
    simp [ψ_orth, d₀, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ₀_norm]
  have hf_pyth : ‖f‖ ^ 2 = ‖c₀‖ ^ 2 + ‖f_orth‖ ^ 2 := by
    have hsum : c₀ • φ₀ + f_orth = f := add_sub_cancel _ _
    have horth : ⟪c₀ • φ₀, f_orth⟫_ℂ = 0 := by
      rw [inner_smul_left, hf_orth, mul_zero]
    rw [← hsum, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero,
      norm_smul, hφ₀_norm, mul_one]
  have hψ_pyth : ‖ψ‖ ^ 2 = ‖d₀‖ ^ 2 + ‖ψ_orth‖ ^ 2 := by
    have hsum : d₀ • φ₀ + ψ_orth = ψ := add_sub_cancel _ _
    have horth : ⟪d₀ • φ₀, ψ_orth⟫_ℂ = 0 := by
      rw [inner_smul_left, hψ_orth, mul_zero]
    rw [← hsum, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero,
      norm_smul, hφ₀_norm, mul_one]
  have hcross : ⟪ψ, f⟫_ℂ = star d₀ * c₀ + ⟪ψ_orth, f_orth⟫_ℂ := by
    have hψ_eq : ψ = d₀ • φ₀ + ψ_orth := (add_sub_cancel _ _).symm
    have hf_eq : f = c₀ • φ₀ + f_orth := (add_sub_cancel _ _).symm
    calc ⟪ψ, f⟫_ℂ = ⟪d₀ • φ₀ + ψ_orth, c₀ • φ₀ + f_orth⟫_ℂ := by nth_rw 1 [hψ_eq, hf_eq]
      _ = ⟪d₀ • φ₀, c₀ • φ₀⟫_ℂ + ⟪d₀ • φ₀, f_orth⟫_ℂ +
            (⟪ψ_orth, c₀ • φ₀⟫_ℂ + ⟪ψ_orth, f_orth⟫_ℂ) := by
          rw [inner_add_left, inner_add_right, inner_add_right]
      _ = star d₀ * c₀ + ⟪ψ_orth, f_orth⟫_ℂ := by
          have h1 : ⟪d₀ • φ₀, c₀ • φ₀⟫_ℂ = star d₀ * c₀ := by
            rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ₀_norm]
            simp
          have h2 : ⟪d₀ • φ₀, f_orth⟫_ℂ = 0 := by rw [inner_smul_left, hf_orth, mul_zero]
          have h3 : ⟪ψ_orth, c₀ • φ₀⟫_ℂ = 0 := by
            rw [inner_smul_right, ← inner_conj_symm, hψ_orth, map_zero, mul_zero]
          rw [h1, h2, h3]
          ring
  have hc₀_eq : star d₀ * c₀ = -⟪ψ_orth, f_orth⟫_ℂ := by
    rw [hcross] at hfψ
    exact eq_neg_of_add_eq_zero_left hfψ
  have hd₀_norm : ‖d₀‖ = ‖⟪ψ, φ₀⟫_ℂ‖ := by
    dsimp [d₀]
    rw [← inner_conj_symm, RCLike.norm_conj]
  have hparseval : ‖⟪ψ, φ₀⟫_ℂ‖ ^ 2 * ‖f‖ ^ 2 ≤ ‖ψ‖ ^ 2 * ‖f_orth‖ ^ 2 := by
    rw [← hd₀_norm, hf_pyth, mul_add]
    have hterm : ‖d₀‖ ^ 2 * ‖c₀‖ ^ 2 ≤ ‖ψ_orth‖ ^ 2 * ‖f_orth‖ ^ 2 := by
      calc ‖d₀‖ ^ 2 * ‖c₀‖ ^ 2
          = ‖star d₀ * c₀‖ ^ 2 := by simp [mul_pow]
        _ = ‖⟪ψ_orth, f_orth⟫_ℂ‖ ^ 2 := by rw [hc₀_eq, norm_neg]
        _ ≤ (‖ψ_orth‖ * ‖f_orth‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
        _ = ‖ψ_orth‖ ^ 2 * ‖f_orth‖ ^ 2 := mul_pow _ _ 2
    calc ‖d₀‖ ^ 2 * ‖c₀‖ ^ 2 + ‖d₀‖ ^ 2 * ‖f_orth‖ ^ 2
        ≤ ‖ψ_orth‖ ^ 2 * ‖f_orth‖ ^ 2 + ‖d₀‖ ^ 2 * ‖f_orth‖ ^ 2 := by gcongr
      _ = ‖ψ‖ ^ 2 * ‖f_orth‖ ^ 2 := by
            rw [hψ_pyth]
            ring
  have hgrad_orth : G.gradNorm f_orth = G.gradNorm f := by
    have hfun : (f_orth : V → ℂ) =
        fun v ↦ f v + (-(c₀ * ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ))) := by
      ext v
      simp [f_orth, φ₀, zeroEigenfunction_apply, sub_eq_add_neg]
    rw [hfun, G.gradNorm_add_const]
  have hgap := G.firstNonzeroEigenvalue_mul_norm_sq_le_gradNorm_sq hG hcard hf_orth
  rw [hgrad_orth] at hgap
  rw [poincareRatio, div_div, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hden_pos hlam1_pos)]
  calc ‖f‖ ^ 2 * (‖⟪ψ, φ₀⟫_ℂ‖ ^ 2 * G.firstNonzeroEigenvalue)
      = G.firstNonzeroEigenvalue * (‖⟪ψ, φ₀⟫_ℂ‖ ^ 2 * ‖f‖ ^ 2) := by ring
    _ ≤ G.firstNonzeroEigenvalue * (‖ψ‖ ^ 2 * ‖f_orth‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hparseval hlam1_pos.le
    _ = ‖ψ‖ ^ 2 * (G.firstNonzeroEigenvalue * ‖f_orth‖ ^ 2) := by ring
    _ ≤ ‖ψ‖ ^ 2 * G.gradNorm f ^ 2 := mul_le_mul_of_nonneg_left hgap (sq_nonneg _)

/-- **Corollary 3.1**:
If `G` is connected, `2 ≤ Fintype.card V`, and `⟪ψ, zeroEigenfunction V⟫_ℂ ≠ 0`, then for every
`f : EuclideanSpace ℂ V`,
`‖f - (⟪ψ, f⟫_ℂ / ⟪ψ, zeroEigenfunction V⟫_ℂ) • zeroEigenfunction V‖^2 ≤
  (‖ψ‖^2 / (λ₁ * ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖^2)) * ‖∇ f‖^2`. -/
theorem WeightedGraph.norm_sub_proj_sq_le (G : WeightedGraph V) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {ψ : EuclideanSpace ℂ V}
    (hψ0 : ⟪ψ, zeroEigenfunction V⟫_ℂ ≠ 0) (f : EuclideanSpace ℂ V) :
    ‖f - (⟪ψ, f⟫_ℂ / ⟪ψ, zeroEigenfunction V⟫_ℂ) • zeroEigenfunction V‖ ^ 2 ≤
      (‖ψ‖ ^ 2 / (G.firstNonzeroEigenvalue * ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2)) *
        G.gradNorm f ^ 2 := by
  let g : EuclideanSpace ℂ V :=
    f - (⟪ψ, f⟫_ℂ / ⟪ψ, zeroEigenfunction V⟫_ℂ) • zeroEigenfunction V
  have hgψ : ⟪ψ, g⟫_ℂ = 0 := by
    simp [g, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hψ0]
  have hgrad_g : G.gradNorm g = G.gradNorm f := by
    have hfun : (g : V → ℂ) =
        fun v ↦ f v + (-((⟪ψ, f⟫_ℂ / ⟪ψ, zeroEigenfunction V⟫_ℂ) *
          ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ))) := by
      ext v
      simp [g, zeroEigenfunction_apply, sub_eq_add_neg]
    rw [hfun, G.gradNorm_add_const]
  have hthm := G.norm_sq_le_of_inner_eq_zero hG hcard hψ0 hgψ
  rw [hgrad_g, poincareRatio, div_div, mul_comm (‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2)] at hthm
  exact hthm

/-- **Elementary quadratic inequality**:
For any `X, Y` in a normed space over `ℂ` and any `0 < ε`,
`‖X‖^2 ≤ (1 + ε) * ‖X - Y‖^2 + ((1 + ε) / ε) * ‖Y‖^2`. -/
theorem norm_sq_le_one_add_mul_sub_sq {E : Type*} [NormedAddCommGroup E] (X Y : E)
    {ε : ℝ} (hε : 0 < ε) :
    ‖X‖ ^ 2 ≤ (1 + ε) * ‖X - Y‖ ^ 2 + ((1 + ε) / ε) * ‖Y‖ ^ 2 := by
  have htri : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
    simpa [sub_add_cancel] using norm_add_le (X - Y) Y
  have hsq : ‖X‖ ^ 2 ≤ (‖X - Y‖ + ‖Y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg X) htri 2
  have h2ab : 2 * ‖X - Y‖ * ‖Y‖ ≤ ε * ‖X - Y‖ ^ 2 + (1 / ε) * ‖Y‖ ^ 2 := by
    have hnonneg : 0 ≤ (Real.sqrt ε * ‖X - Y‖ - (1 / Real.sqrt ε) * ‖Y‖) ^ 2 := sq_nonneg _
    have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hexpand : (Real.sqrt ε * ‖X - Y‖ - (1 / Real.sqrt ε) * ‖Y‖) ^ 2 =
        ε * ‖X - Y‖ ^ 2 + (1 / ε) * ‖Y‖ ^ 2 - 2 * ‖X - Y‖ * ‖Y‖ := by
      calc (Real.sqrt ε * ‖X - Y‖ - (1 / Real.sqrt ε) * ‖Y‖) ^ 2
          = Real.sqrt ε ^ 2 * ‖X - Y‖ ^ 2 + (1 / Real.sqrt ε ^ 2) * ‖Y‖ ^ 2 -
              2 * (Real.sqrt ε * (1 / Real.sqrt ε)) * ‖X - Y‖ * ‖Y‖ := by ring
        _ = ε * ‖X - Y‖ ^ 2 + (1 / ε) * ‖Y‖ ^ 2 - 2 * ‖X - Y‖ * ‖Y‖ := by
              rw [Real.sq_sqrt hε.le, mul_one_div_cancel hsqrt_ne, mul_one]
    linarith
  have hcoeff : 1 + 1 / ε = (1 + ε) / ε := by
    field_simp
    ring
  calc ‖X‖ ^ 2 ≤ (‖X - Y‖ + ‖Y‖) ^ 2 := hsq
    _ = ‖X - Y‖ ^ 2 + 2 * ‖X - Y‖ * ‖Y‖ + ‖Y‖ ^ 2 := by ring
    _ ≤ ‖X - Y‖ ^ 2 + (ε * ‖X - Y‖ ^ 2 + (1 / ε) * ‖Y‖ ^ 2) + ‖Y‖ ^ 2 := by linarith
    _ = (1 + ε) * ‖X - Y‖ ^ 2 + (1 + 1 / ε) * ‖Y‖ ^ 2 := by ring
    _ = (1 + ε) * ‖X - Y‖ ^ 2 + ((1 + ε) / ε) * ‖Y‖ ^ 2 := by rw [hcoeff]

/-- **Theorem 3.3**:
If `G` is connected, `2 ≤ Fintype.card V`, and `⟪ψ, zeroEigenfunction V⟫_ℂ ≠ 0`, then for every
`f : EuclideanSpace ℂ V` and every `0 < ε`,
`‖f‖^2 ≤ (1 + ε) * (‖ψ‖^2 / (λ₁ * ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖^2)) * ‖∇ f‖^2 +
  ((1 + ε) / ε) * (‖⟪ψ, f⟫_ℂ‖^2 / ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖^2)`. -/
theorem WeightedGraph.norm_sq_le_gradNorm_sq_add_inner_sq (G : WeightedGraph V) (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {ψ : EuclideanSpace ℂ V}
    (hψ0 : ⟪ψ, zeroEigenfunction V⟫_ℂ ≠ 0) (f : EuclideanSpace ℂ V)
    {ε : ℝ} (hε : 0 < ε) :
    ‖f‖ ^ 2 ≤
      (1 + ε) * (‖ψ‖ ^ 2 / (G.firstNonzeroEigenvalue * ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2)) *
        G.gradNorm f ^ 2 +
      ((1 + ε) / ε) * (‖⟪ψ, f⟫_ℂ‖ ^ 2 / ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let Y : EuclideanSpace ℂ V :=
    (⟪ψ, f⟫_ℂ / ⟪ψ, zeroEigenfunction V⟫_ℂ) • zeroEigenfunction V
  have hY_sq : ‖Y‖ ^ 2 = ‖⟪ψ, f⟫_ℂ‖ ^ 2 / ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2 := by
    rw [norm_smul, norm_zeroEigenfunction, mul_one, norm_div, div_pow]
  have h1 := norm_sq_le_one_add_mul_sub_sq f Y hε
  have h2 := G.norm_sub_proj_sq_le hG hcard hψ0 f
  have h1e : 0 ≤ 1 + ε := by linarith
  calc ‖f‖ ^ 2 ≤ (1 + ε) * ‖f - Y‖ ^ 2 + ((1 + ε) / ε) * ‖Y‖ ^ 2 := h1
    _ ≤ (1 + ε) * ((‖ψ‖ ^ 2 / (G.firstNonzeroEigenvalue * ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2)) *
          G.gradNorm f ^ 2) + ((1 + ε) / ε) * ‖Y‖ ^ 2 := by gcongr
    _ = (1 + ε) * (‖ψ‖ ^ 2 / (G.firstNonzeroEigenvalue * ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2)) *
          G.gradNorm f ^ 2 +
        ((1 + ε) / ε) * (‖⟪ψ, f⟫_ℂ‖ ^ 2 / ‖⟪ψ, zeroEigenfunction V⟫_ℂ‖ ^ 2) := by
          rw [hY_sq]
          ring

end GraphPoincare

/-! ### Hilbert Frames, Parseval Frames, and the Three-Vector $\mathbb{R}^2$ Frame (Section 7.2) -/

section HilbertFrames

variable (𝕜 : Type*) {E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Hilbert frame (Section 7.2, Definition 4)**: a family `v : ι → E` (over an arbitrary,
possibly countably infinite index type `ι`) in an inner product space `E` is a *frame* with
lower and upper frame bounds `0 < A ≤ B` if `i ↦ ‖⟪v i, x⟫_𝕜‖^2` is summable and
`A * ‖x‖^2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖^2 ≤ B * ‖x‖^2` for all `x ∈ E`. Reuses
`InnerProductSpace.IsHilbertFrame`. -/
abbrev IsHilbertFrame (v : ι → E) (A B : ℝ) : Prop :=
  InnerProductSpace.IsHilbertFrame 𝕜 v A B

theorem isHilbertFrame_def (v : ι → E) (A B : ℝ) :
    IsHilbertFrame 𝕜 v A B ↔
      0 < A ∧ A ≤ B ∧ ∀ x : E, Summable (fun i : ι ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖x‖ ^ 2 ≤ (∑' i : ι, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i : ι, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 :=
  InnerProductSpace.isHilbertFrame_iff

/-- **Parseval (tight) frame (Section 7.2)**: a family `v : ι → E` with frame bounds `A = B = 1`.
Reuses `InnerProductSpace.IsParsevalFrame`. -/
abbrev IsParsevalFrame (v : ι → E) : Prop :=
  InnerProductSpace.IsParsevalFrame 𝕜 v

theorem isParsevalFrame_def (v : ι → E) :
    IsParsevalFrame 𝕜 v ↔ IsHilbertFrame 𝕜 v 1 1 :=
  InnerProductSpace.isParsevalFrame_iff

private lemma linearMap_eq_id_of_re_inner_self {T : E →ₗ[𝕜] E}
    (hTsym : T.IsSymmetric) (hnorm : ∀ x : E, RCLike.re ⟪T x, x⟫_𝕜 = ‖x‖ ^ 2) :
    T = LinearMap.id := by
  let S : E →ₗ[𝕜] E := T - LinearMap.id
  have hSsym : S.IsSymmetric := fun x y ↦ by
    simp only [S, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right]
    rw [hTsym x y]
  have hSself : ∀ x : E, RCLike.re ⟪S x, x⟫_𝕜 = 0 := fun x ↦ by
    simp [S, inner_sub_left, hnorm x]
  have hSxy : ∀ x y : E, RCLike.re ⟪S x, y⟫_𝕜 = 0 := fun x y ↦ by
    have h1 := hSself (x + y)
    have h2 : ⟪S (x + y), x + y⟫_𝕜 =
        ⟪S x, x⟫_𝕜 + ⟪S x, y⟫_𝕜 + ⟪S y, x⟫_𝕜 + ⟪S y, y⟫_𝕜 := by
      simp only [map_add, inner_add_left, inner_add_right]
      ring
    have hsym_re : RCLike.re ⟪S y, x⟫_𝕜 = RCLike.re ⟪S x, y⟫_𝕜 := by
      rw [hSsym y x, ← inner_conj_symm, RCLike.conj_re]
    have hre := congrArg RCLike.re h2
    rw [h1] at hre
    simp only [map_add] at hre
    linarith [hSself x, hSself y]
  ext x
  have hzero : ‖S x‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), hSxy x (S x)]
  have hSx : S x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  exact sub_eq_zero.mp hSx

/-- A Hilbert frame in a complete Hilbert space `E` satisfies the canonical dual reconstruction
formula `HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • hv.dualFamily i) x` (Eq. (7.3), `main.tex` line 741).
-/
theorem IsHilbertFrame.hasSum_dual_inner_smul_eq [CompleteSpace E] {v : ι → E} {A B : ℝ}
    (hv : IsHilbertFrame 𝕜 v A B) (x : E) :
    HasSum (fun i : ι ↦ ⟪v i, x⟫_𝕜 • hv.dualFamily i) x := by
  have hsum := hv.isHilbertFrame_dualFamily.isBesselFamily.hasSum_synthesisCLM
    (hv.isBesselFamily.analysisCLM x)
  rw [hv.dualFamily_synthesisCLM_analysisCLM x] at hsum
  simpa [InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hsum

/-- A Parseval frame in a complete Hilbert space `E` satisfies the unconditional reconstruction
formula `HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) x` (`main.tex` line 746). -/
theorem IsParsevalFrame.hasSum_inner_smul_eq [CompleteSpace E] {v : ι → E}
    (hv : IsParsevalFrame 𝕜 v) (x : E) :
    HasSum (fun i : ι ↦ ⟪v i, x⟫_𝕜 • v i) x := by
  have hv' : InnerProductSpace.IsHilbertFrame 𝕜 v 1 1 :=
    InnerProductSpace.isParsevalFrame_iff.mp hv
  have hclm : (hv'.isBesselFamily.frameCLM : E →ₗ[𝕜] E) = LinearMap.id := by
    refine linearMap_eq_id_of_re_inner_self 𝕜 ?_ ?_
    · exact hv'.isBesselFamily.isSelfAdjoint_frameCLM.isSymmetric
    · intro y
      change RCLike.re ⟪hv'.isBesselFamily.frameCLM y, y⟫_𝕜 = ‖y‖ ^ 2
      rw [hv'.isBesselFamily.re_inner_frameCLM_self]
      have hy := (InnerProductSpace.isHilbertFrame_iff.mp hv').2.2 y
      have hlo := hy.2.1
      have hhi := hy.2.2
      rw [one_mul] at hlo hhi
      exact le_antisymm hhi hlo
  have hdual : ∀ i : ι, hv'.dualFamily i = v i := fun i ↦ by
    rw [hv'.dualFamily_apply]
    apply hv'.frameEquiv.injective
    rw [hv'.frameEquiv.apply_symm_apply, hv'.frameEquiv_apply]
    exact (LinearMap.congr_fun hclm (v i)).symm
  have hsum := IsHilbertFrame.hasSum_dual_inner_smul_eq 𝕜 hv' x
  simp_rw [hdual] at hsum
  exact hsum

/-- A Parseval frame in a complete Hilbert space `E` satisfies `∑' i, ⟪v i, x⟫_𝕜 • v i = x`. -/
theorem IsParsevalFrame.tsum_inner_smul_eq [CompleteSpace E] {v : ι → E}
    (hv : IsParsevalFrame 𝕜 v) (x : E) :
    ∑' i : ι, ⟪v i, x⟫_𝕜 • v i = x :=
  (hv.hasSum_inner_smul_eq 𝕜 x).tsum_eq

/-- For a finite index type `ι`, `IsParsevalFrame 𝕜 v` is equivalent to `TauCeti.frameOperator 𝕜 v
= LinearMap.id`. -/
theorem isParsevalFrame_iff_frameOperator_eq_id [Fintype ι] (v : ι → E) :
    IsParsevalFrame 𝕜 v ↔ TauCeti.frameOperator 𝕜 v = LinearMap.id := by
  constructor
  · intro hv
    have hv' : InnerProductSpace.IsHilbertFrame 𝕜 v 1 1 :=
      InnerProductSpace.isParsevalFrame_iff.mp hv
    refine linearMap_eq_id_of_re_inner_self 𝕜 (TauCeti.isSymmetric_frameOperator v) fun x ↦ ?_
    rw [TauCeti.re_inner_frameOperator_apply_self]
    have hx := (InnerProductSpace.isHilbertFrame_iff.mp hv').2.2 x
    have hlo := hx.2.1
    have hhi := hx.2.2
    rw [tsum_fintype, one_mul] at hlo hhi
    exact le_antisymm hhi hlo
  · intro hv
    rw [isParsevalFrame_def, isHilbertFrame_def]
    refine ⟨zero_lt_one, le_rfl, fun x ↦ ⟨(hasSum_fintype _).summable, ?_, ?_⟩⟩
    · rw [tsum_fintype, one_mul, ← TauCeti.norm_analysisMap_sq (𝕜 := 𝕜) v x,
        TauCeti.norm_analysisMap_of_frameOperator_eq_id hv x]
    · rw [tsum_fintype, one_mul, ← TauCeti.norm_analysisMap_sq (𝕜 := 𝕜) v x,
        TauCeti.norm_analysisMap_of_frameOperator_eq_id hv x]

/-- A finite Parseval frame satisfies `∑ i, ⟪v i, x⟫_𝕜 • v i = x` for every `x ∈ E`. -/
theorem IsParsevalFrame.sum_inner_smul_eq [Fintype ι] {v : ι → E} (hv : IsParsevalFrame 𝕜 v)
    (x : E) : ∑ i : ι, ⟪v i, x⟫_𝕜 • v i = x := by
  have h := LinearMap.congr_fun ((isParsevalFrame_iff_frameOperator_eq_id 𝕜 v).mp hv) x
  simpa [TauCeti.frameOperator_apply] using h

/-- Every Parseval frame is a Hilbert frame with optimal frame bounds `A = 1` and `B = 1`. -/
theorem IsParsevalFrame.isHilbertFrame {v : ι → E} (hv : IsParsevalFrame 𝕜 v) :
    IsHilbertFrame 𝕜 v 1 1 :=
  (isParsevalFrame_def 𝕜 v).mp hv

/-- **Three-vector Parseval frame in $\mathbb{R}^2$ (Section 7.2, line 750)**:
three vectors in `EuclideanSpace ℝ (Fin 2)` of length `√(2 / 3)` separated by angles `2π / 3`:
`v_k = √(2 / 3) * (cos(2π k / 3), sin(2π k / 3))` for `k ∈ {0, 1, 2}`. -/
noncomputable def mercedesBenzFrame : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![Real.sqrt (2 / 3), 0]
  | 1 => WithLp.toLp 2 ![-(Real.sqrt (2 / 3) / 2), Real.sqrt (2 / 3) * (Real.sqrt 3 / 2)]
  | 2 => WithLp.toLp 2 ![-(Real.sqrt (2 / 3) / 2), -(Real.sqrt (2 / 3) * (Real.sqrt 3 / 2))]

/-- Each vector in `mercedesBenzFrame` has norm `√(2 / 3)`. -/
theorem norm_mercedesBenzFrame (k : Fin 3) :
    ‖mercedesBenzFrame k‖ = Real.sqrt (2 / 3) := by
  have h23 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Real.sq_sqrt h23]
  fin_cases k <;>
    simp only [mercedesBenzFrame, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs] <;>
    nlinarith [Real.sq_sqrt h23, Real.sq_sqrt h3]

/-- `mercedesBenzFrame` is a Parseval frame in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isParsevalFrame_mercedesBenzFrame : IsParsevalFrame ℝ mercedesBenzFrame := by
  rw [isParsevalFrame_iff_frameOperator_eq_id]
  ext x j
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j <;>
    simp [mercedesBenzFrame, TauCeti.frameOperator_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Fin.sum_univ_three] <;>
    field_simp <;>
    ((rw [h2]; try rw [h3]); ring)

end HilbertFrames

end Papers.arxiv_2307_14610
