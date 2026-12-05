module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Petrov, Nikolai Zamarashkin,
   "Sufficient recovery conditions for noise-buried low rank tensors", arXiv:2312.02088v2,
   https://arxiv.org/abs/2312.02088. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02088.GaussianWidth
public import Papers.arxiv_2312_02088.Conditioning
public import Papers.arxiv_2312_02088.Embedding
public import PaperLib.Probability.Concentration.GaussianLinearForm
public import PaperLib.Probability.Concentration.GaussianQuadraticForm

/-!
# Main Gaussian Width Concentration Theorem for Rank-Two Tensors

This module formalizes the proof of Theorem 4.1 (`\label{th:main}`, *Gaussian width of the set of
rank-two tensors*) and the Section 5 asymptotic scaling identity of `arXiv:2312.02088v2` inside
`namespace Papers.arxiv_2312_02088`:

* Discretization of the rank-two width supremum over $\mathcal{Q}_2$ via Theorem 4.2
  (`exists_q2Omega_approx_of_mem_q2Set`) and Lemma 4.5
  (`exists_finite_projector_embedding_twenty_four`): the three-step projector triangle inequality
  (`projNorm_le_add_spectralNorm_mul`) and the uniform discretization bound
  (`rankTwoWidthSup_le_finset_sup_add`, `\label{eq:deltadef}`, `\label{eq:chidef}`,
  `\label{eq:balance}`).
* Standard normal Mill's ratio tail bound (`measureReal_gaussianReal_std_gt_le`,
  `HasLaw.measureReal_gt_gaussianReal_std_le`, `HasLaw.measureReal_abs_gt_gaussianReal_std_le`),
  standard normal law of unit-vector linear forms (`hasLaw_dotProduct_gaussianReal_std`,
  `hasLaw_proj_coord_gaussianReal_std`), and the union bound over the finite orthonormal projector
  grid (`measureReal_finset_sup_projNorm_gt_le`, `\label{eq:unionbound}`).
* Laurent–Massart chi-squared concentration (`\label{eq:chi2bound}`) for the squared Euclidean norm
  $\|n\|_2^2$ of an i.i.d. standard Gaussian tensor (`measureReal_norm_toLp_gt_four_thirds_le`,
  `one_sub_two_mul_exp_le_measureReal_abs_norm_sq_sub_le`).
* Parameter balancing (`proj_discretization_le_of_balancing`, `\label{eq:balancecrude}`,
  `\label{eq:balancechi}`–`\label{eq:balancezeta}`, `\label{eq:almost}`, `\label{eq:mainineq}`),
  Theorem 4.1 (`gaussian_width_rank_two_tail_bound_explicit`,
  `gaussian_width_rank_two_tail_bound`, `\label{th:main}`), the high-probability rank-one
  filtration error bound (`filtrationError_rank_one_tail_bound_explicit`,
  `filtrationError_rank_one_tail_bound`), the Section 5 asymptotic scaling identity
  (`sqrt_rank_two_width_scaling_eq`), and a joint non-vacuity witness on $d = 3, m = 2$
  (`mainTheorem_joint_nonvacuity_witness`).

## Main declarations

* `Papers.arxiv_2312_02088.projNorm_le_add_spectralNorm_mul`,
  `Papers.arxiv_2312_02088.rankTwoWidthSup_le_finset_sup_add`:
  discretization of the rank-two width supremum (`\label{eq:balance}`).
* `Papers.arxiv_2312_02088.measureReal_gaussianReal_std_gt_le`,
  `Papers.arxiv_2312_02088.hasLaw_dotProduct_gaussianReal_std`,
  `Papers.arxiv_2312_02088.measureReal_finset_sup_projNorm_gt_le`:
  Mill's ratio Gaussian tail bound, unit-vector Gaussian linear form law, and projector grid union
  bound (`\label{eq:unionbound}`).
* `Papers.arxiv_2312_02088.measureReal_norm_toLp_gt_four_thirds_le`,
  `Papers.arxiv_2312_02088.one_sub_two_mul_exp_le_measureReal_abs_norm_sq_sub_le`:
  Laurent–Massart chi-squared concentration bounds (`\label{eq:chi2bound}`).
* `Papers.arxiv_2312_02088.proj_discretization_le_of_balancing`,
  `Papers.arxiv_2312_02088.gaussian_width_rank_two_tail_bound_explicit`,
  `Papers.arxiv_2312_02088.gaussian_width_rank_two_tail_bound`,
  `Papers.arxiv_2312_02088.filtrationError_rank_one_tail_bound`:
  parameter balancing, Theorem 4.1 (`\label{th:main}`), and rank-one filtration corollary.
* `Papers.arxiv_2312_02088.sqrt_rank_two_width_scaling_eq`,
  `Papers.arxiv_2312_02088.mainTheorem_joint_nonvacuity_witness`:
  Section 5 asymptotic scaling formula and concrete $2 \times 2 \times 2$ Gaussian non-vacuity
  witness.

## Source correspondence

* `article.tex`, Section 4, Theorem 4.1 (`\label{th:main}`,
  `\label{eq:deltadef}`, `\label{eq:chidef}`, `\label{eq:balance}`, `\label{eq:unionbound}`,
  `\label{eq:balancecrude}`, `\label{eq:chi2bound}`, `\label{eq:balancechi}`,
  `\label{eq:balancedelta}`, `\label{eq:balancezeta}`, `\label{eq:almost}`, `\label{eq:mainineq}`,
  lines 275–293 and 558–636).
* `article.tex`, Section 5 (lines 655–662):
  `sqrt_rank_two_width_scaling_eq`.
-/

public section

namespace Papers.arxiv_2312_02088

open Filter MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius NNReal Topology

/-! ### 1. Discretization of the Rank-Two Width Supremum (`\label{eq:balance}`) -/

section Discretization

/-- Pointwise three-step projector triangle inequality (`article.tex:565-571`): for
$Q, \tilde{Q}, Q_j \in \mathbb{R}^{M \times 2}$ with orthonormal columns and $n \in \mathbb{R}^M$,
if $\|Q Q^T - \tilde{Q} \tilde{Q}^T\|_2 \le \delta$ and
$\|\tilde{Q} \tilde{Q}^T - Q_j Q_j^T\|_2 \le \zeta$, then
$\|Q^T n\|_2 \le \|Q_j^T n\|_2 + (\delta + \zeta) \|n\|_2$. -/
theorem projNorm_le_add_spectralNorm_mul {M : ℕ}
    {Q Q_tilde Q_j : Matrix (Fin M) (Fin 2) ℝ}
    (hQ : Q.IsOrthonormalCols) (hQt : Q_tilde.IsOrthonormalCols) (hQj : Q_j.IsOrthonormalCols)
    (n : Fin M → ℝ) {δ ζ : ℝ}
    (hδ : spectralNorm (Q * Qᵀ - Q_tilde * Q_tildeᵀ) ≤ δ)
    (hζ : spectralNorm (Q_tilde * Q_tildeᵀ - Q_j * Q_jᵀ) ≤ ζ) :
    projNorm Q n ≤ projNorm Q_j n + (δ + ζ) * ‖WithLp.toLp 2 n‖ := by
  have h1 : projNorm Q n - projNorm Q_tilde n ≤ δ * ‖WithLp.toLp 2 n‖ :=
    (le_abs_self _).trans ((abs_projNorm_sub_le_spectralNorm_mul hQ hQt n).trans
      (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)))
  have h2 : projNorm Q_tilde n - projNorm Q_j n ≤ ζ * ‖WithLp.toLp 2 n‖ :=
    (le_abs_self _).trans ((abs_projNorm_sub_le_spectralNorm_mul hQt hQj n).trans
      (mul_le_mul_of_nonneg_right hζ (norm_nonneg _)))
  linarith

/-- Uniform discretization bound for the rank-two width supremum (`\label{eq:balance}`,
`article.tex:577-581`): for $2 \le d$, $2 \le m$, $d \le \Omega$, and any nonempty finite
projector embedding $S \subseteq \mathcal{Q}_{2,\infty}$ covering $\mathcal{Q}_{2,\Omega}$ within
spectral norm $\zeta$, every tensor $\mathbf{N} : (\mathrm{Fin}\,d \to \mathrm{Fin}\,m) \to
\mathbb{R}$ with $n = \mathrm{vec}(\mathbf{N})$ satisfies
$$\sup_{\mathrm{rank}(\mathbf{V}) \le 2,\, \|\mathbf{V}\|_F = 1} (\mathbf{N}, \mathbf{V})_F \le
  \max_{Q_j \in S} \|Q_j^T n\|_2 + \left(\frac{13}{\Omega^{1/4}} + \zeta\right) \|n\|_2.$$ -/
theorem rankTwoWidthSup_le_finset_sup_add {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {Ω ζ : ℝ} (hΩ : (d : ℝ) ≤ Ω)
    {S : Finset (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ)}
    (hS_sub : (S : Set (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ)) ⊆
      q2Infty (fun _ : Fin d ↦ m))
    (hS_ne : S.Nonempty)
    (hS_cov : ∀ Qt ∈ q2Omega (fun _ : Fin d ↦ m) Ω,
      ∃ Q_j ∈ S, spectralNorm (Qt * Qtᵀ - Q_j * Q_jᵀ) ≤ ζ)
    (N : (Fin d → Fin m) → ℝ) :
    let n := colMajorVecEquiv ℝ (fun _ : Fin d ↦ m) N
    rankTwoWidthSup N ≤
      S.sup' hS_ne (fun Q_j ↦ projNorm Q_j n) +
        (13 / Ω ^ (1 / 4 : ℝ) + ζ) * ‖WithLp.toLp 2 n‖ := by
  intro n
  have hm_pos : ∀ _ : Fin d, 0 < m := fun _ ↦ by omega
  have hM : 2 ≤ ∏ _ : Fin d, m := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ m ^ d := Nat.pow_le_pow_left hm d
  obtain ⟨Q, hQ_mem, hQ_eq, _⟩ :=
    exists_mem_q2Set_projNorm_eq_rankTwoWidthSup hm_pos hM N
  obtain ⟨Q_tilde, hQt_mem, _, hQt_spec⟩ :=
    exists_q2Omega_approx_of_mem_q2Set hd (fun _ ↦ hm) hΩ hQ_mem
  obtain ⟨Q_j, hQj_mem, hQj_spec⟩ := hS_cov Q_tilde hQt_mem
  have hQ_orth : Q.IsOrthonormalCols := isOrthonormalCols_of_mem_q2Set hQ_mem
  have hQt_orth : Q_tilde.IsOrthonormalCols := (mem_q2Omega_iff.mp hQt_mem).1
  have hQj_orth : Q_j.IsOrthonormalCols := (mem_q2Infty_iff.mp (hS_sub hQj_mem)).1
  have hstep :=
    projNorm_le_add_spectralNorm_mul hQ_orth hQt_orth hQj_orth n hQt_spec hQj_spec
  have hsup : projNorm Q_j n ≤ S.sup' hS_ne (fun B ↦ projNorm B n) :=
    Finset.le_sup' (fun B ↦ projNorm B n) hQj_mem
  linarith

end Discretization

/-! ### 2. Standard Normal Mill's Ratio Tail Bound & Grid Union Bound (`\label{eq:unionbound}`) -/

section UnionBound

private theorem tendsto_neg_gaussianPDFReal_zero_one_atTop :
    Tendsto (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const zero_lt_two
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
  have hmul : Tendsto (fun x : ℝ ↦ -((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))))
      atTop (𝓝 0) := by
    simpa using (hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
  refine hmul.congr fun x ↦ ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]

/-- **Standard normal Mill's ratio upper-tail bound** (`article.tex:589-591`): for every $s > 0$,
$$\mathbb{P}\{\mathcal{N}(0, 1) > s\} \le \frac{1}{s \sqrt{2 \pi}} e^{-s^2 / 2}.$$ -/
theorem measureReal_gaussianReal_std_gt_le {s : ℝ} (hs : 0 < s) :
    (gaussianReal 0 1).real {x : ℝ | s < x} ≤
      (1 / (s * Real.sqrt (2 * Real.pi))) * Real.exp (-s ^ 2 / 2) := by
  have hset : {x : ℝ | s < x} = Set.Ioi s := rfl
  rw [hset, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi s),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)]
  let g : ℝ → ℝ := fun x ↦ -gaussianPDFReal 0 1 x
  let g' : ℝ → ℝ := fun x ↦ x * gaussianPDFReal 0 1 x
  have hderiv : ∀ x ∈ Set.Ici s, HasDerivAt g (g' x) x := fun x _ ↦ by
    have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg
    convert hd using 1
    simp [g']
  have hg'_pos : ∀ x ∈ Set.Ioi s, 0 ≤ g' x := fun x hx ↦
    mul_nonneg (hs.trans hx).le (gaussianPDFReal_nonneg 0 1 x)
  have hint_g' : IntegrableOn g' (Set.Ioi s) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_pos tendsto_neg_gaussianPDFReal_zero_one_atTop
  have hval_g' : ∫ x in Set.Ioi s, g' x = gaussianPDFReal 0 1 s := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_pos
      tendsto_neg_gaussianPDFReal_zero_one_atTop]
    simp [g]
  have hmono : ∫ x in Set.Ioi s, gaussianPDFReal 0 1 x ≤
      ∫ x in Set.Ioi s, s⁻¹ * g' x := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (hint_g'.const_mul s⁻¹) measurableSet_Ioi fun x hx ↦ ?_
    have h1 : 1 ≤ s⁻¹ * x := (one_le_inv_mul₀ hs).mpr (le_of_lt hx)
    calc gaussianPDFReal 0 1 x
        = 1 * gaussianPDFReal 0 1 x := (one_mul _).symm
      _ ≤ (s⁻¹ * x) * gaussianPDFReal 0 1 x :=
          mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 x)
      _ = s⁻¹ * g' x := by dsimp [g']; ring
  rw [integral_const_mul, hval_g', TauCeti.Probability.gaussianPDFReal_zero_one] at hmono
  refine hmono.trans_eq ?_
  rw [show -(s ^ 2 / 2) = -s ^ 2 / 2 by ring]
  ring

/-- Mill's ratio upper-tail bound for a random variable $Z$ with standard normal law
`HasLaw Z (gaussianReal 0 1) P` (`article.tex:589-591`). -/
theorem HasLaw.measureReal_gt_gaussianReal_std_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) {s : ℝ} (hs : 0 < s) :
    P.real {ω | s < Z ω} ≤
      (1 / (s * Real.sqrt (2 * Real.pi))) * Real.exp (-s ^ 2 / 2) := by
  rw [hZ.measureReal_eq (p := fun x ↦ s < x) measurableSet_Ioi]
  exact measureReal_gaussianReal_std_gt_le hs

/-- Two-sided Mill's ratio tail bound for a standard normal random variable $Z$:
`P.real {ω | s < |Z ω|} ≤ 2 * (gaussianReal 0 1).real {x | s < x}` and
`≤ (2 / (s * Real.sqrt (2 * Real.pi))) * Real.exp (-s ^ 2 / 2)`. -/
theorem HasLaw.measureReal_abs_gt_gaussianReal_std_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P) {s : ℝ} (hs : 0 < s) :
    P.real {ω | s < |Z ω|} ≤ 2 * (gaussianReal 0 1).real {x : ℝ | s < x} ∧
    P.real {ω | s < |Z ω|} ≤
      (2 / (s * Real.sqrt (2 * Real.pi))) * Real.exp (-s ^ 2 / 2) := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hneg : HasLaw (fun ω ↦ -Z ω) (gaussianReal 0 1) P := by
    have hmap : HasLaw (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_neg.aemeasurable, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
    exact hmap.comp hZ
  have hsub : {ω | s < |Z ω|} ⊆ {ω | s < Z ω} ∪ {ω | s < -Z ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    exact (lt_abs.mp hω).elim Or.inl Or.inr
  have h1 : P.real {ω | s < Z ω} = (gaussianReal 0 1).real {x : ℝ | s < x} :=
    hZ.measureReal_eq (p := fun x ↦ s < x) measurableSet_Ioi
  have h2 : P.real {ω | s < -Z ω} = (gaussianReal 0 1).real {x : ℝ | s < x} :=
    hneg.measureReal_eq (p := fun x ↦ s < x) measurableSet_Ioi
  have hunion : P.real {ω | s < |Z ω|} ≤ 2 * (gaussianReal 0 1).real {x : ℝ | s < x} := by
    calc P.real {ω | s < |Z ω|}
        ≤ P.real ({ω | s < Z ω} ∪ {ω | s < -Z ω}) := measureReal_mono hsub
      _ ≤ P.real {ω | s < Z ω} + P.real {ω | s < -Z ω} := measureReal_union_le _ _
      _ = 2 * (gaussianReal 0 1).real {x : ℝ | s < x} := by rw [h1, h2]; ring
  refine ⟨hunion, ?_⟩
  calc P.real {ω | s < |Z ω|}
      ≤ 2 * ((1 / (s * Real.sqrt (2 * Real.pi))) * Real.exp (-s ^ 2 / 2)) :=
        hunion.trans (mul_le_mul_of_nonneg_left (measureReal_gaussianReal_std_gt_le hs) zero_le_two)
    _ = (2 / (s * Real.sqrt (2 * Real.pi))) * Real.exp (-s ^ 2 / 2) := by ring

/-- Every finite weighted sum of independent standard normal random variables has a centered
Gaussian law with variance equal to the sum of squared weights (`article.tex:582`). -/
theorem hasLaw_finset_sum_mul_gaussianReal_std
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : ι → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    (u : ι → ℝ) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, u i * X i ω)
      (gaussianReal 0 (∑ i ∈ s, NNReal.mk (u i ^ 2) (sq_nonneg (u i)))) P := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ι → Ω₀ → ℝ := fun i ω ↦ u i * X i ω
  have hindep_Y : iIndepFun Y P :=
    hindep.comp (fun i x ↦ u i * x) (fun _ ↦ by fun_prop)
  have hlaw_Y : ∀ i, HasLaw (Y i) (gaussianReal 0 (NNReal.mk (u i ^ 2) (sq_nonneg (u i)))) P :=
    fun i ↦ by
      have hmap : HasLaw (fun x : ℝ ↦ u i * x)
          (gaussianReal 0 (NNReal.mk (u i ^ 2) (sq_nonneg (u i)))) (gaussianReal 0 1) :=
        ⟨by fun_prop, by simpa using gaussianReal_map_const_mul (μ := 0) (v := 1) (u i)⟩
      exact hmap.comp (hX i)
  have hsum : HasLaw (∑ i ∈ s, Y i)
      (gaussianReal 0 (∑ i ∈ s, NNReal.mk (u i ^ 2) (sq_nonneg (u i)))) P := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, gaussianReal_zero_var]
      exact ⟨aemeasurable_const, (Measure.map_const P (0 : ℝ)).trans (by simp)⟩
    | @insert i s hi ih =>
      have hind_i :=
        (hindep_Y.indepFun_finsetSum_of_notMem₀
          (fun j ↦ (hlaw_Y j).aemeasurable) hi).symm
      have hmap_add := gaussianReal_add_gaussianReal_of_indepFun hind_i (hlaw_Y i) ih
      rw [zero_add] at hmap_add
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact ⟨(hlaw_Y i).aemeasurable.add ih.aemeasurable, hmap_add⟩
  exact hsum.congr (.of_forall fun ω ↦ by simp [Y])

/-- A unit-vector linear combination $\sum_i u_i X_i$ ($\|u\|_2^2 = 1$) of i.i.d. standard
Gaussian random variables has standard normal law $\mathcal{N}(0, 1)$ (`article.tex:582`). -/
theorem hasLaw_dotProduct_gaussianReal_std
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι] {P : Measure Ω₀}
    {X : ι → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    {u : ι → ℝ} (hu : dotProduct u u = 1) :
    HasLaw (fun ω ↦ ∑ i : ι, u i * X i ω) (gaussianReal 0 1) P := by
  have hsum := hasLaw_finset_sum_mul_gaussianReal_std hindep hX u Finset.univ
  have hv : (∑ i : ι, NNReal.mk (u i ^ 2) (sq_nonneg (u i))) = 1 := by
    ext
    push_cast
    change (∑ i : ι, u i ^ 2) = 1
    simpa [dotProduct, sq] using hu
  rw [hv] at hsum
  exact hsum

/-- For any matrix $Q \in \mathbb{R}^{(\prod_s m_s) \times 2}$ with orthonormal columns and any
i.i.d. standard Gaussian tensor $X$, each coordinate $(Q^T \mathrm{vec}(X))_k$ ($k \in \{0, 1\}$)
has standard normal distribution $\mathcal{N}(0, 1)$ (`article.tex:582`). -/
theorem hasLaw_proj_coord_gaussianReal_std
    {d : ℕ} {m : Fin d → ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : ((s : Fin d) → Fin (m s)) → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    {Q : Matrix (Fin (∏ s, m s)) (Fin 2) ℝ} (hQ : Q.IsOrthonormalCols) (k : Fin 2) :
    HasLaw (fun ω ↦ (Qᵀ *ᵥ colMajorVecEquiv ℝ m (fun i ↦ X i ω)) k)
      (gaussianReal 0 1) P := by
  let e := colMajorEquiv m
  let u : ((s : Fin d) → Fin (m s)) → ℝ := fun i ↦ Q (e i) k
  have hu : dotProduct u u = 1 := by
    have hQ' : (Qᵀ * Q) k k = 1 := by
      rw [isOrthonormalCols_iff.mp hQ, Matrix.one_apply_eq]
    change (∑ i : (s : Fin d) → Fin (m s), Q (e i) k * Q (e i) k) = 1
    rw [Equiv.sum_comp e (fun p ↦ Q p k * Q p k)]
    simpa [Matrix.mul_apply] using hQ'
  have hlaw := hasLaw_dotProduct_gaussianReal_std hindep hX hu
  refine hlaw.congr (.of_forall fun ω ↦ ?_)
  dsimp only [u]
  change (∑ p : Fin (∏ s, m s), Q p k * (colMajorVecEquiv ℝ m (fun i ↦ X i ω)) p) =
    ∑ i : (s : Fin d) → Fin (m s), Q (e i) k * X i ω
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [e, colMajorVecEquiv_apply]

private theorem four_le_pi_mul_log_four : 4 ≤ Real.pi * Real.log 4 := by
  have hpi : 3 ≤ Real.pi := by
    have hsin := Real.abs_sin_le_abs (x := Real.pi / 6)
    rw [Real.sin_pi_div_six, abs_of_pos (by norm_num), abs_of_pos (by positivity)] at hsin
    linarith
  have h1 : (14 / 15 : ℝ) ≤ Real.exp (-1 / 15) := by
    linarith [Real.add_one_le_exp (-1 / 15 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-(4 / 3 : ℝ)) := by
    calc (1 / 4 : ℝ)
        ≤ (14 / 15 : ℝ) ^ 20 := by norm_num
      _ ≤ (Real.exp (-1 / 15)) ^ 20 := pow_le_pow_left₀ (by norm_num) h1 20
      _ = Real.exp (-(4 / 3 : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          norm_num
  have hexp_le : Real.exp (4 / 3 : ℝ) ≤ 4 := by
    rw [Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos _)] at h2
    linarith
  have hlog : (4 / 3 : ℝ) ≤ Real.log 4 := by
    rw [← Real.log_exp (4 / 3 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  nlinarith

/-- **Union bound over a finite orthonormal projector grid** (`\label{eq:unionbound}`,
`article.tex:583-587`): for an i.i.d. $\mathcal{N}(0, 1)$ tensor $X$, any nonempty finite set
$S \subseteq \mathcal{Q}_{2,\infty}$ of cardinality $|S| \le \chi$ with $\chi \ge 4$, and any
$t \ge 0$, setting $n(\omega) = \mathrm{vec}(X(\omega))$ and
$s = \sqrt{2 \ln \chi} + t / \sqrt{2}$:
1. $\mathbb{P}\{\max_{Q_j \in S} \|Q_j^T n\|_2 > 2 \sqrt{\ln \chi} + t\} \le
   4 \chi \mathbb{P}\{\mathcal{N}(0, 1) > s\}$,
2. $4 \chi \mathbb{P}\{\mathcal{N}(0, 1) > s\} \le \chi e^{-s^2 / 2}$,
3. $\chi e^{-s^2 / 2} \le e^{-t^2 / 4}$. -/
theorem measureReal_finset_sup_projNorm_gt_le
    {d m : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : (Fin d → Fin m) → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P)
    {S : Finset (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ)}
    (hS_sub : (S : Set (Matrix (Fin (∏ _ : Fin d, m)) (Fin 2) ℝ)) ⊆
      q2Infty (fun _ : Fin d ↦ m))
    (hS_ne : S.Nonempty) {χ t : ℝ} (hS_card : (S.card : ℝ) ≤ χ)
    (hχ : 4 ≤ χ) (ht : 0 ≤ t) :
    let n : Ω₀ → Fin (∏ _ : Fin d, m) → ℝ :=
      fun ω ↦ colMajorVecEquiv ℝ (fun _ : Fin d ↦ m) (fun i ↦ X i ω)
    let s : ℝ := Real.sqrt (2 * Real.log χ) + t / Real.sqrt 2
    P.real {ω | 2 * Real.sqrt (Real.log χ) + t <
        S.sup' hS_ne (fun Q_j ↦ projNorm Q_j (n ω))} ≤
      4 * χ * (gaussianReal 0 1).real {x : ℝ | s < x} ∧
    4 * χ * (gaussianReal 0 1).real {x : ℝ | s < x} ≤
      χ * Real.exp (-s ^ 2 / 2) ∧
    χ * Real.exp (-s ^ 2 / 2) ≤ Real.exp (-t ^ 2 / 4) := by
  intro n s
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlogχ_ge : Real.log 4 ≤ Real.log χ := Real.log_le_log (by norm_num) hχ
  have hlogχ_pos : 0 < Real.log χ := lt_of_lt_of_le hlog4_pos hlogχ_ge
  have hs_pos : 0 < s := by
    dsimp only [s]
    positivity
  have hr_eq : 2 * Real.sqrt (Real.log χ) + t = Real.sqrt 2 * s := by
    dsimp only [s]
    have hsqrt2 : Real.sqrt 2 * Real.sqrt (2 * Real.log χ) = 2 * Real.sqrt (Real.log χ) := by
      rw [Real.sqrt_mul zero_le_two, ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    have hdiv : Real.sqrt 2 * (t / Real.sqrt 2) = t :=
      mul_div_cancel₀ t (Real.sqrt_pos.mpr zero_lt_two).ne'
    linarith
  have hsingle : ∀ Q_j ∈ S,
      P.real {ω | 2 * Real.sqrt (Real.log χ) + t < projNorm Q_j (n ω)} ≤
        4 * (gaussianReal 0 1).real {x : ℝ | s < x} := fun Q_j hQj ↦ by
    have hQj_orth : Q_j.IsOrthonormalCols := (mem_q2Infty_iff.mp (hS_sub hQj)).1
    have hlaw0 := hasLaw_proj_coord_gaussianReal_std hindep hX hQj_orth 0
    have hlaw1 := hasLaw_proj_coord_gaussianReal_std hindep hX hQj_orth 1
    have hsub_Q : {ω | 2 * Real.sqrt (Real.log χ) + t < projNorm Q_j (n ω)} ⊆
        {ω | s < |(Q_jᵀ *ᵥ n ω) 0|} ∪ {ω | s < |(Q_jᵀ *ᵥ n ω) 1|} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rw [hr_eq] at hω
      have hsq : (Real.sqrt 2 * s) ^ 2 < projNorm Q_j (n ω) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_pos (by positivity), abs_of_nonneg (projNorm_nonneg _ _)])
      rw [mul_pow, Real.sq_sqrt zero_le_two, sq_projNorm_eq] at hsq
      by_contra! hnot
      have h0 : ((Q_jᵀ *ᵥ n ω) 0) ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnot.1 2
      have h1 : ((Q_jᵀ *ᵥ n ω) 1) ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnot.2 2
      linarith
    calc P.real {ω | 2 * Real.sqrt (Real.log χ) + t < projNorm Q_j (n ω)}
        ≤ P.real ({ω | s < |(Q_jᵀ *ᵥ n ω) 0|} ∪ {ω | s < |(Q_jᵀ *ᵥ n ω) 1|}) :=
          measureReal_mono hsub_Q (measure_ne_top P _)
      _ ≤ P.real {ω | s < |(Q_jᵀ *ᵥ n ω) 0|} + P.real {ω | s < |(Q_jᵀ *ᵥ n ω) 1|} :=
          measureReal_union_le _ _
      _ ≤ 2 * (gaussianReal 0 1).real {x : ℝ | s < x} +
            2 * (gaussianReal 0 1).real {x : ℝ | s < x} :=
          add_le_add (HasLaw.measureReal_abs_gt_gaussianReal_std_le hlaw0 hs_pos).1
            (HasLaw.measureReal_abs_gt_gaussianReal_std_le hlaw1 hs_pos).1
      _ = 4 * (gaussianReal 0 1).real {x : ℝ | s < x} := by ring
  have hsub_sup :
      {ω | 2 * Real.sqrt (Real.log χ) + t < S.sup' hS_ne (fun Q_j ↦ projNorm Q_j (n ω))} ⊆
        ⋃ Q_j ∈ S, {ω | 2 * Real.sqrt (Real.log χ) + t < projNorm Q_j (n ω)} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Finset.lt_sup'_iff, Set.mem_iUnion, exists_prop] at hω ⊢
    exact hω
  have hpart1 :
      P.real {ω | 2 * Real.sqrt (Real.log χ) + t <
          S.sup' hS_ne (fun Q_j ↦ projNorm Q_j (n ω))} ≤
        4 * χ * (gaussianReal 0 1).real {x : ℝ | s < x} := by
    calc P.real {ω | 2 * Real.sqrt (Real.log χ) + t <
            S.sup' hS_ne (fun Q_j ↦ projNorm Q_j (n ω))}
        ≤ P.real (⋃ Q_j ∈ S, {ω | 2 * Real.sqrt (Real.log χ) + t < projNorm Q_j (n ω)}) :=
          measureReal_mono hsub_sup (measure_ne_top P _)
      _ ≤ ∑ Q_j ∈ S, P.real {ω | 2 * Real.sqrt (Real.log χ) + t < projNorm Q_j (n ω)} :=
          measureReal_biUnion_finset_le S _
      _ ≤ ∑ _Q_j ∈ S, 4 * (gaussianReal 0 1).real {x : ℝ | s < x} :=
          Finset.sum_le_sum hsingle
      _ = (S.card : ℝ) * (4 * (gaussianReal 0 1).real {x : ℝ | s < x}) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ χ * (4 * (gaussianReal 0 1).real {x : ℝ | s < x}) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = 4 * χ * (gaussianReal 0 1).real {x : ℝ | s < x} := by ring
  have hpart2 :
      4 * χ * (gaussianReal 0 1).real {x : ℝ | s < x} ≤ χ * Real.exp (-s ^ 2 / 2) := by
    have h4_le : 4 ≤ s * Real.sqrt (2 * Real.pi) := by
      have hs_ge : Real.sqrt (2 * Real.log χ) ≤ s := by
        dsimp only [s]; linarith [show 0 ≤ t / Real.sqrt 2 by positivity]
      have hsq16 : (4 : ℝ) ^ 2 ≤ (Real.sqrt (2 * Real.log χ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h4 : 4 ≤ Real.pi * Real.log χ :=
          four_le_pi_mul_log_four.trans (mul_le_mul_of_nonneg_left hlogχ_ge Real.pi_nonneg)
        linarith
      have hsqrt4 : 4 ≤ Real.sqrt (2 * Real.log χ) * Real.sqrt (2 * Real.pi) :=
        (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq16
      exact hsqrt4.trans (mul_le_mul_of_nonneg_right hs_ge (Real.sqrt_nonneg _))
    have hcoeff_le : 4 * (1 / (s * Real.sqrt (2 * Real.pi))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      exact h4_le
    calc 4 * χ * (gaussianReal 0 1).real {x : ℝ | s < x}
        ≤ 4 * χ * ((1 / (s * Real.sqrt (2 * Real.pi))) * Real.exp (-s ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (measureReal_gaussianReal_std_gt_le hs_pos) (by positivity)
      _ = χ * (4 * (1 / (s * Real.sqrt (2 * Real.pi)))) * Real.exp (-s ^ 2 / 2) := by ring
      _ ≤ χ * 1 * Real.exp (-s ^ 2 / 2) := by
          gcongr
      _ = χ * Real.exp (-s ^ 2 / 2) := by ring
  have hpart3 : χ * Real.exp (-s ^ 2 / 2) ≤ Real.exp (-t ^ 2 / 4) := by
    have hχ_exp : χ = Real.exp (Real.log χ) := (Real.exp_log (by linarith)).symm
    rw [hχ_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hs_sq : (Real.sqrt (2 * Real.log χ)) ^ 2 = 2 * Real.log χ :=
      Real.sq_sqrt (by positivity)
    have htsq : (t / Real.sqrt 2) ^ 2 = t ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt zero_le_two]
    have hcross : 0 ≤ Real.sqrt (2 * Real.log χ) * (t / Real.sqrt 2) := by positivity
    have hexpand : s ^ 2 = 2 * Real.log χ + t ^ 2 / 2 +
        2 * (Real.sqrt (2 * Real.log χ) * (t / Real.sqrt 2)) := by
      dsimp only [s]
      linear_combination hs_sq + htsq
    linarith
  exact ⟨hpart1, hpart2, hpart3⟩

end UnionBound

/-! ### 3. Laurent–Massart Chi-Squared Concentration (`\label{eq:chi2bound}`) -/

section ChiSquaredConcentration

/-- The squared Euclidean norm $\|\mathrm{vec}(\mathbf{N})\|_2^2$ equals the sum of squared tensor
entries $\sum_i \mathbf{N}_i^2$. -/
theorem norm_toLp_colMajorVecEquiv_sq_eq_sum_sq {d : ℕ} {m : Fin d → ℕ}
    (N : ((s : Fin d) → Fin (m s)) → ℝ) :
    ‖WithLp.toLp 2 (colMajorVecEquiv ℝ m N)‖ ^ 2 =
      ∑ i : (s : Fin d) → Fin (m s), N i ^ 2 := by
  rw [norm_toLp_sq_eq_dotProduct_self, dotProduct_colMajorVecEquiv_eq_frobeniusInner,
    frobeniusInner_def]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (N i)).symm

/-- For an i.i.d. standard Gaussian family $X : \iota \to \Omega_0 \to \mathbb{R}$ on a finite
index type $\iota$, the centered chi-squared sum $\sum_i X_i^2 - |\iota|$ has a two-sided sub-gamma
moment-generating function with variance factor $2 |\iota|$ and scale parameter $2$
(`article.tex:600-603`). -/
theorem hasTwoSidedSubGammaMGF_sum_sq_sub_card_gaussianReal_std
    {Ω₀ ι : Type*} [MeasurableSpace Ω₀] [Fintype ι] {P : Measure Ω₀}
    {X : ι → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    HasTwoSidedSubGammaMGF
      (fun ω ↦ (∑ i : ι, X i ω ^ 2) - (Fintype.card ι : ℝ))
      (2 * (Fintype.card ι : ℝ≥0)) 2 P := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hchi1 (i : ι) : HasTwoSidedSubGammaMGF (fun ω ↦ X i ω ^ 2 - 1) 2 2 P := by
    have hlaw_sq : HasLaw (fun ω ↦ X i ω ^ 2) (chiSquaredMeasure 1) P :=
      (⟨by fun_prop, gaussianReal_map_sq⟩ :
        HasLaw (fun x : ℝ ↦ x ^ 2) (chiSquaredMeasure 1) (gaussianReal 0 1)).comp (hX i)
    have hbase := hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure 1
    simp only [NNReal.coe_one, mul_one] at hbase
    rw [← hlaw_sq.map_eq] at hbase
    exact HasTwoSidedSubGammaMGF.of_map (X := fun y : ℝ ↦ y - 1) hlaw_sq.aemeasurable hbase
  have hindep_term : iIndepFun (fun i ω ↦ X i ω ^ 2 - 1) P :=
    hindep.comp (fun _ x ↦ x ^ 2 - 1) (fun _ ↦ by fun_prop)
  have hsum := HasTwoSidedSubGammaMGF.sum_of_iIndepFun hindep_term (s := Finset.univ)
    (v := fun _ ↦ 2) (c := fun _ ↦ 2) (fun i _ ↦ hchi1 i)
  have hv : (∑ _i : ι, (2 : ℝ≥0)) = 2 * (Fintype.card ι : ℝ≥0) := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc : Finset.univ.sup (fun _ : ι ↦ (2 : ℝ≥0)) ≤ 2 :=
    Finset.sup_le fun _ _ ↦ le_rfl
  refine (hsum.mono hv.le hc).congr (.of_forall fun ω ↦ ?_)
  simp [Finset.sum_sub_distrib]

private theorem sq_rpow_half_eq_nat_pow {d m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (m : ℝ) ^ d := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_natCast ((m : ℝ) ^ ((d : ℝ) / 2)) 2,
    ← Real.rpow_mul hm_pos.le]
  congr 1
  push_cast
  ring

private theorem two_le_rpow_half_of_two_le {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    (2 : ℝ) ≤ (m : ℝ) ^ ((d : ℝ) / 2) := by
  have hsq : (2 : ℝ) ^ 2 ≤ ((m : ℝ) ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [sq_rpow_half_eq_nat_pow (by omega)]
    have h4 : 2 ^ 2 ≤ m ^ d := by
      calc 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
        _ ≤ m ^ d := Nat.pow_le_pow_left hm d
    exact_mod_cast h4
  exact (sq_le_sq₀ zero_le_two (by positivity)).mp hsq

/-- **Upper-tail Laurent–Massart Euclidean norm bound** (`article.tex:600-609`): for $d \ge 2$,
$m \ge 2$, and an i.i.d. $\mathcal{N}(0, 1)$ tensor $X : (\mathrm{Fin}\,d \to \mathrm{Fin}\,m) \to
\Omega_0 \to \mathbb{R}$ with $n(\omega) = \mathrm{vec}(X(\omega))$,
$$\mathbb{P}\left\{\|n\|_2 > \frac{4}{3} m^{d/2}\right\} \le
  e^{-m^{d/2} / 8} \le 2 e^{-m^{d/2} / 8}.$$ -/
theorem measureReal_norm_toLp_gt_four_thirds_le
    {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : (Fin d → Fin m) → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    let n : Ω₀ → Fin (∏ _ : Fin d, m) → ℝ :=
      fun ω ↦ colMajorVecEquiv ℝ (fun _ : Fin d ↦ m) (fun i ↦ X i ω)
    P.real {ω | (4 / 3 : ℝ) * (m : ℝ) ^ ((d : ℝ) / 2) < ‖WithLp.toLp 2 (n ω)‖} ≤
      Real.exp (-((m : ℝ) ^ ((d : ℝ) / 2)) / 8) ∧
    P.real {ω | (4 / 3 : ℝ) * (m : ℝ) ^ ((d : ℝ) / 2) < ‖WithLp.toLp 2 (n ω)‖} ≤
      2 * Real.exp (-((m : ℝ) ^ ((d : ℝ) / 2)) / 8) := by
  intro n
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let u : ℝ := (m : ℝ) ^ ((d : ℝ) / 2)
  have hu_ge_two : 2 ≤ u := two_le_rpow_half_of_two_le hd hm
  have hu_sq : u ^ 2 = (m : ℝ) ^ d := sq_rpow_half_eq_nat_pow (by omega)
  let x : ℝ := u / 8
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hsg := (hasTwoSidedSubGammaMGF_sum_sq_sub_card_gaussianReal_std hindep hX).right
  have htail := hsg.measureReal_gt_quantile_le (s := x) hx_nonneg
  have hcard : (Fintype.card (Fin d → Fin m) : ℝ) = u ^ 2 := by
    rw [hu_sq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hcard_nn : ((2 * (Fintype.card (Fin d → Fin m) : ℝ≥0) : ℝ≥0) : ℝ) = 2 * u ^ 2 := by
    push_cast
    rw [hcard]
  have hthresh :
      Real.sqrt (2 * ((2 * (Fintype.card (Fin d → Fin m) : ℝ≥0) : ℝ≥0) : ℝ) * x) +
        ((2 : ℝ≥0) : ℝ) * x ≤ (7 / 9 : ℝ) * u ^ 2 := by
    rw [hcard_nn]
    push_cast
    dsimp only [x]
    have hsqrt_le : Real.sqrt (2 * (2 * u ^ 2) * (u / 8)) ≤ (47 / 72 : ℝ) * u ^ 2 := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg u]
    have hlin : 2 * (u / 8) ≤ (1 / 8 : ℝ) * u ^ 2 := by nlinarith
    linarith
  have hsub :
      {ω | (4 / 3 : ℝ) * u < ‖WithLp.toLp 2 (n ω)‖} ⊆
        {ω | Real.sqrt (2 * ((2 * (Fintype.card (Fin d → Fin m) : ℝ≥0) : ℝ≥0) : ℝ) * x) +
          ((2 : ℝ≥0) : ℝ) * x <
          (∑ i : Fin d → Fin m, X i ω ^ 2) - (Fintype.card (Fin d → Fin m) : ℝ)} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsq : ((4 / 3 : ℝ) * u) ^ 2 < ‖WithLp.toLp 2 (n ω)‖ ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_pos (by positivity), abs_of_nonneg (norm_nonneg _)])
      rw [norm_toLp_colMajorVecEquiv_sq_eq_sum_sq] at hsq
      rw [hcard]
      linarith
  have h1 : P.real {ω | (4 / 3 : ℝ) * u < ‖WithLp.toLp 2 (n ω)‖} ≤ Real.exp (-u / 8) := by
    calc P.real {ω | (4 / 3 : ℝ) * u < ‖WithLp.toLp 2 (n ω)‖}
        ≤ Real.exp (-x) := (measureReal_mono hsub (measure_ne_top P _)).trans htail
      _ = Real.exp (-u / 8) := by dsimp [x]; ring_nf
  exact ⟨h1, h1.trans (by linarith [Real.exp_pos (-u / 8)])⟩

/-- **Two-sided Laurent–Massart chi-squared concentration bound** (`\label{eq:chi2bound}`,
`article.tex:601-603`): for $1 \le m$ and $64 \le m^d$, an i.i.d. $\mathcal{N}(0, 1)$ tensor
$X : (\mathrm{Fin}\,d \to \mathrm{Fin}\,m) \to \Omega_0 \to \mathbb{R}$ with
$n(\omega) = \mathrm{vec}(X(\omega))$ satisfies
$$\mathbb{P}\left\{\left|\|n\|_2^2 - m^d\right| \le \frac{m^d}{2}\right\} \ge
  \mathbb{P}\left\{\left|\|n\|_2^2 - m^d\right| \le
    \frac{m^d}{4} + \frac{m^{d/2}}{4}\right\} \ge
  1 - 2 e^{-m^{d/2} / 8}.$$ -/
theorem one_sub_two_mul_exp_le_measureReal_abs_norm_sq_sub_le
    {d m : ℕ} (hm : 1 ≤ m) (hmd : 64 ≤ m ^ d)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {X : (Fin d → Fin m) → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    let n : Ω₀ → Fin (∏ _ : Fin d, m) → ℝ :=
      fun ω ↦ colMajorVecEquiv ℝ (fun _ : Fin d ↦ m) (fun i ↦ X i ω)
    1 - 2 * Real.exp (-((m : ℝ) ^ ((d : ℝ) / 2)) / 8) ≤
      P.real {ω | |‖WithLp.toLp 2 (n ω)‖ ^ 2 - (m : ℝ) ^ d| ≤
        (m : ℝ) ^ d / 4 + (m : ℝ) ^ ((d : ℝ) / 2) / 4} ∧
    P.real {ω | |‖WithLp.toLp 2 (n ω)‖ ^ 2 - (m : ℝ) ^ d| ≤
        (m : ℝ) ^ d / 4 + (m : ℝ) ^ ((d : ℝ) / 2) / 4} ≤
      P.real {ω | |‖WithLp.toLp 2 (n ω)‖ ^ 2 - (m : ℝ) ^ d| ≤ (m : ℝ) ^ d / 2} := by
  intro n
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let u : ℝ := (m : ℝ) ^ ((d : ℝ) / 2)
  have hu_sq : u ^ 2 = (m : ℝ) ^ d := sq_rpow_half_eq_nat_pow hm
  have hu_ge_eight : 8 ≤ u := by
    have hsq : (8 : ℝ) ^ 2 ≤ u ^ 2 := by
      rw [hu_sq]
      exact_mod_cast hmd
    exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq
  let x : ℝ := u / 8
  have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
  have hsg := hasTwoSidedSubGammaMGF_sum_sq_sub_card_gaussianReal_std hindep hX
  have htail := hsg.measureReal_abs_gt_quantile_le (s := x) hx_nonneg
  have hcard : (Fintype.card (Fin d → Fin m) : ℝ) = (m : ℝ) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have hcard_nn : ((2 * (Fintype.card (Fin d → Fin m) : ℝ≥0) : ℝ≥0) : ℝ) = 2 * u ^ 2 := by
    push_cast
    rw [hcard, hu_sq]
  have hq_le :
      Real.sqrt (2 * ((2 * (Fintype.card (Fin d → Fin m) : ℝ≥0) : ℝ≥0) : ℝ) * x) +
        ((2 : ℝ≥0) : ℝ) * x ≤ (m : ℝ) ^ d / 4 + u / 4 := by
    rw [hcard_nn, ← hu_sq]
    push_cast
    dsimp only [x]
    have hsqrt_le : Real.sqrt (2 * (2 * u ^ 2) * (u / 8)) ≤ u ^ 2 / 4 := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg u]
    linarith
  let E : Set Ω₀ :=
    {ω | |‖WithLp.toLp 2 (n ω)‖ ^ 2 - (m : ℝ) ^ d| ≤ (m : ℝ) ^ d / 4 + u / 4}
  have hsub_compl :
      Eᶜ ⊆
        {ω | Real.sqrt (2 * ((2 * (Fintype.card (Fin d → Fin m) : ℝ≥0) : ℝ≥0) : ℝ) * x) +
          ((2 : ℝ≥0) : ℝ) * x <
          |(∑ i : Fin d → Fin m, X i ω ^ 2) - (Fintype.card (Fin d → Fin m) : ℝ)|} :=
    fun ω hω ↦ by
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
      rw [norm_toLp_colMajorVecEquiv_sq_eq_sum_sq] at hω
      rw [hcard]
      exact hq_le.trans_lt hω
  have hcompl_le : P.real Eᶜ ≤ 2 * Real.exp (-u / 8) := by
    calc P.real Eᶜ
        ≤ 2 * Real.exp (-x) := (measureReal_mono hsub_compl (measure_ne_top P _)).trans htail
      _ = 2 * Real.exp (-u / 8) := by dsimp [x]; ring_nf
  have huniv : (1 : ℝ) ≤ P.real E + P.real Eᶜ := by
    rw [← probReal_univ (μ := P), ← Set.union_compl_self E]
    exact measureReal_union_le E Eᶜ
  have hsub2 : E ⊆ {ω | |‖WithLp.toLp 2 (n ω)‖ ^ 2 - (m : ℝ) ^ d| ≤ (m : ℝ) ^ d / 2} :=
    fun ω hω ↦ by
      simp only [E, Set.mem_ofPred_eq] at hω ⊢
      have hu_le : u / 4 ≤ (m : ℝ) ^ d / 4 := by
        rw [← hu_sq]
        nlinarith
      linarith
  exact ⟨by linarith, measureReal_mono hsub2 (measure_ne_top P _)⟩

end ChiSquaredConcentration

/-! ### 4. Parameter Balancing and Theorem 4.1 (`\label{th:main}`, `article.tex:276-282`) -/

section ParameterBalancingAndMainTheorem

/-- **Sufficient balancing condition for discretization errors** (`\label{eq:balancecrude}`,
`\label{eq:balancechi}`–`\label{eq:balancezeta}`, `article.tex:595-609`): if
$2 \sqrt{\ln \chi} \le \mathcal{G} / 3$, $\delta \le \mathcal{G} / (4 m^{d/2})$,
$\zeta \le \mathcal{G} / (4 m^{d/2})$, and $\|n\|_2 \le \frac{4}{3} m^{d/2}$, then
$\delta \|n\|_2 \le \mathcal{G} / 3$, $\zeta \|n\|_2 \le \mathcal{G} / 3$, and
$2 \sqrt{\ln \chi} + (\delta + \zeta) \|n\|_2 \le \mathcal{G}$. -/
theorem proj_discretization_le_of_balancing
    {d m M : ℕ} (hm : 1 ≤ m) {χ δ ζ G : ℝ} {n : Fin M → ℝ}
    (hχ : 2 * Real.sqrt (Real.log χ) ≤ G / 3)
    (hδ : δ ≤ G / (4 * (m : ℝ) ^ ((d : ℝ) / 2)))
    (hζ : ζ ≤ G / (4 * (m : ℝ) ^ ((d : ℝ) / 2)))
    (hn : ‖WithLp.toLp 2 n‖ ≤ (4 / 3 : ℝ) * (m : ℝ) ^ ((d : ℝ) / 2))
    (hδ0 : 0 ≤ δ) :
    δ * ‖WithLp.toLp 2 n‖ ≤ G / 3 ∧
    ζ * ‖WithLp.toLp 2 n‖ ≤ G / 3 ∧
    2 * Real.sqrt (Real.log χ) + (δ + ζ) * ‖WithLp.toLp 2 n‖ ≤ G := by
  let m_half : ℝ := (m : ℝ) ^ ((d : ℝ) / 2)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : 0 < m_half := Real.rpow_pos_of_pos hm_pos _
  have hGdiv : 0 ≤ G / (4 * m_half) := hδ0.trans hδ
  have h1 : δ * ‖WithLp.toLp 2 n‖ ≤ G / 3 := by
    calc δ * ‖WithLp.toLp 2 n‖
        ≤ (G / (4 * m_half)) * ((4 / 3 : ℝ) * m_half) :=
          mul_le_mul hδ hn (norm_nonneg _) hGdiv
      _ = G / 3 := by field_simp [hm0.ne']
  have h2 : ζ * ‖WithLp.toLp 2 n‖ ≤ G / 3 := by
    calc ζ * ‖WithLp.toLp 2 n‖
        ≤ (G / (4 * m_half)) * ((4 / 3 : ℝ) * m_half) :=
          mul_le_mul hζ hn (norm_nonneg _) hGdiv
      _ = G / 3 := by field_simp [hm0.ne']
  exact ⟨h1, h2, by linarith⟩

/-- Explicit absolute constant $\mu = 120$ for Theorem 4.1 (`\label{th:main}`,
`article.tex:278-281, 631-635`). -/
def muMain : ℝ := 120

theorem muMain_def : muMain = 120 := by rfl

theorem muMain_pos : 0 < muMain := by
  rw [muMain_def]
  norm_num

/-- Explicit balancing target $\mathcal{G} = \mu_{\mathrm{main}} \sqrt{m d^2 \ln m}$
(`article.tex:633`). -/
noncomputable def mainG (d m : ℕ) : ℝ :=
  muMain * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m)

theorem mainG_def (d m : ℕ) :
    mainG d m = muMain * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) := by rfl

/-- Explicit condition-number threshold
$\Omega = \max\left(d, (52 m^{d/2} / \mathcal{G})^4\right)$ (`article.tex:612`). -/
noncomputable def mainOmega (d m : ℕ) : ℝ :=
  max (d : ℝ) ((4 * 13 * (m : ℝ) ^ ((d : ℝ) / 2) / mainG d m) ^ 4)

theorem mainOmega_def (d m : ℕ) :
    mainOmega d m = max (d : ℝ) ((4 * 13 * (m : ℝ) ^ ((d : ℝ) / 2) / mainG d m) ^ 4) := by rfl

/-- Explicit grid-accuracy parameter $\zeta = \min\left(1, \mathcal{G} / (4 m^{d/2})\right)$
(`article.tex:608, 622`). -/
noncomputable def mainZeta (d m : ℕ) : ℝ :=
  min 1 (mainG d m / (4 * (m : ℝ) ^ ((d : ℝ) / 2)))

theorem mainZeta_def (d m : ℕ) :
    mainZeta d m = min 1 (mainG d m / (4 * (m : ℝ) ^ ((d : ℝ) / 2))) := by rfl

/-- Explicit finite projector grid cardinality bound
$\chi = (24 \Omega^2 / \zeta)^{2 m d}$ (`\label{eq:chidef}`, `article.tex:575, 616`). -/
noncomputable def mainChi (d m : ℕ) : ℝ :=
  (24 * (mainOmega d m) ^ 2 / mainZeta d m) ^ (2 * m * d)

theorem mainChi_def (d m : ℕ) :
    mainChi d m = (24 * (mainOmega d m) ^ 2 / mainZeta d m) ^ (2 * m * d) := by rfl

/-- Logarithmic expansion of $\chi = (24 \Omega^2 / \zeta)^{2 m d}$ (`\label{eq:almost}`,
`article.tex:619-621`). -/
theorem log_chi_eq (d m : ℕ) {Ω ζ : ℝ} (hΩ : 0 < Ω) (hζ : 0 < ζ) :
    Real.log ((24 * Ω ^ 2 / ζ) ^ (2 * m * d)) =
      2 * (m : ℝ) * (d : ℝ) * Real.log 24 +
        4 * (m : ℝ) * (d : ℝ) * Real.log Ω -
        2 * (m : ℝ) * (d : ℝ) * Real.log ζ := by
  rw [Real.log_pow, Real.log_div (by positivity) hζ.ne',
    Real.log_mul (by norm_num) (pow_ne_zero 2 hΩ.ne'), Real.log_pow]
  push_cast
  ring

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [h4, Real.log_pow]
    norm_num
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have h1 := four_le_pi_mul_log_four
  have hlog_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith

private theorem two_hundred_forty_le_mainG {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    240 ≤ mainG d m := by
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log m :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hm_ge)
  have hmlog : (1 : ℝ) ≤ (m : ℝ) * Real.log m := by nlinarith
  have hsq : (2 : ℝ) ^ 2 ≤ (m : ℝ) * (d : ℝ) ^ 2 * Real.log m := by
    have hd2 : (2 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ zero_le_two hd_ge 2
    nlinarith
  have hsqrt : (2 : ℝ) ≤ Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) :=
    (sq_le_sq₀ zero_le_two (Real.sqrt_nonneg _)).mp
      (by rwa [Real.sq_sqrt (by positivity)])
  rw [mainG_def, muMain_def]
  linarith

/-- Basic positivity and admissibility properties of the explicit parameters
$\mathcal{G}, \Omega, \zeta, \chi$ for $d \ge 2, m \ge 2$:
$0 < \mathcal{G}$, $d \le \Omega$, $0 < \zeta \le 1$, and $4 \le \chi$. -/
theorem mainParams_admissible {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    0 < mainG d m ∧
    (d : ℝ) ≤ mainOmega d m ∧
    0 < mainZeta d m ∧
    mainZeta d m ≤ 1 ∧
    4 ≤ mainChi d m := by
  have hG240 := two_hundred_forty_le_mainG hd hm
  have hG_pos : 0 < mainG d m := by linarith
  have hΩ_ge_d : (d : ℝ) ≤ mainOmega d m := le_max_left _ _
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hΩ_ge_two : 2 ≤ mainOmega d m := hd_ge.trans hΩ_ge_d
  have hζ_pos : 0 < mainZeta d m := by
    rw [mainZeta_def, lt_min_iff]
    exact ⟨zero_lt_one, by positivity⟩
  have hζ_le_one : mainZeta d m ≤ 1 := min_le_left _ _
  have hχ_ge_four : 4 ≤ mainChi d m := by
    rw [mainChi_def]
    have hbase : 4 ≤ 24 * (mainOmega d m) ^ 2 / mainZeta d m := by
      rw [le_div_iff₀ hζ_pos]
      nlinarith
    have hexp_pos : 1 ≤ 2 * m * d := by nlinarith
    calc (4 : ℝ)
        = (4 : ℝ) ^ 1 := (pow_one 4).symm
      _ ≤ (4 : ℝ) ^ (2 * m * d) := pow_le_pow_right₀ (by norm_num) hexp_pos
      _ ≤ (24 * (mainOmega d m) ^ 2 / mainZeta d m) ^ (2 * m * d) :=
          pow_le_pow_left₀ (by norm_num) hbase (2 * m * d)
  exact ⟨hG_pos, hΩ_ge_d, hζ_pos, hζ_le_one, hχ_ge_four⟩

/-- Verification of the $\delta$-balancing inequality `\label{eq:balancedelta}`
(`article.tex:607, 611-613`) and the $\zeta$-balancing inequality `\label{eq:balancezeta}`
(`article.tex:608, 622`). -/
theorem mainDelta_and_mainZeta_le {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    13 / (mainOmega d m) ^ (1 / 4 : ℝ) ≤
      mainG d m / (4 * (m : ℝ) ^ ((d : ℝ) / 2)) ∧
    mainZeta d m ≤ mainG d m / (4 * (m : ℝ) ^ ((d : ℝ) / 2)) := by
  have hG_pos : 0 < mainG d m := (mainParams_admissible hd hm).1
  let u : ℝ := (m : ℝ) ^ ((d : ℝ) / 2)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  let A : ℝ := 4 * 13 * u / mainG d m
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hA4_le : A ^ 4 ≤ mainOmega d m := le_max_right _ _
  have hA_le_rpow : A ≤ (mainOmega d m) ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hA4_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : (A ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = A := by
      rw [← Real.rpow_natCast A 4, ← Real.rpow_mul hA_pos.le]
      norm_num
    rwa [h2] at h1
  have hΩ_rpow_pos : 0 < (mainOmega d m) ^ (1 / 4 : ℝ) := hA_pos.trans_le hA_le_rpow
  have hδ : 13 / (mainOmega d m) ^ (1 / 4 : ℝ) ≤ mainG d m / (4 * u) := by
    rw [div_le_div_iff₀ hΩ_rpow_pos (by positivity)]
    have h3 : 4 * 13 * u ≤ (mainOmega d m) ^ (1 / 4 : ℝ) * mainG d m :=
      (div_le_iff₀ hG_pos).mp hA_le_rpow
    linarith
  exact ⟨hδ, min_le_right _ _⟩

/-- Verification of the $\chi$-balancing inequality `\label{eq:balancechi}` and
`\label{eq:mainineq}` (`article.tex:606, 626-635`):
$2 \sqrt{\ln \chi} \le \mathcal{G} / 3$. -/
theorem two_mul_sqrt_log_mainChi_le {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m) :
    2 * Real.sqrt (Real.log (mainChi d m)) ≤ mainG d m / 3 := by
  have hG240 := two_hundred_forty_le_mainG hd hm
  let u : ℝ := (m : ℝ) ^ ((d : ℝ) / 2)
  have hu_ge_two : 2 ≤ u := two_le_rpow_half_of_two_le hd hm
  have hu_sq : u ^ 2 = (m : ℝ) ^ d := sq_rpow_half_eq_nat_pow (by omega)
  have hm_ge_one : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hΩ_le : mainOmega d m ≤ (m : ℝ) ^ (2 * d) := by
    rw [mainOmega_def, max_le_iff]
    constructor
    · have hd_le_pow : d ≤ m ^ (2 * d) := by
        calc d ≤ 2 ^ d := Nat.lt_two_pow_self.le
          _ ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ m ^ (2 * d) := Nat.pow_le_pow_left hm (2 * d)
      exact_mod_cast hd_le_pow
    · have h1 : 4 * 13 * u / mainG d m ≤ u := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      calc (4 * 13 * u / mainG d m) ^ 4
          ≤ u ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = (u ^ 2) ^ 2 := by ring
        _ = (m : ℝ) ^ (2 * d) := by rw [hu_sq, ← pow_mul, mul_comm d 2]
  have hζ_inv_le : 1 / mainZeta d m ≤ (m : ℝ) ^ d := by
    rw [mainZeta_def]
    rcases min_cases 1 (mainG d m / (4 * u)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin, div_one]
      exact one_le_pow₀ hm_ge_one
    · rw [hmin, one_div_div]
      have h1 : 4 * u / mainG d m ≤ u := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h2 : u ≤ (m : ℝ) ^ d := by
        rw [← hu_sq]
        nlinarith
      exact h1.trans h2
  have h24_le : (24 : ℝ) ≤ (m : ℝ) ^ (3 * d) := by
    have h24_nat : 24 ≤ m ^ (3 * d) := by
      calc 24 ≤ 2 ^ 6 := by decide
        _ ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ m ^ (3 * d) := Nat.pow_le_pow_left hm (3 * d)
    exact_mod_cast h24_nat
  have hζ_pos := (mainParams_admissible hd hm).2.2.1
  have hbase_le : 24 * (mainOmega d m) ^ 2 / mainZeta d m ≤ (m : ℝ) ^ (8 * d) := by
    have hΩ2_le : (mainOmega d m) ^ 2 ≤ (m : ℝ) ^ (4 * d) := by
      calc (mainOmega d m) ^ 2
          ≤ ((m : ℝ) ^ (2 * d)) ^ 2 :=
            pow_le_pow_left₀ (by linarith [(mainParams_admissible hd hm).2.1]) hΩ_le 2
        _ = (m : ℝ) ^ (4 * d) := by rw [← pow_mul]; congr 1; omega
    calc 24 * (mainOmega d m) ^ 2 / mainZeta d m
        = 24 * (mainOmega d m) ^ 2 * (1 / mainZeta d m) := by ring
      _ ≤ (m : ℝ) ^ (3 * d) * (m : ℝ) ^ (4 * d) * (m : ℝ) ^ d := by
          refine mul_le_mul (mul_le_mul h24_le hΩ2_le (by positivity) (by positivity))
            hζ_inv_le (by positivity) (by positivity)
      _ = (m : ℝ) ^ (8 * d) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
  have hχ_le : mainChi d m ≤ (m : ℝ) ^ (16 * m * d ^ 2) := by
    rw [mainChi_def]
    calc (24 * (mainOmega d m) ^ 2 / mainZeta d m) ^ (2 * m * d)
        ≤ ((m : ℝ) ^ (8 * d)) ^ (2 * m * d) :=
          pow_le_pow_left₀ (by positivity) hbase_le (2 * m * d)
      _ = (m : ℝ) ^ (16 * m * d ^ 2) := by
          rw [← pow_mul]
          congr 1
          ring
  have hχ_ge_four := (mainParams_admissible hd hm).2.2.2
  have hlog_le :
      Real.log (mainChi d m) ≤ 16 * ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) := by
    have h1 := Real.log_le_log (by linarith) hχ_le
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hsqrt_le :
      Real.sqrt (Real.log (mainChi d m)) ≤
        4 * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) := by
    have h1 := Real.sqrt_le_sqrt hlog_le
    have h16 : Real.sqrt (16 * ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m)) =
        4 * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) := by
      rw [Real.sqrt_mul (by norm_num),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h16] at h1
  rw [mainG_def, muMain_def]
  have hsqrt_nn : 0 ≤ Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) := Real.sqrt_nonneg _
  linarith

/-- **Theorem 4.1: Gaussian width of the set of rank-two tensors (explicit constant form)**
(`\label{th:main}`, `article.tex:276-282, 558-636`): for $d \ge 2$, $m \ge 2$, any probability
space $(\Omega_0, P)$, any i.i.d. standard normal tensor
$N : (\mathrm{Fin}\,d \to \mathrm{Fin}\,m) \to \Omega_0 \to \mathbb{R}$, and any $t \ge 0$,
$$\mathbb{P}\left\{\sup_{\mathrm{rank}(\mathbf{V}) \le 2,\, \|\mathbf{V}\|_F = 1}
  (\mathbf{N}, \mathbf{V})_F > \mu_{\mathrm{main}} \sqrt{m d^2 \ln m} + t\right\} \le
  e^{-t^2 / 4} + 2 e^{-m^{d/2} / 8}.$$ -/
theorem gaussian_width_rank_two_tail_bound_explicit
    {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N : (Fin d → Fin m) → Ω₀ → ℝ} (hindep : iIndepFun N P)
    (hN : ∀ i, HasLaw (N i) (gaussianReal 0 1) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | muMain * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) + t <
        rankTwoWidthSup (fun i ↦ N i ω)} ≤
      Real.exp (-t ^ 2 / 4) + 2 * Real.exp (-((m : ℝ) ^ ((d : ℝ) / 2)) / 8) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  obtain ⟨hG_pos, hΩ_ge_d, hζ_pos, hζ_le_one, hχ_ge_four⟩ := mainParams_admissible hd hm
  obtain ⟨hδ_le, hζ_le⟩ := mainDelta_and_mainZeta_le hd hm
  have hχ_bal := two_mul_sqrt_log_mainChi_le hd hm
  obtain ⟨S, hS_sub, hS_pos, hS_card, hS_cov⟩ :=
    exists_finite_projector_embedding_twenty_four hd hm hΩ_ge_d hζ_pos hζ_le_one
  have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
  let n : Ω₀ → Fin (∏ _ : Fin d, m) → ℝ :=
    fun ω ↦ colMajorVecEquiv ℝ (fun _ : Fin d ↦ m) (fun i ↦ N i ω)
  let δ : ℝ := 13 / (mainOmega d m) ^ (1 / 4 : ℝ)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hΩ_pos : 0 < mainOmega d m := hd_pos.trans_le hΩ_ge_d
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsub_events :
      {ω | mainG d m + t < rankTwoWidthSup (fun i ↦ N i ω)} ⊆
        {ω | 2 * Real.sqrt (Real.log (mainChi d m)) + t <
          S.sup' hS_ne (fun Q_j ↦ projNorm Q_j (n ω))} ∪
        {ω | (4 / 3 : ℝ) * (m : ℝ) ^ ((d : ℝ) / 2) < ‖WithLp.toLp 2 (n ω)‖} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hnorm : (4 / 3 : ℝ) * (m : ℝ) ^ ((d : ℝ) / 2) < ‖WithLp.toLp 2 (n ω)‖
      · exact Or.inr hnorm
      · push Not at hnorm
        left
        have hdisc :=
          rankTwoWidthSup_le_finset_sup_add hd hm hΩ_ge_d hS_sub hS_ne
            (fun Qt hQt ↦ by
              obtain ⟨Q_j, hQj, _, hspec⟩ := hS_cov Qt hQt
              exact ⟨Q_j, hQj, hspec⟩)
            (fun i ↦ N i ω)
        have hbal :=
          (proj_discretization_le_of_balancing (by omega : 1 ≤ m) hχ_bal hδ_le hζ_le
            hnorm hδ_pos.le).2.2
        linarith
  obtain ⟨hunion1, hunion2, hunion3⟩ :=
    measureReal_finset_sup_projNorm_gt_le hindep hN hS_sub hS_ne hS_card hχ_ge_four ht
  have hgrid_tail :
      P.real {ω | 2 * Real.sqrt (Real.log (mainChi d m)) + t <
          S.sup' hS_ne (fun Q_j ↦ projNorm Q_j (n ω))} ≤
        Real.exp (-t ^ 2 / 4) :=
    (hunion1.trans hunion2).trans hunion3
  have hchi2_tail := (measureReal_norm_toLp_gt_four_thirds_le hd hm hindep hN).2
  rw [← mainG_def]
  calc P.real {ω | mainG d m + t < rankTwoWidthSup (fun i ↦ N i ω)}
      ≤ P.real ({ω | 2 * Real.sqrt (Real.log (mainChi d m)) + t <
            S.sup' hS_ne (fun Q_j ↦ projNorm Q_j (n ω))} ∪
          {ω | (4 / 3 : ℝ) * (m : ℝ) ^ ((d : ℝ) / 2) < ‖WithLp.toLp 2 (n ω)‖}) :=
        measureReal_mono hsub_events (measure_ne_top P _)
    _ ≤ P.real {ω | 2 * Real.sqrt (Real.log (mainChi d m)) + t <
            S.sup' hS_ne (fun Q_j ↦ projNorm Q_j (n ω))} +
          P.real {ω | (4 / 3 : ℝ) * (m : ℝ) ^ ((d : ℝ) / 2) < ‖WithLp.toLp 2 (n ω)‖} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / 4) + 2 * Real.exp (-((m : ℝ) ^ ((d : ℝ) / 2)) / 8) :=
        add_le_add hgrid_tail hchi2_tail

/-- **Theorem 4.1: Gaussian width of the set of rank-two tensors** (`\label{th:main}`,
`article.tex:276-282`): there exists an absolute constant $\mu > 0$ such that for all
$d \ge 2$, $m \ge 2$, any i.i.d. standard Gaussian tensor
$N : (\mathrm{Fin}\,d \to \mathrm{Fin}\,m) \to \Omega_0 \to \mathbb{R}$, and any $t \ge 0$,
$$\mathbb{P}\left\{\sup_{\mathrm{rank}(\mathbf{V}) \le 2,\, \|\mathbf{V}\|_F = 1}
  (\mathbf{N}, \mathbf{V})_F > \mu \sqrt{m d^2 \ln m} + t\right\} \le
  e^{-t^2 / 4} + 2 e^{-m^{d/2} / 8}.$$ -/
theorem gaussian_width_rank_two_tail_bound :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {d m : ℕ}, 2 ≤ d → 2 ≤ m →
        ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
          (N : (Fin d → Fin m) → Ω₀ → ℝ),
          iIndepFun N P →
          (∀ i, HasLaw (N i) (gaussianReal 0 1) P) →
          ∀ {t : ℝ}, 0 ≤ t →
            P.real {ω | μ * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) + t <
                rankTwoWidthSup (fun i ↦ N i ω)} ≤
              Real.exp (-t ^ 2 / 4) + 2 * Real.exp (-((m : ℝ) ^ ((d : ℝ) / 2)) / 8) :=
  ⟨muMain, muMain_pos, fun hd hm _ _ _ _ hindep hN _ ht ↦
    gaussian_width_rank_two_tail_bound_explicit hd hm hindep hN ht⟩

/-- **High-probability rank-one tensor filtration error bound (explicit constant)** combining
Section 3 (`filtrationError_le_two_mul_rankTwoWidthSup`, `\label{eq:gauss}`) with Theorem 4.1
(`\label{th:main}`, `article.tex:205-215, 276-282`). -/
theorem filtrationError_rank_one_tail_bound_explicit
    {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {P_K : ((Fin d → Fin m) → ℝ) → (Fin d → Fin m) → ℝ}
    {T : (Fin d → Fin m) → ℝ} (hT : T ∈ cpLowRankSet (fun _ : Fin d ↦ m) 1)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N : (Fin d → Fin m) → Ω₀ → ℝ} (hindep : iIndepFun N P)
    (hN : ∀ i, HasLaw (N i) (gaussianReal 0 1) P)
    (hPK : ∀ ω, P_K (T + fun i ↦ N i ω) ∈ cpLowRankSet (fun _ : Fin d ↦ m) 1)
    (hHyp : ∀ ω, SatisfiesApproxHyp P_K T (fun i ↦ N i ω))
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | 2 * (muMain * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) + t) <
        filtrationError P_K T (fun i ↦ N i ω)} ≤
      Real.exp (-t ^ 2 / 4) + 2 * Real.exp (-((m : ℝ) ^ ((d : ℝ) / 2)) / 8) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hsub :
      {ω | 2 * (muMain * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) + t) <
          filtrationError P_K T (fun i ↦ N i ω)} ⊆
        {ω | muMain * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) + t <
          rankTwoWidthSup (fun i ↦ N i ω)} :=
    fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hfilt := filtrationError_le_two_mul_rankTwoWidthSup hT (hPK ω) (hHyp ω)
      linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (gaussian_width_rank_two_tail_bound_explicit hd hm hindep hN ht)

/-- **High-probability rank-one tensor filtration error bound** combining Section 3
(`\label{eq:gauss}`) with Theorem 4.1 (`\label{th:main}`, `article.tex:205-215, 276-282`). -/
theorem filtrationError_rank_one_tail_bound :
    ∃ μ : ℝ, 0 < μ ∧
      ∀ {d m : ℕ}, 2 ≤ d → 2 ≤ m →
        ∀ {P_K : ((Fin d → Fin m) → ℝ) → (Fin d → Fin m) → ℝ}
          {T : (Fin d → Fin m) → ℝ},
          T ∈ cpLowRankSet (fun _ : Fin d ↦ m) 1 →
          ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
            (N : (Fin d → Fin m) → Ω₀ → ℝ),
            iIndepFun N P →
            (∀ i, HasLaw (N i) (gaussianReal 0 1) P) →
            (∀ ω, P_K (T + fun i ↦ N i ω) ∈ cpLowRankSet (fun _ : Fin d ↦ m) 1) →
            (∀ ω, SatisfiesApproxHyp P_K T (fun i ↦ N i ω)) →
            ∀ {t : ℝ}, 0 ≤ t →
              P.real {ω | 2 * (μ * Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) + t) <
                  filtrationError P_K T (fun i ↦ N i ω)} ≤
                Real.exp (-t ^ 2 / 4) + 2 * Real.exp (-((m : ℝ) ^ ((d : ℝ) / 2)) / 8) :=
  ⟨muMain, muMain_pos, fun hd hm _ _ hT _ _ _ _ hindep hN hPK hHyp _ ht ↦
    filtrationError_rank_one_tail_bound_explicit hd hm hT hindep hN hPK hHyp ht⟩

end ParameterBalancingAndMainTheorem

/-! ### 5. Section 5 Asymptotic Scaling Identity and Non-Vacuity Witness (`article.tex:658-660`) -/

section AsymptoticScalingAndWitness

/-- **Section 5 asymptotic scaling identity** (`article.tex:658-660`): expressing the Theorem 4.1
leading width term $\sqrt{m d^2 \ln m}$ in terms of the total tensor entry count $M = m^d$ and
dimension $d \ge 1$ ($m \ge 1$),
$$\sqrt{m d^2 \ln m} = \sqrt{\frac{d M^{1/d} \ln M}{M}} \sqrt{M}.$$ -/
theorem sqrt_rank_two_width_scaling_eq {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    let M : ℝ := (m : ℝ) ^ d
    Real.sqrt ((m : ℝ) * (d : ℝ) ^ 2 * Real.log m) =
      Real.sqrt ((d : ℝ) * M ^ (1 / (d : ℝ)) * Real.log M / M) * Real.sqrt M := by
  intro M
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM_pos : 0 < M := pow_pos hm_pos d
  have hM_rpow : M ^ (1 / (d : ℝ)) = (m : ℝ) := by
    dsimp only [M]
    rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul hm_pos.le,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hlogM : Real.log M = (d : ℝ) * Real.log m := by
    dsimp only [M]
    exact Real.log_pow (m : ℝ) d
  have hnum : (d : ℝ) * M ^ (1 / (d : ℝ)) * Real.log M =
      (m : ℝ) * (d : ℝ) ^ 2 * Real.log m := by
    rw [hM_rpow, hlogM]
    ring
  have hnum_nn : 0 ≤ (d : ℝ) * M ^ (1 / (d : ℝ)) * Real.log M := by
    rw [hnum]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog_nn : 0 ≤ Real.log m := Real.log_nonneg hm1
    positivity
  rw [Real.sqrt_div hnum_nn, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hM_pos).ne', hnum]

/-- Concrete joint non-vacuity witness on $d = 3, m = 2$ on the canonical $8$-dimensional product
standard Gaussian probability space $\bigotimes_{i \in \mathrm{Fin}\,3 \to \mathrm{Fin}\,2}
\mathcal{N}(0, 1)$, verifying that all hypotheses of `gaussian_width_rank_two_tail_bound_explicit`
and `filtrationError_rank_one_tail_bound_explicit` hold jointly and yield the high-probability
tail bounds. -/
theorem mainTheorem_joint_nonvacuity_witness :
    let P : Measure ((Fin 3 → Fin 2) → ℝ) :=
      Measure.pi (fun _ : Fin 3 → Fin 2 ↦ gaussianReal 0 1)
    let N : (Fin 3 → Fin 2) → ((Fin 3 → Fin 2) → ℝ) → ℝ := fun i ω ↦ ω i
    let T : (Fin 3 → Fin 2) → ℝ :=
      outerProd (fun _ : Fin 3 ↦ (Pi.single 0 1 : Fin 2 → ℝ))
    let P_K : ((Fin 3 → Fin 2) → ℝ) → (Fin 3 → Fin 2) → ℝ := fun _ ↦ T
    IsProbabilityMeasure P ∧
    iIndepFun N P ∧
    (∀ i, HasLaw (N i) (gaussianReal 0 1) P) ∧
    T ∈ cpLowRankSet (fun _ : Fin 3 ↦ 2) 1 ∧
    (∀ ω, P_K (T + fun i ↦ N i ω) ∈ cpLowRankSet (fun _ : Fin 3 ↦ 2) 1) ∧
    (∀ ω, SatisfiesApproxHyp P_K T (fun i ↦ N i ω)) ∧
    (∀ {t : ℝ}, 0 ≤ t →
      P.real {ω | muMain * Real.sqrt ((2 : ℝ) * (3 : ℝ) ^ 2 * Real.log 2) + t <
          rankTwoWidthSup (fun i ↦ N i ω)} ≤
        Real.exp (-t ^ 2 / 4) + 2 * Real.exp (-((2 : ℝ) ^ ((3 : ℝ) / 2)) / 8)) ∧
    (∀ {t : ℝ}, 0 ≤ t →
      P.real {ω | 2 * (muMain * Real.sqrt ((2 : ℝ) * (3 : ℝ) ^ 2 * Real.log 2) + t) <
          filtrationError P_K T (fun i ↦ N i ω)} ≤
        Real.exp (-t ^ 2 / 4) + 2 * Real.exp (-((2 : ℝ) ^ ((3 : ℝ) / 2)) / 8)) := by
  intro P N T P_K
  have hindep : iIndepFun N P :=
    iIndepFun_pi (μ := fun _ : Fin 3 → Fin 2 ↦ gaussianReal 0 1)
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hN : ∀ i, HasLaw (N i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 3 → Fin 2 ↦ gaussianReal 0 1) i).map_eq⟩
  have hT : T ∈ cpLowRankSet (fun _ : Fin 3 ↦ 2) 1 :=
    mem_cpLowRankSet_iff.mpr (cpRank_outerProd_le_one _)
  have hPK : ∀ ω, P_K (T + fun i ↦ N i ω) ∈ cpLowRankSet (fun _ : Fin 3 ↦ 2) 1 :=
    fun _ ↦ hT
  have hHyp : ∀ ω, SatisfiesApproxHyp P_K T (fun i ↦ N i ω) := fun ω ↦ by
    rw [satisfiesApproxHyp_iff]
    dsimp only [P_K]
    have hsub : T - (T + fun i ↦ N i ω) = -(fun i ↦ N i ω) := by abel
    rw [hsub, frobeniusNorm_neg]
  have hd : 2 ≤ 3 := by decide
  have hm : 2 ≤ 2 := by decide
  refine ⟨inferInstance, hindep, hN, hT, hPK, hHyp, ?_, ?_⟩
  · intro t ht
    exact_mod_cast gaussian_width_rank_two_tail_bound_explicit hd hm hindep hN ht
  · intro t ht
    exact_mod_cast filtrationError_rank_one_tail_bound_explicit hd hm hT hindep hN hPK hHyp ht

end AsymptoticScalingAndWitness

end Papers.arxiv_2312_02088
