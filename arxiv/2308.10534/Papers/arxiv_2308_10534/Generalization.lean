module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunglip Bae, Jang Ho Kim, Woo Chang Kim,
   "Universal Approximation of Parametric Optimization via Neural Networks with Piecewise Linear
   Policy Approximation", arXiv:2308.10534v1, https://arxiv.org/abs/2308.10534v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10534.Suitability
public import PaperLib.Probability.EmpiricalProcess.Symmetrization

/-!
# Generalization Error Bounds for Multi-Layer ReLU Networks (Section 4.1)

This module proves the repaired Theorem 4.2 (`\label{thm_ge}`, `UAPO.tex`, lines 590–592, 630–649)
for multi-layer, arbitrary-width, vector-valued feedforward ReLU networks `\mathbb{R}^k \to
\mathbb{R}^n` with row-`\ell_1` weight bounds `\|W^l\|_\infty \le B_l`, arbitrary bounded target
policies `\|x^\ast(\omega)\| \le B^\ast`, squared Euclidean loss
`\ell(h(\theta), x^\ast(\theta)) = \|h(\theta) - x^\ast(\theta)\|^2`, and arbitrary parameter
probability distributions `P`.

The proof combines:
1. Layer-wise `\ell_1` peeling with Ledoux–Talagrand ReLU contraction
   (`ProbabilityTheory.absEmpiricalRademacherComplexity_comp_lipschitz_le`) to obtain a
   width-independent `O(1 / \sqrt{m})` Rademacher complexity bound on individual network output
   coordinates.
2. Coordinate-wise squared-loss contraction
   (`ProbabilityTheory.expect_sup'_sum_rademacher_lipschitz_le`) with Lipschitz constant
   `2 (M + B^\ast)` where `M = \prod_{l=0}^L B_l`.
3. Uniform rational-weight approximation of `\mathcal{H}^L` combined with Gini–Vapnik–Chervonenkis
   symmetrization (`ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_bdd`).

## Main declarations

- `Papers.arxiv_2308_10534.thm_ge`: Repaired Theorem 4.2 proving both the
  generalization error bound `\mathcal{G}(\mathcal{H}^L) \le 4 n (M + B^\ast) 2^L M / \sqrt{m}`
  and the empirical Rademacher complexity bound
  `2 \widehat{\mathfrak{R}}_T(\ell \circ \mathcal{H}^L) \le 4 n (M + B^\ast) 2^L M / \sqrt{m}`.

## Source correspondence

- `\label{thm_ge}` (`UAPO.tex`, lines 590–592, 630–649): `thm_ge`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers.arxiv_2308_10534.thm_ge_counterexample` in
`Papers/arxiv_2308_10534/Suitability.lean` for the counterexample refuting the literal unscaled
squared-loss formula `2 (\prod_{l=0}^L B_l) / \sqrt{m}` in Theorem 4.2 of `arXiv:2308.10534v1`.
-/

public section

namespace Papers.arxiv_2308_10534

open Set Metric Filter Topology NeuralNetwork MeasureTheory
open scoped BigOperators

private lemma abs_relu_sub_relu_le (a b : ℝ) :
    |NeuralNetwork.relu a - NeuralNetwork.relu b| ≤ 1 * |a - b| := by
  rw [one_mul, NeuralNetwork.relu_def, NeuralNetwork.relu_def]
  exact abs_max_sub_max_le_abs a b 0

private lemma clamp_eq_of_abs_le {M y : ℝ} (hy : |y| ≤ M) :
    max (-M) (min M y) = y := by
  rw [abs_le] at hy
  rw [min_eq_right hy.2, max_eq_right hy.1]

private lemma abs_min_sub_min_le (M a b : ℝ) : |min M a - min M b| ≤ |a - b| := by
  have h1 : min M a = -max (-a) (-M) := by rw [max_comm, ← min_neg_neg, neg_neg, neg_neg]
  have h2 : min M b = -max (-b) (-M) := by rw [max_comm, ← min_neg_neg, neg_neg, neg_neg]
  rw [h1, h2]
  have h3 : -max (-a) (-M) - -max (-b) (-M) = -(max (-a) (-M) - max (-b) (-M)) := by ring
  rw [h3, abs_neg]
  have h4 := abs_max_sub_max_le_abs (-a) (-b) (-M)
  have h5 : -a - -b = -(a - b) := by ring
  rwa [h5, abs_neg] at h4

private lemma abs_clamp_sub_clamp_le (M a b : ℝ) :
    |max (-M) (min M a) - max (-M) (min M b)| ≤ |a - b| := by
  rw [max_comm (-M) (min M a), max_comm (-M) (min M b)]
  exact le_trans (abs_max_sub_max_le_abs (min M a) (min M b) (-M)) (abs_min_sub_min_le M a b)

private lemma abs_clamp_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) :
    |max (-M) (min M y)| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clamped_sq_sub_le {M B_star : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B_star)
    {c : ℝ} (hc : |c| ≤ B_star) (a b : ℝ) :
    |(max (-M) (min M a) - c) ^ 2 - (max (-M) (min M b) - c) ^ 2| ≤
      2 * (M + B_star) * |a - b| := by
  set ca := max (-M) (min M a)
  set cb := max (-M) (min M b)
  have hid : (ca - c) ^ 2 - (cb - c) ^ 2 = ((ca - c) + (cb - c)) * (ca - cb) := by ring
  rw [hid, abs_mul]
  have h1 : |ca - c| ≤ M + B_star :=
    le_trans (abs_sub _ _) (add_le_add (abs_clamp_le hM a) hc)
  have h2 : |cb - c| ≤ M + B_star :=
    le_trans (abs_sub _ _) (add_le_add (abs_clamp_le hM b) hc)
  have hsum : |(ca - c) + (cb - c)| ≤ 2 * (M + B_star) :=
    le_trans (abs_add_le _ _) (by linarith)
  exact mul_le_mul hsum (abs_clamp_sub_clamp_le M a b) (abs_nonneg _) (by positivity)

private lemma abs_squaredLoss_sub_squaredLoss_le {n : ℕ}
    {y₁ y₂ x_star : EuclideanSpace ℝ (Fin n)} {M B_star : ℝ}
    (hy₁ : ‖y₁‖ ≤ M) (hy₂ : ‖y₂‖ ≤ M) (hx : ‖x_star‖ ≤ B_star) :
    |squaredLoss y₁ x_star - squaredLoss y₂ x_star| ≤ 2 * (M + B_star) * ‖y₁ - y₂‖ := by
  rw [squaredLoss_apply, squaredLoss_apply]
  have h_id : ‖y₁ - x_star‖ ^ 2 - ‖y₂ - x_star‖ ^ 2 =
      (‖y₁ - x_star‖ + ‖y₂ - x_star‖) * (‖y₁ - x_star‖ - ‖y₂ - x_star‖) := by ring
  rw [h_id, abs_mul]
  have h1 : ‖y₁ - x_star‖ ≤ M + B_star := le_trans (norm_sub_le y₁ x_star) (add_le_add hy₁ hx)
  have h2 : ‖y₂ - x_star‖ ≤ M + B_star := le_trans (norm_sub_le y₂ x_star) (add_le_add hy₂ hx)
  have h_sum_le : |‖y₁ - x_star‖ + ‖y₂ - x_star‖| ≤ 2 * (M + B_star) := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; linarith
  have h_diff_le : |‖y₁ - x_star‖ - ‖y₂ - x_star‖| ≤ ‖y₁ - y₂‖ := by
    have h_sub : (y₁ - x_star) - (y₂ - x_star) = y₁ - y₂ := sub_sub_sub_cancel_right y₁ y₂ x_star
    simpa [h_sub] using abs_norm_sub_norm_le (y₁ - x_star) (y₂ - x_star)
  exact mul_le_mul h_sum_le h_diff_le (abs_nonneg _)
    (by linarith [norm_nonneg y₁, norm_nonneg x_star])

private lemma expect_sign_sum_sq (m : ℕ) (a : Fin m → ℝ) :
    (𝔼 ε : Fin m → ℤˣ, (∑ i : Fin m, ((ε i : ℤ) : ℝ) * a i) ^ 2) =
      ∑ i : Fin m, (a i) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h_equiv :
        (𝔼 ε : Fin (m + 1) → ℤˣ, (∑ i : Fin (m + 1), ((ε i : ℤ) : ℝ) * a i) ^ 2) =
        𝔼 p : ℤˣ × (Fin m → ℤˣ),
          (((p.1 : ℤ) : ℝ) * a 0 + ∑ i : Fin m, ((p.2 i : ℤ) : ℝ) * a i.succ) ^ 2 := by
      refine Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℤˣ)).symm _ _ ?_
      intro ε; rw [Fin.sum_univ_succ]; rfl
    rw [h_equiv, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul]
    have h_units_sum : ∀ φ : ℤˣ → ℝ, ∑ u : ℤˣ, φ u = φ 1 + φ (-1) := fun φ ↦ by
      have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
        ext u; rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      rw [huniv, Finset.sum_pair (by decide)]
    rw [h_units_sum, show (Fintype.card ℤˣ : ℝ) = 2 by norm_num]
    have h_pair : ∀ σ : Fin m → ℤˣ,
        ((((1 : ℤˣ) : ℤ) : ℝ) * a 0 + ∑ i : Fin m, ((σ i : ℤ) : ℝ) * a i.succ) ^ 2 +
          ((((-1 : ℤˣ) : ℤ) : ℝ) * a 0 + ∑ i : Fin m, ((σ i : ℤ) : ℝ) * a i.succ) ^ 2 =
        2 * (a 0) ^ 2 + 2 * (∑ i : Fin m, ((σ i : ℤ) : ℝ) * a i.succ) ^ 2 := fun σ ↦ by
      norm_num; ring
    have hcard_pos : (Fintype.card (Fin m → ℤˣ) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
    have hsum_ih : ∑ σ : Fin m → ℤˣ, (∑ i : Fin m, ((σ i : ℤ) : ℝ) * a i.succ) ^ 2 =
        (Fintype.card (Fin m → ℤˣ) : ℝ) * ∑ i : Fin m, (a i.succ) ^ 2 := by
      have h1 := ih (fun i ↦ a i.succ)
      rw [Fintype.expect_eq_sum_div_card, div_eq_iff hcard_pos] at h1
      linarith
    rw [← Finset.sum_add_distrib]
    simp_rw [h_pair, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hsum_ih, Fin.sum_univ_succ]
    field_simp [hcard_pos]

private lemma expect_abs_le_sqrt_expect_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ) :
    (𝔼 i : ι, |f i|) ≤ Real.sqrt (𝔼 i : ι, (f i) ^ 2) := by
  have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |f i|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have hsq : (𝔼 i : ι, |f i|) ^ 2 ≤ 𝔼 i : ι, (f i) ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
      div_le_div_iff₀ (sq_pos_of_pos hcard) hcard]
    nlinarith
  have h_nn : 0 ≤ 𝔼 i : ι, |f i| :=
    Finset.expect_nonneg (fun i _ ↦ abs_nonneg (f i))
  calc
    𝔼 i : ι, |f i| = Real.sqrt ((𝔼 i : ι, |f i|) ^ 2) := (Real.sqrt_sq h_nn).symm
    _ ≤ Real.sqrt (𝔼 i : ι, (f i) ^ 2) := Real.sqrt_le_sqrt hsq

private def reluCoordClass {Ω : Type*} (L : ℕ) (w : Fin (L + 1) → ℕ)
    (B : Fin (L + 1) → ℝ) (θ_val : Ω → EuclideanSpace ℝ (Fin (w 0))) : Set (Ω → ℝ) :=
  {f | ∃ (W : ReluNetWeights L w) (r : Fin (w (Fin.last L))),
    (∀ (l : Fin L) (i : Fin (w l.succ)), ∑ j : Fin (w l.castSucc), |W l i j| ≤ B l.succ) ∧
    f = fun ω ↦ (reluNetEval L w W (θ_val ω)).ofLp r}

private def linCombClass {Ω : Type*} (C : ℝ) (ℱ : Set (Ω → ℝ)) : Set (Ω → ℝ) :=
  {g | ∃ (d : ℕ) (a : Fin d → ℝ) (f : Fin d → Ω → ℝ),
    (∀ j : Fin d, f j ∈ ℱ) ∧ (∑ j : Fin d, |a j| ≤ C) ∧
    g = fun ω ↦ ∑ j : Fin d, a j * f j ω}

private lemma expect_pi_units_congr {m : ℕ} (d₁ d₂ : DecidableEq (Fin m))
    (φ : (Fin m → ℤˣ) → ℝ) :
    (let _ := @Pi.instFintype (Fin m) (fun _ ↦ ℤˣ) d₁ _ _; 𝔼 ε : Fin m → ℤˣ, φ ε) =
    (let _ := @Pi.instFintype (Fin m) (fun _ ↦ ℤˣ) d₂ _ _; 𝔼 ε : Fin m → ℤˣ, φ ε) := by
  dsimp only
  congr 1; ext; simp

private lemma absEmpiricalRademacherComplexity_base_le {Ω : Type*} {m k : ℕ} (hm : 0 < m)
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (θ_val : Ω → EuclideanSpace ℝ (Fin k))
    (hθ : ∀ ω : Ω, ‖θ_val ω‖ ≤ B₀) (T : Fin m → Ω) :
    ProbabilityTheory.absEmpiricalRademacherComplexity
        {f : Ω → ℝ | ∃ j : Fin k, f = fun ω ↦ (θ_val ω).ofLp j} T ≤
      B₀ / Real.sqrt (m : ℝ) := by
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases eq_or_ne k 0 with rfl | hk
  · have hemp : {f : Ω → ℝ | ∃ j : Fin 0, f = fun ω ↦ (θ_val ω).ofLp j} = ∅ := by
      ext f; simp
    rw [hemp, ProbabilityTheory.absEmpiricalRademacherComplexity_empty]
    positivity
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def]
  dsimp only
  rw [expect_pi_units_congr (Classical.decEq (Fin m)) inferInstance]
  let S (ε : Fin m → ℤˣ) (j : Fin k) : ℝ := ∑ i : Fin m, ((ε i : ℤ) : ℝ) * (θ_val (T i)).ofLp j
  have hpt : ∀ ε : Fin m → ℤˣ,
      sSup ((fun f : Ω → ℝ ↦
        |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f (T i)|) ''
          {f : Ω → ℝ | ∃ j : Fin k, f = fun ω ↦ (θ_val ω).ofLp j}) ≤
      (m : ℝ)⁻¹ * |Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)| := by
    intro ε
    have hne : ({f : Ω → ℝ | ∃ j : Fin k, f = fun ω ↦ (θ_val ω).ofLp j}).Nonempty :=
      ⟨_, ⟨0, Nat.pos_of_ne_zero hk⟩, rfl⟩
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    dsimp only
    rw [Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm_pos.le)
    exact le_trans (Finset.le_sup' (fun j' : Fin k ↦ |S ε j'|) (Finset.mem_univ j))
      (le_abs_self _)
  have h1 :
      (𝔼 ε : Fin m → ℤˣ,
        sSup ((fun f : Ω → ℝ ↦
          |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f (T i)|) ''
            {f : Ω → ℝ | ∃ j : Fin k, f = fun ω ↦ (θ_val ω).ofLp j})) ≤
      (m : ℝ)⁻¹ * 𝔼 ε : Fin m → ℤˣ,
        |Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)| := by
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect (fun ε _ ↦ hpt ε)
  have h_sup_sq : ∀ ε : Fin m → ℤˣ,
      (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)) ^ 2 ≤
        ∑ j : Fin k, (S ε j) ^ 2 := fun ε ↦ by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)
    rw [hj₀, sq_abs]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (S ε j)) (Finset.mem_univ j₀)
  have h_exp_sq :
      (𝔼 ε : Fin m → ℤˣ,
        (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)) ^ 2) ≤
        (m : ℝ) * B₀ ^ 2 := by
    calc
      𝔼 ε : Fin m → ℤˣ, (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)) ^ 2 ≤
          𝔼 ε : Fin m → ℤˣ, ∑ j : Fin k, (S ε j) ^ 2 :=
        Finset.expect_le_expect (fun ε _ ↦ h_sup_sq ε)
      _ = ∑ j : Fin k, 𝔼 ε : Fin m → ℤˣ, (S ε j) ^ 2 := Finset.expect_sum_comm _ _ _
      _ = ∑ j : Fin k, ∑ i : Fin m, ((θ_val (T i)).ofLp j) ^ 2 :=
        Finset.sum_congr rfl (fun j _ ↦ expect_sign_sum_sq m _)
      _ = ∑ i : Fin m, ∑ j : Fin k, ((θ_val (T i)).ofLp j) ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin m, ‖θ_val (T i)‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _i : Fin m, B₀ ^ 2 :=
        Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hθ (T i)) 2)
      _ = (m : ℝ) * B₀ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have h_exp_le :
      (𝔼 ε : Fin m → ℤˣ, |Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)|) ≤
        Real.sqrt (m : ℝ) * B₀ := by
    calc
      𝔼 ε : Fin m → ℤˣ, |Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)| ≤
          Real.sqrt (𝔼 ε : Fin m → ℤˣ,
            (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin k ↦ |S ε j|)) ^ 2) :=
        expect_abs_le_sqrt_expect_sq _
      _ ≤ Real.sqrt ((m : ℝ) * B₀ ^ 2) := Real.sqrt_le_sqrt h_exp_sq
      _ = Real.sqrt (m : ℝ) * B₀ := by
        rw [Real.sqrt_mul hm_pos.le, Real.sqrt_sq hB₀]
  have h_sqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hm_pos
  calc
    (𝔼 ε : Fin m → ℤˣ,
        sSup ((fun f : Ω → ℝ ↦
          |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f (T i)|) ''
            {f : Ω → ℝ | ∃ j : Fin k, f = fun ω ↦ (θ_val ω).ofLp j})) ≤
        (m : ℝ)⁻¹ * (Real.sqrt (m : ℝ) * B₀) :=
      le_trans h1 (mul_le_mul_of_nonneg_left h_exp_le (inv_nonneg.mpr hm_pos.le))
    _ = B₀ / Real.sqrt (m : ℝ) := by
      rw [inv_eq_one_div, one_div_mul_eq_div, div_eq_div_iff hm_pos.ne' h_sqrt_ne]
      nlinarith [Real.mul_self_sqrt hm_pos.le]

private lemma abs_inv_card_mul_sum_rademacher_le {m : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (ε : Fin m → ℤˣ) (v : Fin m → ℝ) (hv : ∀ i : Fin m, |v i| ≤ B) :
    |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * v i| ≤ B := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [hB]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  rw [Fintype.card_fin, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
  calc
    (m : ℝ)⁻¹ * |∑ i : Fin m, ((ε i : ℤ) : ℝ) * v i| ≤
        (m : ℝ)⁻¹ * ∑ i : Fin m, |((ε i : ℤ) : ℝ) * v i| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, B := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm_pos.le)
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      rw [abs_mul]
      have hε1 : |((ε i : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
      rw [hε1, one_mul]
      exact hv i
    _ = B := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hm_pos]

private lemma absEmpiricalRademacherComplexity_linCombClass_le {Ω : Type*} {m : ℕ}
    {C : ℝ} (hC : 0 ≤ C) {ℱ : Set (Ω → ℝ)} {T : Fin m → Ω}
    (hbdd : ∃ M, ∀ f ∈ ℱ, ∀ i : Fin m, |f (T i)| ≤ M) :
    ProbabilityTheory.absEmpiricalRademacherComplexity (linCombClass C ℱ) T ≤
      C * ProbabilityTheory.absEmpiricalRademacherComplexity ℱ T := by
  rcases hbdd with ⟨M, hM⟩
  have hM_nn : 0 ≤ max M 0 := le_max_right _ _
  rw [ProbabilityTheory.absEmpiricalRademacherComplexity_def,
    ProbabilityTheory.absEmpiricalRademacherComplexity_def, Finset.mul_expect]
  let _ := Classical.decEq (Fin m)
  refine Finset.expect_le_expect (fun ε _ ↦ ?_)
  have hne : (linCombClass C ℱ).Nonempty :=
    ⟨0, 0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, by simpa using hC, rfl⟩
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨_, ⟨d, a, f, hf, ha, rfl⟩, rfl⟩
  dsimp only
  have h_rew :
      (Fintype.card (Fin m) : ℝ)⁻¹ *
          ∑ i : Fin m, ((ε i : ℤ) : ℝ) * ∑ j : Fin d, a j * f j (T i) =
        ∑ j : Fin d,
          a j * ((Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f j (T i)) := by
    have h1 : ∀ i : Fin m,
        ((ε i : ℤ) : ℝ) * ∑ j : Fin d, a j * f j (T i) =
          ∑ j : Fin d, a j * (((ε i : ℤ) : ℝ) * f j (T i)) := fun i ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ ↦ by ring)
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [← Finset.mul_sum]; ring
  rw [h_rew]
  have h_bdd_ε :
      BddAbove ((fun u : Ω → ℝ ↦
        |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * u (T i)|) '' ℱ) := by
    refine ⟨max M 0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact abs_inv_card_mul_sum_rademacher_le hM_nn ε (fun i ↦ u (T i))
      (fun i ↦ le_trans (hM u hu i) (le_max_left _ _))
  have h_sup_nn :
      0 ≤ sSup ((fun u : Ω → ℝ ↦
        |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * u (T i)|) '' ℱ) := by
    rcases ℱ.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · simp
    · exact le_trans (abs_nonneg _) (le_csSup h_bdd_ε ⟨u₀, hu₀, rfl⟩)
  calc
    |∑ j : Fin d, a j *
        ((Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f j (T i))| ≤
        ∑ j : Fin d, |a j *
          ((Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f j (T i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin d, |a j| *
          |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * f j (T i)| :=
      Finset.sum_congr rfl (fun j _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin d, |a j| *
          sSup ((fun u : Ω → ℝ ↦
            |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * u (T i)|) '' ℱ) :=
      Finset.sum_le_sum (fun j _ ↦
        mul_le_mul_of_nonneg_left (le_csSup h_bdd_ε ⟨f j, hf j, rfl⟩) (abs_nonneg _))
    _ = (∑ j : Fin d, |a j|) *
          sSup ((fun u : Ω → ℝ ↦
            |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * u (T i)|) '' ℱ) := by
      rw [← Finset.sum_mul]
    _ ≤ C * sSup ((fun u : Ω → ℝ ↦
          |(Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i : Fin m, ((ε i : ℤ) : ℝ) * u (T i)|) '' ℱ) :=
      mul_le_mul_of_nonneg_right ha h_sup_nn

private lemma absEmpiricalRademacherComplexity_reluCoordClass_le {Ω : Type*} {m : ℕ} (hm : 0 < m)
    (L : ℕ) (w : Fin (L + 1) → ℕ) (B : Fin (L + 1) → ℝ)
    (θ_val : Ω → EuclideanSpace ℝ (Fin (w 0)))
    (hB_nn : ∀ l : Fin (L + 1), 0 ≤ B l)
    (hθ : ∀ ω : Ω, ‖θ_val ω‖ ≤ B 0) (T : Fin m → Ω) :
    ProbabilityTheory.absEmpiricalRademacherComplexity (reluCoordClass L w B θ_val) T ≤
      (2 : ℝ) ^ L * (∏ l : Fin (L + 1), B l) / Real.sqrt (m : ℝ) := by
  induction L with
  | zero =>
    rw [pow_zero, one_mul, Fin.prod_univ_one]
    have hsub : reluCoordClass 0 w B θ_val ⊆
        {f : Ω → ℝ | ∃ j : Fin (w 0), f = fun ω ↦ (θ_val ω).ofLp j} := by
      rintro _ ⟨W, r, _, rfl⟩
      exact ⟨r, funext fun ω ↦ by rw [reluNetEval_def, reluNetVecEval_zero]⟩
    have hbdd : ∃ C, ∀ f ∈ {f : Ω → ℝ | ∃ j : Fin (w 0), f = fun ω ↦ (θ_val ω).ofLp j},
        ∀ i : Fin m, |f (T i)| ≤ C := by
      refine ⟨B 0, ?_⟩
      rintro _ ⟨j, rfl⟩ i
      exact le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ_val (T i)) j)
        (hθ (T i))
    exact le_trans (ProbabilityTheory.absEmpiricalRademacherComplexity_mono hsub hbdd)
      (absEmpiricalRademacherComplexity_base_le hm (hB_nn 0) θ_val hθ T)
  | succ L ih =>
    let w' : Fin (L + 1) → ℕ := fun i ↦ w i.castSucc
    let B' : Fin (L + 1) → ℝ := fun i ↦ B i.castSucc
    let C_last : ℝ := B (Fin.last (L + 1))
    let ℱL := reluCoordClass L w' B' θ_val
    let 𝒢 := linCombClass C_last ℱL
    let ℋ := (fun g ω ↦ NeuralNetwork.relu (g ω)) '' 𝒢
    have hsub : reluCoordClass (L + 1) w B θ_val ⊆ ℋ := by
      rintro _ ⟨W, r, hW, rfl⟩
      refine ⟨fun ω ↦ ∑ j : Fin (w' (Fin.last L)),
          W (Fin.last L) r j * (reluNetEval L w' (fun i ↦ W i.castSucc) (θ_val ω)).ofLp j,
        ?_, ?_⟩
      · refine ⟨w' (Fin.last L), fun j ↦ W (Fin.last L) r j,
          fun j ω ↦ (reluNetEval L w' (fun i ↦ W i.castSucc) (θ_val ω)).ofLp j,
          fun j ↦ ⟨fun i ↦ W i.castSucc, j, fun l ↦ hW l.castSucc, rfl⟩,
          hW (Fin.last L) r, rfl⟩
      · ext ω
        have h1 : (reluNetEval (L + 1) w W (θ_val ω)).ofLp r =
            reluMultiLayerStep (W (Fin.last L))
              (reluNetVecEval L w' (fun i ↦ W i.castSucc) (θ_val ω).ofLp) r := by
          rw [reluNetEval_def, reluNetVecEval_succ]
        have h2 : ∀ j : Fin (w' (Fin.last L)),
            (reluNetEval L w' (fun i ↦ W i.castSucc) (θ_val ω)).ofLp j =
              reluNetVecEval L w' (fun i ↦ W i.castSucc) (θ_val ω).ofLp j := fun j ↦
          congrArg (fun x ↦ x.ofLp j) (reluNetEval_def L w' (fun i ↦ W i.castSucc) (θ_val ω))
        rw [h1, reluMultiLayerStep_apply]
        dsimp only
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]
    have hML_nn : 0 ≤ ∏ l : Fin (L + 1), B' l :=
      Finset.prod_nonneg (fun l _ ↦ hB_nn l.castSucc)
    have hbdd_ℱL : ∃ M, ∀ f ∈ ℱL, ∀ i : Fin m, |f (T i)| ≤ M := by
      refine ⟨∏ l : Fin (L + 1), B' l, ?_⟩
      rintro _ ⟨W', r', hW', rfl⟩ i
      exact abs_reluNetEval_coord_le L w' W' B' (θ_val (T i)) (fun l ↦ hB_nn l.castSucc)
        (hθ (T i)) hW' r'
    have hbdd_𝒢 : ∃ M, ∀ g ∈ 𝒢, ∀ i : Fin m, |g (T i)| ≤ M := by
      refine ⟨C_last * ∏ l : Fin (L + 1), B' l, ?_⟩
      rintro _ ⟨d, a, f, hf, ha, rfl⟩ i
      calc
        |∑ j : Fin d, a j * f j (T i)| ≤ ∑ j : Fin d, |a j * f j (T i)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |a j| * |f j (T i)| := Finset.sum_congr rfl (fun j _ ↦ abs_mul _ _)
        _ ≤ ∑ j : Fin d, |a j| * (∏ l : Fin (L + 1), B' l) := by
          refine Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          rcases hf j with ⟨W', r', hW', hfj⟩
          rw [hfj]
          exact abs_reluNetEval_coord_le L w' W' B' (θ_val (T i)) (fun l ↦ hB_nn l.castSucc)
            (hθ (T i)) hW' r'
        _ = (∑ j : Fin d, |a j|) * (∏ l : Fin (L + 1), B' l) := by rw [← Finset.sum_mul]
        _ ≤ C_last * ∏ l : Fin (L + 1), B' l := mul_le_mul_of_nonneg_right ha hML_nn
    have hbdd_ℋ : ∃ M, ∀ h ∈ ℋ, ∀ i : Fin m, |h (T i)| ≤ M := by
      rcases hbdd_𝒢 with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨g, hg, rfl⟩ i
      have h1 : |NeuralNetwork.relu (g (T i)) - NeuralNetwork.relu 0| ≤ 1 * |g (T i) - 0| :=
        abs_relu_sub_relu_le _ _
      rw [NeuralNetwork.relu_zero, sub_zero, sub_zero, one_mul] at h1
      exact le_trans h1 (hM g hg i)
    have h1 := ProbabilityTheory.absEmpiricalRademacherComplexity_mono hsub hbdd_ℋ
    have h2 := ProbabilityTheory.absEmpiricalRademacherComplexity_comp_lipschitz_le
      hbdd_𝒢 zero_le_one NeuralNetwork.relu abs_relu_sub_relu_le NeuralNetwork.relu_zero
    have h3 := absEmpiricalRademacherComplexity_linCombClass_le (hB_nn (Fin.last (L + 1))) hbdd_ℱL
    have h4 := ih w' B' θ_val (fun l ↦ hB_nn l.castSucc) hθ
    have hC_nn : 0 ≤ C_last := hB_nn (Fin.last (L + 1))
    have h_step :
        ProbabilityTheory.absEmpiricalRademacherComplexity (reluCoordClass (L + 1) w B θ_val) T ≤
          (2 * C_last) * ((2 : ℝ) ^ L * (∏ l : Fin (L + 1), B' l) / Real.sqrt (m : ℝ)) := by
      calc
        ProbabilityTheory.absEmpiricalRademacherComplexity (reluCoordClass (L + 1) w B θ_val) T ≤
            ProbabilityTheory.absEmpiricalRademacherComplexity ℋ T := h1
        _ ≤ 2 * 1 * ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢 T := h2
        _ = 2 * ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢 T := by ring
        _ ≤ 2 * (C_last * ProbabilityTheory.absEmpiricalRademacherComplexity ℱL T) :=
          mul_le_mul_of_nonneg_left h3 zero_le_two
        _ = (2 * C_last) * ProbabilityTheory.absEmpiricalRademacherComplexity ℱL T := by ring
        _ ≤ (2 * C_last) * ((2 : ℝ) ^ L * (∏ l : Fin (L + 1), B' l) / Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg zero_le_two hC_nn)
    refine le_trans h_step (le_of_eq ?_)
    have hprod : (∏ l : Fin (L + 2), B l) = (∏ l : Fin (L + 1), B' l) * C_last :=
      Fin.prod_univ_castSucc B
    rw [hprod, pow_succ]
    ring

private lemma rademacherComplexity_coord_lipschitz_le {m : ℕ}
    {Tset : Set (Fin m → ℝ)} (hbdd : ∃ C, ∀ v ∈ Tset, ∀ i : Fin m, |v i| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (φ : Fin m → ℝ → ℝ)
    (hφ : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|) :
    ProbabilityTheory.rademacherComplexity ((fun v i ↦ φ i (v i)) '' Tset) ≤
      L * ProbabilityTheory.rademacherComplexity Tset := by
  rcases Tset.eq_empty_or_nonempty with rfl | hTne
  · simp
  rcases hbdd with ⟨C, hC⟩
  have hC_nn : 0 ≤ max C 0 := le_max_right _ _
  have hnn : 0 ≤ (Fintype.card (Fin m) : ℝ)⁻¹ := by positivity
  rw [ProbabilityTheory.rademacherComplexity_def, ProbabilityTheory.rademacherComplexity_def]
  rw [expect_pi_units_congr (Classical.decEq (Fin m)) inferInstance,
    expect_pi_units_congr (Classical.decEq (Fin m)) inferInstance]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : Fin m → ℤˣ, ∃ v ∈ Tset,
      sSup ((fun u : Fin m → ℝ ↦ (Fintype.card (Fin m) : ℝ)⁻¹ *
        ∑ i, ((ε i : ℤ) : ℝ) * u i) '' ((fun v i ↦ φ i (v i)) '' Tset)) - η <
      (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * φ i (v i) := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hTne.image _).image _) (sub_lt_self _ hη)
    exact ⟨v, hv, hlt⟩
  choose v hv_mem hv_lt using hex
  classical
  let T₀ : Finset (Fin m → ℝ) := Finset.univ.image v
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image _
  have hlhs :
      (𝔼 ε : Fin m → ℤˣ,
        sSup ((fun u : Fin m → ℝ ↦ (Fintype.card (Fin m) : ℝ)⁻¹ *
          ∑ i, ((ε i : ℤ) : ℝ) * u i) '' ((fun v i ↦ φ i (v i)) '' Tset))) - η ≤
      (Fintype.card (Fin m) : ℝ)⁻¹ *
        (𝔼 ε : Fin m → ℤˣ, T₀.sup' hT₀ (fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (t i))) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin m → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun ε _ ↦
      (hv_lt ε).le.trans (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun t : Fin m → ℝ ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (t i))
          (Finset.mem_image_of_mem v (Finset.mem_univ ε))) hnn)
  have h_bdd_ε : ∀ ε : Fin m → ℤˣ,
      BddAbove ((fun u : Fin m → ℝ ↦
        (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * u i) '' Tset) := fun ε ↦ by
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact le_trans (le_abs_self _)
      (abs_inv_card_mul_sum_rademacher_le hC_nn ε u
        (fun i ↦ le_trans (hC u hu i) (le_max_left _ _)))
  have hrhs :
      (Fintype.card (Fin m) : ℝ)⁻¹ *
        (𝔼 ε : Fin m → ℤˣ, T₀.sup' hT₀ (fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i)) ≤
      𝔼 ε : Fin m → ℤˣ,
        sSup ((fun u : Fin m → ℝ ↦
          (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * u i) '' Tset) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [Finset.mul₀_sup' hnn _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    exact le_csSup (h_bdd_ε ε) ⟨v δ, hv_mem δ, rfl⟩
  have hcontr := ProbabilityTheory.expect_sup'_sum_rademacher_lipschitz_le hT₀ hL φ hφ
  have hmid :
      (Fintype.card (Fin m) : ℝ)⁻¹ *
        (𝔼 ε : Fin m → ℤˣ, T₀.sup' hT₀ (fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (t i))) ≤
      L * ((Fintype.card (Fin m) : ℝ)⁻¹ *
        (𝔼 ε : Fin m → ℤˣ, T₀.sup' hT₀ (fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i))) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hcontr hnn
  linarith [hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs hL))]

private lemma empiricalRademacherComplexity_squaredLoss_reluNetClass_le {Ω : Type*} {m : ℕ}
    (hm : 0 < m) (L : ℕ) (w : Fin (L + 1) → ℕ) (B : Fin (L + 1) → ℝ)
    (θ_val : Ω → EuclideanSpace ℝ (Fin (w 0)))
    (x_star : Ω → EuclideanSpace ℝ (Fin (w (Fin.last L))))
    {B_star : ℝ} (hB_star_nn : 0 ≤ B_star)
    (hB_nn : ∀ l : Fin (L + 1), 0 ≤ B l)
    (hθ : ∀ ω : Ω, ‖θ_val ω‖ ≤ B 0)
    (hx : ∀ ω : Ω, ‖x_star ω‖ ≤ B_star)
    (T : Fin m → Ω) :
    let M : ℝ := ∏ l : Fin (L + 1), B l
    ProbabilityTheory.empiricalRademacherComplexity
        (squaredLossClass x_star (reluNetClass L w B θ_val)) T ≤
      2 * (w (Fin.last L) : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) := by
  dsimp only
  let n := w (Fin.last L)
  set M : ℝ := ∏ l : Fin (L + 1), B l
  have hM_nn : 0 ≤ M := Finset.prod_nonneg (fun l _ ↦ hB_nn l)
  let H := reluNetClass L w B θ_val
  let ℱL := reluCoordClass L w B θ_val
  let Tset : Set (Fin m → ℝ) := (fun f i ↦ f (T i)) '' ℱL
  let φ (r : Fin n) (i : Fin m) (y : ℝ) : ℝ :=
    (max (-M) (min M y) - (x_star (T i)).ofLp r) ^ 2
  have hH_ne : H.Nonempty := by
    rw [show H = reluNetClass L w B θ_val from rfl, reluNetClass_def]
    refine ⟨_, fun _ ↦ 0, fun l i ↦ ?_, rfl⟩
    simp [hB_nn l.succ]
  have hbdd_Tset : ∃ C, ∀ v ∈ Tset, ∀ i : Fin m, |v i| ≤ C := by
    refine ⟨M, ?_⟩
    rintro _ ⟨_, ⟨W, r, hW, rfl⟩, rfl⟩ i
    exact abs_reluNetEval_coord_le L w W B (θ_val (T i)) hB_nn (hθ (T i)) hW r
  have hbdd_ℱL : ∃ C, ∀ f ∈ ℱL, ∀ i : Fin m, |f (T i)| ≤ C := by
    refine ⟨M, ?_⟩
    rintro _ ⟨W, r, hW, rfl⟩ i
    exact abs_reluNetEval_coord_le L w W B (θ_val (T i)) hB_nn (hθ (T i)) hW r
  have h_bdd_r : ∀ (r : Fin n) (ε : Fin m → ℤˣ),
      BddAbove ((fun u : Fin m → ℝ ↦
        (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * u i) ''
          ((fun v i ↦ φ r i (v i)) '' Tset)) := fun r ε ↦ by
    refine ⟨(M + B_star) ^ 2, ?_⟩
    rintro _ ⟨_, ⟨_, ⟨f, _, rfl⟩, rfl⟩, rfl⟩
    refine le_trans (le_abs_self _)
      (abs_inv_card_mul_sum_rademacher_le (sq_nonneg _) ε (fun i ↦ φ r i (f (T i))) (fun i ↦ ?_))
    rw [abs_of_nonneg (sq_nonneg _)]
    have hxr : |(x_star (T i)).ofLp r| ≤ B_star :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x_star (T i)) r) (hx (T i))
    have hdiff : |max (-M) (min M (f (T i))) - (x_star (T i)).ofLp r| ≤ M + B_star :=
      le_trans (abs_sub _ _) (add_le_add (abs_clamp_le hM_nn _) hxr)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h_decomp :
      ProbabilityTheory.empiricalRademacherComplexity (squaredLossClass x_star H) T ≤
        ∑ r : Fin n, ProbabilityTheory.rademacherComplexity ((fun v i ↦ φ r i (v i)) '' Tset) := by
    rw [ProbabilityTheory.empiricalRademacherComplexity_def, squaredLossClass_def]
    simp_rw [ProbabilityTheory.rademacherComplexity_def]
    rw [← Finset.expect_sum_comm]
    let _ := Classical.decEq (Fin m)
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    refine csSup_le ((hH_ne.image _).image _) ?_
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    rw [show H = reluNetClass L w B θ_val from rfl, reluNetClass_def] at hh
    rcases hh with ⟨W, hW, rfl⟩
    dsimp only
    have h_loss_eq : ∀ i : Fin m,
        squaredLoss (reluNetEval L w W (θ_val (T i))) (x_star (T i)) =
          ∑ r : Fin n, φ r i ((reluNetEval L w W (θ_val (T i))).ofLp r) := fun i ↦ by
      rw [squaredLoss_apply, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun r _ ↦ ?_)
      have hcoord : |(reluNetEval L w W (θ_val (T i))).ofLp r| ≤ M :=
        abs_reluNetEval_coord_le L w W B (θ_val (T i)) hB_nn (hθ (T i)) hW r
      dsimp only [φ]
      rw [clamp_eq_of_abs_le hcoord, Real.norm_eq_abs, sq_abs]
      rfl
    have h_split :
        (Fintype.card (Fin m) : ℝ)⁻¹ *
          ∑ i : Fin m, ((ε i : ℤ) : ℝ) *
            squaredLoss (reluNetEval L w W (θ_val (T i))) (x_star (T i)) =
        ∑ r : Fin n, (Fintype.card (Fin m) : ℝ)⁻¹ *
          ∑ i : Fin m, ((ε i : ℤ) : ℝ) * φ r i ((reluNetEval L w W (θ_val (T i))).ofLp r) := by
      have h1 : ∀ i : Fin m,
          ((ε i : ℤ) : ℝ) * squaredLoss (reluNetEval L w W (θ_val (T i))) (x_star (T i)) =
            ∑ r : Fin n, ((ε i : ℤ) : ℝ) * φ r i ((reluNetEval L w W (θ_val (T i))).ofLp r) :=
        fun i ↦ by rw [h_loss_eq i, Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
    rw [h_split]
    refine Finset.sum_le_sum (fun r _ ↦ ?_)
    have h_eq_term :
        (Fintype.card (Fin m) : ℝ)⁻¹ *
          ∑ i : Fin m, ((ε i : ℤ) : ℝ) * φ r i ((reluNetEval L w W (θ_val (T i))).ofLp r) ∈
        (fun u : Fin m → ℝ ↦
          (Fintype.card (Fin m) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * u i) ''
            ((fun v i ↦ φ r i (v i)) '' Tset) := by
      refine ⟨fun i ↦ φ r i ((reluNetEval L w W (θ_val (T i))).ofLp r), ?_, rfl⟩
      refine ⟨fun i ↦ (reluNetEval L w W (θ_val (T i))).ofLp r, ?_, rfl⟩
      exact ⟨fun ω ↦ (reluNetEval L w W (θ_val ω)).ofLp r, ⟨W, r, hW, rfl⟩, rfl⟩
    exact le_csSup (h_bdd_r r ε) h_eq_term
  have h_each : ∀ r : Fin n,
      ProbabilityTheory.rademacherComplexity ((fun v i ↦ φ r i (v i)) '' Tset) ≤
        2 * (M + B_star) * ((2 : ℝ) ^ L * M / Real.sqrt (m : ℝ)) := fun r ↦ by
    have hφ_lip : ∀ i a b, |φ r i a - φ r i b| ≤ 2 * (M + B_star) * |a - b| := fun i a b ↦
      abs_clamped_sq_sub_le hM_nn hB_star_nn
        (le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x_star (T i)) r)
          (hx (T i))) a b
    have h1 := rademacherComplexity_coord_lipschitz_le hbdd_Tset (by positivity) (φ r) hφ_lip
    have h2 : ProbabilityTheory.rademacherComplexity Tset =
        ProbabilityTheory.empiricalRademacherComplexity ℱL T :=
      (ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity ℱL T).symm
    have h3 := ProbabilityTheory.empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
      hbdd_ℱL
    have h4 := absEmpiricalRademacherComplexity_reluCoordClass_le hm L w B θ_val hB_nn hθ T
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h3 h4) (by positivity))
  calc
    ProbabilityTheory.empiricalRademacherComplexity (squaredLossClass x_star H) T ≤
        ∑ r : Fin n, ProbabilityTheory.rademacherComplexity ((fun v i ↦ φ r i (v i)) '' Tset) :=
      h_decomp
    _ ≤ ∑ _r : Fin n, 2 * (M + B_star) * ((2 : ℝ) ^ L * M / Real.sqrt (m : ℝ)) :=
      Finset.sum_le_sum (fun r _ ↦ h_each r)
    _ = (n : ℝ) * (2 * (M + B_star) * ((2 : ℝ) ^ L * M / Real.sqrt (m : ℝ))) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = 2 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) := by ring

private lemma continuous_reluNetVecEval (L : ℕ) (w : Fin (L + 1) → ℕ) (W : ReluNetWeights L w) :
    Continuous (reluNetVecEval L w W) := by
  induction L with
  | zero =>
    have h0 : reluNetVecEval 0 w W = id := funext (reluNetVecEval_zero w W)
    rw [h0]
    exact continuous_id
  | succ L ih =>
    have h_ih := ih (fun i ↦ w i.castSucc) (fun i ↦ W i.castSucc)
    refine continuous_pi (fun i ↦ ?_)
    have h_eq : (fun v : Fin (w 0) → ℝ ↦ reluNetVecEval (L + 1) w W v i) =
        fun v ↦ NeuralNetwork.relu (∑ j : Fin (w (Fin.last L).castSucc),
          W (Fin.last L) i j *
            reluNetVecEval L (fun k ↦ w k.castSucc) (fun k ↦ W k.castSucc) v j) := by
      funext v
      rw [reluNetVecEval_succ, reluMultiLayerStep_apply]
    rw [h_eq]
    have h_sum : ∀ s : Finset (Fin (w (Fin.last L).castSucc)),
        Continuous (fun v : Fin (w 0) → ℝ ↦ ∑ j ∈ s,
          W (Fin.last L) i j *
            reluNetVecEval L (fun k ↦ w k.castSucc) (fun k ↦ W k.castSucc) v j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ihs =>
        simp only [Finset.sum_insert ha]
        exact (continuous_const.mul ((continuous_apply a).comp h_ih)).add ihs
    exact NeuralNetwork.continuous_relu.comp (h_sum Finset.univ)

private lemma continuous_reluNetEval (L : ℕ) (w : Fin (L + 1) → ℕ) (W : ReluNetWeights L w) :
    Continuous (reluNetEval L w W) := by
  have h_eq : reluNetEval L w W = fun x ↦ WithLp.toLp 2 (reluNetVecEval L w W x.ofLp) :=
    funext (reluNetEval_def L w W)
  rw [h_eq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (w (Fin.last L)) ↦ ℝ)).comp
    ((continuous_reluNetVecEval L w W).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin (w 0) ↦ ℝ)))

private lemma exists_rat_matrix_approx {m n : ℕ}
    (W : Matrix (Fin m) (Fin n) ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ i : Fin m, ∑ j : Fin n, |W i j| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Matrix (Fin m) (Fin n) ℚ,
      (∀ i : Fin m, ∑ j : Fin n, |(Q i j : ℝ)| ≤ B) ∧
      (∀ i : Fin m, ∑ j : Fin n, |(Q i j : ℝ) - W i j| < ε) := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · refine ⟨0, fun i ↦ by simp, fun i ↦ ?_⟩
    have hzero : ∀ j : Fin n, W i j = 0 := fun j ↦ by
      have hle := Finset.single_le_sum (fun j' _ ↦ abs_nonneg (W i j')) (Finset.mem_univ j)
      exact abs_nonpos_iff.mp (le_trans hle (hW i))
    simp [hzero, hε]
  let η : ℝ := min (1 / 2) (ε / (4 * B))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_eps : η ≤ ε / (4 * B) := min_le_right _ _
  let δ : ℝ := η * B / ((n : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos (mul_pos hη_pos hB_pos) (by positivity)
  have hex_q : ∀ i j, ∃ q : ℚ, |(q : ℝ) - (1 - η) * W i j| < δ := fun i j ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self ((1 - η) * W i j) hδ_pos)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose Q hQ using hex_q
  refine ⟨Q, fun i ↦ ?_, fun i ↦ ?_⟩
  · calc
      ∑ j : Fin n, |(Q i j : ℝ)| ≤ ∑ j : Fin n, (|(1 - η) * W i j| + δ) := by
        refine Finset.sum_le_sum (fun j _ ↦ ?_)
        have h1 := hQ i j
        have htri : |(Q i j : ℝ)| ≤ |(Q i j : ℝ) - (1 - η) * W i j| + |(1 - η) * W i j| := by
          simpa [sub_add_cancel] using abs_add_le ((Q i j : ℝ) - (1 - η) * W i j) ((1 - η) * W i j)
        linarith
      _ = (1 - η) * (∑ j : Fin n, |W i j|) + (n : ℝ) * δ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by linarith)]
      _ ≤ (1 - η) * B + η * B := by
        have h1 : (1 - η) * (∑ j : Fin n, |W i j|) ≤ (1 - η) * B :=
          mul_le_mul_of_nonneg_left (hW i) (by linarith)
        have h2 : (n : ℝ) * δ ≤ η * B := by
          dsimp [δ]
          rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          nlinarith [mul_pos hη_pos hB_pos]
        linarith
      _ = B := by ring
  · calc
      ∑ j : Fin n, |(Q i j : ℝ) - W i j| ≤
          ∑ j : Fin n, (|(Q i j : ℝ) - (1 - η) * W i j| + η * |W i j|) := by
        refine Finset.sum_le_sum (fun j _ ↦ ?_)
        have hid : (Q i j : ℝ) - W i j = ((Q i j : ℝ) - (1 - η) * W i j) + (-η * W i j) := by ring
        rw [hid]
        calc
          |((Q i j : ℝ) - (1 - η) * W i j) + (-η * W i j)| ≤
              |(Q i j : ℝ) - (1 - η) * W i j| + |-η * W i j| := abs_add_le _ _
          _ = |(Q i j : ℝ) - (1 - η) * W i j| + η * |W i j| := by
            rw [abs_mul, abs_neg, abs_of_pos hη_pos]
      _ ≤ (n : ℝ) * δ + η * (∑ j : Fin n, |W i j|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ j : Fin n, |(Q i j : ℝ) - (1 - η) * W i j| ≤ (n : ℝ) * δ := by
          calc
            ∑ j : Fin n, |(Q i j : ℝ) - (1 - η) * W i j| ≤ ∑ _j : Fin n, δ :=
              Finset.sum_le_sum (fun j _ ↦ (hQ i j).le)
            _ = (n : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
        linarith
      _ < η * B + η * B := by
        have h1 : (n : ℝ) * δ < η * B := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          nlinarith [mul_pos hη_pos hB_pos]
        have h2 : η * (∑ j : Fin n, |W i j|) ≤ η * B :=
          mul_le_mul_of_nonneg_left (hW i) hη_pos.le
        linarith
      _ ≤ ε / 2 := by
        have h4 : η * (4 * B) ≤ ε := (le_div_iff₀ (by positivity)).mp hη_le_eps
        linarith
      _ < ε := half_lt_self hε

private def ratWeightsToReal {L : ℕ} {w : Fin (L + 1) → ℕ}
    (Q : (l : Fin L) → Matrix (Fin (w l.succ)) (Fin (w l.castSucc)) ℚ) : ReluNetWeights L w :=
  fun l i j ↦ (Q l i j : ℝ)

private lemma abs_reluNetVecEval_le (L : ℕ) (w : Fin (L + 1) → ℕ) (W : ReluNetWeights L w)
    (B : Fin (L + 1) → ℝ) (v : Fin (w 0) → ℝ)
    (hB : ∀ l : Fin (L + 1), 0 ≤ B l) (hv : ∀ j : Fin (w 0), |v j| ≤ B 0)
    (hW : ∀ (l : Fin L) (i : Fin (w l.succ)), ∑ j : Fin (w l.castSucc), |W l i j| ≤ B l.succ)
    (r : Fin (w (Fin.last L))) :
    |reluNetVecEval L w W v r| ≤ ∏ l : Fin (L + 1), B l := by
  induction L with
  | zero =>
    rw [reluNetVecEval_zero, Fin.prod_univ_one]
    exact hv r
  | succ L ih =>
    rw [reluNetVecEval_succ, Fin.prod_univ_castSucc, mul_comm]
    exact abs_reluMultiLayerStep_le (W (Fin.last L))
      (reluNetVecEval L (fun i ↦ w i.castSucc) (fun i ↦ W i.castSucc) v)
      (hB (Fin.last (L + 1))) (Finset.prod_nonneg (fun i _ ↦ hB i.castSucc))
      (hW (Fin.last L))
      (ih (fun i ↦ w i.castSucc) (fun i ↦ W i.castSucc) (fun i ↦ B i.castSucc) v
        (fun i ↦ hB i.castSucc) hv (fun l ↦ hW l.castSucc)) r

private lemma exists_rat_reluNet_approx (L : ℕ) (w : Fin (L + 1) → ℕ)
    (B : Fin (L + 1) → ℝ) (hB_nn : ∀ l : Fin (L + 1), 0 ≤ B l)
    (W : ReluNetWeights L w)
    (hW : ∀ (l : Fin L) (i : Fin (w l.succ)), ∑ j : Fin (w l.castSucc), |W l i j| ≤ B l.succ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : (l : Fin L) → Matrix (Fin (w l.succ)) (Fin (w l.castSucc)) ℚ,
      (∀ (l : Fin L) (i : Fin (w l.succ)),
        ∑ j : Fin (w l.castSucc), |(Q l i j : ℝ)| ≤ B l.succ) ∧
      (∀ (v : Fin (w 0) → ℝ), (∀ j, |v j| ≤ B 0) →
        ∀ r : Fin (w (Fin.last L)),
          |reluNetVecEval L w (ratWeightsToReal Q) v r - reluNetVecEval L w W v r| < ε) := by
  induction L generalizing ε with
  | zero =>
    refine ⟨fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, fun v _ r ↦ ?_⟩
    rw [reluNetVecEval_zero, reluNetVecEval_zero, sub_self, abs_zero]
    exact hε
  | succ L ih =>
    let w' : Fin (L + 1) → ℕ := fun i ↦ w i.castSucc
    let B' : Fin (L + 1) → ℝ := fun i ↦ B i.castSucc
    let M' : ℝ := ∏ l : Fin (L + 1), B' l
    have hM'_nn : 0 ≤ M' := Finset.prod_nonneg (fun l _ ↦ hB_nn l.castSucc)
    let C_last : ℝ := B (Fin.last (L + 1))
    have hC_nn : 0 ≤ C_last := hB_nn (Fin.last (L + 1))
    have hε_prev : 0 < ε / (2 * (C_last + 1)) := div_pos hε (by positivity)
    have hε_mat : 0 < ε / (2 * (M' + 1)) := div_pos hε (by positivity)
    obtain ⟨Q', hQ'_bd, hQ'_approx⟩ :=
      ih w' B' (fun l ↦ hB_nn l.castSucc) (fun l ↦ W l.castSucc) (fun l ↦ hW l.castSucc) hε_prev
    obtain ⟨Q_last, hQ_last_bd, hQ_last_approx⟩ :=
      exists_rat_matrix_approx (W (Fin.last L)) hC_nn (hW (Fin.last L)) hε_mat
    let Q : (l : Fin (L + 1)) → Matrix (Fin (w l.succ)) (Fin (w l.castSucc)) ℚ :=
      fun l ↦ Fin.lastCases (motive := fun l ↦ Matrix (Fin (w l.succ)) (Fin (w l.castSucc)) ℚ)
        Q_last Q' l
    have hQ_cast : ∀ i : Fin L, Q i.castSucc = Q' i := fun i ↦ by
      simp [Q]
    have hQ_last_eq : Q (Fin.last L) = Q_last := by
      simp [Q]
    refine ⟨Q, fun l ↦ ?_, fun v hv r ↦ ?_⟩
    · refine Fin.lastCases
        (motive := fun l ↦ ∀ i : Fin (w l.succ),
          ∑ j : Fin (w l.castSucc), |(Q l i j : ℝ)| ≤ B l.succ)
        (fun i ↦ by rw [hQ_last_eq]; exact hQ_last_bd i)
        (fun j i ↦ by rw [hQ_cast j]; exact hQ'_bd j i) l
    · rw [reluNetVecEval_succ, reluNetVecEval_succ, reluMultiLayerStep_apply,
        reluMultiLayerStep_apply]
      have h_prev_eq : (fun i : Fin L ↦ ratWeightsToReal Q i.castSucc) = ratWeightsToReal Q' := by
        funext i r c; exact congrArg (fun M ↦ (M r c : ℝ)) (hQ_cast i)
      rw [h_prev_eq]
      have h_last_eq : ratWeightsToReal Q (Fin.last L) = fun i j ↦ (Q_last i j : ℝ) := by
        funext i j; exact congrArg (fun M ↦ (M i j : ℝ)) hQ_last_eq
      rw [h_last_eq]
      set uQ := reluNetVecEval L w' (ratWeightsToReal Q') v
      set uW := reluNetVecEval L w' (fun i ↦ W i.castSucc) v
      have huQ_bd : ∀ j : Fin (w' (Fin.last L)), |uQ j| ≤ M' := fun j ↦
        abs_reluNetVecEval_le L w' (ratWeightsToReal Q') B' v
          (fun l ↦ hB_nn l.castSucc) hv hQ'_bd j
      have hlip := abs_relu_sub_relu_le
        (∑ j : Fin (w' (Fin.last L)), (Q_last r j : ℝ) * uQ j)
        (∑ j : Fin (w' (Fin.last L)), W (Fin.last L) r j * uW j)
      rw [one_mul] at hlip
      refine lt_of_le_of_lt hlip ?_
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin (w' (Fin.last L)),
          |(Q_last r j : ℝ) * uQ j - W (Fin.last L) r j * uW j| ≤
            |(Q_last r j : ℝ) - W (Fin.last L) r j| * M' +
              |W (Fin.last L) r j| * (ε / (2 * (C_last + 1))) := fun j ↦ by
        have hid : (Q_last r j : ℝ) * uQ j - W (Fin.last L) r j * uW j =
            ((Q_last r j : ℝ) - W (Fin.last L) r j) * uQ j +
              W (Fin.last L) r j * (uQ j - uW j) := by ring
        rw [hid]
        calc
          |((Q_last r j : ℝ) - W (Fin.last L) r j) * uQ j + W (Fin.last L) r j * (uQ j - uW j)| ≤
              |((Q_last r j : ℝ) - W (Fin.last L) r j) * uQ j| +
                |W (Fin.last L) r j * (uQ j - uW j)| := abs_add_le _ _
          _ = |(Q_last r j : ℝ) - W (Fin.last L) r j| * |uQ j| +
                |W (Fin.last L) r j| * |uQ j - uW j| := by rw [abs_mul, abs_mul]
          _ ≤ |(Q_last r j : ℝ) - W (Fin.last L) r j| * M' +
                |W (Fin.last L) r j| * (ε / (2 * (C_last + 1))) :=
            add_le_add (mul_le_mul_of_nonneg_left (huQ_bd j) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (hQ'_approx v hv j).le (abs_nonneg _))
      calc
        |∑ j : Fin (w' (Fin.last L)), ((Q_last r j : ℝ) * uQ j - W (Fin.last L) r j * uW j)| ≤
            ∑ j : Fin (w' (Fin.last L)),
              |(Q_last r j : ℝ) * uQ j - W (Fin.last L) r j * uW j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin (w' (Fin.last L)),
              (|(Q_last r j : ℝ) - W (Fin.last L) r j| * M' +
                |W (Fin.last L) r j| * (ε / (2 * (C_last + 1)))) :=
          Finset.sum_le_sum (fun j _ ↦ hterm j)
        _ = (∑ j : Fin (w' (Fin.last L)), |(Q_last r j : ℝ) - W (Fin.last L) r j|) * M' +
              (∑ j : Fin (w' (Fin.last L)), |W (Fin.last L) r j|) * (ε / (2 * (C_last + 1))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ ≤ (ε / (2 * (M' + 1))) * M' + C_last * (ε / (2 * (C_last + 1))) :=
          add_le_add (mul_le_mul_of_nonneg_right (hQ_last_approx r).le hM'_nn)
            (mul_le_mul_of_nonneg_right (hW (Fin.last L) r) hε_prev.le)
        _ < ε / 2 + ε / 2 := by
          have h1 : (ε / (2 * (M' + 1))) * M' < ε / 2 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
          have h2 : C_last * (ε / (2 * (C_last + 1))) < ε / 2 := by
            rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
          linarith
        _ = ε := add_halves ε

private def reluNetClassRat {Ω : Type*} (L : ℕ) (w : Fin (L + 1) → ℕ)
    (B : Fin (L + 1) → ℝ) (θ_val : Ω → EuclideanSpace ℝ (Fin (w 0))) :
    Set (Ω → EuclideanSpace ℝ (Fin (w (Fin.last L)))) :=
  {h | ∃ Q : (l : Fin L) → Matrix (Fin (w l.succ)) (Fin (w l.castSucc)) ℚ,
    (∀ (l : Fin L) (i : Fin (w l.succ)), ∑ j : Fin (w l.castSucc), |(Q l i j : ℝ)| ≤ B l.succ) ∧
    h = fun ω ↦ reluNetEval L w (ratWeightsToReal Q) (θ_val ω)}

private lemma countable_reluNetClassRat {Ω : Type*} (L : ℕ) (w : Fin (L + 1) → ℕ)
    (B : Fin (L + 1) → ℝ) (θ_val : Ω → EuclideanSpace ℝ (Fin (w 0))) :
    (reluNetClassRat L w B θ_val).Countable := by
  have : ∀ l : Fin L, Countable (Matrix (Fin (w l.succ)) (Fin (w l.castSucc)) ℚ) := fun l ↦
    inferInstanceAs (Countable (Fin (w l.succ) → Fin (w l.castSucc) → ℚ))
  let S : Set ((l : Fin L) → Matrix (Fin (w l.succ)) (Fin (w l.castSucc)) ℚ) :=
    {Q | ∀ (l : Fin L) (i : Fin (w l.succ)), ∑ j : Fin (w l.castSucc), |(Q l i j : ℝ)| ≤ B l.succ}
  have hS : S.Countable := Set.to_countable S
  have heq : reluNetClassRat L w B θ_val =
      (fun Q ω ↦ reluNetEval L w (ratWeightsToReal Q) (θ_val ω)) '' S := by
    ext h; simp [reluNetClassRat, S, eq_comm]
  rw [heq]
  exact hS.image _

/-- **Repaired Theorem 4.2 (Generalization error and empirical Rademacher complexity bounds for
multi-layer, arbitrary-width, vector-valued depth-`L` ReLU networks)** (`\label{thm_ge}`,
lines 590–592, 630–649):
Let `P` be any probability measure on parameter space `\Omega`, `m > 0` the number of i.i.d.
training samples, `L` the network depth, `w : \mathrm{Fin}\,(L + 1) \to \mathbb{N}` arbitrary
layer widths with input dimension `k = w 0` and output dimension `n = w (\mathrm{Fin.last}\,L)`,
`B : \mathrm{Fin}\,(L + 1) \to \mathbb{R}_{\ge 0}` the input and layer `\ell_\infty` weight norm
bounds (`\|\theta(\omega)\| \le B_0`, `\|W^l\|_\infty \le B_l`), and `x^\ast` any measurable
bounded target policy (`\|x^\ast(\omega)\| \le B^\ast`). Letting `M = \prod_{l=0}^L B_l`,
both the generalization error `\mathcal{G}(\mathcal{H}^L)` under the squared Euclidean loss
`\ell(h(\theta), x^\ast(\theta)) = \|h(\theta) - x^\ast(\theta)\|^2` and twice the empirical
Rademacher complexity `2 \widehat{\mathfrak{R}}_T(\ell \circ \mathcal{H}^L)` satisfy the
width-independent `O(1 / \sqrt{m})` bound
`4 n (M + B^\ast) 2^L M / \sqrt{m}`. -/
theorem thm_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m : ℕ} (hm : 0 < m) (L : ℕ) (w : Fin (L + 1) → ℕ) (B : Fin (L + 1) → ℝ)
    (θ_val : Ω → EuclideanSpace ℝ (Fin (w 0)))
    (x_star : Ω → EuclideanSpace ℝ (Fin (w (Fin.last L))))
    {B_star : ℝ} (hB_star_nn : 0 ≤ B_star)
    (hB_nn : ∀ l : Fin (L + 1), 0 ≤ B l)
    (hθ_meas : Measurable θ_val) (hx_meas : Measurable x_star)
    (hθ_bound : ∀ ω : Ω, ‖θ_val ω‖ ≤ B 0)
    (hx_bound : ∀ ω : Ω, ‖x_star ω‖ ≤ B_star) :
    let M : ℝ := ∏ l : Fin (L + 1), B l
    let H := reluNetClass L w B θ_val
    probGeneralizationError P m squaredLoss x_star H ≤
        4 * (w (Fin.last L) : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) ∧
      ∀ T : Fin m → Ω,
        2 * ProbabilityTheory.empiricalRademacherComplexity (squaredLossClass x_star H) T ≤
          4 * (w (Fin.last L) : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) := by
  dsimp only
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let n := w (Fin.last L)
  set M : ℝ := ∏ l : Fin (L + 1), B l
  set H := reluNetClass L w B θ_val
  set Hq := reluNetClassRat L w B θ_val
  set ℱ := squaredLossClass x_star H
  set ℱq := squaredLossClass x_star Hq
  set ℱqn : Set (Ω → ℝ) := (-·) '' ℱq
  have hM_nn : 0 ≤ M := Finset.prod_nonneg (fun l _ ↦ hB_nn l)
  have hHq_sub_H : Hq ⊆ H := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [show H = reluNetClass L w B θ_val from rfl, reluNetClass_def]
    exact ⟨ratWeightsToReal Q, hQ, rfl⟩
  have hℱq_sub_ℱ : ℱq ⊆ ℱ := by
    rw [show ℱq = squaredLossClass x_star Hq from rfl, show ℱ = squaredLossClass x_star H from rfl,
      squaredLossClass_def, squaredLossClass_def]
    exact Set.image_mono hHq_sub_H
  have hHq_ne : Hq.Nonempty :=
    ⟨_, fun _ ↦ 0, fun l i ↦ by simp [hB_nn l.succ], rfl⟩
  have hH_ne : H.Nonempty := hHq_ne.mono hHq_sub_H
  have hrad_all : ∀ T : Fin m → Ω,
      ProbabilityTheory.empiricalRademacherComplexity ℱ T ≤
        2 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) := fun T ↦
    empiricalRademacherComplexity_squaredLoss_reluNetClass_le hm L w B θ_val x_star
      hB_star_nn hB_nn hθ_bound hx_bound T
  have h_norm_bound : ∀ h ∈ H, ∀ ω : Ω, ‖h ω‖ ≤ Real.sqrt (n : ℝ) * M := by
    intro h hh ω
    rw [show H = reluNetClass L w B θ_val from rfl, reluNetClass_def] at hh
    rcases hh with ⟨W, hW, rfl⟩
    have hsq : ‖reluNetEval L w W (θ_val ω)‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * M) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        ∑ r : Fin n, ‖(reluNetEval L w W (θ_val ω)).ofLp r‖ ^ 2 ≤ ∑ _r : Fin n, M ^ 2 := by
          refine Finset.sum_le_sum (fun r _ ↦ ?_)
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_reluNetEval_coord_le L w W B (θ_val ω) hB_nn (hθ_bound ω) hW r) 2
        _ = (n : ℝ) * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  let M_loss : ℝ := (Real.sqrt (n : ℝ) * M + B_star) ^ 2
  have hM_loss_nn : 0 ≤ M_loss := sq_nonneg _
  have h_loss_bd : ∀ f ∈ ℱ, ∀ ω : Ω, |f ω| ≤ M_loss := by
    intro f hf ω
    rw [show ℱ = squaredLossClass x_star H from rfl, squaredLossClass_def] at hf
    rcases hf with ⟨h, hh, rfl⟩
    dsimp only
    rw [abs_of_nonneg (squaredLoss_nonneg _ _), squaredLoss_apply]
    have htri : ‖h ω - x_star ω‖ ≤ Real.sqrt (n : ℝ) * M + B_star :=
      le_trans (norm_sub_le _ _) (add_le_add (h_norm_bound h hh ω) (hx_bound ω))
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h_loss_meas : ∀ f ∈ ℱ, Measurable f := by
    intro f hf
    rw [show ℱ = squaredLossClass x_star H from rfl, squaredLossClass_def] at hf
    rcases hf with ⟨h, hh, rfl⟩
    rw [show H = reluNetClass L w B θ_val from rfl, reluNetClass_def] at hh
    rcases hh with ⟨W, _, rfl⟩
    have hcont_h : Measurable (fun ω ↦ reluNetEval L w W (θ_val ω)) :=
      (continuous_reluNetEval L w W).measurable.comp hθ_meas
    simpa [squaredLoss_apply] using (hcont_h.sub hx_meas).norm.pow_const 2
  have h_loss_int : ∀ f ∈ ℱ, Integrable f P := fun f hf ↦
    Integrable.of_bound (h_loss_meas f hf).aestronglyMeasurable M_loss
      (ae_of_all P fun ω ↦ (Real.norm_eq_abs _).trans_le (h_loss_bd f hf ω))
  have h_sup_eq : ∀ T : Fin m → Ω,
      sSup ((fun h ↦ expectedLoss P squaredLoss x_star h -
        empiricalLoss squaredLoss x_star T h) '' H) =
      ProbabilityTheory.empiricalSupExcess P ℱqn T := fun T ↦ by
    have h_fn_eq : ∀ h ∈ H,
        expectedLoss P squaredLoss x_star h - empiricalLoss squaredLoss x_star T h =
          ProbabilityTheory.empiricalExpectation T (-(fun ω ↦ squaredLoss (h ω) (x_star ω))) -
            ∫ ω, (-(fun ω ↦ squaredLoss (h ω) (x_star ω))) ω ∂P := fun h _ ↦ by
      rw [expectedLoss_def, empiricalLoss_apply, ProbabilityTheory.empiricalExpectation_def,
        Fintype.card_fin, one_div]
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, integral_neg, mul_neg]
      ring
    have h_bdd_q : BddAbove
        ((fun f : Ω → ℝ ↦ ProbabilityTheory.empiricalExpectation T f - ∫ ω, f ω ∂P) '' ℱqn) := by
      refine ⟨2 * M_loss, ?_⟩
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      dsimp only
      have hf' : f ∈ ℱ := hℱq_sub_ℱ hf
      have h1 : |ProbabilityTheory.empiricalExpectation T (-f)| ≤ M_loss := by
        rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
        have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
        calc
          (m : ℝ)⁻¹ * |∑ i : Fin m, -f (T i)| ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, |-f (T i)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
          _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, M_loss :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum (fun i _ ↦ by rw [abs_neg]; exact h_loss_bd f hf' (T i)))
              (inv_nonneg.mpr hm_pos.le)
          _ = M_loss := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hm_pos]
      have h2 : |∫ ω, (-f) ω ∂P| ≤ M_loss := by
        calc
          |∫ ω, (-f) ω ∂P| = ‖∫ ω, (-f) ω ∂P‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ ω, ‖(-f) ω‖ ∂P := norm_integral_le_integral_norm _
          _ ≤ ∫ _ω, M_loss ∂P :=
            integral_mono (h_loss_int f hf').neg.norm (integrable_const M_loss)
              (fun ω ↦ by rw [Real.norm_eq_abs, Pi.neg_apply, abs_neg]; exact h_loss_bd f hf' ω)
          _ = M_loss := by simp
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    rw [ProbabilityTheory.empiricalSupExcess_def]
    apply le_antisymm
    · refine csSup_le (hH_ne.image _) ?_
      rintro _ ⟨h, hh, rfl⟩
      rw [show H = reluNetClass L w B θ_val from rfl, reluNetClass_def] at hh
      rcases hh with ⟨W, hW, rfl⟩
      dsimp only
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      let L_sq : ℝ := 2 * (Real.sqrt (n : ℝ) * M + B_star)
      have hL_sq_nn : 0 ≤ L_sq := by positivity
      let δ : ℝ := η / (2 * (L_sq * Real.sqrt (n : ℝ) + 1))
      have hδ_pos : 0 < δ := div_pos hη (by positivity)
      obtain ⟨Q, hQ_bd, hQ_approx⟩ := exists_rat_reluNet_approx L w B hB_nn W hW hδ_pos
      let hW_fn : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ reluNetEval L w W (θ_val ω)
      let hQ_fn : Ω → EuclideanSpace ℝ (Fin n) :=
        fun ω ↦ reluNetEval L w (ratWeightsToReal Q) (θ_val ω)
      have hW_mem : hW_fn ∈ H := by
        rw [show H = reluNetClass L w B θ_val from rfl, reluNetClass_def]
        exact ⟨W, hW, rfl⟩
      have hQ_mem_q : hQ_fn ∈ Hq := ⟨Q, hQ_bd, rfl⟩
      have hQ_mem : hQ_fn ∈ H := hHq_sub_H hQ_mem_q
      have hW_loss_mem : (fun ω ↦ squaredLoss (hW_fn ω) (x_star ω)) ∈ ℱ := by
        rw [show ℱ = squaredLossClass x_star H from rfl, squaredLossClass_def]
        exact ⟨hW_fn, hW_mem, rfl⟩
      have hQ_loss_mem : (fun ω ↦ squaredLoss (hQ_fn ω) (x_star ω)) ∈ ℱ := by
        rw [show ℱ = squaredLossClass x_star H from rfl, squaredLossClass_def]
        exact ⟨hQ_fn, hQ_mem, rfl⟩
      have hQ_loss_mem_q : (fun ω ↦ squaredLoss (hQ_fn ω) (x_star ω)) ∈ ℱq := by
        rw [show ℱq = squaredLossClass x_star Hq from rfl, squaredLossClass_def]
        exact ⟨hQ_fn, hQ_mem_q, rfl⟩
      have h_pt_loss : ∀ ω : Ω,
          |squaredLoss (hW_fn ω) (x_star ω) - squaredLoss (hQ_fn ω) (x_star ω)| ≤ η / 2 := by
        intro ω
        have h_diff_norm : ‖hW_fn ω - hQ_fn ω‖ ≤ Real.sqrt (n : ℝ) * δ := by
          have hsq : ‖hW_fn ω - hQ_fn ω‖ ^ 2 ≤ (Real.sqrt (n : ℝ) * δ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
            calc
              ∑ r : Fin n, ‖(hW_fn ω - hQ_fn ω).ofLp r‖ ^ 2 ≤ ∑ _r : Fin n, δ ^ 2 := by
                refine Finset.sum_le_sum (fun r _ ↦ ?_)
                have hcr : |(hW_fn ω - hQ_fn ω).ofLp r| < δ := by
                  have hlt := hQ_approx (θ_val ω).ofLp (fun j ↦
                    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (θ_val ω) j)
                      (hθ_bound ω)) r
                  rw [abs_sub_comm] at hlt
                  simpa [hW_fn, hQ_fn, reluNetEval_def, PiLp.sub_apply] using hlt
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hcr.le 2
              _ = (n : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
        have hlip := abs_squaredLoss_sub_squaredLoss_le
          (h_norm_bound hW_fn hW_mem ω) (h_norm_bound hQ_fn hQ_mem ω) (hx_bound ω)
        calc
          |squaredLoss (hW_fn ω) (x_star ω) - squaredLoss (hQ_fn ω) (x_star ω)| ≤
              L_sq * (Real.sqrt (n : ℝ) * δ) :=
            le_trans hlip (mul_le_mul_of_nonneg_left h_diff_norm hL_sq_nn)
          _ ≤ η / 2 := by
            dsimp [δ]
            rw [← mul_assoc, mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith
      have h_exp_diff :
          expectedLoss P squaredLoss x_star hW_fn - expectedLoss P squaredLoss x_star hQ_fn ≤
            η / 2 := by
        rw [expectedLoss_def, expectedLoss_def,
          ← integral_sub (h_loss_int _ hW_loss_mem) (h_loss_int _ hQ_loss_mem)]
        calc
          ∫ ω, (squaredLoss (hW_fn ω) (x_star ω) - squaredLoss (hQ_fn ω) (x_star ω)) ∂P ≤
              ∫ _ω, (η / 2) ∂P :=
            integral_mono
              ((h_loss_int _ hW_loss_mem).sub (h_loss_int _ hQ_loss_mem))
              (integrable_const _) (fun ω ↦ le_trans (le_abs_self _) (h_pt_loss ω))
          _ = η / 2 := by simp
      have h_emp_diff :
          empiricalLoss squaredLoss x_star T hQ_fn - empiricalLoss squaredLoss x_star T hW_fn ≤
            η / 2 := by
        have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
        rw [empiricalLoss_apply, empiricalLoss_apply, ← mul_sub, ← Finset.sum_sub_distrib]
        calc
          (1 / (m : ℝ)) * ∑ i : Fin m,
              (squaredLoss (hQ_fn (T i)) (x_star (T i)) -
                squaredLoss (hW_fn (T i)) (x_star (T i))) ≤
              (1 / (m : ℝ)) * ∑ _i : Fin m, (η / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum (fun i _ ↦ ?_)
            have h1 := h_pt_loss (T i)
            rw [abs_sub_comm] at h1
            exact le_trans (le_abs_self _) h1
          _ = η / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hm_pos]
      have h_le_sup :
          expectedLoss P squaredLoss x_star hQ_fn - empiricalLoss squaredLoss x_star T hQ_fn ≤
            sSup ((fun f : Ω → ℝ ↦ ProbabilityTheory.empiricalExpectation T f - ∫ ω, f ω ∂P) ''
              ℱqn) := by
        rw [h_fn_eq hQ_fn hQ_mem]
        exact le_csSup h_bdd_q ⟨-(fun ω ↦ squaredLoss (hQ_fn ω) (x_star ω)),
          ⟨_, hQ_loss_mem_q, rfl⟩, rfl⟩
      linarith
    · have hℱq_ne : ℱq.Nonempty := by
        rw [show ℱq = squaredLossClass x_star Hq from rfl, squaredLossClass_def]
        exact hHq_ne.image _
      have hℱqn_ne : ℱqn.Nonempty := hℱq_ne.image _
      refine csSup_le (hℱqn_ne.image _) ?_
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rw [show ℱq = squaredLossClass x_star Hq from rfl, squaredLossClass_def] at hf
      rcases hf with ⟨h, hh, rfl⟩
      dsimp only
      rw [← h_fn_eq h (hHq_sub_H hh)]
      have h_bdd_H : BddAbove
          ((fun h' ↦ expectedLoss P squaredLoss x_star h' -
            empiricalLoss squaredLoss x_star T h') '' H) := by
        refine ⟨2 * M_loss, ?_⟩
        rintro _ ⟨h', hh', rfl⟩
        dsimp only
        rw [h_fn_eq h' hh']
        have hf' : (fun ω ↦ squaredLoss (h' ω) (x_star ω)) ∈ ℱ := by
          rw [show ℱ = squaredLossClass x_star H from rfl, squaredLossClass_def]
          exact ⟨h', hh', rfl⟩
        have h1 : |ProbabilityTheory.empiricalExpectation T
            (-(fun ω ↦ squaredLoss (h' ω) (x_star ω)))| ≤ M_loss := by
          rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
          have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
          calc
            (m : ℝ)⁻¹ * |∑ i : Fin m, -squaredLoss (h' (T i)) (x_star (T i))| ≤
                (m : ℝ)⁻¹ * ∑ i : Fin m, |-squaredLoss (h' (T i)) (x_star (T i))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
            _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, M_loss :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum (fun i _ ↦ by rw [abs_neg]; exact h_loss_bd _ hf' (T i)))
                (inv_nonneg.mpr hm_pos.le)
            _ = M_loss := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ne_of_gt hm_pos]
        have h2 : |∫ ω, (-(fun ω ↦ squaredLoss (h' ω) (x_star ω))) ω ∂P| ≤ M_loss := by
          calc
            |∫ ω, (-(fun ω ↦ squaredLoss (h' ω) (x_star ω))) ω ∂P| =
                ‖∫ ω, (-(fun ω ↦ squaredLoss (h' ω) (x_star ω))) ω ∂P‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ ω, ‖(-(fun ω ↦ squaredLoss (h' ω) (x_star ω))) ω‖ ∂P :=
              norm_integral_le_integral_norm _
            _ ≤ ∫ _ω, M_loss ∂P :=
              integral_mono (h_loss_int _ hf').neg.norm (integrable_const M_loss)
                (fun ω ↦ by rw [Real.norm_eq_abs, Pi.neg_apply, abs_neg]; exact h_loss_bd _ hf' ω)
            _ = M_loss := by simp
        linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
      exact le_csSup h_bdd_H ⟨h, hHq_sub_H hh, rfl⟩
  have hcount_ℱq : ℱq.Countable := by
    rw [show ℱq = squaredLossClass x_star Hq from rfl, squaredLossClass_def]
    exact (countable_reluNetClassRat L w B θ_val).image _
  have hcount_ℱqn : ℱqn.Countable := hcount_ℱq.image _
  have hmeas_ℱqn : ∀ f ∈ ℱqn, Measurable f := by
    rintro _ ⟨f, hf, rfl⟩; exact (h_loss_meas f (hℱq_sub_ℱ hf)).neg
  have hbdd_ℱqn : ∀ f ∈ ℱqn, ∀ ω : Ω, |f ω| ≤ M_loss := by
    rintro _ ⟨f, hf, rfl⟩ ω
    dsimp only
    rw [Pi.neg_apply, abs_neg]
    exact h_loss_bd f (hℱq_sub_ℱ hf) ω
  have h_symm :=
    ProbabilityTheory.integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin m) P
      hcount_ℱqn hmeas_ℱqn hM_loss_nn hbdd_ℱqn
  have h_int_rad :=
    ProbabilityTheory.integrable_empiricalRademacherComplexity_of_bdd (κ := Fin m) P
      hcount_ℱqn hmeas_ℱqn hM_loss_nn hbdd_ℱqn
  have h_pop_le :
      ProbabilityTheory.populationRademacherComplexity (Fin m) P ℱqn ≤
        2 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) := by
    rw [ProbabilityTheory.populationRademacherComplexity_def]
    calc
      ∫ T : Fin m → Ω, ProbabilityTheory.empiricalRademacherComplexity ℱqn T
          ∂Measure.pi (fun _ : Fin m ↦ P) ≤
        ∫ _T : Fin m → Ω,
          (2 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ))
          ∂Measure.pi (fun _ : Fin m ↦ P) := by
        refine integral_mono h_int_rad (integrable_const _) (fun T ↦ ?_)
        rw [ProbabilityTheory.empiricalRademacherComplexity_neg]
        exact le_trans
          (ProbabilityTheory.empiricalRademacherComplexity_mono hℱq_sub_ℱ
            ⟨M_loss, fun f hf i ↦ h_loss_bd f hf (T i)⟩)
          (hrad_all T)
      _ = 2 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  constructor
  · rw [probGeneralizationError_def]
    simp_rw [h_sup_eq]
    have h_step : 2 * ProbabilityTheory.populationRademacherComplexity (Fin m) P ℱqn ≤
        4 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left h_pop_le zero_le_two
      linarith [show 2 * (2 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ)) =
        4 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) by ring]
    exact le_trans h_symm h_step
  · intro T
    have h2 := mul_le_mul_of_nonneg_left (hrad_all T) zero_le_two
    linarith [show 2 * (2 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ)) =
      4 * (n : ℝ) * (M + B_star) * (2 : ℝ) ^ L * M / Real.sqrt (m : ℝ) by ring]

end Papers.arxiv_2308_10534
