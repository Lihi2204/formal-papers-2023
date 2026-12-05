module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Thouless-Anderson-Palmer
   equations for the Multi-species Sherrington-Kirkpatrick model", arXiv:2308.09099 (v1),
   https://arxiv.org/abs/2308.09099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09099.CavityShiftBounds

/-!
# Spin-Averaged Ratio and Onsager Reaction Cavity Corollaries

This module formalizes the spin-averaged cavity ratio concentration and Onsager reaction
concentration corollaries from Section 2 of Wu (`arXiv:2308.09099v1`), proving $(2k)$-th moment
bounds with constants independent of both system size $N$ and external field $h$, uniformly across
empirical species weights and shifted cavity inverse temperatures $\beta' \in [0, \beta]$ with
$\beta - \beta' \le \beta / N$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_09099.cavityTiltExp`: spin-tilt Boltzmann factor
  $\mathcal{E}_s(\varepsilon, \sigma) = \exp(\varepsilon (\frac{\beta}{\sqrt{N}} \sum_j \eta_j^s
  \sigma_j + h))$.
- `Papers.arxiv_2308_09099.cavityFieldWeight_eq_cavityTiltExp`: exact identification of
  `cavityFieldWeight` at size $M + 1$ with `cavityTiltExp (βMinus β M)`.
- `Papers.arxiv_2308_09099.cor2_tanh_concentration`,
  `Papers.arxiv_2308_09099.cor2_onsager_concentration`: $(2k)$-th moment bounds for the cavity
  ratio $\langle \mathrm{Av}\, \varepsilon_s \mathcal{E}_s \rangle / \langle \mathrm{Av}\,
  \mathcal{E}_s \rangle$ and the Onsager reaction identity (`cor2_tanh_uniform_cavity`,
  `cor2_onsager_uniform_cavity` uniform over empirical species weights and shifted cavity inverse
  temperatures).

## Source correspondence

In `main.tex` (`arXiv:2308.09099v1`, Section 2):
- `\label{cor:2}`, `\eqref{eq:cor2-1}`, `\eqref{eq:cor2-2}` (`main.tex:238-249`, proof
  `main.tex:251-286`): `cor2_tanh_concentration`, `cor2_onsager_concentration`,
  `cor2_tanh_uniform_cavity`, `cor2_onsager_uniform_cavity`.

## Formalization Notes

Minor typographical slips in the proof of `\label{cor:2}` in `main.tex`:
- `main.tex:265, 269`: omitted outer exponent $^{2k}$ on intermediate centered moments.
- `main.tex:282`: intermediate display writes $\beta^2 (\Delta^2 \Lambda (\mathbf{1} -
  \mathbf{q}))_s$ for $\beta (\Delta^2 \Lambda (\mathbf{1} - \mathbf{q}))_s$ (`main.tex:203, 231,
  246, 277`).
-/

public section

namespace Papers.arxiv_2308_09099

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology Matrix.Norms.L2Operator

/-! ### 1. Cavity Spin-Tilt Factor and Pointwise Algebraic Decompositions -/

section PointwiseDecompositions

/-- Cavity spin-tilt factor
$\mathcal{E}_s(\varepsilon, \sigma) = \exp\!\bigl(\varepsilon (\frac{\beta}{\sqrt{N}} \sum_{j=1}^N
\eta_j^s \sigma_j + h)\bigr)$ for $\varepsilon \in \mathrm{Bool}$. -/
noncomputable def cavityTiltExp (β h : ℝ) {N : ℕ} (η : Fin N → ℝ)
    (ε : Bool) (σ : Fin N → Bool) : ℝ :=
  Real.exp (isingSpin ε * ((β / Real.sqrt N) * (∑ j : Fin N, η j * isingSpin (σ j)) + h))

/-- Definitional unfolding of `cavityTiltExp`. -/
theorem cavityTiltExp_def (β h : ℝ) {N : ℕ} (η : Fin N → ℝ)
    (ε : Bool) (σ : Fin N → Bool) :
    cavityTiltExp β h η ε σ =
      Real.exp (isingSpin ε * ((β / Real.sqrt N) * (∑ j : Fin N, η j * isingSpin (σ j)) + h)) := by
  rfl

/-- For any cavity size $M \ge 1$, `cavityFieldWeight β h M g i ε τ` coincides with
`cavityTiltExp (βMinus β M) h` evaluated at the site-$i$ cavity coupling vector. -/
theorem cavityFieldWeight_eq_cavityTiltExp (β h : ℝ) {M : ℕ} (hM : 0 < M)
    (g : Fin (M + 1) → Fin (M + 1) → ℝ) (i : Fin (M + 1))
    (ε : Bool) (τ : Fin M → Bool) :
    cavityFieldWeight β h M g i ε τ =
      cavityTiltExp (βMinus β M) h
        (fun k ↦ if i < i.succAbove k then g i (i.succAbove k) else g (i.succAbove k) i) ε τ := by
  rw [cavityFieldWeight_def, cavityTiltExp_def, βMinus_div_sqrt β hM]

private lemma mskExpect_centeredSpin_linear_eq_zero {N : ℕ} (β' h : ℝ)
    (g₀ : Fin N → Fin N → ℝ) (η₀ : Fin N → ℝ) :
    mskExpect β' h N g₀
        (fun σ ↦ (1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) = 0 := by
  rw [mskExpect_eq_sum_replicaWeight]
  obtain ⟨_, _, hw_sum⟩ := replicaWeight_bounds h (mskField β' N g₀)
  simp_rw [← mul_assoc, mul_comm _ (1 / Real.sqrt N), mul_assoc, ← Finset.mul_sum]
  rw [mul_eq_zero]; right
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [centeredSpin_def, mskExpect_eq_sum_replicaWeight]
  have hr : ∀ σ : Fin N → Bool,
      replicaWeight h (mskField β' N g₀) σ *
        (η₀ j * (isingSpin (σ j) -
          ∑ τ : Fin N → Bool, replicaWeight h (mskField β' N g₀) τ * isingSpin (τ j))) =
      η₀ j * (replicaWeight h (mskField β' N g₀) σ * isingSpin (σ j)) -
        (η₀ j * ∑ τ : Fin N → Bool, replicaWeight h (mskField β' N g₀) τ * isingSpin (τ j)) *
          replicaWeight h (mskField β' N g₀) σ := fun _ ↦ by ring
  simp_rw [hr]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw_sum, mul_one, sub_self]

private lemma gibbs_exp_centered_ge_one {N : ℕ} (β' h : ℝ) (g₀ : Fin N → Fin N → ℝ)
    (η₀ : Fin N → ℝ) (a : ℝ) :
    1 ≤ mskExpect β' h N g₀ (fun σ ↦
      Real.exp (a * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j))) := by
  have hz := mskExpect_centeredSpin_linear_eq_zero β' h g₀ η₀
  rw [mskExpect_eq_sum_replicaWeight] at hz ⊢
  obtain ⟨hw_nn, _, hw_sum⟩ := replicaWeight_bounds h (mskField β' N g₀)
  have hle : ∀ σ : Fin N → Bool,
      replicaWeight h (mskField β' N g₀) σ *
        (1 + a * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)) ≤
      replicaWeight h (mskField β' N g₀) σ *
        Real.exp (a * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)) :=
    fun σ ↦ by
      have hexp := Real.add_one_le_exp
        (a * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j))
      exact mul_le_mul_of_nonneg_left (by linarith) (hw_nn σ)
  calc (1 : ℝ)
      = (∑ σ : Fin N → Bool, replicaWeight h (mskField β' N g₀) σ) +
          a * ∑ σ : Fin N → Bool, replicaWeight h (mskField β' N g₀) σ *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) := by
        rw [hw_sum, hz, mul_zero, add_zero]
    _ = ∑ σ : Fin N → Bool, replicaWeight h (mskField β' N g₀) σ *
          (1 + a * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ _ := Finset.sum_le_sum fun σ _ ↦ hle σ

private lemma cavityTilt_gibbs_splits {N : ℕ} (β' h : ℝ) (g₀ : Fin N → Fin N → ℝ)
    (η₀ : Fin N → ℝ) :
    let Y := (β' / Real.sqrt N) *
      (∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j))) + h
    let E_pos := mskExpect β' h N g₀
      (fun σ ↦ Real.exp (β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    let E_neg := mskExpect β' h N g₀
      (fun σ ↦ Real.exp (-β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    let D_pos := mskExpect β' h N g₀
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) *
        Real.exp (β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    let D_neg := mskExpect β' h N g₀
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) *
        Real.exp (-β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    mskExpect β' h N g₀ (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η₀ ε σ) =
        (1 / 2 : ℝ) * Real.exp Y * E_pos + (1 / 2 : ℝ) * Real.exp (-Y) * E_neg ∧
      mskExpect β' h N g₀ (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h η₀ ε σ) =
        (1 / 2 : ℝ) * Real.exp Y * E_pos - (1 / 2 : ℝ) * Real.exp (-Y) * E_neg ∧
      mskExpect β' h N g₀
        (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) *
          spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) =
        (1 / 2 : ℝ) * Real.exp Y * D_pos + (1 / 2 : ℝ) * Real.exp (-Y) * D_neg := by
  intro Y E_pos E_neg D_pos D_neg
  have hsplit_exp : ∀ σ : Fin N → Bool,
      (β' / Real.sqrt N) * (∑ j : Fin N, η₀ j * isingSpin (σ j)) + h =
        β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) + Y := by
    intro σ; dsimp only [Y]
    simp_rw [centeredSpin_def, mul_sub, Finset.sum_sub_distrib]
    rw [div_eq_mul_one_div β' (Real.sqrt N)]; ring
  have hexp_pos : ∀ σ : Fin N → Bool,
      Real.exp (β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) + Y) =
        Real.exp (β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)) *
          Real.exp Y := fun _ ↦ Real.exp_add _ _
  have hexp_neg : ∀ σ : Fin N → Bool,
      Real.exp (-(β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) + Y)) =
        Real.exp (-β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)) *
          Real.exp (-Y) := fun _ ↦ by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [E_pos, E_neg]
    simp only [mskExpect_eq_sum_replicaWeight, spinAvg_def, cavityTiltExp_def,
      isingSpin_true, isingSpin_false, one_mul, neg_one_mul]
    simp_rw [hsplit_exp]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hexp_pos σ, hexp_neg σ]; ring
  · dsimp only [E_pos, E_neg]
    simp only [mskExpect_eq_sum_replicaWeight, spinAvg_def, cavityTiltExp_def,
      isingSpin_true, isingSpin_false, one_mul, neg_one_mul]
    simp_rw [hsplit_exp]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hexp_pos σ, hexp_neg σ]; ring
  · dsimp only [D_pos, D_neg]
    simp only [mskExpect_eq_sum_replicaWeight, spinAvg_def, cavityTiltExp_def,
      isingSpin_true, isingSpin_false, one_mul, neg_one_mul]
    simp_rw [hsplit_exp]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hexp_pos σ, hexp_neg σ]; ring

private lemma abs_cor2_tanh_pointwise_le {N : ℕ} (β' h : ℝ) (g₀ : Fin N → Fin N → ℝ)
    (η₀ : Fin N → ℝ) (c₀ : ℝ) :
    let A_num := mskExpect β' h N g₀
      (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h η₀ ε σ)
    let A_den := mskExpect β' h N g₀ (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η₀ ε σ)
    let Y := (β' / Real.sqrt N) *
      (∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j))) + h
    let E_pos := mskExpect β' h N g₀
      (fun σ ↦ Real.exp (β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    let E_neg := mskExpect β' h N g₀
      (fun σ ↦ Real.exp (-β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    0 < A_den ∧ |A_num / A_den - Real.tanh Y| ≤ 2 * |E_pos - c₀| + 2 * |E_neg - c₀| := by
  intro A_num A_den Y E_pos E_neg
  have hE_pos_ge : 1 ≤ E_pos := gibbs_exp_centered_ge_one β' h g₀ η₀ β'
  have hE_neg_ge : 1 ≤ E_neg := gibbs_exp_centered_ge_one β' h g₀ η₀ (-β')
  obtain ⟨hA_den_raw, hA_num_raw, _⟩ := cavityTilt_gibbs_splits β' h g₀ η₀
  have hA_den_eq : A_den =
      (1 / 2 : ℝ) * Real.exp Y * E_pos + (1 / 2 : ℝ) * Real.exp (-Y) * E_neg := hA_den_raw
  have hA_num_eq : A_num =
      (1 / 2 : ℝ) * Real.exp Y * E_pos - (1 / 2 : ℝ) * Real.exp (-Y) * E_neg := hA_num_raw
  have hA_den_pos : 0 < A_den := by
    rw [hA_den_eq]; nlinarith [Real.exp_pos Y, Real.exp_pos (-Y)]
  refine ⟨hA_den_pos, ?_⟩
  let p_pos : ℝ := ((1 / 2 : ℝ) * Real.exp Y) / A_den
  let p_neg : ℝ := ((1 / 2 : ℝ) * Real.exp (-Y)) / A_den
  have hp_pos_nn : 0 ≤ p_pos := div_nonneg (by positivity) hA_den_pos.le
  have hp_neg_nn : 0 ≤ p_neg := div_nonneg (by positivity) hA_den_pos.le
  have hp_pos_le : p_pos ≤ 1 := by
    dsimp only [p_pos]; rw [div_le_one hA_den_pos, hA_den_eq]
    nlinarith [Real.exp_pos Y, Real.exp_pos (-Y)]
  have hp_neg_le : p_neg ≤ 1 := by
    dsimp only [p_neg]; rw [div_le_one hA_den_pos, hA_den_eq]
    nlinarith [Real.exp_pos Y, Real.exp_pos (-Y)]
  have hexp_sum_ne : Real.exp Y + Real.exp (-Y) ≠ 0 :=
    (add_pos (Real.exp_pos Y) (Real.exp_pos (-Y))).ne'
  have hid : A_num / A_den - Real.tanh Y =
      p_pos * (1 - Real.tanh Y) * (E_pos - c₀) -
        p_neg * (1 + Real.tanh Y) * (E_neg - c₀) := by
    dsimp only [p_pos, p_neg]
    rw [Real.tanh_eq, hA_num_eq]
    have hden_ne : A_den ≠ 0 := hA_den_pos.ne'
    field_simp [hden_ne, hexp_sum_ne]
    rw [hA_den_eq]; ring
  have htanh_lt : |Real.tanh Y| ≤ 1 := by
    rw [Real.tanh_eq, abs_div, abs_of_pos (add_pos (Real.exp_pos Y) (Real.exp_pos (-Y))),
      div_le_one (add_pos (Real.exp_pos Y) (Real.exp_pos (-Y))), abs_le]
    exact ⟨by linarith [Real.exp_pos Y, Real.exp_pos (-Y)],
      by linarith [Real.exp_pos Y, Real.exp_pos (-Y)]⟩
  have h1m_nn : 0 ≤ 1 - Real.tanh Y := by linarith [(abs_le.mp htanh_lt).2]
  have h1m_le : 1 - Real.tanh Y ≤ 2 := by linarith [(abs_le.mp htanh_lt).1]
  have h1p_nn : 0 ≤ 1 + Real.tanh Y := by linarith [(abs_le.mp htanh_lt).1]
  have h1p_le : 1 + Real.tanh Y ≤ 2 := by linarith [(abs_le.mp htanh_lt).2]
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hp_pos_nn, abs_of_nonneg h1m_nn,
    abs_of_nonneg hp_neg_nn, abs_of_nonneg h1p_nn]
  have hb1 : p_pos * (1 - Real.tanh Y) * |E_pos - c₀| ≤ 2 * |E_pos - c₀| :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul hp_pos_le h1m_le h1m_nn zero_le_one).trans_eq (one_mul 2)) (abs_nonneg _)
  have hb2 : p_neg * (1 + Real.tanh Y) * |E_neg - c₀| ≤ 2 * |E_neg - c₀| :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul hp_neg_le h1p_le h1p_nn zero_le_one).trans_eq (one_mul 2)) (abs_nonneg _)
  linarith

private lemma abs_cor2_onsager_pointwise_le {N : ℕ} (β' h : ℝ) (g₀ : Fin N → Fin N → ℝ)
    (η₀ : Fin N → ℝ) {bv : ℝ} (hbv : 0 ≤ bv) (c₀ : ℝ) :
    let A_num := mskExpect β' h N g₀
      (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h η₀ ε σ)
    let A_den := mskExpect β' h N g₀ (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h η₀ ε σ)
    let E_pos := mskExpect β' h N g₀
      (fun σ ↦ Real.exp (β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    let E_neg := mskExpect β' h N g₀
      (fun σ ↦ Real.exp (-β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    let D_pos := mskExpect β' h N g₀
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) *
        Real.exp (β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    let D_neg := mskExpect β' h N g₀
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) *
        Real.exp (-β' * ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j)))
    |(1 / Real.sqrt N) *
        (∑ j : Fin N, η₀ j *
          (mskExpect β' h N g₀
            (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) / A_den)) -
      bv * (A_num / A_den) -
      (1 / Real.sqrt N) *
        ∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j))| ≤
      |D_pos - bv * c₀| + |D_neg - (-bv * c₀)| + bv * |E_pos - c₀| + bv * |E_neg - c₀| := by
  intro A_num A_den E_pos E_neg D_pos D_neg
  let Y := (β' / Real.sqrt N) *
    (∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j))) + h
  have hE_pos_ge : 1 ≤ E_pos := gibbs_exp_centered_ge_one β' h g₀ η₀ β'
  have hE_neg_ge : 1 ≤ E_neg := gibbs_exp_centered_ge_one β' h g₀ η₀ (-β')
  obtain ⟨hA_den_raw, hA_num_raw, hnum_D_raw⟩ := cavityTilt_gibbs_splits β' h g₀ η₀
  have hA_den_eq : A_den =
      (1 / 2 : ℝ) * Real.exp Y * E_pos + (1 / 2 : ℝ) * Real.exp (-Y) * E_neg := hA_den_raw
  have hA_num_eq : A_num =
      (1 / 2 : ℝ) * Real.exp Y * E_pos - (1 / 2 : ℝ) * Real.exp (-Y) * E_neg := hA_num_raw
  have hnum_D : mskExpect β' h N g₀
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) *
        spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) =
      (1 / 2 : ℝ) * Real.exp Y * D_pos + (1 / 2 : ℝ) * Real.exp (-Y) * D_neg := hnum_D_raw
  have hA_den_pos : 0 < A_den := by
    rw [hA_den_eq]; nlinarith [Real.exp_pos Y, Real.exp_pos (-Y)]
  have hD_comb : (1 / Real.sqrt N) *
      (∑ j : Fin N, η₀ j *
        (mskExpect β' h N g₀
          (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) / A_den)) -
      (1 / Real.sqrt N) *
        ∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j)) =
      ((1 / 2 : ℝ) * Real.exp Y * D_pos + (1 / 2 : ℝ) * Real.exp (-Y) * D_neg) / A_den := by
    have hden_ne : A_den ≠ 0 := hA_den_pos.ne'
    rw [← hnum_D]
    have hlhs_eq : (1 / Real.sqrt N) *
        (∑ j : Fin N, η₀ j *
          (mskExpect β' h N g₀
            (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) / A_den)) -
        (1 / Real.sqrt N) *
          ∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j)) =
        ((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j *
          (mskExpect β' h N g₀
            (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) -
            mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j)) * A_den)) / A_den := by
      rw [eq_div_iff hden_ne, sub_mul, mul_assoc, Finset.sum_mul, mul_assoc, Finset.sum_mul,
        ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc (η₀ j), div_mul_cancel₀ _ hden_ne]; ring
    rw [hlhs_eq]; congr 1
    dsimp only [A_den]
    conv_rhs => rw [mskExpect_eq_sum_replicaWeight]
    have hrhs_sum : (∑ σ : Fin N → Bool, replicaWeight h (mskField β' N g₀) σ *
        (((1 / Real.sqrt N) * ∑ j : Fin N, η₀ j * centeredSpin β' h g₀ σ j) *
          spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ))) =
        ∑ σ : Fin N → Bool, ∑ j : Fin N, (1 / Real.sqrt N) * (η₀ j *
          (replicaWeight h (mskField β' N g₀) σ *
            (isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) -
            mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j)) *
              (replicaWeight h (mskField β' N g₀) σ *
                spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)))) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp_rw [centeredSpin_def, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrhs_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← mskExpect_eq_sum_replicaWeight, ← mskExpect_eq_sum_replicaWeight]
  let p_pos : ℝ := ((1 / 2 : ℝ) * Real.exp Y) / A_den
  let p_neg : ℝ := ((1 / 2 : ℝ) * Real.exp (-Y)) / A_den
  have hp_pos_nn : 0 ≤ p_pos := div_nonneg (by positivity) hA_den_pos.le
  have hp_neg_nn : 0 ≤ p_neg := div_nonneg (by positivity) hA_den_pos.le
  have hp_pos_le : p_pos ≤ 1 := by
    dsimp only [p_pos]; rw [div_le_one hA_den_pos, hA_den_eq]
    nlinarith [Real.exp_pos Y, Real.exp_pos (-Y)]
  have hp_neg_le : p_neg ≤ 1 := by
    dsimp only [p_neg]; rw [div_le_one hA_den_pos, hA_den_eq]
    nlinarith [Real.exp_pos Y, Real.exp_pos (-Y)]
  have hid : (1 / Real.sqrt N) *
      (∑ j : Fin N, η₀ j *
        (mskExpect β' h N g₀
          (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) / A_den)) -
      bv * (A_num / A_den) -
      (1 / Real.sqrt N) *
        ∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j)) =
      p_pos * (D_pos - bv * c₀) + p_neg * (D_neg - (-bv * c₀)) -
        p_pos * bv * (E_pos - c₀) + p_neg * bv * (E_neg - c₀) := by
    have hrearr : (1 / Real.sqrt N) *
        (∑ j : Fin N, η₀ j *
          (mskExpect β' h N g₀
            (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) / A_den)) -
        bv * (A_num / A_den) -
        (1 / Real.sqrt N) *
          ∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j)) =
        ((1 / Real.sqrt N) *
          (∑ j : Fin N, η₀ j *
            (mskExpect β' h N g₀
              (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h η₀ ε σ)) / A_den)) -
          (1 / Real.sqrt N) *
            ∑ j : Fin N, η₀ j * mskExpect β' h N g₀ (fun τ ↦ isingSpin (τ j))) -
          bv * (A_num / A_den) := by ring
    rw [hrearr, hD_comb, hA_num_eq]
    dsimp only [p_pos, p_neg]
    have hden_ne : A_den ≠ 0 := hA_den_pos.ne'
    field_simp [hden_ne]; ring
  rw [hid]
  have htri : |p_pos * (D_pos - bv * c₀) + p_neg * (D_neg - (-bv * c₀)) -
      p_pos * bv * (E_pos - c₀) + p_neg * bv * (E_neg - c₀)| ≤
      |p_pos * (D_pos - bv * c₀)| + |p_neg * (D_neg - (-bv * c₀))| +
        |p_pos * bv * (E_pos - c₀)| + |p_neg * bv * (E_neg - c₀)| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  refine htri.trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hp_pos_nn, abs_of_nonneg hp_neg_nn, abs_of_nonneg hbv]
  have h1 : p_pos * |D_pos - bv * c₀| ≤ |D_pos - bv * c₀| :=
    (mul_le_mul_of_nonneg_right hp_pos_le (abs_nonneg _)).trans_eq (one_mul _)
  have h2 : p_neg * |D_neg - (-bv * c₀)| ≤ |D_neg - (-bv * c₀)| :=
    (mul_le_mul_of_nonneg_right hp_neg_le (abs_nonneg _)).trans_eq (one_mul _)
  have h3 : p_pos * bv * |E_pos - c₀| ≤ bv * |E_pos - c₀| :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hp_pos_le hbv).trans_eq (one_mul _))
      (abs_nonneg _)
  have h4 : p_neg * bv * |E_neg - c₀| ≤ bv * |E_neg - c₀| :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hp_neg_le hbv).trans_eq (one_mul _))
      (abs_nonneg _)
  linarith

end PointwiseDecompositions

/-! ### 2. Main Spin-Averaged Ratio and Onsager Concentration Corollaries -/

section MainCorollaries

private lemma cavityTilt_observables_measurable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ}
    (hmeas_g : ∀ i j, Measurable (fun ω ↦ g ω i j))
    (hmeas_η : ∀ j, Measurable (fun ω ↦ η ω j)) (β' h : ℝ) :
    Measurable (fun ω : Ω ↦ mskExpect β' h N (g ω)
      (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h (η ω) ε σ)) ∧
    Measurable (fun ω : Ω ↦ mskExpect β' h N (g ω)
      (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ)) ∧
    ∀ j : Fin N, Measurable (fun ω : Ω ↦ mskExpect β' h N (g ω)
      (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h (η ω) ε σ))) := by
  have hmf : Measurable (fun ω : Ω ↦ mskField β' N (g ω)) := by
    refine Measurable.of_eval fun σ ↦ ?_
    simp only [mskField_def]
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ((hmeas_g i j).mul_const _).mul_const _)
  have hrw_m : ∀ τ : Fin N → Bool,
      Measurable (fun ω : Ω ↦ replicaWeight h (mskField β' N (g ω)) τ) := fun τ ↦ by
    have hc : Continuous (fun x : (Fin N → Bool) → ℝ ↦ replicaWeight h x τ) := by
      simp only [replicaWeight_def, replicaPartition_def]
      fun_prop (disch := intro _; exact
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne')
    exact hc.measurable.comp hmf
  have hct_m : ∀ (ε : Bool) (σ : Fin N → Bool),
      Measurable (fun ω : Ω ↦ cavityTiltExp β' h (η ω) ε σ) := fun ε σ ↦ by
    simp only [cavityTiltExp_def]
    exact Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        (hmeas_η j).mul_const _)).add measurable_const))
  refine ⟨?_, ?_, fun j ↦ ?_⟩
  · simp_rw [mskExpect_eq_sum_replicaWeight, spinAvg_def]
    exact Finset.measurable_sum _ fun σ _ ↦ (hrw_m σ).mul
      (measurable_const.mul (((hct_m true σ).const_mul _).add ((hct_m false σ).const_mul _)))
  · simp_rw [mskExpect_eq_sum_replicaWeight, spinAvg_def]
    exact Finset.measurable_sum _ fun σ _ ↦ (hrw_m σ).mul
      (measurable_const.mul ((hct_m true σ).add (hct_m false σ)))
  · simp_rw [mskExpect_eq_sum_replicaWeight, spinAvg_def]
    exact Finset.measurable_sum _ fun σ _ ↦ (hrw_m σ).mul
      (measurable_const.mul (measurable_const.mul ((hct_m true σ).add (hct_m false σ))))

/-- Uniform cavity ratio concentration: uniform over empirical species weights
$\lambda_{t, N} \ge c_{\mathrm{lam}} > 0$ with spectral radius $\le \rho_{\max}$ and shifted cavity
inverse temperatures $\beta' \in [0, \beta]$ with $\beta - \beta' \le \beta / N$, the $(2k)$-th
moment of
$\frac{\langle \mathrm{Av}\, \varepsilon_s \mathcal{E}_s \rangle}{\langle \mathrm{Av}\,
\mathcal{E}_s \rangle} - \tanh\!\bigl(\frac{\beta'}{\sqrt{N}} \sum_j \eta_j^s \langle \sigma_j
\rangle + h\bigr)$
is bounded by $C / N^k$ with $C$ independent of $N$, $\beta'$, and $h$. -/
theorem cor2_tanh_uniform_cavity {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    (hΔ2_ne : ∃ a b, Δ2 a b ≠ 0) {cLam ρMax β γ θ : ℝ}
    (hcLam : 0 < cLam) (hρMax : 0 < ρMax) (hβ0 : 0 ≤ β) (hγ : 0 < γ)
    (hθ_eq : (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax ≤ θ)
    (hθ : θ < 1) (s : Fin m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, cLam ≤ lamN N species t) →
      mskSpectralRadius Δ2 (lamN N species) ≤ ρMax →
      ∀ {β' : ℝ}, 0 ≤ β' → β' ≤ β → β - β' ≤ β / (N : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        Integrable (fun ω ↦
          (mskExpect β' h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h (η ω) ε σ) /
            mskExpect β' h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ) -
            Real.tanh ((β' / Real.sqrt N) *
              (∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))) + h)) ^
            (2 * k)) P ∧
        ∫ ω, (mskExpect β' h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h (η ω) ε σ) /
            mskExpect β' h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ) -
            Real.tanh ((β' / Real.sqrt N) *
              (∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))) + h)) ^
            (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := cavity_exp_centered_diff_moment_le hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax
    hβ0 hγ hθ_eq hθ s (sgn := 1) (by norm_num) hk
  obtain ⟨Cm, hCm_nn, hCm⟩ := cavity_exp_centered_diff_moment_le hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax
    hβ0 hγ hθ_eq hθ s (sgn := -1) (by norm_num) hk
  let C_tot : ℝ := (2 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) * Cp + (2 : ℝ) ^ (2 * k) * Cm)
  refine ⟨C_tot, by positivity,
    fun {N} hN {species} hlb hρ_le {β'} hβ'0 hβ'le hβ_diff {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  obtain ⟨_, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  obtain ⟨hmag_m, _⟩ := probe_gibbs_measurable hmeas_g hmeas_η β' h
  obtain ⟨hnum_m, hden_m, _⟩ := cavityTilt_observables_measurable hmeas_g hmeas_η β' h
  obtain ⟨hp_int, hp_le⟩ := hCp hN hlb hρ_le hβ'0 hβ'le hβ_diff hg hprobe h
  obtain ⟨hm_int, hm_le⟩ := hCm hN hlb hρ_le hβ'0 hβ'le hβ_diff hg hprobe h
  simp only [one_mul, neg_one_mul] at hp_int hp_le hm_int hm_le
  set q := mskFixedPoint Δ2 (lamN N species) β' h
  set vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
  let c₀ : ℝ := Real.exp (β' ^ 2 * vs / 2)
  let gp0 : Ω → ℝ := fun ω ↦ 2 * |mskExpect β' h N (g ω)
      (fun σ ↦ Real.exp (β' *
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) - c₀|
  let gp1 : Ω → ℝ := fun ω ↦ 2 * |mskExpect β' h N (g ω)
      (fun σ ↦ Real.exp (-β' *
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) - c₀|
  let g_pair : Fin 2 → Ω → ℝ := fun i ↦ if i.1 = 0 then gp0 else gp1
  let C_pair : Fin 2 → ℝ := fun i ↦
    if i.1 = 0 then (2 : ℝ) ^ (2 * k) * Cp else (2 : ℝ) ^ (2 * k) * Cm
  have hf_meas : Measurable (fun ω : Ω ↦
      mskExpect β' h N (g ω)
        (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h (η ω) ε σ) /
      mskExpect β' h N (g ω)
        (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ) -
      Real.tanh ((β' / Real.sqrt N) *
        (∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))) + h)) := by
    have htanh_m : Measurable (fun ω : Ω ↦ Real.tanh ((β' / Real.sqrt N) *
        (∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))) + h)) :=
      Real.continuous_tanh.measurable.comp ((measurable_const.mul
        (Finset.measurable_sum _ fun j _ ↦ (hmeas_η j).mul (hmag_m j))).add measurable_const)
    exact (hnum_m.div hden_m).sub htanh_m
  have hpow_abs : ∀ x : ℝ, (2 * |x|) ^ (2 * k) = (2 : ℝ) ^ (2 * k) * x ^ (2 * k) := fun x ↦ by
    rw [mul_pow, pow_mul (|x|), sq_abs, ← pow_mul]
  obtain ⟨hf_int, hf_le⟩ := even_pow_sum_fin_le (by norm_num : 0 < 2) (g_fn := g_pair) hf_meas
    (fun i _ ↦ by
      fin_cases i
      · change 0 ≤ gp0 _; exact mul_nonneg (by norm_num) (abs_nonneg _)
      · change 0 ≤ gp1 _; exact mul_nonneg (by norm_num) (abs_nonneg _))
    (fun ω ↦ by
      have hg0 : g_pair 0 = gp0 := rfl
      have hg1 : g_pair 1 = gp1 := rfl
      rw [Fin.sum_univ_two, hg0, hg1]
      exact (abs_cor2_tanh_pointwise_le β' h (g ω) (η ω) c₀).2)
    (C_fn := C_pair)
    (fun i ↦ by
      fin_cases i
      · change Integrable (fun ω ↦ gp0 ω ^ (2 * k)) P
        dsimp only [gp0]; simp only [hpow_abs]; exact hp_int.const_mul _
      · change Integrable (fun ω ↦ gp1 ω ^ (2 * k)) P
        dsimp only [gp1]; simp only [hpow_abs]; exact hm_int.const_mul _)
    (fun i ↦ by
      fin_cases i
      · change ∫ ω, gp0 ω ^ (2 * k) ∂P ≤ ((2 : ℝ) ^ (2 * k) * Cp) / (N : ℝ) ^ k
        dsimp only [gp0]; simp only [hpow_abs]
        rw [integral_const_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hp_le (by positivity)
      · change ∫ ω, gp1 ω ^ (2 * k) ∂P ≤ ((2 : ℝ) ^ (2 * k) * Cm) / (N : ℝ) ^ k
        dsimp only [gp1]; simp only [hpow_abs]
        rw [integral_const_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hm_le (by positivity))
  refine ⟨hf_int, hf_le.trans_eq ?_⟩
  have hc0 : C_pair 0 = (2 : ℝ) ^ (2 * k) * Cp := rfl
  have hc1 : C_pair 1 = (2 : ℝ) ^ (2 * k) * Cm := rfl
  rw [Fin.sum_univ_two, hc0, hc1]
  dsimp only [C_tot]
  push_cast; ring

/-- Uniform Onsager cavity reaction concentration: uniform over empirical species weights
$\lambda_{t, N} \ge c_{\mathrm{lam}} > 0$ with spectral radius $\le \rho_{\max}$ and shifted cavity
inverse temperatures $\beta' \in [0, \beta]$ with $\beta - \beta' \le \beta / N$, the $(2k)$-th
moment of
$\frac{1}{\sqrt{N}} \sum_j \eta_j^s \frac{\langle \sigma_j \mathrm{Av}\, \mathcal{E}_s \rangle}
{\langle \mathrm{Av}\, \mathcal{E}_s \rangle} - \beta' (\Delta^2 \Lambda_N (\mathbf{1} -
\mathbf{q}))_s \frac{\langle \mathrm{Av}\, \varepsilon_s \mathcal{E}_s \rangle}{\langle
\mathrm{Av}\, \mathcal{E}_s \rangle} - \frac{1}{\sqrt{N}} \sum_j \eta_j^s \langle \sigma_j \rangle$
is bounded by $C / N^k$ with $C$ independent of $N$, $\beta'$, and $h$. -/
theorem cor2_onsager_uniform_cavity {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    (hΔ2_ne : ∃ a b, Δ2 a b ≠ 0) {cLam ρMax β γ θ : ℝ}
    (hcLam : 0 < cLam) (hρMax : 0 < ρMax) (hβ0 : 0 ≤ β) (hγ : 0 < γ)
    (hθ_eq : (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax ≤ θ)
    (hθ : θ < 1) (s : Fin m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, cLam ≤ lamN N species t) →
      mskSpectralRadius Δ2 (lamN N species) ≤ ρMax →
      ∀ {β' : ℝ}, 0 ≤ β' → β' ≤ β → β - β' ≤ β / (N : ℝ) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 (lamN N species) β' h
        let vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
        let A_num := fun ω ↦ mskExpect β' h N (g ω)
          (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h (η ω) ε σ)
        let A_den := fun ω ↦ mskExpect β' h N (g ω)
          (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ)
        Integrable (fun ω ↦
          ((1 / Real.sqrt N) *
            (∑ j : Fin N, η ω j *
              (mskExpect β' h N (g ω)
                (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h (η ω) ε σ)) /
                A_den ω)) -
            (β' * vs) * (A_num ω / A_den ω) -
            (1 / Real.sqrt N) *
              ∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))) ^
            (2 * k)) P ∧
        ∫ ω, ((1 / Real.sqrt N) *
            (∑ j : Fin N, η ω j *
              (mskExpect β' h N (g ω)
                (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h (η ω) ε σ)) /
                A_den ω)) -
            (β' * vs) * (A_num ω / A_den ω) -
            (1 / Real.sqrt N) *
              ∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))) ^
            (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := cavity_exp_centered_diff_moment_le hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax
    hβ0 hγ hθ_eq hθ s (sgn := 1) (by norm_num) hk
  obtain ⟨Cm, hCm_nn, hCm⟩ := cavity_exp_centered_diff_moment_le hΔ2 hΔ2_symm hΔ2_ne hcLam hρMax
    hβ0 hγ hθ_eq hθ s (sgn := -1) (by norm_num) hk
  obtain ⟨Dp, hDp_nn, hDp⟩ := cavity_id_mul_exp_centered_diff_moment_le hΔ2 hΔ2_symm hΔ2_ne hcLam
    hρMax hβ0 hγ hθ_eq hθ s (sgn := 1) (by norm_num) hk
  obtain ⟨Dm, hDm_nn, hDm⟩ := cavity_id_mul_exp_centered_diff_moment_le hΔ2 hΔ2_symm hΔ2_ne hcLam
    hρMax hβ0 hγ hθ_eq hθ s (sgn := -1) (by norm_num) hk
  let Dsum : ℝ := ∑ t : Fin m, Δ2 s t
  have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun t _ ↦ hΔ2 s t
  let bv_max : ℝ := β * Dsum
  let C_tot : ℝ := (4 : ℝ) ^ (2 * k) *
    (Dp + Dm + bv_max ^ (2 * k) * Cp + bv_max ^ (2 * k) * Cm)
  refine ⟨C_tot, by positivity,
    fun {N} hN {species} hlb hρ_le {β'} hβ'0 hβ'le hβ_diff {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  dsimp only
  obtain ⟨_, hmeas_g, _, _⟩ := (isMskDisorder_def Δ2 species P g).mp hg
  obtain ⟨hmeas_η, _, _, _⟩ := (isMskProbe_def Δ2 species s P g η).mp hprobe
  obtain ⟨hmag_m, _⟩ := probe_gibbs_measurable hmeas_g hmeas_η β' h
  obtain ⟨hnum_m, hden_m, hspin_m⟩ := cavityTilt_observables_measurable hmeas_g hmeas_η β' h
  obtain ⟨hp_int, hp_le⟩ := hCp hN hlb hρ_le hβ'0 hβ'le hβ_diff hg hprobe h
  obtain ⟨hm_int, hm_le⟩ := hCm hN hlb hρ_le hβ'0 hβ'le hβ_diff hg hprobe h
  obtain ⟨hdp_int, hdp_le⟩ := hDp hN hlb hρ_le hβ'0 hβ'le hβ_diff hg hprobe h
  obtain ⟨hdm_int, hdm_le⟩ := hDm hN hlb hρ_le hβ'0 hβ'le hβ_diff hg hprobe h
  simp only [one_mul, neg_one_mul] at hp_int hp_le hm_int hm_le hdp_int hdp_le hdm_int hdm_le
  set q := mskFixedPoint Δ2 (lamN N species) β' h
  set vs := (Δ2 * Matrix.diagonal (lamN N species)).mulVec (1 - q) s
  have hlamN_pos : ∀ t, 0 < lamN N species t := fun t ↦ lt_of_lt_of_le hcLam (hlb t)
  have hβ'_lt : β' < β₀ Δ2 (lamN N species) := by
    have hρ_pos := mskSpectralRadius_pos Δ2 hlamN_pos hΔ2_ne
    have hβc_sq := βc_sq_mul_mskSpectralRadius hρ_pos
    have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
    have hβsq : β' ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ'0 hβ'le 2
    have hmul : (2 * γ + 4 * indefiniteIndicator Δ2 * β' ^ 2) *
        mskSpectralRadius Δ2 (lamN N species) ≤ θ :=
      (mul_le_mul_of_nonneg_right (by gcongr) hρ_pos.le).trans
        ((mul_le_mul_of_nonneg_left hρ_le (by positivity)).trans hθ_eq)
    have h4 : 4 * indefiniteIndicator Δ2 * β' ^ 2 < (βc Δ2 (lamN N species)) ^ 2 :=
      lt_of_mul_lt_mul_right (by nlinarith) hρ_pos.le
    rw [β₀_def, lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)]
    by_contra hnot; push Not at hnot
    have hsq2 := pow_le_pow_left₀ (βc_nonneg Δ2 (lamN N species)) hnot 2
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq2; linarith
  have hq_mem := (mskFixedPoint_spec hΔ2 hΔ2_symm hlamN_pos hβ'0 hβ'_lt h).1
  have hvs_nn : 0 ≤ vs := by
    dsimp only [vs]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    exact Finset.sum_nonneg fun t _ ↦
      mul_nonneg (mul_nonneg (hΔ2 s t) (lamN_nonneg N species t)) (sub_nonneg.mpr (hq_mem.2 t))
  have hvs_le : vs ≤ Dsum := by
    dsimp only [vs, Dsum]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.one_apply]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hqt0 : 0 ≤ q t := by simpa using hq_mem.1 t
    have hqt1 : 0 ≤ 1 - q t := sub_nonneg.mpr (by simpa using hq_mem.2 t)
    have hqt_le1 : 1 - q t ≤ 1 := by linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (lamN_le_one N species t) (hΔ2 s t))
      hqt_le1 hqt1 (mul_nonneg (hΔ2 s t) zero_le_one)).trans_eq (by ring)
  have hbv_nn : 0 ≤ β' * vs := mul_nonneg hβ'0 hvs_nn
  have hbv_le : β' * vs ≤ bv_max := mul_le_mul hβ'le hvs_le hvs_nn hβ0
  let c₀ : ℝ := Real.exp (β' ^ 2 * vs / 2)
  let gq0 : Ω → ℝ := fun ω ↦ |mskExpect β' h N (g ω)
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
        Real.exp (β' *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
      (β' * vs) * c₀|
  let gq1 : Ω → ℝ := fun ω ↦ |mskExpect β' h N (g ω)
      (fun σ ↦ ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j) *
        Real.exp (-β' *
          ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) -
      (-β' * vs * c₀)|
  let gq2 : Ω → ℝ := fun ω ↦ bv_max * |mskExpect β' h N (g ω)
      (fun σ ↦ Real.exp (β' *
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) - c₀|
  let gq3 : Ω → ℝ := fun ω ↦ bv_max * |mskExpect β' h N (g ω)
      (fun σ ↦ Real.exp (-β' *
        ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) - c₀|
  let g_quad : Fin 4 → Ω → ℝ := fun i ↦
    match i.1 with | 0 => gq0 | 1 => gq1 | 2 => gq2 | _ => gq3
  have hf_meas : Measurable (fun ω : Ω ↦
      (1 / Real.sqrt N) *
        (∑ j : Fin N, η ω j *
          (mskExpect β' h N (g ω)
            (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β' h (η ω) ε σ)) /
            mskExpect β' h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ))) -
      (β' * vs) *
        (mskExpect β' h N (g ω)
          (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β' h (η ω) ε σ) /
          mskExpect β' h N (g ω)
            (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β' h (η ω) ε σ)) -
      (1 / Real.sqrt N) *
        ∑ j : Fin N, η ω j * mskExpect β' h N (g ω) (fun τ ↦ isingSpin (τ j))) :=
    ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (hmeas_η j).mul ((hspin_m j).div hden_m))).sub
      (measurable_const.mul (hnum_m.div hden_m))).sub
      (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ (hmeas_η j).mul (hmag_m j)))
  have habs_pow : ∀ x : ℝ, |x| ^ (2 * k) = x ^ (2 * k) := fun x ↦ by
    rw [pow_mul (|x|), sq_abs, ← pow_mul]
  have hmul_abs_pow : ∀ (a x : ℝ), (a * |x|) ^ (2 * k) = a ^ (2 * k) * x ^ (2 * k) := fun a x ↦ by
    rw [mul_pow, habs_pow]
  let C_quad : Fin 4 → ℝ := fun i ↦
    match i.1 with
    | 0 => Dp | 1 => Dm | 2 => bv_max ^ (2 * k) * Cp | _ => bv_max ^ (2 * k) * Cm
  obtain ⟨hf_int, hf_le⟩ := even_pow_sum_fin_le (by norm_num : 0 < 4) (g_fn := g_quad) hf_meas
    (fun i _ ↦ by
      fin_cases i
      · change 0 ≤ gq0 _; exact abs_nonneg _
      · change 0 ≤ gq1 _; exact abs_nonneg _
      · change 0 ≤ gq2 _; exact mul_nonneg (mul_nonneg hβ0 hDsum_nn) (abs_nonneg _)
      · change 0 ≤ gq3 _; exact mul_nonneg (mul_nonneg hβ0 hDsum_nn) (abs_nonneg _))
    (fun ω ↦ by
      have hg0 : g_quad 0 = gq0 := rfl
      have hg1 : g_quad 1 = gq1 := rfl
      have hg2 : g_quad 2 = gq2 := rfl
      have hg3 : g_quad 3 = gq3 := rfl
      rw [Fin.sum_univ_four, hg0, hg1, hg2, hg3]
      dsimp only [gq0, gq1, gq2, gq3]
      have hpt := abs_cor2_onsager_pointwise_le β' h (g ω) (η ω) hbv_nn c₀
      dsimp only at hpt
      have hneg_bv : -(β' * vs) * c₀ = -β' * vs * c₀ := by ring
      rw [hneg_bv] at hpt
      have he1 : (β' * vs) * |mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp (β' *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) - c₀| ≤
          bv_max * |mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp (β' *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) - c₀| :=
        mul_le_mul_of_nonneg_right hbv_le (abs_nonneg _)
      have he2 : (β' * vs) * |mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp (-β' *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) - c₀| ≤
          bv_max * |mskExpect β' h N (g ω)
          (fun σ ↦ Real.exp (-β' *
            ((1 / Real.sqrt N) * ∑ j : Fin N, η ω j * centeredSpin β' h (g ω) σ j))) - c₀| :=
        mul_le_mul_of_nonneg_right hbv_le (abs_nonneg _)
      linarith)
    (C_fn := C_quad)
    (fun i ↦ by
      fin_cases i
      · change Integrable (fun ω ↦ gq0 ω ^ (2 * k)) P
        dsimp only [gq0]; simp only [habs_pow]; exact hdp_int
      · change Integrable (fun ω ↦ gq1 ω ^ (2 * k)) P
        dsimp only [gq1]; simp only [habs_pow]; exact hdm_int
      · change Integrable (fun ω ↦ gq2 ω ^ (2 * k)) P
        dsimp only [gq2]; simp only [hmul_abs_pow]; exact hp_int.const_mul _
      · change Integrable (fun ω ↦ gq3 ω ^ (2 * k)) P
        dsimp only [gq3]; simp only [hmul_abs_pow]; exact hm_int.const_mul _)
    (fun i ↦ by
      fin_cases i
      · change ∫ ω, gq0 ω ^ (2 * k) ∂P ≤ Dp / (N : ℝ) ^ k
        dsimp only [gq0]; simp only [habs_pow]; exact hdp_le
      · change ∫ ω, gq1 ω ^ (2 * k) ∂P ≤ Dm / (N : ℝ) ^ k
        dsimp only [gq1]; simp only [habs_pow]; exact hdm_le
      · change ∫ ω, gq2 ω ^ (2 * k) ∂P ≤ (bv_max ^ (2 * k) * Cp) / (N : ℝ) ^ k
        dsimp only [gq2]; simp only [hmul_abs_pow]; rw [integral_const_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hp_le (by positivity)
      · change ∫ ω, gq3 ω ^ (2 * k) ∂P ≤ (bv_max ^ (2 * k) * Cm) / (N : ℝ) ^ k
        dsimp only [gq3]; simp only [hmul_abs_pow]; rw [integral_const_mul, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hm_le (by positivity))
  refine ⟨hf_int, hf_le.trans_eq ?_⟩
  have hc0 : C_quad 0 = Dp := rfl
  have hc1 : C_quad 1 = Dm := rfl
  have hc2 : C_quad 2 = bv_max ^ (2 * k) * Cp := rfl
  have hc3 : C_quad 3 = bv_max ^ (2 * k) * Cm := rfl
  rw [Fin.sum_univ_four, hc0, hc1, hc2, hc3]
  dsimp only [C_tot]
  push_cast; ring

/-- Spin-averaged cavity ratio concentration at fixed species weights: in the high-temperature
regime $0 \le \beta < \beta_0(\Delta^2, \lambda)$, for any species $s$ and integer $k \ge 1$,
there exists an $N$- and $h$-independent constant $C \ge 0$ bounding the $(2k)$-th moment of
$\frac{\langle \mathrm{Av}\, \varepsilon_s \mathcal{E}_s \rangle}{\langle \mathrm{Av}\,
\mathcal{E}_s \rangle} - \tanh(\frac{\beta}{\sqrt{N}} \sum_j \eta_j^s \langle \sigma_j \rangle + h)$
by $C / N^k$. -/
theorem cor2_tanh_concentration {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    (s : Fin m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, lamN N species t = lam t) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        Integrable (fun ω ↦
          (mskExpect β h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β h (η ω) ε σ) /
            mskExpect β h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β h (η ω) ε σ) -
            Real.tanh ((β / Real.sqrt N) *
              (∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h)) ^
            (2 * k)) P ∧
        ∫ ω, (mskExpect β h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β h (η ω) ε σ) /
            mskExpect β h N (g ω)
              (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β h (η ω) ε σ) -
            Real.tanh ((β / Real.sqrt N) *
              (∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) + h)) ^
            (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  have hm_pos : 0 < m := by linarith [(isSpeciesWeights_iff.mp hlam).1]
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨t_min, _, ht_min⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  let cLam : ℝ := lam t_min
  have hcLam : 0 < cLam := ((isSpeciesWeights_iff.mp hlam).2.1 t_min).1
  have hβ0_pos : 0 < β₀ Δ2 lam := lt_of_le_of_lt hβ0 hβ
  have hβc_pos : 0 < βc Δ2 lam := by linarith [β₀_le_half_βc Δ2 lam]
  have hρ_pos : 0 < mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_pos, Real.sqrt_pos] at hβc_pos; exact hβc_pos
  have hΔ2_ne : ∃ a b, Δ2 a b ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : symmScaledMatrix Δ2 lam = 0 := by
      ext a b; simp [symmScaledMatrix_apply, hall a b]
    rw [mskSpectralRadius_def, hzero, norm_zero] at hρ_pos
    exact lt_irrefl 0 hρ_pos
  have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  have hβ_mul : β * Real.sqrt (4 * indefiniteIndicator Δ2) < βc Δ2 lam := by
    rw [β₀_def] at hβ; exact (lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)).mp hβ
  have h4αβ : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hβ_mul (mul_nonneg hβ0 (Real.sqrt_nonneg _)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq; linarith
  let γ : ℝ := ((βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let ρMax : ℝ := mskSpectralRadius Δ2 lam
  let θ : ℝ := (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax
  have hθ_lt : θ < 1 := by
    have h1 := βc_sq_mul_mskSpectralRadius hρ_pos
    have h2 : 2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by dsimp [γ]; linarith
    calc (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * mskSpectralRadius Δ2 lam
        < (βc Δ2 lam) ^ 2 * mskSpectralRadius Δ2 lam := mul_lt_mul_of_pos_right h2 hρ_pos
      _ = 1 := h1
  obtain ⟨C, hC_nn, hC⟩ := cor2_tanh_uniform_cavity hΔ2 hΔ2_symm hΔ2_ne hcLam hρ_pos hβ0 hγ le_rfl
    hθ_lt s hk
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  have hlam_fun : lamN N species = lam := funext hlam_eq
  have hlb : ∀ t, cLam ≤ lamN N species t := fun t ↦ by
    rw [hlam_eq t]; exact ht_min t (Finset.mem_univ t)
  have hρ_le : mskSpectralRadius Δ2 (lamN N species) ≤ ρMax := by rw [hlam_fun]
  have h0_diff : β - β ≤ β / (N : ℝ) := by rw [sub_self]; positivity
  exact hC hN hlb hρ_le hβ0 le_rfl h0_diff hg hprobe h

/-- Onsager cavity reaction concentration at fixed species weights: in the high-temperature regime
$0 \le \beta < \beta_0(\Delta^2, \lambda)$, for any species $s$ and integer $k \ge 1$, there exists
an $N$- and $h$-independent constant $C \ge 0$ bounding the $(2k)$-th moment of
$\frac{1}{\sqrt{N}} \sum_j \eta_j^s \frac{\langle \sigma_j \mathrm{Av}\, \mathcal{E}_s \rangle}
{\langle \mathrm{Av}\, \mathcal{E}_s \rangle} - \beta (\Delta^2 \Lambda (\mathbf{1} -
\mathbf{q}))_s \frac{\langle \mathrm{Av}\, \varepsilon_s \mathcal{E}_s \rangle}{\langle
\mathrm{Av}\, \mathcal{E}_s \rangle} - \frac{1}{\sqrt{N}} \sum_j \eta_j^s \langle \sigma_j \rangle$
by $C / N^k$. -/
theorem cor2_onsager_concentration {m : ℕ}
    {Δ2 : Matrix (Fin m) (Fin m) ℝ} (hΔ2 : ∀ a b, 0 ≤ Δ2 a b) (hΔ2_symm : Δ2.IsSymm)
    {lam : Fin m → ℝ} (hlam : IsSpeciesWeights lam)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < β₀ Δ2 lam)
    (s : Fin m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 0 < N → ∀ {species : Fin N → Fin m},
      (∀ t, lamN N species t = lam t) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {g : Ω → Fin N → Fin N → ℝ} {η : Ω → Fin N → ℝ},
        IsMskDisorder Δ2 species P g →
        IsMskProbe Δ2 species s P g η →
        ∀ (h : ℝ),
        let q := mskFixedPoint Δ2 lam β h
        let vs := (Δ2 * Matrix.diagonal lam).mulVec (1 - q) s
        let A_num := fun ω ↦ mskExpect β h N (g ω)
          (fun σ ↦ spinAvg fun ε ↦ isingSpin ε * cavityTiltExp β h (η ω) ε σ)
        let A_den := fun ω ↦ mskExpect β h N (g ω)
          (fun σ ↦ spinAvg fun ε ↦ cavityTiltExp β h (η ω) ε σ)
        Integrable (fun ω ↦
          ((1 / Real.sqrt N) *
            (∑ j : Fin N, η ω j *
              (mskExpect β h N (g ω)
                (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β h (η ω) ε σ)) /
                A_den ω)) -
            (β * vs) * (A_num ω / A_den ω) -
            (1 / Real.sqrt N) *
              ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) ^
            (2 * k)) P ∧
        ∫ ω, ((1 / Real.sqrt N) *
            (∑ j : Fin N, η ω j *
              (mskExpect β h N (g ω)
                (fun σ ↦ isingSpin (σ j) * spinAvg (fun ε ↦ cavityTiltExp β h (η ω) ε σ)) /
                A_den ω)) -
            (β * vs) * (A_num ω / A_den ω) -
            (1 / Real.sqrt N) *
              ∑ j : Fin N, η ω j * mskExpect β h N (g ω) (fun τ ↦ isingSpin (τ j))) ^
            (2 * k) ∂P ≤ C / (N : ℝ) ^ k := by
  have hm_pos : 0 < m := by linarith [(isSpeciesWeights_iff.mp hlam).1]
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  obtain ⟨t_min, _, ht_min⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  let cLam : ℝ := lam t_min
  have hcLam : 0 < cLam := ((isSpeciesWeights_iff.mp hlam).2.1 t_min).1
  have hβ0_pos : 0 < β₀ Δ2 lam := lt_of_le_of_lt hβ0 hβ
  have hβc_pos : 0 < βc Δ2 lam := by linarith [β₀_le_half_βc Δ2 lam]
  have hρ_pos : 0 < mskSpectralRadius Δ2 lam := by
    rw [βc_def, inv_pos, Real.sqrt_pos] at hβc_pos; exact hβc_pos
  have hΔ2_ne : ∃ a b, Δ2 a b ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : symmScaledMatrix Δ2 lam = 0 := by
      ext a b; simp [symmScaledMatrix_apply, hall a b]
    rw [mskSpectralRadius_def, hzero, norm_zero] at hρ_pos
    exact lt_irrefl 0 hρ_pos
  have hα_pos : 0 < 4 * indefiniteIndicator Δ2 := by linarith [one_le_indefiniteIndicator Δ2]
  have hβ_mul : β * Real.sqrt (4 * indefiniteIndicator Δ2) < βc Δ2 lam := by
    rw [β₀_def] at hβ; exact (lt_div_iff₀ (Real.sqrt_pos.mpr hα_pos)).mp hβ
  have h4αβ : 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hβ_mul (mul_nonneg hβ0 (Real.sqrt_nonneg _)) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt hα_pos.le] at hsq; linarith
  let γ : ℝ := ((βc Δ2 lam) ^ 2 - 4 * indefiniteIndicator Δ2 * β ^ 2) / 4
  have hγ : 0 < γ := by dsimp [γ]; linarith
  let ρMax : ℝ := mskSpectralRadius Δ2 lam
  let θ : ℝ := (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * ρMax
  have hθ_lt : θ < 1 := by
    have h1 := βc_sq_mul_mskSpectralRadius hρ_pos
    have h2 : 2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2 < (βc Δ2 lam) ^ 2 := by dsimp [γ]; linarith
    calc (2 * γ + 4 * indefiniteIndicator Δ2 * β ^ 2) * mskSpectralRadius Δ2 lam
        < (βc Δ2 lam) ^ 2 * mskSpectralRadius Δ2 lam := mul_lt_mul_of_pos_right h2 hρ_pos
      _ = 1 := h1
  obtain ⟨C, hC_nn, hC⟩ := cor2_onsager_uniform_cavity hΔ2 hΔ2_symm hΔ2_ne hcLam hρ_pos hβ0 hγ
    le_rfl hθ_lt s hk
  refine ⟨C, hC_nn, fun {N} hN {species} hlam_eq {Ω} _ {P} {g} {η} hg hprobe h ↦ ?_⟩
  have hlam_fun : lamN N species = lam := funext hlam_eq
  have hlb : ∀ t, cLam ≤ lamN N species t := fun t ↦ by
    rw [hlam_eq t]; exact ht_min t (Finset.mem_univ t)
  have hρ_le : mskSpectralRadius Δ2 (lamN N species) ≤ ρMax := by rw [hlam_fun]
  have h0_diff : β - β ≤ β / (N : ℝ) := by rw [sub_self]; positivity
  simpa only [hlam_fun] using hC hN hlb hρ_le hβ0 le_rfl h0_diff hg hprobe h

end MainCorollaries

end Papers.arxiv_2308_09099
