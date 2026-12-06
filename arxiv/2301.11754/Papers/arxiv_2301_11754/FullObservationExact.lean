module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borzoo Rassouli, Deniz Gündüz,
   "Information-Theoretic Privacy-Preserving Schemes Based On Perfect Privacy", arXiv:2301.11754
   (v1), https://arxiv.org/abs/2301.11754. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11754.FullObservationBounds

/-!
# Exact Optimality for Binary Private Data and $(3, 2)$ Systems

Three-probability binary-entropy triangle inequality (`Lemma 3`, and `Appendix C`) and closed-form
optimality of `Algorithm 1` for binary private data and $(3, 2)$ systems (`Theorem 3`,
`Eqs. (20)-(21)`, `main.tex:858-868`) for `arXiv:2301.11754v1`.

## Main declarations

- `Papers.arxiv_2301_11754.binEntropy2_le_add_of_sum_three`: triangle inequality
  $H_b(p_i) \le H_b(p_j) + H_b(p_k)$ for ternary probability vectors (`Lemma 3`, `Appendix C`).
- `Papers.arxiv_2301_11754.fullTradeoff_zero_eq_of_card_two`,
  `Papers.arxiv_2301_11754.alg1_optimal_of_card_two`: closed-form formula for $G_0(X, Y)$ and
  optimality of `Algorithm 1` when $|\mathcal{X}| = 2$ (`Theorem 3`, `Eq. (20)`).
- `Papers.arxiv_2301_11754.fullTradeoff_zero_eq_of_card_three_two`,
  `Papers.arxiv_2301_11754.alg1_optimal_of_card_three_two`: simplex-tableau closed-form formula
  for $G_0(X, Y)$ and optimality of `Algorithm 1` when $(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)$
  (`Theorem 3`, `Eq. (21)`).

## Source correspondence

- Section III (`Lemma 3`, `Eq. (19)`) and `Appendix C`:
  `binEntropy2_le_add_of_sum_three`.
- Section III (`Theorem 3`, `Eqs. (20)-(21)`, `main.tex:858-868`):
  `fullTradeoff_zero_eq_of_card_two`, `alg1_optimal_of_card_two`,
  `exists_ordered_triple_of_card_three_two`, `fullTradeoff_zero_eq_of_card_three_two`,
  `alg1_optimal_of_card_three_two`.

## Formalization Notes

- In the $(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)$ case of `Theorem 3` (`Eq. (21)`,
  `main.tex:863-868`), `exists_ordered_triple_of_card_three_two`,
  `fullTradeoff_zero_eq_of_card_three_two`, and `alg1_optimal_of_card_three_two` state the paper's
  implicit full-support convention `hx : ∀ x : X, jointFst pXY x ≠ 0` explicitly so that the
  conditional distributions $p_{Y \mid X}(\cdot \mid x)$ are well-defined on all three symbols
  $x \in \mathcal{X}$. The binary case (`fullTradeoff_zero_eq_of_card_two` and
  `alg1_optimal_of_card_two`) holds unconditionally without `hx`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2301_11754

variable {X Y U V : Type*}

private lemma entropy2_card_two [Fintype X] (q : PMF X) {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    (hX : Fintype.card X = 2) : entropy2 q = binEntropy2 (pmfReal q x₀) := by
  classical
  have huniv : (Finset.univ : Finset X) = {x₀, x₁} :=
    (Finset.eq_univ_of_card {x₀, x₁} (by rw [Finset.card_pair hne, hX])).symm
  have hsum : pmfReal q x₀ + pmfReal q x₁ = 1 := by
    rw [← Finset.sum_pair hne, ← huniv, sum_pmfReal_eq_one]
  rw [entropy2_def, huniv, Finset.sum_pair hne, binEntropy2_eq_negMulLog,
    show pmfReal q x₁ = 1 - pmfReal q x₀ by linarith]

private lemma card_two_exists_other [Fintype X] (hX : Fintype.card X = 2) (x₀ : X) :
    ∃ x₁ : X, x₀ ≠ x₁ ∧ ∀ x : X, x = x₀ ∨ x = x₁ := by
  classical
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : X, x₀ ≠ x₁ := by
    by_contra h; push Not at h
    exact absurd (Fintype.card_le_one_iff.2 fun a b ↦ (h a).symm.trans (h b)) (by omega)
  have huniv : (Finset.univ : Finset X) = {x₀, x₁} :=
    (Finset.eq_univ_of_card {x₀, x₁} (by rw [Finset.card_pair hx₁, hX])).symm
  refine ⟨x₁, hx₁, fun x ↦ ?_⟩
  have hm : x ∈ ({x₀, x₁} : Finset X) := huniv ▸ Finset.mem_univ x
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hm

private lemma sum_eq_add_of_two [Fintype X] {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    (hmem : ∀ x : X, x = x₀ ∨ x = x₁) (f : X → ℝ) :
    ∑ x : X, f x = f x₀ + f x₁ := by
  classical
  have huniv : (Finset.univ : Finset X) = {x₀, x₁} := by
    ext x; simp [hmem x]
  rw [huniv, Finset.sum_pair hne]

private lemma inf'_eq_min_of_two [Fintype X] [Nonempty X] {x₀ x₁ : X}
    (hmem : ∀ x : X, x = x₀ ∨ x = x₁) (f : X → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f x₀) (f x₁) := by
  refine le_antisymm (le_min (Finset.inf'_le f (Finset.mem_univ _))
    (Finset.inf'_le f (Finset.mem_univ _))) ?_
  refine Finset.le_inf' Finset.univ_nonempty f fun x _ ↦ ?_
  rcases hmem x with rfl | rfl
  · exact min_le_left _ _
  · exact min_le_right _ _

/-! ### Three-Probability Binary-Entropy Triangle Inequality (`Lemma 3`, `Appendix C`) -/

section Lemma3Triangle

/-- Triangle inequality for binary entropy on ternary probability vectors: if $p_0, p_1, p_2 \ge 0$
and $p_0 + p_1 + p_2 = 1$, then $H_b(p_i) \le H_b(p_j) + H_b(p_k)$ for all $i, j, k \in
\mathrm{Fin}\, 3$ with $j \ne k$. -/
theorem binEntropy2_le_add_of_sum_three {p : Fin 3 → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (i j k : Fin 3) (hjk : j ≠ k) :
    binEntropy2 (p i) ≤ binEntropy2 (p j) + binEntropy2 (p k) := by
  have hp1_le : ∀ m : Fin 3, p m ≤ 1 := fun m ↦ by
    have hle := Finset.single_le_sum (f := p) (fun r _ ↦ hp0 r) (Finset.mem_univ m)
    linarith
  by_cases hij : i = j
  · subst hij
    linarith [binEntropy2_nonneg (hp0 k) (hp1_le k)]
  · by_cases hik : i = k
    · subst hik
      linarith [binEntropy2_nonneg (hp0 j) (hp1_le j)]
    · have hsum3 : p i + (p j + p k) = 1 := by
        rw [Fin.sum_univ_three] at hp1
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
      rw [show p i = 1 - (p j + p k) by linarith, binEntropy2_one_sub]
      exact binEntropy2_add_le (hp0 j) (hp0 k) (by linarith [hp0 i])

end Lemma3Triangle

/-! ### Exact Closed-Form Optimality for Binary $X$ and $(3, 2)$ Systems (`Theorem 3`) -/

section Theorem3Exact

/-- Exact closed-form evaluation of $G_0(X, Y)$ when $X$ is binary ($|\mathcal{X}| = 2$):
$$G_0(X, Y) = H(Y) - \left(1 - \sum_{y \in \mathcal{Y}} \min_{x \in \mathcal{X}}
p(y \mid x)\right) H(X).$$ -/
theorem fullTradeoff_zero_eq_of_card_two [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (hX : Fintype.card X = 2) (pXY : PMF (X × Y)) :
    fullTradeoff pXY 0 = entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
        entropy2 (jointFst pXY) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x₁, hx₀₁, hx_mem⟩ := card_two_exists_other hX x₀
  have hp1 : pmfReal (jointFst pXY) x₁ = 1 - pmfReal (jointFst pXY) x₀ := by
    have hsum := sum_pmfReal_eq_one (jointFst pXY)
    rw [sum_eq_add_of_two hx₀₁ hx_mem] at hsum
    linarith
  have hHX : entropy2 (jointFst pXY) = binEntropy2 (pmfReal (jointFst pXY) x₀) :=
    entropy2_card_two (jointFst pXY) hx₀₁ hX
  have hmin_eq :
      binEntropy2 (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ pmfReal (jointFst pXY) x) =
        entropy2 (jointFst pXY) := by
    rw [inf'_eq_min_of_two hx_mem, hHX, hp1]
    rcases le_total (pmfReal (jointFst pXY) x₀) (1 - pmfReal (jointFst pXY) x₀) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, binEntropy2_one_sub]
  have hup : fullTradeoff pXY 0 ≤ entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
        entropy2 (jointFst pXY) := by
    have hle := fullTradeoff_zero_le pXY
    rwa [hmin_eq] at hle
  have hrhs_nn : 0 ≤ entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
        entropy2 (jointFst pXY) :=
    (fullTradeoff_nonneg pXY 0).trans hup
  have hlow : entropy2 (jointSnd pXY) -
      (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
        entropy2 (jointFst pXY) ≤ fullTradeoff pXY 0 := by
    have hge := fullTradeoff_zero_ge pXY
    rcases Nat.lt_trichotomy (Fintype.card Y) 1 with hY0 | hY1 | hY2
    · exact absurd (Fintype.card_pos (α := Y)) (by omega)
    · obtain ⟨y₀⟩ := ‹Nonempty Y›
      have hunivY : (Finset.univ : Finset Y) = {y₀} :=
        (Finset.eq_univ_of_card {y₀} (by simp [hY1])).symm
      have hHY0 : entropy2 (jointSnd pXY) = 0 := by
        rw [entropy2_def, hunivY, Finset.sum_singleton]
        have hpY0 : pmfReal (jointSnd pXY) y₀ = 1 := by
          rw [← Finset.sum_singleton (f := pmfReal (jointSnd pXY)) y₀, ← hunivY,
            sum_pmfReal_eq_one]
        simp [hpY0]
      have hlog1 : log2 (Fintype.card Y : ℝ) = 0 := by simp [hY1]
      rw [hHY0, hlog1, min_eq_right (entropy2_nonneg _), mul_zero, sub_zero, posPart_def,
        max_eq_right le_rfl] at hge
      have hcoef_nn : 0 ≤ 1 - ∑ y : Y,
          Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x := by
        by_cases hx0 : jointFst pXY x₀ = 0
        · have hinf0 : (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y₀ x) =
              0 := le_antisymm ((Finset.inf'_le _ (Finset.mem_univ x₀)).trans_eq (by
            simp [condProbYX_apply, (pmfReal_eq_zero_iff _ _).2 hx0]))
            (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ condProbYX_nonneg pXY y₀ x)
          rw [hunivY, Finset.sum_singleton, hinf0, sub_zero]
          exact zero_le_one
        · have hinf_le : (Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y₀ x) ≤
              condProbYX pXY y₀ x₀ := Finset.inf'_le _ (Finset.mem_univ x₀)
          have hprob_le : condProbYX pXY y₀ x₀ ≤ 1 := by
            rw [condProbYX_apply]
            refine div_le_one_of_le₀ ?_ (pmfReal_nonneg _ _)
            rw [pmfReal_jointFst, hunivY, Finset.sum_singleton]
          rw [hunivY, Finset.sum_singleton]
          linarith
      have hsub_le : entropy2 (jointSnd pXY) -
          (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
            entropy2 (jointFst pXY) ≤ 0 := by
        rw [hHY0]
        nlinarith [entropy2_nonneg (jointFst pXY)]
      exact hsub_le.trans hge
    · have hHX_le1 : entropy2 (jointFst pXY) ≤ 1 := by
        have h := entropy2_le_log2_card (jointFst pXY)
        simpa [hX] using h
      have h1_le_log : 1 ≤ log2 (Fintype.card Y : ℝ) := by
        rw [← log2_two]
        exact log2_le_log2 (by norm_num) (by exact_mod_cast hY2)
      rw [min_eq_left (hHX_le1.trans h1_le_log), posPart_def, max_eq_right hrhs_nn] at hge
      exact hge
  exact le_antisymm hup hlow

/-- Optimality of the water-filling mechanism `alg1Channel` for zero-leakage full-observation
privacy when $X$ is binary ($|\mathcal{X}| = 2$). -/
theorem alg1_optimal_of_card_two [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (hX : Fintype.card X = 2) (pXY : PMF (X × Y)) :
    mutualInfo2 (fullYU pXY (alg1Channel (condKernelYX pXY))) = fullTradeoff pXY 0 := by
  by_cases hx : ∀ x : X, jointFst pXY x ≠ 0
  · let pYX := condKernelYX pXY
    have hcomm : ∀ y : Y, commonMinYX pYX y =
        Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x := fun y ↦ by
      rw [commonMinYX_def]
      congr 1; ext x
      exact pmfReal_condKernelYX_of_ne pXY (hx x) y
    have hge := mutualInfo2_fullYU_alg1Channel_ge pYX (jointFst pXY)
    have hle := le_fullTradeoff (mutualInfo2_fullXU_alg1Channel pYX (jointFst pXY)).le
    rw [channelJoint_condKernelYX] at hge hle
    simp_rw [hcomm] at hge
    rw [fullTradeoff_zero_eq_of_card_two hX pXY] at hle ⊢
    have hrhs_nn : 0 ≤ entropy2 (jointSnd pXY) -
        (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
          entropy2 (jointFst pXY) :=
      (fullTradeoff_nonneg pXY 0).trans (by rw [fullTradeoff_zero_eq_of_card_two hX pXY])
    have hmin_le : min (entropy2 (jointFst pXY)) (log2 (Fintype.card Y : ℝ)) ≤
        entropy2 (jointFst pXY) := min_le_left _ _
    have hcoef_nn : 0 ≤ 1 - ∑ y : Y,
        Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x := by
      obtain ⟨x₀⟩ := ‹Nonempty X›
      have hsum_cond : ∑ y : Y, condProbYX pXY y x₀ = 1 := by
        simp_rw [condProbYX_apply, ← Finset.sum_div, ← pmfReal_jointFst]
        exact div_self ((pmfReal_pos_iff _ _).2 (hx x₀)).ne'
      have hsum_le : (∑ y : Y,
          Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) ≤ 1 := by
        rw [← hsum_cond]
        exact Finset.sum_le_sum fun y _ ↦ Finset.inf'_le _ (Finset.mem_univ x₀)
      linarith
    have hpos_le : entropy2 (jointSnd pXY) -
        (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
          entropy2 (jointFst pXY) ≤
        posPart (entropy2 (jointSnd pXY) -
          (1 - ∑ y : Y, Finset.univ.inf' Finset.univ_nonempty fun x : X ↦ condProbYX pXY y x) *
            min (entropy2 (jointFst pXY)) (log2 (Fintype.card Y : ℝ))) := by
      rw [posPart_def]
      refine le_max_of_le_right ?_
      nlinarith
    exact le_antisymm hle (hpos_le.trans hge)
  · push Not at hx
    obtain ⟨x₀, hx₀⟩ := hx
    obtain ⟨x₁, hx₀₁, _⟩ := card_two_exists_other hX x₀
    have hHX0 : entropy2 (jointFst pXY) = 0 := by
      rw [entropy2_card_two (jointFst pXY) hx₀₁ hX, (pmfReal_eq_zero_iff _ _).2 hx₀,
        binEntropy2_zero]
    have hlog_nn : 0 ≤ log2 (Fintype.card Y : ℝ) := by
      rw [← log2_one]
      exact log2_le_log2 zero_lt_one (by exact_mod_cast Fintype.card_pos (α := Y))
    have hge := mutualInfo2_fullYU_alg1Channel_ge (condKernelYX pXY) (jointFst pXY)
    rw [channelJoint_condKernelYX, hHX0, min_eq_left hlog_nn, mul_zero, sub_zero,
      posPart_of_nonneg (entropy2_nonneg _)] at hge
    have hle := le_fullTradeoff
      (mutualInfo2_fullXU_alg1Channel (condKernelYX pXY) (jointFst pXY)).le
    rw [channelJoint_condKernelYX] at hle
    exact le_antisymm hle ((fullTradeoff_le_entropy pXY 0).trans hge)

/-- Existence of a pairwise distinct labeling $x_1, x_2, x_3 \in \mathcal{X}$ with
$x_1 \in \arg\min_x p(y_1 \mid x)$ and $x_2 \in \arg\min_x p(y_2 \mid x)$ when
$(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)$ and $p_X$ has full support. -/
theorem exists_ordered_triple_of_card_three_two [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 3) (hY : Fintype.card Y = 2) (pXY : PMF (X × Y))
    (hx : ∀ x : X, jointFst pXY x ≠ 0) :
    ∃ x₁ x₂ x₃ : X, ∃ y₁ y₂ : Y,
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ y₁ ≠ y₂ ∧
      (∀ x : X, condProbYX pXY y₁ x₁ ≤ condProbYX pXY y₁ x) ∧
      (∀ x : X, condProbYX pXY y₂ x₂ ≤ condProbYX pXY y₂ x) := by
  classical
  have hX_ne : (Finset.univ : Finset X).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by omega))
  have hY_ne : (Finset.univ : Finset Y).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by omega))
  obtain ⟨y₁⟩ := hY_ne
  obtain ⟨y₂, hy₁₂, hy_mem⟩ := card_two_exists_other hY y₁
  obtain ⟨x₁, _, hx₁⟩ := Finset.exists_mem_eq_inf' hX_ne fun x : X ↦ condProbYX pXY y₁ x
  have hmin1 : ∀ x : X, condProbYX pXY y₁ x₁ ≤ condProbYX pXY y₁ x := fun x ↦ by
    rw [← hx₁]; exact Finset.inf'_le _ (Finset.mem_univ x)
  have hsumY : ∀ x : X, condProbYX pXY y₁ x + condProbYX pXY y₂ x = 1 := fun x ↦ by
    rw [← sum_eq_add_of_two hy₁₂ hy_mem (fun y ↦ condProbYX pXY y x)]
    simp_rw [condProbYX_apply, ← Finset.sum_div, ← pmfReal_jointFst]
    exact div_self ((pmfReal_pos_iff _ _).2 (hx x)).ne'
  obtain ⟨x₂, hx₁₂, hx₂_min⟩ : ∃ x₂ : X, x₁ ≠ x₂ ∧
      ∀ x : X, condProbYX pXY y₂ x₂ ≤ condProbYX pXY y₂ x := by
    by_cases hconst : ∀ x : X, condProbYX pXY y₁ x = condProbYX pXY y₁ x₁
    · obtain ⟨x₂, hx₁₂⟩ : ∃ x₂ : X, x₁ ≠ x₂ := by
        by_contra h; push Not at h
        exact absurd (Fintype.card_le_one_iff.2 fun a b ↦ (h a).symm.trans (h b)) (by omega)
      refine ⟨x₂, hx₁₂, fun x ↦ ?_⟩
      have h1 := hsumY x₂
      have h2 := hsumY x
      rw [hconst x₂] at h1
      rw [hconst x] at h2
      linarith
    · push Not at hconst
      obtain ⟨x₂, hx₂_ne⟩ := hconst
      have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hx₂_ne (h ▸ rfl)
      have hcard_sdiff : (Finset.univ \ ({x₁, x₂} : Finset X)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hX,
          Finset.card_pair hx₁₂]
      obtain ⟨x₃, hx₃_mem⟩ := Finset.card_eq_one.1 hcard_sdiff
      have hx₃_not : x₃ ∉ ({x₁, x₂} : Finset X) := by
        have hmem : x₃ ∈ Finset.univ \ ({x₁, x₂} : Finset X) :=
          hx₃_mem ▸ Finset.mem_singleton_self x₃
        exact (Finset.mem_sdiff.1 hmem).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₃_not
      have hunivX : (Finset.univ : Finset X) = {x₁, x₂, x₃} := by
        refine (Finset.eq_univ_of_card {x₁, x₂, x₃} ?_).symm
        rw [Finset.card_insert_of_notMem (by simp [hx₁₂, Ne.symm hx₃_not.1]),
          Finset.card_pair (Ne.symm hx₃_not.2), hX]
      rcases le_total (condProbYX pXY y₁ x₂) (condProbYX pXY y₁ x₃) with h23 | h23
      · refine ⟨x₃, Ne.symm hx₃_not.1, fun x ↦ ?_⟩
        have hmem : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        have h1 := hsumY x₃
        have h2 := hsumY x
        rcases (by simpa using hmem : x = x₁ ∨ x = x₂ ∨ x = x₃) with h | h | h <;>
          rw [h] at h2 ⊢ <;> linarith [hmin1 x₃]
      · refine ⟨x₂, hx₁₂, fun x ↦ ?_⟩
        have hmem : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        have h1 := hsumY x₂
        have h2 := hsumY x
        rcases (by simpa using hmem : x = x₁ ∨ x = x₂ ∨ x = x₃) with h | h | h <;>
          rw [h] at h2 ⊢ <;> linarith [hmin1 x₂]
  have hcard_sdiff : (Finset.univ \ ({x₁, x₂} : Finset X)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hX,
      Finset.card_pair hx₁₂]
  obtain ⟨x₃, hx₃_mem⟩ := Finset.card_eq_one.1 hcard_sdiff
  have hx₃_not : x₃ ∉ ({x₁, x₂} : Finset X) := by
    have hmem : x₃ ∈ Finset.univ \ ({x₁, x₂} : Finset X) :=
      hx₃_mem ▸ Finset.mem_singleton_self x₃
    exact (Finset.mem_sdiff.1 hmem).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₃_not
  exact ⟨x₁, x₂, x₃, y₁, y₂, hx₁₂, Ne.symm hx₃_not.1, Ne.symm hx₃_not.2, hy₁₂, hmin1, hx₂_min⟩

private def mkThreeTwoFun {X Y : Type*} (x₁ x₂ : X)
    (a b c : Y) [DecidableEq X] : X → Y :=
  fun x ↦ if x = x₁ then a else if x = x₂ then b else c

private lemma entropy2_jointSnd_mkThreeTwoFun [Fintype X] [Fintype Y] [DecidableEq X]
    (hX : Fintype.card X = 3) (hY : Fintype.card Y = 2) (pXY : PMF (X × Y))
    {x₁ x₂ x₃ : X} {y₁ y₂ : Y} (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy12 : y₁ ≠ y₂) :
    let p₁ := pmfReal (jointFst pXY) x₁
    let p₂ := pmfReal (jointFst pXY) x₂
    let p₃ := pmfReal (jointFst pXY) x₃
    let F := fun a b c ↦ entropy2 (jointSnd (fullVertexPMF pXY (mkThreeTwoFun x₁ x₂ a b c)))
    F y₁ y₁ y₁ = 0 ∧ F y₁ y₁ y₂ = binEntropy2 p₃ ∧ F y₁ y₂ y₁ = binEntropy2 p₂ ∧
      F y₁ y₂ y₂ = binEntropy2 p₁ ∧ F y₂ y₁ y₁ = binEntropy2 p₁ ∧ F y₂ y₁ y₂ = binEntropy2 p₂ ∧
      F y₂ y₂ y₁ = binEntropy2 p₃ ∧ F y₂ y₂ y₂ = 0 := by
  classical
  intro p₁ p₂ p₃ F
  have hunivX : (Finset.univ : Finset X) = {x₁, x₂, x₃} := by
    refine (Finset.eq_univ_of_card {x₁, x₂, x₃} ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23, hX]
  have hsumP : p₁ + p₂ + p₃ = 1 := by
    have hs := sum_pmfReal_eq_one (jointFst pXY)
    rw [hunivX, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_pair hx23] at hs
    linarith
  have hsnd_eval : ∀ a b c : Y,
      pmfReal (jointSnd (fullVertexPMF pXY (mkThreeTwoFun x₁ x₂ a b c))) y₁ =
        (if a = y₁ then p₁ else 0) + (if b = y₁ then p₂ else 0) +
          (if c = y₁ then p₃ else 0) := fun a b c ↦ by
    rw [pmfReal_jointSnd, hunivX, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_pair hx23]
    have hx_term : ∀ x : X,
        pmfReal (fullVertexPMF pXY (mkThreeTwoFun x₁ x₂ a b c)) (x, y₁) =
          if mkThreeTwoFun x₁ x₂ a b c x = y₁ then pmfReal (jointFst pXY) x else 0 :=
      fun x ↦ by
        by_cases hfx : mkThreeTwoFun x₁ x₂ a b c x = y₁
        · rw [ite_eq_left hfx, ← hfx, pmfReal_fullVertexPMF_self]
        · rw [ite_eq_right hfx, pmfReal_fullVertexPMF_ne _ _ (Ne.symm hfx)]
    simp_rw [hx_term, mkThreeTwoFun]
    simp [hx12.symm, hx13.symm, hx23.symm, p₁, p₂, p₃]
    ring
  have hF_eq : ∀ a b c : Y, F a b c = binEntropy2
      ((if a = y₁ then p₁ else 0) + (if b = y₁ then p₂ else 0) +
        (if c = y₁ then p₃ else 0)) := fun a b c ↦ by
    dsimp only [F]
    rw [entropy2_card_two _ hy12 hY, hsnd_eval a b c]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF_eq]; simp [hsumP]
  · rw [hF_eq]; simp [hy12.symm, show p₁ + p₂ = 1 - p₃ by linarith, binEntropy2_one_sub]
  · rw [hF_eq]; simp [hy12.symm, show p₁ + p₃ = 1 - p₂ by linarith, binEntropy2_one_sub]
  · rw [hF_eq]; simp [hy12.symm]
  · rw [hF_eq]; simp [hy12.symm, show p₂ + p₃ = 1 - p₁ by linarith, binEntropy2_one_sub]
  · rw [hF_eq]; simp [hy12.symm]
  · rw [hF_eq]; simp [hy12.symm]
  · rw [hF_eq]; simp [hy12.symm]

/-- Exact closed-form evaluation of $G_0(X, Y)$ when $(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)$:
$$G_0(X, Y) = H(Y) - (p(y_1 \mid x_3) - p(y_1 \mid x_1)) H_b(p_1) -
(p(y_2 \mid x_3) - p(y_2 \mid x_2)) H_b(p_2).$$ -/
theorem fullTradeoff_zero_eq_of_card_three_two [Fintype X] [Fintype Y]
    (hX : Fintype.card X = 3) (hY : Fintype.card Y = 2) (pXY : PMF (X × Y))
    (hx : ∀ x : X, jointFst pXY x ≠ 0)
    {x₁ x₂ x₃ : X} {y₁ y₂ : Y} (hx12 : x₁ ≠ x₂) (hx13 : x₁ ≠ x₃) (hx23 : x₂ ≠ x₃)
    (hy12 : y₁ ≠ y₂)
    (hmin1 : ∀ x : X, condProbYX pXY y₁ x₁ ≤ condProbYX pXY y₁ x)
    (hmin2 : ∀ x : X, condProbYX pXY y₂ x₂ ≤ condProbYX pXY y₂ x) :
    fullTradeoff pXY 0 = entropy2 (jointSnd pXY) -
      (condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁) *
        binEntropy2 (pmfReal (jointFst pXY) x₁) -
      (condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂) *
        binEntropy2 (pmfReal (jointFst pXY) x₂) := by
  classical
  obtain ⟨w, hw0, hw1, hmix, hval, hopt⟩ := fullTradeoff_zero_vertex_lp pXY hx
  set S : Finset (X → Y) :=
    Finset.univ.filter fun f : X → Y ↦ ∀ x, jointFst pXY x ≠ 0 → pXY (x, f x) ≠ 0
  have hS_univ : ∀ f : X → Y, (∀ x, jointFst pXY x ≠ 0 → pXY (x, f x) ≠ 0) → f ∈ S :=
    fun f hf ↦ Finset.mem_filter.2 ⟨Finset.mem_univ f, hf⟩
  have hunivX : (Finset.univ : Finset X) = {x₁, x₂, x₃} := by
    refine (Finset.eq_univ_of_card {x₁, x₂, x₃} ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23, hX]
  have hunivY : (Finset.univ : Finset Y) = {y₁, y₂} :=
    (Finset.eq_univ_of_card {y₁, y₂} (by rw [Finset.card_pair hy12, hY])).symm
  have hsumY : ∀ x : X, condProbYX pXY y₁ x + condProbYX pXY y₂ x = 1 := fun x ↦ by
    have hy_mem : ∀ y : Y, y = y₁ ∨ y = y₂ := fun y ↦ by
      have hm : y ∈ ({y₁, y₂} : Finset Y) := hunivY ▸ Finset.mem_univ y
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rw [← sum_eq_add_of_two hy12 hy_mem (fun y ↦ condProbYX pXY y x)]
    simp_rw [condProbYX_apply, ← Finset.sum_div, ← pmfReal_jointFst]
    exact div_self ((pmfReal_pos_iff _ _).2 (hx x)).ne'
  let fOf : Bool × Bool × Bool → X → Y := fun ⟨b₁, b₂, b₃⟩ ↦
    mkThreeTwoFun x₁ x₂ (cond b₁ y₁ y₂) (cond b₂ y₁ y₂) (cond b₃ y₁ y₂)
  have hfOf_inj : Function.Injective fOf := by
    rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ heq
    have h1 := congrFun heq x₁
    have h2 := congrFun heq x₂
    have h3 := congrFun heq x₃
    simp only [fOf, mkThreeTwoFun, ↓reduceIte, hx12.symm, hx13.symm, hx23.symm] at h1 h2 h3
    have hb : ∀ u v : Bool, cond u y₁ y₂ = cond v y₁ y₂ → u = v := by
      intro u v huv
      cases u <;> cases v
      · rfl
      · exact absurd huv hy12.symm
      · exact absurd huv hy12
      · rfl
    exact Prod.ext (hb _ _ h1) (Prod.ext (hb _ _ h2) (hb _ _ h3))
  have hfOf_surj : Function.Surjective fOf := fun f ↦ by
    have hy_mem : ∀ x : X, f x = y₁ ∨ f x = y₂ := fun x ↦ by
      have hm : f x ∈ ({y₁, y₂} : Finset Y) := hunivY ▸ Finset.mem_univ (f x)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases hy_mem x₁ with h1 | h1 <;> rcases hy_mem x₂ with h2 | h2 <;>
      rcases hy_mem x₃ with h3 | h3
    · exact ⟨(true, true, true), funext fun x ↦ by
        have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        rcases by simpa using hm with rfl | rfl | rfl <;>
          simp [fOf, mkThreeTwoFun, h1, h2, h3, hx12.symm, hx13.symm, hx23.symm]⟩
    · exact ⟨(true, true, false), funext fun x ↦ by
        have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        rcases by simpa using hm with rfl | rfl | rfl <;>
          simp [fOf, mkThreeTwoFun, h1, h2, h3, hx12.symm, hx13.symm, hx23.symm]⟩
    · exact ⟨(true, false, true), funext fun x ↦ by
        have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        rcases by simpa using hm with rfl | rfl | rfl <;>
          simp [fOf, mkThreeTwoFun, h1, h2, h3, hx12.symm, hx13.symm, hx23.symm]⟩
    · exact ⟨(true, false, false), funext fun x ↦ by
        have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        rcases by simpa using hm with rfl | rfl | rfl <;>
          simp [fOf, mkThreeTwoFun, h1, h2, h3, hx12.symm, hx13.symm, hx23.symm]⟩
    · exact ⟨(false, true, true), funext fun x ↦ by
        have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        rcases by simpa using hm with rfl | rfl | rfl <;>
          simp [fOf, mkThreeTwoFun, h1, h2, h3, hx12.symm, hx13.symm, hx23.symm]⟩
    · exact ⟨(false, true, false), funext fun x ↦ by
        have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        rcases by simpa using hm with rfl | rfl | rfl <;>
          simp [fOf, mkThreeTwoFun, h1, h2, h3, hx12.symm, hx13.symm, hx23.symm]⟩
    · exact ⟨(false, false, true), funext fun x ↦ by
        have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        rcases by simpa using hm with rfl | rfl | rfl <;>
          simp [fOf, mkThreeTwoFun, h1, h2, h3, hx12.symm, hx13.symm, hx23.symm]⟩
    · exact ⟨(false, false, false), funext fun x ↦ by
        have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
        rcases by simpa using hm with rfl | rfl | rfl <;>
          simp [fOf, mkThreeTwoFun, h1, h2, h3, hx12.symm, hx13.symm, hx23.symm]⟩
  let eF : Bool × Bool × Bool ≃ (X → Y) := Equiv.ofBijective fOf ⟨hfOf_inj, hfOf_surj⟩
  have heF_apply : ∀ b₁ b₂ b₃, eF (b₁, b₂, b₃) = fOf (b₁, b₂, b₃) := fun _ _ _ ↦ rfl
  let wExt : (X → Y) → ℝ := fun f ↦ if f ∈ S then w f else 0
  have hwExt_nn : ∀ f, 0 ≤ wExt f := fun f ↦ by
    by_cases hf : f ∈ S <;> simp [wExt, hf, hw0 f]
  have hwExt_sum : ∑ f : X → Y, wExt f = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun f _ hf ↦ by simp [wExt, hf]]
    exact (Finset.sum_congr rfl fun f hf ↦ by simp [wExt, hf]).trans hw1
  have hwExt_mix : ∀ x y,
      ∑ f : X → Y, wExt f * pmfReal (fullVertexPMF pXY f) (x, y) = pmfReal pXY (x, y) := by
    intro x y
    rw [← Finset.sum_subset (Finset.subset_univ S) fun f _ hf ↦ by simp [wExt, hf]]
    exact (Finset.sum_congr rfl fun f hf ↦ by simp [wExt, hf]).trans (hmix x y)
  have hwExt_obj : ∑ f : X → Y, wExt f * entropy2 (jointSnd (fullVertexPMF pXY f)) =
      ∑ f ∈ S, w f * entropy2 (jointSnd (fullVertexPMF pXY f)) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun f _ hf ↦ by simp [wExt, hf]]
    exact Finset.sum_congr rfl fun f hf ↦ by simp [wExt, hf]
  have hcond_eq : ∀ (g : (X → Y) → ℝ) (x : X) (y : Y),
      (∀ f : X → Y, 0 ≤ g f) →
      (∑ f : X → Y, g f * pmfReal (fullVertexPMF pXY f) (x, y) = pmfReal pXY (x, y)) →
      (∑ f : X → Y, if f x = y then g f else 0) = condProbYX pXY y x := by
    intro g x y _ hmg
    have hx_pos : 0 < pmfReal (jointFst pXY) x := (pmfReal_pos_iff _ _).2 (hx x)
    have hterm : ∀ f : X → Y, g f * pmfReal (fullVertexPMF pXY f) (x, y) =
        pmfReal (jointFst pXY) x * (if f x = y then g f else 0) := fun f ↦ by
      by_cases hfx : f x = y
      · rw [ite_eq_left hfx, ← hfx, pmfReal_fullVertexPMF_self, mul_comm]
      · rw [ite_eq_right hfx, pmfReal_fullVertexPMF_ne _ _ (Ne.symm hfx), mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum] at hmg
    rw [condProbYX_apply, ← hmg, mul_div_cancel_left₀ _ hx_pos.ne']
  have hent8 := entropy2_jointSnd_mkThreeTwoFun hX hY pXY hx12 hx13 hx23 hy12
  dsimp only at hent8
  rcases hent8 with ⟨h111, h112, h121, h122, h211, h212, h221, h222⟩
  have htableau : ∀ (g : (X → Y) → ℝ),
      (∑ f : X → Y, g f = 1) →
      (∑ f : X → Y, if f x₁ = y₁ then g f else 0) = condProbYX pXY y₁ x₁ →
      (∑ f : X → Y, if f x₂ = y₂ then g f else 0) = condProbYX pXY y₂ x₂ →
      (∑ f : X → Y, if f x₃ = y₁ then g f else 0) = condProbYX pXY y₁ x₃ →
      ∑ f : X → Y, g f * entropy2 (jointSnd (fullVertexPMF pXY f)) =
        (condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁) *
          binEntropy2 (pmfReal (jointFst pXY) x₁) +
        (condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂) *
          binEntropy2 (pmfReal (jointFst pXY) x₂) +
        (binEntropy2 (pmfReal (jointFst pXY) x₃) + binEntropy2 (pmfReal (jointFst pXY) x₁) -
          binEntropy2 (pmfReal (jointFst pXY) x₂)) * g (fOf (true, true, false)) +
        2 * binEntropy2 (pmfReal (jointFst pXY) x₂) * g (fOf (true, false, true)) +
        2 * binEntropy2 (pmfReal (jointFst pXY) x₁) * g (fOf (true, false, false)) +
        (binEntropy2 (pmfReal (jointFst pXY) x₃) + binEntropy2 (pmfReal (jointFst pXY) x₂) -
          binEntropy2 (pmfReal (jointFst pXY) x₁)) * g (fOf (false, false, true)) := by
    intro g hs hg1 hg2 hg3
    have hsum8 : ∀ φ : (X → Y) → ℝ, ∑ f : X → Y, φ f =
        φ (fOf (true, true, true)) + φ (fOf (true, true, false)) +
        φ (fOf (true, false, true)) + φ (fOf (true, false, false)) +
        φ (fOf (false, true, true)) + φ (fOf (false, true, false)) +
        φ (fOf (false, false, true)) + φ (fOf (false, false, false)) := fun φ ↦ by
      simp_rw [← eF.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, heF_apply]
      ring
    rw [hsum8] at hs hg1 hg2 hg3 ⊢
    simp only [fOf, mkThreeTwoFun, ↓reduceIte, hx12.symm, hx13.symm, hx23.symm,
      Bool.cond_true, Bool.cond_false, hy12, hy12.symm] at hg1 hg2 hg3
    have hsy3 := hsumY x₃
    dsimp only [fOf, Bool.cond_true, Bool.cond_false]
      at hs h111 h112 h121 h122 h211 h212 h221 h222 ⊢
    rw [h111, h112, h121, h122, h211, h212, h221, h222]
    have hp211 : g (mkThreeTwoFun x₁ x₂ y₂ y₁ y₁) = condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁ +
        g (mkThreeTwoFun x₁ x₂ y₁ y₁ y₂) + g (mkThreeTwoFun x₁ x₂ y₁ y₂ y₂) -
        g (mkThreeTwoFun x₁ x₂ y₂ y₂ y₁) := by linarith
    have hp212 : g (mkThreeTwoFun x₁ x₂ y₂ y₁ y₂) = condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂ -
        g (mkThreeTwoFun x₁ x₂ y₁ y₁ y₂) + g (mkThreeTwoFun x₁ x₂ y₁ y₂ y₁) +
        g (mkThreeTwoFun x₁ x₂ y₂ y₂ y₁) := by linarith
    rw [hp211, hp212]
    ring
  have hp_vec0 : ∀ i : Fin 3, 0 ≤ ![pmfReal (jointFst pXY) x₁, pmfReal (jointFst pXY) x₂,
      pmfReal (jointFst pXY) x₃] i := fun i ↦ by
    fin_cases i <;> exact pmfReal_nonneg _ _
  have hp_vec1 : ∑ i : Fin 3, ![pmfReal (jointFst pXY) x₁, pmfReal (jointFst pXY) x₂,
      pmfReal (jointFst pXY) x₃] i = 1 := by
    rw [Fin.sum_univ_three]
    have hs := sum_pmfReal_eq_one (jointFst pXY)
    rw [hunivX, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_pair hx23] at hs
    dsimp
    linarith
  have htri1 : 0 ≤ binEntropy2 (pmfReal (jointFst pXY) x₃) +
      binEntropy2 (pmfReal (jointFst pXY) x₁) - binEntropy2 (pmfReal (jointFst pXY) x₂) := by
    have h := binEntropy2_le_add_of_sum_three hp_vec0 hp_vec1 1 2 0 (by decide)
    simpa using sub_nonneg.mpr h
  have htri2 : 0 ≤ binEntropy2 (pmfReal (jointFst pXY) x₃) +
      binEntropy2 (pmfReal (jointFst pXY) x₂) - binEntropy2 (pmfReal (jointFst pXY) x₁) := by
    have h := binEntropy2_le_add_of_sum_three hp_vec0 hp_vec1 0 2 1 (by decide)
    simpa using sub_nonneg.mpr h
  have hlow_obj : (condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁) *
        binEntropy2 (pmfReal (jointFst pXY) x₁) +
      (condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂) *
        binEntropy2 (pmfReal (jointFst pXY) x₂) ≤
      ∑ f ∈ S, w f * entropy2 (jointSnd (fullVertexPMF pXY f)) := by
    rw [← hwExt_obj, htableau wExt hwExt_sum
      (hcond_eq wExt x₁ y₁ hwExt_nn (hwExt_mix x₁ y₁))
      (hcond_eq wExt x₂ y₂ hwExt_nn (hwExt_mix x₂ y₂))
      (hcond_eq wExt x₃ y₁ hwExt_nn (hwExt_mix x₃ y₁))]
    have hb1_nn : 0 ≤ binEntropy2 (pmfReal (jointFst pXY) x₁) :=
      binEntropy2_nonneg (pmfReal_nonneg _ _) (pmfReal_le_one _ _)
    have hb2_nn : 0 ≤ binEntropy2 (pmfReal (jointFst pXY) x₂) :=
      binEntropy2_nonneg (pmfReal_nonneg _ _) (pmfReal_le_one _ _)
    have ht1 : 0 ≤ (binEntropy2 (pmfReal (jointFst pXY) x₃) +
        binEntropy2 (pmfReal (jointFst pXY) x₁) - binEntropy2 (pmfReal (jointFst pXY) x₂)) *
        wExt (fOf (true, true, false)) := mul_nonneg htri1 (hwExt_nn _)
    have ht2 : 0 ≤ 2 * binEntropy2 (pmfReal (jointFst pXY) x₂) * wExt (fOf (true, false, true)) :=
      mul_nonneg (by positivity) (hwExt_nn _)
    have ht3 : 0 ≤ 2 * binEntropy2 (pmfReal (jointFst pXY) x₁) * wExt (fOf (true, false, false)) :=
      mul_nonneg (by positivity) (hwExt_nn _)
    have ht4 : 0 ≤ (binEntropy2 (pmfReal (jointFst pXY) x₃) +
        binEntropy2 (pmfReal (jointFst pXY) x₂) - binEntropy2 (pmfReal (jointFst pXY) x₁)) *
        wExt (fOf (false, false, true)) := mul_nonneg htri2 (hwExt_nn _)
    linarith
  let wStar : (X → Y) → ℝ := fun f ↦
    if f = fOf (true, true, true) then condProbYX pXY y₁ x₁
    else if f = fOf (false, false, false) then condProbYX pXY y₂ x₂
    else if f = fOf (false, true, true) then condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁
    else if f = fOf (false, true, false) then condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂
    else 0
  have hwStar_nn : ∀ f, 0 ≤ wStar f := fun f ↦ by
    dsimp only [wStar]
    split_ifs
    · exact condProbYX_nonneg _ _ _
    · exact condProbYX_nonneg _ _ _
    · exact sub_nonneg.mpr (hmin1 x₃)
    · exact sub_nonneg.mpr (hmin2 x₃)
    · exact le_rfl
  have hf_eq_iff : ∀ a b : Bool × Bool × Bool, fOf a = fOf b ↔ a = b :=
    fun _ _ ↦ ⟨fun h ↦ hfOf_inj h, congrArg fOf⟩
  have hwStar_of : ∀ a : Bool × Bool × Bool, wStar (fOf a) =
      if a == (true, true, true) then condProbYX pXY y₁ x₁
      else if a == (false, false, false) then condProbYX pXY y₂ x₂
      else if a == (false, true, true) then condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁
      else if a == (false, true, false) then condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂
      else 0 := fun ⟨b₁, b₂, b₃⟩ ↦ by
    dsimp only [wStar]
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [hf_eq_iff]
  have hwStar_eval :
      wStar (fOf (true, true, true)) = condProbYX pXY y₁ x₁ ∧
      wStar (fOf (false, false, false)) = condProbYX pXY y₂ x₂ ∧
      wStar (fOf (false, true, true)) = condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁ ∧
      wStar (fOf (false, true, false)) = condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂ ∧
      wStar (fOf (true, true, false)) = 0 ∧
      wStar (fOf (true, false, true)) = 0 ∧
      wStar (fOf (true, false, false)) = 0 ∧
      wStar (fOf (false, false, true)) = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hwStar_of]
  rcases hwStar_eval with ⟨hs111, hs222, hs211, hs212, hs112, hs121, hs122, hs221⟩
  have hsum8 : ∀ φ : (X → Y) → ℝ, ∑ f : X → Y, φ f =
      φ (fOf (true, true, true)) + φ (fOf (true, true, false)) +
      φ (fOf (true, false, true)) + φ (fOf (true, false, false)) +
      φ (fOf (false, true, true)) + φ (fOf (false, true, false)) +
      φ (fOf (false, false, true)) + φ (fOf (false, false, false)) := fun φ ↦ by
    simp_rw [← eF.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, heF_apply]
    ring
  have hwStar_sum_univ : ∑ f : X → Y, wStar f = 1 := by
    rw [hsum8, hs111, hs112, hs121, hs122, hs211, hs212, hs221, hs222]
    linarith [hsumY x₃]
  have hwStar_mix_univ : ∀ x y,
      ∑ f : X → Y, wStar f * pmfReal (fullVertexPMF pXY f) (x, y) = pmfReal pXY (x, y) := by
    intro x y
    have hmx : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
    have hmy : y ∈ ({y₁, y₂} : Finset Y) := hunivY ▸ Finset.mem_univ y
    have hterm : ∀ f : X → Y, wStar f * pmfReal (fullVertexPMF pXY f) (x, y) =
        pmfReal (jointFst pXY) x * (if f x = y then wStar f else 0) := fun f ↦ by
      by_cases hfx : f x = y
      · rw [ite_eq_left hfx, ← hfx, pmfReal_fullVertexPMF_self, mul_comm]
      · rw [ite_eq_right hfx, pmfReal_fullVertexPMF_ne _ _ (Ne.symm hfx), mul_zero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum, hsum8]
    have hf1 : ∀ b₁ b₂ b₃, fOf (b₁, b₂, b₃) x₁ = cond b₁ y₁ y₂ :=
      fun _ _ _ ↦ by simp [fOf, mkThreeTwoFun]
    have hf2 : ∀ b₁ b₂ b₃, fOf (b₁, b₂, b₃) x₂ = cond b₂ y₁ y₂ :=
      fun _ _ _ ↦ by simp [fOf, mkThreeTwoFun, hx12.symm]
    have hf3 : ∀ b₁ b₂ b₃, fOf (b₁, b₂, b₃) x₃ = cond b₃ y₁ y₂ :=
      fun _ _ _ ↦ by simp [fOf, mkThreeTwoFun, hx13.symm, hx23.symm]
    rcases (by simpa using hmx : x = x₁ ∨ x = x₂ ∨ x = x₃) with hx_eq | hx_eq | hx_eq <;>
      rcases (by simpa using hmy : y = y₁ ∨ y = y₂) with hy_eq | hy_eq <;>
      rw [hx_eq, hy_eq]
    · rw [hf1, hf1, hf1, hf1, hf1, hf1, hf1, hf1,
        hs111, hs222, hs211, hs212, hs112, hs121, hs122, hs221]
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, ite_eq_right hy12.symm]
      linarith [mul_condProbYX pXY x₁ y₁]
    · rw [hf1, hf1, hf1, hf1, hf1, hf1, hf1, hf1,
        hs111, hs222, hs211, hs212, hs112, hs121, hs122, hs221]
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, ite_eq_right hy12]
      have hs1 := hsumY x₁
      have hs3 := hsumY x₃
      rw [show (0 + 0 + 0 + 0 + (condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁) +
          (condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂) + 0 + condProbYX pXY y₂ x₂) =
        condProbYX pXY y₂ x₁ by linarith, mul_condProbYX]
    · rw [hf2, hf2, hf2, hf2, hf2, hf2, hf2, hf2,
        hs111, hs222, hs211, hs212, hs112, hs121, hs122, hs221]
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, ite_eq_right hy12.symm]
      have hs2 := hsumY x₂
      have hs3 := hsumY x₃
      rw [show (condProbYX pXY y₁ x₁ + 0 + 0 + 0 + (condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁) +
          (condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂) + 0 + 0) =
        condProbYX pXY y₁ x₂ by linarith, mul_condProbYX]
    · rw [hf2, hf2, hf2, hf2, hf2, hf2, hf2, hf2,
        hs111, hs222, hs211, hs212, hs112, hs121, hs122, hs221]
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, ite_eq_right hy12]
      linarith [mul_condProbYX pXY x₂ y₂]
    · rw [hf3, hf3, hf3, hf3, hf3, hf3, hf3, hf3,
        hs111, hs222, hs211, hs212, hs112, hs121, hs122, hs221]
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, ite_eq_right hy12.symm]
      linarith [mul_condProbYX pXY x₃ y₁]
    · rw [hf3, hf3, hf3, hf3, hf3, hf3, hf3, hf3,
        hs111, hs222, hs211, hs212, hs112, hs121, hs122, hs221]
      simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, ite_eq_right hy12]
      linarith [mul_condProbYX pXY x₃ y₂]
  have hwStar_supp : ∀ f : X → Y, f ∉ S → wStar f = 0 := fun f hfS ↦ by
    by_contra hne
    have hpos : 0 < wStar f := lt_of_le_of_ne (hwStar_nn f) (Ne.symm hne)
    apply hfS
    refine hS_univ f fun x hx_ne ↦ ?_
    rw [← pmfReal_pos_iff]
    have hle : wStar f * pmfReal (fullVertexPMF pXY f) (x, f x) ≤
        ∑ f' : X → Y, wStar f' * pmfReal (fullVertexPMF pXY f') (x, f x) :=
      Finset.single_le_sum (fun f' _ ↦ mul_nonneg (hwStar_nn f') (pmfReal_nonneg _ _))
        (Finset.mem_univ f)
    rw [hwStar_mix_univ x (f x), pmfReal_fullVertexPMF_self] at hle
    exact lt_of_lt_of_le (mul_pos hpos ((pmfReal_pos_iff _ _).2 hx_ne)) hle
  have hwStar_sum_S : ∑ f ∈ S, wStar f = 1 := by
    rw [← hwStar_sum_univ]
    exact Finset.sum_subset (Finset.subset_univ S) fun f _ hf ↦ hwStar_supp f hf
  have hwStar_mix_S : ∀ x y,
      ∑ f ∈ S, wStar f * pmfReal (fullVertexPMF pXY f) (x, y) = pmfReal pXY (x, y) := fun x y ↦ by
    rw [← hwStar_mix_univ x y]
    exact Finset.sum_subset (Finset.subset_univ S) fun f _ hf ↦ by
      rw [hwStar_supp f hf, zero_mul]
  have hup_obj : ∑ f ∈ S, w f * entropy2 (jointSnd (fullVertexPMF pXY f)) ≤
      (condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁) *
        binEntropy2 (pmfReal (jointFst pXY) x₁) +
      (condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂) *
        binEntropy2 (pmfReal (jointFst pXY) x₂) := by
    refine (hopt wStar (fun f _ ↦ hwStar_nn f) hwStar_sum_S hwStar_mix_S).trans_eq ?_
    rw [Finset.sum_subset (Finset.subset_univ S) fun f _ hf ↦ by
      rw [hwStar_supp f hf, zero_mul]]
    rw [htableau wStar hwStar_sum_univ
      (hcond_eq wStar x₁ y₁ hwStar_nn (hwStar_mix_univ x₁ y₁))
      (hcond_eq wStar x₂ y₂ hwStar_nn (hwStar_mix_univ x₂ y₂))
      (hcond_eq wStar x₃ y₁ hwStar_nn (hwStar_mix_univ x₃ y₁)),
      hs112, hs121, hs122, hs221]
    ring
  have hobj_eq : ∑ f ∈ S, w f * entropy2 (jointSnd (fullVertexPMF pXY f)) =
      (condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁) *
        binEntropy2 (pmfReal (jointFst pXY) x₁) +
      (condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂) *
        binEntropy2 (pmfReal (jointFst pXY) x₂) :=
    le_antisymm hup_obj hlow_obj
  rw [hval, hobj_eq]
  ring

private lemma waterFillSteps_target_ne_of_remLevel_zero [Fintype X] [Nonempty X] [Fintype Y]
    [DecidableEq Y] (s : WaterFillResidual X Y) {x : X} {y : Y} (h0 : s.remLevel x y = 0) :
    ∀ p ∈ waterFillSteps s, p.2 x ≠ y := by
  intro p hp hpx
  have hpos : 0 < p.1 := waterFillSteps_weights_pos s p hp
  have hle_list : ∀ l : List (ℝ × (X → Y)), (∀ q ∈ l, 0 ≤ q.1) → p ∈ l →
      (if p.2 x = y then p.1 else 0) ≤ (l.map fun q ↦ if q.2 x = y then q.1 else 0).sum := by
    intro l hl hmem
    induction l with
    | nil => cases hmem
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hmem with rfl | htl
      · exact le_add_of_nonneg_right (List.sum_nonneg fun r hr ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
          by_cases hqy : q.2 x = y
          · rw [ite_eq_left hqy]; exact hl q (List.mem_cons_of_mem p hq)
          · rw [ite_eq_right hqy])
      · have hhd : 0 ≤ if hd.2 x = y then hd.1 else 0 := by
          by_cases hhy : hd.2 x = y
          · rw [ite_eq_left hhy]; exact hl hd (List.mem_cons_self ..)
          · rw [ite_eq_right hhy]
        exact le_add_of_nonneg_of_le hhd (ih (fun q hq ↦ hl q (List.mem_cons_of_mem hd hq)) htl)
  have hle := hle_list (waterFillSteps s) (fun q hq ↦ (waterFillSteps_weights_pos s q hq).le) hp
  rw [ite_eq_left hpx, waterFillSteps_sum_indicator, h0] at hle
  linarith

/-- Optimality of `alg1Channel` for zero-leakage full-observation privacy when
$(|\mathcal{X}|, |\mathcal{Y}|) = (3, 2)$. -/
theorem alg1_optimal_of_card_three_two [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] (hX : Fintype.card X = 3) (hY : Fintype.card Y = 2) (pXY : PMF (X × Y))
    (hx : ∀ x : X, jointFst pXY x ≠ 0) :
    mutualInfo2 (fullYU pXY (alg1Channel (condKernelYX pXY))) = fullTradeoff pXY 0 := by
  obtain ⟨x₁, x₂, x₃, y₁, y₂, hx12, hx13, hx23, hy12, hmin1, hmin2⟩ :=
    exists_ordered_triple_of_card_three_two hX hY pXY hx
  let pYX := condKernelYX pXY
  let s₀ := initWaterFillResidual pYX
  have hpYX_eq : ∀ y x, pmfReal (pYX x) y = condProbYX pXY y x :=
    fun y x ↦ pmfReal_condKernelYX_of_ne pXY (hx x) y
  have hrem11 : s₀.remLevel x₁ y₁ = 0 := by
    rw [initWaterFillResidual_remLevel]
    have hc : commonMinYX pYX y₁ = pmfReal (pYX x₁) y₁ := by
      rw [commonMinYX_def]
      exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ x₁))
        (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ by
          rw [hpYX_eq, hpYX_eq]; exact hmin1 x)
    linarith
  have hrem22 : s₀.remLevel x₂ y₂ = 0 := by
    rw [initWaterFillResidual_remLevel]
    have hc : commonMinYX pYX y₂ = pmfReal (pYX x₂) y₂ := by
      rw [commonMinYX_def]
      exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ x₂))
        (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ by
          rw [hpYX_eq, hpYX_eq]; exact hmin2 x)
    linarith
  have hrem31 : s₀.remLevel x₃ y₁ = condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁ := by
    rw [initWaterFillResidual_remLevel]
    have hc : commonMinYX pYX y₁ = condProbYX pXY y₁ x₁ := by
      rw [commonMinYX_def]
      exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ x₁)).trans_eq (hpYX_eq y₁ x₁))
        (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ by
          rw [hpYX_eq]; exact hmin1 x)
    rw [hpYX_eq, hc]
  have hrem32 : s₀.remLevel x₃ y₂ = condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂ := by
    rw [initWaterFillResidual_remLevel]
    have hc : commonMinYX pYX y₂ = condProbYX pXY y₂ x₂ := by
      rw [commonMinYX_def]
      exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ x₂)).trans_eq (hpYX_eq y₂ x₂))
        (Finset.le_inf' Finset.univ_nonempty _ fun x _ ↦ by
          rw [hpYX_eq]; exact hmin2 x)
    rw [hpYX_eq, hc]
  have hmemX : ∀ x : X, x = x₁ ∨ x = x₂ ∨ x = x₃ := by
    classical
    have hunivX : (Finset.univ : Finset X) = {x₁, x₂, x₃} := by
      refine (Finset.eq_univ_of_card {x₁, x₂, x₃} ?_).symm
      rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23, hX]
    intro x
    have hm : x ∈ ({x₁, x₂, x₃} : Finset X) := hunivX ▸ Finset.mem_univ x
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hunivY : (Finset.univ : Finset Y) = {y₁, y₂} :=
    (Finset.eq_univ_of_card {y₁, y₂} (by rw [Finset.card_pair hy12, hY])).symm
  have hstep_ent : ∀ p ∈ waterFillSteps s₀,
      entropy2 ((jointFst pXY).map p.2) =
        (if p.2 x₃ = y₁ then binEntropy2 (pmfReal (jointFst pXY) x₁) else 0) +
        (if p.2 x₃ = y₂ then binEntropy2 (pmfReal (jointFst pXY) x₂) else 0) := fun p hp ↦ by
    classical
    have hp1_ne : p.2 x₁ ≠ y₁ := waterFillSteps_target_ne_of_remLevel_zero s₀ hrem11 p hp
    have hp2_ne : p.2 x₂ ≠ y₂ := waterFillSteps_target_ne_of_remLevel_zero s₀ hrem22 p hp
    have hp1_eq : p.2 x₁ = y₂ := by
      have hm : p.2 x₁ ∈ ({y₁, y₂} : Finset Y) := hunivY ▸ Finset.mem_univ (p.2 x₁)
      exact (by simpa using hm : p.2 x₁ = y₁ ∨ p.2 x₁ = y₂).resolve_left hp1_ne
    have hp2_eq : p.2 x₂ = y₁ := by
      have hm : p.2 x₂ ∈ ({y₁, y₂} : Finset Y) := hunivY ▸ Finset.mem_univ (p.2 x₂)
      exact (by simpa using hm : p.2 x₂ = y₁ ∨ p.2 x₂ = y₂).resolve_right hp2_ne
    have hm3 : p.2 x₃ ∈ ({y₁, y₂} : Finset Y) := hunivY ▸ Finset.mem_univ (p.2 x₃)
    have hunivX : (Finset.univ : Finset X) = {x₁, x₂, x₃} := by
      ext x; simp [hmemX x]
    have hmap_val : ∀ y : Y, pmfReal ((jointFst pXY).map p.2) y =
        (if p.2 x₁ = y then pmfReal (jointFst pXY) x₁ else 0) +
        (if p.2 x₂ = y then pmfReal (jointFst pXY) x₂ else 0) +
        (if p.2 x₃ = y then pmfReal (jointFst pXY) x₃ else 0) := fun y ↦ by
      rw [pmfReal_def, PMF.map_apply,
        tsum_eq_sum (s := Finset.univ) (fun x hx_u ↦ False.elim (hx_u (Finset.mem_univ x))),
        ENNReal.toReal_sum (fun x _ ↦ by
          by_cases h : y = p.2 x
          · rw [ite_eq_left h]; exact (jointFst pXY).apply_ne_top x
          · rw [ite_eq_right h]; simp),
        hunivX, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_pair hx23]
      have hswap_ite : ∀ (a b : Y) (v : ENNReal) [Decidable (a = b)] [Decidable (b = a)],
          (if a = b then v else 0).toReal = if b = a then v.toReal else 0 := fun a b v _ _ ↦ by
        by_cases h : b = a
        · rw [ite_eq_left h.symm, ite_eq_left h]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, ENNReal.toReal_zero]
      rw [hswap_ite y (p.2 x₁), hswap_ite y (p.2 x₂), hswap_ite y (p.2 x₃),
        ← pmfReal_def, ← pmfReal_def, ← pmfReal_def]
      ring
    rw [entropy2_card_two _ hy12 hY, hmap_val y₁, hp1_eq, hp2_eq]
    rcases (by simpa using hm3 : p.2 x₃ = y₁ ∨ p.2 x₃ = y₂) with h3 | h3
    · rw [h3, ite_eq_left rfl, ite_eq_right hy12.symm, ite_eq_left rfl, ite_eq_left rfl,
        ite_eq_right hy12, zero_add, add_zero]
      have hsumX := sum_pmfReal_eq_one (jointFst pXY)
      rw [hunivX, Finset.sum_insert (by simp [hx12, hx13]), Finset.sum_pair hx23] at hsumX
      rw [show pmfReal (jointFst pXY) x₂ + pmfReal (jointFst pXY) x₃ =
        1 - pmfReal (jointFst pXY) x₁ by linarith, binEntropy2_one_sub]
    · rw [h3, ite_eq_right hy12.symm, ite_eq_left rfl, ite_eq_right hy12.symm,
        ite_eq_right hy12.symm, ite_eq_left rfl, zero_add, add_zero, zero_add]
  let W := alg1Channel pYX
  have hcond_eq : condEntropy2 (fullYU pXY W) =
      (condProbYX pXY y₁ x₃ - condProbYX pXY y₁ x₁) *
        binEntropy2 (pmfReal (jointFst pXY) x₁) +
      (condProbYX pXY y₂ x₃ - condProbYX pXY y₂ x₂) *
        binEntropy2 (pmfReal (jointFst pXY) x₂) := by
    set pX := jointFst pXY
    have hch : pXY = channelJoint pX pYX := (channelJoint_condKernelYX pXY).symm
    rw [hch, condEntropy2_fullYU_eq, Fintype.sum_sum_type]
    have hinl0 : (∑ y₀ : Y, if hu : fullU (channelJoint pX pYX) W (Sum.inl y₀) ≠ 0 then
        pmfReal (fullU (channelJoint pX pYX) W) (Sum.inl y₀) *
          entropy2 (condPMF (fullYU (channelJoint pX pYX) W) (Sum.inl y₀)
            (by rw [jointSnd_fullYU]; exact hu)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y₀ _ ↦ ?_
      split_ifs with hu
      · have hpure : condPMF (fullYU (channelJoint pX pYX) W) (Sum.inl y₀)
            (by rw [jointSnd_fullYU]; exact hu) = PMF.pure y₀ := by
          refine pmf_ext_real fun y ↦ ?_
          rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, alg1Channel_fullU_inl]
          dsimp only [W]
          simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inl, ← Finset.sum_mul,
            sum_pmfReal_eq_one, one_mul]
          have hc_pos : commonMinYX pYX y₀ ≠ 0 := by
            have h := (pmfReal_pos_iff _ _).2 hu
            rw [alg1Channel_fullU_inl] at h
            exact h.ne'
          by_cases hy : y = y₀
          · subst hy
            rw [ite_eq_left rfl, div_self hc_pos, pmfReal_def,
              PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
          · rw [ite_eq_right hy, zero_div, pmfReal_def, PMF.pure_apply,
              ite_eq_right hy, ENNReal.toReal_zero]
        rw [hpure, entropy2_pure, mul_zero]
      · rfl
    rw [hinl0, zero_add]
    have hterm : ∀ k : Fin (waterFillSteps s₀).length,
        (if hu : fullU (channelJoint pX pYX) W (Sum.inr k) ≠ 0 then
          pmfReal (fullU (channelJoint pX pYX) W) (Sum.inr k) *
            entropy2 (condPMF (fullYU (channelJoint pX pYX) W) (Sum.inr k)
              (by rw [jointSnd_fullYU]; exact hu)) else 0) =
        ((waterFillSteps s₀)[k]).1 * entropy2 (pX.map ((waterFillSteps s₀)[k]).2) :=
      fun k ↦ by
        have hk_pos : 0 < ((waterFillSteps s₀)[k]).1 :=
          waterFillSteps_weights_pos _ _ (List.getElem_mem k.isLt)
        have hu_ne : fullU (channelJoint pX pYX) W (Sum.inr k) ≠ 0 := by
          rw [← pmfReal_pos_iff, alg1Channel_fullU_inr]
          exact hk_pos
        rw [dite_eq_left hu_ne, alg1Channel_fullU_inr]
        congr 2
        refine pmf_ext_real fun y ↦ ?_
        rw [pmfReal_condPMF, jointSnd_fullYU, pmfReal_fullYU, alg1Channel_fullU_inr]
        dsimp only [W]
        simp_rw [← pmfReal_fullJoint, alg1Channel_fullJoint_inr]
        rw [pmfReal_def, PMF.map_apply,
          tsum_eq_sum (s := Finset.univ) (fun x hx_u ↦ False.elim (hx_u (Finset.mem_univ x))),
          ENNReal.toReal_sum (fun x _ ↦ by
            by_cases h : y = ((waterFillSteps s₀)[k]).2 x
            · rw [ite_eq_left h]; exact pX.apply_ne_top x
            · rw [ite_eq_right h]; simp)]
        have hsum_eq : (∑ x : X, pmfReal pX x *
            (if y = ((waterFillSteps s₀)[k]).2 x then ((waterFillSteps s₀)[k]).1 else 0)) =
            ((waterFillSteps s₀)[k]).1 *
              ∑ x : X, (if y = ((waterFillSteps s₀)[k]).2 x then pX x else 0).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hy : y = ((waterFillSteps s₀)[k]).2 x
          · rw [ite_eq_left hy, ite_eq_left hy, pmfReal_def, mul_comm]
          · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, ENNReal.toReal_zero, mul_zero]
        rw [hsum_eq, mul_div_cancel_left₀ _ hk_pos.ne']
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hy : y = ((waterFillSteps s₀)[k]).2 x
        · rw [ite_eq_left hy, ite_eq_left hy]
        · rw [ite_eq_right hy, ite_eq_right hy]
    simp_rw [hterm]
    rw [← list_sum_map_eq_fin_sum (waterFillSteps s₀) (fun p ↦ p.1 * entropy2 (pX.map p.2))]
    have hmap_eq : (waterFillSteps s₀).map (fun p ↦ p.1 * entropy2 (pX.map p.2)) =
        (waterFillSteps s₀).map (fun p ↦
          (if p.2 x₃ = y₁ then p.1 else 0) * binEntropy2 (pmfReal pX x₁) +
          (if p.2 x₃ = y₂ then p.1 else 0) * binEntropy2 (pmfReal pX x₂)) :=
      List.map_congr_left fun p hp ↦ by
        rw [hstep_ent p hp]
        split_ifs <;> ring
    rw [hmap_eq]
    have hlist_add : ∀ (l : List (ℝ × (X → Y))) (f g : ℝ × (X → Y) → ℝ),
        (l.map fun p ↦ f p + g p).sum = (l.map f).sum + (l.map g).sum := fun l f g ↦ by
      induction l with
      | nil => simp
      | cons hd tl ih => simp [List.map_cons, List.sum_cons, ih]; ring
    have hlist_mul : ∀ (l : List (ℝ × (X → Y))) (f : ℝ × (X → Y) → ℝ) (c : ℝ),
        (l.map fun p ↦ f p * c).sum = (l.map f).sum * c := fun l f c ↦ by
      induction l with
      | nil => simp
      | cons hd tl ih => simp [List.map_cons, List.sum_cons, ih]; ring
    rw [hlist_add, hlist_mul, hlist_mul, waterFillSteps_sum_indicator,
      waterFillSteps_sum_indicator, hrem31, hrem32, ← hch]
  rw [mutualInfo2_eq_entropy_sub_condEntropy, jointFst_fullYU, hcond_eq,
    fullTradeoff_zero_eq_of_card_three_two hX hY pXY hx hx12 hx13 hx23 hy12 hmin1 hmin2]
  ring

end Theorem3Exact

end Papers.arxiv_2301_11754
