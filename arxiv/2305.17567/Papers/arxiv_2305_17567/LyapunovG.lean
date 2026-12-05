module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengzi Amy Guo, Donghao Ying, Javad Lavaei,
   Zuo-Jun Max Shen, "No-Regret Learning in Dynamic Competition with Reference Effects Under
   Logit Demand", arXiv:2305.17567 (v1), https://arxiv.org/abs/2305.17567v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17567/README.md.
-/

public import Papers.arxiv_2305_17567.LearningAlgorithm
public import Mathlib.Basic.Real.Sign

import Mathlib.Topology.Compactness.Compact

/-!
# Lyapunov Functions, Monotonicity Quadrants, and Gradient Lower Bounds

This module formalizes the geometric quadrants $N_1, N_2, N_3, N_4$, the weighted $\ell_1$ metric
$\varepsilon(\mathbf{p})$, the sign-adjusted scaled gradient $\widehat{G}_i(\mathbf{p})$ (using
`Real.sign`), the gradient Lyapunov function $\mathcal{G}(\mathbf{p})$, the quadratic Lyapunov
function $\mathcal{H}(\mathbf{p})$, and Lemmas E.2 and E.4 of Appendix E in Guo, Ying, Lavaei, and
Shen (`arXiv:2305.17567v1`, `appendix/appendix_C.tex`, `appendix/appendix_E.tex`):

- **Lemma E.4**: monotonicity of $\widehat{G}_i(\mathbf{p})$ with
  respect to $|p_i^{\star\star} - p_i|$ and $|p_{-i}^{\star\star} - p_{-i}|$ across the quadrants
  $N_1 \cup N_3$ and $N_2 \cup N_4$.
- **Lemma E.2**: strict positivity and quantitative lower
  bounds $M_\varepsilon > 0$ for $\mathcal{G}(\mathbf{p}) = \widehat{G}_H(\mathbf{p}) +
  \widehat{G}_L(\mathbf{p})$ outside $\varepsilon$-neighborhoods of $\mathbf{p}^{\star\star}$.

## Main declarations

- `Papers.arxiv_2305_17567.DuopolyMarket.weightedL1Dist`: weighted $\ell_1$ distance
  $\varepsilon(\mathbf{p})$.
- `Papers.arxiv_2305_17567.DuopolyMarket.InQuad₁`, `InQuad₂`, `InQuad₃`, `InQuad₄`: the four
  quadrants $N_1, N_2, N_3, N_4$ centered at $\mathbf{p}^{\star\star}$.
- `Papers.arxiv_2305_17567.DuopolyMarket.signGrad`, `DuopolyMarket.lyapG`:
  $\widehat{G}_i(\mathbf{p})$ and $\mathcal{G}(\mathbf{p})$.
- `Papers.arxiv_2305_17567.DuopolyMarket.lyapH`: quadratic Lyapunov function
  $\mathcal{H}(\mathbf{p})$.
- `Papers.arxiv_2305_17567.DuopolyMarket.signGrad_mono_self`,
  `DuopolyMarket.signGrad_anti_other_of_quad13`, `DuopolyMarket.signGrad_mono_other_of_quad24`:
  Lemma E.4.
- `Papers.arxiv_2305_17567.DuopolyMarket.lyapG_pos_of_ne`,
  `DuopolyMarket.exists_lyapG_lowerBound`: Lemma E.2.

## Source correspondence

- Appendix C (`appendix/appendix_C.tex:10-57, 90-92, 341-344`): $\varepsilon(\mathbf{p})$,
  quadrants $N_1, N_2, N_3, N_4$, $\mathcal{G}(\mathbf{p})$, and $\mathcal{H}(\mathbf{p})$.
- Appendix E (`appendix/appendix_E.tex:38-100, 186-210`): Lemmas E.2 and E.4.

## Formalization Notes

- Lemma E.4 (`appendix/appendix_E.tex:191`) claims $\widehat{G}_i(\mathbf{p})$ is always
  increasing in $|p_i^{\star\star} - p_i|$; this fails across the sign discontinuity at the
  boundary $p_i = p_i^{\star\star}$ when $p_{-i} \ne p_{-i}^{\star\star}$ in $N_1 \cup N_3$,
  where $\widehat{G}_i = 0$ at $p_i = p_i^{\star\star}$ while $\widehat{G}_i < 0$ nearby.
  `signGrad_mono_self` establishes the exact sharp hypothesis (same side of $p_i^{\star\star}$ or
  $p_i = q_i$), which is all Appendix C requires.
-/

public section

namespace Papers.arxiv_2305_17567

namespace DuopolyMarket

section DefinitionsAndQuadrants

variable (m : DuopolyMarket)

/-- Weighted $\ell_1$ distance to the stationary Nash equilibrium:
$$\varepsilon(\mathbf{p}) := \frac{|p_H^{\star\star} - p_H|}{b_H + c_H} +
  \frac{|p_L^{\star\star} - p_L|}{b_L + c_L}.$$ -/
noncomputable def weightedL1Dist (p : PriceVec) : ℝ :=
  |m.sne .H - p .H| / (m.b .H + m.c .H) +
    |m.sne .L - p .L| / (m.b .L + m.c .L)

/-- Definitional equality for `weightedL1Dist`. -/
theorem weightedL1Dist_def (p : PriceVec) :
    m.weightedL1Dist p =
      |m.sne .H - p .H| / (m.b .H + m.c .H) +
        |m.sne .L - p .L| / (m.b .L + m.c .L) := by
  rfl

/-- Non-negativity of `weightedL1Dist`. -/
theorem weightedL1Dist_nonneg (p : PriceVec) :
    0 ≤ m.weightedL1Dist p := by
  rw [weightedL1Dist_def]
  have hH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hL : 0 < m.b .L + m.c .L := m.beta_pos .L
  positivity

@[simp]
theorem weightedL1Dist_sne :
    m.weightedL1Dist m.sne = 0 := by
  simp [weightedL1Dist_def]

/-- Characterization of zero weighted $\ell_1$ distance. -/
theorem weightedL1Dist_eq_zero_iff (p : PriceVec) :
    m.weightedL1Dist p = 0 ↔ p = m.sne := by
  rw [weightedL1Dist_def]
  have hH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hL : 0 < m.b .L + m.c .L := m.beta_pos .L
  constructor
  · intro h
    have h1 : 0 ≤ |m.sne .H - p .H| / (m.b .H + m.c .H) := by positivity
    have h2 : 0 ≤ |m.sne .L - p .L| / (m.b .L + m.c .L) := by positivity
    have hz1 : |m.sne .H - p .H| / (m.b .H + m.c .H) = 0 := by linarith
    have hz2 : |m.sne .L - p .L| / (m.b .L + m.c .L) = 0 := by linarith
    rw [div_eq_zero_iff, abs_eq_zero] at hz1 hz2
    have eH : m.sne .H - p .H = 0 := hz1.resolve_right hH.ne'
    have eL : m.sne .L - p .L = 0 := hz2.resolve_right hL.ne'
    exact priceVec_ext (by linarith) (by linarith)
  · rintro rfl
    simp

/-- Strict positivity of `weightedL1Dist` away from `m.sne`. -/
theorem weightedL1Dist_pos_of_ne {p : PriceVec}
    (hp : p ≠ m.sne) : 0 < m.weightedL1Dist p := by
  have hne : m.weightedL1Dist p ≠ 0 :=
    mt (m.weightedL1Dist_eq_zero_iff p).mp hp
  exact lt_of_le_of_ne (m.weightedL1Dist_nonneg p) hne.symm

/-- Equivalence bound from Euclidean norm to `weightedL1Dist`. -/
theorem weightedL1Dist_le_norm (p : PriceVec) :
    m.weightedL1Dist p ≤
      (Real.sqrt 2 * max (1 / (m.b .H + m.c .H)) (1 / (m.b .L + m.c .L))) *
        ‖p - m.sne‖ := by
  rw [weightedL1Dist_def]
  have hH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hL : 0 < m.b .L + m.c .L := m.beta_pos .L
  set K := max (1 / (m.b .H + m.c .H)) (1 / (m.b .L + m.c .L))
  have hK : 0 ≤ K := by positivity
  have h1 : |m.sne .H - p .H| / (m.b .H + m.c .H) ≤ K * |p .H - m.sne .H| := by
    rw [div_eq_mul_one_div, abs_sub_comm (m.sne .H)]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have h2 : |m.sne .L - p .L| / (m.b .L + m.c .L) ≤ K * |p .L - m.sne .L| := by
    rw [div_eq_mul_one_div, abs_sub_comm (m.sne .L)]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hsum :
      |p .H - m.sne .H| + |p .L - m.sne .L| ≤ Real.sqrt 2 * ‖p - m.sne‖ := by
    have hsq : (|p .H - m.sne .H| + |p .L - m.sne .L|) ^ 2 ≤
        (Real.sqrt 2 * ‖p - m.sne‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), priceVec_sub_norm_sq]
      nlinarith [sq_nonneg (|p .H - m.sne .H| - |p .L - m.sne .L|),
        sq_abs (p .H - m.sne .H), sq_abs (p .L - m.sne .L)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  calc
    |m.sne .H - p .H| / (m.b .H + m.c .H) + |m.sne .L - p .L| / (m.b .L + m.c .L)
        ≤ K * (|p .H - m.sne .H| + |p .L - m.sne .L|) := by linarith
    _ ≤ K * (Real.sqrt 2 * ‖p - m.sne‖) := mul_le_mul_of_nonneg_left hsum hK
    _ = (Real.sqrt 2 * K) * ‖p - m.sne‖ := by ring

/-- Equivalence bound from `weightedL1Dist` to Euclidean norm. -/
theorem norm_le_weightedL1Dist (p : PriceVec) :
    ‖p - m.sne‖ ≤
      max (m.b .H + m.c .H) (m.b .L + m.c .L) * m.weightedL1Dist p := by
  have hH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hL : 0 < m.b .L + m.c .L := m.beta_pos .L
  set B := max (m.b .H + m.c .H) (m.b .L + m.c .L)
  have h1 : |p .H - m.sne .H| ≤ B * (|m.sne .H - p .H| / (m.b .H + m.c .H)) := by
    rw [abs_sub_comm (p .H), mul_div_assoc']
    have hmul : |m.sne .H - p .H| ≤
        (B / (m.b .H + m.c .H)) * |m.sne .H - p .H| :=
      le_mul_of_one_le_left (abs_nonneg _) ((one_le_div hH).mpr (le_max_left _ _))
    linarith [show B * |m.sne .H - p .H| / (m.b .H + m.c .H) =
      (B / (m.b .H + m.c .H)) * |m.sne .H - p .H| from by ring]
  have h2 : |p .L - m.sne .L| ≤ B * (|m.sne .L - p .L| / (m.b .L + m.c .L)) := by
    rw [abs_sub_comm (p .L), mul_div_assoc']
    have hmul : |m.sne .L - p .L| ≤
        (B / (m.b .L + m.c .L)) * |m.sne .L - p .L| :=
      le_mul_of_one_le_left (abs_nonneg _) ((one_le_div hL).mpr (le_max_right _ _))
    linarith [show B * |m.sne .L - p .L| / (m.b .L + m.c .L) =
      (B / (m.b .L + m.c .L)) * |m.sne .L - p .L| from by ring]
  have hnorm_le_l1 : ‖p - m.sne‖ ≤ |p .H - m.sne .H| + |p .L - m.sne .L| := by
    have hsq : ‖p - m.sne‖ ^ 2 ≤
        (|p .H - m.sne .H| + |p .L - m.sne .L|) ^ 2 := by
      rw [priceVec_sub_norm_sq]
      nlinarith [abs_nonneg (p .H - m.sne .H), abs_nonneg (p .L - m.sne .L),
        sq_abs (p .H - m.sne .H), sq_abs (p .L - m.sne .L)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  rw [weightedL1Dist_def]
  linarith

/-- Quadrant $N_1 = \{ \mathbf{p} \in \mathcal{P}^2 \mid p_H > p_H^{\star\star} \text{ and }
p_L \ge p_L^{\star\star} \}$. -/
@[expose] def InQuad₁ (p : PriceVec) : Prop :=
  p ∈ m.priceBox ∧ m.sne .H < p .H ∧ m.sne .L ≤ p .L

/-- Quadrant $N_2 = \{ \mathbf{p} \in \mathcal{P}^2 \mid p_H \le p_H^{\star\star} \text{ and }
p_L > p_L^{\star\star} \}$. -/
@[expose] def InQuad₂ (p : PriceVec) : Prop :=
  p ∈ m.priceBox ∧ p .H ≤ m.sne .H ∧ m.sne .L < p .L

/-- Quadrant $N_3 = \{ \mathbf{p} \in \mathcal{P}^2 \mid p_H < p_H^{\star\star} \text{ and }
p_L \le p_L^{\star\star} \}$. -/
@[expose] def InQuad₃ (p : PriceVec) : Prop :=
  p ∈ m.priceBox ∧ p .H < m.sne .H ∧ p .L ≤ m.sne .L

/-- Quadrant $N_4 = \{ \mathbf{p} \in \mathcal{P}^2 \mid p_H \ge p_H^{\star\star} \text{ and }
p_L < p_L^{\star\star} \}$. -/
@[expose] def InQuad₄ (p : PriceVec) : Prop :=
  p ∈ m.priceBox ∧ m.sne .H ≤ p .H ∧ p .L < m.sne .L

/-- Every $\mathbf{p} \in \mathcal{P}^2 \setminus \{\mathbf{p}^{\star\star}\}$ belongs to one of
the four quadrants $N_1, N_2, N_3, N_4$. -/
theorem mem_quadrants_of_ne {p : PriceVec}
    (hp : p ∈ m.priceBox) (hne : p ≠ m.sne) :
    m.InQuad₁ p ∨ m.InQuad₂ p ∨ m.InQuad₃ p ∨ m.InQuad₄ p := by
  rcases lt_trichotomy (p .H) (m.sne .H) with hHlt | hHeq | hHgt
  · rcases le_or_gt (p .L) (m.sne .L) with hLle | hLgt
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hHlt, hLle⟩))
    · exact Or.inr (Or.inl ⟨hp, hHlt.le, hLgt⟩)
  · rcases lt_trichotomy (p .L) (m.sne .L) with hLlt | hLeq | hLgt
    · exact Or.inr (Or.inr (Or.inr ⟨hp, hHeq.symm.le, hLlt⟩))
    · exact absurd (priceVec_ext hHeq hLeq) hne
    · exact Or.inr (Or.inl ⟨hp, hHeq.le, hLgt⟩)
  · rcases le_or_gt (m.sne .L) (p .L) with hLge | hLlt
    · exact Or.inl ⟨hp, hHgt, hLge⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hp, hHgt.le, hLlt⟩))

/-- Sign-adjusted scaled gradient
$\widehat{G}_i(\mathbf{p}) = \mathrm{sign}(p_i^{\star\star} - p_i) G_i(\mathbf{p}, \mathbf{p})$. -/
noncomputable def signGrad (i : Firm) (p : PriceVec) : ℝ :=
  Real.sign (m.sne i - p i) * m.scaledGrad i p p

/-- Definitional equality for `signGrad`. -/
theorem signGrad_def (i : Firm) (p : PriceVec) :
    m.signGrad i p = Real.sign (m.sne i - p i) * m.scaledGrad i p p := by
  rfl

/-- Gradient-based Lyapunov function:
$$\mathcal{G}(\mathbf{p}) := \mathrm{sign}(p_H^{\star\star} - p_H) G_H(\mathbf{p}, \mathbf{p}) +
  \mathrm{sign}(p_L^{\star\star} - p_L) G_L(\mathbf{p}, \mathbf{p}) =
  \widehat{G}_H(\mathbf{p}) + \widehat{G}_L(\mathbf{p}).$$ -/
noncomputable def lyapG (p : PriceVec) : ℝ :=
  m.signGrad .H p + m.signGrad .L p

/-- Definitional equality for `lyapG`. -/
theorem lyapG_def (p : PriceVec) :
    m.lyapG p = m.signGrad .H p + m.signGrad .L p := by
  rfl

/-- Symmetric form `lyapG = signGrad i + signGrad i.other`. -/
theorem lyapG_eq_self_add_other (i : Firm) (p : PriceVec) :
    m.lyapG p = m.signGrad i p + m.signGrad i.other p := by
  rw [lyapG_def]
  cases i <;> simp [add_comm]

/-- Local quadratic Lyapunov function:
$$\mathcal{H}(\mathbf{p}) := (b_H + c_H) G_H(\mathbf{p}, \mathbf{p}) (p_H^{\star\star} - p_H) +
  (b_L + c_L) G_L(\mathbf{p}, \mathbf{p}) (p_L^{\star\star} - p_L).$$ -/
noncomputable def lyapH (p : PriceVec) : ℝ :=
  (m.b .H + m.c .H) * m.scaledGrad .H p p * (m.sne .H - p .H) +
    (m.b .L + m.c .L) * m.scaledGrad .L p p * (m.sne .L - p .L)

/-- Definitional equality for `lyapH`. -/
theorem lyapH_def (p : PriceVec) :
    m.lyapH p =
      (m.b .H + m.c .H) * m.scaledGrad .H p p * (m.sne .H - p .H) +
        (m.b .L + m.c .L) * m.scaledGrad .L p p * (m.sne .L - p .L) := by
  rfl

@[simp]
theorem lyapH_sne :
    m.lyapH m.sne = 0 := by
  simp [lyapH_def]

@[simp]
theorem swap_weightedL1Dist (p : PriceVec) :
    m.swap.weightedL1Dist (swapVec p) = m.weightedL1Dist p := by
  simp [weightedL1Dist_def, add_comm]

@[simp]
theorem swap_signGrad (i : Firm) (p : PriceVec) :
    m.swap.signGrad i (swapVec p) = m.signGrad i.other p := by
  simp [signGrad_def]

@[simp]
theorem swap_lyapG (p : PriceVec) :
    m.swap.lyapG (swapVec p) = m.lyapG p := by
  rw [lyapG_def, lyapG_def, m.swap_signGrad .H p, m.swap_signGrad .L p]
  simp [add_comm]

@[simp]
theorem swap_lyapH (p : PriceVec) :
    m.swap.lyapH (swapVec p) = m.lyapH p := by
  simp [lyapH_def, add_comm]

end DefinitionsAndQuadrants

section LemmaGhat

variable (m : DuopolyMarket)

/-- Along equal price and reference price $\mathbf{p} \in (0, \infty)^2$,
$G_i(\mathbf{p}, \mathbf{p})$ is strictly decreasing in $p_i$. -/
theorem scaledGrad_self_strictAnti_self (i : Firm) {p q : PriceVec}
    (hp : 0 < p i) (hother : p i.other = q i.other) (hlt : p i < q i) :
    m.scaledGrad i q q < m.scaledGrad i p p := by
  simp only [scaledGrad_apply, demand_def, utility_self, hother]
  have hβi : 0 < m.b i + m.c i := m.beta_pos i
  have hbi : 0 < m.b i := m.hb i
  have hinv : 1 / ((m.b i + m.c i) * q i) < 1 / ((m.b i + m.c i) * p i) :=
    one_div_lt_one_div_of_lt (mul_pos hβi hp) (mul_lt_mul_of_pos_left hlt hβi)
  set C := 1 + Real.exp (m.a i.other - m.b i.other * q i.other)
  have hC : 0 < C := by positivity
  have hexp_lt : Real.exp (m.a i - m.b i * q i) < Real.exp (m.a i - m.b i * p i) := by
    rw [Real.exp_lt_exp]
    have hmul : m.b i * p i < m.b i * q i := mul_lt_mul_of_pos_left hlt hbi
    linarith
  have hfrac :
      Real.exp (m.a i - m.b i * q i) / (C + Real.exp (m.a i - m.b i * q i)) <
      Real.exp (m.a i - m.b i * p i) / (C + Real.exp (m.a i - m.b i * p i)) := by
    have h1 : C / (C + Real.exp (m.a i - m.b i * p i)) <
        C / (C + Real.exp (m.a i - m.b i * q i)) :=
      div_lt_div_of_pos_left hC (by positivity) (by linarith)
    have hp_eq : Real.exp (m.a i - m.b i * p i) / (C + Real.exp (m.a i - m.b i * p i)) =
        1 - C / (C + Real.exp (m.a i - m.b i * p i)) := by
      have hd : C + Real.exp (m.a i - m.b i * p i) ≠ 0 := by positivity
      field_simp [hd]
      ring
    have hq_eq : Real.exp (m.a i - m.b i * q i) / (C + Real.exp (m.a i - m.b i * q i)) =
        1 - C / (C + Real.exp (m.a i - m.b i * q i)) := by
      have hd : C + Real.exp (m.a i - m.b i * q i) ≠ 0 := by positivity
      field_simp [hd]
      ring
    linarith
  have hcomm_p : 1 + Real.exp (m.a i - m.b i * p i) +
      Real.exp (m.a i.other - m.b i.other * q i.other) =
      C + Real.exp (m.a i - m.b i * p i) := by
    simp only [C]
    ring
  have hcomm_q : 1 + Real.exp (m.a i - m.b i * q i) +
      Real.exp (m.a i.other - m.b i.other * q i.other) =
      C + Real.exp (m.a i - m.b i * q i) := by
    simp only [C]
    ring
  rw [hcomm_p, hcomm_q]
  linarith

/-- Along equal price and reference price $\mathbf{p} \in (0, \infty)^2$,
$G_i(\mathbf{p}, \mathbf{p})$ is strictly increasing in competitor price $p_{-i}$. -/
theorem scaledGrad_self_strictMono_other (i : Firm) {p q : PriceVec}
    (hself : p i = q i) (hlt : p i.other < q i.other) :
    m.scaledGrad i p p < m.scaledGrad i q q := by
  simp only [scaledGrad_apply, demand_def, utility_self, hself]
  have hbo : 0 < m.b i.other := m.hb i.other
  have hexp_lt : Real.exp (m.a i.other - m.b i.other * q i.other) <
      Real.exp (m.a i.other - m.b i.other * p i.other) := by
    rw [Real.exp_lt_exp]
    have hmul : m.b i.other * p i.other < m.b i.other * q i.other :=
      mul_lt_mul_of_pos_left hlt hbo
    linarith
  have hdiv :
      Real.exp (m.a i - m.b i * q i) /
        (1 + Real.exp (m.a i - m.b i * q i) + Real.exp (m.a i.other - m.b i.other * p i.other)) <
      Real.exp (m.a i - m.b i * q i) /
        (1 + Real.exp (m.a i - m.b i * q i) + Real.exp (m.a i.other - m.b i.other * q i.other)) :=
    div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) (by linarith)
  linarith

/-- On the strict same side of $p_i^{\star\star}$ (or when $p_i = q_i$), $\widehat{G}_i(\mathbf{p})$
is non-decreasing in $|p_i^{\star\star} - p_i|$ with competitor price $p_{-i}$ held fixed. -/
theorem signGrad_mono_self (i : Firm) {p q : PriceVec}
    (hp : 0 < p i) (hq : 0 < q i) (hother : p i.other = q i.other)
    (hsame : p i = q i ∨ 0 < (m.sne i - p i) * (m.sne i - q i))
    (habs : |m.sne i - p i| ≤ |m.sne i - q i|) :
    m.signGrad i p ≤ m.signGrad i q := by
  rcases hsame with heq | hpos_prod
  · have hpq : p = q := by
      ext j
      rcases Firm.eq_or_eq_other j i with rfl | rfl <;> assumption
    rw [hpq]
  · simp only [signGrad_def]
    have hp_ne : m.sne i - p i ≠ 0 := fun h ↦ by simp [h] at hpos_prod
    have hq_ne : m.sne i - q i ≠ 0 := fun h ↦ by simp [h] at hpos_prod
    rcases lt_or_gt_of_ne hp_ne with hneg | hpos
    · have hq_neg : m.sne i - q i < 0 := by
        by_contra hq_nonneg
        push Not at hq_nonneg
        nlinarith
      have hp_le_q : p i ≤ q i := by
        have h1 : |m.sne i - p i| = p i - m.sne i := (abs_of_neg hneg).trans (by ring)
        have h2 : |m.sne i - q i| = q i - m.sne i :=
          (abs_of_neg hq_neg).trans (by ring)
        linarith
      rw [Real.sign_of_neg hneg, Real.sign_of_neg hq_neg]
      rcases eq_or_lt_of_le hp_le_q with heq | hlt
      · have hpq : p = q := by
          ext j
          rcases Firm.eq_or_eq_other j i with rfl | rfl <;> assumption
        rw [hpq]
      · have hgrad := m.scaledGrad_self_strictAnti_self i hp hother hlt
        linarith
    · have hq_pos : 0 < m.sne i - q i := by
        by_contra hq_nonpos
        push Not at hq_nonpos
        nlinarith
      have hq_le_p : q i ≤ p i := by
        have h1 : |m.sne i - p i| = m.sne i - p i := abs_of_pos hpos
        have h2 : |m.sne i - q i| = m.sne i - q i := abs_of_pos hq_pos
        linarith
      rw [Real.sign_of_pos hpos, Real.sign_of_pos hq_pos]
      rcases eq_or_lt_of_le hq_le_p with heq | hlt
      · have hpq : p = q := by
          ext j
          rcases Firm.eq_or_eq_other j i with rfl | rfl <;> simp [heq, hother]
        rw [hpq]
      · have hgrad := m.scaledGrad_self_strictAnti_self i hq hother.symm hlt
        linarith

private theorem signGrad_anti_other_of_quad13_H {p q : PriceVec}
    (hp13 : m.InQuad₁ p ∨ m.InQuad₃ p)
    (hq13 : m.InQuad₁ q ∨ m.InQuad₃ q)
    (hself : p .H = q .H)
    (habs : |m.sne .L - p .L| ≤ |m.sne .L - q .L|) :
    m.signGrad .H q ≤ m.signGrad .H p := by
  simp only [signGrad_def]
  rcases hp13 with ⟨_, hpH, hpL⟩ | ⟨_, hpH, hpL⟩ <;> rcases hq13 with ⟨_, hqH, hqL⟩ | ⟨_, hqH, hqL⟩
  · have hs : m.sne .H - p .H < 0 := sub_lt_zero.mpr hpH
    have hsq : m.sne .H - q .H < 0 := by linarith
    have hL_le : p .L ≤ q .L := by
      have h1 : |m.sne .L - p .L| = p .L - m.sne .L := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpL)]
      have h2 : |m.sne .L - q .L| = q .L - m.sne .L := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqL)]
      linarith
    rw [Real.sign_of_neg hs, Real.sign_of_neg hsq]
    rcases eq_or_lt_of_le hL_le with heq | hlt
    · have hpq : p = q := priceVec_ext hself heq
      rw [hpq]
    · have hgrad := m.scaledGrad_self_strictMono_other .H hself hlt
      linarith
  · exact absurd hqH (by linarith)
  · exact absurd hpH (by linarith)
  · have hs : 0 < m.sne .H - p .H := sub_pos.mpr hpH
    have hsq : 0 < m.sne .H - q .H := by linarith
    have hL_ge : q .L ≤ p .L := by
      have h1 : |m.sne .L - p .L| = m.sne .L - p .L :=
        abs_of_nonneg (sub_nonneg.mpr hpL)
      have h2 : |m.sne .L - q .L| = m.sne .L - q .L :=
        abs_of_nonneg (sub_nonneg.mpr hqL)
      linarith
    rw [Real.sign_of_pos hs, Real.sign_of_pos hsq]
    rcases eq_or_lt_of_le hL_ge with heq | hlt
    · have hpq : p = q := priceVec_ext hself heq.symm
      rw [hpq]
    · have hgrad := m.scaledGrad_self_strictMono_other .H hself.symm hlt
      linarith

private theorem signGrad_anti_other_of_quad13_L {p q : PriceVec}
    (hp13 : m.InQuad₁ p ∨ m.InQuad₃ p)
    (hq13 : m.InQuad₁ q ∨ m.InQuad₃ q)
    (hself : p .L = q .L)
    (habs : |m.sne .H - p .H| ≤ |m.sne .H - q .H|) :
    m.signGrad .L q ≤ m.signGrad .L p := by
  simp only [signGrad_def]
  rcases hp13 with ⟨_, hpH, hpL⟩ | ⟨_, hpH, hpL⟩ <;> rcases hq13 with ⟨_, hqH, hqL⟩ | ⟨_, hqH, hqL⟩
  · rcases eq_or_lt_of_le hpL with heqL | hltL
    · have hqL_eq : q .L = m.sne .L := by rw [← hself]; exact heqL.symm
      simp [heqL, hqL_eq]
    · have hs : m.sne .L - p .L < 0 := sub_lt_zero.mpr hltL
      have hsq : m.sne .L - q .L < 0 := by linarith
      have hH_le : p .H ≤ q .H := by
        have h1 : |m.sne .H - p .H| = p .H - m.sne .H := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hpH)]
        have h2 : |m.sne .H - q .H| = q .H - m.sne .H := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqH)]
        linarith
      rw [Real.sign_of_neg hs, Real.sign_of_neg hsq]
      rcases eq_or_lt_of_le hH_le with heq | hlt
      · have hpq : p = q := priceVec_ext heq hself
        rw [hpq]
      · have hgrad := m.scaledGrad_self_strictMono_other .L hself hlt
        linarith
  · rcases eq_or_lt_of_le hpL with heqL | hltL
    · have hqL_eq : q .L = m.sne .L := by rw [← hself]; exact heqL.symm
      have hp_zero : m.sne .L - p .L = 0 := by linarith
      have hq_zero : m.sne .L - q .L = 0 := by linarith
      simp [hp_zero, hq_zero]
    · linarith
  · rcases eq_or_lt_of_le hqL with heqL | hltL
    · have hpL_eq : p .L = m.sne .L := by rw [hself]; exact heqL.symm
      have hp_zero : m.sne .L - p .L = 0 := by linarith
      have hq_zero : m.sne .L - q .L = 0 := by linarith
      simp [hp_zero, hq_zero]
    · linarith
  · rcases eq_or_lt_of_le hpL with heqL | hltL
    · have hqL_eq : q .L = m.sne .L := by rw [← hself]; exact heqL
      have hp_zero : m.sne .L - p .L = 0 := by linarith
      have hq_zero : m.sne .L - q .L = 0 := by linarith
      simp [hp_zero, hq_zero]
    · have hs : 0 < m.sne .L - p .L := sub_pos.mpr hltL
      have hsq : 0 < m.sne .L - q .L := by linarith
      have hH_ge : q .H ≤ p .H := by
        have h1 : |m.sne .H - p .H| = m.sne .H - p .H :=
          abs_of_pos (sub_pos.mpr hpH)
        have h2 : |m.sne .H - q .H| = m.sne .H - q .H :=
          abs_of_pos (sub_pos.mpr hqH)
        linarith
      rw [Real.sign_of_pos hs, Real.sign_of_pos hsq]
      rcases eq_or_lt_of_le hH_ge with heq | hlt
      · have hpq : p = q := priceVec_ext heq.symm hself
        rw [hpq]
      · have hgrad := m.scaledGrad_self_strictMono_other .L hself.symm hlt
        linarith

/-- When $\mathbf{p}, \mathbf{q}$ both lie in $N_1 \cup N_3$ with $p_i = q_i$, $\widehat{G}_i$ is
non-increasing as $|p_{-i}^{\star\star} - p_{-i}|$ increases. -/
theorem signGrad_anti_other_of_quad13 (i : Firm) {p q : PriceVec}
    (hp13 : m.InQuad₁ p ∨ m.InQuad₃ p)
    (hq13 : m.InQuad₁ q ∨ m.InQuad₃ q)
    (hself : p i = q i)
    (habs : |m.sne i.other - p i.other| ≤ |m.sne i.other - q i.other|) :
    m.signGrad i q ≤ m.signGrad i p := by
  cases i
  · exact m.signGrad_anti_other_of_quad13_H hp13 hq13 hself habs
  · exact m.signGrad_anti_other_of_quad13_L hp13 hq13 hself habs

private theorem signGrad_mono_other_of_quad24_H {p q : PriceVec}
    (hp24 : m.InQuad₂ p ∨ m.InQuad₄ p)
    (hq24 : m.InQuad₂ q ∨ m.InQuad₄ q)
    (hself : p .H = q .H)
    (habs : |m.sne .L - p .L| ≤ |m.sne .L - q .L|) :
    m.signGrad .H p ≤ m.signGrad .H q := by
  simp only [signGrad_def]
  rcases hp24 with ⟨_, hpH, hpL⟩ | ⟨_, hpH, hpL⟩ <;> rcases hq24 with ⟨_, hqH, hqL⟩ | ⟨_, hqH, hqL⟩
  · rcases eq_or_lt_of_le hpH with heqH | hltH
    · have hqH_eq : q .H = m.sne .H := by rw [← hself]; exact heqH
      simp [heqH, hqH_eq]
    · have hs : 0 < m.sne .H - p .H := sub_pos.mpr hltH
      have hsq : 0 < m.sne .H - q .H := by linarith
      have hL_le : p .L ≤ q .L := by
        have h1 : |m.sne .L - p .L| = p .L - m.sne .L := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hpL)]
        have h2 : |m.sne .L - q .L| = q .L - m.sne .L := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hqL)]
        linarith
      rw [Real.sign_of_pos hs, Real.sign_of_pos hsq]
      rcases eq_or_lt_of_le hL_le with heq | hlt
      · have hpq : p = q := priceVec_ext hself heq
        rw [hpq]
      · have hgrad := m.scaledGrad_self_strictMono_other .H hself hlt
        linarith
  · rcases eq_or_lt_of_le hpH with heqH | hltH
    · have hqH_eq : q .H = m.sne .H := by rw [← hself]; exact heqH
      have hp_zero : m.sne .H - p .H = 0 := by linarith
      have hq_zero : m.sne .H - q .H = 0 := by linarith
      simp [hp_zero, hq_zero]
    · linarith
  · rcases eq_or_lt_of_le hqH with heqH | hltH
    · have hpH_eq : p .H = m.sne .H := by rw [hself]; exact heqH
      have hp_zero : m.sne .H - p .H = 0 := by linarith
      have hq_zero : m.sne .H - q .H = 0 := by linarith
      simp [hp_zero, hq_zero]
    · linarith
  · rcases eq_or_lt_of_le hpH with hHeq | hHgt
    · have hqH_eq : q .H = m.sne .H := by rw [← hself]; exact hHeq.symm
      simp [hHeq, hqH_eq]
    · have hs : m.sne .H - p .H < 0 := sub_lt_zero.mpr hHgt
      have hsq : m.sne .H - q .H < 0 := by linarith
      have hL_ge : q .L ≤ p .L := by
        have h1 : |m.sne .L - p .L| = m.sne .L - p .L :=
          abs_of_pos (sub_pos.mpr hpL)
        have h2 : |m.sne .L - q .L| = m.sne .L - q .L :=
          abs_of_pos (sub_pos.mpr hqL)
        linarith
      rw [Real.sign_of_neg hs, Real.sign_of_neg hsq]
      rcases eq_or_lt_of_le hL_ge with heq | hlt
      · have hpq : p = q := priceVec_ext hself heq.symm
        rw [hpq]
      · have hgrad := m.scaledGrad_self_strictMono_other .H hself.symm hlt
        linarith

private theorem signGrad_mono_other_of_quad24_L {p q : PriceVec}
    (hp24 : m.InQuad₂ p ∨ m.InQuad₄ p)
    (hq24 : m.InQuad₂ q ∨ m.InQuad₄ q)
    (hself : p .L = q .L)
    (habs : |m.sne .H - p .H| ≤ |m.sne .H - q .H|) :
    m.signGrad .L p ≤ m.signGrad .L q := by
  simp only [signGrad_def]
  rcases hp24 with ⟨_, hpH, hpL⟩ | ⟨_, hpH, hpL⟩ <;> rcases hq24 with ⟨_, hqH, hqL⟩ | ⟨_, hqH, hqL⟩
  · have hs : m.sne .L - p .L < 0 := sub_lt_zero.mpr hpL
    have hsq : m.sne .L - q .L < 0 := by linarith
    have hH_ge : q .H ≤ p .H := by
      have h1 : |m.sne .H - p .H| = m.sne .H - p .H :=
        abs_of_nonneg (sub_nonneg.mpr hpH)
      have h2 : |m.sne .H - q .H| = m.sne .H - q .H :=
        abs_of_nonneg (sub_nonneg.mpr hqH)
      linarith
    rw [Real.sign_of_neg hs, Real.sign_of_neg hsq]
    rcases eq_or_lt_of_le hH_ge with heq | hlt
    · have hpq : p = q := priceVec_ext heq.symm hself
      rw [hpq]
    · have hgrad := m.scaledGrad_self_strictMono_other .L hself.symm hlt
      linarith
  · exact absurd hqL (by linarith)
  · exact absurd hpL (by linarith)
  · have hs : 0 < m.sne .L - p .L := sub_pos.mpr hpL
    have hsq : 0 < m.sne .L - q .L := by linarith
    have hH_le : p .H ≤ q .H := by
      have h1 : |m.sne .H - p .H| = p .H - m.sne .H := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpH)]
      have h2 : |m.sne .H - q .H| = q .H - m.sne .H := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hqH)]
      linarith
    rw [Real.sign_of_pos hs, Real.sign_of_pos hsq]
    rcases eq_or_lt_of_le hH_le with heq | hlt
    · have hpq : p = q := priceVec_ext heq hself
      rw [hpq]
    · have hgrad := m.scaledGrad_self_strictMono_other .L hself hlt
      linarith

/-- When $\mathbf{p}, \mathbf{q}$ both lie in $N_2 \cup N_4$ with $p_i = q_i$, $\widehat{G}_i$ is
non-decreasing as $|p_{-i}^{\star\star} - p_{-i}|$ increases. -/
theorem signGrad_mono_other_of_quad24 (i : Firm) {p q : PriceVec}
    (hp24 : m.InQuad₂ p ∨ m.InQuad₄ p)
    (hq24 : m.InQuad₂ q ∨ m.InQuad₄ q)
    (hself : p i = q i)
    (habs : |m.sne i.other - p i.other| ≤ |m.sne i.other - q i.other|) :
    m.signGrad i p ≤ m.signGrad i q := by
  cases i
  · exact m.signGrad_mono_other_of_quad24_H hp24 hq24 hself habs
  · exact m.signGrad_mono_other_of_quad24_L hp24 hq24 hself habs

end LemmaGhat

section LemmaGradientBased

variable (m : DuopolyMarket)

private theorem quad_diag_lyapG_helper {p : PriceVec} (hpH : 0 < p .H) (hpL : 0 < p .L)
    {q : PriceVec}
    (hleH : p .H ≤ q .H) (hleL : p .L ≤ q .L) (hlt : p .H < q .H ∨ p .L < q .L) :
    -(1 / ((m.b .H + m.c .H) * p .H)) - 1 / ((m.b .L + m.c .L) * p .L) +
        m.noPurchaseProb p p + 1 <
      -(1 / ((m.b .H + m.c .H) * q .H)) - 1 / ((m.b .L + m.c .L) * q .L) +
        m.noPurchaseProb q q + 1 := by
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
  have hinvH : -(1 / ((m.b .H + m.c .H) * p .H)) ≤ -(1 / ((m.b .H + m.c .H) * q .H)) := by
    have h := one_div_le_one_div_of_le (mul_pos hβH hpH) (mul_le_mul_of_nonneg_left hleH hβH.le)
    linarith
  have hinvL : -(1 / ((m.b .L + m.c .L) * p .L)) ≤ -(1 / ((m.b .L + m.c .L) * q .L)) := by
    have h := one_div_le_one_div_of_le (mul_pos hβL hpL) (mul_le_mul_of_nonneg_left hleL hβL.le)
    linarith
  have hexpH : Real.exp (m.a .H - m.b .H * q .H) ≤ Real.exp (m.a .H - m.b .H * p .H) := by
    rw [Real.exp_le_exp]
    nlinarith [(m.hb .H).le]
  have hexpL : Real.exp (m.a .L - m.b .L * q .L) ≤ Real.exp (m.a .L - m.b .L * p .L) := by
    rw [Real.exp_le_exp]
    nlinarith [(m.hb .L).le]
  have hd0 : m.noPurchaseProb p p ≤ m.noPurchaseProb q q := by
    rw [noPurchaseProb_eq, noPurchaseProb_eq, utility_self, utility_self, utility_self,
      utility_self]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  rcases hlt with hH | hL
  · have hstrict : -(1 / ((m.b .H + m.c .H) * p .H)) < -(1 / ((m.b .H + m.c .H) * q .H)) := by
      have h := one_div_lt_one_div_of_lt (mul_pos hβH hpH) (mul_lt_mul_of_pos_left hH hβH)
      linarith
    linarith
  · have hstrict : -(1 / ((m.b .L + m.c .L) * p .L)) < -(1 / ((m.b .L + m.c .L) * q .L)) := by
      have h := one_div_lt_one_div_of_lt (mul_pos hβL hpL) (mul_lt_mul_of_pos_left hL hβL)
      linarith
    linarith

private theorem lyapG_pos_of_quad1 {p : PriceVec}
    (hp1 : m.InQuad₁ p) : 0 < m.lyapG p := by
  rcases hp1 with ⟨_, hH, hL⟩
  have hsneH_pos : 0 < m.sne .H := m.sne_pos .H
  have hsneL_pos : 0 < m.sne .L := m.sne_pos .L
  have hsH : m.sne .H - p .H < 0 := sub_lt_zero.mpr hH
  have h1 : -(1 / ((m.b .H + m.c .H) * m.sne .H)) -
      1 / ((m.b .L + m.c .L) * m.sne .L) + m.noPurchaseProb m.sne m.sne + 1 =
      0 := by
    have gH := m.scaledGrad_sne .H
    have gL := m.scaledGrad_sne .L
    simp only [scaledGrad_apply] at gH gL
    rw [noPurchaseProb_def]
    linarith
  have hlt := m.quad_diag_lyapG_helper hsneH_pos hsneL_pos hH.le hL (Or.inl hH)
  have hsum :
      -(1 / ((m.b .H + m.c .H) * p .H)) - 1 / ((m.b .L + m.c .L) * p .L) +
        m.noPurchaseProb p p + 1 =
      -m.scaledGrad .H p p - m.scaledGrad .L p p := by
    simp only [scaledGrad_apply, noPurchaseProb_def]
    ring
  rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_neg hsH]
  rcases eq_or_lt_of_le hL with hLeq | hLgt
  · have hL0 : m.sne .L - p .L = 0 := by linarith
    rw [hL0, Real.sign_zero, zero_mul, add_zero]
    have hgradL_pos : 0 < m.scaledGrad .L p p := by
      have hsneL := m.scaledGrad_sne .L
      have hlt_other := m.scaledGrad_self_strictMono_other .L
        (p := m.sne) (q := p) hLeq (by simpa using hH)
      linarith
    linarith
  · rw [Real.sign_of_neg (sub_lt_zero.mpr hLgt)]
    linarith

private theorem lyapG_pos_of_quad2 {p : PriceVec}
    (hp2 : m.InQuad₂ p) : 0 < m.lyapG p := by
  rcases hp2 with ⟨hpbox, hH, hL⟩
  have hpH_pos : 0 < p .H := m.coord_pos_of_mem_priceBox hpbox .H
  have hsneL_pos : 0 < m.sne .L := m.sne_pos .L
  have hβH : 0 < m.b .H + m.c .H := m.beta_pos .H
  have hβL : 0 < m.b .L + m.c .L := m.beta_pos .L
  have hdiff :
      m.scaledGrad .H m.sne m.sne - m.scaledGrad .L m.sne m.sne <
        m.scaledGrad .H p p - m.scaledGrad .L p p := by
    simp only [scaledGrad_apply, demand_def, utility_self, Firm.other_H, Firm.other_L]
    have hinvH : 1 / ((m.b .H + m.c .H) * m.sne .H) ≤ 1 / ((m.b .H + m.c .H) * p .H) :=
      one_div_le_one_div_of_le (mul_pos hβH hpH_pos) (mul_le_mul_of_nonneg_left hH hβH.le)
    have hinvL : -(1 / ((m.b .L + m.c .L) * m.sne .L)) <
        -(1 / ((m.b .L + m.c .L) * p .L)) := by
      have h := one_div_lt_one_div_of_lt (mul_pos hβL hsneL_pos) (mul_lt_mul_of_pos_left hL hβL)
      linarith
    set EHp := Real.exp (m.a .H - m.b .H * p .H)
    set EHs := Real.exp (m.a .H - m.b .H * m.sne .H)
    set ELp := Real.exp (m.a .L - m.b .L * p .L)
    set ELs := Real.exp (m.a .L - m.b .L * m.sne .L)
    have hEH : EHs ≤ EHp := by
      rw [Real.exp_le_exp]
      nlinarith [(m.hb .H).le]
    have hEL : ELp < ELs := by
      rw [Real.exp_lt_exp]
      linarith [mul_lt_mul_of_pos_left hL (m.hb .L)]
    have hdH : EHs / (1 + EHs + ELs) < EHp / (1 + EHp + ELp) := by
      have h1 : EHs / (1 + EHs + ELs) < EHs / (1 + EHs + ELp) :=
        div_lt_div_of_pos_left (Real.exp_pos _) (by positivity) (by linarith)
      have h2 : EHs / (1 + EHs + ELp) ≤ EHp / (1 + EHp + ELp) := by
        have hx : EHs / (1 + EHs + ELp) = 1 - (1 + ELp) / ((1 + ELp) + EHs) := by
          have hd : 1 + EHs + ELp ≠ 0 := by positivity
          have hd' : (1 + ELp) + EHs ≠ 0 := by positivity
          field_simp [hd, hd']
          ring
        have hy : EHp / (1 + EHp + ELp) = 1 - (1 + ELp) / ((1 + ELp) + EHp) := by
          have hd : 1 + EHp + ELp ≠ 0 := by positivity
          have hd' : (1 + ELp) + EHp ≠ 0 := by positivity
          field_simp [hd, hd']
          ring
        rw [hx, hy]
        have hd_le : (1 + ELp) / ((1 + ELp) + EHp) ≤ (1 + ELp) / ((1 + ELp) + EHs) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        linarith
      exact lt_of_lt_of_le h1 h2
    have hdL : ELp / (1 + ELp + EHp) < ELs / (1 + ELs + EHs) := by
      have h1 : ELp / (1 + ELp + EHp) ≤ ELp / (1 + ELp + EHs) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
      have h2 : ELp / (1 + ELp + EHs) < ELs / (1 + ELs + EHs) := by
        have hx : ELp / (1 + ELp + EHs) = 1 - (1 + EHs) / ((1 + EHs) + ELp) := by
          have hd : 1 + ELp + EHs ≠ 0 := by positivity
          have hd' : (1 + EHs) + ELp ≠ 0 := by positivity
          field_simp [hd, hd']
          ring
        have hy : ELs / (1 + ELs + EHs) = 1 - (1 + EHs) / ((1 + EHs) + ELs) := by
          have hd : 1 + ELs + EHs ≠ 0 := by positivity
          have hd' : (1 + EHs) + ELs ≠ 0 := by positivity
          field_simp [hd, hd']
          ring
        rw [hx, hy]
        have hd_lt : (1 + EHs) / ((1 + EHs) + ELs) < (1 + EHs) / ((1 + EHs) + ELp) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
        linarith
      exact lt_of_le_of_lt h1 h2
    linarith
  have hsne0 : m.scaledGrad .H m.sne m.sne - m.scaledGrad .L m.sne m.sne = 0 := by
    rw [m.scaledGrad_sne .H, m.scaledGrad_sne .L, sub_zero]
  have hsL : m.sne .L - p .L < 0 := sub_lt_zero.mpr hL
  rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_neg hsL]
  rcases eq_or_lt_of_le hH with hHeq | hHlt
  · have hH0 : m.sne .H - p .H = 0 := by linarith
    rw [hH0, Real.sign_zero, zero_mul, zero_add]
    have hgradL_neg : m.scaledGrad .L p p < 0 := by
      have hsneL := m.scaledGrad_sne .L
      have hlt_self := m.scaledGrad_self_strictAnti_self .L hsneL_pos
        (by simpa using hHeq.symm) hL
      linarith
    linarith
  · rw [Real.sign_of_pos (sub_pos.mpr hHlt)]
    linarith

private theorem lyapG_pos_of_quad3 {p : PriceVec}
    (hp3 : m.InQuad₃ p) : 0 < m.lyapG p := by
  rcases hp3 with ⟨hpbox, hH, hL⟩
  have hpH_pos : 0 < p .H := m.coord_pos_of_mem_priceBox hpbox .H
  have hpL_pos : 0 < p .L := m.coord_pos_of_mem_priceBox hpbox .L
  have hlt_sum := m.quad_diag_lyapG_helper hpH_pos hpL_pos hH.le hL (Or.inl hH)
  have hsne0 :
      -(1 / ((m.b .H + m.c .H) * m.sne .H)) - 1 / ((m.b .L + m.c .L) * m.sne .L) +
        m.noPurchaseProb m.sne m.sne + 1 = 0 := by
    have gH := m.scaledGrad_sne .H
    have gL := m.scaledGrad_sne .L
    simp only [scaledGrad_apply] at gH gL
    rw [noPurchaseProb_def]
    linarith
  have hsum :
      m.scaledGrad .H p p + m.scaledGrad .L p p =
        -(-(1 / ((m.b .H + m.c .H) * p .H)) - 1 / ((m.b .L + m.c .L) * p .L) +
          m.noPurchaseProb p p + 1) := by
    simp only [scaledGrad_apply, noPurchaseProb_def]
    ring
  have hsH : 0 < m.sne .H - p .H := sub_pos.mpr hH
  rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_pos hsH]
  rcases eq_or_lt_of_le hL with hLeq | hLlt
  · have hL0 : m.sne .L - p .L = 0 := by linarith
    rw [hL0, Real.sign_zero, zero_mul, add_zero]
    have hgradL_neg : m.scaledGrad .L p p < 0 := by
      have hsneL := m.scaledGrad_sne .L
      have hlt_other := m.scaledGrad_self_strictMono_other .L
        (p := p) (q := m.sne) hLeq (by simpa using hH)
      linarith
    linarith
  · rw [Real.sign_of_pos (sub_pos.mpr hLlt)]
    linarith

private theorem lyapG_pos_of_quad4 {p : PriceVec}
    (hp4 : m.InQuad₄ p) : 0 < m.lyapG p := by
  rcases hp4 with ⟨hpbox, hH, hL⟩
  rcases eq_or_lt_of_le hH with hHeq | hHgt
  · rw [← m.swap_lyapG p]
    refine m.swap.lyapG_pos_of_quad3 ⟨?_, ?_, ?_⟩
    · exact m.swap_mem_priceBox_iff.mpr hpbox
    · simpa using hL
    · simpa using hHeq.symm.le
  · rw [← m.swap_lyapG p]
    refine m.swap.lyapG_pos_of_quad2 ⟨?_, ?_, ?_⟩
    · exact m.swap_mem_priceBox_iff.mpr hpbox
    · simpa using hL.le
    · simpa using hHgt

/-- Strict positivity $\mathcal{G}(\mathbf{p}) > 0$ for every
$\mathbf{p} \in \mathcal{P}^2 \setminus \{\mathbf{p}^{\star\star}\}$. -/
theorem lyapG_pos_of_ne {p : PriceVec}
    (hp : p ∈ m.priceBox) (hne : p ≠ m.sne) : 0 < m.lyapG p := by
  rcases m.mem_quadrants_of_ne hp hne with h1 | h2 | h3 | h4
  · exact m.lyapG_pos_of_quad1 h1
  · exact m.lyapG_pos_of_quad2 h2
  · exact m.lyapG_pos_of_quad3 h3
  · exact m.lyapG_pos_of_quad4 h4

private theorem lyapG_radial_f2_pos {p : PriceVec}
    (hp : p ∈ m.priceBox) (hpH : p .H ≤ m.sne .H) (hpL : m.sne .L ≤ p .L)
    (hne : p ≠ m.sne) :
    0 < m.scaledGrad .H p p - m.scaledGrad .L p p := by
  rcases eq_or_lt_of_le hpL with hLeq | hLgt
  · have hHlt : p .H < m.sne .H :=
      lt_of_le_of_ne hpH fun hHeq ↦ hne (priceVec_ext hHeq hLeq.symm)
    have hL_neg : m.scaledGrad .L p p < 0 := by
      have hsneL := m.scaledGrad_sne .L
      have hlt_other := m.scaledGrad_self_strictMono_other .L
        (p := p) (q := m.sne) hLeq.symm (by simpa using hHlt)
      linarith
    have hH_pos : 0 < m.scaledGrad .H p p := by
      have hsneH := m.scaledGrad_sne .H
      have hpH_pos : 0 < p .H := m.coord_pos_of_mem_priceBox hp .H
      have hlt_self := m.scaledGrad_self_strictAnti_self .H hpH_pos
        (by simpa using hLeq.symm) hHlt
      linarith
    linarith
  · have h2 := m.lyapG_pos_of_quad2 ⟨hp, hpH, hLgt⟩
    rcases eq_or_lt_of_le hpH with hHeq | hHlt
    · have hsignH : m.sne .H - p .H = 0 := by linarith
      have hsignL : m.sne .L - p .L < 0 := sub_lt_zero.mpr hLgt
      rw [lyapG_def, signGrad_def, signGrad_def, hsignH, Real.sign_zero, zero_mul, zero_add,
        Real.sign_of_neg hsignL] at h2
      have hgradH_pos : 0 < m.scaledGrad .H p p := by
        have hsneH := m.scaledGrad_sne .H
        have hlt_other := m.scaledGrad_self_strictMono_other .H
          (p := m.sne) (q := p) hHeq.symm (by simpa using hLgt)
        linarith
      linarith
    · have hsignH : 0 < m.sne .H - p .H := sub_pos.mpr hHlt
      have hsignL : m.sne .L - p .L < 0 := sub_lt_zero.mpr hLgt
      rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_pos hsignH,
        Real.sign_of_neg hsignL] at h2
      linarith

private theorem continuousOn_scaledGrad_self (i : Firm) :
    ContinuousOn (fun p : PriceVec ↦ m.scaledGrad i p p) m.priceBox := by
  intro p hp
  have hβ : m.b i + m.c i ≠ 0 := (m.beta_pos i).ne'
  have hp_pos : p i ≠ 0 := (m.coord_pos_of_mem_priceBox hp i).ne'
  have hcoord : ∀ j : Firm, Continuous (fun q : PriceVec ↦ q j) := fun j ↦
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) j
  have h1 : ContinuousAt (fun q : PriceVec ↦ 1 / ((m.b i + m.c i) * q i)) p :=
    continuousAt_const.div (continuousAt_const.mul (hcoord i).continuousAt)
      (mul_ne_zero hβ hp_pos)
  have hu : ∀ j : Firm, Continuous (fun q : PriceVec ↦ m.utility j q q) := fun j ↦ by
    have heq : (fun q : PriceVec ↦ m.utility j q q) = fun q ↦ m.a j - m.b j * q j := by
      ext q; rw [utility_self]
    rw [heq]
    exact continuous_const.sub (continuous_const.mul (hcoord j))
  have hden_ne : 1 + Real.exp (m.utility i p p) + Real.exp (m.utility i.other p p) ≠ 0 := by
    positivity
  have h2 : ContinuousAt (fun q : PriceVec ↦ m.demand i q q) p := by
    have hdem : (fun q : PriceVec ↦ m.demand i q q) =
        fun q ↦ Real.exp (m.utility i q q) /
          (1 + Real.exp (m.utility i q q) + Real.exp (m.utility i.other q q)) := by
      ext q
      exact m.demand_def i q q
    rw [hdem]
    have hnum : ContinuousAt (fun q : PriceVec ↦ Real.exp (m.utility i q q)) p :=
      (Real.continuous_exp.comp (hu i)).continuousAt
    have hden : ContinuousAt
        (fun q : PriceVec ↦ 1 + Real.exp (m.utility i q q) +
          Real.exp (m.utility i.other q q)) p :=
      ((continuousAt_const.add hnum).add
        ((Real.continuous_exp.comp (hu i.other)).continuousAt))
    exact hnum.div hden hden_ne
  have hfn : (fun q : PriceVec ↦ m.scaledGrad i q q) =
      fun q ↦ 1 / ((m.b i + m.c i) * q i) + m.demand i q q - 1 := by
    ext q
    exact m.scaledGrad_apply i q q
  rw [hfn]
  exact ((h1.add h2).sub continuousAt_const).continuousWithinAt

private theorem isCompact_priceBox : IsCompact m.priceBox := by
  let e : PriceVec ≃ₜ (Firm → ℝ) := PiLp.homeomorph 2 (fun _ : Firm ↦ ℝ)
  have hpre : m.priceBox = e ⁻¹' Set.pi Set.univ (fun _ : Firm ↦ Set.Icc m.pMin m.pMax) := by
    ext p
    simp [priceBox_def, priceInterval_def, e, Pi.le_def, forall_and]
    rfl
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private theorem exists_min_on_closed_quad (C : Set PriceVec) (f : PriceVec → ℝ)
    (hC_closed : IsClosed C) (hC_sub : C ⊆ m.priceBox)
    (hf_cont : ContinuousOn f m.priceBox) (hf_pos : ∀ p ∈ C, 0 < f p) :
    ∃ M > 0, ∀ p ∈ C, M ≤ f p := by
  rcases C.eq_empty_or_nonempty with h_empty | h_ne
  · refine ⟨1, zero_lt_one, fun p hp ↦ ?_⟩
    rw [h_empty] at hp
    exact absurd hp (Set.notMem_empty p)
  · have hC_compact : IsCompact C := m.isCompact_priceBox.of_isClosed_subset hC_closed hC_sub
    obtain ⟨p0, hp0_mem, hp0_min⟩ := hC_compact.exists_isMinOn h_ne (hf_cont.mono hC_sub)
    exact ⟨f p0, hf_pos p0 hp0_mem, fun p hp ↦ hp0_min hp⟩

/-- Quantitative coercivity of $\mathcal{G}(\mathbf{p})$ outside weighted $\ell_1$ balls:
for every $\epsilon > 0$, there exists $M_\epsilon > 0$ such that for all
$\mathbf{p} \in \mathcal{P}^2$, $\varepsilon(\mathbf{p}) \ge \epsilon$ implies
$\mathcal{G}(\mathbf{p}) \ge M_\epsilon$. -/
theorem exists_lyapG_lowerBound {eps : ℝ} (heps : 0 < eps) :
    ∃ M > 0, ∀ p ∈ m.priceBox, eps ≤ m.weightedL1Dist p → M ≤ m.lyapG p := by
  let coord : Firm → PriceVec → ℝ := fun i p ↦ p i
  have hcoord : ∀ i : Firm, Continuous (coord i) := fun i ↦
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) i
  have hdist_cont : Continuous (fun p : PriceVec ↦ m.weightedL1Dist p) := by
    have heq : (fun p : PriceVec ↦ m.weightedL1Dist p) =
        fun p ↦ |m.sne .H - coord .H p| / (m.b .H + m.c .H) +
          |m.sne .L - coord .L p| / (m.b .L + m.c .L) := rfl
    rw [heq]
    exact (((continuous_const.sub (hcoord .H)).abs.div_const _).add
      ((continuous_const.sub (hcoord .L)).abs.div_const _))
  have hbox_closed : IsClosed m.priceBox := m.isCompact_priceBox.isClosed
  have hdist_closed : IsClosed {p : PriceVec | eps ≤ m.weightedL1Dist p} :=
    isClosed_le continuous_const hdist_cont
  let C1 := {p : PriceVec | p ∈ m.priceBox ∧ eps ≤ m.weightedL1Dist p ∧
    m.sne .H ≤ p .H ∧ m.sne .L ≤ p .L}
  let C2 := {p : PriceVec | p ∈ m.priceBox ∧ eps ≤ m.weightedL1Dist p ∧
    p .H ≤ m.sne .H ∧ m.sne .L ≤ p .L}
  let C3 := {p : PriceVec | p ∈ m.priceBox ∧ eps ≤ m.weightedL1Dist p ∧
    p .H ≤ m.sne .H ∧ p .L ≤ m.sne .L}
  let C4 := {p : PriceVec | p ∈ m.priceBox ∧ eps ≤ m.weightedL1Dist p ∧
    m.sne .H ≤ p .H ∧ p .L ≤ m.sne .L}
  have hC1_closed : IsClosed C1 := hbox_closed.inter (hdist_closed.inter
    ((isClosed_le continuous_const (hcoord .H)).inter (isClosed_le continuous_const (hcoord .L))))
  have hC2_closed : IsClosed C2 := hbox_closed.inter (hdist_closed.inter
    ((isClosed_le (hcoord .H) continuous_const).inter (isClosed_le continuous_const (hcoord .L))))
  have hC3_closed : IsClosed C3 := hbox_closed.inter (hdist_closed.inter
    ((isClosed_le (hcoord .H) continuous_const).inter (isClosed_le (hcoord .L) continuous_const)))
  have hC4_closed : IsClosed C4 := hbox_closed.inter (hdist_closed.inter
    ((isClosed_le continuous_const (hcoord .H)).inter (isClosed_le (hcoord .L) continuous_const)))
  let f1 : PriceVec → ℝ := fun p ↦ -m.scaledGrad .H p p - m.scaledGrad .L p p
  let f2 : PriceVec → ℝ := fun p ↦ m.scaledGrad .H p p - m.scaledGrad .L p p
  let f3 : PriceVec → ℝ := fun p ↦ m.scaledGrad .H p p + m.scaledGrad .L p p
  let f4 : PriceVec → ℝ := fun p ↦ -m.scaledGrad .H p p + m.scaledGrad .L p p
  have hf1_cont : ContinuousOn f1 m.priceBox :=
    (m.continuousOn_scaledGrad_self .H).neg.sub (m.continuousOn_scaledGrad_self .L)
  have hf2_cont : ContinuousOn f2 m.priceBox :=
    (m.continuousOn_scaledGrad_self .H).sub (m.continuousOn_scaledGrad_self .L)
  have hf3_cont : ContinuousOn f3 m.priceBox :=
    (m.continuousOn_scaledGrad_self .H).add (m.continuousOn_scaledGrad_self .L)
  have hf4_cont : ContinuousOn f4 m.priceBox :=
    (m.continuousOn_scaledGrad_self .H).neg.add (m.continuousOn_scaledGrad_self .L)
  have hne_of_dist : ∀ p : PriceVec, eps ≤ m.weightedL1Dist p → p ≠ m.sne := by
    intro p hp_dist heq
    rw [heq, m.weightedL1Dist_sne] at hp_dist
    linarith
  have hf1_pos : ∀ p ∈ C1, 0 < f1 p := by
    rintro p ⟨_, hdist, hH, hL⟩
    have hne := hne_of_dist p hdist
    have hlt_or : m.sne .H < p .H ∨ m.sne .L < p .L := by
      rcases eq_or_lt_of_le hH with hHeq | hHlt
      · refine Or.inr (lt_of_le_of_ne hL ?_)
        intro hLeq
        exact hne (priceVec_ext hHeq.symm hLeq.symm)
      · exact Or.inl hHlt
    have hsne0 : -(1 / ((m.b .H + m.c .H) * m.sne .H)) -
        1 / ((m.b .L + m.c .L) * m.sne .L) +
        m.noPurchaseProb m.sne m.sne + 1 = 0 := by
      have gH := m.scaledGrad_sne .H
      have gL := m.scaledGrad_sne .L
      simp only [scaledGrad_apply] at gH gL
      rw [noPurchaseProb_def]
      linarith
    have hq := m.quad_diag_lyapG_helper (m.sne_pos .H) (m.sne_pos .L) hH hL hlt_or
    simp only [f1, scaledGrad_apply, noPurchaseProb_def] at hq hsne0 ⊢
    linarith
  have hf2_pos : ∀ p ∈ C2, 0 < f2 p := fun p ⟨hpbox, hdist, hH, hL⟩ ↦
    m.lyapG_radial_f2_pos hpbox hH hL (hne_of_dist p hdist)
  have hf3_pos : ∀ p ∈ C3, 0 < f3 p := by
    rintro p ⟨hpbox, hdist, hH, hL⟩
    have hne := hne_of_dist p hdist
    have hlt_or : p .H < m.sne .H ∨ p .L < m.sne .L := by
      rcases eq_or_lt_of_le hH with hHeq | hHlt
      · refine Or.inr (lt_of_le_of_ne hL ?_)
        intro hLeq
        exact hne (priceVec_ext hHeq hLeq)
      · exact Or.inl hHlt
    have hsne0 : -(1 / ((m.b .H + m.c .H) * m.sne .H)) -
        1 / ((m.b .L + m.c .L) * m.sne .L) +
        m.noPurchaseProb m.sne m.sne + 1 = 0 := by
      have gH := m.scaledGrad_sne .H
      have gL := m.scaledGrad_sne .L
      simp only [scaledGrad_apply] at gH gL
      rw [noPurchaseProb_def]
      linarith
    have hq := m.quad_diag_lyapG_helper
      (m.coord_pos_of_mem_priceBox hpbox .H) (m.coord_pos_of_mem_priceBox hpbox .L)
      hH hL hlt_or
    simp only [f3, scaledGrad_apply, noPurchaseProb_def] at hq hsne0 ⊢
    linarith
  have hf4_pos : ∀ p ∈ C4, 0 < f4 p := by
    rintro p ⟨hpbox, hdist, hH, hL⟩
    have hne := hne_of_dist p hdist
    have hswap := m.swap.lyapG_radial_f2_pos
      (m.swap_mem_priceBox_iff.mpr hpbox)
      (by simpa using hL)
      (by simpa using hH)
      (fun heq ↦ hne (by
        have h := congrArg swapVec heq
        simpa using h))
    simpa [f4, m.swap_scaledGrad] using hswap
  obtain ⟨M1, hM1_pos, hM1⟩ :=
    m.exists_min_on_closed_quad C1 f1 hC1_closed (fun _ h ↦ h.1) hf1_cont hf1_pos
  obtain ⟨M2, hM2_pos, hM2⟩ :=
    m.exists_min_on_closed_quad C2 f2 hC2_closed (fun _ h ↦ h.1) hf2_cont hf2_pos
  obtain ⟨M3, hM3_pos, hM3⟩ :=
    m.exists_min_on_closed_quad C3 f3 hC3_closed (fun _ h ↦ h.1) hf3_cont hf3_pos
  obtain ⟨M4, hM4_pos, hM4⟩ :=
    m.exists_min_on_closed_quad C4 f4 hC4_closed (fun _ h ↦ h.1) hf4_cont hf4_pos
  refine ⟨min (min M1 M2) (min M3 M4), lt_min (lt_min hM1_pos hM2_pos) (lt_min hM3_pos hM4_pos),
    fun p hp hdist ↦ ?_⟩
  have hle_M1 : min (min M1 M2) (min M3 M4) ≤ M1 := (min_le_left _ _).trans (min_le_left _ _)
  have hle_M2 : min (min M1 M2) (min M3 M4) ≤ M2 := (min_le_left _ _).trans (min_le_right _ _)
  have hle_M3 : min (min M1 M2) (min M3 M4) ≤ M3 := (min_le_right _ _).trans (min_le_left _ _)
  have hle_M4 : min (min M1 M2) (min M3 M4) ≤ M4 := (min_le_right _ _).trans (min_le_right _ _)
  have hne : p ≠ m.sne := hne_of_dist p hdist
  rcases m.mem_quadrants_of_ne hp hne with
    ⟨_, hH, hL⟩ | ⟨_, hH, hL⟩ | ⟨_, hH, hL⟩ | ⟨_, hH, hL⟩
  · have hM : M1 ≤ f1 p := hM1 p ⟨hp, hdist, hH.le, hL⟩
    have hsH : m.sne .H - p .H < 0 := sub_lt_zero.mpr hH
    rcases eq_or_lt_of_le hL with hLeq | hLgt
    · have hL0 : m.sne .L - p .L = 0 := by linarith
      have hgradL_pos : 0 < m.scaledGrad .L p p := by
        have hsneL := m.scaledGrad_sne .L
        have hlt := m.scaledGrad_self_strictMono_other .L
          (p := m.sne) (q := p) hLeq (by simpa using hH)
        linarith
      have hlyap : m.lyapG p = -m.scaledGrad .H p p := by
        rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_neg hsH, hL0, Real.sign_zero]
        ring
      have hf1_lt : f1 p < m.lyapG p := by
        simp only [f1, hlyap]
        linarith
      linarith
    · have hsL : m.sne .L - p .L < 0 := sub_lt_zero.mpr hLgt
      have hlyap : m.lyapG p = f1 p := by
        rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_neg hsH, Real.sign_of_neg hsL]
        simp only [f1]
        ring
      linarith
  · have hsL : m.sne .L - p .L < 0 := sub_lt_zero.mpr hL
    rcases eq_or_lt_of_le hH with hHeq | hHlt
    · have hM : M1 ≤ f1 p := hM1 p ⟨hp, hdist, hHeq.symm.le, hL.le⟩
      have hH0 : m.sne .H - p .H = 0 := by linarith
      have hgradH_pos : 0 < m.scaledGrad .H p p := by
        have hsneH := m.scaledGrad_sne .H
        have hlt := m.scaledGrad_self_strictMono_other .H
          (p := m.sne) (q := p) hHeq.symm (by simpa using hL)
        linarith
      have hlyap : m.lyapG p = -m.scaledGrad .L p p := by
        rw [lyapG_def, signGrad_def, signGrad_def, hH0, Real.sign_zero, Real.sign_of_neg hsL]
        ring
      have hf1_lt : f1 p < m.lyapG p := by
        simp only [f1, hlyap]
        linarith
      linarith
    · have hM : M2 ≤ f2 p := hM2 p ⟨hp, hdist, hHlt.le, hL.le⟩
      have hsH : 0 < m.sne .H - p .H := sub_pos.mpr hHlt
      have hlyap : m.lyapG p = f2 p := by
        rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_pos hsH, Real.sign_of_neg hsL]
        simp only [f2]
        ring
      linarith
  · have hM : M3 ≤ f3 p := hM3 p ⟨hp, hdist, hH.le, hL⟩
    have hsH : 0 < m.sne .H - p .H := sub_pos.mpr hH
    rcases eq_or_lt_of_le hL with hLeq | hLlt
    · have hL0 : m.sne .L - p .L = 0 := by linarith
      have hgradL_neg : m.scaledGrad .L p p < 0 := by
        have hsneL := m.scaledGrad_sne .L
        have hlt := m.scaledGrad_self_strictMono_other .L
          (p := p) (q := m.sne) hLeq (by simpa using hH)
        linarith
      have hlyap : m.lyapG p = m.scaledGrad .H p p := by
        rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_pos hsH, hL0, Real.sign_zero]
        ring
      have hf3_lt : f3 p < m.lyapG p := by
        simp only [f3, hlyap]
        linarith
      linarith
    · have hsL : 0 < m.sne .L - p .L := sub_pos.mpr hLlt
      have hlyap : m.lyapG p = f3 p := by
        rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_pos hsH, Real.sign_of_pos hsL]
        simp only [f3]
        ring
      linarith
  · have hsL : 0 < m.sne .L - p .L := sub_pos.mpr hL
    rcases eq_or_lt_of_le hH with hHeq | hHgt
    · have hM : M3 ≤ f3 p := hM3 p ⟨hp, hdist, hHeq.symm.le, hL.le⟩
      have hH0 : m.sne .H - p .H = 0 := by linarith
      have hgradH_neg : m.scaledGrad .H p p < 0 := by
        have hsneH := m.scaledGrad_sne .H
        have hlt := m.scaledGrad_self_strictMono_other .H
          (p := p) (q := m.sne) hHeq.symm (by simpa using hL)
        linarith
      have hlyap : m.lyapG p = m.scaledGrad .L p p := by
        rw [lyapG_def, signGrad_def, signGrad_def, hH0, Real.sign_zero, Real.sign_of_pos hsL]
        ring
      have hf3_lt : f3 p < m.lyapG p := by
        simp only [f3, hlyap]
        linarith
      linarith
    · have hM : M4 ≤ f4 p := hM4 p ⟨hp, hdist, hHgt.le, hL.le⟩
      have hsH : m.sne .H - p .H < 0 := sub_lt_zero.mpr hHgt
      have hlyap : m.lyapG p = f4 p := by
        rw [lyapG_def, signGrad_def, signGrad_def, Real.sign_of_neg hsH, Real.sign_of_pos hsL]
        simp only [f4]
        ring
      linarith

end LemmaGradientBased

end DuopolyMarket

end Papers.arxiv_2305_17567
