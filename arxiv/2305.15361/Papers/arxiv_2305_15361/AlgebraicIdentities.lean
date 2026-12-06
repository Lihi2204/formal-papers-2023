module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geremias Polanco, "Decomposition of Beatty
   and Complementary Sequences", arXiv:2305.15361, https://arxiv.org/abs/2305.15361. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Beatty.Basic
public import PaperLib.NumberTheory.Beatty.Repetition

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic, Möbius, Continued-Fraction, and Quadratic Beatty Identities

This module formalizes the real-parameter algebraic identities, floor-difference decompositions,
Möbius slope transformations, continued-fraction expansions, and fixed-point quadratic irrationals
from *Decomposition of Beatty and Complementary Sequences* (`arXiv:2305.15361`).

## Main declarations

* `wythoff_diff_identity`: Wythoff's golden-ratio Beatty difference identity
  $\lfloor n \varphi^2 \rfloor_+ - \lfloor n \varphi \rfloor_+ = n$.
* `alpha_lt_two_of_conj`, `beta_eq_of_conj`, `beta_div_alpha_sub_one_eq`,
  `one_sub_alpha_div_beta_eq`: slope bounds and algebraic identities for complementary pairs
  $1 < \alpha < \beta$ with $\alpha^{-1} + \beta^{-1} = 1$.
* `corollary1_int`, `corollary1`: integer and natural-number floor-difference identities
  $\lfloor n \beta \rfloor - \lfloor n \alpha \rfloor =
  \lfloor n (\beta / \alpha - 1) \rfloor + \lfloor n (1 - \alpha / \beta) \rfloor + 1$.
* `sqrt_three_diff_identity`: explicit complementary Beatty difference identity for $\sqrt{3}$
  and $(3 + \sqrt{3}) / 2$.
* `interval_index_iff_two_sub`, `existsUnique_interval_index`: unique interval index $k \ge 1$
  such that $(2k - 1)/k < \alpha < (2k + 1)/(k + 1)$ for irrational $\alpha \in (1, 2)$.
* `mesDelta`, `mesDelta_def`, `mesAlpha`, `mesAlpha_def`, `mesDelta_eq_iterStepSlope`,
  `mesDelta_eq_iterCF`, `mesDelta_one`, `mesDelta_gt_one`, `irrational_mesDelta`,
  `mesAlpha_mesDelta`, `mesDelta_mesAlpha`, `mesAlpha_bounds`, `mesAlpha_gt_one_lt_two`,
  `irrational_mesAlpha`, `c_slope_bounds`, `iterStepSlope_c_slope`: reciprocal Möbius
  transformations $\delta = (2 - \alpha) / (k \alpha - 2k + 1)$ and
  $\alpha = (2 - \delta + 2k\delta) / (1 + k\delta)$, their continued-fraction representation,
  irrationality and interval preservation, and reduction from $c = (2 - \alpha) / (\alpha - 1)$.
* `selfGenAlpha`, `selfGenAlpha_def`, `selfGenAlpha_two`, `selfGenAlpha_bounds`,
  `irrational_selfGenAlpha`, `mesDelta_selfGenAlpha`, `mesAlpha_selfGenAlpha`: self-generating
  quadratic irrational family $\alpha_k = (k - 1 + \sqrt{k^2 + 1}) / k$ fixing the Möbius
  parameter maps, specializing to the golden ratio at $k = 2$.

## Source correspondence

* Section 1, Eq. `(1.1)`: `wythoff_diff_identity`.
* Section 1 ($\sqrt{3}$ example): `sqrt_three_diff_identity`.
* Section 1 & Section 2 (Corollary 1.1, Eqs. `(2.1)`–`(2.6)`):
  `alpha_lt_two_of_conj`, `beta_eq_of_conj`, `beta_div_alpha_sub_one_eq`,
  `one_sub_alpha_div_beta_eq`, `corollary1_int`, `corollary1`.
* Section 4 (Lemma 4.6, Eq. `(4.14)`, Eqs. `(4.16)`–`(4.17)`): `interval_index_iff_two_sub`,
  `existsUnique_interval_index`, `mesDelta`, `mesDelta_def`, `mesAlpha`, `mesAlpha_def`,
  `mesDelta_eq_iterStepSlope`, `mesDelta_eq_iterCF`, `mesDelta_one`, `mesDelta_gt_one`,
  `irrational_mesDelta`, `mesAlpha_mesDelta`, `mesDelta_mesAlpha`, `mesAlpha_bounds`,
  `mesAlpha_gt_one_lt_two`, `irrational_mesAlpha`, `c_slope_bounds`, `iterStepSlope_c_slope`.
* Section 4: `selfGenAlpha`, `selfGenAlpha_def`, `selfGenAlpha_two`,
  `selfGenAlpha_bounds`, `irrational_selfGenAlpha`, `mesDelta_selfGenAlpha`,
  `mesAlpha_selfGenAlpha`.
-/

public section

namespace Papers.arxiv_2305_15361

/-!
## Wythoff's identity and complementary slope relations
-/

section ComplementarySlopes

/-- Wythoff's golden-ratio Beatty difference identity
$\lfloor n \varphi^2 \rfloor_+ - \lfloor n \varphi \rfloor_+ = n$ for all $n \in \mathbb{N}$. -/
theorem wythoff_diff_identity (n : ℕ) :
    Beatty.natSeq (Real.goldenRatio ^ 2) n - Beatty.natSeq Real.goldenRatio n = n := by
  rw [← Beatty.fraenkelBeta_one, ← Beatty.fraenkelAlpha_one, Beatty.natSeq_fraenkelBeta]
  omega

/-- For real numbers $1 < \alpha < \beta$ satisfying $\alpha^{-1} + \beta^{-1} = 1$, we have
$\alpha < 2$. -/
theorem alpha_lt_two_of_conj {α β : ℝ} (hα : 1 < α) (hαβ : α < β)
    (hconj : 1 / α + 1 / β = 1) : α < 2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hlt : 1 / β < 1 / α := one_div_lt_one_div_of_lt hα0 hαβ
  have hsum : 1 / α + 1 / α = 2 / α := by ring
  have h2 : 1 < 2 / α := by linarith
  linarith [(lt_div_iff₀ hα0).1 h2]

/-- For real numbers $1 < \alpha < \beta$ satisfying $\alpha^{-1} + \beta^{-1} = 1$, we have
$\beta = \alpha / (\alpha - 1)$ and $2 < \beta$. -/
theorem beta_eq_of_conj {α β : ℝ} (hα : 1 < α) (hαβ : α < β)
    (hconj : 1 / α + 1 / β = 1) : β = α / (α - 1) ∧ 2 < β := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hsub_pos : 0 < α - 1 := sub_pos.2 hα
  have hβ_eq : β = α / (α - 1) := by
    rw [eq_div_iff hsub_pos.ne']
    field_simp [hα0.ne', hβ0.ne'] at hconj
    linarith
  have hα2 : α < 2 := alpha_lt_two_of_conj hα hαβ hconj
  have h2 : 2 < α / (α - 1) := (lt_div_iff₀ hsub_pos).2 (by linarith)
  exact ⟨hβ_eq, hβ_eq ▸ h2⟩

/-- For real numbers $1 < \alpha < \beta$ satisfying $\alpha^{-1} + \beta^{-1} = 1$, we have
$\beta / \alpha - 1 = (2 - \alpha) / (\alpha - 1) = \beta - 2$. -/
theorem beta_div_alpha_sub_one_eq {α β : ℝ} (hα : 1 < α) (hαβ : α < β)
    (hconj : 1 / α + 1 / β = 1) :
    β / α - 1 = (2 - α) / (α - 1) ∧ β / α - 1 = β - 2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα.ne'
  field_simp [hα0.ne', hβ0.ne'] at hconj
  constructor
  · field_simp [hα0.ne', hsub]
    linarith
  · field_simp [hα0.ne']
    linarith

/-- For real numbers $1 < \alpha < \beta$ satisfying $\alpha^{-1} + \beta^{-1} = 1$, we have
$1 - \alpha / \beta = 2 - \alpha$. -/
theorem one_sub_alpha_div_beta_eq {α β : ℝ} (hα : 1 < α) (hαβ : α < β)
    (hconj : 1 / α + 1 / β = 1) : 1 - α / β = 2 - α := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  field_simp [hα0.ne', hβ0.ne'] at hconj ⊢
  linarith

end ComplementarySlopes

/-!
## Floor-difference decomposition for complementary Beatty pairs
-/

section FloorDifference

private lemma floor_neg_of_irrational {x : ℝ} (hx : Irrational x) : ⌊-x⌋ = -⌊x⌋ - 1 := by
  have hne : x ≠ (⌊x⌋ : ℝ) := hx.ne_int ⌊x⌋
  have hlt1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) hne.symm
  have hlt2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

/-- Integer-index floor-difference identity for complementary slopes $1 < \alpha < \beta$ with
$\alpha$ irrational and $\alpha^{-1} + \beta^{-1} = 1$: for every nonzero $n \in \mathbb{Z}$,
$\lfloor n \beta \rfloor - \lfloor n \alpha \rfloor =
\lfloor n (\beta / \alpha - 1) \rfloor + \lfloor n (1 - \alpha / \beta) \rfloor + 1$. -/
theorem corollary1_int {α β : ℝ} (hα : 1 < α) (hαβ : α < β) (hα_irr : Irrational α)
    (hconj : 1 / α + 1 / β = 1) {n : ℤ} (hn : n ≠ 0) :
    ⌊(n : ℝ) * β⌋ - ⌊(n : ℝ) * α⌋ =
      ⌊(n : ℝ) * (β / α - 1)⌋ + ⌊(n : ℝ) * (1 - α / β)⌋ + 1 := by
  have h1 := (beta_div_alpha_sub_one_eq hα hαβ hconj).2
  have h2 := one_sub_alpha_div_beta_eq hα hαβ hconj
  rw [h1, h2]
  have hterm1 : (n : ℝ) * (β - 2) = (n : ℝ) * β + ((-2 * n : ℤ) : ℝ) := by
    push_cast
    ring
  have hterm2 : (n : ℝ) * (2 - α) = ((2 * n : ℤ) : ℝ) + -((n : ℝ) * α) := by
    push_cast
    ring
  rw [hterm1, Int.floor_add_intCast, hterm2, Int.floor_intCast_add]
  rw [floor_neg_of_irrational (hα_irr.intCast_mul hn)]
  ring

/-- Natural-number Beatty difference identity for complementary slopes $1 < \alpha < \beta$ with
$\alpha$ irrational and $\alpha^{-1} + \beta^{-1} = 1$: for every $n \ge 1$,
$\lfloor n \beta \rfloor_+ - \lfloor n \alpha \rfloor_+ =
\lfloor n (\beta / \alpha - 1) \rfloor_+ + \lfloor n (1 - \alpha / \beta) \rfloor_+ + 1$. -/
theorem corollary1 {α β : ℝ} (hα : 1 < α) (hαβ : α < β) (hα_irr : Irrational α)
    (hconj : 1 / α + 1 / β = 1) {n : ℕ} (hn : 1 ≤ n) :
    Beatty.natSeq β n - Beatty.natSeq α n =
      Beatty.natSeq (β / α - 1) n + Beatty.natSeq (1 - α / β) n + 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < β := lt_trans hα0 hαβ
  have hα2 : α < 2 := alpha_lt_two_of_conj hα hαβ hconj
  have hβ2 : 2 < β := (beta_eq_of_conj hα hαβ hconj).2
  have hc_nn : 0 ≤ β / α - 1 := by
    rw [(beta_div_alpha_sub_one_eq hα hαβ hconj).2]
    linarith
  have hr_nn : 0 ≤ 1 - α / β := by
    rw [one_sub_alpha_div_beta_eq hα hαβ hconj]
    linarith
  have hle : Beatty.natSeq α n ≤ Beatty.natSeq β n := by
    rw [Beatty.natSeq_def, Beatty.natSeq_def]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hαβ.le n.cast_nonneg)
  have hn_int : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_int := corollary1_int hα hαβ hα_irr hconj hn_int
  rw [← Int.natCast_inj, Nat.cast_sub hle]
  push_cast
  simp only [Beatty.natSeq_def,
    Int.natCast_floor_eq_floor (mul_nonneg n.cast_nonneg hβ0.le),
    Int.natCast_floor_eq_floor (mul_nonneg n.cast_nonneg hα0.le),
    Int.natCast_floor_eq_floor (mul_nonneg n.cast_nonneg hc_nn),
    Int.natCast_floor_eq_floor (mul_nonneg n.cast_nonneg hr_nn)]
  exact h_int

private lemma not_isSquare_three : ¬ IsSquare 3 := by
  rintro ⟨m, hm⟩
  have hm_lt : m < 2 := by nlinarith
  interval_cases m <;> omega

private lemma irrational_sqrt_three : Irrational (Real.sqrt 3) := by
  simpa using irrational_sqrt_natCast_iff.2 not_isSquare_three

/-- Complementary Beatty difference identity for $\alpha = \sqrt{3}$ and $\beta = (3 + \sqrt{3})/2$:
for every $n \ge 1$,
$\lfloor n (3 + \sqrt{3})/2 \rfloor_+ - \lfloor n \sqrt{3} \rfloor_+ =
\lfloor n (\sqrt{3} - 1)/2 \rfloor_+ + \lfloor n (2 - \sqrt{3}) \rfloor_+ + 1$. -/
theorem sqrt_three_diff_identity {n : ℕ} (hn : 1 ≤ n) :
    Beatty.natSeq ((3 + Real.sqrt 3) / 2) n - Beatty.natSeq (Real.sqrt 3) n =
      Beatty.natSeq ((Real.sqrt 3 - 1) / 2) n + Beatty.natSeq (2 - Real.sqrt 3) n + 1 := by
  have hα : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hlt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hαβ : Real.sqrt 3 < (3 + Real.sqrt 3) / 2 := by linarith
  have hs0 : Real.sqrt 3 ≠ 0 := by linarith
  have hden0 : (3 + Real.sqrt 3) / 2 ≠ 0 := by linarith
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hconj : 1 / Real.sqrt 3 + 1 / ((3 + Real.sqrt 3) / 2) = 1 := by
    field_simp [hs0, hden0]
    nlinarith
  have hcor := corollary1 hα hαβ irrational_sqrt_three hconj hn
  have hslope1 : ((3 + Real.sqrt 3) / 2) / Real.sqrt 3 - 1 = (Real.sqrt 3 - 1) / 2 := by
    rw [(beta_div_alpha_sub_one_eq hα hαβ hconj).2]
    ring
  have hslope2 : 1 - Real.sqrt 3 / ((3 + Real.sqrt 3) / 2) = 2 - Real.sqrt 3 :=
    one_sub_alpha_div_beta_eq hα hαβ hconj
  rwa [hslope1, hslope2] at hcor

end FloorDifference

/-!
## Unique interval index and Möbius parameter transformations
-/

section MobiusTransform

/-- Equivalence between $(2k - 1)/k < \alpha < (2k + 1)/(k + 1)$ and
$1/(k + 1) < 2 - \alpha < 1/k$ for $k \ge 1$. -/
theorem interval_index_iff_two_sub {k : ℕ} (hk : 1 ≤ k) {α : ℝ} :
    (2 * (k : ℝ) - 1) / (k : ℝ) < α ∧ α < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ↔
      1 / ((k : ℝ) + 1) < 2 - α ∧ 2 - α < 1 / (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have heq1 : 2 - (2 * (k : ℝ) - 1) / (k : ℝ) = 1 / (k : ℝ) := by
    field_simp [hk0.ne']
    ring
  have heq2 : 2 - (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
    field_simp [hk1.ne']
    ring
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Every irrational $\alpha \in (1, 2)$ lies in $((2k - 1)/k, (2k + 1)/(k + 1))$ for a unique
positive integer $k \ge 1$. -/
theorem existsUnique_interval_index {α : ℝ} (h1 : 1 < α) (h2 : α < 2) (hi : Irrational α) :
    ∃! k : ℕ, 1 ≤ k ∧
      (2 * (k : ℝ) - 1) / (k : ℝ) < α ∧ α < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
  set x := 2 - α
  have hx0 : 0 < x := sub_pos.2 h2
  have hx1 : x < 1 := by linarith
  have hx_irr : Irrational x := by
    simpa [x, sub_eq_add_neg] using hi.neg.intCast_add 2
  have hinv_gt : 1 < 1 / x := (one_lt_div hx0).2 hx1
  refine ⟨⌊1 / x⌋₊, ⟨?_, ?_⟩, ?_⟩
  · exact (Nat.one_le_floor_iff (1 / x)).2 hinv_gt.le
  · have hk_pos : 1 ≤ ⌊1 / x⌋₊ := (Nat.one_le_floor_iff (1 / x)).2 hinv_gt.le
    have hk0 : (0 : ℝ) < (⌊1 / x⌋₊ : ℝ) := by positivity
    have hk1 : (0 : ℝ) < (⌊1 / x⌋₊ : ℝ) + 1 := by positivity
    have hfl_le : (⌊1 / x⌋₊ : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
    have hfl_ne : (⌊1 / x⌋₊ : ℝ) ≠ 1 / x := by
      intro heq
      exact hx_irr.inv.ne_nat ⌊1 / x⌋₊ (inv_eq_one_div x ▸ heq.symm)
    have hfl_lt : (⌊1 / x⌋₊ : ℝ) < 1 / x := lt_of_le_of_ne hfl_le hfl_ne
    have hlt_fl : 1 / x < (⌊1 / x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
    rw [interval_index_iff_two_sub hk_pos]
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hk1]
      have hmul := (div_lt_iff₀ hx0).1 hlt_fl
      linarith
    · rw [lt_div_iff₀ hk0]
      have hmul := (lt_div_iff₀ hx0).1 hfl_lt
      linarith
  · rintro k ⟨hk_pos, hlo, hhi⟩
    obtain ⟨hlo', hhi'⟩ := (interval_index_iff_two_sub hk_pos).1 ⟨hlo, hhi⟩
    have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1_lt : (k : ℝ) < 1 / x := by
      rw [lt_div_iff₀ hx0]
      linarith [(lt_div_iff₀ hk0).1 hhi']
    have h2_lt : 1 / x < (k : ℝ) + 1 := by
      rw [div_lt_iff₀ hx0]
      linarith [(div_lt_iff₀ hk1).1 hlo']
    exact ((Nat.floor_eq_iff (by positivity)).2 ⟨h1_lt.le, h2_lt⟩).symm

/-- Parameter transformation $\delta = (2 - \alpha) / (k \alpha - 2k + 1)$ mapping an output
Beatty slope $\alpha$ and integer index $k$ to the defining Beatty slope $\delta$. -/
@[expose, nolint defsWithUnderscore] noncomputable def mesDelta (α : ℝ) (k : ℕ) : ℝ :=
  (2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1)

/-- Definitional unfolding of `mesDelta`. -/
theorem mesDelta_def (α : ℝ) (k : ℕ) :
    mesDelta α k = (2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1) :=
  rfl

/-- Inverse parameter transformation $\alpha = (2 - \delta + 2k\delta) / (1 + k\delta)$ mapping a
defining Beatty slope $\delta$ and integer index $k$ to the output Beatty slope $\alpha$. -/
@[expose, nolint defsWithUnderscore] noncomputable def mesAlpha (δ : ℝ) (k : ℕ) : ℝ :=
  (2 - δ + 2 * (k : ℝ) * δ) / (1 + (k : ℝ) * δ)

/-- Definitional unfolding of `mesAlpha`. -/
theorem mesAlpha_def (δ : ℝ) (k : ℕ) :
    mesAlpha δ k = (2 - δ + 2 * (k : ℝ) * δ) / (1 + (k : ℝ) * δ) :=
  rfl

/-- Identification of `mesDelta α k` with the $k$-step iterated Möbius slope reduction
`Beatty.iterStepSlope (2 - α) k`. -/
theorem mesDelta_eq_iterStepSlope (α : ℝ) (k : ℕ) :
    mesDelta α k = Beatty.iterStepSlope (2 - α) k := by
  rw [mesDelta_def, Beatty.iterStepSlope_def]
  congr 1
  ring

/-- Continued-fraction representation `mesDelta α k = Beatty.iterCF (k - 1) (2 - α)` for
$k \ge 1$ and irrational $\alpha$. -/
theorem mesDelta_eq_iterCF {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hi : Irrational α) :
    mesDelta α k = Beatty.iterCF (k - 1) (2 - α) := by
  have hx_irr : Irrational (2 - α) := by
    simpa [sub_eq_add_neg] using hi.neg.intCast_add 2
  have hcf := Beatty.iterCF_eq_iterStepSlope (k - 1) (α := 2 - α) (fun j _ ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · norm_num
    · exact (hx_irr.natCast_mul hj0.ne').ne_one)
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hcf, hk_eq, mesDelta_eq_iterStepSlope]

/-- At $k = 1$, `mesDelta α 1` simplifies to $(2 - \alpha) / (\alpha - 1)$. -/
theorem mesDelta_one (α : ℝ) : mesDelta α 1 = (2 - α) / (α - 1) := by
  rw [mesDelta_def]
  congr 1
  ring

/-- For $k \ge 1$ and $(2k - 1)/k < \alpha < (2k + 1)/(k + 1)$, the transformed slope
satisfies $1 < \mathrm{mesDelta}\;\alpha\;k$. -/
theorem mesDelta_gt_one {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : (2 * (k : ℝ) - 1) / (k : ℝ) < α)
    (hhi : α < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) :
    1 < mesDelta α k := by
  obtain ⟨hlo', hhi'⟩ := (interval_index_iff_two_sub hk).1 ⟨hlo, hhi⟩
  rw [mesDelta_eq_iterStepSlope]
  exact Beatty.one_lt_iterStepSlope hk hlo' hhi'

/-- The transformation `mesDelta · k` preserves irrationality for every $k \in \mathbb{N}$. -/
theorem irrational_mesDelta (k : ℕ) {α : ℝ} (hi : Irrational α) :
    Irrational (mesDelta α k) := by
  have hx_irr : Irrational (2 - α) := by
    simpa [sub_eq_add_neg] using hi.neg.intCast_add 2
  rw [mesDelta_eq_iterStepSlope]
  exact Beatty.irrational_iterStepSlope k hx_irr

/-- Left inversion `mesAlpha (mesDelta α k) k = α` on the $k$-th interval
$((2k - 1)/k, (2k + 1)/(k + 1))$ for $k \ge 1$. -/
theorem mesAlpha_mesDelta {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hlo : (2 * (k : ℝ) - 1) / (k : ℝ) < α)
    (hhi : α < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) :
    mesAlpha (mesDelta α k) k = α := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hδ1 : 1 < mesDelta α k := mesDelta_gt_one hk hlo hhi
  have hden1 : (k : ℝ) * α - 2 * (k : ℝ) + 1 ≠ 0 := by
    have hmul := (div_lt_iff₀ hk0).1 hlo
    linarith
  have hden2 : 1 + (k : ℝ) * mesDelta α k ≠ 0 := by
    have hδ0 : 0 < mesDelta α k := zero_lt_one.trans hδ1
    positivity
  rw [mesAlpha_def, div_eq_iff hden2, mesDelta_def]
  have hmul_den : ((2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1)) *
      ((k : ℝ) * α - 2 * (k : ℝ) + 1) = 2 - α := div_mul_cancel₀ _ hden1
  have h_ident : ((2 - (2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1) +
      2 * (k : ℝ) * ((2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1))) -
      α * (1 + (k : ℝ) * ((2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1)))) *
      ((k : ℝ) * α - 2 * (k : ℝ) + 1) = 0 := by
    calc ((2 - (2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1) +
          2 * (k : ℝ) * ((2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1))) -
          α * (1 + (k : ℝ) * ((2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1)))) *
          ((k : ℝ) * α - 2 * (k : ℝ) + 1)
        = (2 - α) * ((k : ℝ) * α - 2 * (k : ℝ) + 1) +
            (2 * (k : ℝ) - 1 - α * (k : ℝ)) *
              (((2 - α) / ((k : ℝ) * α - 2 * (k : ℝ) + 1)) *
                ((k : ℝ) * α - 2 * (k : ℝ) + 1)) := by ring
      _ = (2 - α) * ((k : ℝ) * α - 2 * (k : ℝ) + 1) +
            (2 * (k : ℝ) - 1 - α * (k : ℝ)) * (2 - α) := by rw [hmul_den]
      _ = 0 := by ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 h_ident).resolve_right hden1)

/-- Right inversion `mesDelta (mesAlpha δ k) k = δ` for $k \ge 1$ and $\delta > 1$. -/
theorem mesDelta_mesAlpha {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 1 < δ) :
    mesDelta (mesAlpha δ k) k = δ := by
  have hE : 1 + (k : ℝ) * δ ≠ 0 := by positivity
  have hnum : 2 - mesAlpha δ k = δ / (1 + (k : ℝ) * δ) := by
    rw [mesAlpha_def]
    field_simp [hE]
    ring
  have hden : (k : ℝ) * mesAlpha δ k - 2 * (k : ℝ) + 1 = 1 / (1 + (k : ℝ) * δ) := by
    rw [mesAlpha_def]
    field_simp [hE]
    ring
  rw [mesDelta_def, hnum, hden, div_div_div_cancel_right₀ hE, div_one]

/-- For $k \ge 1$ and $\delta > 1$, `mesAlpha δ k` lies in $((2k - 1)/k, (2k + 1)/(k + 1))$. -/
theorem mesAlpha_bounds {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 1 < δ) :
    (2 * (k : ℝ) - 1) / (k : ℝ) < mesAlpha δ k ∧
      mesAlpha δ k < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hE : 0 < 1 + (k : ℝ) * δ := by positivity
  rw [mesAlpha_def]
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hk0 hE]
    nlinarith
  · rw [div_lt_div_iff₀ hE hk1]
    nlinarith

/-- For $k \ge 1$ and $\delta > 1$, `mesAlpha δ k` lies in $(1, 2)$. -/
theorem mesAlpha_gt_one_lt_two {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 1 < δ) :
    1 < mesAlpha δ k ∧ mesAlpha δ k < 2 := by
  obtain ⟨hlo, hhi⟩ := mesAlpha_bounds hk hδ
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · have h1 : 1 ≤ (2 * (k : ℝ) - 1) / (k : ℝ) := (le_div_iff₀ hk0).2 (by linarith)
    exact lt_of_le_of_lt h1 hlo
  · have h2 : (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) < 2 := (div_lt_iff₀ hk1).2 (by linarith)
    exact lt_trans hhi h2

/-- The inverse transformation `mesAlpha · k` preserves irrationality for $k \ge 1$ and
$\delta > 1$. -/
theorem irrational_mesAlpha {k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ : 1 < δ) (hi : Irrational δ) :
    Irrational (mesAlpha δ k) := by
  rintro ⟨q, hq⟩
  have hδ_eq : δ = mesDelta (q : ℝ) k := by
    rw [hq]
    exact (mesDelta_mesAlpha hk hδ).symm
  have hrat : Irrational (mesDelta (q : ℝ) k) := hδ_eq ▸ hi
  apply hrat
  refine ⟨(2 - q) / ((k : ℚ) * q - 2 * (k : ℚ) + 1), ?_⟩
  rw [mesDelta_def]
  push_cast
  rfl

/-- For $k \ge 2$ and $(2k - 1)/k < \alpha < (2k + 1)/(k + 1)$, the auxiliary slope
$c = (2 - \alpha) / (\alpha - 1)$ lies in $(1/k, 1/(k - 1))$. -/
theorem c_slope_bounds {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hlo : (2 * (k : ℝ) - 1) / (k : ℝ) < α)
    (hhi : α < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1)) :
    1 / (k : ℝ) < (2 - α) / (α - 1) ∧
      (2 - α) / (α - 1) < 1 / ((k - 1 : ℕ) : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα1 : 1 < α := by
    have : 1 < (2 * (k : ℝ) - 1) / (k : ℝ) := (one_lt_div hk0).2 (by linarith)
    exact lt_trans this hlo
  have hsub_pos : 0 < α - 1 := sub_pos.2 hα1
  have hmul_lo := (div_lt_iff₀ hk0).1 hlo
  have hmul_hi := (lt_div_iff₀ hk1).1 hhi
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hk0 hsub_pos]
    linarith
  · rw [div_lt_div_iff₀ hsub_pos hkm1_pos, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    nlinarith

/-- Iterating the one-step Möbius slope reduction $k - 1$ times starting from
$c = (2 - \alpha) / (\alpha - 1)$ yields `mesDelta α k` for any $k \ge 1$ and $\alpha \neq 1$. -/
theorem iterStepSlope_c_slope {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : α ≠ 1) :
    Beatty.iterStepSlope ((2 - α) / (α - 1)) (k - 1) = mesDelta α k := by
  have hsub : α - 1 ≠ 0 := sub_ne_zero.2 hα
  have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [Beatty.iterStepSlope_def, mesDelta_def, hk_cast]
  have hden : 1 - ((k : ℝ) - 1) * ((2 - α) / (α - 1)) =
      ((k : ℝ) * α - 2 * (k : ℝ) + 1) / (α - 1) := by
    field_simp [hsub]
    ring
  rw [hden, div_div_div_cancel_right₀ hsub]

end MobiusTransform

/-!
## Self-generating quadratic irrational family
-/

section SelfGenerating

/-- Fixed-point quadratic irrational $\alpha_k = (k - 1 + \sqrt{k^2 + 1}) / k$ for
$k \in \mathbb{N}$, solving $\mathrm{mesDelta}\;\alpha_k\;k = \alpha_k$. -/
@[expose, nolint defsWithUnderscore] noncomputable def selfGenAlpha (k : ℕ) : ℝ :=
  ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) ^ 2 + 1)) / (k : ℝ)

/-- Definitional unfolding of `selfGenAlpha`. -/
theorem selfGenAlpha_def (k : ℕ) :
    selfGenAlpha k = ((k : ℝ) - 1 + Real.sqrt ((k : ℝ) ^ 2 + 1)) / (k : ℝ) :=
  rfl

/-- At $k = 2$, `selfGenAlpha 2` equals the golden ratio $\varphi$. -/
theorem selfGenAlpha_two : selfGenAlpha 2 = Real.goldenRatio := by
  rw [selfGenAlpha_def, Real.goldenRatio]
  norm_num

/-- For every $k \ge 1$, `selfGenAlpha k` lies in $((2k - 1)/k, (2k + 1)/(k + 1))$. -/
theorem selfGenAlpha_bounds {k : ℕ} (hk : 1 ≤ k) :
    (2 * (k : ℝ) - 1) / (k : ℝ) < selfGenAlpha k ∧
      selfGenAlpha k < (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsqrt_lo : (k : ℝ) < Real.sqrt ((k : ℝ) ^ 2 + 1) := by
    rw [Real.lt_sqrt hk0.le]
    linarith
  have hsqrt_hi : Real.sqrt ((k : ℝ) ^ 2 + 1) < ((k : ℝ) ^ 2 + (k : ℝ) + 1) / ((k : ℝ) + 1) := by
    rw [Real.sqrt_lt' (by positivity), div_pow, lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hk0]
  rw [selfGenAlpha_def]
  refine ⟨?_, ?_⟩
  · exact div_lt_div_of_pos_right (by linarith) hk0
  · rw [div_lt_div_iff₀ hk0 hk1]
    have hmul : Real.sqrt ((k : ℝ) ^ 2 + 1) * ((k : ℝ) + 1) < (k : ℝ) ^ 2 + (k : ℝ) + 1 :=
      (lt_div_iff₀ hk1).1 hsqrt_hi
    nlinarith

private lemma not_isSquare_sq_add_one {k : ℕ} (hk : 1 ≤ k) : ¬ IsSquare (k ^ 2 + 1) := by
  rintro ⟨m, hm⟩
  have h1 : k * k < m * m := by linarith
  have h2 : k < m := by nlinarith
  have h3 : (k + 1) * (k + 1) ≤ m * m := Nat.mul_le_mul h2 h2
  nlinarith

/-- For every $k \ge 1$, `selfGenAlpha k` is irrational. -/
theorem irrational_selfGenAlpha {k : ℕ} (hk : 1 ≤ k) : Irrational (selfGenAlpha k) := by
  have hsqrt : Irrational (Real.sqrt ((k ^ 2 + 1 : ℕ) : ℝ)) :=
    irrational_sqrt_natCast_iff.2 (not_isSquare_sq_add_one hk)
  have hadd : Irrational ((((k : ℤ) - 1 : ℤ) : ℝ) + Real.sqrt ((k ^ 2 + 1 : ℕ) : ℝ)) :=
    hsqrt.intCast_add ((k : ℤ) - 1)
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdiv :
      Irrational (((((k : ℤ) - 1 : ℤ) : ℝ) + Real.sqrt ((k ^ 2 + 1 : ℕ) : ℝ)) / (k : ℚ)) :=
    hadd.div_ratCast hk_ne
  convert hdiv using 1
  rw [selfGenAlpha_def]
  push_cast
  ring

/-- Fixed-point property `mesDelta (selfGenAlpha k) k = selfGenAlpha k` for $k \ge 1$. -/
theorem mesDelta_selfGenAlpha {k : ℕ} (hk : 1 ≤ k) :
    mesDelta (selfGenAlpha k) k = selfGenAlpha k := by
  have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
  have hsqrt_lo : (k : ℝ) < Real.sqrt ((k : ℝ) ^ 2 + 1) := by
    rw [Real.lt_sqrt hk0.le]
    linarith
  have hsq : Real.sqrt ((k : ℝ) ^ 2 + 1) ^ 2 = (k : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hnum : 2 - selfGenAlpha k =
      ((k : ℝ) + 1 - Real.sqrt ((k : ℝ) ^ 2 + 1)) / (k : ℝ) := by
    rw [selfGenAlpha_def]
    field_simp [hk0.ne']
    ring
  have hden : (k : ℝ) * selfGenAlpha k - 2 * (k : ℝ) + 1 =
      Real.sqrt ((k : ℝ) ^ 2 + 1) - (k : ℝ) := by
    rw [selfGenAlpha_def]
    field_simp [hk0.ne']
    ring
  have hden_ne : Real.sqrt ((k : ℝ) ^ 2 + 1) - (k : ℝ) ≠ 0 := by linarith
  rw [mesDelta_def, hnum, hden, selfGenAlpha_def,
    div_div, div_eq_div_iff (mul_ne_zero hk0.ne' hden_ne) hk0.ne']
  nlinarith

/-- Fixed-point property `mesAlpha (selfGenAlpha k) k = selfGenAlpha k` for $k \ge 1$. -/
theorem mesAlpha_selfGenAlpha {k : ℕ} (hk : 1 ≤ k) :
    mesAlpha (selfGenAlpha k) k = selfGenAlpha k := by
  obtain ⟨hlo, hhi⟩ := selfGenAlpha_bounds hk
  calc mesAlpha (selfGenAlpha k) k
      = mesAlpha (mesDelta (selfGenAlpha k) k) k := by rw [mesDelta_selfGenAlpha hk]
    _ = selfGenAlpha k := mesAlpha_mesDelta hk hlo hhi

end SelfGenerating

end Papers.arxiv_2305_15361
