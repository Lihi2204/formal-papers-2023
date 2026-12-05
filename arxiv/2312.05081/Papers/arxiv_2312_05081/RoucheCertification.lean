module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Arndt-Carlitz
   compositions", arXiv:2312.05081 (v1), https://arxiv.org/abs/2312.05081v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2312_05081.BallArithmetic
public import Papers.arxiv_2312_05081.SeriesDefs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Rouché Zero-Count Certification on `‖z‖ = 17 / 25`

This module certifies that the regularized denominator `denomTildeC z = (1 - z) * denomC z` has
total zero multiplicity `1` inside `Metric.ball (0 : ℂ) radiusR` (`radiusR = 17 / 25 = 0.68`) by
comparing it against the linear polynomial `5 - 8 * z` via `TauCeti.rouche_symm`.

On the boundary circle `Metric.sphere 0 radiusR`, conjugation symmetry reduces the symmetric Rouché
inequality `‖denomTildeC z - (5 - 8 * z)‖ < ‖denomTildeC z‖ + ‖5 - 8 * z‖` to the upper
semicircle, which is covered by finitely many stereographic subintervals evaluated rigorously using
`ComplexBall` arithmetic on a `9`-term truncation plus an explicit geometric tail bound.

## Main declarations

- `Papers.arxiv_2312_05081.stereoPos`: upper-semicircle stereographic parametrization on
  `Metric.sphere 0 R`.
- `Papers.arxiv_2312_05081.stereoPos_mem_sphere`,
  `Papers.arxiv_2312_05081.stereoPos_surj`,
  `Papers.arxiv_2312_05081.norm_stereoPos_sub_le`: sphere membership, upper-semicircle
  surjectivity, and Lipschitz bound for `stereoPos`.
- `Papers.arxiv_2312_05081.denomTildeC_rouche_sphere`: certified symmetric Rouché inequality on
  `Metric.sphere 0 radiusR`.
- `Papers.arxiv_2312_05081.finsum_analyticOrderNatAt_denomC_eq_one`: total zero multiplicity of
  `denomC` inside `Metric.ball 0 radiusR` equals `1`.

## Source correspondence

Supports Section 4 (isolation of the unique simple pole closest to the origin) of Helmut Prodinger,
*"Arndt-Carlitz compositions"* (`arXiv:2312.05081v1`).

## Formalization Notes

None in this module (the pole-isolation and numerical discrepancy are recorded in `PoleLocation`
and `Asymptotics`).
-/

@[expose] public section

namespace Papers.arxiv_2312_05081

open Complex Metric Set Filter Topology

/-! ### Stereographic parametrization on `Metric.sphere 0 R` -/

/-- Upper-semicircle stereographic parametrization on the circle of radius `R`. -/
noncomputable def stereoPos (sign : ℤ) (R t : ℝ) : ℂ :=
  ⟨sign * R * (1 - t ^ 2) / (1 + t ^ 2), R * (2 * t) / (1 + t ^ 2)⟩

/-- Definitional unfolding of `stereoPos`. -/
theorem stereoPos_def (sign : ℤ) (R t : ℝ) :
    stereoPos sign R t =
      ⟨sign * R * (1 - t ^ 2) / (1 + t ^ 2), R * (2 * t) / (1 + t ^ 2)⟩ :=
  rfl

/-- Points of `stereoPos sign R t` with `sign ∈ {1, -1}` lie on `Metric.sphere 0 R`. -/
theorem stereoPos_mem_sphere {sign : ℤ} {R : ℝ} (hR : 0 ≤ R) (hsign : sign = 1 ∨ sign = -1)
    (t : ℝ) : stereoPos sign R t ∈ sphere (0 : ℂ) R := by
  rw [mem_sphere_zero_iff_norm, stereoPos_def]
  have hden : 0 < 1 + t ^ 2 := by positivity
  have hs2 : (sign : ℝ) ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hnorm2 :
      ‖(⟨sign * R * (1 - t ^ 2) / (1 + t ^ 2), R * (2 * t) / (1 + t ^ 2)⟩ : ℂ)‖ ^ 2 =
        R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only
    field_simp [hden.ne']
    rw [hs2]
    ring
  nlinarith [norm_nonneg (⟨sign * R * (1 - t ^ 2) / (1 + t ^ 2),
    R * (2 * t) / (1 + t ^ 2)⟩ : ℂ)]

private lemma stereoPos_surj_branch {R : ℝ} {z : ℂ} (hR : 0 < R) (him : 0 ≤ z.im)
    (hzsq : z.re ^ 2 + z.im ^ 2 = R ^ 2) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hre : 0 ≤ (s : ℝ) * z.re) :
    ∃ t ∈ Icc (0 : ℝ) 1, stereoPos s R t = z := by
  have hden : 0 < R + (s : ℝ) * z.re := by nlinarith [sq_nonneg (R - (s : ℝ) * z.re)]
  have hs2 : (s : ℝ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let t := z.im / (R + (s : ℝ) * z.re)
  refine ⟨t, ⟨div_nonneg him hden.le, (div_le_one hden).mpr ?_⟩, ?_⟩
  · nlinarith [sq_nonneg (R + (s : ℝ) * z.re - z.im)]
  have ht1 : 1 + t ^ 2 = 2 * R / (R + (s : ℝ) * z.re) := by
    dsimp only [t]; field_simp [hden.ne']; nlinarith
  have ht2 : 1 - t ^ 2 = 2 * ((s : ℝ) * z.re) / (R + (s : ℝ) * z.re) := by
    dsimp only [t]; field_simp [hden.ne']; nlinarith
  apply Complex.ext <;> simp only [stereoPos_def]
  · rw [ht1, ht2]
    field_simp [hden.ne', hR.ne']
    rw [hs2, one_mul]
  · rw [ht1]; dsimp only [t]; field_simp [hden.ne', hR.ne']

/-- Surjectivity of `stereoPos sign R` over `t ∈ [0, 1]` onto the upper semicircle
`{z ∈ sphere 0 R | 0 ≤ z.im}`. -/
theorem stereoPos_surj {R : ℝ} {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) (him : 0 ≤ z.im) :
    ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧ ∃ t ∈ Icc (0 : ℝ) 1, stereoPos sign R t = z := by
  rw [mem_sphere_zero_iff_norm] at hz
  have hR : 0 ≤ R := hz ▸ norm_nonneg z
  have hzsq : z.re ^ 2 + z.im ^ 2 = R ^ 2 := by
    have h1 := Complex.sq_norm z; rw [Complex.normSq_apply, hz] at h1; linarith
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · refine ⟨1, Or.inl rfl, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hz0 : z = 0 := norm_eq_zero.mp hz
    subst hz0; apply Complex.ext <;> simp [stereoPos_def]
  · by_cases hre : 0 ≤ z.re
    · obtain ⟨t, ht, hst⟩ := stereoPos_surj_branch hRpos him hzsq (Or.inl rfl) (by simpa)
      exact ⟨1, Or.inl rfl, t, ht, hst⟩
    · obtain ⟨t, ht, hst⟩ := stereoPos_surj_branch hRpos him hzsq (Or.inr rfl)
        (by push Not at hre; norm_num; linarith)
      exact ⟨-1, Or.inr rfl, t, ht, hst⟩

/-- Lipschitz continuity of `stereoPos sign R` with constant `2 * R`. -/
theorem norm_stereoPos_sub_le {sign : ℤ} {R : ℝ} (hR : 0 ≤ R) (hsign : sign = 1 ∨ sign = -1)
    (t₁ t₂ : ℝ) : ‖stereoPos sign R t₁ - stereoPos sign R t₂‖ ≤ 2 * R * |t₁ - t₂| := by
  have hd1 : 0 < 1 + t₁ ^ 2 := by positivity
  have hd2 : 0 < 1 + t₂ ^ 2 := by positivity
  have hs2 : (sign : ℝ) ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
  have hsq : ‖stereoPos sign R t₁ - stereoPos sign R t₂‖ ^ 2 ≤ (2 * R * |t₁ - t₂|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [stereoPos_def, Complex.sub_re, Complex.sub_im, ← sq]
    have hprod : 1 ≤ (1 + t₁ ^ 2) * (1 + t₂ ^ 2) := by nlinarith [sq_nonneg t₁, sq_nonneg t₂]
    have hid :
        (sign * R * (1 - t₁ ^ 2) / (1 + t₁ ^ 2) - sign * R * (1 - t₂ ^ 2) / (1 + t₂ ^ 2)) ^ 2 +
          (R * (2 * t₁) / (1 + t₁ ^ 2) - R * (2 * t₂) / (1 + t₂ ^ 2)) ^ 2 =
        4 * R ^ 2 * (t₁ - t₂) ^ 2 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
      field_simp [hd1.ne', hd2.ne']
      calc
        R ^ 2 *
            (↑sign ^ 2 * ((1 - t₁ ^ 2) * (1 + t₂ ^ 2) - (1 + t₁ ^ 2) * (1 - t₂ ^ 2)) ^ 2 +
              2 ^ 2 * (t₁ * (1 + t₂ ^ 2) - (1 + t₁ ^ 2) * t₂) ^ 2) =
          R ^ 2 *
            (1 * ((1 - t₁ ^ 2) * (1 + t₂ ^ 2) - (1 + t₁ ^ 2) * (1 - t₂ ^ 2)) ^ 2 +
              2 ^ 2 * (t₁ * (1 + t₂ ^ 2) - (1 + t₁ ^ 2) * t₂) ^ 2) := by rw [hs2]
        _ = R ^ 2 * (1 + t₁ ^ 2) * (1 + t₂ ^ 2) * 4 * (t₁ - t₂) ^ 2 := by ring
    rw [hid]
    calc
      4 * R ^ 2 * (t₁ - t₂) ^ 2 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2))
          ≤ 4 * R ^ 2 * (t₁ - t₂) ^ 2 := div_le_self (by positivity) hprod
      _ = (2 * R * |t₁ - t₂|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-! ### Analytic truncation tail bounds on `Metric.closedBall 0 radiusR` -/

private lemma prod_le_prod_nonneg {f g : ℕ → ℝ} :
    ∀ {s : Finset ℕ}, (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) →
      ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert x s hx ih =>
    intro hf hfg; rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_le_mul (hfg x (Finset.mem_insert_self x s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf x (Finset.mem_insert_self x s)).trans (hfg x (Finset.mem_insert_self x s)))

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} :
    ∀ {s : Finset ℕ}, (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) →
      1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro ha; have hax := ha x (Finset.mem_insert_self x s)
    have ihs := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    nlinarith [mul_le_mul_of_nonneg_left ihs (sub_nonneg.mpr hax.2), hax.1, hsum]

private lemma sum_Ico_pow_two_add_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b c : ℕ) :
    ∑ l ∈ Finset.Ico a b, r ^ (2 * l + c) ≤ r ^ (2 * a + c) / (1 - r ^ 2) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have hden : 0 < 1 - r ^ 2 := sub_pos.mpr hr2_1
  rcases le_or_gt b a with hba | hab
  · simp only [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 _) hden.le
  · rw [Finset.sum_Ico_eq_sum_range]
    have hrew : (∑ j ∈ Finset.range (b - a), r ^ (2 * (a + j) + c)) =
        r ^ (2 * a + c) * ∑ j ∈ Finset.range (b - a), (r ^ 2) ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_add]; congr 1; lia
    rw [hrew, geom_sum_eq hr2_1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr2_0 _)) hden.le).trans_eq
        (one_div _))
      (pow_nonneg hr0 _)

private lemma prod_one_sub_norm_ge_of_bound {r lb : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : ‖z‖ ≤ r) {K₀ c : ℕ}
    (hlb : lb ≤ (∏ l ∈ Finset.range K₀, (1 - r ^ (2 * l + c))) *
      (1 - r ^ (2 * K₀ + c) / (1 - r ^ 2))) (k : ℕ) :
    lb ≤ ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + c))‖ := by
  have hfac : ∀ l, 0 ≤ 1 - r ^ (2 * l + c) ∧ 1 - r ^ (2 * l + c) ≤ 1 := fun l =>
    ⟨sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le), sub_le_self 1 (pow_nonneg hr0 _)⟩
  have hP0 : 0 ≤ ∏ l ∈ Finset.range K₀, (1 - r ^ (2 * l + c)) :=
    Finset.prod_nonneg fun l _ => (hfac l).1
  have hreal : (∏ l ∈ Finset.range K₀, (1 - r ^ (2 * l + c))) *
      (1 - r ^ (2 * K₀ + c) / (1 - r ^ 2)) ≤ ∏ l ∈ Finset.range k, (1 - r ^ (2 * l + c)) := by
    rcases le_or_gt k K₀ with hk | hk
    · have hsub : ∏ l ∈ Finset.range K₀, (1 - r ^ (2 * l + c)) ≤
          ∏ l ∈ Finset.range k, (1 - r ^ (2 * l + c)) := by
        rw [← Finset.prod_range_mul_prod_Ico (fun l => 1 - r ^ (2 * l + c)) hk]
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun l _ => (hfac l).1)
          ((prod_le_prod_nonneg (fun l _ => (hfac l).1) (fun l _ => (hfac l).2)).trans_eq
            (by simp))
      have ht0 : 0 ≤ r ^ (2 * K₀ + c) / (1 - r ^ 2) :=
        div_nonneg (pow_nonneg hr0 _) (sub_pos.mpr (by nlinarith)).le
      exact (mul_le_of_le_one_right hP0 (sub_le_self 1 ht0)).trans hsub
    · rw [← Finset.prod_range_mul_prod_Ico (fun l => 1 - r ^ (2 * l + c)) hk.le]
      refine mul_le_mul_of_nonneg_left ?_ hP0
      have h1 := one_sub_sum_le_prod_one_sub (a := fun l => r ^ (2 * l + c))
        (s := Finset.Ico K₀ k) fun l _ => ⟨pow_nonneg hr0 _, pow_le_one₀ hr0 hr1.le⟩
      exact (sub_le_sub_left (sum_Ico_pow_two_add_le hr0 hr1 K₀ k c) 1).trans h1
  refine hlb.trans (hreal.trans ?_); rw [norm_prod]
  exact prod_le_prod_nonneg (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hr0 hr1.le))
    fun l _ => norm_one_sub_pow_ge hz

private lemma norm_tsum_tail_le {f : ℕ → ℂ} {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hs : Summable f) (K d : ℕ) (hf : ∀ k ≥ K, ‖f k‖ ≤ C * r ^ (2 * k + d)) :
    ‖(∑' k, f k) - ∑ k ∈ Finset.range K, f k‖ ≤ C * r ^ (2 * K + d) / (1 - r ^ 2) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r; have hr2_1 : r ^ 2 < 1 := by nlinarith
  rw [sub_eq_of_eq_add ((hs.sum_add_tsum_nat_add K).symm.trans (add_comm _ _))]
  have hmaj : Summable fun k => (C * r ^ (2 * K + d)) * (r ^ 2) ^ k :=
    (summable_geometric_of_lt_one hr2_0 hr2_1).mul_left _
  have hbd : ∀ k, ‖f (k + K)‖ ≤ (C * r ^ (2 * K + d)) * (r ^ 2) ^ k := fun k => by
    refine (hf (k + K) (Nat.le_add_left K k)).trans_eq ?_
    rw [mul_assoc, ← pow_mul, ← pow_add]; congr 2; lia
  calc
    ‖∑' k, f (k + K)‖ ≤ ∑' k, ‖f (k + K)‖ :=
      norm_tsum_le_tsum_norm (hs.comp_injective (fun a b h => by lia)).norm
    _ ≤ ∑' k, (C * r ^ (2 * K + d)) * (r ^ 2) ^ k :=
      ((hs.comp_injective (fun a b h => by lia)).norm).tsum_le_tsum hbd hmaj
    _ = C * r ^ (2 * K + d) / (1 - r ^ 2) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr2_0 hr2_1, ← div_eq_mul_inv]

private lemma alpha_tail_le {term : ℂ → ℕ → ℂ} {r lb : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlb0 : 0 < lb) {z : ℂ} (hz : ‖z‖ ≤ r) {a b K : ℕ} (ha : 1 ≤ a) (hs : Summable (term z))
    (hterm : ∀ k, term z k =
      z ^ (2 * k + a) / ((1 - z ^ (2 * k + a)) * ∏ l ∈ Finset.range k, (1 - z ^ (2 * l + b))))
    (hpod : ∀ k, lb ≤ ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + b))‖) :
    ‖(∑' k, term z k) - ∑ k ∈ Finset.range K, term z k‖ ≤
      ((1 - r ^ (2 * K + a)) * lb)⁻¹ * r ^ (2 * K + a) / (1 - r ^ 2) := by
  refine norm_tsum_tail_le hr0 hr1 hs K a fun k hk => ?_
  rw [hterm k, norm_div, norm_pow, norm_mul, inv_mul_eq_div]
  have hpow : 1 - r ^ (2 * K + a) ≤ ‖1 - z ^ (2 * k + a)‖ := by
    linarith [norm_one_sub_pow_ge hz (m := 2 * k + a),
      pow_le_pow_of_le_one hr0 hr1.le (by lia : 2 * K + a ≤ 2 * k + a)]
  exact div_le_div₀ (pow_nonneg hr0 _) (pow_le_pow_left₀ (norm_nonneg _) hz _)
    (mul_pos (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by lia))) hlb0)
    (mul_le_mul hpow (hpod k) hlb0.le (norm_nonneg _))

private lemma beta_tail_le {term : ℂ → ℕ → ℂ} {r lb : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlb0 : 0 < lb) {z : ℂ} (hz : ‖z‖ ≤ r) {a K : ℕ} (hs : Summable (term z))
    (hterm : ∀ k, term z k =
      -(z ^ (2 * k + a) / ∏ l ∈ Finset.range (k + 1), (1 - z ^ (2 * l + a))))
    (hpod : ∀ k, lb ≤ ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + a))‖) :
    ‖(∑' k, term z k) - ∑ k ∈ Finset.range K, term z k‖ ≤
      lb⁻¹ * r ^ (2 * K + a) / (1 - r ^ 2) := by
  refine norm_tsum_tail_le hr0 hr1 hs K a fun k _ => ?_
  rw [hterm k, norm_neg, norm_div, norm_pow, inv_mul_eq_div]
  exact div_le_div₀ (pow_nonneg hr0 _) (pow_le_pow_left₀ (norm_nonneg _) hz _) hlb0 (hpod (k + 1))

private noncomputable def dtTrunc (K : ℕ) (z : ℂ) : ℂ :=
  ((1 - z) - z * ∑ k ∈ Finset.range K, alpha1Term z k) *
      (1 - ∑ k ∈ Finset.range K, betaZZTerm z k) -
    z * (∑ k ∈ Finset.range K, alphaZZTerm z k) * (∑ k ∈ Finset.range K, beta1Term z k)

private lemma denomTildeC_eq_split {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) radiusR) :
    denomTildeC z =
      ((1 - z) - z * ∑' k, alpha1Term z k) * (1 - betaZZC z) -
        z * (∑' k, alphaZZTerm z k) * beta1C z := by
  rw [mem_closedBall_zero_iff, radiusR_def] at hz
  have hne : 1 - z ≠ 0 := by
    simpa using one_sub_pow_ne_zero (lt_of_le_of_lt hz (by norm_num)) (m := 1) le_rfl
  rw [denomTildeC_def, denomC_def, alpha1C_def, alphaZZC_def]; field_simp [hne]; ring

private lemma dt_tail_bound {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) radiusR) :
    ‖denomTildeC z - dtTrunc 9 z‖ ≤ (65000 : ℝ) / 10 ^ 6 := by
  have hzr : ‖z‖ ≤ (17 / 25 : ℝ) := by simpa [mem_closedBall_zero_iff, radiusR_def] using hz
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_lt hzr (by norm_num))
  have hr0 : (0 : ℝ) ≤ 17 / 25 := by norm_num
  have hr1 : (17 / 25 : ℝ) < 1 := by norm_num
  have hpod : ∀ k, (16 / 100 : ℝ) ≤ ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 1))‖ :=
    prod_one_sub_norm_ge_of_bound hr0 hr1 hzr (K₀ := 4) (c := 1) (by
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]; norm_num)
  have hpev : ∀ k, (34 / 100 : ℝ) ≤ ‖∏ l ∈ Finset.range k, (1 - z ^ (2 * l + 2))‖ :=
    prod_one_sub_norm_ge_of_bound hr0 hr1 hzr (K₀ := 4) (c := 2) (by
      simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]; norm_num)
  have h_sa1_t := (alpha_tail_le hr0 hr1 (by norm_num) hzr (by norm_num) (summable_alpha1Term hzb)
    (alpha1Term_def z) hpod (K := 9)).trans (by norm_num : _ ≤ (52 : ℝ) / 10 ^ 4)
  have h_sa1_f : ‖∑' k, alpha1Term z k‖ ≤ 10 := by
    simpa using (alpha_tail_le hr0 hr1 (by norm_num) hzr (by norm_num) (summable_alpha1Term hzb)
      (alpha1Term_def z) hpod (K := 0)).trans (by norm_num : _ ≤ (10 : ℝ))
  have h_sazz_t := (alpha_tail_le hr0 hr1 (by norm_num) hzr (by norm_num)
    (summable_alphaZZTerm hzb) (alphaZZTerm_def z) hpev (K := 9)).trans
    (by norm_num : _ ≤ (17 : ℝ) / 10 ^ 4)
  have h_sazz_f : ‖∑' k, alphaZZTerm z k‖ ≤ 3 := by
    simpa using (alpha_tail_le hr0 hr1 (by norm_num) hzr (by norm_num) (summable_alphaZZTerm hzb)
      (alphaZZTerm_def z) hpev (K := 0)).trans (by norm_num : _ ≤ (3 : ℝ))
  have h_b1_t : ‖beta1C z - ∑ k ∈ Finset.range 9, beta1Term z k‖ ≤ 77 / 10 ^ 4 := by
    rw [beta1C_def]; exact (beta_tail_le hr0 hr1 (by norm_num) hzr (summable_beta1Term hzb)
      (beta1Term_def z) hpod (K := 9)).trans (by norm_num)
  have h_b1_f : ‖beta1C z‖ ≤ 8 := by
    rw [beta1C_def]; simpa using (beta_tail_le hr0 hr1 (by norm_num) hzr (summable_beta1Term hzb)
      (beta1Term_def z) hpod (K := 0)).trans (by norm_num : _ ≤ (8 : ℝ))
  have h_bzz_t : ‖betaZZC z - ∑ k ∈ Finset.range 9, betaZZTerm z k‖ ≤ 25 / 10 ^ 4 := by
    rw [betaZZC_def]; exact (beta_tail_le hr0 hr1 (by norm_num) hzr (summable_betaZZTerm hzb)
      (betaZZTerm_def z) hpev (K := 9)).trans (by norm_num)
  have h_bzz_f : ‖betaZZC z‖ ≤ 3 := by
    rw [betaZZC_def]; simpa using (beta_tail_le hr0 hr1 (by norm_num) hzr (summable_betaZZTerm hzb)
      (betaZZTerm_def z) hpev (K := 0)).trans (by norm_num : _ ≤ (3 : ℝ))
  let Sa1 := ∑' k, alpha1Term z k; let Sa1t := ∑ k ∈ Finset.range 9, alpha1Term z k
  let Sazz := ∑' k, alphaZZTerm z k; let Sazzt := ∑ k ∈ Finset.range 9, alphaZZTerm z k
  let B1t := ∑ k ∈ Finset.range 9, beta1Term z k; let Bzzt := ∑ k ∈ Finset.range 9, betaZZTerm z k
  have h_b1_sum : ‖B1t‖ ≤ 9 := by
    have h1 : ‖B1t‖ = ‖beta1C z - (beta1C z - B1t)‖ := by ring_nf
    linarith [norm_sub_le (beta1C z) (beta1C z - B1t)]
  have h_bzz_sum : ‖Bzzt‖ ≤ 4 := by
    have h1 : ‖Bzzt‖ = ‖betaZZC z - (betaZZC z - Bzzt)‖ := by ring_nf
    linarith [norm_sub_le (betaZZC z) (betaZZC z - Bzzt)]
  have hsplit : denomTildeC z - dtTrunc 9 z =
      ((1 - z - z * Sa1) * (Bzzt - betaZZC z) - z * (Sa1 - Sa1t) * (1 - Bzzt)) -
        (z * Sazz * (beta1C z - B1t) + z * (Sazz - Sazzt) * B1t) := by
    rw [denomTildeC_eq_split hz, dtTrunc]; ring
  have h1z : ‖1 - z - z * Sa1‖ ≤ 1 + ‖z‖ + ‖z‖ * ‖Sa1‖ :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]))
      (by rw [norm_mul]))
  have h1bzzt : ‖1 - Bzzt‖ ≤ 1 + ‖Bzzt‖ := (norm_sub_le (1 : ℂ) Bzzt).trans (by rw [norm_one])
  have hnorm_diff : ‖denomTildeC z - dtTrunc 9 z‖ ≤
      (1 + ‖z‖ + ‖z‖ * ‖Sa1‖) * ‖betaZZC z - Bzzt‖ + ‖z‖ * ‖Sa1 - Sa1t‖ * (1 + ‖Bzzt‖) +
        (‖z‖ * ‖Sazz‖ * ‖beta1C z - B1t‖ + ‖z‖ * ‖Sazz - Sazzt‖ * ‖B1t‖) := by
    rw [hsplit]
    have hsub1 := norm_sub_le ((1 - z - z * Sa1) * (Bzzt - betaZZC z) -
      z * (Sa1 - Sa1t) * (1 - Bzzt)) (z * Sazz * (beta1C z - B1t) + z * (Sazz - Sazzt) * B1t)
    have hsub2 := norm_sub_le ((1 - z - z * Sa1) * (Bzzt - betaZZC z))
      (z * (Sa1 - Sa1t) * (1 - Bzzt))
    have hadd3 := norm_add_le (z * Sazz * (beta1C z - B1t)) (z * (Sazz - Sazzt) * B1t)
    simp only [norm_mul] at hsub2 hadd3; rw [norm_sub_rev Bzzt] at hsub2
    have h1 := mul_le_mul h1z (le_refl ‖betaZZC z - Bzzt‖)
      (norm_nonneg (betaZZC z - Bzzt)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1bzzt
      (mul_nonneg (norm_nonneg z) (norm_nonneg (Sa1 - Sa1t)))
    linarith
  calc
    ‖denomTildeC z - dtTrunc 9 z‖
        ≤ (1 + (17 / 25 : ℝ) + (17 / 25) * 10) * (25 / 10 ^ 4) +
            (17 / 25 : ℝ) * (52 / 10 ^ 4) * (1 + 4) +
            ((17 / 25 : ℝ) * 3 * (77 / 10 ^ 4) + (17 / 25 : ℝ) * (17 / 10 ^ 4) * 9) := by
          refine hnorm_diff.trans ?_; gcongr
    _ ≤ (65000 : ℝ) / 10 ^ 6 := by norm_num

/-! ### Certified stereographic covering and Rouché zero count -/

private def dtTailBound : ℕ := 65000

private structure SeriesAccum where
  ok : Bool
  pow1 : ComplexBall
  pow2 : ComplexBall
  pOdd : ComplexBall
  pEven : ComplexBall
  sa1 : ComplexBall
  sazz : ComplexBall
  b1 : ComplexBall
  bzz : ComplexBall

private def stepK (zBall : ComplexBall) (dz k : ℕ) (acc : SeriesAccum) : SeriesAccum :=
  let pow3 := stepPow (2 * k + 3) zBall acc.pow2 dz
  let pow4 := stepPow (2 * k + 4) zBall pow3 dz
  let ok' := acc.ok && acc.pow1.invOk && acc.pow2.invOk && pow3.invOk
  let pOdd' := acc.pOdd.mul acc.pow1.invOneSub
  let pEven' := acc.pEven.mul acc.pow2.invOneSub
  ⟨ok', pow3, pow4, pOdd', pEven',
    acc.sa1.add (acc.pow2.divOneSub.mul acc.pOdd),
    acc.sazz.add (pow3.divOneSub.mul acc.pEven),
    acc.b1.sub (acc.pow1.mul pOdd'), acc.bzz.sub (acc.pow2.mul pEven')⟩

private def runSteps (zBall : ComplexBall) (dz : ℕ) : ℕ → SeriesAccum
  | 0 =>
    let one := ComplexBall.const scaleFactor 0; let zero := ComplexBall.const 0 0
    ⟨true, zBall, stepPow 2 zBall zBall dz, one, one, zero, zero, zero, zero⟩
  | k + 1 => stepK zBall dz k (runSteps zBall dz k)

private lemma runSteps_valid {zBall : ComplexBall} {dz : ℕ} {Iset : Set ℂ} {z₀ : ℂ}
    (hI : ∀ z ∈ Iset, ‖z‖ ≤ (17 / 25 : ℝ))
    (hvar : ∀ z ∈ Iset, ‖z - z₀‖ ≤ (dz : ℝ) / scaleFactor)
    (hzB : zBall.Valid id Iset z₀) :
    ∀ K : ℕ, (runSteps zBall dz K).ok = true →
      (runSteps zBall dz K).pow1.Valid (fun z => z ^ (2 * K + 1)) Iset z₀ ∧
      (runSteps zBall dz K).pow2.Valid (fun z => z ^ (2 * K + 2)) Iset z₀ ∧
      (runSteps zBall dz K).pOdd.Valid
        (fun z => ∏ l ∈ Finset.range K, (1 - z ^ (2 * l + 1))⁻¹) Iset z₀ ∧
      (runSteps zBall dz K).pEven.Valid
        (fun z => ∏ l ∈ Finset.range K, (1 - z ^ (2 * l + 2))⁻¹) Iset z₀ ∧
      (runSteps zBall dz K).sa1.Valid
        (fun z => ∑ k ∈ Finset.range K, alpha1Term z k) Iset z₀ ∧
      (runSteps zBall dz K).sazz.Valid
        (fun z => ∑ k ∈ Finset.range K, alphaZZTerm z k) Iset z₀ ∧
      (runSteps zBall dz K).b1.Valid
        (fun z => ∑ k ∈ Finset.range K, beta1Term z k) Iset z₀ ∧
      (runSteps zBall dz K).bzz.Valid
        (fun z => ∑ k ∈ Finset.range K, betaZZTerm z k) Iset z₀
  | 0, _ => by
    have hone : (ComplexBall.const scaleFactor 0).Valid (fun _ => (1 : ℂ)) Iset z₀ := by
      convert ComplexBall.const_valid scaleFactor 0 hzB.1 using 2
      simp [show (scaleFactor : ℂ) ≠ 0 by norm_num [scaleFactor_def]]
    have hzero : (ComplexBall.const 0 0).Valid (fun _ => (0 : ℂ)) Iset z₀ := by
      convert ComplexBall.const_valid 0 0 hzB.1 using 2; simp
    have hp1 : zBall.Valid (fun z => z ^ 1) Iset z₀ := by convert hzB using 2; simp
    exact ⟨hp1, stepPow_valid hI hvar hzB hp1, hone, hone, hzero, hzero, hzero, hzero⟩
  | K + 1, hok => by
    simp only [runSteps, stepK, Bool.and_eq_true] at hok ⊢
    rcases hok with ⟨⟨⟨hokK, hok1⟩, hok2⟩, hok3⟩
    obtain ⟨hp1, hp2, hpo, hpe, hsa1, hsazz, hb1, hbzz⟩ := runSteps_valid hI hvar hzB K hokK
    have hp3 := stepPow_valid hI hvar hzB hp2; have hp4 := stepPow_valid hI hvar hzB hp3
    have hinv1 := ComplexBall.invOneSub_valid hp1 hok1
    have hinv2 := ComplexBall.invOneSub_valid hp2 hok2
    have hdiv2 := ComplexBall.divOneSub_valid hp2 hok2
    have hdiv3 := ComplexBall.divOneSub_valid hp3 hok3
    have hpo' := ComplexBall.mul_valid hpo hinv1
    have hpe' := ComplexBall.mul_valid hpe hinv2
    refine ⟨hp3, hp4, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Finset.prod_range_succ] using hpo'
    · simpa only [Finset.prod_range_succ] using hpe'
    · convert ComplexBall.add_valid hsa1 (ComplexBall.mul_valid hdiv2 hpo) using 2 with z
      rw [Finset.sum_range_succ, alpha1Term_def, div_eq_mul_inv, mul_inv,
        ← Finset.prod_inv_distrib]; ring
    · convert ComplexBall.add_valid hsazz (ComplexBall.mul_valid hdiv3 hpe) using 2 with z
      rw [Finset.sum_range_succ, alphaZZTerm_def, div_eq_mul_inv, mul_inv,
        ← Finset.prod_inv_distrib]; ring
    · refine (ComplexBall.sub_valid hb1 (ComplexBall.mul_valid hp1 hpo')).congr fun z _ => ?_
      rw [Finset.sum_range_succ, beta1Term_def, Finset.prod_range_succ, Finset.prod_inv_distrib,
        sub_eq_add_neg, div_eq_mul_inv, mul_inv]
    · refine (ComplexBall.sub_valid hbzz (ComplexBall.mul_valid hp2 hpe')).congr fun z _ => ?_
      rw [Finset.sum_range_succ, betaZZTerm_def, Finset.prod_range_succ, Finset.prod_inv_distrib,
        sub_eq_add_neg, div_eq_mul_inv, mul_inv]

private def checkInterval (sign : ℤ) (acc w : ℕ) : Bool :=
  let p : ℤ := 2 * acc + w; let den : ℤ := 1024 * 1024 + p * p
  let zRe := roundDiv (sign * 17 * scaleFactor * (1024 * 1024 - p * p)) (25 * den)
  let zIm := roundDiv (17 * scaleFactor * (2 * 1024 * p)) (25 * den)
  let dz := ceilDiv (17 * w * scaleFactor) (25 * 512)
  let zBall : ComplexBall := ⟨zRe, zIm, 1, 680000, dz⟩
  let st := runSteps zBall dz 9; let one := ComplexBall.const scaleFactor 0
  let f1 := (one.sub zBall).sub (zBall.mul st.sa1); let f2 := one.sub st.bzz
  let dt := (f1.mul f2).sub ((zBall.mul st.sazz).mul st.b1)
  let g := (ComplexBall.const (5 * scaleFactor) 0).sub
    ((ComplexBall.const (8 * scaleFactor) 0).mul zBall)
  let diff := dt.sub g
  st.ok && ((normUb diff.re diff.im + diff.err + diff.var : ℤ) + 2 * dtTailBound <
    ((normLb dt.re dt.im : ℤ) - dt.err - dt.var) +
      ((normLb g.re g.im : ℤ) - g.err - g.var))

private def checkSeg (sign : ℤ) : ℕ → ℕ → List ℕ → Bool
  | acc, target, [] => acc == target
  | acc, target, w :: ws => checkInterval sign acc w && checkSeg sign (acc + w) target ws

private def q1a : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def q1b : List ℕ := [1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]
private def q1c : List ℕ := [3, 3, 4, 4, 4, 5, 5, 6, 6, 7, 7, 8, 9, 10, 11, 12, 13, 14]
private def q1d : List ℕ := [15, 16, 17, 18, 19, 20, 21, 22, 22, 23, 24, 25, 26, 27, 28, 6]
private def q2Widths : List ℕ :=
  [49, 31, 29, 29, 30, 30, 30, 29, 28, 27, 26, 26, 26, 26, 26, 27, 28, 15]

private theorem checkSeg_q1a : checkSeg 1 0 18 q1a = true := by decide
private theorem checkSeg_q1b : checkSeg 1 18 52 q1b = true := by decide
private theorem checkSeg_q1c : checkSeg 1 52 183 q1c = true := by decide
private theorem checkSeg_q1d : checkSeg 1 183 512 q1d = true := by decide
private theorem checkSeg_q2 : checkSeg (-1) 0 512 q2Widths = true := by decide

private lemma norm_lb_of_valid {B : ComplexBall} {fn : ℂ → ℂ} {Iset : Set ℂ} {z₀ z : ℂ}
    (hB : B.Valid fn Iset z₀) (hz : z ∈ Iset) :
    (((normLb B.re B.im : ℤ) - B.err - B.var : ℤ) : ℝ) / scaleFactor ≤ ‖fn z‖ := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor_def]
  have h1' := norm_sub_norm_le (fn z₀) (fn z₀ - fn z)
  rw [show fn z₀ - (fn z₀ - fn z) = fn z by ring, norm_sub_rev (fn z₀)] at h1'
  have h2' := norm_sub_norm_le B.center (B.center - fn z₀)
  rw [show B.center - (B.center - fn z₀) = fn z₀ by ring, norm_sub_rev B.center] at h2'
  have hc : (normLb B.re B.im : ℝ) / scaleFactor ≤ ‖B.center‖ := by
    rw [ComplexBall.center_def, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (normLb_le_norm _ _) hSR.le
  push_cast
  linarith [hB.2.1, hB.2.2.2 _ hz, sub_div (normLb B.re B.im : ℝ) B.err scaleFactor,
    sub_div ((normLb B.re B.im : ℝ) - B.err) B.var scaleFactor]

private lemma checkInterval_sound {sign : ℤ} (hsign : sign = 1 ∨ sign = -1) {acc w : ℕ}
    (hok : checkInterval sign acc w = true) {z : ℂ}
    (hz : ∃ t ∈ Icc ((acc : ℝ) / 512) (((acc + w : ℕ) : ℝ) / 512),
      z = stereoPos sign radiusR t) :
    ‖denomTildeC z - (5 - 8 * z)‖ < ‖denomTildeC z‖ + ‖5 - 8 * z‖ := by
  have hSR : (0 : ℝ) < scaleFactor := by norm_num [scaleFactor_def]
  obtain ⟨t, htI, rfl⟩ := hz
  let Iset : Set ℂ := {u | ∃ s ∈ Icc ((acc : ℝ) / 512) (((acc + w : ℕ) : ℝ) / 512),
    u = stereoPos sign radiusR s}
  let p : ℤ := 2 * acc + w; let t₀ : ℝ := (p : ℝ) / 1024; let z₀ : ℂ := stereoPos sign radiusR t₀
  have ht₀I : t₀ ∈ Icc ((acc : ℝ) / 512) (((acc + w : ℕ) : ℝ) / 512) := by
    have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    refine ⟨?_, ?_⟩
    · dsimp [t₀, p]; push_cast; linarith
    · dsimp [t₀, p]; push_cast; linarith
  have hz₀I : z₀ ∈ Iset := ⟨t₀, ht₀I, rfl⟩
  have hI_bd : ∀ u ∈ Iset, ‖u‖ ≤ (17 / 25 : ℝ) := by
    rintro _ ⟨u, _, rfl⟩
    have hm := stereoPos_mem_sphere (sign := sign) (R := radiusR)
      (by rw [radiusR_def]; norm_num) hsign u
    rw [mem_sphere_zero_iff_norm, radiusR_def] at hm; exact hm.le
  have hI_cb : ∀ u ∈ Iset, u ∈ closedBall (0 : ℂ) radiusR := fun u hu => by
    rw [mem_closedBall_zero_iff, radiusR_def]; exact hI_bd u hu
  let dz := ceilDiv (17 * w * scaleFactor) (25 * 512)
  have hI_var : ∀ y ∈ Iset, ‖y - z₀‖ ≤ (dz : ℝ) / scaleFactor := by
    rintro _ ⟨u, hu, rfl⟩
    have hsub := norm_stereoPos_sub_le (R := radiusR) (by rw [radiusR_def]; norm_num) hsign u t₀
    have habs : |u - t₀| ≤ (w : ℝ) / 1024 := by
      rw [abs_le]; dsimp [t₀, p]; push_cast at hu ⊢; constructor <;> linarith [hu.1, hu.2]
    have h1 : 2 * radiusR * |u - t₀| ≤ ((17 * w * scaleFactor : ℕ) : ℝ) / (25 * 512) /
        scaleFactor := by
      rw [radiusR_def]
      calc
        2 * (17 / 25 : ℝ) * |u - t₀|
            ≤ 2 * (17 / 25 : ℝ) * (w / 1024) := by gcongr
        _ = ((17 * w * scaleFactor : ℕ) : ℝ) / (25 * 512) / scaleFactor := by
            push_cast; field_simp [hSR.ne']; ring
    have hceil : ((17 * w * scaleFactor : ℕ) : ℝ) / (25 * 512) ≤ dz := by
      simpa only [dz, Nat.cast_mul, Nat.cast_ofNat] using
        le_ceilDiv (17 * w * scaleFactor) (by decide : 0 < 25 * 512)
    exact hsub.trans (h1.trans (div_le_div_of_nonneg_right hceil hSR.le))
  let den : ℤ := 1024 * 1024 + p * p
  let zRe := roundDiv (sign * 17 * scaleFactor * (1024 * 1024 - p * p)) (25 * den)
  let zIm := roundDiv (17 * scaleFactor * (2 * 1024 * p)) (25 * den)
  let zBall : ComplexBall := ⟨zRe, zIm, 1, 680000, dz⟩
  have hzB : zBall.Valid id Iset z₀ := by
    refine ⟨hz₀I, ?_, fun y hy => ?_, hI_var⟩
    · have hden_pos : (0 : ℤ) < 25 * den := by dsimp [den]; positivity
      let r1 : ℝ := ((sign * 17 * scaleFactor * (1024 * 1024 - p * p) : ℤ) : ℝ) / (25 * den)
      let r2 : ℝ := ((17 * scaleFactor * (2 * 1024 * p) : ℤ) : ℝ) / (25 * den)
      have hre : z₀.re = r1 / scaleFactor := by
        simp only [z₀, stereoPos_def, radiusR_def, t₀, r1, den]; push_cast
        field_simp [hSR.ne', (show (1024 : ℝ) ^ 2 + (p : ℝ) ^ 2 ≠ 0 by positivity)]; ring
      have him : z₀.im = r2 / scaleFactor := by
        simp only [z₀, stereoPos_def, radiusR_def, t₀, r2, den]; push_cast
        field_simp [hSR.ne', (show (1024 : ℝ) ^ 2 + (p : ℝ) ^ 2 ≠ 0 by positivity)]; ring
      have hz₀eq : z₀ = ((r1 : ℂ) + (r2 : ℂ) * I) / (scaleFactor : ℝ) := by
        apply Complex.ext
        · rw [hre, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        · rw [him, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
      dsimp only [id]
      rw [hz₀eq, Complex.ofReal_natCast, ComplexBall.center_def, ← sub_div, norm_div,
        Complex.norm_natCast]
      have hnr : ‖((r1 : ℂ) + (r2 : ℂ) * I) - ((zBall.re : ℂ) + (zBall.im : ℂ) * I)‖ ≤
          (zBall.err : ℝ) := by
        have hpair := norm_round_pair_le
          (xa := sign * 17 * scaleFactor * (1024 * 1024 - p * p))
          (ya := 17 * scaleFactor * (2 * 1024 * p)) hden_pos
        have heq : ((r1 : ℂ) + (r2 : ℂ) * I) - ((zBall.re : ℂ) + (zBall.im : ℂ) * I) =
            (((sign * 17 * scaleFactor * (1024 * 1024 - p * p) : ℤ) : ℂ) / ((25 * den : ℤ) : ℂ) -
              (roundDiv (sign * 17 * scaleFactor * (1024 * 1024 - p * p)) (25 * den) : ℂ)) +
            (((17 * scaleFactor * (2 * 1024 * p) : ℤ) : ℂ) / ((25 * den : ℤ) : ℂ) -
              (roundDiv (17 * scaleFactor * (2 * 1024 * p)) (25 * den) : ℂ)) * I := by
          dsimp only [zBall, zRe, zIm, r1, r2]; push_cast; ring
        rw [heq]; simpa [zBall] using hpair
      exact div_le_div_of_nonneg_right hnr hSR.le
    · simpa [scaleFactor_def] using (hI_bd y hy).trans_eq (by norm_num [scaleFactor_def])
  dsimp only [checkInterval] at hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hst_ok, hmargin⟩ := hok
  let st := runSteps zBall dz 9
  obtain ⟨_, _, _, _, hsa1, hsazz, hb1, hbzz⟩ := runSteps_valid hI_bd hI_var hzB 9 hst_ok
  let one := ComplexBall.const scaleFactor 0
  have hone : one.Valid (fun _ => (1 : ℂ)) Iset z₀ := by
    convert ComplexBall.const_valid scaleFactor 0 hz₀I using 2
    simp [show (scaleFactor : ℂ) ≠ 0 by exact_mod_cast hSR.ne']
  have h5 : (ComplexBall.const (5 * scaleFactor) 0).Valid (fun _ => (5 : ℂ)) Iset z₀ := by
    convert ComplexBall.const_valid (5 * scaleFactor) 0 hz₀I using 2
    push_cast; simp [show (scaleFactor : ℂ) ≠ 0 by exact_mod_cast hSR.ne']
  have h8 : (ComplexBall.const (8 * scaleFactor) 0).Valid (fun _ => (8 : ℂ)) Iset z₀ := by
    convert ComplexBall.const_valid (8 * scaleFactor) 0 hz₀I using 2
    push_cast; simp [show (scaleFactor : ℂ) ≠ 0 by exact_mod_cast hSR.ne']
  let f1 := (one.sub zBall).sub (zBall.mul st.sa1); let f2 := one.sub st.bzz
  let dt := (f1.mul f2).sub ((zBall.mul st.sazz).mul st.b1)
  let g := (ComplexBall.const (5 * scaleFactor) 0).sub
    ((ComplexBall.const (8 * scaleFactor) 0).mul zBall)
  let diff := dt.sub g
  have hdt : dt.Valid (dtTrunc 9) Iset z₀ := by
    refine (ComplexBall.sub_valid (ComplexBall.mul_valid
      (ComplexBall.sub_valid (ComplexBall.sub_valid hone hzB)
        (ComplexBall.mul_valid hzB hsa1))
      (ComplexBall.sub_valid hone hbzz))
      (ComplexBall.mul_valid (ComplexBall.mul_valid hzB hsazz) hb1)).congr fun x _ => ?_
    simp [dtTrunc]
  have hg : g.Valid (fun w => 5 - 8 * w) Iset z₀ :=
    ComplexBall.sub_valid h5 (ComplexBall.mul_valid h8 hzB)
  have hdiff : diff.Valid (fun w => dtTrunc 9 w - (5 - 8 * w)) Iset z₀ :=
    ComplexBall.sub_valid hdt hg
  have hzI : stereoPos sign radiusR t ∈ Iset := ⟨t, htI, rfl⟩
  let zpt := stereoPos sign radiusR t
  have h1 := norm_lb_of_valid hdt hzI
  have h2 := norm_lb_of_valid hg hzI
  have hvar_z : ‖(dtTrunc 9 zpt - (5 - 8 * zpt)) - (dtTrunc 9 z₀ - (5 - 8 * z₀))‖ ≤
      (diff.var : ℝ) / scaleFactor := hdiff.2.2.2 zpt hzI
  have h3 := diff.maxN_of_tri (f := fun w => dtTrunc 9 w - (5 - 8 * w)) (z := zpt) (z₀ := z₀)
    hdiff.2.1 hvar_z
  have htail := dt_tail_bound (hI_cb _ hzI)
  have htri_dt : ‖dtTrunc 9 zpt‖ - ‖denomTildeC zpt - dtTrunc 9 zpt‖ ≤ ‖denomTildeC zpt‖ := by
    have ht := norm_sub_norm_le (dtTrunc 9 zpt) (dtTrunc 9 zpt - denomTildeC zpt)
    rw [show dtTrunc 9 zpt - (dtTrunc 9 zpt - denomTildeC zpt) = denomTildeC zpt by ring,
      norm_sub_rev (dtTrunc 9 zpt)] at ht
    exact ht
  have htri_diff : ‖denomTildeC zpt - (5 - 8 * zpt)‖ ≤
      ‖denomTildeC zpt - dtTrunc 9 zpt‖ + ‖dtTrunc 9 zpt - (5 - 8 * zpt)‖ := by
    rw [show denomTildeC zpt - (5 - 8 * zpt) =
      (denomTildeC zpt - dtTrunc 9 zpt) + (dtTrunc 9 zpt - (5 - 8 * zpt)) by ring]
    exact norm_add_le _ _
  have hmR : ((normUb diff.re diff.im + diff.err + diff.var : ℤ) + 2 * dtTailBound : ℝ) <
      (((normLb dt.re dt.im : ℤ) - dt.err - dt.var) +
        ((normLb g.re g.im : ℤ) - g.err - g.var) : ℝ) := by
    have hlt_int : ((normUb diff.re diff.im + diff.err + diff.var : ℤ) + 2 * dtTailBound) <
        (((normLb dt.re dt.im : ℤ) - dt.err - dt.var) +
          ((normLb g.re g.im : ℤ) - g.err - g.var)) := hmargin
    exact_mod_cast hlt_int
  have hDt : (dtTailBound : ℝ) / scaleFactor = (65000 : ℝ) / 10 ^ 6 := by
    norm_num [dtTailBound, scaleFactor_def]
  have hlt := div_lt_div_of_pos_right hmR hSR
  have h1' : ((normLb dt.re dt.im : ℝ) - dt.err - dt.var) / scaleFactor ≤ ‖dtTrunc 9 zpt‖ := by
    push_cast at h1 ⊢; exact h1
  have h2' : ((normLb g.re g.im : ℝ) - g.err - g.var) / scaleFactor ≤ ‖5 - 8 * zpt‖ := by
    push_cast at h2 ⊢; exact h2
  have h3' : ‖dtTrunc 9 zpt - (5 - 8 * zpt)‖ ≤
      ((normUb diff.re diff.im : ℝ) + diff.err + diff.var) / scaleFactor := by
    push_cast at h3 ⊢; exact h3
  have hlt' : ((normUb diff.re diff.im : ℝ) + diff.err + diff.var) / scaleFactor +
      2 * ((65000 : ℝ) / 10 ^ 6) <
      ((normLb dt.re dt.im : ℝ) - dt.err - dt.var) / scaleFactor +
        ((normLb g.re g.im : ℝ) - g.err - g.var) / scaleFactor := by
    rw [add_div, add_div, mul_div_assoc, hDt] at hlt
    simpa [add_div] using hlt
  calc
    ‖denomTildeC zpt - (5 - 8 * zpt)‖
        ≤ ‖denomTildeC zpt - dtTrunc 9 zpt‖ + ‖dtTrunc 9 zpt - (5 - 8 * zpt)‖ := htri_diff
    _ ≤ (65000 : ℝ) / 10 ^ 6 + ((normUb diff.re diff.im : ℝ) + diff.err + diff.var) /
          scaleFactor := add_le_add htail h3'
    _ < (((normLb dt.re dt.im : ℝ) - dt.err - dt.var) / scaleFactor -
          (65000 : ℝ) / 10 ^ 6) +
          ((normLb g.re g.im : ℝ) - g.err - g.var) / scaleFactor := by linarith
    _ ≤ (‖dtTrunc 9 zpt‖ - ‖denomTildeC zpt - dtTrunc 9 zpt‖) + ‖5 - 8 * zpt‖ := by
          linarith [htail, h1', h2']
    _ ≤ ‖denomTildeC zpt‖ + ‖5 - 8 * zpt‖ := add_le_add htri_dt le_rfl

private lemma checkSeg_sound {sign : ℤ} (hsign : sign = 1 ∨ sign = -1) :
    ∀ (acc target : ℕ) (ws : List ℕ), checkSeg sign acc target ws = true →
      ∀ {t : ℝ}, t ∈ Icc ((acc : ℝ) / 512) ((target : ℝ) / 512) → acc < target →
        ‖denomTildeC (stereoPos sign radiusR t) - (5 - 8 * stereoPos sign radiusR t)‖ <
          ‖denomTildeC (stereoPos sign radiusR t)‖ + ‖5 - 8 * stereoPos sign radiusR t‖
  | _, _, [], hok, _, _, hlt => by
    simp only [checkSeg, beq_iff_eq] at hok; exact False.elim (by omega)
  | acc, target, [w], hok, t, ht, _ => by
    simp only [checkSeg, Bool.and_eq_true, beq_iff_eq] at hok
    have hw : acc + w = target := by simpa using hok.2
    exact checkInterval_sound hsign hok.1 ⟨t, ⟨ht.1, by rw [hw]; exact ht.2⟩, rfl⟩
  | acc, target, w :: w' :: ws, hok, t, ht, hlt => by
    have hok' :
        checkInterval sign acc w = true ∧ checkSeg sign (acc + w) target (w' :: ws) = true := by
      simpa [checkSeg] using hok
    by_cases hle : t ≤ ((acc + w : ℕ) : ℝ) / 512
    · exact checkInterval_sound hsign hok'.1 ⟨t, ⟨ht.1, hle⟩, rfl⟩
    · push Not at hle
      have hlt' : acc + w < target := by
        by_contra hge; push Not at hge
        have h1 : (target : ℝ) / 512 ≤ ((acc + w : ℕ) : ℝ) / 512 :=
          div_le_div_of_nonneg_right (by exact_mod_cast hge) (by norm_num)
        linarith [ht.2]
      exact checkSeg_sound hsign (acc + w) target (w' :: ws) hok'.2 ⟨hle.le, ht.2⟩ hlt'

/-- Symmetric Rouché comparison between `denomTildeC` and `z ↦ 5 - 8 * z` on
`Metric.sphere 0 radiusR`. -/
theorem denomTildeC_rouche_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) radiusR) :
    ‖denomTildeC z - (5 - 8 * z)‖ < ‖denomTildeC z‖ + ‖5 - 8 * z‖ := by
  have h_pos : ∀ w ∈ sphere (0 : ℂ) radiusR, 0 ≤ w.im →
      ‖denomTildeC w - (5 - 8 * w)‖ < ‖denomTildeC w‖ + ‖5 - 8 * w‖ := by
    intro w hw him
    obtain ⟨sign, hsign, t, ht, rfl⟩ := stereoPos_surj hw him
    rcases hsign with rfl | rfl
    · by_cases h1 : t ≤ (18 : ℝ) / 512
      · exact checkSeg_sound (Or.inl rfl) 0 18 q1a checkSeg_q1a
          ⟨by simpa using ht.1, h1⟩ (by norm_num)
      · by_cases h2 : t ≤ (52 : ℝ) / 512
        · exact checkSeg_sound (Or.inl rfl) 18 52 q1b checkSeg_q1b
            ⟨(not_le.mp h1).le, h2⟩ (by norm_num)
        · by_cases h3 : t ≤ (183 : ℝ) / 512
          · exact checkSeg_sound (Or.inl rfl) 52 183 q1c checkSeg_q1c
              ⟨(not_le.mp h2).le, h3⟩ (by norm_num)
          · exact checkSeg_sound (Or.inl rfl) 183 512 q1d checkSeg_q1d
              ⟨(not_le.mp h3).le, by simpa using ht.2⟩ (by norm_num)
    · exact checkSeg_sound (Or.inr rfl) 0 512 q2Widths checkSeg_q2
        ⟨by simpa using ht.1, by simpa using ht.2⟩ (by norm_num)
  by_cases him : 0 ≤ z.im
  · exact h_pos z hz him
  · push Not at him
    have hstar : star z ∈ sphere (0 : ℂ) radiusR := by
      simpa [mem_sphere_zero_iff_norm, norm_star] using hz
    have him' : 0 ≤ (star z).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    have hs := h_pos (star z) hstar him'
    have hdiff : star (denomTildeC z - (5 - 8 * z)) = denomTildeC (star z) - (5 - 8 * star z) := by
      rw [denomTildeC_star]; simp only [star_sub, star_mul, star_ofNat, mul_comm (star z) 8]
    have hg : star (5 - 8 * z) = 5 - 8 * star z := by
      simp only [star_sub, star_mul, star_ofNat, mul_comm (star z) 8]
    rw [← hdiff, norm_star, denomTildeC_star, norm_star, ← hg, norm_star] at hs
    exact hs

/-- Total zero multiplicity of `denomC` inside `Metric.ball 0 radiusR` equals `1`. -/
theorem finsum_analyticOrderNatAt_denomC_eq_one :
    (∑ᶠ z ∈ ball (0 : ℂ) radiusR, analyticOrderNatAt denomC z) = 1 := by
  classical
  have hcb : closedBall (0 : ℂ) radiusR ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by rw [radiusR_def]; norm_num)
  have hdt : AnalyticOnNhd ℂ denomTildeC (closedBall (0 : ℂ) radiusR) :=
    analyticOnNhd_denomTildeC.mono hcb
  have hg : AnalyticOnNhd ℂ (fun w : ℂ => 5 - 8 * w) (closedBall (0 : ℂ) radiusR) :=
    fun w _ => (analyticAt_const (v := (5 : ℂ))).sub
      ((analyticAt_const (v := (8 : ℂ))).mul analyticAt_id)
  have hrouche := TauCeti.rouche_symm hdt hg fun _ hz => denomTildeC_rouche_sphere hz
  have h58_mem : (5 / 8 : ℂ) ∈ ball (0 : ℂ) radiusR := by
    rw [mem_ball_zero_iff, radiusR_def]; norm_num
  have hord58 : analyticOrderNatAt (fun w : ℂ => 5 - 8 * w) (5 / 8 : ℂ) = 1 := by
    have hA : AnalyticAt ℂ (fun w : ℂ => 5 - 8 * w) (5 / 8 : ℂ) :=
      (analyticAt_const (v := (5 : ℂ))).sub ((analyticAt_const (v := (8 : ℂ))).mul analyticAt_id)
    have hderiv : deriv (fun w : ℂ => 5 - 8 * w) (5 / 8 : ℂ) = -8 := by
      simp
    have h1 := hA.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by norm_num)
      (by rw [hderiv]; norm_num)
    simp [analyticOrderNatAt, h1]
  have hsumg :
      (∑ᶠ z ∈ ball (0 : ℂ) radiusR, analyticOrderNatAt (fun w : ℂ => 5 - 8 * w) z) = 1 := by
    have hsupp : Function.support ((ball (0 : ℂ) radiusR).indicator
        (analyticOrderNatAt (fun w : ℂ => 5 - 8 * w))) ⊆ {(5 / 8 : ℂ)} := by
      intro z hz; rw [Function.mem_support, ne_eq] at hz; by_contra hne
      have hnz : (5 : ℂ) - 8 * z ≠ 0 :=
        fun h => hne (by simpa using (by linear_combination -h / 8 : z = 5 / 8))
      have hA : AnalyticAt ℂ (fun w : ℂ => 5 - 8 * w) z :=
        (analyticAt_const (v := (5 : ℂ))).sub ((analyticAt_const (v := (8 : ℂ))).mul analyticAt_id)
      exact hz (by
        simp [Set.indicator_apply, analyticOrderNatAt, hA.analyticOrderAt_eq_zero.mpr hnz])
    rw [finsum_mem_def, finsum_eq_sum _ (Set.Finite.subset (Set.finite_singleton _) hsupp)]
    have hfin : (Set.Finite.subset (Set.finite_singleton (5 / 8 : ℂ)) hsupp).toFinset ⊆
        {(5 / 8 : ℂ)} := fun z hz => by simpa using hsupp (by simpa using hz)
    have hmem : (5 / 8 : ℂ) ∈
        (Set.Finite.subset (Set.finite_singleton (5 / 8 : ℂ)) hsupp).toFinset := by
      simp [h58_mem, hord58]
    rw [Finset.Subset.antisymm hfin (Finset.singleton_subset_iff.mpr hmem), Finset.sum_singleton]
    simp [h58_mem, hord58]
  have hcongr : (∑ᶠ z ∈ ball (0 : ℂ) radiusR, analyticOrderNatAt denomTildeC z) =
      ∑ᶠ z ∈ ball (0 : ℂ) radiusR, analyticOrderNatAt denomC z := by
    refine finsum_mem_congr rfl fun z hz => ?_
    exact analyticOrderNatAt_denomTildeC_eq (ball_subset_closedBall hz)
  rw [← hcongr, hrouche, hsumg]

end Papers.arxiv_2312_05081
