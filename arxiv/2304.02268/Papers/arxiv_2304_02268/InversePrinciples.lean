module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Götze, Andrei Yu. Zaitsev,
   "Improved applications of Arak's inequalities to the Littlewood-Offord problem",
   arXiv:2304.02268, https://arxiv.org/abs/2304.02268. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ArakInequality.InverseLittlewoodOfford
public import PaperLib.Probability.ArakInequality.JohnProgression
public import PaperLib.Probability.ArakInequality.Progressions
public import Papers.arxiv_2304_02268.Defs
public import Papers.arxiv_2304_02268.Section1

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 2 (Part I): Fixed-Rank and Polynomial-Regime Inverse Littlewood–Offord Principles

Formalizes Theorems 6–12 of F. Götze and A. Yu. Zaitsev,
*Improved applications of Arak's inequalities to the Littlewood–Offord problem*
(`arXiv:2304.02268`, `main.tex:682-966`), covering Nguyen–Vu's continuous optimal inverse
theorem (Theorem 6), non-asymptotic 1D and multivariate CGAP and proper symmetric GAP inverse
theorems with generator norm bounds via $p(\tau/\varkappa)$ and $\lambda_1(\tau/\varkappa)$
(Theorems 7–10, Parts 1–6), and polynomial-regime multivariate proper GAP inverse theorems in the
$\ell^\infty$ norm (Theorems 11–12).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.02268`), Section 2:
* Theorem 6 (`main.tex:708-731`): `theorem6_nguyen_vu_inverse`.
* Theorem 7 (`main.tex:752-798`): `theorem7_cgap_gap_inverse_tail`.
* Theorem 8 (`main.tex:801-802`): `theorem8_cgap_gap_inverse_lambda`.
* Theorem 9 (`main.tex:827-885`): `theorem9_multivariate_cgap_gap_inverse_tail`.
* Theorem 10 (`main.tex:896-898`):
  `theorem10_multivariate_cgap_gap_inverse_lambda`.
* Theorem 11 (`main.tex:921-950`): `theorem11_asymptotic_proper_gap_tail`.
* Theorem 12 (`main.tex:963-965`): `theorem12_asymptotic_proper_gap_lambda`.

## Formalization Notes

* Theorem 9, Part 4 (`main.tex:872`): the source writes `(c_6 r_j)^{15 r_j^2 / 2} m_j`, a
  typographical index slip for `(c_{11} r_j)^{15 r_j^2 / 2} m_j` (see `main.tex:829`, which
  specifies $c_9$–$c_{12}$ from Theorem 7, and Theorem 7 Part 4 at `main.tex:786`); both
  `theorem9_multivariate_cgap_gap_inverse_tail` and
  `theorem10_multivariate_cgap_gap_inverse_lambda` use $c_{11}$. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02268

/-! ### 1. Theorem 6: Nguyen–Vu Optimal Inverse Principle -/

/-- **Theorem 6** (`main.tex:708-731`, Nguyen–Vu 2011):
let $d \ge 1$, $C_1, C_2, C_3 > 0$, $0 < \varepsilon < 1$, and $A > 0$. There exist
$R \in \mathbb{N}$ and $C > 0$ such that whenever $G(\{x : C_1 < |x| < C_2\}) \ge C_3$, $n \ge 1$,
$\tau > 0$, $q = Q(F_a, \tau) \ge n^{-A}$, and $n^\varepsilon \le n' \le n$, there exists a proper
symmetric GAP $P$ in $\mathbb{R}^d$ of rank $r \le R$ covering at least $n - n'$ elements of $a$
within Euclidean distance $\tau$ (and hence also in $\ell^\infty$ distance $\tau$) with size
$|K| \le \max\{C q^{-1} (n')^{-1/2}, 1\}$. -/
theorem theorem6_nguyen_vu_inverse {d : ℕ} (hd : 1 ≤ d) {C₁ C₂ C₃ ε A : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hA : 0 < A) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
        C₃ ≤ (symmLaw μ).real {x : ℝ | C₁ < |x| ∧ |x| < C₂} →
        ∀ {n : ℕ}, 1 ≤ n → ∀ (a : Fin n → Euc d) {τ : ℝ}, 0 < τ →
          (n : ℝ) ^ (-A) ≤ concFunc (weightedSumLaw μ a) τ →
          ∀ {n' : ℝ}, (n : ℝ) ^ ε ≤ n' → n' ≤ (n : ℝ) →
            ∃ (r : ℕ) (P : SymmGAP (Euc d) r),
              r ≤ R ∧
              P.IsProper ∧
              (n : ℝ) - n' ≤ ({k : Fin n | ∃ y ∈ P.image, ‖a k - y‖ ≤ τ}.ncard : ℝ) ∧
              (n : ℝ) - n' ≤ ({k : Fin n | a k ∈ closedNhbdInf P.image τ}.ncard : ℝ) ∧
              (P.size : ℝ) ≤
                max (C * (concFunc (weightedSumLaw μ a) τ)⁻¹ * n' ^ (-(1 / 2 : ℝ))) 1 :=
  nguyen_vu_optimal_inverse_closedNhbdInf hd hC₁ hC₂ hC₃ hε₀ hε₁ hA

/-! ### 2. Geometric and Combinatorial Helpers for Theorems 7–12 -/

private lemma ncard_fin_filter_eq {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    {k : Fin n | p k}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext k; simp

private lemma ncard_compl_pair_le {n : ℕ} (p q : Fin n → Prop) :
    n ≤ {k : Fin n | p k ∧ q k}.ncard +
      {k : Fin n | ¬ p k}.ncard + {k : Fin n | ¬ q k}.ncard := by
  classical
  let fg : Finset (Fin n) := Finset.univ.filter fun k ↦ p k ∧ q k
  let fb₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ ¬ p k
  let fb₂ : Finset (Fin n) := Finset.univ.filter fun k ↦ ¬ q k
  have hcov : fg ∪ (fb₁ ∪ fb₂) = Finset.univ := by
    ext k
    simp only [fg, fb₁, fb₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    by_cases hp : p k
    · by_cases hq : q k
      · exact Or.inl ⟨hp, hq⟩
      · exact Or.inr (Or.inr hq)
    · exact Or.inr (Or.inl hp)
  rw [ncard_fin_filter_eq, ncard_fin_filter_eq, ncard_fin_filter_eq, add_assoc]
  calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ = (fg ∪ (fb₁ ∪ fb₂)).card := by rw [hcov]
    _ ≤ fg.card + (fb₁ ∪ fb₂).card := Finset.card_union_le _ _
    _ ≤ fg.card + (fb₁.card + fb₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _

private lemma ncard_good_coord_union {d n : ℕ} (p : Fin d → Fin n → Prop) :
    n ≤ {k : Fin n | ∀ j : Fin d, p j k}.ncard +
      ∑ j : Fin d, {k : Fin n | ¬ p j k}.ncard := by
  classical
  let fgood : Finset (Fin n) := Finset.univ.filter fun k ↦ ∀ j : Fin d, p j k
  let fbad : Fin d → Finset (Fin n) := fun j ↦ Finset.univ.filter fun k ↦ ¬ p j k
  have hcov : fgood ∪ Finset.univ.biUnion fbad = Finset.univ := by
    ext k
    simp only [fgood, fbad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, iff_true]
    by_cases hk : ∀ j : Fin d, p j k
    · exact Or.inl hk
    · push Not at hk; exact Or.inr hk
  rw [ncard_fin_filter_eq]
  have hbad_eq : (∑ j : Fin d, {k : Fin n | ¬ p j k}.ncard) = ∑ j : Fin d, (fbad j).card :=
    Finset.sum_congr rfl fun j _ ↦ ncard_fin_filter_eq _
  rw [hbad_eq]
  calc n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ = (fgood ∪ Finset.univ.biUnion fbad).card := by rw [hcov]
    _ ≤ fgood.card + (Finset.univ.biUnion fbad).card := Finset.card_union_le _ _
    _ ≤ fgood.card + ∑ j : Fin d, (fbad j).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _

/-- Chebyshev / Markov outlier bound: strictly fewer than `n'` coordinates of `a : Fin n → ℝ` can
exceed `‖WithLp.toLp 2 a‖ / √n'` in absolute value when `n' ≥ 1`. -/
private lemma ncard_outliers_lt {n n' : ℕ} (hn' : 0 < n') (a : Fin n → ℝ) :
    {k : Fin n | ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ) < |a k|}.ncard < n' := by
  classical
  set M : ℝ := ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ)
  have hM_nn : 0 ≤ M := by positivity
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ M < |a k|
  rw [ncard_fin_filter_eq]
  change S.card < n'
  by_cases hemp : S = ∅
  · rw [hemp, Finset.card_empty]; exact hn'
  · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hk₀_gt : M < |a k₀| := (Finset.mem_filter.mp hk₀).2
    have hnorm_pos : 0 < ‖WithLp.toLp 2 a‖ := by
      by_contra hle
      push Not at hle
      have h0 : WithLp.toLp 2 a = 0 := norm_le_zero_iff.mp hle
      have hak0 : a k₀ = 0 := congr_fun (congr_arg WithLp.ofLp h0) k₀
      rw [hak0, abs_zero] at hk₀_gt
      linarith
    have hM_pos : 0 < M := div_pos hnorm_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn'))
    have hsum_gt : (S.card : ℝ) * M ^ 2 < ∑ k ∈ S, (a k) ^ 2 := by
      have hterm : ∀ k ∈ S, M ^ 2 < (a k) ^ 2 := fun k hk ↦ by
        have hlt := (Finset.mem_filter.mp hk).2
        simpa [sq_abs] using pow_lt_pow_left₀ hlt hM_nn (by norm_num : 2 ≠ 0)
      calc (S.card : ℝ) * M ^ 2 = ∑ _k ∈ S, M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ k ∈ S, (a k) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_iff_ne_empty.mpr hemp) hterm
    have hsum_le : ∑ k ∈ S, (a k) ^ 2 ≤ ‖WithLp.toLp 2 a‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine (Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (a k)).trans_eq ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    have hM_sq : (n' : ℝ) * M ^ 2 = ‖WithLp.toLp 2 a‖ ^ 2 := by
      dsimp only [M]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n')]
      have hn'_ne : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn'.ne'
      field_simp [hn'_ne]
    have hlt_real : (S.card : ℝ) < (n' : ℝ) := by
      have hsq_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
      nlinarith
    exact_mod_cast hlt_real

private lemma one_le_rpow_quad {c k : ℝ} (hc : 1 ≤ c) (hk : 0 ≤ k) (r : ℕ) :
    1 ≤ (c * (r : ℝ)) ^ ((k * (r : ℝ) ^ 2) / 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hc hr1) (by positivity)

private lemma pow_r_le_rpow_three_halves_sq {A : ℝ} (hA : 1 ≤ A) {r : ℕ} (hr : 1 ≤ r) :
    A ^ r ≤ A ^ ((3 * (r : ℝ) ^ 2) / 2) := by
  rw [← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le hA ?_
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  nlinarith

private def intLinearEval {r : ℕ} (h : Euc r) : (Fin r → ℤ) →+ ℝ where
  toFun ν := ∑ j : Fin r, (ν j : ℝ) * h j
  map_zero' := by simp
  map_add' μ ν := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

private lemma intLinearEval_eq_inner {r : ℕ} (h : Euc r) (ν : Fin r → ℤ) :
    intLinearEval h ν = inner ℝ (WithLp.toLp 2 fun j : Fin r ↦ (ν j : ℝ)) h := by
  simp only [intLinearEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma convex_slab {r : ℕ} (h : Euc r) (R : ℝ) :
    Convex ℝ {x : Euc r | |inner ℝ x h| ≤ R} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc |a * inner ℝ x h + b * inner ℝ y h|
      ≤ |a * inner ℝ x h| + |b * inner ℝ y h| := abs_add_le _ _
    _ = a * |inner ℝ x h| + b * |inner ℝ y h| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = R := by rw [← add_mul, hab, one_mul]

/-! ### 3. Core Inverse Construction Underlying Theorems 7–10 -/

/-- Unified 6-part CGAP and proper symmetric GAP construction from an Arak–Zaitsev concentration
upper bound with rate parameter `Brate > 0`. Proves Parts 1–6 simultaneously under the weak `≤ n'`
threshold `(35)` (which immediately covers `< n'` in `(33)` as well), plus `m = 1 → P_barbar`
has size `1` for the exact `max(..., 1)` bound `(37)` in Theorems 11 and 12. -/
private lemma cgap_gap_inverse_core {c₀ : ℝ} (hc₀ : 1 ≤ c₀) :
    ∃ c₉ c₁₀ c₁₁ c₁₂ : ℝ, 1 ≤ c₉ ∧ 1 ≤ c₁₀ ∧ 1 ≤ c₁₁ ∧ 1 ≤ c₁₂ ∧
      ∀ {n : ℕ} (a : Fin n → ℝ) {ϰ δ q Brate : ℝ} (r : ℕ) {n' : ℕ},
        0 < ϰ → 0 < δ → δ ≤ ϰ → 0 < q → 0 < Brate →
        0 < n' → n' ≤ n →
        (∀ {m : ℕ}, 0 < m → 0 < arakBeta r m (symmSpectralMeasure a) δ →
          q ≤ c₀ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
            (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * Brate *
                arakBeta r m (symmSpectralMeasure a) δ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((n : ℝ) * Brate * arakBeta r m (symmSpectralMeasure a) δ) ^
                  (((r : ℝ) + 1) / 2)))) →
        ((2 * c₉ ^ (r + 1) * ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ϰ) / (q * δ)) ^
            ((2 : ℝ) / ((r : ℝ) + 1)) / Brate ≤ (n' : ℝ) →
        ∃ (m : ℕ) (K₁ K₂ : Set ℝ) (l₁ : ℕ) (P₁ : SymmGAP ℝ l₁)
          (l₂ : ℕ) (P₂ : SymmGAP ℝ l₂) (l₃ : ℕ) (P₃ : SymmGAP ℝ l₃),
          0 < m ∧ IsCGAP r m K₁ ∧
          IsCGAP r ⌊(c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ)⌋₊ K₂ ∧
          (n : ℝ) - 2 * (n' : ℝ) ≤ ({k : Fin n | a k ∈ closedNhbd K₁ δ}.ncard : ℝ) ∧
          (m : ℝ) ≤ (2 * c₉ ^ (r + 1) * ϰ) / (q * δ * Real.sqrt (Brate * (n' : ℝ))) + 1 ∧
          l₁ ≤ r ∧ K₁ ⊆ P₁.image ∧
          (P₁.size : ℝ) ≤ (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (∀ j : Fin l₁, |P₁.gen j| ≤ 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ)) ∧
          l₂ ≤ r ∧ P₂.IsProper ∧ K₁ ⊆ P₂.image ∧
          (P₂.size : ℝ) ≤ (c₁₁ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (m = 1 → P₂.size = 1) ∧
          (n : ℝ) - 2 * (n' : ℝ) ≤ ({k : Fin n | a k ∈ closedNhbd K₂ δ}.ncard : ℝ) ∧
          l₃ ≤ r ∧ P₃.IsProper ∧ K₂ ⊆ P₃.image ∧
          (P₃.size : ℝ) ≤ (c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (∀ j : Fin l₃, |P₃.gen j| ≤ 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ)) := by
  obtain ⟨c₁, hc₁, hjohn⟩ := exists_john_symmGAP_intLattice_of_finite
  obtain ⟨c₂_one, hc₂_one, htv1⟩ := tao_vu_proper_symmGAP_one
  obtain ⟨c₂_sp, hc₂_sp, htv⟩ := tao_vu_proper_symmGAP
  set c₂ : ℝ := max c₂_one c₂_sp
  have hc₂ : 1 ≤ c₂ := le_trans hc₂_one (le_max_left _ _)
  set c₉ : ℝ := 4 * c₀
  set c₁₀ : ℝ := 3 * c₁
  set c₁₁ : ℝ := max (3 * c₁) c₂
  set c₁₂ : ℝ := max (3 * c₁) c₂
  have hc₉ : 1 ≤ c₉ := by dsimp only [c₉]; linarith
  have hc₁₀ : 1 ≤ c₁₀ := by dsimp only [c₁₀]; linarith
  have hc₁₁ : 1 ≤ c₁₁ := le_trans hc₁₀ (le_max_left _ _)
  refine ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₁, ?_⟩
  intro n a ϰ δ q Brate r n' hϰ hδ hδϰ hq hBrate hn'₀ hn'n harak hn'_lb
  have hn_pos : 0 < n := lt_of_lt_of_le hn'₀ hn'n
  have hn_real : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn'_real : 0 < (n' : ℝ) := Nat.cast_pos.mpr hn'₀
  -- Step 1: Choose `m` and show `n * arakBeta r m (symmSpectralMeasure a) δ < n'`
  set W_m : ℝ := (8 * c₀ ^ (r + 1) * ϰ) / (q * δ * Real.sqrt (Brate * (n' : ℝ)))
  have hW_m_pos : 0 < W_m := by positivity
  let m : ℕ := ⌊W_m⌋₊ + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have h8_le_2c9 : 8 * c₀ ^ (r + 1) ≤ 2 * c₉ ^ (r + 1) := by
    dsimp only [c₉]
    rw [mul_pow]
    have h4 : (4 : ℝ) ≤ 4 ^ (r + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos r)
    nlinarith [pow_pos (zero_lt_one.trans_le hc₀) (r + 1)]
  have hm_part2 : (m : ℝ) ≤
      (2 * c₉ ^ (r + 1) * ϰ) / (q * δ * Real.sqrt (Brate * (n' : ℝ))) + 1 := by
    have hfl : (⌊W_m⌋₊ : ℝ) ≤ W_m := Nat.floor_le hW_m_pos.le
    have hW_le : W_m ≤ (2 * c₉ ^ (r + 1) * ϰ) / (q * δ * Real.sqrt (Brate * (n' : ℝ))) := by
      dsimp only [W_m]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h8_le_2c9 hϰ.le) (by positivity)
    have hm_cast : (m : ℝ) = (⌊W_m⌋₊ : ℝ) + 1 := by simp [m]
    linarith
  have hm_gt_Wm : W_m < (m : ℝ) := by
    have hm_cast : (m : ℝ) = (⌊W_m⌋₊ : ℝ) + 1 := by simp [m]
    rw [hm_cast]
    exact Nat.lt_floor_add_one W_m
  have hbeta_lt : (n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ < (n' : ℝ) := by
    by_contra hge
    push Not at hge
    have hβ_pos : 0 < arakBeta r m (symmSpectralMeasure a) δ := by
      have : 0 < (n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ := hn'_real.trans_le hge
      exact (mul_pos_iff_of_pos_left hn_real).mp this
    set X : ℝ := (n : ℝ) * Brate * arakBeta r m (symmSpectralMeasure a) δ
    have hX_ge : Brate * (n' : ℝ) ≤ X := by
      dsimp only [X]
      calc Brate * (n' : ℝ) ≤ Brate * ((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) :=
            mul_le_mul_of_nonneg_left hge hBrate.le
        _ = (n : ℝ) * Brate * arakBeta r m (symmSpectralMeasure a) δ := by ring
    have hX_pos : 0 < X := (mul_pos hBrate hn'_real).trans_le hX_ge
    have hfl_ϰδ : 1 + (⌊ϰ / δ⌋₊ : ℝ) ≤ 2 * (ϰ / δ) := by
      have h1 : (⌊ϰ / δ⌋₊ : ℝ) ≤ ϰ / δ := Nat.floor_le (by positivity)
      have h2 : 1 ≤ ϰ / δ := (one_le_div hδ).mpr hδϰ
      linarith
    have hub := harak hm_pos hβ_pos
    have hub2 : q ≤ 2 * c₀ ^ (r + 1) * (ϰ / δ) *
        (1 / ((m : ℝ) * Real.sqrt X) +
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (X ^ (((r : ℝ) + 1) / 2))) := by
      refine hub.trans ?_
      calc c₀ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
              (1 / ((m : ℝ) * Real.sqrt X) +
                ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (X ^ (((r : ℝ) + 1) / 2)))
          ≤ c₀ ^ (r + 1) * (2 * (ϰ / δ)) *
              (1 / ((m : ℝ) * Real.sqrt X) +
                ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (X ^ (((r : ℝ) + 1) / 2))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfl_ϰδ (by positivity)) (by positivity)
        _ = _ := by ring
    -- First summand `< q / 4`
    have ht1 : (2 * c₀ ^ (r + 1) * (ϰ / δ)) * (1 / ((m : ℝ) * Real.sqrt X)) < q / 4 := by
      have hsqrt_le : Real.sqrt (Brate * (n' : ℝ)) ≤ Real.sqrt X := Real.sqrt_le_sqrt hX_ge
      have hprod_gt : W_m * Real.sqrt (Brate * (n' : ℝ)) < (m : ℝ) * Real.sqrt X := by
        calc W_m * Real.sqrt (Brate * (n' : ℝ))
            < (m : ℝ) * Real.sqrt (Brate * (n' : ℝ)) :=
              mul_lt_mul_of_pos_right hm_gt_Wm (by positivity)
          _ ≤ (m : ℝ) * Real.sqrt X := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      have hWm_eq : W_m * Real.sqrt (Brate * (n' : ℝ)) = (8 * c₀ ^ (r + 1) * ϰ) / (q * δ) := by
        dsimp only [W_m]
        field_simp [hq.ne', hδ.ne', (Real.sqrt_pos.mpr (mul_pos hBrate hn'_real)).ne']
      rw [hWm_eq, div_lt_iff₀ (mul_pos hq hδ)] at hprod_gt
      rw [mul_one_div, div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr hm_pos) (Real.sqrt_pos.mpr hX_pos))]
      have hsimp : 2 * c₀ ^ (r + 1) * (ϰ / δ) = (2 * c₀ ^ (r + 1) * ϰ) / δ := by ring
      rw [hsimp, div_lt_iff₀ hδ]
      linarith
    -- Second summand `≤ q / 4`
    have ht2 : (2 * c₀ ^ (r + 1) * (ϰ / δ)) *
        (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (X ^ (((r : ℝ) + 1) / 2))) ≤ q / 4 := by
      set A_num : ℝ := (2 * c₉ ^ (r + 1) * ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ϰ) / (q * δ)
      have hA_pos : 0 < A_num := by positivity
      have hr1_pos : 0 < (r : ℝ) + 1 := by positivity
      have hrpow_le : A_num ^ ((2 : ℝ) / ((r : ℝ) + 1)) ≤ X :=
        ((div_le_iff₀ hBrate).mp hn'_lb).trans (by rw [mul_comm]; exact hX_ge)
      have hpow_back := Real.rpow_le_rpow (by positivity) hrpow_le
        (div_nonneg hr1_pos.le zero_le_two)
      rw [← Real.rpow_mul hA_pos.le,
        show (2 : ℝ) / ((r : ℝ) + 1) * (((r : ℝ) + 1) / 2) = 1 by field_simp [hr1_pos.ne'],
        Real.rpow_one] at hpow_back
      have h8_A : (8 * c₀ ^ (r + 1) * ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ϰ) / (q * δ) ≤
          X ^ (((r : ℝ) + 1) / 2) := by
        refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans hpow_back
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h8_le_2c9 (by positivity)) hϰ.le
      have hXR_pos : 0 < X ^ (((r : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hX_pos _
      rw [div_le_iff₀ (mul_pos hq hδ)] at h8_A
      have hgoal_eq : (2 * c₀ ^ (r + 1) * (ϰ / δ)) *
          (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (X ^ (((r : ℝ) + 1) / 2))) =
          (2 * c₀ ^ (r + 1) * ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ϰ) /
            (δ * X ^ (((r : ℝ) + 1) / 2)) := by
        field_simp [hδ.ne', hXR_pos.ne']
      rw [hgoal_eq, div_le_iff₀ (mul_pos hδ hXR_pos)]
      linarith
    rw [mul_add] at hub2
    linarith
  -- Obtain `K₀ ∈ K_{r,m}` with `< n'` uncovered elements
  have hbeta_div : arakBeta r m (symmSpectralMeasure a) δ < (n' : ℝ) / (n : ℝ) :=
    (lt_div_iff₀ hn_real).mpr (by linarith)
  obtain ⟨K₀, hK₀, hK₀_compl⟩ := exists_isCGAP_measureReal_compl_lt hm_pos hbeta_div
  have hK₀_bad : ({k : Fin n | a k ∉ closedNhbd K₀ δ}.ncard : ℝ) < (n' : ℝ) := by
    have hcount := symmSpectralMeasure_compl_count hn_pos a hK₀ δ
    have hlt := mul_lt_mul_of_pos_left hK₀_compl hn_real
    rw [hcount, mul_div_cancel₀ _ hn_real.ne'] at hlt
    exact hlt
  set Ma : ℝ := ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ)
  have hMa_nn : 0 ≤ Ma := by positivity
  have hbig_lt : ({k : Fin n | Ma < |a k|}.ncard : ℝ) < (n' : ℝ) := by
    exact_mod_cast ncard_outliers_lt hn'₀ a
  have hgood₀_cov : (n : ℝ) - 2 * (n' : ℝ) ≤
      ({k : Fin n | a k ∈ closedNhbd K₀ δ ∧ |a k| ≤ Ma}.ncard : ℝ) := by
    have hpair := ncard_compl_pair_le
      (fun k : Fin n ↦ a k ∈ closedNhbd K₀ δ) (fun k : Fin n ↦ |a k| ≤ Ma)
    have hpair_r : (n : ℝ) ≤
        ({k : Fin n | a k ∈ closedNhbd K₀ δ ∧ |a k| ≤ Ma}.ncard : ℝ) +
          ({k : Fin n | a k ∉ closedNhbd K₀ δ}.ncard : ℝ) +
          ({k : Fin n | ¬ |a k| ≤ Ma}.ncard : ℝ) := by exact_mod_cast hpair
    have hnot_le : {k : Fin n | ¬ |a k| ≤ Ma} = {k : Fin n | Ma < |a k|} := by
      ext k; simp [not_le]
    rw [hnot_le] at hpair_r
    linarith
  -- Size lower bounds for `m₂` floor positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm_pos
  have hc₁₀_ge1 : 1 ≤ (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
    one_le_rpow_quad hc₁₀ (by norm_num) r
  have hc₁₁_ge1 : 1 ≤ (c₁₁ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) :=
    one_le_rpow_quad hc₁₁ (by norm_num) r
  have hc₁₂_ge1 : 1 ≤ (c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) :=
    one_le_rpow_quad hc₁₁ (by norm_num) r
  set M2_cap : ℕ := ⌊(c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ)⌋₊
  have hM2_pos : 0 < M2_cap := by
    have h1 : (1 : ℝ) ≤ (c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ) :=
      one_le_mul_of_one_le_of_one_le hc₁₂_ge1 hm_ge1
    exact Nat.pos_of_ne_zero fun h0 ↦ by
      have := (Nat.floor_eq_zero.mp h0)
      linarith
  -- Degenerate/trivial shortcut: `r = 0 ∨ Ma ≤ δ ∨ m = 1` -> `K₁ = K₂ = {0}`, rank-0 GAP `{0}`
  by_cases htriv : r = 0 ∨ Ma ≤ δ ∨ m = 1
  · have hcov_zero : (n : ℝ) - 2 * (n' : ℝ) ≤
        ({k : Fin n | a k ∈ closedNhbd ({0} : Set ℝ) δ}.ncard : ℝ) := by
      refine hgood₀_cov.trans ?_
      refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun k hk ↦ ?_) (Set.toFinite _))
      rcases htriv with rfl | hMa_le | hm1
      · have hK₀_eq : K₀ = {0} := (isCGAP_zero_rank_iff hm_pos K₀).mp hK₀
        exact hK₀_eq ▸ hk.1
      · exact ⟨0, Set.mem_singleton 0, by simpa using hk.2.trans hMa_le⟩
      · have hK₀_eq : K₀ = {0} := by
          have h0K : (0 : ℝ) ∈ K₀ := hK₀.zero_mem
          have hcard1 : K₀.ncard ≤ 1 := hm1 ▸ hK₀.ncard_le
          exact Set.eq_singleton_iff_unique_mem.mpr ⟨h0K, fun x hx ↦ by
            by_contra hne
            have hsub : ({x, 0} : Set ℝ) ⊆ K₀ := fun y hy ↦ by
              rcases hy with rfl | rfl <;> assumption
            have h2 : 2 ≤ K₀.ncard := (Set.ncard_pair hne) ▸ Set.ncard_le_ncard hsub hK₀.finite
            omega⟩
        exact hK₀_eq ▸ hk.1
    refine ⟨m, {0}, {0}, 0, SymmGAP.zero ℝ, 0, SymmGAP.zero ℝ, 0, SymmGAP.zero ℝ,
      hm_pos, isCGAP_singleton_zero r hm_pos, isCGAP_singleton_zero r hM2_pos,
      hcov_zero, hm_part2,
      Nat.zero_le r, by simp, ?_, fun j ↦ j.elim0,
      Nat.zero_le r, SymmGAP.isProper_zero, by simp, ?_, fun _ ↦ SymmGAP.size_zero,
      hcov_zero,
      Nat.zero_le r, SymmGAP.isProper_zero, by simp, ?_, fun j ↦ j.elim0⟩
    · rw [SymmGAP.size_zero, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le hc₁₀_ge1 hm_ge1
    · rw [SymmGAP.size_zero, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le hc₁₁_ge1 hm_ge1
    · rw [SymmGAP.size_zero, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le hc₁₂_ge1 hm_ge1
  -- Non-degenerate branch: `1 ≤ r`, `δ < Ma`, and `2 ≤ m`
  · push Not at htriv
    rcases htriv with ⟨hr_ne0, hδ_lt_Ma, hm_ne1⟩
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne0
    have hr_real1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
    obtain ⟨h, V₀, hV₀_cl, hV₀_conv, hV₀_symm, hV₀_0, hV₀_fin, hV₀_card, rfl⟩ := hK₀
    -- Step 2: Construct `V*` and `K*` (`K₁`) by slab truncation `|⟨x, h⟩| ≤ Ma + δ`
    let V₁ : Set (Euc r) := V₀ ∩ {x : Euc r | |inner ℝ x h| ≤ Ma + δ}
    have hV₁_cl : IsClosed V₁ := hV₀_cl.inter
      (isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const)
    have hV₁_conv : Convex ℝ V₁ := hV₀_conv.inter (convex_slab h (Ma + δ))
    have hV₁_symm : ∀ x ∈ V₁, -x ∈ V₁ := fun x ⟨hx1, hx2⟩ ↦
      ⟨hV₀_symm x hx1, by simpa [inner_neg_left, abs_neg] using hx2⟩
    have hV₁_0 : (0 : Euc r) ∈ V₁ :=
      ⟨hV₀_0, by simp only [mem_ofPred_eq, inner_zero_left, abs_zero]; positivity⟩
    let F₁ : Set (Fin r → ℤ) := {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V₁}
    have hF₁_sub : F₁ ⊆ {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V₀} :=
      fun _ hν ↦ hν.1
    have hF₁_fin : F₁.Finite := hV₀_fin.subset hF₁_sub
    have hF₁_card : F₁.ncard ≤ m := (Set.ncard_le_ncard hF₁_sub hV₀_fin).trans hV₀_card
    let K₁ : Set ℝ := {x : ℝ | ∃ ν ∈ F₁, x = ∑ j : Fin r, (ν j : ℝ) * h j}
    have hK₁_cgap : IsCGAP r m K₁ :=
      ⟨h, V₁, hV₁_cl, hV₁_conv, hV₁_symm, hV₁_0, hF₁_fin, hF₁_card, rfl⟩
    have hK₁_cov : (n : ℝ) - 2 * (n' : ℝ) ≤ ({k : Fin n | a k ∈ closedNhbd K₁ δ}.ncard : ℝ) := by
      refine hgood₀_cov.trans ?_
      refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun k ⟨⟨y, ⟨ν, hνV₀, hy_eq⟩, hay⟩, hak_le⟩ ↦ ?_)
        (Set.toFinite _))
      subst hy_eq
      have hy_abs : |∑ j : Fin r, (ν j : ℝ) * h j| ≤ Ma + δ := by
        have htri : |∑ j : Fin r, (ν j : ℝ) * h j| ≤
            |a k| + |a k - ∑ j : Fin r, (ν j : ℝ) * h j| := by
          calc |∑ j : Fin r, (ν j : ℝ) * h j|
              = |a k - (a k - ∑ j : Fin r, (ν j : ℝ) * h j)| := by ring_nf
            _ ≤ |a k| + |a k - ∑ j : Fin r, (ν j : ℝ) * h j| := abs_sub _ _
        linarith only [htri, hak_le, hay]
      have hνF₁ : ν ∈ F₁ := ⟨hνV₀, by
        change |inner ℝ (WithLp.toLp 2 fun j ↦ (ν j : ℝ)) h| ≤ Ma + δ
        rwa [← intLinearEval_eq_inner, intLinearEval]⟩
      exact ⟨∑ j : Fin r, (ν j : ℝ) * h j, ⟨ν, hνF₁, rfl⟩, hay⟩
    -- Step 3: Apply John progression corollary to `(r, V₁, ε₁)` -> `P₁` (Part 3)
    set ε₁ : ℝ := (Ma - δ) / max 1 ‖h‖
    have hε₁_pos : 0 < ε₁ :=
      div_pos (sub_pos.mpr hδ_lt_Ma) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    set t₁ : ℝ := (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)
    have ht₁_ge1 : 1 ≤ t₁ := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hc₁ hr_real1)
      (by positivity)
    have ht₁_pos : 0 < t₁ := zero_lt_one.trans_le ht₁_ge1
    obtain ⟨l₁, PJ₁, hl₁r, _hPJ₁_inj, _hPJ₁_sub, hF₁_sub_dil, hPJ₁_gen, _hPJ₁_dil, hPJ₁_size⟩ :=
      hjohn r hV₁_conv hV₁_symm hV₁_0 hF₁_fin hε₁_pos rfl ht₁_pos
    let P₁ : SymmGAP ℝ l₁ := (PJ₁.dilate ht₁_pos).map (intLinearEval h)
    have hK₁_sub_P₁ : K₁ ⊆ P₁.image := by
      rintro _ ⟨ν, hν, rfl⟩
      rw [SymmGAP.image_map]
      exact ⟨ν, hF₁_sub_dil hν, rfl⟩
    have hpad₁_bound : ∀ z ∈ V₁ + Metric.closedBall (0 : Euc r) ε₁, |inner ℝ z h| ≤ 2 * Ma := by
      rintro _ ⟨v, hv, u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have huh : |inner ℝ u h| ≤ Ma - δ := by
        calc |inner ℝ u h| ≤ ‖u‖ * ‖h‖ := abs_real_inner_le_norm u h
          _ ≤ ε₁ * max 1 ‖h‖ := mul_le_mul hu (le_max_right 1 ‖h‖) (norm_nonneg h) hε₁_pos.le
          _ = Ma - δ := div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖h‖)).ne'
      rw [inner_add_left]
      have hv2 : |inner ℝ v h| ≤ Ma + δ := hv.2
      exact (abs_add_le _ _).trans (by linarith only [hv2, huh])
    have hP₁_gen_bound :
        ∀ j : Fin l₁, |P₁.gen j| ≤ 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ) := by
      intro j
      change |intLinearEval h (PJ₁.gen j)| ≤ _
      rw [intLinearEval_eq_inner]
      obtain ⟨z, hz, hz_eq⟩ := (hPJ₁_gen j)
      rw [← hz_eq, real_inner_smul_left, abs_mul, abs_of_pos (zero_lt_one.trans_le hr_real1)]
      calc (r : ℝ) * |inner ℝ z h| ≤ (r : ℝ) * (2 * Ma) :=
            mul_le_mul_of_nonneg_left (hpad₁_bound z hz) (by positivity)
        _ = 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ) := by dsimp only [Ma]; ring
    have h2t1_pow : (2 * t₁ + 1) ^ r ≤ (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
      have h3t : 2 * t₁ + 1 ≤ 3 * t₁ := by linarith
      have h3_rpow : (3 : ℝ) ^ r ≤ (3 : ℝ) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
        pow_r_le_rpow_three_halves_sq (by norm_num) hr1
      have ht_pow : t₁ ^ r = (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
        dsimp only [t₁]
        rw [← Real.rpow_natCast ((c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)) r,
          ← Real.rpow_mul (by positivity)]
        congr 1; ring
      calc (2 * t₁ + 1) ^ r ≤ (3 * t₁) ^ r := pow_le_pow_left₀ (by positivity) h3t r
        _ = (3 : ℝ) ^ r * t₁ ^ r := mul_pow 3 t₁ r
        _ ≤ (3 : ℝ) ^ ((3 * (r : ℝ) ^ 2) / 2) * (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
            rw [ht_pow]; exact mul_le_mul_of_nonneg_right h3_rpow (by positivity)
        _ = (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            dsimp only [c₁₀]; rw [mul_assoc]
    have hP₁_size : (P₁.size : ℝ) ≤ (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) * (m : ℝ) := by
      have hmap_le : (P₁.size : ℝ) ≤ ((PJ₁.dilate ht₁_pos).size : ℝ) := by
        exact_mod_cast (PJ₁.dilate ht₁_pos).size_map_le (intLinearEval h)
      calc (P₁.size : ℝ) ≤ ((PJ₁.dilate ht₁_pos).size : ℝ) := hmap_le
        _ ≤ (2 * t₁ + 1) ^ r * (F₁.ncard : ℝ) := hPJ₁_size
        _ ≤ (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) * (m : ℝ) :=
            mul_le_mul h2t1_pow (by exact_mod_cast hF₁_card) (Nat.cast_nonneg _) (by positivity)
    -- Step 4: Apply `tao_vu_proper_symmGAP_one` to `P₁` -> `P₂` (Part 4)
    obtain ⟨l₂, P₂, hl₂l₁, hP₁_sub_P₂, hP₂_prop, hP₂_size_raw⟩ := htv1 l₁ P₁
    have hl₂r : l₂ ≤ r := hl₂l₁.trans hl₁r
    have hc₂_pow_bound : (c₂_one * (l₁ : ℝ)) ^ (6 * l₁ ^ 2) ≤
        (c₁₁ * (r : ℝ)) ^ ((12 * (r : ℝ) ^ 2) / 2) := by
      rcases Nat.eq_zero_or_pos l₁ with rfl | hl₁_pos
      · simp only [ mul_zero, sq, pow_zero]
        exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hc₁₁ hr_real1) (by positivity)
      · have hl₁_ge1 : (1 : ℝ) ≤ (l₁ : ℝ) := Nat.one_le_cast.mpr hl₁_pos
        have hl₁_le_r : (l₁ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hl₁r
        have hc₂_le : c₂_one ≤ c₁₁ := (le_max_left c₂_one c₂_sp).trans (le_max_right _ _)
        have hbase : c₂_one * (l₁ : ℝ) ≤ c₁₁ * (r : ℝ) :=
          mul_le_mul hc₂_le hl₁_le_r (by positivity) (by positivity)
        have hexp_le : 6 * l₁ ^ 2 ≤ 6 * r ^ 2 :=
          Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hl₁r 2)
        calc (c₂_one * (l₁ : ℝ)) ^ (6 * l₁ ^ 2)
            ≤ (c₁₁ * (r : ℝ)) ^ (6 * l₁ ^ 2) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ ≤ (c₁₁ * (r : ℝ)) ^ (6 * r ^ 2) :=
              pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc₁₁ hr_real1) hexp_le
          _ = (c₁₁ * (r : ℝ)) ^ ((12 * (r : ℝ) ^ 2) / 2) := by
              rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hP₂_size : (P₂.size : ℝ) ≤ (c₁₁ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) * (m : ℝ) := by
      have hc₁₀_le_c₁₁ : (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) ≤
          (c₁₁ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_left (3 * c₁) c₂) (by positivity)) (by positivity)
      calc (P₂.size : ℝ)
          ≤ (c₂_one * (l₁ : ℝ)) ^ (6 * l₁ ^ 2) * (P₁.size : ℝ) := hP₂_size_raw
        _ ≤ (c₁₁ * (r : ℝ)) ^ ((12 * (r : ℝ) ^ 2) / 2) *
              ((c₁₁ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) * (m : ℝ)) :=
            mul_le_mul hc₂_pow_bound
              (hP₁_size.trans (mul_le_mul_of_nonneg_right hc₁₀_le_c₁₁ (by positivity)))
              (Nat.cast_nonneg _) (by positivity)
        _ = (c₁₁ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) * (m : ℝ) := by
            rw [← mul_assoc, ← Real.rpow_add (by positivity)]
            congr 2; ring
    -- Step 5: Apply `tao_vu_proper_symmGAP` at `s_sp = ⌊t₁⌋₊ + 1` -> `Q_sp`, slab-truncate -> `K₂`
    let s_sp : ℕ := ⌊t₁⌋₊ + 1
    have hs_sp_pos : 0 < s_sp := Nat.succ_pos _
    have hs_sp_gt_t₁ : t₁ < (s_sp : ℝ) := by
      dsimp only [s_sp]; push_cast; exact Nat.lt_floor_add_one t₁
    have hs_sp_le : (s_sp : ℝ) ≤ 2 * t₁ := by
      have h1 : (⌊t₁⌋₊ : ℝ) ≤ t₁ := Nat.floor_le ht₁_pos.le
      have hcast : (s_sp : ℝ) = (⌊t₁⌋₊ : ℝ) + 1 := by simp [s_sp]
      linarith only [h1, hcast, ht₁_ge1]
    obtain ⟨lq, Qsp, hlql₁, hP₁_sub_Qsp, hQsp_sprop, hQsp_size_raw⟩ := htv l₁ hs_sp_pos P₁
    have hlqr : lq ≤ r := hlql₁.trans hl₁r
    have hQsp_prop : Qsp.IsProper := by
      intro m₁ hm₁ m₂ hm₂ heq
      have hdil : ∀ {u : Fin lq → ℤ},
          u ∈ Qsp.box → u ∈ (Qsp.dilate (Nat.cast_pos.mpr hs_sp_pos)).box := fun hu i ↦ by
        obtain ⟨h1, h2⟩ := hu i
        have hs1 : (1 : ℝ) ≤ (s_sp : ℝ) := Nat.one_le_cast.mpr hs_sp_pos
        have hL : Qsp.dims i ≤ (s_sp : ℝ) * Qsp.dims i :=
          le_mul_of_one_le_left (Qsp.dims_pos i).le hs1
        rw [SymmGAP.dims_dilate]
        exact ⟨by linarith only [h1, hL], by linarith only [h2, hL]⟩
      exact hQsp_sprop (hdil hm₁) (hdil hm₂) heq
    -- Size bound on `Qsp`: `≤ (c₁₂ * r)^(18 r^2 / 2) * m`
    have hQsp_size : (Qsp.size : ℝ) ≤ (c₁₂ * (r : ℝ)) ^ ((18 * (r : ℝ) ^ 2) / 2) * (m : ℝ) := by
      have hs_factor : ((s_sp : ℝ) * (c₂_sp * (l₁ : ℝ)) ^ (6 * l₁)) ^ l₁ ≤
          (c₁₂ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) := by
        rcases Nat.eq_zero_or_pos l₁ with rfl | hl₁_pos
        · simp only [pow_zero]
          exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hc₁₁ hr_real1) (by positivity)
        · have hl₁_le_r : (l₁ : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hl₁r
          have hs_pow : (s_sp : ℝ) ^ l₁ ≤ (c₁₂ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
            have h2_rpow : (2 : ℝ) ^ r ≤ (3 : ℝ) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
              (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 3) r).trans
                (pow_r_le_rpow_three_halves_sq (by norm_num) hr1)
            have ht_pow : t₁ ^ r = (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
              dsimp only [t₁]
              rw [← Real.rpow_natCast ((c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)) r,
                ← Real.rpow_mul (by positivity)]
              congr 1; ring
            calc (s_sp : ℝ) ^ l₁ ≤ (s_sp : ℝ) ^ r :=
                  pow_le_pow_right₀ (Nat.one_le_cast.mpr hs_sp_pos) hl₁r
              _ ≤ (2 * t₁) ^ r := pow_le_pow_left₀ (by positivity) hs_sp_le r
              _ = (2 : ℝ) ^ r * t₁ ^ r := mul_pow 2 t₁ r
              _ ≤ (3 : ℝ) ^ ((3 * (r : ℝ) ^ 2) / 2) *
                    (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
                  rw [ht_pow]; exact mul_le_mul_of_nonneg_right h2_rpow (by positivity)
              _ = ((3 * c₁) * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
                  rw [← Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
              _ ≤ (c₁₂ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
                  Real.rpow_le_rpow (by positivity)
                    (mul_le_mul_of_nonneg_right (le_max_left (3 * c₁) c₂) (by positivity))
                    (by positivity)
          have hc_pow : ((c₂_sp * (l₁ : ℝ)) ^ (6 * l₁)) ^ l₁ ≤
              (c₁₂ * (r : ℝ)) ^ ((12 * (r : ℝ) ^ 2) / 2) := by
            rw [← pow_mul, show 6 * l₁ * l₁ = 6 * l₁ ^ 2 by ring]
            have hc₂_le : c₂_sp ≤ c₁₂ := (le_max_right c₂_one c₂_sp).trans (le_max_right _ _)
            have hbase : c₂_sp * (l₁ : ℝ) ≤ c₁₂ * (r : ℝ) :=
              mul_le_mul hc₂_le hl₁_le_r (by positivity) (by positivity)
            have hexp_le : 6 * l₁ ^ 2 ≤ 6 * r ^ 2 :=
              Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hl₁r 2)
            calc (c₂_sp * (l₁ : ℝ)) ^ (6 * l₁ ^ 2)
                ≤ (c₁₂ * (r : ℝ)) ^ (6 * l₁ ^ 2) := pow_le_pow_left₀ (by positivity) hbase _
              _ ≤ (c₁₂ * (r : ℝ)) ^ (6 * r ^ 2) :=
                  pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc₁₁ hr_real1) hexp_le
              _ = (c₁₂ * (r : ℝ)) ^ ((12 * (r : ℝ) ^ 2) / 2) := by
                  rw [← Real.rpow_natCast]; congr 1; push_cast; ring
          rw [mul_pow]
          calc (s_sp : ℝ) ^ l₁ * ((c₂_sp * (l₁ : ℝ)) ^ (6 * l₁)) ^ l₁
              ≤ (c₁₂ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) *
                  (c₁₂ * (r : ℝ)) ^ ((12 * (r : ℝ) ^ 2) / 2) :=
                mul_le_mul hs_pow hc_pow (by positivity) (by positivity)
            _ = (c₁₂ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) := by
                rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have hc₁₀_le : (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) ≤
          (c₁₂ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
        Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_right (le_max_left (3 * c₁) c₂) (by positivity)) (by positivity)
      calc (Qsp.size : ℝ)
          ≤ ((s_sp : ℝ) * (c₂_sp * (l₁ : ℝ)) ^ (6 * l₁)) ^ l₁ * (P₁.size : ℝ) := hQsp_size_raw
        _ ≤ (c₁₂ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) *
              ((c₁₂ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) * (m : ℝ)) :=
            mul_le_mul hs_factor
              (hP₁_size.trans (mul_le_mul_of_nonneg_right hc₁₀_le (by positivity)))
              (Nat.cast_nonneg _) (by positivity)
        _ = (c₁₂ * (r : ℝ)) ^ ((18 * (r : ℝ) ^ 2) / 2) * (m : ℝ) := by
            rw [← mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
    -- Subcase `lq = 0`: `K₁ ⊆ Qsp.image = {0}`, so `K₂ = {0}` and `P₃ = SymmGAP.zero ℝ`
    rcases Nat.eq_zero_or_pos lq with hlq0 | hlq_pos
    · subst hlq0
      have hQsp_zero : Qsp.image = {0} := by
        ext x
        simp only [SymmGAP.mem_image_iff, Finset.univ_eq_empty, Finset.sum_empty,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨0, Qsp.zero_mem_box, hx.symm⟩⟩
      have hK₁_sub_zero : K₁ ⊆ {0} := hK₁_sub_P₁.trans (hP₁_sub_Qsp.trans hQsp_zero.subset)
      have hK₂_cov : (n : ℝ) - 2 * (n' : ℝ) ≤
          ({k : Fin n | a k ∈ closedNhbd ({0} : Set ℝ) δ}.ncard : ℝ) := by
        refine hK₁_cov.trans ?_
        exact Nat.cast_le.mpr
          (Set.ncard_le_ncard (fun k hk ↦ closedNhbd_mono_set hK₁_sub_zero δ hk) (Set.toFinite _))
      refine ⟨m, K₁, {0}, l₁, P₁, l₂, P₂, 0, SymmGAP.zero ℝ,
        hm_pos, hK₁_cgap, isCGAP_singleton_zero r hM2_pos,
        hK₁_cov, hm_part2,
        hl₁r, hK₁_sub_P₁, hP₁_size, hP₁_gen_bound,
        hl₂r, hP₂_prop, hK₁_sub_P₁.trans hP₁_sub_P₂, hP₂_size, fun h ↦ absurd h hm_ne1,
        hK₂_cov,
        Nat.zero_le r, SymmGAP.isProper_zero, by simp, ?_, fun j ↦ j.elim0⟩
      rw [SymmGAP.size_zero, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le hc₁₂_ge1 hm_ge1
    -- Subcase `1 ≤ lq`: slab-truncate `Qsp`'s box -> `V₂`, `K₂`, and second John GAP `P₃`
    · let hsp : Euc lq := WithLp.toLp 2 Qsp.gen
      let Vbox : Set (Euc lq) := {x : Euc lq | ∀ i : Fin lq, |x i| ≤ Qsp.dims i}
      let V₂ : Set (Euc lq) := Vbox ∩ {x : Euc lq | |inner ℝ x hsp| ≤ Ma + δ}
      have hVbox_cl : IsClosed Vbox := by
        have heq : Vbox = ⋂ i : Fin lq, {x : Euc lq | |x i| ≤ Qsp.dims i} := by
          ext x; simp [Vbox]
        rw [heq]
        exact isClosed_iInter fun i ↦
          isClosed_le (continuous_abs.comp (EuclideanSpace.proj i).continuous) continuous_const
      have hVbox_conv : Convex ℝ Vbox := by
        intro x hx y hy u v hu hv huv i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |u * x i + v * y i| ≤ |u * x i| + |v * y i| := abs_add_le _ _
          _ = u * |x i| + v * |y i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
          _ ≤ u * Qsp.dims i + v * Qsp.dims i :=
              add_le_add (mul_le_mul_of_nonneg_left (hx i) hu)
                (mul_le_mul_of_nonneg_left (hy i) hv)
          _ = Qsp.dims i := by rw [← add_mul, huv, one_mul]
      have hV₂_cl : IsClosed V₂ := hVbox_cl.inter
        (isClosed_le (continuous_abs.comp (continuous_id.inner continuous_const)) continuous_const)
      have hV₂_conv : Convex ℝ V₂ := hVbox_conv.inter (convex_slab hsp (Ma + δ))
      have hV₂_symm : ∀ x ∈ V₂, -x ∈ V₂ := fun x ⟨hx1, hx2⟩ ↦
        ⟨fun i ↦ by simpa using hx1 i, by simpa [inner_neg_left, abs_neg] using hx2⟩
      have hV₂_0 : (0 : Euc lq) ∈ V₂ := ⟨fun i ↦ by simpa using (Qsp.dims_pos i).le,
        by simp only [mem_ofPred_eq, inner_zero_left, abs_zero]; positivity⟩
      let F₂ : Set (Fin lq → ℤ) := {ν : Fin lq → ℤ | WithLp.toLp 2 (fun i ↦ (ν i : ℝ)) ∈ V₂}
      have hF₂_sub_box : F₂ ⊆ Qsp.box := fun ν hν i ↦ abs_le.mp (hν.1 i)
      have hF₂_fin : F₂.Finite := Qsp.finite_box.subset hF₂_sub_box
      have hbox_card_eq : Qsp.box.ncard = Qsp.size :=
        (Qsp.ncard_box).trans (Qsp.isProper_iff_size_eq_prod.mp hQsp_prop).symm
      have hF₂_card_le_Qsp : F₂.ncard ≤ Qsp.size :=
        hbox_card_eq ▸ Set.ncard_le_ncard hF₂_sub_box Qsp.finite_box
      have hQsp_le_M2 : Qsp.size ≤ M2_cap := by
        have hsq_nn : 0 ≤ (r : ℝ) ^ 2 := sq_nonneg (r : ℝ)
        have h18_le_21 : (c₁₂ * (r : ℝ)) ^ ((18 * (r : ℝ) ^ 2) / 2) ≤
            (c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le hc₁₁ hr_real1)
            (by linarith only [hsq_nn])
        dsimp only [M2_cap]
        exact (Nat.le_floor_iff
          (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hc₁₂_ge1 hm_ge1))).mpr
          (hQsp_size.trans (mul_le_mul_of_nonneg_right h18_le_21 (Nat.cast_nonneg m)))
      let K₂ : Set ℝ := {x : ℝ | ∃ ν ∈ F₂, x = ∑ i : Fin lq, (ν i : ℝ) * hsp i}
      have hK₂_cgap_lq : IsCGAP lq M2_cap K₂ :=
        ⟨hsp, V₂, hV₂_cl, hV₂_conv, hV₂_symm, hV₂_0, hF₂_fin,
          hF₂_card_le_Qsp.trans hQsp_le_M2, rfl⟩
      have hK₂_cgap : IsCGAP r M2_cap K₂ := hK₂_cgap_lq.mono_r hlqr
      -- `K₁ ⊆ K₂`, giving Part 5 immediately
      have hK₁_sub_K₂ : K₁ ⊆ K₂ := by
        rintro x ⟨ν₁, hν₁, rfl⟩
        have hx_Qsp : ∑ j : Fin r, (ν₁ j : ℝ) * h j ∈ Qsp.image :=
          hP₁_sub_Qsp (hK₁_sub_P₁ ⟨ν₁, hν₁, rfl⟩)
        obtain ⟨ν₂, hν₂_box, hν₂_eq⟩ := hx_Qsp
        have hν₂_eval : Qsp.eval ν₂ = ∑ i : Fin lq, (ν₂ i : ℝ) * hsp i := by
          simp [SymmGAP.eval_apply, hsp, zsmul_eq_mul]
        have habs_x : |∑ j : Fin r, (ν₁ j : ℝ) * h j| ≤ Ma + δ := by
          have h2 : |inner ℝ (WithLp.toLp 2 fun j ↦ (ν₁ j : ℝ)) h| ≤ Ma + δ := hν₁.2
          rwa [← intLinearEval_eq_inner, intLinearEval] at h2
        have hν₂_F₂ : ν₂ ∈ F₂ := by
          refine ⟨fun i ↦ abs_le.mpr (hν₂_box i), ?_⟩
          change |inner ℝ (WithLp.toLp 2 fun i ↦ (ν₂ i : ℝ)) hsp| ≤ Ma + δ
          rw [← intLinearEval_eq_inner]
          change |∑ i : Fin lq, (ν₂ i : ℝ) * hsp i| ≤ Ma + δ
          rw [← hν₂_eval, hν₂_eq]
          exact habs_x
        exact ⟨ν₂, hν₂_F₂, hν₂_eq.symm.trans hν₂_eval⟩
      have hK₂_cov : (n : ℝ) - 2 * (n' : ℝ) ≤ ({k : Fin n | a k ∈ closedNhbd K₂ δ}.ncard : ℝ) :=
        hK₁_cov.trans (Nat.cast_le.mpr
          (Set.ncard_le_ncard (fun k hk ↦ closedNhbd_mono_set hK₁_sub_K₂ δ hk) (Set.toFinite _)))
      -- Step 6: Second John GAP `PJ₂` on `(lq, V₂, ε₂)` with `t₂ < s_sp` -> proper `P₃`
      set t₂ : ℝ := (c₁ * (lq : ℝ)) ^ ((3 * (lq : ℝ)) / 2)
      have hlq_real1 : (1 : ℝ) ≤ (lq : ℝ) := Nat.one_le_cast.mpr hlq_pos
      have ht₂_ge1 : 1 ≤ t₂ := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hc₁ hlq_real1)
        (by positivity)
      have ht₂_pos : 0 < t₂ := zero_lt_one.trans_le ht₂_ge1
      have ht₂_le_t₁ : t₂ ≤ t₁ := by
        dsimp only [t₂, t₁]
        have hlq_le_r : (lq : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hlqr
        calc (c₁ * (lq : ℝ)) ^ ((3 * (lq : ℝ)) / 2)
            ≤ (c₁ * (r : ℝ)) ^ ((3 * (lq : ℝ)) / 2) :=
              Real.rpow_le_rpow (by positivity)
                (mul_le_mul_of_nonneg_left hlq_le_r (by positivity)) (by positivity)
          _ ≤ (c₁ * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2) :=
              Real.rpow_le_rpow_of_exponent_le
                (one_le_mul_of_one_le_of_one_le hc₁ hr_real1) (by linarith only [hlq_le_r])
      have ht₂_lt_ssp : t₂ < (s_sp : ℝ) := ht₂_le_t₁.trans_lt hs_sp_gt_t₁
      have hlq_ne : (Finset.univ : Finset (Fin lq)).Nonempty :=
        ⟨⟨0, hlq_pos⟩, Finset.mem_univ _⟩
      let Lmin : ℝ := (Finset.univ : Finset (Fin lq)).inf' hlq_ne Qsp.dims
      have hLmin_pos : 0 < Lmin := (Finset.lt_inf'_iff hlq_ne).mpr fun i _ ↦ Qsp.dims_pos i
      set ε₂ : ℝ := min ((Ma - δ) / max 1 ‖hsp‖) ((((s_sp : ℝ) - t₂) * Lmin) / t₂)
      have hε₂_pos : 0 < ε₂ := lt_min
        (div_pos (sub_pos.mpr hδ_lt_Ma) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
        (div_pos (mul_pos (sub_pos.mpr ht₂_lt_ssp) hLmin_pos) ht₂_pos)
      obtain ⟨l₃, PJ₂, hl₃lq, hPJ₂_inj, _hPJ₂_sub, hF₂_sub_dil, hPJ₂_gen, hPJ₂_dil, hPJ₂_size⟩ :=
        hjohn lq hV₂_conv hV₂_symm hV₂_0 hF₂_fin hε₂_pos rfl ht₂_pos
      have hl₃r : l₃ ≤ r := hl₃lq.trans hlqr
      let P₃ : SymmGAP ℝ l₃ := (PJ₂.dilate ht₂_pos).map (intLinearEval hsp)
      have hK₂_sub_P₃ : K₂ ⊆ P₃.image := by
        rintro _ ⟨ν, hν, rfl⟩
        rw [SymmGAP.image_map]
        exact ⟨ν, hF₂_sub_dil hν, rfl⟩
      -- Every element of `(PJ₂.dilate ht₂_pos).image` lies inside `(Qsp.dilate hs_sp).box`
      have hdil_in_sbox : ∀ ν ∈ (PJ₂.dilate ht₂_pos).image,
          ν ∈ (Qsp.dilate (Nat.cast_pos.mpr hs_sp_pos)).box := by
        intro ν hν i
        obtain ⟨z, ⟨v, hv, u, hu, rfl⟩, hz_eq⟩ := hPJ₂_dil ν hν
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        have hcoord_eq : (ν i : ℝ) = t₂ * (v i + u i) := by
          have h1 := congr_arg (fun w : Euc lq ↦ w i) hz_eq.symm
          simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h1
          exact h1
        have hui : |u i| ≤ ε₂ := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u i).trans hu
        have hε₂_s : t₂ * ε₂ ≤ ((s_sp : ℝ) - t₂) * Qsp.dims i := by
          have h1 : ε₂ ≤ (((s_sp : ℝ) - t₂) * Lmin) / t₂ := min_le_right _ _
          have h2 : t₂ * ε₂ ≤ ((s_sp : ℝ) - t₂) * Lmin := by
            calc t₂ * ε₂ ≤ t₂ * ((((s_sp : ℝ) - t₂) * Lmin) / t₂) :=
                  mul_le_mul_of_nonneg_left h1 ht₂_pos.le
              _ = ((s_sp : ℝ) - t₂) * Lmin := mul_div_cancel₀ _ ht₂_pos.ne'
          exact h2.trans (mul_le_mul_of_nonneg_left
            (Finset.inf'_le Qsp.dims (Finset.mem_univ i)) (sub_pos.mpr ht₂_lt_ssp).le)
        have habs_ν : |(ν i : ℝ)| ≤ (s_sp : ℝ) * Qsp.dims i := by
          rw [hcoord_eq, abs_mul, abs_of_pos ht₂_pos]
          calc t₂ * |v i + u i| ≤ t₂ * (|v i| + |u i|) :=
                mul_le_mul_of_nonneg_left (abs_add_le _ _) ht₂_pos.le
            _ ≤ t₂ * (Qsp.dims i + ε₂) :=
                mul_le_mul_of_nonneg_left (add_le_add (hv.1 i) hui) ht₂_pos.le
            _ = t₂ * Qsp.dims i + t₂ * ε₂ := mul_add _ _ _
            _ ≤ t₂ * Qsp.dims i + ((s_sp : ℝ) - t₂) * Qsp.dims i := by linarith only [hε₂_s]
            _ = (s_sp : ℝ) * Qsp.dims i := by ring
        simpa [SymmGAP.dims_dilate] using abs_le.mp habs_ν
      -- Properness of `P₃`: combine `s_sp`-properness of `Qsp` with `hPJ₂_inj`
      have hP₃_prop : P₃.IsProper := by
        intro m₁ hm₁ m₂ hm₂ heq
        let ν₁ : Fin lq → ℤ := (PJ₂.dilate ht₂_pos).eval m₁
        let ν₂ : Fin lq → ℤ := (PJ₂.dilate ht₂_pos).eval m₂
        have hν₁_sbox : ν₁ ∈ (Qsp.dilate (Nat.cast_pos.mpr hs_sp_pos)).box :=
          hdil_in_sbox ν₁ ⟨m₁, hm₁, rfl⟩
        have hν₂_sbox : ν₂ ∈ (Qsp.dilate (Nat.cast_pos.mpr hs_sp_pos)).box :=
          hdil_in_sbox ν₂ ⟨m₂, hm₂, rfl⟩
        have heval_map : ∀ m : Fin l₃ → ℤ,
            P₃.eval m = (Qsp.dilate (Nat.cast_pos.mpr hs_sp_pos)).eval
              ((PJ₂.dilate ht₂_pos).eval m) := fun m ↦ by
          have h1 : P₃.eval m = intLinearEval hsp ((PJ₂.dilate ht₂_pos).eval m) := by
            rw [SymmGAP.eval_apply, SymmGAP.eval_apply, map_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [map_zsmul]; rfl
          have h2 : ∀ ν : Fin lq → ℤ,
              intLinearEval hsp ν = (Qsp.dilate (Nat.cast_pos.mpr hs_sp_pos)).eval ν := fun ν ↦ by
            simp [intLinearEval, SymmGAP.eval_apply, SymmGAP.gen_dilate, hsp, zsmul_eq_mul]
          exact h1.trans (h2 _)
        have hν_eq : ν₁ = ν₂ := hQsp_sprop hν₁_sbox hν₂_sbox
          ((heval_map m₁).symm.trans (heq.trans (heval_map m₂)))
        have hdil_eq : PJ₂.eval m₁ = PJ₂.eval m₂ := by
          simpa [ν₁, ν₂, SymmGAP.eval_apply, SymmGAP.gen_dilate] using hν_eq
        exact hPJ₂_inj hdil_eq
      -- Generator bound for `P₃`
      have hpad₂_bound :
          ∀ z ∈ V₂ + Metric.closedBall (0 : Euc lq) ε₂, |inner ℝ z hsp| ≤ 2 * Ma := by
        rintro _ ⟨v, hv, u, hu, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hu
        have hε₂_le : ε₂ ≤ (Ma - δ) / max 1 ‖hsp‖ := min_le_left _ _
        have huh : |inner ℝ u hsp| ≤ Ma - δ := by
          calc |inner ℝ u hsp| ≤ ‖u‖ * ‖hsp‖ := abs_real_inner_le_norm u hsp
            _ ≤ ((Ma - δ) / max 1 ‖hsp‖) * max 1 ‖hsp‖ :=
                mul_le_mul (hu.trans hε₂_le) (le_max_right 1 ‖hsp‖) (norm_nonneg hsp)
                  (by positivity)
            _ = Ma - δ := div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖hsp‖)).ne'
        rw [inner_add_left]
        have hv2 : |inner ℝ v hsp| ≤ Ma + δ := hv.2
        exact (abs_add_le _ _).trans (by linarith only [hv2, huh])
      have hP₃_gen_bound :
          ∀ j : Fin l₃, |P₃.gen j| ≤ 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ) := by
        intro j
        change |intLinearEval hsp (PJ₂.gen j)| ≤ _
        rw [intLinearEval_eq_inner]
        obtain ⟨z, hz, hz_eq⟩ := hPJ₂_gen j
        rw [← hz_eq, real_inner_smul_left, abs_mul, abs_of_pos (zero_lt_one.trans_le hlq_real1)]
        have hlq_le_r : (lq : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hlqr
        calc (lq : ℝ) * |inner ℝ z hsp| ≤ (lq : ℝ) * (2 * Ma) :=
              mul_le_mul_of_nonneg_left (hpad₂_bound z hz) (by positivity)
          _ ≤ (r : ℝ) * (2 * Ma) := mul_le_mul_of_nonneg_right hlq_le_r (by positivity)
          _ = 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ) := by dsimp only [Ma]; ring
      -- Size bound for `P₃`: `≤ (c₁₂ * r)^(21 r^2 / 2) * m`
      have hP₃_size : (P₃.size : ℝ) ≤ (c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ) := by
        have hmap_le : (P₃.size : ℝ) ≤ ((PJ₂.dilate ht₂_pos).size : ℝ) := by
          exact_mod_cast (PJ₂.dilate ht₂_pos).size_map_le (intLinearEval hsp)
        have h2t2_pow : (2 * t₂ + 1) ^ lq ≤ (c₁₂ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := by
          calc (2 * t₂ + 1) ^ lq ≤ (2 * t₁ + 1) ^ lq :=
                pow_le_pow_left₀ (by positivity) (by linarith only [ht₂_le_t₁]) lq
            _ ≤ (2 * t₁ + 1) ^ r := pow_le_pow_right₀ (by linarith only [ht₁_ge1]) hlqr
            _ ≤ (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) := h2t1_pow
            _ ≤ (c₁₂ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) :=
                Real.rpow_le_rpow (by positivity)
                  (mul_le_mul_of_nonneg_right (le_max_left (3 * c₁) c₂) (by positivity))
                  (by positivity)
        calc (P₃.size : ℝ) ≤ ((PJ₂.dilate ht₂_pos).size : ℝ) := hmap_le
          _ ≤ (2 * t₂ + 1) ^ lq * (F₂.ncard : ℝ) := hPJ₂_size
          _ ≤ (c₁₂ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) *
                ((c₁₂ * (r : ℝ)) ^ ((18 * (r : ℝ) ^ 2) / 2) * (m : ℝ)) :=
              mul_le_mul h2t2_pow
                ((Nat.cast_le.mpr hF₂_card_le_Qsp).trans hQsp_size)
                (Nat.cast_nonneg _) (by positivity)
          _ = (c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ) := by
              rw [← mul_assoc, ← Real.rpow_add (by positivity)]; congr 2; ring
      exact ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
        hm_pos, hK₁_cgap, hK₂_cgap,
        hK₁_cov, hm_part2,
        hl₁r, hK₁_sub_P₁, hP₁_size, hP₁_gen_bound,
        hl₂r, hP₂_prop, hK₁_sub_P₁.trans hP₁_sub_P₂, hP₂_size, fun h ↦ absurd h hm_ne1,
        hK₂_cov,
        hl₃r, hP₃_prop, hK₂_sub_P₃, hP₃_size, hP₃_gen_bound⟩

/-! ### 4. Theorems 7–10: Non-Asymptotic 1D and Multivariate CGAP/GAP Inverse Theorems -/

/-- **Theorem 7** (`main.tex:752-798`, Parts 1–6):
1D non-asymptotic CGAP and proper symmetric GAP inverse theorem via $p(\tau/\varkappa)$. -/
theorem theorem7_cgap_gap_inverse_tail :
    ∃ c₉ c₁₀ c₁₁ c₁₂ : ℝ, 1 ≤ c₉ ∧ 1 ≤ c₁₀ ∧ 1 ≤ c₁₁ ∧ 1 ≤ c₁₂ ∧
      ∀ {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → ℝ)
        {ϰ δ τ : ℝ}, 0 < ϰ → 0 < δ → 0 < τ → δ ≤ min ϰ τ →
        0 < symmTailProb (symmLaw μ) (τ / ϰ) →
        ∀ (r : ℕ) {n' : ℕ}, 0 < n' → n' ≤ n →
        let q := concFunc (weightedSumLawReal μ a) τ
        ((2 * c₉ ^ (r + 1) * ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ϰ) / (q * δ)) ^
            ((2 : ℝ) / ((r : ℝ) + 1)) / symmTailProb (symmLaw μ) (τ / ϰ) < (n' : ℝ) →
        ∃ (m : ℕ) (K₁ K₂ : Set ℝ) (l₁ : ℕ) (P₁ : SymmGAP ℝ l₁)
          (l₂ : ℕ) (P₂ : SymmGAP ℝ l₂) (l₃ : ℕ) (P₃ : SymmGAP ℝ l₃),
          0 < m ∧ IsCGAP r m K₁ ∧
          IsCGAP r ⌊(c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ)⌋₊ K₂ ∧
          (n : ℝ) - 2 * (n' : ℝ) ≤ ({k : Fin n | a k ∈ closedNhbd K₁ δ}.ncard : ℝ) ∧
          (m : ℝ) ≤ (2 * c₉ ^ (r + 1) * ϰ) /
              (q * δ * Real.sqrt (symmTailProb (symmLaw μ) (τ / ϰ) * (n' : ℝ))) + 1 ∧
          l₁ ≤ r ∧ K₁ ⊆ P₁.image ∧
          (P₁.size : ℝ) ≤ (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (∀ j : Fin l₁, |P₁.gen j| ≤ 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ)) ∧
          l₂ ≤ r ∧ P₂.IsProper ∧ K₁ ⊆ P₂.image ∧
          (P₂.size : ℝ) ≤ (c₁₁ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (n : ℝ) - 2 * (n' : ℝ) ≤ ({k : Fin n | a k ∈ closedNhbd K₂ δ}.ncard : ℝ) ∧
          l₃ ≤ r ∧ P₃.IsProper ∧ K₂ ⊆ P₃.image ∧
          (P₃.size : ℝ) ≤ (c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (∀ j : Fin l₃, |P₃.gen j| ≤ 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ)) := by
  obtain ⟨c₃, hc₃, hth2⟩ := theorem2_weightedSum_cgap_tail
  obtain ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₂, hcore⟩ := cgap_gap_inverse_core hc₃
  refine ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₂, ?_⟩
  intro n μ _ a ϰ δ τ hϰ hδ hτ hδ_min hp r n' hn'₀ hn'n q hn'_lt
  have hn_pos : 0 < n := lt_of_lt_of_le hn'₀ hn'n
  obtain ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
      hm, hK₁, hK₂, hp1, hp2, hl₁, hsub₁, hsize₁, hgen₁,
      hl₂, hprop₂, hsub₂, hsize₂, _hm1, hp5, hl₃, hprop₃, hsub₃, hsize₃, hgen₃⟩ :=
    hcore a r hϰ hδ (le_min_iff.mp hδ_min).1 (concFunc_pos (weightedSumLawReal μ a) hτ) hp
      hn'₀ hn'n (fun hm hβ ↦ hth2 hn_pos μ a hϰ hδ hτ r hm hp hβ) hn'_lt.le
  exact ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
    hm, hK₁, hK₂, hp1, hp2, hl₁, hsub₁, hsize₁, hgen₁,
    hl₂, hprop₂, hsub₂, hsize₂, hp5, hl₃, hprop₃, hsub₃, hsize₃, hgen₃⟩

private lemma lambda_arak_step {c₄ : ℝ} (hc₄ : 1 ≤ c₄) {n r m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : Fin n → ℝ) {ϰ δ lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le1 : lam ≤ 1) (hβ : 0 < arakBeta r m (symmSpectralMeasure a) δ) :
    c₄ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
      (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ)) +
        ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
          (((n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) ≤
    c₄ ^ (r + 1) * (1 + (⌊ϰ / δ⌋₊ : ℝ)) *
      (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * lam * arakBeta r m (symmSpectralMeasure a) δ)) +
        ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
          (((n : ℝ) * lam * arakBeta r m (symmSpectralMeasure a) δ) ^ (((r : ℝ) + 1) / 2))) := by
  have hc₄_pos : 0 < c₄ := zero_lt_one.trans_le hc₄
  have hle : (n : ℝ) * lam * arakBeta r m (symmSpectralMeasure a) δ ≤
      (n : ℝ) * arakBeta r m (symmSpectralMeasure a) δ := by
    nlinarith [mul_pos (Nat.cast_pos.mpr hn) hβ]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (by positivity))
  · rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hle (by positivity))) (by positivity)

/-- **Theorem 8** (`main.tex:801-802`, Parts 1–6):
the statement of Theorem 7 holds with $p(\tau/\varkappa)$ replaced by $\lambda_1(\tau/\varkappa)$
whenever $\lambda_1(\tau/\varkappa) \ge \lambda_0 > 0$. -/
theorem theorem8_cgap_gap_inverse_lambda {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ c₉ c₁₀ c₁₁ c₁₂ : ℝ, 1 ≤ c₉ ∧ 1 ≤ c₁₀ ∧ 1 ≤ c₁₁ ∧ 1 ≤ c₁₂ ∧
      ∀ {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → ℝ)
        {ϰ δ τ : ℝ}, 0 < ϰ → 0 < δ → 0 < τ → δ ≤ min ϰ τ →
        lam₀ ≤ symmLambda 1 (symmLaw μ) (τ / ϰ) →
        ∀ (r : ℕ) {n' : ℕ}, 0 < n' → n' ≤ n →
        let q := concFunc (weightedSumLawReal μ a) τ
        ((2 * c₉ ^ (r + 1) * ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ϰ) / (q * δ)) ^
            ((2 : ℝ) / ((r : ℝ) + 1)) / symmLambda 1 (symmLaw μ) (τ / ϰ) < (n' : ℝ) →
        ∃ (m : ℕ) (K₁ K₂ : Set ℝ) (l₁ : ℕ) (P₁ : SymmGAP ℝ l₁)
          (l₂ : ℕ) (P₂ : SymmGAP ℝ l₂) (l₃ : ℕ) (P₃ : SymmGAP ℝ l₃),
          0 < m ∧ IsCGAP r m K₁ ∧
          IsCGAP r ⌊(c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ)⌋₊ K₂ ∧
          (n : ℝ) - 2 * (n' : ℝ) ≤ ({k : Fin n | a k ∈ closedNhbd K₁ δ}.ncard : ℝ) ∧
          (m : ℝ) ≤ (2 * c₉ ^ (r + 1) * ϰ) /
              (q * δ * Real.sqrt (symmLambda 1 (symmLaw μ) (τ / ϰ) * (n' : ℝ))) + 1 ∧
          l₁ ≤ r ∧ K₁ ⊆ P₁.image ∧
          (P₁.size : ℝ) ≤ (c₁₀ * (r : ℝ)) ^ ((3 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (∀ j : Fin l₁, |P₁.gen j| ≤ 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ)) ∧
          l₂ ≤ r ∧ P₂.IsProper ∧ K₁ ⊆ P₂.image ∧
          (P₂.size : ℝ) ≤ (c₁₁ * (r : ℝ)) ^ ((15 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (n : ℝ) - 2 * (n' : ℝ) ≤ ({k : Fin n | a k ∈ closedNhbd K₂ δ}.ncard : ℝ) ∧
          l₃ ≤ r ∧ P₃.IsProper ∧ K₂ ⊆ P₃.image ∧
          (P₃.size : ℝ) ≤ (c₁₂ * (r : ℝ)) ^ ((21 * (r : ℝ) ^ 2) / 2) * (m : ℝ) ∧
          (∀ j : Fin l₃, |P₃.gen j| ≤ 2 * (r : ℝ) * ‖WithLp.toLp 2 a‖ / Real.sqrt (n' : ℝ)) := by
  obtain ⟨c₄, hc₄, hth3⟩ := theorem3_weightedSum_cgap_lambda hlam₀
  obtain ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₂, hcore⟩ := cgap_gap_inverse_core hc₄
  refine ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₂, ?_⟩
  intro n μ _ a ϰ δ τ hϰ hδ hτ hδ_min hlam_ge r n' hn'₀ hn'n q hn'_lt
  have hn_pos : 0 < n := lt_of_lt_of_le hn'₀ hn'n
  set lam : ℝ := symmLambda 1 (symmLaw μ) (τ / ϰ)
  have hlam_pos : 0 < lam := hlam₀.trans_le hlam_ge
  have hlam_le1 : lam ≤ 1 := symmLambda_le_one 1 (symmLaw μ) (τ / ϰ)
  obtain ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
      hm, hK₁, hK₂, hp1, hp2, hl₁, hsub₁, hsize₁, hgen₁,
      hl₂, hprop₂, hsub₂, hsize₂, _hm1, hp5, hl₃, hprop₃, hsub₃, hsize₃, hgen₃⟩ :=
    hcore a r hϰ hδ (le_min_iff.mp hδ_min).1 (concFunc_pos (weightedSumLawReal μ a) hτ) hlam_pos
      hn'₀ hn'n (fun hm hβ ↦ (hth3 hn_pos μ a hϰ hδ hτ r hm hlam_ge hβ).trans
        (lambda_arak_step hc₄ hn_pos hm a hlam_pos hlam_le1 hβ)) hn'_lt.le
  exact ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
    hm, hK₁, hK₂, hp1, hp2, hl₁, hsub₁, hsize₁, hgen₁,
    hl₂, hprop₂, hsub₂, hsize₂, hp5, hl₃, hprop₃, hsub₃, hsize₃, hgen₃⟩

/-- **Theorem 9** (`main.tex:827-885`, Parts 1–6):
multivariate coordinatewise CGAP and proper symmetric GAP inverse theorem via
$p(\tau_j / \varkappa_j)$. -/
theorem theorem9_multivariate_cgap_gap_inverse_tail :
    ∃ c₉ c₁₀ c₁₁ c₁₂ : ℝ, 1 ≤ c₉ ∧ 1 ≤ c₁₀ ∧ 1 ≤ c₁₁ ∧ 1 ≤ c₁₂ ∧
      ∀ {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → Euc d)
        {ϰ δ τ : Fin d → ℝ}, (∀ j, 0 < ϰ j) → (∀ j, 0 < δ j) → (∀ j, 0 < τ j) →
        (∀ j, δ j ≤ min (ϰ j) (τ j)) →
        (∀ j, 0 < symmTailProb (symmLaw μ) (τ j / ϰ j)) →
        ∀ (r n' : Fin d → ℕ), (∀ j, 0 < n' j) → (∀ j, n' j ≤ n) →
        let q : Fin d → ℝ := fun j ↦
          concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j)
        (∀ j : Fin d,
          ((2 * c₉ ^ (r j + 1) * ((r j : ℝ) + 1) ^ ((5 * (r j : ℝ)) / 2) * ϰ j) /
              (q j * δ j)) ^ ((2 : ℝ) / ((r j : ℝ) + 1)) /
            symmTailProb (symmLaw μ) (τ j / ϰ j) ≤ (n' j : ℝ)) →
        ∀ j : Fin d,
          ∃ (m : ℕ) (K₁ K₂ : Set ℝ)
            (l₁ : ℕ) (P₁ : SymmGAP ℝ l₁)
            (l₂ : ℕ) (P₂ : SymmGAP ℝ l₂)
            (l₃ : ℕ) (P₃ : SymmGAP ℝ l₃),
            0 < m ∧
            IsCGAP (r j) m K₁ ∧
            IsCGAP (r j) ⌊(c₁₂ * (r j : ℝ)) ^ ((21 * (r j : ℝ) ^ 2) / 2) * (m : ℝ)⌋₊ K₂ ∧
            (n : ℝ) - 2 * (n' j : ℝ) ≤ ({k : Fin n | a k j ∈ closedNhbd K₁ (δ j)}.ncard : ℝ) ∧
            (m : ℝ) ≤ (2 * c₉ ^ (r j + 1) * ϰ j) /
                (q j * δ j *
                  Real.sqrt (symmTailProb (symmLaw μ) (τ j / ϰ j) * (n' j : ℝ))) + 1 ∧
            l₁ ≤ r j ∧ K₁ ⊆ P₁.image ∧
            (P₁.size : ℝ) ≤ (c₁₀ * (r j : ℝ)) ^ ((3 * (r j : ℝ) ^ 2) / 2) * (m : ℝ) ∧
            (∀ p : Fin l₁, |P₁.gen p| ≤
              2 * (r j : ℝ) * ‖WithLp.toLp 2 (fun k ↦ a k j)‖ / Real.sqrt (n' j : ℝ)) ∧
            l₂ ≤ r j ∧ P₂.IsProper ∧ K₁ ⊆ P₂.image ∧
            (P₂.size : ℝ) ≤ (c₁₁ * (r j : ℝ)) ^ ((15 * (r j : ℝ) ^ 2) / 2) * (m : ℝ) ∧
            (n : ℝ) - 2 * (n' j : ℝ) ≤ ({k : Fin n | a k j ∈ closedNhbd K₂ (δ j)}.ncard : ℝ) ∧
            l₃ ≤ r j ∧ P₃.IsProper ∧ K₂ ⊆ P₃.image ∧
            (P₃.size : ℝ) ≤ (c₁₂ * (r j : ℝ)) ^ ((21 * (r j : ℝ) ^ 2) / 2) * (m : ℝ) ∧
            (∀ p : Fin l₃, |P₃.gen p| ≤
              2 * (r j : ℝ) * ‖WithLp.toLp 2 (fun k ↦ a k j)‖ / Real.sqrt (n' j : ℝ)) := by
  obtain ⟨c₃, hc₃, hth2⟩ := theorem2_weightedSum_cgap_tail
  obtain ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₂, hcore⟩ := cgap_gap_inverse_core hc₃
  refine ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₂, ?_⟩
  intro d n μ _ a ϰ δ τ hϰ hδ hτ hδ_min hp r n' hn'₀ hn'n q hn'_le j
  have hn_pos : 0 < n := lt_of_lt_of_le (hn'₀ j) (hn'n j)
  have hqj_eq : q j = concFunc (weightedSumLawReal μ (fun k ↦ a k j)) (τ j) := by
    simp [q, weightedSumLaw_map_coord_eq_real]
  have hn'_le' := hn'_le j
  rw [hqj_eq] at hn'_le'
  obtain ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
      hm, hK₁, hK₂, hp1, hp2, hl₁, hsub₁, hsize₁, hgen₁,
      hl₂, hprop₂, hsub₂, hsize₂, _hm1, hp5, hl₃, hprop₃, hsub₃, hsize₃, hgen₃⟩ :=
    hcore (fun k ↦ a k j) (r j) (hϰ j) (hδ j) (le_min_iff.mp (hδ_min j)).1
      (concFunc_pos (weightedSumLawReal μ (fun k ↦ a k j)) (hτ j)) (hp j)
      (hn'₀ j) (hn'n j)
      (fun hm hβ ↦ hth2 hn_pos μ (fun k ↦ a k j) (hϰ j) (hδ j) (hτ j) (r j) hm (hp j) hβ)
      hn'_le'
  rw [← hqj_eq] at hp2
  exact ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
    hm, hK₁, hK₂, hp1, hp2, hl₁, hsub₁, hsize₁, hgen₁,
    hl₂, hprop₂, hsub₂, hsize₂, hp5, hl₃, hprop₃, hsub₃, hsize₃, hgen₃⟩

/-- **Theorem 10** (`main.tex:896-898`, Parts 1–6):
the statement of Theorem 9 holds with $p(\tau_j/\varkappa_j)$ replaced by
$\lambda_1(\tau_j/\varkappa_j)$ whenever $\lambda_1(\tau_j/\varkappa_j) \ge \lambda_0 > 0$. -/
theorem theorem10_multivariate_cgap_gap_inverse_lambda {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    ∃ c₉ c₁₀ c₁₁ c₁₂ : ℝ, 1 ≤ c₉ ∧ 1 ≤ c₁₀ ∧ 1 ≤ c₁₁ ∧ 1 ≤ c₁₂ ∧
      ∀ {d n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : Fin n → Euc d)
        {ϰ δ τ : Fin d → ℝ}, (∀ j, 0 < ϰ j) → (∀ j, 0 < δ j) → (∀ j, 0 < τ j) →
        (∀ j, δ j ≤ min (ϰ j) (τ j)) →
        (∀ j, lam₀ ≤ symmLambda 1 (symmLaw μ) (τ j / ϰ j)) →
        ∀ (r n' : Fin d → ℕ), (∀ j, 0 < n' j) → (∀ j, n' j ≤ n) →
        let q : Fin d → ℝ := fun j ↦
          concFunc ((weightedSumLaw μ a).map (fun x : Euc d ↦ x j)) (τ j)
        (∀ j : Fin d,
          ((2 * c₉ ^ (r j + 1) * ((r j : ℝ) + 1) ^ ((5 * (r j : ℝ)) / 2) * ϰ j) /
              (q j * δ j)) ^ ((2 : ℝ) / ((r j : ℝ) + 1)) /
            symmLambda 1 (symmLaw μ) (τ j / ϰ j) ≤ (n' j : ℝ)) →
        ∀ j : Fin d,
          ∃ (m : ℕ) (K₁ K₂ : Set ℝ)
            (l₁ : ℕ) (P₁ : SymmGAP ℝ l₁)
            (l₂ : ℕ) (P₂ : SymmGAP ℝ l₂)
            (l₃ : ℕ) (P₃ : SymmGAP ℝ l₃),
            0 < m ∧
            IsCGAP (r j) m K₁ ∧
            IsCGAP (r j) ⌊(c₁₂ * (r j : ℝ)) ^ ((21 * (r j : ℝ) ^ 2) / 2) * (m : ℝ)⌋₊ K₂ ∧
            (n : ℝ) - 2 * (n' j : ℝ) ≤ ({k : Fin n | a k j ∈ closedNhbd K₁ (δ j)}.ncard : ℝ) ∧
            (m : ℝ) ≤ (2 * c₉ ^ (r j + 1) * ϰ j) /
                (q j * δ j *
                  Real.sqrt (symmLambda 1 (symmLaw μ) (τ j / ϰ j) * (n' j : ℝ))) + 1 ∧
            l₁ ≤ r j ∧ K₁ ⊆ P₁.image ∧
            (P₁.size : ℝ) ≤ (c₁₀ * (r j : ℝ)) ^ ((3 * (r j : ℝ) ^ 2) / 2) * (m : ℝ) ∧
            (∀ p : Fin l₁, |P₁.gen p| ≤
              2 * (r j : ℝ) * ‖WithLp.toLp 2 (fun k ↦ a k j)‖ / Real.sqrt (n' j : ℝ)) ∧
            l₂ ≤ r j ∧ P₂.IsProper ∧ K₁ ⊆ P₂.image ∧
            (P₂.size : ℝ) ≤ (c₁₁ * (r j : ℝ)) ^ ((15 * (r j : ℝ) ^ 2) / 2) * (m : ℝ) ∧
            (n : ℝ) - 2 * (n' j : ℝ) ≤ ({k : Fin n | a k j ∈ closedNhbd K₂ (δ j)}.ncard : ℝ) ∧
            l₃ ≤ r j ∧ P₃.IsProper ∧ K₂ ⊆ P₃.image ∧
            (P₃.size : ℝ) ≤ (c₁₂ * (r j : ℝ)) ^ ((21 * (r j : ℝ) ^ 2) / 2) * (m : ℝ) ∧
            (∀ p : Fin l₃, |P₃.gen p| ≤
              2 * (r j : ℝ) * ‖WithLp.toLp 2 (fun k ↦ a k j)‖ / Real.sqrt (n' j : ℝ)) := by
  obtain ⟨c₄, hc₄, hth3⟩ := theorem3_weightedSum_cgap_lambda hlam₀
  obtain ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₂, hcore⟩ := cgap_gap_inverse_core hc₄
  refine ⟨c₉, c₁₀, c₁₁, c₁₂, hc₉, hc₁₀, hc₁₁, hc₁₂, ?_⟩
  intro d n μ _ a ϰ δ τ hϰ hδ hτ hδ_min hlam_ge r n' hn'₀ hn'n q hn'_le j
  have hn_pos : 0 < n := lt_of_lt_of_le (hn'₀ j) (hn'n j)
  have hqj_eq : q j = concFunc (weightedSumLawReal μ (fun k ↦ a k j)) (τ j) := by
    simp [q, weightedSumLaw_map_coord_eq_real]
  have hn'_le' := hn'_le j
  rw [hqj_eq] at hn'_le'
  set lam : ℝ := symmLambda 1 (symmLaw μ) (τ j / ϰ j)
  have hlam_pos : 0 < lam := hlam₀.trans_le (hlam_ge j)
  have hlam_le1 : lam ≤ 1 := symmLambda_le_one 1 (symmLaw μ) (τ j / ϰ j)
  obtain ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
      hm, hK₁, hK₂, hp1, hp2, hl₁, hsub₁, hsize₁, hgen₁,
      hl₂, hprop₂, hsub₂, hsize₂, _hm1, hp5, hl₃, hprop₃, hsub₃, hsize₃, hgen₃⟩ :=
    hcore (fun k ↦ a k j) (r j) (hϰ j) (hδ j) (le_min_iff.mp (hδ_min j)).1
      (concFunc_pos (weightedSumLawReal μ (fun k ↦ a k j)) (hτ j)) hlam_pos
      (hn'₀ j) (hn'n j)
      (fun hm hβ ↦
        (hth3 hn_pos μ (fun k ↦ a k j) (hϰ j) (hδ j) (hτ j) (r j) hm (hlam_ge j) hβ).trans
          (lambda_arak_step hc₄ hn_pos hm (fun k ↦ a k j) hlam_pos hlam_le1 hβ))
      hn'_le'
  rw [← hqj_eq] at hp2
  exact ⟨m, K₁, K₂, l₁, P₁, l₂, P₂, l₃, P₃,
    hm, hK₁, hK₂, hp1, hp2, hl₁, hsub₁, hsize₁, hgen₁,
    hl₂, hprop₂, hsub₂, hsize₂, hp5, hl₃, hprop₃, hsub₃, hsize₃, hgen₃⟩

/-! ### 5. Theorems 11–12: Polynomial-Regime Proper GAP Inverse Theorems -/

private lemma asymptotic_proper_gap_of_base {c₀ : ℝ} (hc₀ : 1 ≤ c₀)
    {d : ℕ} {θ A B D ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hDθ : D < θ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧
      ∀ {b ϰ δ τ Brate : ℕ → ℝ},
        (∀ n, 0 < b n) → (∀ n, 0 < ϰ n) → (∀ n, 0 < δ n) → (∀ n, 0 < τ n) →
        (∀ n, ε₃ * (b n) ^ (-D) ≤ Brate n) →
        (∀ n, ε₄ * (b n) ^ (-B) ≤ δ n / ϰ n) →
        (∀ n, δ n / ϰ n ≤ 1) → (∀ n, δ n ≤ τ n) →
        Tendsto b atTop atTop →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ∀ n : ℕ, Fin n → Euc d),
        (∀ n (j : Fin d), 0 < n → ∀ (r : ℕ) {m : ℕ}, 0 < m →
          0 < arakBeta r m (symmSpectralMeasure (fun k ↦ a n k j)) (δ n) →
          concFunc (weightedSumLawReal μ (fun k ↦ a n k j)) (τ n) ≤
            c₀ ^ (r + 1) * (1 + (⌊ϰ n / δ n⌋₊ : ℝ)) *
              (1 / ((m : ℝ) * Real.sqrt ((n : ℝ) * Brate n *
                  arakBeta r m (symmSpectralMeasure (fun k ↦ a n k j)) (δ n))) +
                ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                  (((n : ℝ) * Brate n *
                    arakBeta r m (symmSpectralMeasure (fun k ↦ a n k j)) (δ n)) ^
                      (((r : ℝ) + 1) / 2)))) →
        (∀ n (j : Fin d),
          ε₁ * (b n) ^ (-A) ≤
            concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (n' : Fin d → ℕ),
          (∀ j : Fin d, ε₂ * (b n) ^ θ ≤ (n' j : ℝ) ∧ n' j ≤ n) →
          ∃ (L : ℕ) (P : SymmGAP (Euc d) L), L ≤ R ∧ P.IsProper ∧
            (n : ℝ) - 2 * ∑ j : Fin d, (n' j : ℝ) ≤
              ({k : Fin n | a n k ∈ closedNhbdInf P.image (δ n)}.ncard : ℝ) ∧
            (P.size : ℝ) ≤ ∏ j : Fin d,
              max (C * (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))⁻¹ *
                (δ n / ϰ n)⁻¹ * ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ))) 1 := by
  obtain ⟨c₉, _c₁₀, c₁₁, _c₁₂, hc₉, _hc₁₀, hc₁₁, _hc₁₂, hcore⟩ := cgap_gap_inverse_core hc₀
  have hθ_pos : 0 < θ := lt_of_le_of_lt hD hDθ
  have hgap : 0 < θ - D := sub_pos.mpr hDθ
  have hAB_pos : 0 < A + B := add_pos_of_pos_of_nonneg hA hB
  let r₀ : ℕ := ⌊(4 * (A + B)) / (θ - D)⌋₊ + 1
  have hr₀_pos : 0 < r₀ := Nat.succ_pos _
  have hr₀_gt : (4 * (A + B)) / (θ - D) < (r₀ : ℝ) := by
    dsimp only [r₀]; push_cast; exact Nat.lt_floor_add_one _
  have hr₀1_pos : 0 < (r₀ : ℝ) + 1 := by positivity
  have hexp_lt : (2 * (A + B)) / ((r₀ : ℝ) + 1) + D ≤ θ - (θ - D) / 2 := by
    have h1 : (4 * (A + B)) / (θ - D) < (r₀ : ℝ) + 1 := by linarith
    have h2 : 4 * (A + B) < ((r₀ : ℝ) + 1) * (θ - D) := (div_lt_iff₀ hgap).mp h1
    have h3 : (2 * (A + B)) / ((r₀ : ℝ) + 1) < (θ - D) / 2 := by
      rw [div_lt_div_iff₀ hr₀1_pos zero_lt_two]; linarith
    linarith
  set η : ℝ := (θ - D) / 2
  have hη_pos : 0 < η := half_pos hgap
  set K₀ : ℝ :=
    (2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2) * ε₁⁻¹ * ε₄⁻¹) ^
      ((2 : ℝ) / ((r₀ : ℝ) + 1)) * ε₃⁻¹
  have hK₀_pos : 0 < K₀ := by positivity
  set B_thresh : ℝ := max 1 ((K₀ / ε₂) ^ (η⁻¹))
  set C_size : ℝ := 4 * c₉ ^ (r₀ + 1) * (c₁₁ * (r₀ : ℝ)) ^ ((15 * (r₀ : ℝ) ^ 2) / 2)
  have hC_pos : 0 < C_size := by positivity
  refine ⟨d * r₀, C_size, hC_pos, ?_⟩
  intro b ϰ δ τ Brate hb_pos hϰ hδ hτ hB_lb hρ_lb hρ_ub hδτ hb_lim μ _ a harak hq_lb
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hb_lim.eventually_ge_atTop B_thresh)
  refine ⟨N₀, fun n hn_ge n' hn'_cond ↦ ?_⟩
  have hb_ge_thresh : B_thresh ≤ b n := hN₀ n hn_ge
  have hb1 : 1 ≤ b n := (le_max_left 1 _).trans hb_ge_thresh
  have hb_eta : (K₀ / ε₂) ^ (η⁻¹) ≤ b n := (le_max_right 1 _).trans hb_ge_thresh
  have hK₀_le_ε₂ : K₀ ≤ ε₂ * (b n) ^ η := by
    have h1 := Real.rpow_le_rpow (by positivity) hb_eta hη_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hη_pos.ne', Real.rpow_one] at h1
    linarith [(div_le_iff₀ hε₂).mp h1]
  have hδϰ : δ n ≤ ϰ n := (div_le_one (hϰ n)).mp (hρ_ub n)
  have hδ_min : δ n ≤ min (ϰ n) (τ n) := le_min hδϰ (hδτ n)
  have hBrate_pos : 0 < Brate n :=
    (mul_pos hε₃ (Real.rpow_pos_of_pos (hb_pos n) (-D))).trans_le (hB_lb n)
  -- Coordinatewise application of `cgap_gap_inverse_core` at constant rank `r₀`
  have hcoord : ∀ j : Fin d,
      ∃ (l₂ : ℕ) (P₂ : SymmGAP ℝ l₂),
        l₂ ≤ r₀ ∧ P₂.IsProper ∧
        (n : ℝ) - 2 * (n' j : ℝ) ≤
          ({k : Fin n | a n k j ∈ closedNhbd P₂.image (δ n)}.ncard : ℝ) ∧
        (P₂.size : ℝ) ≤
          max (C_size *
            (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))⁻¹ *
            (δ n / ϰ n)⁻¹ * ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ))) 1 := by
    intro j
    have hn'j_pos_r : 0 < (n' j : ℝ) :=
      (mul_pos hε₂ (zero_lt_one.trans_le (Real.one_le_rpow hb1 hθ_pos.le))).trans_le
        (hn'_cond j).1
    have hn'j_pos : 0 < n' j := Nat.cast_pos.mp hn'j_pos_r
    have hn_pos : 0 < n := lt_of_lt_of_le hn'j_pos (hn'_cond j).2
    set qj : ℝ := concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)
    have hqj_eq : qj = concFunc (weightedSumLawReal μ (fun k ↦ a n k j)) (τ n) := by
      simp [qj, weightedSumLaw_map_coord_eq_real]
    have hqj_pos : 0 < qj := hqj_eq ▸ concFunc_pos _ (hτ n)
    -- Verify `(35)` threshold at rank `r₀`
    have hϰn : 0 < ϰ n := hϰ n
    have hδn : 0 < δ n := hδ n
    have hbn : 0 < b n := hb_pos n
    have hthresh_j :
        ((2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2) * ϰ n) / (qj * δ n)) ^
            ((2 : ℝ) / ((r₀ : ℝ) + 1)) / Brate n ≤ (n' j : ℝ) := by
      have hqj_inv : qj⁻¹ ≤ ε₁⁻¹ * (b n) ^ A := by
        have h1 := inv_anti₀ (mul_pos hε₁ (Real.rpow_pos_of_pos hbn (-A))) (hq_lb n j)
        rwa [mul_inv, ← Real.rpow_neg hbn.le, neg_neg] at h1
      have hρ_inv : ϰ n / δ n ≤ ε₄⁻¹ * (b n) ^ B := by
        have h1 := inv_anti₀ (mul_pos hε₄ (Real.rpow_pos_of_pos hbn (-B))) (hρ_lb n)
        rwa [inv_div, mul_inv, ← Real.rpow_neg hbn.le, neg_neg] at h1
      have hB_inv : (Brate n)⁻¹ ≤ ε₃⁻¹ * (b n) ^ D := by
        have h1 := inv_anti₀ (mul_pos hε₃ (Real.rpow_pos_of_pos hbn (-D))) (hB_lb n)
        rwa [mul_inv, ← Real.rpow_neg hbn.le, neg_neg] at h1
      have hfrac_le :
          (2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2) * ϰ n) / (qj * δ n) ≤
            (2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2) * ε₁⁻¹ * ε₄⁻¹) *
              (b n) ^ (A + B) := by
        have hlhs_eq :
            (2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2) * ϰ n) / (qj * δ n) =
              (2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2)) *
                (qj⁻¹ * (ϰ n / δ n)) := by
          field_simp [hqj_pos.ne', hδn.ne']
        rw [hlhs_eq]
        have hprod_inv : qj⁻¹ * (ϰ n / δ n) ≤ (ε₁⁻¹ * ε₄⁻¹) * (b n) ^ (A + B) := by
          calc qj⁻¹ * (ϰ n / δ n)
              ≤ (ε₁⁻¹ * (b n) ^ A) * (ε₄⁻¹ * (b n) ^ B) :=
                mul_le_mul hqj_inv hρ_inv (by positivity) (by positivity)
            _ = (ε₁⁻¹ * ε₄⁻¹) * ((b n) ^ A * (b n) ^ B) := by ring
            _ = (ε₁⁻¹ * ε₄⁻¹) * (b n) ^ (A + B) := by rw [← Real.rpow_add hbn]
        refine (mul_le_mul_of_nonneg_left hprod_inv (by positivity)).trans_eq ?_
        ring
      have hrpow_frac := Real.rpow_le_rpow (z := (2 : ℝ) / ((r₀ : ℝ) + 1))
        (by positivity) hfrac_le (by positivity)
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hbn.le,
        show (A + B) * ((2 : ℝ) / ((r₀ : ℝ) + 1)) = (2 * (A + B)) / ((r₀ : ℝ) + 1) by ring]
        at hrpow_frac
      calc ((2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2) * ϰ n) / (qj * δ n)) ^
              ((2 : ℝ) / ((r₀ : ℝ) + 1)) / Brate n
          = ((2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2) * ϰ n) / (qj * δ n)) ^
              ((2 : ℝ) / ((r₀ : ℝ) + 1)) * (Brate n)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (((2 * c₉ ^ (r₀ + 1) * ((r₀ : ℝ) + 1) ^ ((5 * (r₀ : ℝ)) / 2) * ε₁⁻¹ * ε₄⁻¹) ^
                ((2 : ℝ) / ((r₀ : ℝ) + 1)) * (b n) ^ ((2 * (A + B)) / ((r₀ : ℝ) + 1)))) *
              (ε₃⁻¹ * (b n) ^ D) :=
            mul_le_mul hrpow_frac hB_inv (by positivity) (by positivity)
        _ = K₀ * ((b n) ^ ((2 * (A + B)) / ((r₀ : ℝ) + 1)) * (b n) ^ D) := by
            dsimp only [K₀]; ring
        _ = K₀ * (b n) ^ ((2 * (A + B)) / ((r₀ : ℝ) + 1) + D) := by
            rw [← Real.rpow_add (hb_pos n)]
        _ ≤ K₀ * (b n) ^ (θ - η) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hb1 hexp_lt) hK₀_pos.le
        _ ≤ (ε₂ * (b n) ^ η) * (b n) ^ (θ - η) :=
            mul_le_mul_of_nonneg_right hK₀_le_ε₂ (by positivity)
        _ = ε₂ * ((b n) ^ η * (b n) ^ (θ - η)) := by ring
        _ = ε₂ * (b n) ^ θ := by
            rw [← Real.rpow_add (hb_pos n), show η + (θ - η) = θ by ring]
        _ ≤ (n' j : ℝ) := (hn'_cond j).1
    rw [hqj_eq] at hthresh_j
    obtain ⟨m, K₁, _K₂, _l₁, _P₁, l₂, P₂, _l₃, _P₃,
        hm_pos, _hK₁, _hK₂, hp1, hp2, _hl₁, _hsub₁, _hsize₁, _hgen₁,
        hl₂, hprop₂, hsub₂, hsize₂, hm1_zero, _hp5, _hl₃, _hprop₃, _hsub₃, _hsize₃, _hgen₃⟩ :=
      hcore (fun k ↦ a n k j) r₀ (hϰ n) (hδ n) (le_min_iff.mp hδ_min).1 (hqj_eq ▸ hqj_pos)
        hBrate_pos hn'j_pos (hn'_cond j).2 (fun hm hβ ↦ harak n j hn_pos r₀ hm hβ) hthresh_j
    rw [← hqj_eq] at hp2
    have hcov_P₂ : (n : ℝ) - 2 * (n' j : ℝ) ≤
        ({k : Fin n | a n k j ∈ closedNhbd P₂.image (δ n)}.ncard : ℝ) :=
      hp1.trans (Nat.cast_le.mpr
        (Set.ncard_le_ncard (fun k hk ↦ closedNhbd_mono_set hsub₂ (δ n) hk) (Set.toFinite _)))
    have hsize_max : (P₂.size : ℝ) ≤
        max (C_size * qj⁻¹ * (δ n / ϰ n)⁻¹ * ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ))) 1 := by
      by_cases hm1 : m = 1
      · rw [hm1_zero hm1, Nat.cast_one]
        exact le_max_right _ _
      · have hm_ge2 : 2 ≤ m := by omega
        have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        have hm_sub : (m : ℝ) ≤ 2 * ((m : ℝ) - 1) := by linarith
        have hm_le_term : (m : ℝ) ≤
            4 * c₉ ^ (r₀ + 1) *
              (qj⁻¹ * (δ n / ϰ n)⁻¹ * ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ))) := by
          have hrpow_sqrt : ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ)) =
              (Real.sqrt (Brate n * (n' j : ℝ)))⁻¹ := by
            rw [mul_comm (n' j : ℝ) (Brate n), Real.sqrt_eq_rpow,
              Real.rpow_neg (mul_pos hBrate_pos hn'j_pos_r).le]
          rw [hrpow_sqrt]
          have hfrac_eq : (2 * c₉ ^ (r₀ + 1) * ϰ n) /
              (qj * δ n * Real.sqrt (Brate n * (n' j : ℝ))) =
              2 * c₉ ^ (r₀ + 1) *
                (qj⁻¹ * (δ n / ϰ n)⁻¹ * (Real.sqrt (Brate n * (n' j : ℝ)))⁻¹) := by
            rw [inv_div]
            field_simp [hqj_pos.ne', (hδ n).ne',
              (Real.sqrt_pos.mpr (mul_pos hBrate_pos hn'j_pos_r)).ne']
          linarith [hp2]
        refine (hsize₂.trans ?_).trans (le_max_left _ _)
        calc (c₁₁ * (r₀ : ℝ)) ^ ((15 * (r₀ : ℝ) ^ 2) / 2) * (m : ℝ)
            ≤ (c₁₁ * (r₀ : ℝ)) ^ ((15 * (r₀ : ℝ) ^ 2) / 2) *
                (4 * c₉ ^ (r₀ + 1) *
                  (qj⁻¹ * (δ n / ϰ n)⁻¹ * ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hm_le_term (by positivity)
          _ = C_size * qj⁻¹ * (δ n / ϰ n)⁻¹ * ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ)) := by
              dsimp only [C_size]; ring
    exact ⟨l₂, P₂, hl₂, hprop₂, hcov_P₂, hsize_max⟩
  choose l₂ P₂ hl₂ hprop₂ hcov₂ hsize₂ using hcoord
  let P : SymmGAP (Euc d) (∑ j : Fin d, l₂ j) := SymmGAP.pi P₂
  have hL_le : (∑ j : Fin d, l₂ j) ≤ d * r₀ := by
    calc ∑ j : Fin d, l₂ j ≤ ∑ _j : Fin d, r₀ := Finset.sum_le_sum fun j _ ↦ hl₂ j
      _ = d * r₀ := by simp [Finset.sum_const]
  have hP_prop : P.IsProper := SymmGAP.isProper_pi hprop₂
  have hP_size : (P.size : ℝ) ≤ ∏ j : Fin d,
      max (C_size *
        (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))⁻¹ *
        (δ n / ϰ n)⁻¹ * ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ))) 1 := by
    rw [SymmGAP.size_pi, Nat.cast_prod]
    have hprod : ∀ s : Finset (Fin d), ∏ j ∈ s, ((P₂ j).size : ℝ) ≤
        ∏ j ∈ s, max (C_size *
          (concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n))⁻¹ *
          (δ n / ϰ n)⁻¹ * ((n' j : ℝ) * Brate n) ^ (-(1 / 2 : ℝ))) 1 := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hjs ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (hsize₂ j) ih
          (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
          ((Nat.cast_nonneg _).trans (hsize₂ j))
    exact hprod Finset.univ
  have hP_cov : (n : ℝ) - 2 * ∑ j : Fin d, (n' j : ℝ) ≤
      ({k : Fin n | a n k ∈ closedNhbdInf P.image (δ n)}.ncard : ℝ) := by
    have himg_eq : P.image = {y : Euc d | ∀ j : Fin d, y j ∈ (P₂ j).image} := by
      ext y; exact SymmGAP.image_pi P₂ y
    have hnhbd_eq : {k : Fin n | a n k ∈ closedNhbdInf P.image (δ n)} =
        {k : Fin n | ∀ j : Fin d, a n k j ∈ closedNhbd (P₂ j).image (δ n)} := by
      ext k
      change a n k ∈ closedNhbdInf P.image (δ n) ↔
        ∀ j : Fin d, a n k j ∈ closedNhbd (P₂ j).image (δ n)
      rw [himg_eq]
      exact closedNhbdInf_pi (fun j ↦ (P₂ j).image) (δ n) (a n k)
    rw [hnhbd_eq]
    have hunion := ncard_good_coord_union
      (fun (j : Fin d) (k : Fin n) ↦ a n k j ∈ closedNhbd (P₂ j).image (δ n))
    have hbad_le : ∀ j : Fin d,
        ({k : Fin n | a n k j ∉ closedNhbd (P₂ j).image (δ n)}.ncard : ℝ) ≤
          2 * (n' j : ℝ) := fun j ↦ by
      classical
      let p : Fin n → Prop := fun k ↦ a n k j ∈ closedNhbd (P₂ j).image (δ n)
      have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter fun k ↦ ¬ p k) :=
        Finset.disjoint_left.mpr fun k h1 h2 ↦
          (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hpart : {k : Fin n | p k}.ncard + {k : Fin n | ¬ p k}.ncard = n := by
        rw [ncard_fin_filter_eq, ncard_fin_filter_eq, ← Finset.card_union_of_disjoint hdisj]
        have hu : Finset.univ.filter p ∪ Finset.univ.filter (fun k ↦ ¬ p k) = Finset.univ := by
          ext k; simp [em (p k)]
        rw [hu, Finset.card_univ, Fintype.card_fin]
      have hpart_r : ({k : Fin n | p k}.ncard : ℝ) + ({k : Fin n | ¬ p k}.ncard : ℝ) = (n : ℝ) := by
        exact_mod_cast hpart
      linarith [hcov₂ j]
    have hunion_r : (n : ℝ) ≤
        ({k : Fin n | ∀ j : Fin d, a n k j ∈ closedNhbd (P₂ j).image (δ n)}.ncard : ℝ) +
          ∑ j : Fin d,
            ({k : Fin n | a n k j ∉ closedNhbd (P₂ j).image (δ n)}.ncard : ℝ) := by
      exact_mod_cast hunion
    have hsum_bad : ∑ j : Fin d,
        ({k : Fin n | a n k j ∉ closedNhbd (P₂ j).image (δ n)}.ncard : ℝ) ≤
        2 * ∑ j : Fin d, (n' j : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hbad_le j
    linarith
  exact ⟨∑ j : Fin d, l₂ j, P, hL_le, hP_prop, hP_cov, hP_size⟩

/-- **Theorem 11** (`main.tex:921-950`):
polynomial-regime multivariate proper symmetric GAP inverse theorem in the $\ell^\infty$ norm via
$p(\tau_n / \varkappa_n) \ge \varepsilon_3 b_n^{-D}$ under $D < \theta$. -/
theorem theorem11_asymptotic_proper_gap_tail {d : ℕ} {θ A B D ε₁ ε₂ ε₃ ε₄ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hDθ : D < θ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (hε₄ : 0 < ε₄) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
        {b ϰ δ τ : ℕ → ℝ}, (∀ n, 0 < b n) → (∀ n, 0 < ϰ n) → (∀ n, 0 < δ n) → (∀ n, 0 < τ n) →
        (∀ n, ε₃ * (b n) ^ (-D) ≤ symmTailProb (symmLaw μ) (τ n / ϰ n)) →
        (∀ n, ε₄ * (b n) ^ (-B) ≤ δ n / ϰ n) →
        (∀ n, δ n / ϰ n ≤ 1) → (∀ n, δ n ≤ τ n) →
        Tendsto b atTop atTop →
        ∀ (a : ∀ n : ℕ, Fin n → Euc d),
        (∀ n (j : Fin d),
          ε₁ * (b n) ^ (-A) ≤
            concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (n' : Fin d → ℕ),
          (∀ j : Fin d, ε₂ * (b n) ^ θ ≤ (n' j : ℝ) ∧ n' j ≤ n) →
          let q : Fin d → ℝ := fun j ↦
            concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)
          ∃ (L : ℕ) (P : SymmGAP (Euc d) L),
            L ≤ R ∧ P.IsProper ∧
            (n : ℝ) - 2 * ∑ j : Fin d, (n' j : ℝ) ≤
              ({k : Fin n | a n k ∈ closedNhbdInf P.image (δ n)}.ncard : ℝ) ∧
            (P.size : ℝ) ≤ ∏ j : Fin d,
              max (C * (q j)⁻¹ * (δ n / ϰ n)⁻¹ *
                ((n' j : ℝ) * symmTailProb (symmLaw μ) (τ n / ϰ n)) ^ (-(1 / 2 : ℝ))) 1 := by
  obtain ⟨c₃, hc₃, hth2⟩ := theorem2_weightedSum_cgap_tail
  obtain ⟨R, C, hC, hasymp⟩ :=
    asymptotic_proper_gap_of_base hc₃ (d := d) hA hB hD hDθ hε₁ hε₂ hε₃ hε₄
  refine ⟨R, C, hC, ?_⟩
  intro μ _ b ϰ δ τ hb hϰ hδ hτ hp_lb hρ_lb hρ_ub hδτ hb_lim a hq_lb
  exact hasymp hb hϰ hδ hτ hp_lb hρ_lb hρ_ub hδτ hb_lim μ a
    (fun n j hn r {m} hm hβ ↦ hth2 hn μ (fun k ↦ a n k j) (hϰ n) (hδ n) (hτ n) r hm
      ((mul_pos hε₃ (Real.rpow_pos_of_pos (hb n) (-D))).trans_le (hp_lb n)) hβ) hq_lb

/-- **Theorem 12** (`main.tex:963-965`):
the statement of Theorem 11 holds with $p(\tau_n / \varkappa_n)$ replaced by
$\lambda_1(\tau_n / \varkappa_n)$ whenever $\lambda_1(\tau_n / \varkappa_n) \ge \lambda_0 > 0$. -/
theorem theorem12_asymptotic_proper_gap_lambda {d : ℕ} {lam₀ θ A B ε₁ ε₂ ε₄ : ℝ}
    (hlam₀ : 0 < lam₀) (hθ : 0 < θ) (hA : 0 < A) (hB : 0 ≤ B)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₄ : 0 < ε₄) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ]
        {b ϰ δ τ : ℕ → ℝ}, (∀ n, 0 < b n) → (∀ n, 0 < ϰ n) → (∀ n, 0 < δ n) → (∀ n, 0 < τ n) →
        (∀ n, lam₀ ≤ symmLambda 1 (symmLaw μ) (τ n / ϰ n)) →
        (∀ n, ε₄ * (b n) ^ (-B) ≤ δ n / ϰ n) →
        (∀ n, δ n / ϰ n ≤ 1) → (∀ n, δ n ≤ τ n) →
        Tendsto b atTop atTop →
        ∀ (a : ∀ n : ℕ, Fin n → Euc d),
        (∀ n (j : Fin d),
          ε₁ * (b n) ^ (-A) ≤
            concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (n' : Fin d → ℕ),
          (∀ j : Fin d, ε₂ * (b n) ^ θ ≤ (n' j : ℝ) ∧ n' j ≤ n) →
          let q : Fin d → ℝ := fun j ↦
            concFunc ((weightedSumLaw μ (a n)).map (fun x : Euc d ↦ x j)) (τ n)
          ∃ (L : ℕ) (P : SymmGAP (Euc d) L),
            L ≤ R ∧ P.IsProper ∧
            (n : ℝ) - 2 * ∑ j : Fin d, (n' j : ℝ) ≤
              ({k : Fin n | a n k ∈ closedNhbdInf P.image (δ n)}.ncard : ℝ) ∧
            (P.size : ℝ) ≤ ∏ j : Fin d,
              max (C * (q j)⁻¹ * (δ n / ϰ n)⁻¹ *
                ((n' j : ℝ) * symmLambda 1 (symmLaw μ) (τ n / ϰ n)) ^ (-(1 / 2 : ℝ))) 1 := by
  obtain ⟨c₄, hc₄, hth3⟩ := theorem3_weightedSum_cgap_lambda hlam₀
  obtain ⟨R, C, hC, hasymp⟩ :=
    asymptotic_proper_gap_of_base hc₄ (d := d) (D := 0) hA hB le_rfl hθ hε₁ hε₂ hlam₀ hε₄
  refine ⟨R, C, hC, ?_⟩
  intro μ _ b ϰ δ τ hb hϰ hδ hτ hlam_lb hρ_lb hρ_ub hδτ hb_lim a hq_lb
  have hlam_D0 : ∀ n, lam₀ * (b n) ^ (-(0 : ℝ)) ≤ symmLambda 1 (symmLaw μ) (τ n / ϰ n) :=
    fun n ↦ by simpa using hlam_lb n
  refine hasymp hb hϰ hδ hτ hlam_D0 hρ_lb hρ_ub hδτ hb_lim μ a (fun n j hn r {m} hm hβ ↦ ?_) hq_lb
  set lam : ℝ := symmLambda 1 (symmLaw μ) (τ n / ϰ n)
  have hlam_pos : 0 < lam := hlam₀.trans_le (hlam_lb n)
  have hlam_le1 : lam ≤ 1 := symmLambda_le_one 1 (symmLaw μ) (τ n / ϰ n)
  exact (hth3 hn μ (fun k ↦ a n k j) (hϰ n) (hδ n) (hτ n) r hm (hlam_lb n) hβ).trans
    (lambda_arak_step hc₄ hn hm (fun k ↦ a n k j) hlam_pos hlam_le1 hβ)

end Papers.arxiv_2304_02268
