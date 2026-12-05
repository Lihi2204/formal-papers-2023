module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, Robert
   Troeger, "Zeros Transfer For Recursively defined Polynomials", arXiv:2304.02694,
   https://arxiv.org/abs/2304.02694v1, DOI: https://doi.org/10.1007/s40993-023-00480-8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02694.ExamplesAndLehmer

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal Real Zero Ratios for D'Arcais Polynomials and Parity-Halved Zero-Transfer Bounds

Unconditional extremal real zero transfer theorems from Sections 1.2 and 3.1 of B. Heim,
M. Neuhauser, and R. Tröger, *Zeros Transfer For Recursively defined Polynomials*
(`arXiv:2304.02694v1`, `HNT_2023_Transfer_04042023.tex`):

1. **Section 1.2 (lines 499–510)**: Definitions of the smallest real zeros $\alpha_k$ of
   $Q_k^\sigma(z)$ and $\tilde{\alpha}_k$ of $P_k^\sigma(z)$ together with the prefix maxima
   $\kappa_n := \max_{1 \le k \le n} |\alpha_k|$ and
   $\tilde{\kappa}_n := \max_{1 \le k \le n} |\tilde{\alpha}_k|$, positivity of
   $(-1)^m Q_m^\sigma(x)$ on $(-\infty, -\kappa_n)$, equality
   $\tilde{\kappa}_2 / (\kappa_2 (2 - 1)) = 1$ at $n = 2$, and the unconditional strict inequality
   $$\frac{\tilde{\kappa}_n}{\kappa_n (n - 1)} < 1 \quad (n \ge 3).$$
2. **Section 3.1 (lines 924–932)**: For $g = \mathrm{parityHalvedArith}\,\mathbb{R}$, proof that
   $0 < (-1)^m Q_m^g(x)$ for all $x < -1$ and $m \ge 1$, that $-1$ is the smallest real zero of
   $\{Q_m^g\}_{1 \le m \le n}$ ($n \ge 2$), and via Theorem 1.4 that every real zero $z$ of
   $P_n^g(z)$ satisfies $-(n - 1) \le z$ ($n \ge 1$); plus definitions of the largest nontrivial
   real zeros $\beta_n$ of $\{Q_m^g\}_{1 \le m \le n}$ and $\tilde{\beta}_n$ of
   $\{P_m^{g,h}\}_{1 \le m \le n}$ ($n \ge 2$) and the Theorem 1.5 bound
   $\tilde{\beta}_n \le \beta_n$ (generally and specialized to `parityHalvedArith ℝ`).

## Main declarations
- Section 1.2 D'Arcais minimal-zero ratio: `dArcaisVolterraSmallestZero`, `dArcaisSmallestZero`,
  `dArcaisVolterraKappa`, `dArcaisKappa`, `dArcaisVolterraKappa_pos`,
  `alternating_eval_volterraPoly_sigma_pos_of_lt_neg_kappa`, `dArcaisKappa_two_eq`,
  `dArcaisKappa_div_mul_sub_one_lt_one`, `dArcaisKappa_div_mul_sub_one_le_one`.
- Section 3.1 parity-halved bounds & largest nontrivial real zeros:
  `alternating_eval_volterraPoly_parityHalvedArith_pos_of_lt_neg_one`,
  `smallest_real_zero_volterraPoly_parityHalvedArith`,
  `neg_sub_one_le_of_eval_hereditaryPoly_parityHalvedArith_eq_zero`,
  `largestNontrivialVolterraZero`, `largestNontrivialRecPolyZero`,
  `largestNontrivialHereditaryZero`, `largestNontrivialRecPolyZero_le_volterra`,
  `largestNontrivialHereditaryZero_le_volterra`,
  `largestNontrivialHereditaryZero_parityHalvedArith_le`.
-/

public section

namespace Papers.arxiv_2304_02694

open Polynomial
open scoped Nat Polynomial PowerSeries

/-! ### Real polynomial sign persistence via Cauchy bound and IVT -/

/-- Explicit Cauchy-type growth bound: for any real polynomial `p` with `0 < p.leadingCoeff` and
any threshold `B : ℝ`, there exists `x < B` with `0 < (-1) ^ p.natDegree * p.eval x`. -/
private lemma exists_lt_and_alternating_eval_pos_of_leadingCoeff_pos {p : ℝ[X]}
    (hp : 0 < p.leadingCoeff) (B : ℝ) :
    ∃ x < B, 0 < (-1 : ℝ) ^ p.natDegree * p.eval x := by
  by_cases hd : p.natDegree = 0
  · refine ⟨B - 1, by linarith, ?_⟩
    have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hd
    have hp0 : 0 < p.coeff 0 := by rwa [leadingCoeff, hd] at hp
    rw [hd, hC]
    simpa using hp0
  · set d := p.natDegree
    let S : ℝ := ∑ i ∈ Finset.range d, |p.coeff i|
    let u : ℝ := max 1 (max (-B + 1) (S / p.leadingCoeff + 1))
    have hu1 : 1 ≤ u := le_max_left _ _
    have huB : -B + 1 ≤ u := (le_max_left _ _).trans (le_max_right _ _)
    have huS : S / p.leadingCoeff + 1 ≤ u := (le_max_right _ _).trans (le_max_right _ _)
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
    refine ⟨-u, by linarith, ?_⟩
    rw [eval_eq_sum_range, Finset.sum_range_succ, mul_add]
    have hlead : (-1 : ℝ) ^ d * (p.coeff d * (-u) ^ d) = p.leadingCoeff * u ^ d := by
      have hneg : (-u) ^ d = (-1 : ℝ) ^ d * u ^ d := by rw [neg_eq_neg_one_mul, mul_pow]
      have h1 : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ d * (p.coeff d * (-u) ^ d)
          = p.coeff d * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) * u ^ d := by rw [hneg]; ring
        _ = p.leadingCoeff * u ^ d := by rw [h1, mul_one, leadingCoeff]
    have htail : |(-1 : ℝ) ^ d * ∑ i ∈ Finset.range d, p.coeff i * (-u) ^ i| ≤
        S * u ^ (d - 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hpow_le : ∀ i ∈ Finset.range d, |p.coeff i * (-u) ^ i| ≤ |p.coeff i| * u ^ (d - 1) := by
        intro i hi
        have hi_le : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
        rw [abs_mul, abs_pow, abs_neg, abs_of_pos hu_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 hi_le) (abs_nonneg _)
      exact (Finset.sum_le_sum hpow_le).trans_eq (Finset.sum_mul _ _ _).symm
    have htail_ge := neg_le_of_abs_le htail
    have hpow_split : u ^ d = u * u ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)]
      rw [pow_succ']
    have hmain : S < p.leadingCoeff * u := by
      have hmul := (div_lt_iff₀ hp).mp (by linarith : S / p.leadingCoeff < u)
      linarith
    have hdiff : 0 < p.leadingCoeff * u ^ d - S * u ^ (d - 1) := by
      rw [hpow_split, show p.leadingCoeff * (u * u ^ (d - 1)) - S * u ^ (d - 1) =
        (p.leadingCoeff * u - S) * u ^ (d - 1) by ring]
      exact mul_pos (by linarith) (pow_pos hu_pos _)
    linarith

/-- Any real polynomial `p` with `0 < p.leadingCoeff` satisfies `0 < (-1) ^ p.natDegree * p.eval x`
for every `x` strictly below all real roots of `p`. -/
private lemma alternating_eval_pos_of_lt_roots {p : ℝ[X]} (hp : 0 < p.leadingCoeff) {x : ℝ}
    (hx : ∀ r : ℝ, p.eval r = 0 → x < r) :
    0 < (-1 : ℝ) ^ p.natDegree * p.eval x := by
  obtain ⟨x₀, hx₀_lt, hx₀_pos⟩ := exists_lt_and_alternating_eval_pos_of_leadingCoeff_pos hp x
  let f : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ p.natDegree * p.eval t
  have hf_cont : Continuous f := continuous_const.mul p.continuous
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hneg | hzero
  · obtain ⟨c, hc_Icc, hfc⟩ :=
      intermediate_value_Icc' hx₀_lt.le hf_cont.continuousOn ⟨hneg.le, hx₀_pos.le⟩
    have hpc : p.eval c = 0 :=
      (mul_eq_zero.mp hfc).resolve_left (pow_ne_zero _ (by norm_num))
    exact not_lt_of_ge hc_Icc.2 (hx c hpc)
  · have hpx : p.eval x = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (by norm_num))
    exact lt_irrefl x (hx x hpx)

/-- If `p : ℝ[X]` satisfies `0 < p.eval 0` and `x < 0` lies strictly above all real roots of `p` in
`(-∞, 0]`, then `0 < p.eval x`. -/
private lemma eval_pos_of_gt_neg_roots_of_eval_zero_pos {p : ℝ[X]} (hp0 : 0 < p.eval 0) {x : ℝ}
    (hx_neg : x < 0) (hx : ∀ r : ℝ, p.eval r = 0 → r ≤ 0 → r < x) :
    0 < p.eval x := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hneg | hzero
  · obtain ⟨c, hc_Icc, hpc⟩ :=
      intermediate_value_Icc hx_neg.le p.continuous.continuousOn ⟨hneg.le, hp0.le⟩
    exact not_lt_of_ge hc_Icc.1 (hx c hpc hc_Icc.2)
  · exact lt_irrefl x (hx x hzero hx_neg.le)

/-! ### Section 1.2: Unconditional D'Arcais minimal-zero ratio (`n ≥ 3`) -/

/-- For normalized `g` and `1 ≤ k`, `0` belongs to `(volterraPoly g k).roots.toFinset`. -/
theorem zero_mem_roots_volterraPoly {g : ℕ → ℝ} (hg : IsNormalizedArith g) {k : ℕ}
    (hk : 1 ≤ k) :
    (0 : ℝ) ∈ (volterraPoly g k).roots.toFinset := by
  rw [Multiset.mem_toFinset, mem_roots (volterraPoly_ne_zero hg k), IsRoot.def,
    eval_zero_volterraPoly_of_pos g hk]

/-- For `1 ≤ k`, `0` belongs to `(dArcaisPoly ℝ k).roots.toFinset`. -/
theorem zero_mem_roots_dArcaisPoly {k : ℕ} (hk : 1 ≤ k) :
    (0 : ℝ) ∈ (dArcaisPoly ℝ k).roots.toFinset := by
  rw [Multiset.mem_toFinset, mem_roots (dArcaisPoly_ne_zero ℝ k), IsRoot.def,
    eval_zero_dArcaisPoly_of_pos hk]

/-- The smallest real zero $\alpha_k$ of $Q_k^\sigma(z)$ (`volterraPoly` for $g = \sigma_1$) for
$k \ge 1$ (`0` at $k = 0$), well-defined since $Q_k^\sigma(0) = 0$ and $Q_k^\sigma \ne 0$. -/
noncomputable def dArcaisVolterraSmallestZero (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then
    ((volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℝ)) k).roots.toFinset).min'
      ⟨0, zero_mem_roots_volterraPoly isNormalizedArith_sigma_one hk⟩
  else 0

theorem dArcaisVolterraSmallestZero_def (k : ℕ) :
    dArcaisVolterraSmallestZero k =
      if hk : 1 ≤ k then
        ((volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℝ)) k).roots.toFinset).min'
          ⟨0, zero_mem_roots_volterraPoly isNormalizedArith_sigma_one hk⟩
      else 0 := by rfl

/-- The smallest real zero $\tilde{\alpha}_k$ of the D'Arcais polynomial $P_k^\sigma(z)$ for
$k \ge 1$ (`0` at $k = 0$), well-defined since $P_k^\sigma(0) = 0$ and $P_k^\sigma \ne 0$. -/
noncomputable def dArcaisSmallestZero (k : ℕ) : ℝ :=
  if hk : 1 ≤ k then
    ((dArcaisPoly ℝ k).roots.toFinset).min' ⟨0, zero_mem_roots_dArcaisPoly hk⟩
  else 0

theorem dArcaisSmallestZero_def (k : ℕ) :
    dArcaisSmallestZero k =
      if hk : 1 ≤ k then
        ((dArcaisPoly ℝ k).roots.toFinset).min' ⟨0, zero_mem_roots_dArcaisPoly hk⟩
      else 0 := by rfl

/-- Prefix maximum $\kappa_n := \max \{|\alpha_1|, \dots, |\alpha_n|\}$ of the absolute smallest
real zeros of $Q_1^\sigma, \dots, Q_n^\sigma$ (Section 1.2, lines 504–505). -/
noncomputable def dArcaisVolterraKappa (n : ℕ) : ℝ :=
  maxPrefix (fun k ↦ |dArcaisVolterraSmallestZero k|) n

theorem dArcaisVolterraKappa_def (n : ℕ) :
    dArcaisVolterraKappa n = maxPrefix (fun k ↦ |dArcaisVolterraSmallestZero k|) n := by rfl

/-- Prefix maximum $\tilde{\kappa}_n := \max \{|\tilde{\alpha}_1|, \dots, |\tilde{\alpha}_n|\}$ of
the absolute smallest real zeros of $P_1^\sigma, \dots, P_n^\sigma$ (Section 1.2, lines 505–507). -/
noncomputable def dArcaisKappa (n : ℕ) : ℝ :=
  maxPrefix (fun k ↦ |dArcaisSmallestZero k|) n

theorem dArcaisKappa_def (n : ℕ) :
    dArcaisKappa n = maxPrefix (fun k ↦ |dArcaisSmallestZero k|) n := by rfl

/-- For `1 ≤ k`, `dArcaisVolterraSmallestZero k` is a non-positive real root of `Q_k^{\sigma_1}`
and is `≤ z` for every real root `z` of `Q_k^{\sigma_1}`. -/
theorem isRoot_and_le_of_dArcaisVolterraSmallestZero {k : ℕ} (hk : 1 ≤ k) :
    (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℝ)) k).eval
        (dArcaisVolterraSmallestZero k) = 0 ∧
      dArcaisVolterraSmallestZero k ≤ 0 ∧
      ∀ z : ℝ,
        (volterraPoly (fun m ↦ (ArithmeticFunction.sigma 1 m : ℝ)) k).eval z = 0 →
          dArcaisVolterraSmallestZero k ≤ z := by
  let g : ℕ → ℝ := fun m ↦ (ArithmeticFunction.sigma 1 m : ℝ)
  have hmem : dArcaisVolterraSmallestZero k ∈ (volterraPoly g k).roots.toFinset := by
    rw [dArcaisVolterraSmallestZero_def, dite_eq_left hk]
    exact Finset.min'_mem _ _
  have heval : (volterraPoly g k).eval (dArcaisVolterraSmallestZero k) = 0 := by
    rwa [Multiset.mem_toFinset, mem_roots (volterraPoly_ne_zero isNormalizedArith_sigma_one k),
      IsRoot.def] at hmem
  have hmin : ∀ z : ℝ, (volterraPoly g k).eval z = 0 → dArcaisVolterraSmallestZero k ≤ z := by
    intro z hz
    rw [dArcaisVolterraSmallestZero_def, dite_eq_left hk]
    refine Finset.min'_le _ z ?_
    rwa [Multiset.mem_toFinset, mem_roots (volterraPoly_ne_zero isNormalizedArith_sigma_one k),
      IsRoot.def]
  exact ⟨heval, hmin 0 (eval_zero_volterraPoly_of_pos g hk), hmin⟩

/-- For `1 ≤ k`, `dArcaisSmallestZero k` is a non-positive real root of `dArcaisPoly ℝ k` and is
`≤ z` for every real root `z` of `dArcaisPoly ℝ k`. -/
theorem isRoot_and_le_of_dArcaisSmallestZero {k : ℕ} (hk : 1 ≤ k) :
    (dArcaisPoly ℝ k).eval (dArcaisSmallestZero k) = 0 ∧
      dArcaisSmallestZero k ≤ 0 ∧
      ∀ z : ℝ, (dArcaisPoly ℝ k).eval z = 0 → dArcaisSmallestZero k ≤ z := by
  have hmem : dArcaisSmallestZero k ∈ (dArcaisPoly ℝ k).roots.toFinset := by
    rw [dArcaisSmallestZero_def, dite_eq_left hk]
    exact Finset.min'_mem _ _
  have heval : (dArcaisPoly ℝ k).eval (dArcaisSmallestZero k) = 0 := by
    rwa [Multiset.mem_toFinset, mem_roots (dArcaisPoly_ne_zero ℝ k), IsRoot.def] at hmem
  have hmin : ∀ z : ℝ, (dArcaisPoly ℝ k).eval z = 0 → dArcaisSmallestZero k ≤ z := by
    intro z hz
    rw [dArcaisSmallestZero_def, dite_eq_left hk]
    refine Finset.min'_le _ z ?_
    rwa [Multiset.mem_toFinset, mem_roots (dArcaisPoly_ne_zero ℝ k), IsRoot.def]
  exact ⟨heval, hmin 0 (eval_zero_dArcaisPoly_of_pos hk), hmin⟩

@[simp] theorem dArcaisVolterraSmallestZero_one : dArcaisVolterraSmallestZero 1 = 0 := by
  obtain ⟨hev, _, _⟩ := isRoot_and_le_of_dArcaisVolterraSmallestZero (le_rfl : 1 ≤ 1)
  rwa [volterraPoly_one_of_isNormalizedArith isNormalizedArith_sigma_one, eval_X] at hev

@[simp] theorem dArcaisSmallestZero_one : dArcaisSmallestZero 1 = 0 := by
  obtain ⟨hev, _, _⟩ := isRoot_and_le_of_dArcaisSmallestZero (le_rfl : 1 ≤ 1)
  rwa [dArcaisPoly_one, eval_X] at hev

@[simp] theorem dArcaisVolterraSmallestZero_two : dArcaisVolterraSmallestZero 2 = -3 := by
  obtain ⟨hev, _, hmin⟩ := isRoot_and_le_of_dArcaisVolterraSmallestZero (by decide : 1 ≤ 2)
  have hs2 : ArithmeticFunction.sigma 1 2 = 3 := by decide
  rw [volterraPoly_two_of_isNormalizedArith isNormalizedArith_sigma_one, hs2] at hev
  simp only [Nat.cast_ofNat, eval_mul, eval_add, eval_X, eval_C] at hev
  have hle : dArcaisVolterraSmallestZero 2 ≤ -3 := by
    refine hmin (-3) ?_
    rw [volterraPoly_two_of_isNormalizedArith isNormalizedArith_sigma_one, hs2]
    simp
  rcases mul_eq_zero.mp hev with h0 | h3 <;> linarith

@[simp] theorem dArcaisSmallestZero_two : dArcaisSmallestZero 2 = -3 := by
  obtain ⟨hev, _, hmin⟩ := isRoot_and_le_of_dArcaisSmallestZero (by decide : 1 ≤ 2)
  rw [dArcaisPoly_two, show C (1 / 2 : ℝ) = C (2⁻¹ : ℝ) by norm_num] at hev
  simp only [eval_mul, eval_add, eval_C, eval_X] at hev
  have hle : dArcaisSmallestZero 2 ≤ -3 := by
    refine hmin (-3) ?_
    rw [dArcaisPoly_two]; simp
  rcases mul_eq_zero.mp hev with hleft | hright
  · have h0 := (mul_eq_zero.mp hleft).resolve_left (by norm_num)
    linarith
  · linarith

/-- For every `n ≥ 2`, `3 ≤ dArcaisVolterraKappa n`, and in particular
`0 < dArcaisVolterraKappa n`. -/
theorem dArcaisVolterraKappa_pos {n : ℕ} (hn : 2 ≤ n) : 0 < dArcaisVolterraKappa n := by
  have h3 : (3 : ℝ) ≤ dArcaisVolterraKappa n := by
    rw [dArcaisVolterraKappa_def]
    have hle := le_maxPrefix (fun k ↦ |dArcaisVolterraSmallestZero k|) (by decide : 1 ≤ 2) hn
    simpa [dArcaisVolterraSmallestZero_two] using hle
  linarith

/-- Sign persistence for $Q_m^\sigma$: for every $n \ge 1$, every $x < -\kappa_n$, and every
$1 \le m \le n$, $0 < (-1)^m Q_m^\sigma(x)$. -/
theorem alternating_eval_volterraPoly_sigma_pos_of_lt_neg_kappa {n : ℕ} {x : ℝ}
    (hx : x < -dArcaisVolterraKappa n) {m : ℕ} (hm : m ∈ Finset.Icc 1 n) :
    0 < (-1 : ℝ) ^ m * (volterraPoly (fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ)) m).eval x := by
  let g : ℕ → ℝ := fun k ↦ (ArithmeticFunction.sigma 1 k : ℝ)
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  have hdeg : (volterraPoly g m).natDegree = m :=
    natDegree_volterraPoly isNormalizedArith_sigma_one m
  have hlc : 0 < (volterraPoly g m).leadingCoeff := by
    rw [leadingCoeff_volterraPoly isNormalizedArith_sigma_one m]; exact zero_lt_one
  have hpos : 0 < (-1 : ℝ) ^ (volterraPoly g m).natDegree * (volterraPoly g m).eval x := by
    refine alternating_eval_pos_of_lt_roots hlc fun r hr ↦ ?_
    obtain ⟨_, hα_nonpos, hα_min⟩ := isRoot_and_le_of_dArcaisVolterraSmallestZero hm1
    have hα_le_κ : |dArcaisVolterraSmallestZero m| ≤ dArcaisVolterraKappa n := by
      rw [dArcaisVolterraKappa_def]
      exact le_maxPrefix (fun k ↦ |dArcaisVolterraSmallestZero k|) hm1 hmn
    rw [abs_of_nonpos hα_nonpos] at hα_le_κ
    exact (by linarith : x < dArcaisVolterraSmallestZero m).trans_le (hα_min r hr)
  rwa [hdeg] at hpos

/-- At degree `n = 2`, $\kappa_2 = \tilde{\kappa}_2 = 3$ and
$\tilde{\kappa}_2 / (\kappa_2 (2 - 1)) = 1$ (confirming Table 3 at $n = 2$). -/
theorem dArcaisKappa_two_eq :
    dArcaisVolterraKappa 2 = 3 ∧
      dArcaisKappa 2 = 3 ∧
      dArcaisKappa 2 / (dArcaisVolterraKappa 2 * ((2 - 1 : ℕ) : ℝ)) = 1 := by
  have hnonnegV : IsNonnegArith (fun k ↦ |dArcaisVolterraSmallestZero k|) :=
    isNonnegArith_iff.mpr fun _ _ ↦ abs_nonneg _
  have hnonnegP : IsNonnegArith (fun k ↦ |dArcaisSmallestZero k|) :=
    isNonnegArith_iff.mpr fun _ _ ↦ abs_nonneg _
  have hκ : dArcaisVolterraKappa 2 = 3 := by
    rw [dArcaisVolterraKappa_def, maxPrefix_eq_max hnonnegV (by decide : 1 ≤ 2),
      show 2 - 1 = 1 from rfl, maxPrefix_one, dArcaisVolterraSmallestZero_two,
      dArcaisVolterraSmallestZero_one]
    norm_num
  have hκt : dArcaisKappa 2 = 3 := by
    rw [dArcaisKappa_def, maxPrefix_eq_max hnonnegP (by decide : 1 ≤ 2),
      show 2 - 1 = 1 from rfl, maxPrefix_one, dArcaisSmallestZero_two, dArcaisSmallestZero_one]
    norm_num
  refine ⟨hκ, hκt, ?_⟩
  rw [hκ, hκt]; norm_num

/-- **Unconditional D'Arcais minimal-zero ratio bound** (Section 1.2, lines 504–510): for every
$n \ge 3$,
$$\frac{\tilde{\kappa}_n}{\kappa_n (n - 1)} < 1.$$ -/
theorem dArcaisKappa_div_mul_sub_one_lt_one {n : ℕ} (hn : 3 ≤ n) :
    dArcaisKappa n / (dArcaisVolterraKappa n * ((n - 1 : ℕ) : ℝ)) < 1 := by
  have hκ_pos : 0 < dArcaisVolterraKappa n := dArcaisVolterraKappa_pos (by omega)
  have hdenom_pos : 0 < dArcaisVolterraKappa n * ((n - 1 : ℕ) : ℝ) :=
    mul_pos hκ_pos (Nat.cast_pos.mpr (by omega))
  rw [div_lt_one hdenom_pos, dArcaisKappa_def]
  obtain ⟨k, hk_mem, hk_eq⟩ :=
    exists_mem_Icc_eq_maxPrefix (fun k ↦ |dArcaisSmallestZero k|) (by omega : 1 ≤ n)
  rw [← hk_eq]
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk_mem
  obtain ⟨hroot, _, _⟩ := isRoot_and_le_of_dArcaisSmallestZero hk1
  exact (dArcaisPoly_abs_root_lt_mul_sub_one hn hκ_pos
    (fun _ hx _ hm ↦ alternating_eval_volterraPoly_sigma_pos_of_lt_neg_kappa hx hm)
    hk_mem hroot).1

/-- Every real zero `z` of `dArcaisPoly ℝ m` (`1 ≤ m ≤ n`, `3 ≤ n`) satisfies
`|z| < dArcaisVolterraKappa n * (n - 1)` unconditionally. -/
theorem dArcaisPoly_abs_root_lt_kappa_mul_sub_one {n : ℕ} (hn : 3 ≤ n) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) {z : ℝ} (hz : (dArcaisPoly ℝ m).eval z = 0) :
    |z| < dArcaisVolterraKappa n * ((n - 1 : ℕ) : ℝ) ∧
      |z| / (dArcaisVolterraKappa n * ((n - 1 : ℕ) : ℝ)) < 1 :=
  dArcaisPoly_abs_root_lt_mul_sub_one hn (dArcaisVolterraKappa_pos (by omega))
    (fun _ hx _ hm' ↦ alternating_eval_volterraPoly_sigma_pos_of_lt_neg_kappa hx hm') hm hz

/-- Non-strict D'Arcais minimal-zero ratio bound valid for all $n \ge 2$:
$\tilde{\kappa}_n / (\kappa_n (n - 1)) \le 1$. -/
theorem dArcaisKappa_div_mul_sub_one_le_one {n : ℕ} (hn : 2 ≤ n) :
    dArcaisKappa n / (dArcaisVolterraKappa n * ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · exact dArcaisKappa_two_eq.2.2.le
  · exact (dArcaisKappa_div_mul_sub_one_lt_one (by omega)).le

/-! ### Section 3.1: Parity-halved smallest real zero and left zero-transfer bound -/

/-- Auxiliary integer sequence $(b_n)_{n \ge 0}$ with generating series
$B(X) = (X - X^2 + X^3) / (1 - X - X^2 - X^3 + X^4)$:
$b_0 = 0, b_1 = 1, b_2 = 0, b_3 = 2, b_4 = 3$, and
$b_{n+4} = b_{n+3} + b_{n+2} + b_{n+1} - b_n$. -/
private def parityShiftSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 2
  | n + 4 => parityShiftSeq (n + 3) + parityShiftSeq (n + 2) + parityShiftSeq (n + 1) -
      parityShiftSeq n

private lemma parityShiftSeq_mono_and_pos :
    ∀ n : ℕ, parityShiftSeq (n + 2) ≤ parityShiftSeq (n + 3) ∧ 1 ≤ parityShiftSeq (n + 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | m + 3 =>
      obtain ⟨hle_prev, hpos_prev⟩ := ih m (by omega)
      obtain ⟨hle_mid, hpos_mid⟩ := ih (m + 1) (by omega)
      obtain ⟨hle_top, hpos_top⟩ := ih (m + 2) (by omega)
      have h3 : parityShiftSeq (m + 1 + 2) = parityShiftSeq (m + 3) :=
        congrArg parityShiftSeq (by omega)
      have h4 : parityShiftSeq (m + 1 + 3) = parityShiftSeq (m + 4) :=
        congrArg parityShiftSeq (by omega)
      have h4' : parityShiftSeq (m + 2 + 2) = parityShiftSeq (m + 4) :=
        congrArg parityShiftSeq (by omega)
      have h5 : parityShiftSeq (m + 2 + 3) = parityShiftSeq (m + 5) :=
        congrArg parityShiftSeq (by omega)
      have h5' : parityShiftSeq (m + 3 + 2) = parityShiftSeq (m + 5) :=
        congrArg parityShiftSeq (by omega)
      have h6 : parityShiftSeq (m + 3 + 3) =
          parityShiftSeq (m + 5) + parityShiftSeq (m + 4) + parityShiftSeq (m + 3) -
            parityShiftSeq (m + 2) := rfl
      rw [h3, h4] at hle_mid
      rw [h4] at hpos_mid
      rw [h4', h5] at hle_top
      rw [h5] at hpos_top
      rw [h5', h6]
      omega

private lemma parityShiftSeq_step (n : ℕ) :
    (parityShiftSeq (n + 4) : ℝ) =
      (parityShiftSeq (n + 3) : ℝ) + (parityShiftSeq (n + 2) : ℝ) +
        (parityShiftSeq (n + 1) : ℝ) - (parityShiftSeq n : ℝ) := by
  have hle : parityShiftSeq n ≤
      parityShiftSeq (n + 3) + parityShiftSeq (n + 2) + parityShiftSeq (n + 1) := by
    match n with
    | 0 | 1 => decide
    | m + 2 =>
      have h := (parityShiftSeq_mono_and_pos m).1
      have h3 : parityShiftSeq (m + 2 + 1) = parityShiftSeq (m + 3) :=
        congrArg parityShiftSeq (by omega)
      rw [h3]
      omega
  change ((parityShiftSeq (n + 3) + parityShiftSeq (n + 2) + parityShiftSeq (n + 1) -
    parityShiftSeq n : ℕ) : ℝ) = _
  rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_add]

private noncomputable def parityShiftSeries : ℝ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (parityShiftSeq n : ℝ)

private lemma den_mul_parityShiftSeries :
    (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 : ℝ⟦X⟧) *
      parityShiftSeries =
        PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
  ext m
  have hX1 : PowerSeries.X * parityShiftSeries = PowerSeries.X ^ 1 * parityShiftSeries := by
    rw [pow_one]
  rw [add_mul, sub_mul, sub_mul, sub_mul, one_mul, hX1]
  simp only [map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow, parityShiftSeries, PowerSeries.coeff_mk]
  match m with
  | 0 | 1 | 2 => simp [parityShiftSeq]
  | 3 | 4 => simp [parityShiftSeq]; norm_num
  | n + 5 =>
    simp only [show 1 ≤ n + 5 by omega, show 2 ≤ n + 5 by omega, show 3 ≤ n + 5 by omega,
      show 4 ≤ n + 5 by omega, ↓reduceIte, show n + 5 ≠ 1 by omega, show n + 5 ≠ 2 by omega,
      show n + 5 ≠ 3 by omega, sub_zero, add_zero, show n + 5 - 1 = n + 4 by omega,
      show n + 5 - 2 = n + 3 by omega, show n + 5 - 3 = n + 2 by omega,
      show n + 5 - 4 = n + 1 by omega]
    have hstep := parityShiftSeq_step (n + 1)
    rw [show n + 1 + 4 = n + 5 by omega, show n + 1 + 3 = n + 4 by omega,
      show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at hstep
    linarith

/-- Direct recurrence verification on $S_u(X) = \sum_{n=0}^\infty (-1)^n Q_n^g(-1 - u) X^n$ for
$g = \mathrm{parityHalvedArith}\,\mathbb{R}$:
$S_u(X) (D(X) - u N(X)) = (1 - X^2)^2$ in $\mathbb{R}\llbracket X \rrbracket$. -/
private lemma parityHalvedAlternatingSeries_mul_den (u : ℝ) :
    (PowerSeries.mk fun n ↦
      (-1 : ℝ) ^ n * (volterraPoly (parityHalvedArith ℝ) n).eval (-1 - u)) *
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 -
        PowerSeries.C u * (PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3)) =
      (1 - PowerSeries.X ^ 2) ^ 2 := by
  let g := parityHalvedArith ℝ
  let z := -1 - u
  let S : ℝ⟦X⟧ := PowerSeries.mk fun n ↦ (-1 : ℝ) ^ n * (volterraPoly g n).eval z
  have hrew :
      (1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 4 -
        PowerSeries.C u * (PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3) : ℝ⟦X⟧) =
        1 + PowerSeries.C z * PowerSeries.X ^ 1 -
          PowerSeries.C (z + 2) * PowerSeries.X ^ 2 +
          PowerSeries.C z * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
    have hz1 : PowerSeries.C (-1 - u : ℝ) = -1 - PowerSeries.C u := by simp
    have hz2 : PowerSeries.C (-1 - u + 2 : ℝ) = 1 - PowerSeries.C u := by
      rw [show (-1 - u + 2 : ℝ) = 1 - u by ring, map_sub, map_one]
    simp only [z, hz1, hz2, pow_one]
    ring
  change S * _ = _
  rw [hrew, show ((1 - PowerSeries.X ^ 2 : ℝ⟦X⟧) ^ 2) =
    1 - PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4 by rw [map_ofNat]; ring]
  ext m
  rw [mul_add, mul_add, mul_sub, mul_add, mul_one]
  have hpow (r : ℕ) (c : ℝ) :
      PowerSeries.coeff m (S * (PowerSeries.C c * PowerSeries.X ^ r)) =
        if r ≤ m then c * ((-1 : ℝ) ^ (m - r) * (volterraPoly g (m - r)).eval z) else 0 := by
    rw [← mul_assoc, mul_comm S (PowerSeries.C c), mul_assoc, PowerSeries.coeff_C_mul,
      mul_comm S (PowerSeries.X ^ r), PowerSeries.coeff_X_pow_mul']
    split_ifs with hr
    · simp [S]
    · simp
  conv_lhs => rw [map_add, map_add, map_sub, map_add]
  conv_rhs => rw [map_add, map_sub]
  rw [hpow 1 z, hpow 2 (z + 2), hpow 3 z,
    show S * PowerSeries.X ^ 4 = S * (PowerSeries.C 1 * PowerSeries.X ^ 4) by simp,
    hpow 4 1, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow]
  have hv0 : (volterraPoly g 0).eval z = 1 := eval_volterraPoly_zero g z
  have hv1 : (volterraPoly g 1).eval z = z := by
    dsimp [g]; rw [volterraPoly_parityHalvedArith_one]; simp
  have hv2 : (volterraPoly g 2).eval z = z ^ 2 + z := by
    dsimp [g]; rw [volterraPoly_parityHalvedArith_two]; simp
  have hv3 : (volterraPoly g 3).eval z = z ^ 3 + 2 * z ^ 2 + 3 * z := by
    dsimp [g]; rw [volterraPoly_parityHalvedArith_three]; simp
  have hv4 : (volterraPoly g 4).eval z = z ^ 4 + 3 * z ^ 3 + 7 * z ^ 2 + 2 * z := by
    dsimp [g]; rw [volterraPoly_parityHalvedArith_four]; simp
  match m with
  | 0 =>
    simp only [S, PowerSeries.coeff_mk]; rw [hv0]; norm_num
  | 1 =>
    simp only [S, PowerSeries.coeff_mk, Nat.reduceLeDiff, le_refl, ↓reduceIte, tsub_self,
      one_ne_zero, Nat.reduceEqDiff]
    rw [hv0, hv1]; ring
  | 2 =>
    simp only [S, PowerSeries.coeff_mk, Nat.reduceLeDiff, le_refl, ↓reduceIte, Nat.reduceSub,
      tsub_self, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    rw [hv0, hv1, hv2]; ring
  | 3 =>
    simp only [S, PowerSeries.coeff_mk, Nat.reduceLeDiff, le_refl, ↓reduceIte, Nat.reduceSub,
      tsub_self, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    rw [hv0, hv1, hv2, hv3]; ring
  | 4 =>
    simp only [S, PowerSeries.coeff_mk, Nat.reduceLeDiff, le_refl, ↓reduceIte, Nat.reduceSub,
      tsub_self, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    rw [hv0, hv1, hv2, hv3, hv4]; ring
  | n + 5 =>
    have hrec := eval_volterraPoly_parityHalvedArith_of_five_le ℝ (by omega : 5 ≤ n + 5) z
    simp only [S, PowerSeries.coeff_mk, show 1 ≤ n + 5 by omega, show 2 ≤ n + 5 by omega,
      show 3 ≤ n + 5 by omega, show 4 ≤ n + 5 by omega, ↓reduceIte,
      show n + 5 ≠ 0 by omega, show n + 5 ≠ 2 by omega, show n + 5 ≠ 4 by omega,
      one_mul, mul_zero, sub_zero, add_zero]
    rw [show n + 5 - 1 = n + 4 by omega, show n + 5 - 2 = n + 3 by omega,
      show n + 5 - 3 = n + 2 by omega, show n + 5 - 4 = n + 1 by omega] at hrec ⊢
    dsimp [g]
    rw [hrec]
    have hp4 : (-1 : ℝ) ^ (n + 4) = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ 3 := by
      rw [show n + 4 = (n + 1) + 3 by omega, pow_add]
    have hp5 : (-1 : ℝ) ^ (n + 5) = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ 4 := by
      rw [show n + 5 = (n + 1) + 4 by omega, pow_add]
    have hp3 : (-1 : ℝ) ^ (n + 3) = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ 2 := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add]
    have hp2 : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ 1 := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_add]
    rw [hp5, hp4, hp3, hp2]
    ring

/-- Convolution recurrence for $A_m(u) := (-1)^m Q_m^g(-1 - u)$ with
$g = \mathrm{parityHalvedArith}\,\mathbb{R}$: for all $u \in \mathbb{R}$ and $m \ge 1$,
$$(-1)^m Q_m^g(-1 - u) = b_m + u \sum_{k=1}^m b_k (-1)^{m-k} Q_{m-k}^g(-1 - u),$$
where $b_k = \mathrm{parityShiftSeq}\,k \ge 0$ and $b_1 = 1$. -/
private lemma alternating_volterraPoly_parityHalvedArith_shift_eq (u : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (-1 : ℝ) ^ m * (volterraPoly (parityHalvedArith ℝ) m).eval (-1 - u) =
      (parityShiftSeq m : ℝ) +
        u * ∑ k ∈ Finset.Icc 1 m,
          (parityShiftSeq k : ℝ) *
            ((-1 : ℝ) ^ (m - k) * (volterraPoly (parityHalvedArith ℝ) (m - k)).eval (-1 - u)) := by
  let S : ℝ⟦X⟧ := PowerSeries.mk fun n ↦
    (-1 : ℝ) ^ n * (volterraPoly (parityHalvedArith ℝ) n).eval (-1 - u)
  let D : ℝ⟦X⟧ := 1 - PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 + PowerSeries.X ^ 4
  let N : ℝ⟦X⟧ := PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3
  have hS_den : S * (D - PowerSeries.C u * N) = (1 - PowerSeries.X ^ 2) ^ 2 :=
    parityHalvedAlternatingSeries_mul_den u
  have hDN : D + N = (1 - PowerSeries.X ^ 2) ^ 2 := by simp only [D, N]; ring
  have hDB : D * parityShiftSeries = N := den_mul_parityShiftSeries
  have hkey : D * (S - (1 + parityShiftSeries + PowerSeries.C u * parityShiftSeries * S)) = 0 := by
    calc D * (S - (1 + parityShiftSeries + PowerSeries.C u * parityShiftSeries * S))
        = S * D - D - D * parityShiftSeries - PowerSeries.C u * (D * parityShiftSeries) * S := by
          ring
      _ = S * (D - PowerSeries.C u * N) - (D + N) := by rw [hDB]; ring
      _ = 0 := by rw [hS_den, hDN, sub_self]
  have hD_const : PowerSeries.constantCoeff D = 1 := by simp [D]
  have hD_unit : IsUnit D :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hD_const]; exact isUnit_one)
  have hS_rel : S = 1 + parityShiftSeries + PowerSeries.C u * parityShiftSeries * S := by
    have h0 := hD_unit.mul_right_inj.mp (hkey.trans (mul_zero D).symm)
    exact sub_eq_zero.mp h0
  have hc := congrArg (PowerSeries.coeff m) hS_rel
  rw [map_add, map_add, PowerSeries.coeff_one, ite_eq_right (by omega : m ≠ 0), zero_add,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (PowerSeries.coeff i) parityShiftSeries * (PowerSeries.coeff j) S),
    Finset.sum_range_succ'] at hc
  simp only [S, parityShiftSeries, PowerSeries.coeff_mk, parityShiftSeq, Nat.cast_zero, zero_mul,
    add_zero] at hc
  rw [hc]
  congr 2
  refine Finset.sum_nbij (fun i ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩
  · intro _ _ _ _ hij
    exact Nat.succ.inj hij
  · intro k hk
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hk1⟩
  · intro _ _
    rfl

/-- **Left-ray sign persistence for `parityHalvedArith ℝ`** (Section 3.1, lines 924–926): for
every `x < -1` and `1 ≤ m`, `0 < (-1)^m Q_m^g(x)` where `g = parityHalvedArith ℝ`. -/
theorem alternating_eval_volterraPoly_parityHalvedArith_pos_of_lt_neg_one {x : ℝ} (hx : x < -1)
    {m : ℕ} (hm : 1 ≤ m) :
    0 < (-1 : ℝ) ^ m * (volterraPoly (parityHalvedArith ℝ) m).eval x := by
  let u : ℝ := -1 - x
  have hu : 0 < u := by dsimp [u]; linarith
  have hx_eq : x = -1 - u := by dsimp [u]; ring
  rw [hx_eq]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [alternating_volterraPoly_parityHalvedArith_shift_eq u hm]
    have hnonneg_term : ∀ k ∈ Finset.Icc 1 m,
        0 ≤ (parityShiftSeq k : ℝ) *
          ((-1 : ℝ) ^ (m - k) * (volterraPoly (parityHalvedArith ℝ) (m - k)).eval (-1 - u)) := by
      intro k hk
      obtain ⟨_, hkm⟩ := Finset.mem_Icc.mp hk
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · simp
      · exact mul_nonneg (Nat.cast_nonneg _) (ih (m - k) (by omega) (by omega)).le
    have hmem1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    have hterm1 : 0 < (parityShiftSeq 1 : ℝ) *
        ((-1 : ℝ) ^ (m - 1) * (volterraPoly (parityHalvedArith ℝ) (m - 1)).eval (-1 - u)) := by
      have hb1 : (parityShiftSeq 1 : ℝ) = 1 := by simp [parityShiftSeq]
      rw [hb1, one_mul]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · simp
      · exact ih (m - 1) (by omega) (by omega)
    have hsum_pos := lt_of_lt_of_le hterm1 (Finset.single_le_sum hnonneg_term hmem1)
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos hu hsum_pos)

/-- For `g = parityHalvedArith ℝ` and any `n ≥ 2`, `-1` is the smallest real zero among
`{Q_m^g(z) : 1 ≤ m ≤ n}`: `Q_2^g(-1) = 0` and every real root `z` of `Q_m^g` (`1 ≤ m ≤ n`)
satisfies `-1 ≤ z` (Section 3.1, lines 924–926). -/
theorem smallest_real_zero_volterraPoly_parityHalvedArith {n : ℕ} (hn : 2 ≤ n) :
    2 ∈ Finset.Icc 1 n ∧
      (volterraPoly (parityHalvedArith ℝ) 2).eval (-1 : ℝ) = 0 ∧
      ∀ m ∈ Finset.Icc 1 n, ∀ z : ℝ,
        (volterraPoly (parityHalvedArith ℝ) m).eval z = 0 → -1 ≤ z := by
  refine ⟨Finset.mem_Icc.mpr ⟨by decide, hn⟩, ?_, ?_⟩
  · rw [volterraPoly_parityHalvedArith_two]; norm_num
  · intro m hm z hz
    by_contra hlt
    push Not at hlt
    have hpos :=
      alternating_eval_volterraPoly_parityHalvedArith_pos_of_lt_neg_one hlt (Finset.mem_Icc.mp hm).1
    rw [hz, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- General Theorem 1.4 left zero-transfer bound for `parityHalvedArith ℝ` and any positive-valued
`h : ℕ → ℝ`: for every `n ≥ 1`, every real zero `z` of `recPoly (parityHalvedArith ℝ) h n`
satisfies `-maxPrefix h (n - 1) ≤ z`. -/
theorem neg_maxPrefix_le_of_eval_recPoly_parityHalvedArith_eq_zero {h : ℕ → ℝ}
    (hh : IsPosArith h) {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz : (recPoly (parityHalvedArith ℝ) h n).eval z = 0) :
    -maxPrefix h (n - 1) ≤ z := by
  by_contra hlt
  push Not at hlt
  have hy : z < -(1 : ℝ) * maxPrefix h (n - 1) := by linarith
  have hQ : ∀ x < -(1 : ℝ), ∀ m ∈ Finset.Icc 1 n,
      0 < (-1 : ℝ) ^ m * (volterraPoly (parityHalvedArith ℝ) m).eval x :=
    fun _ hx _ hm ↦
      alternating_eval_volterraPoly_parityHalvedArith_pos_of_lt_neg_one hx (Finset.mem_Icc.mp hm).1
  exact eval_recPoly_ne_zero_of_lt_neg_mul_maxPrefix (parityHalvedArith ℝ) hh zero_lt_one hQ hy
    (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hz

/-- **Section 3.1 left zero-transfer bound for `parityHalvedArith ℝ`** (lines 926–928): for every
`n ≥ 1` (in particular all `n ≤ 100`), every real zero `z` of
`hereditaryPoly (parityHalvedArith ℝ) n` ($P_n^{g,\mathrm{id}}(z)$) satisfies `-(n - 1) ≤ z`. -/
theorem neg_sub_one_le_of_eval_hereditaryPoly_parityHalvedArith_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {z : ℝ} (hz : (hereditaryPoly (parityHalvedArith ℝ) n).eval z = 0) :
    -((n - 1 : ℕ) : ℝ) ≤ z := by
  rw [hereditaryPoly_def] at hz
  have hle := neg_maxPrefix_le_of_eval_recPoly_parityHalvedArith_eq_zero isPosArith_natCast hn hz
  have hmax : maxPrefix (fun k : ℕ ↦ (k : ℝ)) (n - 1) = ((n - 1 : ℕ) : ℝ) := by
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp
    · refine le_antisymm ?_ (le_maxPrefix (fun k : ℕ ↦ (k : ℝ)) (by omega) le_rfl)
      rw [maxPrefix_le_iff (fun k : ℕ ↦ (k : ℝ)) (by omega)]
      intro k _ hkle
      exact Nat.cast_le.mpr hkle
  rwa [hmax] at hle

/-! ### Section 3.1: Largest nontrivial real zeros and right zero-transfer bound -/

/-- For normalized `g, h` with `h > 0` and `2 ≤ n`, `-g 2` belongs to the union of real roots of
`(recPoly g h m).divX` over `1 ≤ m ≤ n`. -/
theorem neg_apply_two_mem_biUnion_divX_roots {g h : ℕ → ℝ} (hg : IsNormalizedArith g)
    (hh : IsNormalizedArith h) (hh_pos : IsPosArith h) {n : ℕ} (hn : 2 ≤ n) :
    -g 2 ∈ (Finset.Icc 1 n).biUnion (fun m ↦ ((recPoly g h m).divX).roots.toFinset) := by
  rw [Finset.mem_biUnion]
  refine ⟨2, Finset.mem_Icc.mpr ⟨by decide, hn⟩, ?_⟩
  have hh2_ne : h 2 ≠ 0 := hh_pos.ne_zero (by decide : 1 ≤ 2)
  rw [Multiset.mem_toFinset,
    mem_roots
      (divX_recPoly_ne_zero (by decide : 1 ≤ 2) hg.ne_zero (fun k hk1 _ ↦ hh_pos.ne_zero hk1)),
    IsRoot.def]
  have hev := mul_eval_recPoly_two g hh hh2_ne (-g 2)
  rw [volterraPoly_two_of_isNormalizedArith hg, eval_mul, eval_add, eval_X, eval_C] at hev
  by_cases hg20 : g 2 = 0
  · rw [hg20, neg_zero, eval_zero_divX_recPoly_of_pos g h (by decide : 1 ≤ 2), hg20, zero_div]
  · have hne : -g 2 ≠ 0 := neg_ne_zero.mpr hg20
    rw [eval_divX_recPoly_eq_div g h (by decide : 1 ≤ 2) hne]
    have hP0 : (recPoly g h 2).eval (-g 2) = 0 := by
      rw [neg_add_cancel, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left hh2_ne
    rw [hP0, zero_div]

/-- The largest nontrivial real zero $\beta_n$ of $\{Q_m^g(z)\}_{1 \le m \le n}$ for normalized
$g : \mathbb{N} \to \mathbb{R}$ and $n \ge 2$ (`0` for $n < 2$), defined as the maximum over
$1 \le m \le n$ of the real roots of $Q_m^g(X) / X$ (nonempty since $-g(2)$ is the root of
$Q_2^g(X) / X$). -/
noncomputable def largestNontrivialVolterraZero (g : ℕ → ℝ) (hg : IsNormalizedArith g) (n : ℕ) :
    ℝ :=
  if hn : 2 ≤ n then
    ((Finset.Icc 1 n).biUnion (fun m ↦ ((volterraPoly g m).divX).roots.toFinset)).max'
      ⟨-g 2, by
        simpa only [volterraPoly_def] using
          neg_apply_two_mem_biUnion_divX_roots hg isNormalizedArith_const_one isPosArith_const_one
            hn⟩
  else 0

theorem largestNontrivialVolterraZero_def (g : ℕ → ℝ) (hg : IsNormalizedArith g) (n : ℕ) :
    largestNontrivialVolterraZero g hg n =
      if hn : 2 ≤ n then
        ((Finset.Icc 1 n).biUnion (fun m ↦ ((volterraPoly g m).divX).roots.toFinset)).max'
          ⟨-g 2, by
            simpa only [volterraPoly_def] using
              neg_apply_two_mem_biUnion_divX_roots hg isNormalizedArith_const_one
                isPosArith_const_one hn⟩
      else 0 := by rfl

/-- The largest nontrivial real zero $\tilde{\beta}_n$ of $\{P_m^{g,h}(z)\}_{1 \le m \le n}$ for
normalized $g, h : \mathbb{N} \to \mathbb{R}$ with $h > 0$ and $n \ge 2$ (`0` for $n < 2$),
defined as the maximum over $1 \le m \le n$ of the real roots of $P_m^{g,h}(X) / X$. -/
noncomputable def largestNontrivialRecPolyZero (g h : ℕ → ℝ) (hg : IsNormalizedArith g)
    (hh : IsNormalizedArith h) (hh_pos : IsPosArith h) (n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    ((Finset.Icc 1 n).biUnion (fun m ↦ ((recPoly g h m).divX).roots.toFinset)).max'
      ⟨-g 2, neg_apply_two_mem_biUnion_divX_roots hg hh hh_pos hn⟩
  else 0

theorem largestNontrivialRecPolyZero_def (g h : ℕ → ℝ) (hg : IsNormalizedArith g)
    (hh : IsNormalizedArith h) (hh_pos : IsPosArith h) (n : ℕ) :
    largestNontrivialRecPolyZero g h hg hh hh_pos n =
      if hn : 2 ≤ n then
        ((Finset.Icc 1 n).biUnion (fun m ↦ ((recPoly g h m).divX).roots.toFinset)).max'
          ⟨-g 2, neg_apply_two_mem_biUnion_divX_roots hg hh hh_pos hn⟩
      else 0 := by rfl

/-- The largest nontrivial real zero $\tilde{\beta}_n$ of $\{P_m^g(z)\}_{1 \le m \le n}$
(`hereditaryPoly g`) for normalized $g : \mathbb{N} \to \mathbb{R}$ and $n \ge 2$. -/
noncomputable def largestNontrivialHereditaryZero (g : ℕ → ℝ) (hg : IsNormalizedArith g) (n : ℕ) :
    ℝ :=
  largestNontrivialRecPolyZero g (fun k : ℕ ↦ (k : ℝ)) hg isNormalizedArith_natCast
    isPosArith_natCast n

theorem largestNontrivialHereditaryZero_def (g : ℕ → ℝ) (hg : IsNormalizedArith g) (n : ℕ) :
    largestNontrivialHereditaryZero g hg n =
      largestNontrivialRecPolyZero g (fun k : ℕ ↦ (k : ℝ)) hg isNormalizedArith_natCast
        isPosArith_natCast n := by rfl

/-- Agreement `largestNontrivialVolterraZero g hg n = largestNontrivialRecPolyZero g 1 hg _ _ n`. -/
theorem largestNontrivialVolterraZero_eq_recPoly (g : ℕ → ℝ) (hg : IsNormalizedArith g) (n : ℕ) :
    largestNontrivialVolterraZero g hg n =
      largestNontrivialRecPolyZero g (fun _ ↦ (1 : ℝ)) hg isNormalizedArith_const_one
        isPosArith_const_one n := by
  by_cases hn : 2 ≤ n
  · rw [largestNontrivialVolterraZero_def, largestNontrivialRecPolyZero_def, dite_eq_left hn,
      dite_eq_left hn]
    have hset :
        (Finset.Icc 1 n).biUnion (fun m ↦ ((volterraPoly g m).divX).roots.toFinset) =
          (Finset.Icc 1 n).biUnion
            (fun m ↦ ((recPoly g (fun _ ↦ (1 : ℝ)) m).divX).roots.toFinset) := by
      refine Finset.biUnion_congr rfl fun m _ ↦ ?_
      rw [volterraPoly_def]
    congr 1
  · rw [largestNontrivialVolterraZero_def, largestNontrivialRecPolyZero_def, dite_eq_right hn,
      dite_eq_right hn]

/-- For normalized positive-valued `g, h` and `2 ≤ n`:
1. `largestNontrivialRecPolyZero g h hg hh hh_pos n < 0`;
2. Every root `z` of `(recPoly g h m).divX` (`1 ≤ m ≤ n`) satisfies
   `z ≤ largestNontrivialRecPolyZero g h hg hh hh_pos n`;
3. `largestNontrivialRecPolyZero` is attained as a root of `(recPoly g h m).divX` for some
   `1 ≤ m ≤ n`. -/
theorem isRoot_and_neg_of_largestNontrivialRecPolyZero {g h : ℕ → ℝ} (hg : IsNormalizedArith g)
    (hg_pos : IsPosArith g) (hh : IsNormalizedArith h) (hh_pos : IsPosArith h) {n : ℕ}
    (hn : 2 ≤ n) :
    (∃ m ∈ Finset.Icc 1 n,
        (recPoly g h m).divX.eval (largestNontrivialRecPolyZero g h hg hh hh_pos n) = 0) ∧
      largestNontrivialRecPolyZero g h hg hh hh_pos n < 0 ∧
      ∀ m ∈ Finset.Icc 1 n, ∀ z : ℝ,
        (recPoly g h m).divX.eval z = 0 →
          z ≤ largestNontrivialRecPolyZero g h hg hh hh_pos n := by
  have hmem :
      largestNontrivialRecPolyZero g h hg hh hh_pos n ∈
        (Finset.Icc 1 n).biUnion (fun m ↦ ((recPoly g h m).divX).roots.toFinset) := by
    rw [largestNontrivialRecPolyZero_def, dite_eq_left hn]
    exact Finset.max'_mem _ _
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨m₀, hm₀_Icc, hm₀_root⟩ := hmem
  obtain ⟨hm₀1, _⟩ := Finset.mem_Icc.mp hm₀_Icc
  rw [Multiset.mem_toFinset,
    mem_roots (divX_recPoly_ne_zero hm₀1 hg.ne_zero (fun k hk1 _ ↦ hh_pos.ne_zero hk1)),
    IsRoot.def] at hm₀_root
  have hneg : largestNontrivialRecPolyZero g h hg hh hh_pos n < 0 :=
    neg_of_eval_divX_recPoly_eq_zero hg hg_pos.isNonnegArith hh_pos hm₀1
      ((isPosArith_iff.mp hg_pos) m₀ hm₀1) hm₀_root
  refine ⟨⟨m₀, hm₀_Icc, hm₀_root⟩, hneg, ?_⟩
  intro m hm z hz
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
  rw [largestNontrivialRecPolyZero_def, dite_eq_left hn]
  refine Finset.le_max' _ z ?_
  rw [Finset.mem_biUnion]
  refine ⟨m, hm, ?_⟩
  rw [Multiset.mem_toFinset,
    mem_roots (divX_recPoly_ne_zero hm1 hg.ne_zero (fun k hk1 _ ↦ hh_pos.ne_zero hk1)), IsRoot.def]
  exact hz

/-- For normalized positive-valued `g` and `2 ≤ n`, `Q_m^g(x) < 0` for all
`x ∈ (largestNontrivialVolterraZero g hg n, 0)` and `1 ≤ m ≤ n`. -/
theorem eval_volterraPoly_neg_of_gt_largestNontrivialVolterraZero {g : ℕ → ℝ}
    (hg : IsNormalizedArith g) (hg_pos : IsPosArith g) {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx_gt : largestNontrivialVolterraZero g hg n < x) (hx_neg : x < 0) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 n) :
    (volterraPoly g m).eval x < 0 := by
  have hβ_eq := largestNontrivialVolterraZero_eq_recPoly g hg n
  obtain ⟨_, _, hmax⟩ :=
    isRoot_and_neg_of_largestNontrivialRecPolyZero hg hg_pos isNormalizedArith_const_one
      isPosArith_const_one hn
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
  have hp0 : 0 < (volterraPoly g m).divX.eval 0 := by
    rw [volterraPoly_def, eval_zero_divX_recPoly_of_pos g _ hm1, div_one]
    exact (isPosArith_iff.mp hg_pos) m hm1
  have hdiv_pos : 0 < (volterraPoly g m).divX.eval x := by
    refine eval_pos_of_gt_neg_roots_of_eval_zero_pos hp0 hx_neg ?_
    intro r hr _
    rw [volterraPoly_def] at hr
    have hr_le := hmax m hm r hr
    rw [← hβ_eq] at hr_le
    exact hr_le.trans_lt hx_gt
  have hfac := congrArg (eval x) (X_mul_divX_recPoly g (fun _ ↦ (1 : ℝ)) hm1)
  rw [eval_mul, eval_X, ← volterraPoly_def] at hfac
  rw [← hfac]
  exact mul_neg_of_neg_of_pos hx_neg hdiv_pos

/-- **General Theorem 1.5 bound on largest nontrivial real zeros** ($\tilde{\beta}_n \le \beta_n$):
for any normalized positive-valued `g, h : ℕ → ℝ` with `h(k) ≥ 1` on `k ≥ 1`, and any `n ≥ 2`,
$$\tilde{\beta}_n \le \beta_n.$$ -/
theorem largestNontrivialRecPolyZero_le_volterra {g h : ℕ → ℝ} (hg : IsNormalizedArith g)
    (hg_pos : IsPosArith g) (hh : IsNormalizedArith h) (hh_pos : IsPosArith h)
    (hh_ge : ∀ k, 1 ≤ k → 1 ≤ h k) {n : ℕ} (hn : 2 ≤ n) :
    largestNontrivialRecPolyZero g h hg hh hh_pos n ≤ largestNontrivialVolterraZero g hg n := by
  obtain ⟨⟨m₀, hm₀_Icc, hm₀_root⟩, hβt_neg, _⟩ :=
    isRoot_and_neg_of_largestNontrivialRecPolyZero hg hg_pos hh hh_pos hn
  by_contra hgt
  push Not at hgt
  have hne := eval_divX_recPoly_ne_zero_of_mem_Ioo g hh_ge
    (fun _ hx_gt hx_neg _ hm ↦
      eval_volterraPoly_neg_of_gt_largestNontrivialVolterraZero hg hg_pos hn hx_gt hx_neg hm)
    ⟨hgt, hβt_neg⟩ hm₀_Icc
  exact hne hm₀_root

/-- Specialization of `largestNontrivialRecPolyZero_le_volterra` to $h(k) = k$ (`hereditaryPoly`):
for any normalized positive-valued $g : \mathbb{N} \to \mathbb{R}$ and $n \ge 2$,
$\tilde{\beta}_n \le \beta_n$. -/
theorem largestNontrivialHereditaryZero_le_volterra {g : ℕ → ℝ} (hg : IsNormalizedArith g)
    (hg_pos : IsPosArith g) {n : ℕ} (hn : 2 ≤ n) :
    largestNontrivialHereditaryZero g hg n ≤ largestNontrivialVolterraZero g hg n := by
  rw [largestNontrivialHereditaryZero_def]
  exact largestNontrivialRecPolyZero_le_volterra hg hg_pos isNormalizedArith_natCast
    isPosArith_natCast (fun k hk ↦ Nat.one_le_cast.mpr hk) hn

/-- **Section 3.1 right zero-transfer bound for `parityHalvedArith ℝ`** (lines 928–932): for every
`n ≥ 2` (in particular `2 ≤ n ≤ 100`), the largest nontrivial real root $\tilde{\beta}_n$ of
$\{P_m^g(z)\}_{1 \le m \le n}$ and the largest nontrivial real zero $\beta_n$ of
$\{Q_m^g(z)\}_{1 \le m \le n}$ for `g = parityHalvedArith ℝ` satisfy
$$\tilde{\beta}_n \le \beta_n < 0,$$
and every nonzero real zero `z` of `P_m^g(z)` (`1 ≤ m ≤ n`) satisfies `z ≤ β_n`. -/
theorem largestNontrivialHereditaryZero_parityHalvedArith_le {n : ℕ} (hn : 2 ≤ n) :
    largestNontrivialHereditaryZero (parityHalvedArith ℝ) isNormalizedArith_parityHalvedArith n ≤
        largestNontrivialVolterraZero (parityHalvedArith ℝ) isNormalizedArith_parityHalvedArith n ∧
      largestNontrivialVolterraZero (parityHalvedArith ℝ) isNormalizedArith_parityHalvedArith n <
        0 ∧
      ∀ m ∈ Finset.Icc 1 n, ∀ z : ℝ,
        z ≠ 0 → (hereditaryPoly (parityHalvedArith ℝ) m).eval z = 0 →
          z ≤ largestNontrivialVolterraZero (parityHalvedArith ℝ)
            isNormalizedArith_parityHalvedArith n := by
  have hle := largestNontrivialHereditaryZero_le_volterra isNormalizedArith_parityHalvedArith
    isPosArith_parityHalvedArith hn
  have hβ_eq := largestNontrivialVolterraZero_eq_recPoly (parityHalvedArith ℝ)
    isNormalizedArith_parityHalvedArith n
  have hβ_neg :
      largestNontrivialVolterraZero (parityHalvedArith ℝ) isNormalizedArith_parityHalvedArith n <
        0 := by
    rw [hβ_eq]
    exact (isRoot_and_neg_of_largestNontrivialRecPolyZero isNormalizedArith_parityHalvedArith
      isPosArith_parityHalvedArith isNormalizedArith_const_one isPosArith_const_one hn).2.1
  refine ⟨hle, hβ_neg, ?_⟩
  intro m hm z hzne hz
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
  have hdiv_zero : (recPoly (parityHalvedArith ℝ) (fun k : ℕ ↦ (k : ℝ)) m).divX.eval z = 0 := by
    rw [eval_divX_recPoly_eq_div _ _ hm1 hzne, ← hereditaryPoly_def, hz, zero_div]
  have hz_le_βt :
      z ≤ largestNontrivialHereditaryZero (parityHalvedArith ℝ)
        isNormalizedArith_parityHalvedArith n := by
    rw [largestNontrivialHereditaryZero_def]
    exact (isRoot_and_neg_of_largestNontrivialRecPolyZero isNormalizedArith_parityHalvedArith
      isPosArith_parityHalvedArith isNormalizedArith_natCast isPosArith_natCast hn).2.2 m hm z
      hdiv_zero
  exact hz_le_βt.trans hle

end Papers.arxiv_2304_02694
