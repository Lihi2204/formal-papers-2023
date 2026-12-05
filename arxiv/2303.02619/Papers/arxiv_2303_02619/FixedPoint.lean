module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Sarkar, Megha Pandey, Tanmoy Som,
   B. S. Choudhury, "Generalized Hausdorff metric on $S_{b}$-metric space and some fixed point
   results", arXiv:2303.02619, https://arxiv.org/abs/2303.02619. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02619.Hausdorff

import Mathlib.Tactic

/-!
# Fixed Point Theorems for Multi-Valued Contractions on $S_b$-Metric Spaces

This module formalizes the main fixed-point theorems of Section 3 (`Main Results`, labeled
`\label{S4}`) of Jayanta Sarkar, Megha Pandey, Tanmoy Som, and B. S. Choudhury, *Generalized
Hausdorff metric on $S_{b}$-metric space and some fixed point results* (`arXiv:2303.02619` /
`arXiv:2303.02619v1`).

## Main declarations

- `Papers.arxiv_2303_02619.nadler_step_bound`: inductive bound (3.3),
  $S_b(h_i, h_i, h_{i+1}) \le \alpha^i S_b(h_0, h_0, h_1) + i \alpha^i$.
- `Papers.arxiv_2303_02619.theorem3_1`,
  `Papers.arxiv_2303_02619.theorem3_1_continuous`: Theorem 3.1, generalizing
  Nadler's fixed point theorem to complete symmetric $S_b$-metric spaces (both without extra
  continuity assumptions and with sequential continuity).
- `Papers.arxiv_2303_02619.suzukiEta`, `Papers.arxiv_2303_02619.suzukiEta_strictAntiOn`,
  `Papers.arxiv_2303_02619.suzukiEta_mapsTo`: the strictly decreasing control function
  $\eta(r) = \frac{1}{s(2 + r)}$.
- `Papers.arxiv_2303_02619.theorem3_2`: Theorem 3.2, generalizing Kikkawa
  and Suzuki's multi-valued fixed point theorem to complete symmetric $S_b$-metric spaces for
  all $r \in [0, 1)$.
- `Papers.arxiv_2303_02619.remark3_5_theorem3_1_of_theorem3_2`: the concluding remark deducing
  Theorem 3.1 from Theorem 3.2.

## Source correspondence

- `Sb_metric_space.tex` (`arXiv:2303.02619v1`), Section 3
  (`\label{S4}`, lines 342–498):
  - Theorem 3.1 (`\label{T4.1}`, lines 344–394): `nadler_step_bound`, `theorem3_1`,
    `theorem3_1_continuous`.
  - Theorem 3.2 (`\label{T4.2}`, lines 404–485): `suzukiEta`, `suzukiEta_def`,
    `suzukiEta_apply`, `suzukiEta_strictAntiOn`, `suzukiEta_mapsTo`, `theorem3_2`.
  - Concluding Remark (lines 496–497): `remark3_5_theorem3_1_of_theorem3_2`.

## Formalization Notes

None on the theorem statements (the formal proof of Theorem 3.2 avoids the unguarded limit
passage at lines 459–462 of `Sb_metric_space.tex`, which would otherwise lose a factor of $s^2$
when $s > 1$, and works directly for all $r \in [0, 1)$).
-/

@[expose] public section

namespace Papers.arxiv_2303_02619

open PaperLib

/-! ### Dyadic Cauchy Criterion for Geometric Step Bounds and Triangle Limit Helper -/

section Helpers

variable {H : Type*}

private lemma geom_sum_le_inv_one_sub {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (r : ℕ) :
    (∑ i ∈ Finset.range r, γ ^ i) ≤ 1 / (1 - γ) := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ1
  rw [le_div_iff₀ hpos]
  have hid : (∑ i ∈ Finset.range r, γ ^ i) * (1 - γ) = 1 - γ ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
  rw [hid]
  linarith [pow_nonneg hγ0 r]

private lemma block_bound_of_le_pow {s' C γ : ℝ} {d : H → H → ℝ} (hd : BMetric.IsBMetric s' d)
    (hC0 : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → H}
    (hstep : ∀ n : ℕ, d (x n) (x (n + 1)) ≤ C * γ ^ n)
    (q j : ℕ) {r : ℕ} (hr : r ≤ 2 ^ q) :
    d (x j) (x (j + r)) ≤ (s' ^ q * C / (1 - γ)) * γ ^ j := by
  have hchain := hd.dist_le_pow_mul_sum_range q hr (fun i ↦ x (j + i))
  simp only [Nat.add_zero] at hchain
  have hchain' : d (x j) (x (j + r)) ≤
      s' ^ q * ∑ i ∈ Finset.range r, d (x (j + i)) (x (j + i + 1)) := by
    simpa [Nat.add_assoc] using hchain
  have hsum : (∑ i ∈ Finset.range r, d (x (j + i)) (x (j + i + 1))) ≤
      (C / (1 - γ)) * γ ^ j := by
    calc
      (∑ i ∈ Finset.range r, d (x (j + i)) (x (j + i + 1)))
        ≤ ∑ i ∈ Finset.range r, C * γ ^ (j + i) :=
          Finset.sum_le_sum fun i _ ↦ hstep (j + i)
      _ = (C * γ ^ j) * ∑ i ∈ Finset.range r, γ ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add]
          ring
      _ ≤ (C * γ ^ j) * (1 / (1 - γ)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hγ0 hγ1 r)
            (mul_nonneg hC0 (pow_nonneg hγ0 j))
      _ = (C / (1 - γ)) * γ ^ j := by ring
  calc
    d (x j) (x (j + r))
      ≤ s' ^ q * ((C / (1 - γ)) * γ ^ j) :=
        hchain'.trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg hd.s_nonneg q))
    _ = (s' ^ q * C / (1 - γ)) * γ ^ j := by ring

private lemma multiblock_bound_of_le_pow {s' C γ : ℝ} {d : H → H → ℝ} (hd : BMetric.IsBMetric s' d)
    (hC0 : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → H}
    (hstep : ∀ n : ℕ, d (x n) (x (n + 1)) ≤ C * γ ^ n)
    {q : ℕ} (hq : s' * γ ^ (2 ^ q) ≤ 1 / 2) :
    ∀ (u m : ℕ) {r : ℕ}, r ≤ 2 ^ q →
      d (x m) (x (m + u * 2 ^ q + r)) ≤
        2 * s' * (s' ^ q * C / (1 - γ)) * γ ^ m
  | 0, m, r, hr => by
      let K := s' ^ q * C / (1 - γ)
      have hK : 0 ≤ K := div_nonneg (mul_nonneg (pow_nonneg hd.s_nonneg q) hC0)
        (sub_pos.mpr hγ1).le
      have h1 := block_bound_of_le_pow hd hC0 hγ0 hγ1 hstep q m hr
      simp only [Nat.zero_mul, Nat.add_zero]
      have h2s : 1 ≤ 2 * s' := by linarith [hd.one_le]
      calc
        d (x m) (x (m + r)) ≤ K * γ ^ m := h1
        _ = 1 * (K * γ ^ m) := (one_mul _).symm
        _ ≤ (2 * s') * (K * γ ^ m) :=
          mul_le_mul_of_nonneg_right h2s (mul_nonneg hK (pow_nonneg hγ0 m))
        _ = 2 * s' * K * γ ^ m := by ring
  | u + 1, m, r, hr => by
      let B := 2 ^ q
      let K := s' ^ q * C / (1 - γ)
      have hK : 0 ≤ K := div_nonneg (mul_nonneg (pow_nonneg hd.s_nonneg q) hC0)
        (sub_pos.mpr hγ1).le
      have idx_eq : m + (u + 1) * B + r = (m + B) + u * B + r := by ring
      rw [show 2 ^ q = B from rfl, idx_eq]
      have hfirst : d (x m) (x (m + B)) ≤ K * γ ^ m :=
        block_bound_of_le_pow hd hC0 hγ0 hγ1 hstep q m le_rfl
      have ih := multiblock_bound_of_le_pow hd hC0 hγ0 hγ1 hstep hq u (m + B) hr
      have htail : 2 * s' * K * γ ^ (m + B) ≤ K * γ ^ m := by
        calc
          2 * s' * K * γ ^ (m + B) = (2 * K * γ ^ m) * (s' * γ ^ B) := by
            rw [pow_add]
            ring
          _ ≤ (2 * K * γ ^ m) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hq (by positivity)
          _ = K * γ ^ m := by ring
      calc
        d (x m) (x ((m + B) + u * B + r))
          ≤ s' * (d (x m) (x (m + B)) + d (x (m + B)) (x ((m + B) + u * B + r))) :=
            hd.triangle (x m) (x ((m + B) + u * B + r)) (x (m + B))
        _ ≤ s' * (K * γ ^ m + K * γ ^ m) :=
            mul_le_mul_of_nonneg_left (add_le_add hfirst (ih.trans htail)) hd.s_nonneg
        _ = 2 * s' * K * γ ^ m := by ring

private lemma isCauchySeq_of_le_const_mul_pow {s C γ : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) (hC0 : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {x : ℕ → H} (hstep : ∀ n : ℕ, S_b (x n) (x n) (x (n + 1)) ≤ C * γ ^ n) :
    IsCauchySeq S_b x := by
  rw [isCauchySeq_iff, SbMetric.isCauchySeq_iff_bMetric]
  have hd := hS.isSbMetric.isBMetric_two_mul hS.isSymmetric
  have hstep' : ∀ n : ℕ, SbMetric.inducedBMetric S_b (x n) (x (n + 1)) ≤ C * γ ^ n := by
    simpa [SbMetric.inducedBMetric_apply] using hstep
  rcases exists_pow_lt_of_lt_one (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hd.pos) hγ1 with
    ⟨q, hq⟩
  have hpow_le : γ ^ (2 ^ q) ≤ γ ^ q :=
    pow_le_pow_of_le_one hγ0 hγ1.le (Nat.lt_two_pow_self (n := q)).le
  have hsq : (2 * s) * γ ^ (2 ^ q) ≤ 1 / 2 := by
    have hlt : γ ^ (2 ^ q) < (1 / 2) / (2 * s) := lt_of_le_of_lt hpow_le hq
    have hmul := (lt_div_iff₀ hd.pos).mp hlt
    linarith
  let K := (2 * s) ^ q * C / (1 - γ)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (pow_nonneg hd.s_nonneg q) hC0)
    (sub_pos.mpr hγ1).le
  have hpair : ∀ {m n : ℕ}, m ≤ n →
      SbMetric.inducedBMetric S_b (x m) (x n) ≤ 2 * (2 * s) * K * γ ^ m := by
    intro m n hmn
    let k := n - m
    have hB_pos : 0 < 2 ^ q := Nat.pos_of_ne_zero (by positivity)
    let u := k / 2 ^ q
    let r := k % 2 ^ q
    have hr_le : r ≤ 2 ^ q := (Nat.mod_lt k hB_pos).le
    have hn_eq : n = m + u * 2 ^ q + r := by
      have hk : u * 2 ^ q + r = k := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod k (2 ^ q)
      omega
    rw [hn_eq]
    exact multiblock_bound_of_le_pow hd hC0 hγ0 hγ1 hstep' hsq u m hr_le
  intro ε hε
  let M := 2 * (2 * s) * K + 1
  have hM_pos : 0 < M := by
    have hsc : 0 ≤ 2 * (2 * s) * K :=
      mul_nonneg (mul_nonneg (by norm_num) hd.s_nonneg) hK
    linarith
  rcases exists_pow_lt_of_lt_one (div_pos hε hM_pos) hγ1 with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have htail : ∀ {a b : ℕ}, N ≤ a → a ≤ b →
      SbMetric.inducedBMetric S_b (x a) (x b) < ε := by
    intro a b ha hab
    have h1 := hpair hab
    have hpow : γ ^ a ≤ γ ^ N := pow_le_pow_of_le_one hγ0 hγ1.le ha
    have h2 : 2 * (2 * s) * K * γ ^ a ≤ M * γ ^ N := by
      calc
        2 * (2 * s) * K * γ ^ a ≤ M * γ ^ a :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hγ0 a)
        _ ≤ M * γ ^ N := mul_le_mul_of_nonneg_left hpow hM_pos.le
    have h3 : M * γ ^ N < ε := by
      have hmul := (lt_div_iff₀ hM_pos).mp hN
      linarith
    linarith
  rcases le_total m n with hmn | hnm
  · exact htail hm hmn
  · rw [hd.symm (x m) (x n)]
    exact htail hn hnm

private lemma ptSetDist_le_two_mul_s_add_s_mul {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) (R : ClosedBoundedSubsets S_b) (z w : H) :
    ptSetDist S_b z R ≤ 2 * s * S_b w w z + s * ptSetDist S_b w R := by
  have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
  have hspos : 0 < s := hS.isSbMetric.pos
  have hdiv : (ptSetDist S_b z R - 2 * s * S_b w w z) / s ≤ ptSetDist S_b w R := by
    rw [ptSetDist_eq S_b w R, SbMetric.ptSetDist_eq_bMetric S_b w R,
      (hS.isSbMetric.isBMetric_two_mul hS.isSymmetric).le_ptSetDist_iff R.nonempty]
    intro r hr
    rw [SbMetric.inducedBMetric_apply, div_le_iff₀ hspos]
    have hz : ptSetDist S_b z R ≤ S_b z z r :=
      hS.isSbMetric.ptSetDist_le_of_mem hS.isSymmetric z hr
    have htri : S_b z z r ≤ s * (2 * S_b z z w + S_b r r w) :=
      hS.isSbMetric.triangle_two z w r
    rw [hS.isSymmetric.apply z w, hS.isSymmetric.apply r w] at htri
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv hs0
  have hsne : s ≠ 0 := hspos.ne'
  have hrew : s * ((ptSetDist S_b z R - 2 * s * S_b w w z) / s) =
      ptSetDist S_b z R - 2 * s * S_b w w z := by
    field_simp [hsne]
  linarith

end Helpers

/-! ### Theorem 3.1: Generalization of Nadler's Fixed Point Theorem -/

section Theorem3_1

variable {H : Type*}

/-- Equation (3.3) in Theorem 3.1: if $a_{i+1} \le \alpha a_i + \alpha^{i+1}$ for all
$i \in \mathbb{N}$ with $\alpha \ge 0$, then $a_i \le \alpha^i a_0 + i \alpha^i$ for all
$i \in \mathbb{N}$. -/
theorem nadler_step_bound {α : ℝ} (hα : 0 ≤ α) {a : ℕ → ℝ}
    (hstep : ∀ i : ℕ, a (i + 1) ≤ α * a i + α ^ (i + 1)) :
    ∀ i : ℕ, a i ≤ α ^ i * a 0 + (i : ℝ) * α ^ i
  | 0 => by simp
  | i + 1 => by
      have ih := nadler_step_bound hα hstep i
      calc
        a (i + 1) ≤ α * a i + α ^ (i + 1) := hstep i
        _ ≤ α * (α ^ i * a 0 + (i : ℝ) * α ^ i) + α ^ (i + 1) := by
            gcongr
        _ = α ^ (i + 1) * a 0 + ((i + 1 : ℕ) : ℝ) * α ^ (i + 1) := by
            push_cast
            rw [pow_succ']
            ring

private lemma natCast_mul_pow_le_const_mul_pow {α r₁ : ℝ} (hα : 0 ≤ α) (hαr : α < r₁) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ℕ, (i : ℝ) * α ^ i ≤ M * r₁ ^ i := by
  have hr₁ : 0 < r₁ := lt_of_le_of_lt hα hαr
  have hdiff : 0 < r₁ - α := sub_pos.mpr hαr
  let N₀ : ℕ := Nat.ceil (α / (r₁ - α)) + 1
  refine ⟨(N₀ : ℝ), Nat.cast_nonneg N₀, fun i ↦ ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
      by_cases hi : i < N₀
      · have hleN : ((i + 1 : ℕ) : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hi
        have hpow : α ^ (i + 1) ≤ r₁ ^ (i + 1) :=
          pow_le_pow_left₀ hα hαr.le (i + 1)
        exact mul_le_mul hleN hpow (pow_nonneg hα (i + 1)) (Nat.cast_nonneg N₀)
      · push Not at hi
        have hceil_le : Nat.ceil (α / (r₁ - α)) ≤ i := (Nat.le_add_right _ 1).trans hi
        have hNle : α / (r₁ - α) ≤ (i : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
        have hstep_lin : ((i + 1 : ℕ) : ℝ) * α ≤ (i : ℝ) * r₁ := by
          have hmul := (div_le_iff₀ hdiff).mp hNle
          push_cast
          linarith
        calc
          ((i + 1 : ℕ) : ℝ) * α ^ (i + 1)
            = (((i + 1 : ℕ) : ℝ) * α) * α ^ i := by rw [pow_succ']; ring
          _ ≤ ((i : ℝ) * r₁) * α ^ i :=
              mul_le_mul_of_nonneg_right hstep_lin (pow_nonneg hα i)
          _ = r₁ * ((i : ℝ) * α ^ i) := by ring
          _ ≤ r₁ * ((N₀ : ℝ) * r₁ ^ i) :=
              mul_le_mul_of_nonneg_left ih hr₁.le
          _ = (N₀ : ℝ) * r₁ ^ (i + 1) := by rw [pow_succ']; ring

/-- Theorem 3.1 (`\label{T4.1}`, Generalization of Nadler's fixed point theorem on $S_b$-metric
space): if $(\mathcal{H}, S_b, s)$ is a nonempty complete symmetric $S_b$-metric space and
$\mathfrak{T} : \mathcal{H} \to \mathcal{CB}(\mathcal{H})$ satisfies
$H_b(\mathfrak{T} h, \mathfrak{T} h, \mathfrak{T} g) \le \alpha S_b(h, h, g)$ for all
$h, g \in \mathcal{H}$ and some $\alpha \in [0, 1 / s)$, then $\mathfrak{T}$ has a fixed point
$z \in \mathfrak{T} z$. -/
theorem theorem3_1 [Nonempty H] {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) (hcomp : IsComplete S_b)
    (T : H → ClosedBoundedSubsets S_b) {α : ℝ} (hα0 : 0 ≤ α) (hαs : α < 1 / s)
    (hcontr : ∀ h g : H, hausdorffSbDist S_b (T h) (T h) (T g) ≤ α * S_b h h g) :
    ∃ z : H, z ∈ T z := by
  rcases hα0.eq_or_lt with rfl | hαpos
  · obtain ⟨h₀⟩ := ‹Nonempty H›
    rcases (T h₀).nonempty with ⟨h₁, hh₁⟩
    have h0 : hausdorffSbDist S_b (T h₀) (T h₀) (T h₁) ≤ 0 := by
      simpa using hcontr h₀ h₁
    have hpt0 : ptSetDist S_b h₁ (T h₁) = 0 := by
      refine le_antisymm ?_ (hS.isSbMetric.ptSetDist_nonneg hS.isSymmetric h₁ (T h₁).nonempty)
      have hle := (hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric
        (T h₀).isClosedBoundedSet (T h₀).isClosedBoundedSet (T h₁).isClosedBoundedSet).mp h0
      exact hle.1 h₁ hh₁
    exact ⟨h₁, ((T h₁).isClosedBoundedSet.mem_iff_ptSetDist_eq_zero
      hS.isSbMetric hS.isSymmetric).mpr hpt0⟩
  · have hα1 : α < 1 := lt_of_lt_of_le hαs (div_le_self zero_le_one hS.isSbMetric.one_le)
    obtain ⟨h₀⟩ := ‹Nonempty H›
    rcases (T h₀).nonempty with ⟨h₁, hh₁⟩
    have hnext : ∀ (i : ℕ) (x y : H), y ∈ T x →
        ∃ w : H, w ∈ T y ∧ S_b y y w ≤ α * S_b x x y + α ^ (i + 1) := by
      intro i x y hy
      rcases hS.isSbMetric.exists_mem_lt_of_hausdorffSbDist_lt hS.isSymmetric
        (T x).isClosedBoundedSet (T y).isClosedBoundedSet hy (pow_pos hαpos (i + 1)) with
        ⟨w, hw, hlt⟩
      have hxy := hcontr x y
      rw [hausdorffSbDist_eq] at hxy
      exact ⟨w, hw, le_of_lt (lt_of_lt_of_le hlt (by linarith))⟩
    let step : ℕ → {p : H × H // p.2 ∈ T p.1} :=
      Nat.rec ⟨(h₀, h₁), hh₁⟩ fun i ih ↦
        ⟨(ih.1.2, Classical.choose (hnext i ih.1.1 ih.1.2 ih.2)),
          (Classical.choose_spec (hnext i ih.1.1 ih.1.2 ih.2)).1⟩
    let hseq : ℕ → H := fun i ↦ (step i).1.1
    have hmem : ∀ i : ℕ, hseq (i + 1) ∈ T (hseq i) := fun i ↦ (step i).2
    have hstep_ineq : ∀ i : ℕ,
        S_b (hseq (i + 1)) (hseq (i + 1)) (hseq (i + 2)) ≤
          α * S_b (hseq i) (hseq i) (hseq (i + 1)) + α ^ (i + 1) :=
      fun i ↦ (Classical.choose_spec (hnext i (step i).1.1 (step i).1.2 (step i).2)).2
    have hbound := nadler_step_bound (a := fun i ↦ S_b (hseq i) (hseq i) (hseq (i + 1)))
      hαpos.le hstep_ineq
    let r₁ : ℝ := (α + 1) / 2
    have hαr₁ : α < r₁ := by change α < (α + 1) / 2; linarith
    have hr₁_nonneg : 0 ≤ r₁ := by change 0 ≤ (α + 1) / 2; linarith
    have hr₁_lt_one : r₁ < 1 := by change (α + 1) / 2 < 1; linarith
    rcases natCast_mul_pow_le_const_mul_pow hαpos.le hαr₁ with ⟨M, hM0, hM⟩
    let C : ℝ := S_b (hseq 0) (hseq 0) (hseq 1) + M
    have hC0 : 0 ≤ C := add_nonneg (hS.isSbMetric.nonneg _ _ _) hM0
    have hgeom : ∀ i : ℕ, S_b (hseq i) (hseq i) (hseq (i + 1)) ≤ C * r₁ ^ i := by
      intro i
      have hpow : α ^ i ≤ r₁ ^ i := pow_le_pow_left₀ hαpos.le hαr₁.le i
      have h0nn : 0 ≤ S_b (hseq 0) (hseq 0) (hseq 1) := hS.isSbMetric.nonneg _ _ _
      calc
        S_b (hseq i) (hseq i) (hseq (i + 1))
          ≤ α ^ i * S_b (hseq 0) (hseq 0) (hseq 1) + (i : ℝ) * α ^ i := hbound i
        _ ≤ r₁ ^ i * S_b (hseq 0) (hseq 0) (hseq 1) + M * r₁ ^ i :=
            add_le_add (mul_le_mul_of_nonneg_right hpow h0nn) (hM i)
        _ = C * r₁ ^ i := by ring
    have hcauchy : IsCauchySeq S_b hseq :=
      isCauchySeq_of_le_const_mul_pow hS hC0 hr₁_nonneg hr₁_lt_one hgeom
    rcases hcomp hseq hcauchy with ⟨z, hz⟩
    have hpt0 : ptSetDist S_b z (T z) = 0 := by
      refine le_antisymm ?_ (hS.isSbMetric.ptSetDist_nonneg hS.isSymmetric z (T z).nonempty)
      have hbound_n : ∀ n : ℕ, ptSetDist S_b z (T z) ≤
          2 * s * S_b (hseq (n + 1)) (hseq (n + 1)) z + s * α * S_b (hseq n) (hseq n) z := by
        intro n
        have htri := ptSetDist_le_two_mul_s_add_s_mul hS (T z) z (hseq (n + 1))
        have hpt_le : ptSetDist S_b (hseq (n + 1)) (T z) ≤
            hausdorffSbDist S_b (T (hseq n)) (T (hseq n)) (T z) := by
          have hle := (hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric
            (T (hseq n)).isClosedBoundedSet (T (hseq n)).isClosedBoundedSet
            (T z).isClosedBoundedSet).mp le_rfl
          exact hle.1 (hseq (n + 1)) (hmem n)
        have hstep_z : ptSetDist S_b (hseq (n + 1)) (T z) ≤ α * S_b (hseq n) (hseq n) z :=
          hpt_le.trans (hcontr (hseq n) z)
        have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
        nlinarith
      have hlim1 : Filter.Tendsto (fun n : ℕ ↦ 2 * s * S_b (hseq (n + 1)) (hseq (n + 1)) z)
          Filter.atTop (nhds 0) := by
        simpa using (hz.shift 1).const_mul (2 * s)
      have hlim2 : Filter.Tendsto (fun n : ℕ ↦ s * α * S_b (hseq n) (hseq n) z)
          Filter.atTop (nhds 0) := by
        simpa using hz.const_mul (s * α)
      have hlim : Filter.Tendsto
          (fun n : ℕ ↦ 2 * s * S_b (hseq (n + 1)) (hseq (n + 1)) z +
            s * α * S_b (hseq n) (hseq n) z) Filter.atTop (nhds 0) := by
        simpa using hlim1.add hlim2
      exact ge_of_tendsto' hlim hbound_n
    exact ⟨z, ((T z).isClosedBoundedSet.mem_iff_ptSetDist_eq_zero
      hS.isSbMetric hS.isSymmetric).mpr hpt0⟩

/-- Corollary of `theorem3_1` carrying the explicit sequential continuity hypothesis stated in
Theorem 3.1 of the source paper. -/
theorem theorem3_1_continuous [Nonempty H] {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) (hcomp : IsComplete S_b)
    (T : H → ClosedBoundedSubsets S_b)
    (_hcont : ∀ (x : ℕ → H) (l : H), ConvergesTo S_b x l →
      ConvergesTo (fun P Q R : ClosedBoundedSubsets S_b ↦ hausdorffSbDist S_b P Q R)
        (fun n ↦ T (x n)) (T l))
    {α : ℝ} (hα0 : 0 ≤ α) (hαs : α < 1 / s)
    (hcontr : ∀ h g : H, hausdorffSbDist S_b (T h) (T h) (T g) ≤ α * S_b h h g) :
    ∃ z : H, z ∈ T z :=
  theorem3_1 hS hcomp T hα0 hαs hcontr

end Theorem3_1

/-! ### Theorem 3.2: Kikkawa–Suzuki-Type Multi-Valued Fixed Point Theorem -/

section Theorem3_2

variable {H : Type*}

/-- The control function $\eta(r) = \frac{1}{s(2 + r)}$ appearing in Theorem 3.2. -/
noncomputable def suzukiEta (s r : ℝ) : ℝ :=
  1 / (s * (2 + r))

/-- Definitional unfolding of `suzukiEta`. -/
lemma suzukiEta_def (s r : ℝ) :
    suzukiEta s r = 1 / (s * (2 + r)) := rfl

/-- Evaluation of `suzukiEta`. -/
@[simp]
lemma suzukiEta_apply (s r : ℝ) :
    suzukiEta s r = 1 / (s * (2 + r)) := rfl

/-- For every $s > 0$, $r \mapsto \eta(r) = \frac{1}{s(2 + r)}$ is strictly decreasing on
$[0, \infty)$. -/
theorem suzukiEta_strictAntiOn {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (suzukiEta s) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [suzukiEta_apply, one_div]
  refine inv_strictAnti₀ (mul_pos hs (by linarith [Set.mem_Ici.mp hr₁])) ?_
  exact mul_lt_mul_of_pos_left (by linarith) hs

/-- For every $s > 0$, $\eta$ maps $[0, 1 / s)$ into $(1 / (2 s + 1), 1 / (2 s)]$. -/
theorem suzukiEta_mapsTo {s : ℝ} (hs : 0 < s) :
    Set.MapsTo (suzukiEta s) (Set.Ico 0 (1 / s))
      (Set.Ioc (1 / (2 * s + 1)) (1 / (2 * s))) := by
  intro r hr
  rcases hr with ⟨hr0, hrs⟩
  have hmul : s * r < 1 := (lt_div_iff₀' hs).mp hrs
  refine ⟨?_, ?_⟩
  · simp only [suzukiEta_apply, one_div]
    refine inv_strictAnti₀ (mul_pos hs (by linarith)) ?_
    have heq : s * (2 + r) = 2 * s + s * r := by ring
    linarith
  · simp only [suzukiEta_apply, one_div]
    refine inv_anti₀ (mul_pos (by norm_num) hs) ?_
    nlinarith

private lemma theorem3_2_aux_limit {s r C : ℝ} (hs : 1 ≤ s) (hr0 : 0 < r) (hr1 : r < 1)
    {a b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n)
    (hgeom : ∀ n, a n ≤ C * r ^ n)
    (hN : ∀ n, s * (2 + r) * b n < a n)
    (htri : ∀ n, a n ≤ s * (2 * b (n + 1) + b n)) :
    False := by
  have hspos : 0 < s := zero_lt_one.trans_le hs
  let ρ : ℝ := (1 + r) / 2
  have hρ_pos : 0 < ρ := by change 0 < (1 + r) / 2; linarith
  have hr_lt_ρ : r < ρ := by change r < (1 + r) / 2; linarith
  have hstep_b : ∀ n : ℕ, ρ * b n ≤ b (n + 1) := by
    intro n
    have hbn : s * (2 + r) * b n < s * (2 * b (n + 1) + b n) :=
      lt_of_lt_of_le (hN n) (htri n)
    change (1 + r) / 2 * b n ≤ b (n + 1)
    nlinarith
  have hb1_pos : 0 < b 1 := by
    have hb0_nonneg : 0 ≤ b 0 := hb0 0
    have hlt : s * (2 + r) * b 0 < s * (2 * b 1 + b 0) :=
      lt_of_lt_of_le (hN 0) (htri 0)
    have hmul1 : s * (1 + r) * b 0 < 2 * s * b 1 := by linarith
    have hmul2 : 0 ≤ s * (1 + r) * b 0 :=
      mul_nonneg (mul_nonneg hspos.le (by linarith)) hb0_nonneg
    nlinarith [hspos]
  have hb_lower : ∀ n : ℕ, b 1 * ρ ^ n ≤ b (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        b 1 * ρ ^ (n + 1) = ρ * (b 1 * ρ ^ n) := by ring
        _ ≤ ρ * b (n + 1) := mul_le_mul_of_nonneg_left ih hρ_pos.le
        _ ≤ b (n + 2) := hstep_b (n + 1)
  have hratio_nonneg : 0 ≤ r / ρ := div_nonneg hr0.le hρ_pos.le
  have hratio_lt_one : r / ρ < 1 := (div_lt_one hρ_pos).mpr hr_lt_ρ
  have hC_pos : 0 < C := by
    have h0 : 0 < a 0 := lt_of_le_of_lt
      (mul_nonneg (mul_nonneg hspos.le (by linarith)) (hb0 0)) (hN 0)
    have hle : a 0 ≤ C := by simpa using hgeom 0
    linarith
  have htendsto : Filter.Tendsto (fun n : ℕ ↦ C * (r / ρ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt_one).const_mul C
  have htarget : 0 < s * (2 + r) * b 1 :=
    mul_pos (mul_pos hspos (by linarith)) hb1_pos
  rcases Filter.eventually_atTop.mp ((tendsto_order.mp htendsto).2 _ htarget) with ⟨n, hn⟩
  have h1 : s * (2 + r) * (b 1 * ρ ^ n) ≤ s * (2 + r) * b (n + 1) :=
    mul_le_mul_of_nonneg_left (hb_lower n) (mul_nonneg hspos.le (by linarith))
  have h2 : s * (2 + r) * b (n + 1) < a (n + 1) := hN (n + 1)
  have h3 : a (n + 1) ≤ C * r ^ (n + 1) := hgeom (n + 1)
  have h4 : C * r ^ (n + 1) ≤ C * r ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ n)) hC_pos.le
  have h5 : s * (2 + r) * (b 1 * ρ ^ n) < C * r ^ n := by linarith
  have hρpow_pos : 0 < ρ ^ n := pow_pos hρ_pos n
  have h6 : s * (2 + r) * b 1 < C * (r / ρ) ^ n := by
    rw [div_pow, mul_div_assoc', lt_div_iff₀ hρpow_pos]
    calc
      s * (2 + r) * b 1 * ρ ^ n = s * (2 + r) * (b 1 * ρ ^ n) := by ring
      _ < C * r ^ n := h5
  linarith [hn n le_rfl]

/-- Theorem 3.2: if $(\mathcal{H}, S_b, s)$ is a nonempty complete symmetric
$S_b$-metric space, $\mathfrak{T} : \mathcal{H} \to \mathcal{CB}(\mathcal{H})$, and there exists
$r \in [0, 1)$ such that $\eta(r) D_b(h, \mathfrak{T} h) \le S_b(h, h, t)$ implies
$H_b(\mathfrak{T} h, \mathfrak{T} h, \mathfrak{T} t) \le r S_b(h, h, t)$ for all
$h, t \in \mathcal{H}$, then there exists $z \in \mathcal{H}$ such that $z \in \mathfrak{T} z$. -/
theorem theorem3_2 [Nonempty H] {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) (hcomp : IsComplete S_b)
    (T : H → ClosedBoundedSubsets S_b) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ h t : H,
      suzukiEta s r * ptSetDist S_b h (T h) ≤ S_b h h t →
        hausdorffSbDist S_b (T h) (T h) (T t) ≤ r * S_b h h t) :
    ∃ z : H, z ∈ T z := by
  have hs1 : 1 ≤ s := hS.isSbMetric.one_le
  have hspos : 0 < s := hS.isSbMetric.pos
  have heta_le_one : suzukiEta s r ≤ 1 := by
    rw [suzukiEta_apply, div_le_one (mul_pos hspos (by linarith))]
    nlinarith
  rcases hr0.eq_or_lt with rfl | hrpos
  · obtain ⟨u₀⟩ := ‹Nonempty H›
    rcases (T u₀).nonempty with ⟨u₁, hu₁⟩
    have hant : suzukiEta s 0 * ptSetDist S_b u₀ (T u₀) ≤ S_b u₀ u₀ u₁ := by
      have hpt : ptSetDist S_b u₀ (T u₀) ≤ S_b u₀ u₀ u₁ :=
        hS.isSbMetric.ptSetDist_le_of_mem hS.isSymmetric u₀ hu₁
      have hpt0 : 0 ≤ ptSetDist S_b u₀ (T u₀) :=
        hS.isSbMetric.ptSetDist_nonneg hS.isSymmetric u₀ (T u₀).nonempty
      nlinarith
    have h0 : hausdorffSbDist S_b (T u₀) (T u₀) (T u₁) ≤ 0 := by
      simpa using hcontr u₀ u₁ hant
    have hpt1 : ptSetDist S_b u₁ (T u₁) = 0 := by
      refine le_antisymm ?_ (hS.isSbMetric.ptSetDist_nonneg hS.isSymmetric u₁ (T u₁).nonempty)
      have hle := (hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric
        (T u₀).isClosedBoundedSet (T u₀).isClosedBoundedSet (T u₁).isClosedBoundedSet).mp h0
      exact hle.1 u₁ hu₁
    exact ⟨u₁, ((T u₁).isClosedBoundedSet.mem_iff_ptSetDist_eq_zero
      hS.isSbMetric hS.isSymmetric).mpr hpt1⟩
  · obtain ⟨u₀⟩ := ‹Nonempty H›
    rcases (T u₀).nonempty with ⟨u₁, hu₁⟩
    have hnext : ∀ (n : ℕ) (x y : H), y ∈ T x →
        ∃ w : H, w ∈ T y ∧ S_b y y w ≤ r * S_b x x y + r ^ (2 * n + 2) := by
      intro n x y hy
      have hant : suzukiEta s r * ptSetDist S_b x (T x) ≤ S_b x x y := by
        have hpt : ptSetDist S_b x (T x) ≤ S_b x x y :=
          hS.isSbMetric.ptSetDist_le_of_mem hS.isSymmetric x hy
        have hpt0 : 0 ≤ ptSetDist S_b x (T x) :=
          hS.isSbMetric.ptSetDist_nonneg hS.isSymmetric x (T x).nonempty
        nlinarith
      have hH := hcontr x y hant
      have hpt_y : ptSetDist S_b y (T y) ≤ r * S_b x x y := by
        have hle := (hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric
          (T x).isClosedBoundedSet (T x).isClosedBoundedSet (T y).isClosedBoundedSet).mp hH
        exact hle.1 y hy
      have hlt : ptSetDist S_b y (T y) < ptSetDist S_b y (T y) + r ^ (2 * n + 2) := by
        linarith [pow_pos hrpos (2 * n + 2)]
      rcases hS.isSbMetric.exists_lt_of_ptSetDist_lt hS.isSymmetric (T y).nonempty hlt with
        ⟨w, hw, hwy⟩
      exact ⟨w, hw, by linarith⟩
    let step : ℕ → {p : H × H // p.2 ∈ T p.1} :=
      Nat.rec ⟨(u₀, u₁), hu₁⟩ fun n ih ↦
        ⟨(ih.1.2, Classical.choose (hnext n ih.1.1 ih.1.2 ih.2)),
          (Classical.choose_spec (hnext n ih.1.1 ih.1.2 ih.2)).1⟩
    let useq : ℕ → H := fun n ↦ (step n).1.1
    have hmem : ∀ n : ℕ, useq (n + 1) ∈ T (useq n) := fun n ↦ (step n).2
    let a : ℕ → ℝ := fun n ↦ S_b (useq n) (useq n) (useq (n + 1))
    have ha0 : ∀ n : ℕ, 0 ≤ a n := fun n ↦ hS.isSbMetric.nonneg _ _ _
    have hastep : ∀ n : ℕ, a (n + 1) ≤ r * a n + r ^ (2 * n + 2) :=
      fun n ↦ (Classical.choose_spec (hnext n (step n).1.1 (step n).1.2 (step n).2)).2
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    let C : ℝ := a 0 + r / (1 - r)
    have hC0 : 0 ≤ C := add_nonneg (ha0 0) (div_nonneg hrpos.le h1r.le)
    have ha_geom : ∀ n : ℕ, a n ≤ C * r ^ n := by
      have hanti : ∀ n : ℕ, a n / r ^ n + r ^ (n + 1) / (1 - r) ≤ C := by
        intro n
        induction n with
        | zero => simp [C]
        | succ n ih =>
            have hstep' : a (n + 1) / r ^ (n + 1) + r ^ (n + 2) / (1 - r) ≤
                a n / r ^ n + r ^ (n + 1) / (1 - r) := by
              have hdiv : a (n + 1) / r ^ (n + 1) ≤ a n / r ^ n + r ^ (n + 1) := by
                rw [div_le_iff₀ (pow_pos hrpos (n + 1))]
                have hpow1 : r ^ (n + 1) = r * r ^ n := pow_succ' r n
                have hpow2 : r ^ (2 * n + 2) = r ^ (n + 1) * r ^ (n + 1) := by
                  rw [← pow_add]
                  ring_nf
                calc
                  a (n + 1) ≤ r * a n + r ^ (2 * n + 2) := hastep n
                  _ = (a n / r ^ n + r ^ (n + 1)) * r ^ (n + 1) := by
                      rw [hpow1, hpow2]
                      field_simp [(pow_pos hrpos n).ne', hrpos.ne']
                      ring
              have hrem : r ^ (n + 1) + r ^ (n + 2) / (1 - r) = r ^ (n + 1) / (1 - r) := by
                rw [pow_succ' r (n + 1)]
                field_simp [h1r.ne']
                ring
              linarith
            exact hstep'.trans ih
      intro n
      have h1 : a n / r ^ n ≤ C := by
        linarith [hanti n, div_nonneg (pow_pos hrpos (n + 1)).le h1r.le]
      exact (div_le_iff₀ (pow_pos hrpos n)).mp h1
    have hcauchy : IsCauchySeq S_b useq :=
      isCauchySeq_of_le_const_mul_pow hS hC0 hrpos.le hr1 ha_geom
    rcases hcomp useq hcauchy with ⟨z, hz⟩
    by_contra hnotmem
    have hpt_z_pos : 0 < ptSetDist S_b z (T z) := by
      refine lt_of_le_of_ne
        (hS.isSbMetric.ptSetDist_nonneg hS.isSymmetric z (T z).nonempty) fun h0 ↦ ?_
      exact hnotmem ⟨z, ((T z).isClosedBoundedSet.mem_iff_ptSetDist_eq_zero
        hS.isSbMetric hS.isSymmetric).mpr h0.symm⟩
    let b : ℕ → ℝ := fun n ↦ S_b (useq n) (useq n) z
    have hb0 : ∀ n : ℕ, 0 ≤ b n := fun n ↦ hS.isSbMetric.nonneg _ _ _
    have hnot_inf : ¬ ∀ N : ℕ,
        ∃ n ≥ N, suzukiEta s r * ptSetDist S_b (useq n) (T (useq n)) ≤ b n := by
      intro hinf
      have hlim1 : Filter.Tendsto (fun n : ℕ ↦ 2 * s * b (n + 1)) Filter.atTop (nhds 0) := by
        simpa [b] using (hz.shift 1).const_mul (2 * s)
      have hlim2 : Filter.Tendsto (fun n : ℕ ↦ s * r * b n) Filter.atTop (nhds 0) := by
        simpa [b] using hz.const_mul (s * r)
      have hlim := hlim1.add hlim2
      rw [zero_add] at hlim
      rcases Filter.eventually_atTop.mp
        ((tendsto_order.mp hlim).2 (ptSetDist S_b z (T z)) hpt_z_pos) with ⟨N₀, hN₀⟩
      rcases hinf N₀ with ⟨n, hn, hant⟩
      have hH := hcontr (useq n) z hant
      have hpt_n1 : ptSetDist S_b (useq (n + 1)) (T z) ≤ r * b n := by
        have hle := (hS.isSbMetric.hausdorffSbDist_le_iff hS.isSymmetric
          (T (useq n)).isClosedBoundedSet (T (useq n)).isClosedBoundedSet
          (T z).isClosedBoundedSet).mp hH
        exact hle.1 (useq (n + 1)) (hmem n)
      have htri := ptSetDist_le_two_mul_s_add_s_mul hS (T z) z (useq (n + 1))
      have hs0 : 0 ≤ s := hS.isSbMetric.b_nonneg
      have hlt := hN₀ n hn
      nlinarith
    push Not at hnot_inf
    rcases hnot_inf with ⟨N, hN⟩
    have hN_strict : ∀ k : ℕ, s * (2 + r) * b (N + k) < a (N + k) := by
      intro k
      have hlt := hN (N + k) (Nat.le_add_right N k)
      have hpt_le : ptSetDist S_b (useq (N + k)) (T (useq (N + k))) ≤ a (N + k) :=
        hS.isSbMetric.ptSetDist_le_of_mem hS.isSymmetric (useq (N + k)) (hmem (N + k))
      rw [suzukiEta_apply, one_div] at hlt
      have hpos : 0 < s * (2 + r) := mul_pos hspos (by linarith)
      exact ((lt_inv_mul_iff₀ hpos).mp hlt).trans_le hpt_le
    have htri_shift : ∀ k : ℕ, a (N + k) ≤ s * (2 * b (N + k + 1) + b (N + k)) := by
      intro k
      dsimp only [a, b]
      rw [hS.isSymmetric.apply (useq (N + k)) (useq (N + k + 1))]
      exact hS.isSbMetric.triangle_two (useq (N + k + 1)) z (useq (N + k))
    have hgeom_shift : ∀ k : ℕ, a (N + k) ≤ C * r ^ k := by
      intro k
      exact (ha_geom (N + k)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hrpos.le hr1.le (by omega)) hC0)
    exact theorem3_2_aux_limit hs1 hrpos hr1
      (fun k ↦ hb0 (N + k)) hgeom_shift hN_strict htri_shift

/-- Concluding Remark (lines 496–497): if $H_b(\mathfrak{T} h, \mathfrak{T} h, \mathfrak{T} t) \le
r S_b(h, h, t)$ holds unconditionally for all $h, t \in \mathcal{H}$ and some
$r \in [0, 1 / s)$, then Theorem 3.2 yields a fixed point of $\mathfrak{T}$. -/
theorem remark3_5_theorem3_1_of_theorem3_2 [Nonempty H] {s : ℝ} {S_b : H → H → H → ℝ}
    (hS : IsSymmetricSbMetricSpace s S_b) (hcomp : IsComplete S_b)
    (T : H → ClosedBoundedSubsets S_b) {r : ℝ} (hr0 : 0 ≤ r) (hrs : r < 1 / s)
    (hcontr : ∀ h t : H, hausdorffSbDist S_b (T h) (T h) (T t) ≤ r * S_b h h t) :
    ∃ z : H, z ∈ T z :=
  theorem3_2 hS hcomp T hr0
    (lt_of_lt_of_le hrs (div_le_self zero_le_one hS.isSbMetric.one_le))
    (fun h t _ ↦ hcontr h t)

end Theorem3_2

end Papers.arxiv_2303_02619
