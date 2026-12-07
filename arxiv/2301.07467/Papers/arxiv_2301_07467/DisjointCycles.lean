module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Gao, Hong Liu, "Many
   Hamiltonian subsets in large graphs with given density", arXiv:2301.07467
   (arXiv:2301.07467v1), https://arxiv.org/abs/2301.07467,
   DOI: https://doi.org/10.1017/s0963548323000317. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2301_07467.SublinearExpander

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Many Vertex-Disjoint Polylogarithmic Cycles in Sublinear Expanders (`arXiv:2301.07467v1`)

This module formalizes under standard Lean axioms Step 1 of the wheel construction from
`arXiv:2301.07467v1`: every `(ε₁, 15)`-sublinear expander `H` with `0 < ε₁ < 1` on `n ≥ N₀(ε₁)`
vertices contains at least `t = n / p ^ 10` pairwise vertex-disjoint simple cycles whose lengths
all lie in `[p ^ 5, p ^ 6]`, where `p = (20 / ε₁) * log n`.

The proof proceeds in four modular stages:
1. **Asymptotic threshold (`exists_disjointCycles_threshold`)**: using `(log x) ^ 10 / x → 0` as
   `x → ∞`, establishes a single threshold `N₀(ε₁) ≥ 60` satisfying all polylogarithmic size,
   diameter, and forbidden-set inequalities needed throughout the argument.
2. **Walk and minimal-subpath combinatorics**: proves simple-path concatenation across a unique
   junction vertex, cycle closure from two internally disjoint paths, and inductive extraction of
   minimal `A`–`B` subpaths with no internal vertices in `A ∪ B`.
3. **Bounded-diameter clusters and iterative bridge lengthening**: extracts connected clusters of
   cardinality `⌈n / p ^ 2⌉₊` and internal path diameter at most `⌊p ^ 3⌋₊` avoiding forbidden
   sets, iteratively lengthens a simple bridge path between two disjoint clusters in increments of
   `[1, 2 * ⌊p ^ 3⌋₊]` until its length reaches `[p ^ 5, p ^ 5 + 2 * ⌊p ^ 3⌋₊]`, and closes it via
   a second avoidant path into a simple cycle of length in `[p ^ 5, p ^ 6]`.
4. **Inductive family construction (`exists_disjoint_cycles_ceil`, `exists_many_disjoint_cycles`)**:
   iterates single-cycle extraction `⌈t⌉₊` times while bounding the union `W` of previously chosen
   cycle supports by `#W ≤ n / p ^ 4`.

## Main declarations

- `Papers.«arxiv-2301.07467».exists_disjoint_cycles_ceil`
- `Papers.«arxiv-2301.07467».exists_many_disjoint_cycles`

## Source correspondence

- Section 3, Step 1 (`main.tex`, `arXiv:2301.07467v1`, lines 342–549, Proposition 3.1
  `\label{prop:manydisjcycles}` and Figure 2): `exists_disjoint_cycles_ceil`,
  `exists_many_disjoint_cycles`.
-/

public section

open Filter Finset Function SimpleGraph
open scoped BigOperators Topology

namespace Papers.arxiv_2301_07467

/-! ### 1. Asymptotic Parameter Threshold -/

section ParameterThreshold

private lemma four_lt_log_of_sixty_le {n : ℝ} (hn : 60 ≤ n) : 4 < Real.log n := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
  linarith [pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide : 4 ≠ 0),
    show (2.72 : ℝ) ^ 4 < 60 by norm_num]

private lemma poly_p_bounds {p : ℝ} (hp : 20 ≤ p) :
    3 ≤ p ^ 5 ∧ p ^ 5 + 6 * p ^ 3 ≤ p ^ 6 ∧ p ^ 5 + 2 * p ^ 3 + 2 ≤ 2 * p ^ 5 := by
  have hp_pos : 0 < p := by linarith
  have hp3_ge : (8000 : ℝ) ≤ p ^ 3 := by
    calc (8000 : ℝ) = 20 ^ 3 := by norm_num
      _ ≤ p ^ 3 := pow_le_pow_left₀ (by norm_num) hp 3
  have hp2_ge : (400 : ℝ) ≤ p ^ 2 := by nlinarith
  have hp5_ge : (3200000 : ℝ) ≤ p ^ 5 := by
    calc (3200000 : ℝ) = 400 * 8000 := by norm_num
      _ ≤ p ^ 2 * p ^ 3 := mul_le_mul hp2_ge hp3_ge (by norm_num) (by positivity)
      _ = p ^ 5 := by ring
  refine ⟨by linarith, ?_, ?_⟩
  · have hdiff : 6 * p ^ 3 ≤ p ^ 5 * (p - 1) := by
      calc 6 * p ^ 3 ≤ 400 * p ^ 3 * 19 := by linarith
        _ ≤ p ^ 2 * p ^ 3 * (p - 1) := by
          have h1 : 400 * p ^ 3 ≤ p ^ 2 * p ^ 3 :=
            mul_le_mul_of_nonneg_right hp2_ge (by positivity)
          exact mul_le_mul h1 (by linarith) (by norm_num) (by positivity)
        _ = p ^ 5 * (p - 1) := by ring
    linarith [show p ^ 5 + p ^ 5 * (p - 1) = p ^ 6 by ring]
  · have h2p3 : 2 * p ^ 3 + 2 ≤ 3 * p ^ 3 := by linarith
    have h3p3 : 3 * p ^ 3 ≤ p ^ 2 * p ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show p ^ 2 * p ^ 3 = p ^ 5 by ring]

private lemma ball_diam_le_p_cube {ε₁ n : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) (hn : 60 ≤ n) :
    let p : ℝ := (20 / ε₁) * Real.log n
    (40 / ε₁) * (Real.log n) ^ 3 ≤ p ^ 3 := by
  intro p
  have hlog : 0 < Real.log n := lt_trans (by norm_num) (four_lt_log_of_sixty_le hn)
  have hε_cube : ε₁ ^ 3 ≤ ε₁ := by
    have hsq : ε₁ ^ 2 ≤ 1 := by nlinarith
    calc ε₁ ^ 3 = ε₁ ^ 2 * ε₁ := by ring
      _ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right hsq hε₀.le
      _ = ε₁ := one_mul ε₁
  have hcoeff : 40 / ε₁ ≤ 8000 / ε₁ ^ 3 := by
    calc 40 / ε₁ ≤ 8000 / ε₁ :=
          div_le_div_of_nonneg_right (by norm_num) hε₀.le
      _ ≤ 8000 / ε₁ ^ 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hε_cube
  calc (40 / ε₁) * (Real.log n) ^ 3
      ≤ (8000 / ε₁ ^ 3) * (Real.log n) ^ 3 :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = p ^ 3 := by dsimp [p]; ring

private lemma cluster_forbidden_bound {ε₁ n : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) (hn : 60 ≤ n)
    (hlog7 : ((20 / ε₁) ^ 5 + 4) * (Real.log n) ^ 7 ≤ (17 * ε₁ / 400) * n) :
    let p : ℝ := (20 / ε₁) * Real.log n
    let m₀ : ℕ := ⌈n / p ^ 2⌉₊
    (n / p ^ 4) + 2 * (m₀ : ℝ) + p ^ 5 + 2 ≤ ε₁ * n / (20 * (Real.log n) ^ 2) := by
  intro p m₀
  have hlog4 : 4 < Real.log n := four_lt_log_of_sixty_le hn
  have hlog_pos : 0 < Real.log n := by linarith
  have hp_ge20 : 20 ≤ p := by
    dsimp [p]
    have h20 : 20 ≤ 20 / ε₁ := (le_div_iff₀ hε₀).mpr (by linarith)
    nlinarith
  have hp2_ge1 : 1 ≤ p ^ 2 := by nlinarith
  have hnp4_le : n / p ^ 4 ≤ n / p ^ 2 := by
    rw [show p ^ 4 = p ^ 2 * p ^ 2 by ring, ← div_div]
    exact div_le_self (by positivity) hp2_ge1
  have hm₀_le : (m₀ : ℝ) ≤ n / p ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hnp2_le : n / p ^ 2 ≤ (ε₁ / 400) * (n / (Real.log n) ^ 2) := by
    have hnp2_eq : n / p ^ 2 = (ε₁ ^ 2 / 400) * (n / (Real.log n) ^ 2) := by
      dsimp [p]; field_simp [hε₀.ne', hlog_pos.ne']; ring
    rw [hnp2_eq]
    have hε2 : ε₁ ^ 2 ≤ ε₁ := by nlinarith
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hp5_add4 : p ^ 5 + 4 ≤ (17 * ε₁ / 400) * (n / (Real.log n) ^ 2) := by
    have hlog5_ge1 : 1 ≤ (Real.log n) ^ 5 := one_le_pow₀ (by linarith)
    have h1 : p ^ 5 + 4 ≤ ((20 / ε₁) ^ 5 + 4) * (Real.log n) ^ 5 := by
      have hp5_eq : p ^ 5 = (20 / ε₁) ^ 5 * (Real.log n) ^ 5 := by dsimp [p]; ring
      nlinarith
    have h2 : ((20 / ε₁) ^ 5 + 4) * (Real.log n) ^ 5 ≤
        (17 * ε₁ / 400) * (n / (Real.log n) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      linarith [show ((20 / ε₁) ^ 5 + 4) * (Real.log n) ^ 5 * (Real.log n) ^ 2 =
        ((20 / ε₁) ^ 5 + 4) * (Real.log n) ^ 7 by ring]
    exact h1.trans h2
  have hrhs_eq : (3 * (ε₁ / 400) + 17 * ε₁ / 400) * (n / (Real.log n) ^ 2) =
      ε₁ * n / (20 * (Real.log n) ^ 2) := by ring
  linarith

private lemma short_path_forbidden_bound {ε₁ n : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) (hn : 60 ≤ n)
    (hm₀_lo : 8 ≤ (⌈n / ((20 / ε₁) * Real.log n) ^ 2⌉₊ : ℝ))
    (hm₀_hi : (⌈n / ((20 / ε₁) * Real.log n) ^ 2⌉₊ : ℝ) ≤ n)
    (hlog9 : 2 * (20 / ε₁) ^ 5 * (Real.log n) ^ 9 ≤ (99 * ε₁ ^ 3 / 160000) * n) :
    let p : ℝ := (20 / ε₁) * Real.log n
    let m₀ : ℕ := ⌈n / p ^ 2⌉₊
    (n / p ^ 4) + p ^ 5 + 2 * p ^ 3 + 2 ≤
      (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ) := by
  intro p m₀
  have hlog4 : 4 < Real.log n := four_lt_log_of_sixty_le hn
  have hlog_pos : 0 < Real.log n := by linarith
  have hp_ge20 : 20 ≤ p := by
    dsimp [p]
    have h20 : 20 ≤ 20 / ε₁ := (le_div_iff₀ hε₀).mpr (by linarith)
    nlinarith
  have hp_poly := (poly_p_bounds hp_ge20).2.2
  have hp5_term : 2 * p ^ 5 ≤ (99 * ε₁ ^ 3 / 160000) * (n / (Real.log n) ^ 4) := by
    have hp5_eq : 2 * p ^ 5 = 2 * (20 / ε₁) ^ 5 * (Real.log n) ^ 5 := by dsimp [p]; ring
    rw [hp5_eq, mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith [show 2 * (20 / ε₁) ^ 5 * (Real.log n) ^ 5 * (Real.log n) ^ 4 =
      2 * (20 / ε₁) ^ 5 * (Real.log n) ^ 9 by ring]
  have hnp4_term : n / p ^ 4 ≤ (ε₁ ^ 3 / 160000) * (n / (Real.log n) ^ 4) := by
    have hnp4_eq : n / p ^ 4 = (ε₁ ^ 4 / 160000) * (n / (Real.log n) ^ 4) := by
      dsimp [p]; field_simp [hε₀.ne', hlog_pos.ne']; ring
    rw [hnp4_eq]
    have hε4 : ε₁ ^ 4 ≤ ε₁ ^ 3 := by
      calc ε₁ ^ 4 = ε₁ ^ 3 * ε₁ := by ring
        _ ≤ ε₁ ^ 3 * 1 := mul_le_mul_of_nonneg_left hε₁.le (by positivity)
        _ = ε₁ ^ 3 := mul_one _
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have heps_ge : ε₁ / (Real.log n) ^ 2 ≤ sublinearEps (m₀ : ℝ) ε₁ 15 := by
    change 8 ≤ (m₀ : ℝ) at hm₀_lo
    change (m₀ : ℝ) ≤ n at hm₀_hi
    rw [sublinearEps_of_ge (by linarith), show 15 * (m₀ : ℝ) / 15 = (m₀ : ℝ) by ring]
    have hlog_m₀_pos : 0 < Real.log (m₀ : ℝ) := Real.log_pos (by linarith)
    have hsq_le : (Real.log (m₀ : ℝ)) ^ 2 ≤ (Real.log n) ^ 2 :=
      pow_le_pow_left₀ hlog_m₀_pos.le (Real.log_le_log (by linarith) hm₀_hi) 2
    exact div_le_div_of_nonneg_left hε₀.le (by positivity) hsq_le
  have hm₀_ge_np2 : n / p ^ 2 ≤ (m₀ : ℝ) := Nat.le_ceil _
  have hrhs_ge : (ε₁ ^ 3 / 1600) * (n / (Real.log n) ^ 4) ≤
      (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ) := by
    have hid : (ε₁ ^ 3 / 1600) * (n / (Real.log n) ^ 4) =
        (1 / 4) * (ε₁ / (Real.log n) ^ 2) * (n / p ^ 2) := by
      dsimp [p]; field_simp [hε₀.ne', hlog_pos.ne']; ring
    rw [hid]
    have h1 : (1 / 4) * (ε₁ / (Real.log n) ^ 2) ≤ (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 :=
      mul_le_mul_of_nonneg_left heps_ge (by norm_num)
    exact mul_le_mul h1 hm₀_ge_np2 (by positivity)
      (mul_nonneg (by norm_num) (sublinearEps_nonneg hε₀.le))
  linarith

/-- Single asymptotic threshold `N₀(ε₁)` simultaneously validating all parameter bounds in the
disjoint-cycles argument for every `N ≥ N₀`. -/
private theorem exists_disjointCycles_threshold {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, 60 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let n : ℝ := N
      let p : ℝ := (20 / ε₁) * Real.log n
      let t : ℝ := n / p ^ 10
      let m₀ : ℕ := ⌈n / p ^ 2⌉₊
      1 ≤ t ∧
      20 ≤ p ∧
      3 ≤ p ^ 5 ∧
      p ^ 5 + 6 * p ^ 3 ≤ p ^ 6 ∧
      (40 / ε₁) * (Real.log n) ^ 3 ≤ p ^ 3 ∧
      1 ≤ m₀ ∧
      8 ≤ (m₀ : ℝ) ∧
      (m₀ : ℝ) ≤ n / 10 ∧
      (n / p ^ 4) + 2 * (m₀ : ℝ) + p ^ 5 + 2 ≤ ε₁ * n / (20 * (Real.log n) ^ 2) ∧
      (n / p ^ 4) + p ^ 5 + 2 * p ^ 3 + 2 ≤
        (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ) := by
  let δ₁ : ℝ := ε₁ ^ 2 / 4000
  let δ₂ : ℝ := (17 * ε₁ / 400) / ((20 / ε₁) ^ 5 + 4)
  let δ₃ : ℝ := (99 * ε₁ ^ 3 / 160000) / (2 * (20 / ε₁) ^ 5)
  let δ₄ : ℝ := 1 / (20 / ε₁) ^ 10
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ₁ : 0 < δ₁ := by positivity
  have hδ₂ : 0 < δ₂ := by positivity
  have hδ₃ : 0 < δ₃ := by positivity
  have hδ₄ : 0 < δ₄ := by positivity
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  have htend : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 10 / (N : ℝ)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 10 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 10 one_ne_zero
    exact hreal.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 δ hδ)
  refine ⟨max 60 N₁, le_max_left 60 N₁, fun N hN ↦ ?_⟩
  have hn60_nat : 60 ≤ N := (le_max_left 60 N₁).trans hN
  have hN₁_le : N₁ ≤ N := (le_max_right 60 N₁).trans hN
  intro n p t m₀
  have hn60 : (60 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn60_nat
  have hn_pos : 0 < n := by linarith
  have hlog4 : 4 < Real.log n := four_lt_log_of_sixty_le hn60
  have hlog1 : 1 ≤ Real.log n := by linarith
  have hp20 : 20 ≤ p := by
    dsimp [p]
    have h20 : 20 ≤ 20 / ε₁ := (le_div_iff₀ hε₀).mpr (by linarith)
    nlinarith
  have hdiv_lt : (Real.log n) ^ 10 / n < δ := hN₁ N hN₁_le
  have hlog10_lt : (Real.log n) ^ 10 < δ * n := (div_lt_iff₀ hn_pos).mp hdiv_lt
  have hpow_le : ∀ k ≤ 10, (Real.log n) ^ k ≤ δ * n := fun k hk ↦
    (pow_le_pow_right₀ hlog1 hk).trans hlog10_lt.le
  have hδ_le₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le₃ : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le₄ : δ ≤ δ₄ := (min_le_right _ _).trans (min_le_right _ _)
  have ht_ge1 : 1 ≤ t := by
    dsimp [t]
    rw [one_le_div (by positivity)]
    calc p ^ 10 = (20 / ε₁) ^ 10 * (Real.log n) ^ 10 := by dsimp [p]; ring
      _ ≤ (20 / ε₁) ^ 10 * (δ * n) :=
          mul_le_mul_of_nonneg_left (hpow_le 10 le_rfl) (by positivity)
      _ ≤ (20 / ε₁) ^ 10 * (δ₄ * n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_le₄ hn_pos.le) (by positivity)
      _ = n := by dsimp [δ₄]; field_simp [hε₀.ne']
  have hnp2_ge10 : 10 ≤ n / p ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc 10 * p ^ 2 = (4000 / ε₁ ^ 2) * (Real.log n) ^ 2 := by dsimp [p]; ring
      _ ≤ (4000 / ε₁ ^ 2) * (δ * n) :=
          mul_le_mul_of_nonneg_left (hpow_le 2 (by omega)) (by positivity)
      _ ≤ (4000 / ε₁ ^ 2) * (δ₁ * n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_le₁ hn_pos.le) (by positivity)
      _ = n := by dsimp [δ₁]; field_simp [hε₀.ne']
  have hm₀_ge8 : 8 ≤ (m₀ : ℝ) := le_trans (by norm_num) (hnp2_ge10.trans (Nat.le_ceil _))
  have hm₀_ge1 : 1 ≤ m₀ := by
    by_contra! h0
    have hm0 : (m₀ : ℝ) = 0 := by simp [Nat.lt_one_iff.mp h0]
    linarith
  have hm₀_le_n10 : (m₀ : ℝ) ≤ n / 10 := by
    have hm₀_lt : (m₀ : ℝ) ≤ n / p ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hp2_ge400 : (400 : ℝ) ≤ p ^ 2 := by nlinarith
    have hnp2_le400 : n / p ^ 2 ≤ n / 400 :=
      div_le_div_of_nonneg_left hn_pos.le (by norm_num) hp2_ge400
    linarith
  have hlog7_bound : ((20 / ε₁) ^ 5 + 4) * (Real.log n) ^ 7 ≤ (17 * ε₁ / 400) * n := by
    calc ((20 / ε₁) ^ 5 + 4) * (Real.log n) ^ 7
        ≤ ((20 / ε₁) ^ 5 + 4) * (δ * n) :=
          mul_le_mul_of_nonneg_left (hpow_le 7 (by omega)) (by positivity)
      _ ≤ ((20 / ε₁) ^ 5 + 4) * (δ₂ * n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_le₂ hn_pos.le) (by positivity)
      _ = (17 * ε₁ / 400) * n := by
          dsimp [δ₂]
          have hden : (20 / ε₁) ^ 5 + 4 ≠ 0 := by positivity
          field_simp [hden]
  have hlog9_bound : 2 * (20 / ε₁) ^ 5 * (Real.log n) ^ 9 ≤ (99 * ε₁ ^ 3 / 160000) * n := by
    calc 2 * (20 / ε₁) ^ 5 * (Real.log n) ^ 9
        ≤ 2 * (20 / ε₁) ^ 5 * (δ * n) :=
          mul_le_mul_of_nonneg_left (hpow_le 9 (by omega)) (by positivity)
      _ ≤ 2 * (20 / ε₁) ^ 5 * (δ₃ * n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_le₃ hn_pos.le) (by positivity)
      _ = (99 * ε₁ ^ 3 / 160000) * n := by
          dsimp [δ₃]
          have hden : 2 * (20 / ε₁) ^ 5 ≠ 0 := by positivity
          field_simp [hden]
  have hp_poly := poly_p_bounds hp20
  exact ⟨ht_ge1, hp20, hp_poly.1, hp_poly.2.1, ball_diam_le_p_cube hε₀ hε₁ hn60,
    hm₀_ge1, hm₀_ge8, hm₀_le_n10,
    cluster_forbidden_bound hε₀ hε₁ hn60 hlog7_bound,
    short_path_forbidden_bound hε₀ hε₁ hn60 hm₀_ge8 (by linarith) hlog9_bound⟩

end ParameterThreshold

/-! ### 2. Walk, Minimal-Subpath, and Cycle-Closing Combinatorics -/

section WalkCombinatorics

variable {V : Type*}

private lemma walk_support_eq_cons {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support = u :: p.support.tail := by
  cases p <;> rfl

private lemma mem_support_reverse_iff {G : SimpleGraph V} {u v z : V} {p : G.Walk u v} :
    z ∈ p.reverse.support ↔ z ∈ p.support := by
  simp [Walk.support_reverse]

private lemma mem_support_append {G : SimpleGraph V} {u v w z : V}
    {p : G.Walk u v} {q : G.Walk v w} :
    z ∈ (p.append q).support ↔ z ∈ p.support ∨ z ∈ q.support :=
  Walk.mem_support_append_iff p q

/-- The number of distinct vertices in the support of a simple cycle is at most its length. -/
private lemma card_toFinset_support_le_length_of_isCycle [DecidableEq V] {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    #(c.support.toFinset) ≤ c.length := by
  cases c with
  | nil => cases hc.not_nil Walk.Nil.nil
  | cons _ q =>
    simp only [Walk.support_cons, List.toFinset_cons,
      Finset.insert_eq_of_mem (List.mem_toFinset.mpr q.end_mem_support), Walk.length_cons]
    exact (List.toFinset_card_le q.support).trans_eq q.length_support

/-- Concatenating two simple paths that share only their junction vertex yields a simple path. -/
private lemma isPath_append_of_unique_common {G : SimpleGraph V} {a b c : V}
    {p₁ : G.Walk a b} {p₂ : G.Walk b c} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = b) :
    (p₁.append p₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  have hp₂_cons : p₂.support = b :: p₂.support.tail := walk_support_eq_cons p₂
  have hp₂_nodup : (b :: p₂.support.tail).Nodup := hp₂_cons ▸ hp₂.support_nodup
  obtain ⟨hb_not_tail, htail_nodup⟩ := List.nodup_cons.mp hp₂_nodup
  refine ⟨hp₁.support_nodup, htail_nodup, fun z hz₁ hz₂ ↦ ?_⟩
  have hzb : z = b := hinter z hz₁ (List.mem_of_mem_tail hz₂)
  exact hb_not_tail (hzb ▸ hz₂)

/-- Closing two internally disjoint simple paths `p₁, p₂ : G.Walk a b` (with `1 < p₁.length`)
via `p₁.append p₂.reverse` produces a simple cycle. -/
private lemma isCycle_append_reverse_of_internally_disjoint {G : SimpleGraph V} {a b : V}
    {p₁ p₂ : G.Walk a b} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) (hlen₁ : 1 < p₁.length)
    (hinter : ∀ z, z ∈ p₁.support → z ∈ p₂.support → z = a ∨ z = b) :
    (p₁.append p₂.reverse).IsCycle := by
  have hp₂_rev : p₂.reverse.IsPath := hp₂.reverse
  refine hp₁.isCycle_append hp₂_rev (fun z hz₁ hz₂ ↦ ?_) (Or.inl hlen₁)
  have ha_not : a ∉ p₁.support.tail :=
    (List.nodup_cons.mp (walk_support_eq_cons p₁ ▸ hp₁.support_nodup)).1
  have hb_not : b ∉ p₂.reverse.support.tail :=
    (List.nodup_cons.mp (walk_support_eq_cons p₂.reverse ▸ hp₂_rev.support_nodup)).1
  have hz_mem₁ : z ∈ p₁.support := List.mem_of_mem_tail hz₁
  have hz_mem₂ : z ∈ p₂.support :=
    mem_support_reverse_iff.mp (List.mem_of_mem_tail hz₂)
  rcases hinter z hz_mem₁ hz_mem₂ with rfl | rfl
  · exact ha_not hz₁
  · exact hb_not hz₂

/-- Prefix of a simple path `P : G.Walk a₀ b₀` (`b₀ ∈ B`) stopping at the first vertex in `B`. -/
private lemma exists_first_hit_subpath {G : SimpleGraph V} {B : Finset V} {a₀ b₀ : V}
    (P : G.Walk a₀ b₀) : P.IsPath → b₀ ∈ B →
    ∃ (b : V) (Q : G.Walk a₀ b),
      b ∈ B ∧ Q.IsPath ∧ Q.support ⊆ P.support ∧ Q.length ≤ P.length ∧
      ∀ z ∈ Q.support, z ∈ B → z = b := by
  induction P with
  | @nil u =>
    intro _ huB
    exact ⟨u, .nil, huB, Walk.IsPath.nil, List.Subset.refl _, le_rfl,
      fun z hz _ ↦ by simpa using hz⟩
  | @cons u w _ hadj P_tail ih =>
    intro hP hb₀
    by_cases huB : u ∈ B
    · refine ⟨u, .nil, huB, Walk.IsPath.nil, ?_, Nat.zero_le _, fun z hz _ ↦ by simpa using hz⟩
      intro z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact Walk.start_mem_support _
    · obtain ⟨hP_tail, hu_not_tail⟩ := (Walk.cons_isPath_iff hadj P_tail).mp hP
      obtain ⟨b, Q_tail, hbB, hQ_path, hQ_sub, hQ_len, hQ_hit⟩ := ih hP_tail hb₀
      refine ⟨b, .cons hadj Q_tail, hbB,
        (Walk.cons_isPath_iff hadj Q_tail).mpr ⟨hQ_path, fun h ↦ hu_not_tail (hQ_sub h)⟩,
        List.cons_subset_cons u hQ_sub, Nat.succ_le_succ hQ_len, fun z hz hzB ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz_tail
      · exact absurd hzB huB
      · exact hQ_hit z hz_tail hzB

/-- Given a simple path `P : G.Walk a₀ b₀` between disjoint vertex sets `A` and `B`, extracts a
simple subpath `Q : G.Walk a b` with `a ∈ A`, `b ∈ B`, `1 ≤ Q.length ≤ P.length`,
`Q.support ⊆ P.support`, and no internal vertices in `A ∪ B`. -/
private lemma exists_minimal_subpath_between {G : SimpleGraph V} {A B : Finset V} {a₀ b₀ : V}
    (P : G.Walk a₀ b₀) (hP : P.IsPath) (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hAB : Disjoint A B) :
    ∃ (a b : V) (Q : G.Walk a b),
      a ∈ A ∧ b ∈ B ∧ Q.IsPath ∧ Q.support ⊆ P.support ∧
      1 ≤ Q.length ∧ Q.length ≤ P.length ∧
      (∀ z ∈ Q.support, z ∈ A → z = a) ∧
      (∀ z ∈ Q.support, z ∈ B → z = b) := by
  obtain ⟨b, P₁, hbB, hP₁_path, hP₁_sub, hP₁_len, hP₁_B⟩ :=
    exists_first_hit_subpath P hP hb₀
  obtain ⟨a, Q_rev, haA, hQrev_path, hQrev_sub, hQrev_len, hQrev_A⟩ :=
    exists_first_hit_subpath P₁.reverse hP₁_path.reverse ha₀
  let Q : G.Walk a b := Q_rev.reverse
  have hQ_mem_P₁ : ∀ z ∈ Q.support, z ∈ P₁.support := fun z hz ↦
    mem_support_reverse_iff.mp (hQrev_sub (mem_support_reverse_iff.mp hz))
  have hab_ne : a ≠ b := fun h ↦ Finset.disjoint_left.mp hAB haA (h ▸ hbB)
  have hQ_len_pos : 1 ≤ Q.length := by
    cases Q with
    | nil => exact absurd rfl hab_ne
    | cons _ _ => exact Nat.succ_pos _
  have hQ_len_le : Q.length ≤ P.length := by
    calc Q.length = Q_rev.length := Walk.length_reverse Q_rev
      _ ≤ P₁.reverse.length := hQrev_len
      _ = P₁.length := Walk.length_reverse P₁
      _ ≤ P.length := hP₁_len
  refine ⟨a, b, Q, haA, hbB, hQrev_path.reverse,
    fun z hz ↦ hP₁_sub (hQ_mem_P₁ z hz), hQ_len_pos, hQ_len_le,
    fun z hz hzA ↦ hQrev_A z (mem_support_reverse_iff.mp hz) hzA,
    fun z hz hzB ↦ hP₁_B z (hQ_mem_P₁ z hz) hzB⟩

end WalkCombinatorics

/-! ### 3. Bounded-Diameter Clusters and Minimal Avoidant Bridges -/

section ClustersAndAvoidantPaths

variable {V : Type*}

/-- A vertex subset `D : Finset V` of cardinality `m₀` in which every pair of vertices is joined
by a simple path inside `D` of length at most `L`. -/
private def IsCluster (H : SimpleGraph V) (m₀ L : ℕ) (D : Finset V) : Prop :=
  #D = m₀ ∧ ∀ a ∈ D, ∀ b ∈ D, ∃ R : H.Walk a b,
    R.IsPath ∧ R.length ≤ L ∧ ∀ z ∈ R.support, z ∈ D

/-- Extracts a cluster `D` of cardinality `m₀` and internal path diameter at most `⌊p ^ 3⌋₊`
disjoint from a forbidden set `U` in an `(ε₁, 15)`-sublinear expander. -/
private lemma exists_cluster_avoiding [Fintype V] {H : SimpleGraph V} {ε₁ : ℝ} {U : Finset V}
    {m₀ : ℕ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1) (hexp : IsSublinearExpander H ε₁ 15)
    (hn : 60 ≤ Fintype.card V)
    (hU : (#U : ℝ) ≤ ε₁ * (Fintype.card V : ℝ) / (20 * (Real.log (Fintype.card V : ℝ)) ^ 2))
    (hm₀_pos : 1 ≤ m₀) (hm₀_le : (m₀ : ℝ) ≤ (Fintype.card V : ℝ) / 10)
    (hdiam : (40 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 ≤
      ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3) :
    let p : ℝ := (20 / ε₁) * Real.log (Fintype.card V : ℝ)
    ∃ D : Finset V, Disjoint D U ∧ IsCluster H m₀ ⌊p ^ 3⌋₊ D := by
  classical
  intro p
  obtain ⟨v₀, r, hr_le, hball_card⟩ := exists_large_ball_induce_compl hε₀ hε₁ hexp hn hU
  let H' := H.induce (Uᶜ : Set V)
  have hm₀_ball : m₀ ≤ #(H'.metricBallFinset v₀ r) :=
    Nat.cast_le.mp (hm₀_le.trans hball_card)
  obtain ⟨T, hv₀T, _, hT_card, _, hT_rad⟩ :=
    exists_connected_subset_metricBallFinset H' v₀ r m₀ hm₀_pos hm₀_ball
  let D : Finset V := T.map (Function.Embedding.subtype _)
  have hDU : Disjoint D U := Finset.disjoint_left.mpr fun z hzD hzU ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hzD
    exact u.2 hzU
  refine ⟨D, hDU, (Finset.card_map _).trans hT_card, fun a haD b hbD ↦ ?_⟩
  obtain ⟨ua, huaT, rfl⟩ := Finset.mem_map.mp haD
  obtain ⟨ub, hubT, rfl⟩ := Finset.mem_map.mp hbD
  let H'' := H'.induce (T : Set (Uᶜ : Set V))
  have hwa : ∃ qa : H''.Walk ⟨v₀, hv₀T⟩ ⟨ua, huaT⟩, qa.length ≤ r := by
    have h := hT_rad ⟨ua, huaT⟩
    rwa [← SimpleGraph.mem_metricBall_iff, SimpleGraph.mem_metricBall_iff_exists_walk] at h
  have hwb : ∃ qb : H''.Walk ⟨v₀, hv₀T⟩ ⟨ub, hubT⟩, qb.length ≤ r := by
    have h := hT_rad ⟨ub, hubT⟩
    rwa [← SimpleGraph.mem_metricBall_iff, SimpleGraph.mem_metricBall_iff_exists_walk] at h
  obtain ⟨qa, hqa_len⟩ := hwa
  obtain ⟨qb, hqb_len⟩ := hwb
  let ι : H'' →g H := ⟨fun x ↦ x.1.1, fun hadj ↦ hadj⟩
  let w_raw : H.Walk ua.1 ub.1 := (qa.reverse.append qb).map ι
  let R : H.Walk ua.1 ub.1 := w_raw.bypass
  have hR_len_2r : R.length ≤ 2 * r := by
    calc R.length ≤ w_raw.length := w_raw.length_bypass_le_length
      _ = qa.length + qb.length := by
          simp [w_raw, Walk.length_map, Walk.length_append, Walk.length_reverse]
      _ ≤ 2 * r := by omega
  have hp3_nonneg : 0 ≤ p ^ 3 := by
    have h4 : 4 < Real.log (Fintype.card V : ℝ) :=
      four_lt_log_of_sixty_le (Nat.ofNat_le_cast.mpr hn)
    have hp_pos : 0 < p := by dsimp [p]; positivity
    positivity
  have hR_le_floor : R.length ≤ ⌊p ^ 3⌋₊ := by
    refine Nat.le_floor ?_
    have hcast : (R.length : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hR_len_2r
    have h2r : 2 * (r : ℝ) ≤ (40 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 := by
      calc 2 * (r : ℝ) ≤ 2 * ((20 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left hr_le (by norm_num)
        _ = (40 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 := by ring
    exact hcast.trans (h2r.trans hdiam)
  have hR_mem_D : ∀ z ∈ R.support, z ∈ D := fun z hz ↦ by
    have hz_raw : z ∈ w_raw.support := w_raw.support_bypass_subset_support hz
    rw [Walk.support_map, List.mem_map] at hz_raw
    obtain ⟨x, _, rfl⟩ := hz_raw
    exact Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩
  exact ⟨R, w_raw.bypass_isPath, hR_le_floor, hR_mem_D⟩

/-- Extracts a minimal simple path `Q : H.Walk a b` between disjoint vertex sets `A` and `B`
(each of size at least `m₀`) avoiding `U`, of length `1 ≤ Q.length ≤ ⌊p ^ 3⌋₊`, with no internal
vertices in `A ∪ B`. -/
private lemma exists_minimal_short_path_avoiding [Fintype V] {H : SimpleGraph V} {ε₁ : ℝ}
    {A B U : Finset V} {m₀ : ℕ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1)
    (hexp : IsSublinearExpander H ε₁ 15) (hn : 60 ≤ Fintype.card V)
    (hm₀_ge8 : 8 ≤ (m₀ : ℝ)) (hA : m₀ ≤ #A) (hB : m₀ ≤ #B) (hAB : Disjoint A B)
    (hU : (#U : ℝ) ≤ (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ))
    (hdiam : (40 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 ≤
      ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3) :
    let p : ℝ := (20 / ε₁) * Real.log (Fintype.card V : ℝ)
    ∃ (a b : V) (Q : H.Walk a b),
      a ∈ A ∧ b ∈ B ∧ Q.IsPath ∧
      1 ≤ Q.length ∧ Q.length ≤ ⌊p ^ 3⌋₊ ∧
      (∀ z ∈ Q.support, z ∉ U) ∧
      (∀ z ∈ Q.support, z ∈ A → z = a) ∧
      (∀ z ∈ Q.support, z ∈ B → z = b) := by
  classical
  intro p
  obtain ⟨u₀, v₀, q₀, hu₀A, hv₀B, hq₀_path, hq₀_len⟩ :=
    exists_short_path_avoiding hε₀ hε₁ hexp hm₀_ge8
      (Nat.cast_le.mpr hA) (Nat.cast_le.mpr hB) hU
  let ι : H.induce (Uᶜ : Set V) →g H := ⟨Subtype.val, fun hadj ↦ hadj⟩
  let P₀ : H.Walk u₀.1 v₀.1 := q₀.map ι
  have hP₀_path : P₀.IsPath := hq₀_path.map Subtype.val_injective
  have hP₀_avoid : ∀ z ∈ P₀.support, z ∉ U := fun z hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, _, rfl⟩ := hz
    exact w.2
  have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) :=
    lt_trans (by norm_num) (four_lt_log_of_sixty_le (Nat.ofNat_le_cast.mpr hn))
  have hp3_nonneg : 0 ≤ p ^ 3 := by
    have hp_pos : 0 < p := by dsimp [p]; positivity
    positivity
  have hP₀_len_floor : P₀.length ≤ ⌊p ^ 3⌋₊ := by
    refine Nat.le_floor ?_
    rw [Walk.length_map]
    have h2_le_40 : (2 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 ≤
        (40 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) hε₀.le) (by positivity)
    exact hq₀_len.trans (h2_le_40.trans hdiam)
  obtain ⟨a, b, Q, haA, hbB, hQ_path, hQ_sub, hQ_ge1, hQ_leP₀, hQ_A, hQ_B⟩ :=
    exists_minimal_subpath_between P₀ hP₀_path hu₀A hv₀B hAB
  exact ⟨a, b, Q, haA, hbB, hQ_path, hQ_ge1, hQ_leP₀.trans hP₀_len_floor,
    fun z hz ↦ hP₀_avoid z (hQ_sub hz), hQ_A, hQ_B⟩

end ClustersAndAvoidantPaths

/-! ### 4. Iterative Bridge Lengthening and Single-Cycle Construction -/

section BridgeLengtheningAndCycleClosure

variable {V : Type*}

/-- Active bridge configuration: two disjoint clusters `D, D'` avoiding `W`, joined by a simple
path `P : H.Walk v v'` avoiding `W` whose only vertices in `D` and `D'` are its endpoints `v` and
`v'`. -/
private structure BridgeState (H : SimpleGraph V) (W : Finset V) (m₀ L : ℕ) where
  D : Finset V
  D' : Finset V
  v : V
  v' : V
  P : H.Walk v v'
  clusterD : IsCluster H m₀ L D
  clusterD' : IsCluster H m₀ L D'
  disjDD' : Disjoint D D'
  disjDW : Disjoint D W
  disjD'W : Disjoint D' W
  v_mem : v ∈ D
  v'_mem : v' ∈ D'
  isPath : P.IsPath
  avoidW : ∀ z ∈ P.support, z ∉ W
  onlyD : ∀ z ∈ P.support, z ∈ D → z = v
  onlyD' : ∀ z ∈ P.support, z ∈ D' → z = v'

/-- Reversing `P` swaps the roles of `(D, v)` and `(D', v')` while preserving `P.length`. -/
private def BridgeState.symm {H : SimpleGraph V} {W : Finset V} {m₀ L : ℕ}
    (S : BridgeState H W m₀ L) : BridgeState H W m₀ L where
  D := S.D'
  D' := S.D
  v := S.v'
  v' := S.v
  P := S.P.reverse
  clusterD := S.clusterD'
  clusterD' := S.clusterD
  disjDD' := S.disjDD'.symm
  disjDW := S.disjD'W
  disjD'W := S.disjDW
  v_mem := S.v'_mem
  v'_mem := S.v_mem
  isPath := S.isPath.reverse
  avoidW := fun z hz ↦ S.avoidW z (mem_support_reverse_iff.mp hz)
  onlyD := fun z hz ↦ S.onlyD' z (mem_support_reverse_iff.mp hz)
  onlyD' := fun z hz ↦ S.onlyD z (mem_support_reverse_iff.mp hz)

@[simp]
private lemma BridgeState.symm_length {H : SimpleGraph V} {W : Finset V} {m₀ L : ℕ}
    (S : BridgeState H W m₀ L) : S.symm.P.length = S.P.length :=
  Walk.length_reverse S.P

/-- Extends an active bridge `S` at its right cluster `S.D'` using a new cluster `X` and a minimal
short path `Q : H.Walk x d` from `x ∈ X` to `d ∈ S.D'`, increasing path length by `[1, 2 * L]`. -/
private lemma BridgeState.extendRight [DecidableEq V] {H : SimpleGraph V} {W : Finset V}
    {m₀ L : ℕ} (S : BridgeState H W m₀ L)
    {X : Finset V} (hX_clus : IsCluster H m₀ L X)
    (hXW : Disjoint X W) (hXD : Disjoint X S.D) (hXD' : Disjoint X S.D')
    (hXP : ∀ z ∈ S.P.support, z ∉ X)
    {x d : V} {Q : H.Walk x d} (hxX : x ∈ X) (hdD' : d ∈ S.D') (hQ_path : Q.IsPath)
    (hQ_ge1 : 1 ≤ Q.length) (hQ_leL : Q.length ≤ L)
    (hQ_avoidW : ∀ z ∈ Q.support, z ∉ W)
    (hQ_avoidP : ∀ z ∈ Q.support, z ∉ S.P.support)
    (hQ_onlyX : ∀ z ∈ Q.support, z ∈ X → z = x)
    (hQ_onlyDD' : ∀ z ∈ Q.support, z ∈ S.D ∪ S.D' → z = d) :
    ∃ S' : BridgeState H W m₀ L,
      S.P.length + 1 ≤ S'.P.length ∧ S'.P.length ≤ S.P.length + 2 * L := by
  obtain ⟨R, hR_path, hR_len, hR_inD'⟩ := S.clusterD'.2 S.v' S.v'_mem d hdD'
  have hPR_path : (S.P.append R).IsPath :=
    isPath_append_of_unique_common S.isPath hR_path
      (fun z hzP hzR ↦ S.onlyD' z hzP (hR_inD' z hzR))
  have hPRQ_path : ((S.P.append R).append Q.reverse).IsPath := by
    refine isPath_append_of_unique_common hPR_path hQ_path.reverse
      (fun z hzPR hzQrev ↦ ?_)
    have hzQ : z ∈ Q.support := mem_support_reverse_iff.mp hzQrev
    rcases mem_support_append.mp hzPR with hzP | hzR
    · exact absurd hzP (hQ_avoidP z hzQ)
    · exact hQ_onlyDD' z hzQ (Finset.mem_union_right _ (hR_inD' z hzR))
  let P' : H.Walk S.v x := (S.P.append R).append Q.reverse
  have hP'_mem : ∀ z ∈ P'.support, z ∈ S.P.support ∨ z ∈ R.support ∨ z ∈ Q.support := by
    intro z hz
    rcases mem_support_append.mp hz with hzPR | hzQrev
    · rcases mem_support_append.mp hzPR with hzP | hzR
      · exact Or.inl hzP
      · exact Or.inr (Or.inl hzR)
    · exact Or.inr (Or.inr (mem_support_reverse_iff.mp hzQrev))
  let S' : BridgeState H W m₀ L :=
    { D := S.D
      D' := X
      v := S.v
      v' := x
      P := P'
      clusterD := S.clusterD
      clusterD' := hX_clus
      disjDD' := hXD.symm
      disjDW := S.disjDW
      disjD'W := hXW
      v_mem := S.v_mem
      v'_mem := hxX
      isPath := hPRQ_path
      avoidW := fun z hz ↦ by
        rcases hP'_mem z hz with hzP | hzR | hzQ
        · exact S.avoidW z hzP
        · exact Finset.disjoint_left.mp S.disjD'W (hR_inD' z hzR)
        · exact hQ_avoidW z hzQ
      onlyD := fun z hz hzD ↦ by
        rcases hP'_mem z hz with hzP | hzR | hzQ
        · exact S.onlyD z hzP hzD
        · exact absurd (hR_inD' z hzR) (Finset.disjoint_left.mp S.disjDD' hzD)
        · have hzd : z = d := hQ_onlyDD' z hzQ (Finset.mem_union_left _ hzD)
          exact absurd (hzd ▸ hdD') (Finset.disjoint_left.mp S.disjDD' hzD)
      onlyD' := fun z hz hzX ↦ by
        rcases hP'_mem z hz with hzP | hzR | hzQ
        · exact absurd hzX (hXP z hzP)
        · exact absurd (hR_inD' z hzR) (Finset.disjoint_left.mp hXD' hzX)
        · exact hQ_onlyX z hzQ hzX }
  refine ⟨S', ?_, ?_⟩
  · change S.P.length + 1 ≤ P'.length
    simp only [P', Walk.length_append, Walk.length_reverse]
    omega
  · change P'.length ≤ S.P.length + 2 * L
    simp only [P', Walk.length_append, Walk.length_reverse]
    omega

/-- Single lengthening step when `(S.P.length : ℝ) < p ^ 5`. -/
private lemma exists_step_bridgeState [Fintype V] {H : SimpleGraph V} {ε₁ : ℝ} {W : Finset V}
    {m₀ : ℕ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1) (hexp : IsSublinearExpander H ε₁ 15)
    (hn : 60 ≤ Fintype.card V) (hm₀_pos : 1 ≤ m₀) (hm₀_ge8 : 8 ≤ (m₀ : ℝ))
    (hm₀_le : (m₀ : ℝ) ≤ (Fintype.card V : ℝ) / 10)
    (hdiam : (40 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 ≤
      ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3)
    (hW_bound : (#W : ℝ) ≤ (Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 4)
    (hclus_bound :
      let n : ℝ := Fintype.card V
      let p : ℝ := (20 / ε₁) * Real.log n
      (n / p ^ 4) + 2 * (m₀ : ℝ) + p ^ 5 + 2 ≤ ε₁ * n / (20 * (Real.log n) ^ 2))
    (hpath_bound :
      let n : ℝ := Fintype.card V
      let p : ℝ := (20 / ε₁) * Real.log n
      (n / p ^ 4) + p ^ 5 + 2 * p ^ 3 + 2 ≤
        (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ))
    (S : BridgeState H W m₀ ⌊((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3⌋₊)
    (hS_short : (S.P.length : ℝ) < ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5) :
    let p : ℝ := (20 / ε₁) * Real.log (Fintype.card V : ℝ)
    ∃ S' : BridgeState H W m₀ ⌊p ^ 3⌋₊,
      S.P.length + 1 ≤ S'.P.length ∧ S'.P.length ≤ S.P.length + 2 * ⌊p ^ 3⌋₊ := by
  classical
  intro p
  let n : ℝ := Fintype.card V
  let U_clus : Finset V := W ∪ S.D ∪ S.D' ∪ S.P.support.toFinset
  have hP_card : (#(S.P.support.toFinset) : ℝ) ≤ (S.P.length : ℝ) + 1 := by
    have hnat : #(S.P.support.toFinset) ≤ S.P.length + 1 :=
      (List.toFinset_card_le S.P.support).trans_eq S.P.length_support
    exact_mod_cast hnat
  have hU_clus_card : (#U_clus : ℝ) ≤ ε₁ * n / (20 * (Real.log n) ^ 2) := by
    have hnat : #U_clus ≤ #W + #S.D + #S.D' + #(S.P.support.toFinset) := by
      calc #(W ∪ S.D ∪ S.D' ∪ S.P.support.toFinset)
          ≤ #(W ∪ S.D ∪ S.D') + #(S.P.support.toFinset) := Finset.card_union_le _ _
        _ ≤ #(W ∪ S.D) + #S.D' + #(S.P.support.toFinset) :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ #W + #S.D + #S.D' + #(S.P.support.toFinset) :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have hcast : (#U_clus : ℝ) ≤ (#W : ℝ) + (#S.D : ℝ) + (#S.D' : ℝ) +
        (#(S.P.support.toFinset) : ℝ) := by exact_mod_cast hnat
    rw [S.clusterD.1, S.clusterD'.1] at hcast
    change (#W : ℝ) ≤ n / p ^ 4 at hW_bound
    change (S.P.length : ℝ) < p ^ 5 at hS_short
    linarith [hclus_bound]
  obtain ⟨X, hXU_clus, hX_clus⟩ :=
    exists_cluster_avoiding hε₀ hε₁ hexp hn hU_clus_card hm₀_pos hm₀_le hdiam
  have hXW : Disjoint X W :=
    hXU_clus.mono_right (((Finset.subset_union_left.trans Finset.subset_union_left).trans
      Finset.subset_union_left))
  have hXD : Disjoint X S.D :=
    hXU_clus.mono_right ((Finset.subset_union_right.trans Finset.subset_union_left).trans
      Finset.subset_union_left)
  have hXD' : Disjoint X S.D' :=
    hXU_clus.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
  have hXP : ∀ z ∈ S.P.support, z ∉ X := fun z hzP hzX ↦
    Finset.disjoint_left.mp hXU_clus hzX
      (Finset.mem_union_right _ (List.mem_toFinset.mpr hzP))
  let U_path : Finset V := W ∪ S.P.support.toFinset
  have hU_path_card : (#U_path : ℝ) ≤ (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ) := by
    have hnat : #U_path ≤ #W + #(S.P.support.toFinset) := Finset.card_union_le _ _
    have hcast : (#U_path : ℝ) ≤ (#W : ℝ) + (#(S.P.support.toFinset) : ℝ) := by
      exact_mod_cast hnat
    have hp_pos : 0 < p := by
      have h4 : 4 < Real.log n := four_lt_log_of_sixty_le (Nat.ofNat_le_cast.mpr hn)
      dsimp [p]; positivity
    have hp3_nonneg : 0 ≤ p ^ 3 := by positivity
    change (#W : ℝ) ≤ n / p ^ 4 at hW_bound
    change (S.P.length : ℝ) < p ^ 5 at hS_short
    linarith [hpath_bound]
  have hDD'_card : m₀ ≤ #(S.D ∪ S.D') := by
    rw [Finset.card_union_of_disjoint S.disjDD', S.clusterD.1, S.clusterD'.1]
    omega
  have hX_DD'_disj : Disjoint X (S.D ∪ S.D') := Finset.disjoint_union_right.mpr ⟨hXD, hXD'⟩
  obtain ⟨x, d, Q, hxX, hdDD', hQ_path, hQ_ge1, hQ_leL, hQ_avoidU, hQ_onlyX, hQ_onlyDD'⟩ :=
    exists_minimal_short_path_avoiding hε₀ hε₁ hexp hn hm₀_ge8 hX_clus.1.symm.le hDD'_card
      hX_DD'_disj hU_path_card hdiam
  have hQ_avoidW : ∀ z ∈ Q.support, z ∉ W := fun z hz hzW ↦
    hQ_avoidU z hz (Finset.mem_union_left _ hzW)
  have hQ_avoidP : ∀ z ∈ Q.support, z ∉ S.P.support := fun z hz hzP ↦
    hQ_avoidU z hz (Finset.mem_union_right _ (List.mem_toFinset.mpr hzP))
  rcases Finset.mem_union.mp hdDD' with hdD | hdD'
  · have hQ_onlySymm : ∀ z ∈ Q.support, z ∈ S.symm.D ∪ S.symm.D' → z = d := fun z hz hzU ↦
      hQ_onlyDD' z hz (by simpa [BridgeState.symm, Finset.union_comm] using hzU)
    have hXP_symm : ∀ z ∈ S.symm.P.support, z ∉ X := fun z hz ↦
      hXP z (mem_support_reverse_iff.mp hz)
    have hQ_avoidP_symm : ∀ z ∈ Q.support, z ∉ S.symm.P.support := fun z hz hzP ↦
      hQ_avoidP z hz (mem_support_reverse_iff.mp hzP)
    obtain ⟨S', hlo, hhi⟩ := S.symm.extendRight hX_clus hXW hXD' hXD hXP_symm
      hxX hdD hQ_path hQ_ge1 hQ_leL hQ_avoidW hQ_avoidP_symm hQ_onlyX hQ_onlySymm
    rw [S.symm_length] at hlo hhi
    exact ⟨S', hlo, hhi⟩
  · exact S.extendRight hX_clus hXW hXD hXD' hXP hxX hdD' hQ_path hQ_ge1 hQ_leL
      hQ_avoidW hQ_avoidP hQ_onlyX hQ_onlyDD'

/-- Constructs the initial active bridge `S₀` of length at most `⌊p ^ 3⌋₊` avoiding `W`. -/
private lemma exists_initial_bridgeState [Fintype V] {H : SimpleGraph V} {ε₁ : ℝ} {W : Finset V}
    {m₀ : ℕ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1) (hexp : IsSublinearExpander H ε₁ 15)
    (hn : 60 ≤ Fintype.card V) (hm₀_pos : 1 ≤ m₀) (hm₀_ge8 : 8 ≤ (m₀ : ℝ))
    (hm₀_le : (m₀ : ℝ) ≤ (Fintype.card V : ℝ) / 10)
    (hdiam : (40 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 ≤
      ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3)
    (hW_bound : (#W : ℝ) ≤ (Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 4)
    (hclus_bound :
      let n : ℝ := Fintype.card V
      let p : ℝ := (20 / ε₁) * Real.log n
      (n / p ^ 4) + 2 * (m₀ : ℝ) + p ^ 5 + 2 ≤ ε₁ * n / (20 * (Real.log n) ^ 2))
    (hpath_bound :
      let n : ℝ := Fintype.card V
      let p : ℝ := (20 / ε₁) * Real.log n
      (n / p ^ 4) + p ^ 5 + 2 * p ^ 3 + 2 ≤
        (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ)) :
    let p : ℝ := (20 / ε₁) * Real.log (Fintype.card V : ℝ)
    ∃ S₀ : BridgeState H W m₀ ⌊p ^ 3⌋₊, S₀.P.length ≤ ⌊p ^ 3⌋₊ := by
  classical
  intro p
  let n : ℝ := Fintype.card V
  have hp_pos : 0 < p := by
    have h4 : 4 < Real.log n := four_lt_log_of_sixty_le (Nat.ofNat_le_cast.mpr hn)
    dsimp [p]; positivity
  have hp3_nonneg : 0 ≤ p ^ 3 := by positivity
  have hp5_nonneg : 0 ≤ p ^ 5 := by positivity
  have hm₀_nonneg : (0 : ℝ) ≤ (m₀ : ℝ) := Nat.cast_nonneg m₀
  change (#W : ℝ) ≤ n / p ^ 4 at hW_bound
  have hW_clus : (#W : ℝ) ≤ ε₁ * n / (20 * (Real.log n) ^ 2) := by
    linarith [hclus_bound]
  obtain ⟨D, hDW, hD_clus⟩ :=
    exists_cluster_avoiding hε₀ hε₁ hexp hn hW_clus hm₀_pos hm₀_le hdiam
  have hWD_clus : (#(W ∪ D) : ℝ) ≤ ε₁ * n / (20 * (Real.log n) ^ 2) := by
    have hnat : #(W ∪ D) ≤ #W + #D := Finset.card_union_le _ _
    have hcast : (#(W ∪ D) : ℝ) ≤ (#W : ℝ) + (#D : ℝ) := by exact_mod_cast hnat
    rw [hD_clus.1] at hcast
    linarith [hclus_bound]
  obtain ⟨D', hD'WD, hD'_clus⟩ :=
    exists_cluster_avoiding hε₀ hε₁ hexp hn hWD_clus hm₀_pos hm₀_le hdiam
  have hD'W : Disjoint D' W := hD'WD.mono_right Finset.subset_union_left
  have hDD' : Disjoint D D' := (hD'WD.mono_right Finset.subset_union_right).symm
  have hW_path : (#W : ℝ) ≤ (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ) := by
    linarith [hpath_bound]
  obtain ⟨v, v', P₀, hvD, hv'D', hP₀_path, _, hP₀_leL, hP₀_avoidW, hP₀_onlyD, hP₀_onlyD'⟩ :=
    exists_minimal_short_path_avoiding hε₀ hε₁ hexp hn hm₀_ge8 hD_clus.1.symm.le
      hD'_clus.1.symm.le hDD' hW_path hdiam
  exact ⟨{
    D := D, D' := D', v := v, v' := v', P := P₀
    clusterD := hD_clus, clusterD' := hD'_clus
    disjDD' := hDD', disjDW := hDW, disjD'W := hD'W
    v_mem := hvD, v'_mem := hv'D', isPath := hP₀_path
    avoidW := hP₀_avoidW, onlyD := hP₀_onlyD, onlyD' := hP₀_onlyD' }, hP₀_leL⟩

/-- Iterates `exists_step_bridgeState` until the bridge length reaches `[p ^ 5, p ^ 5 + 2 * p ^ 3]`,
then closes the lengthened bridge via one final minimal short path `P₂` into a simple cycle
disjoint from `W` with length in `[p ^ 5, p ^ 6]`. -/
private lemma exists_single_cycle_avoiding [Fintype V] {H : SimpleGraph V} {ε₁ : ℝ} {W : Finset V}
    {m₀ : ℕ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ ≤ 1) (hexp : IsSublinearExpander H ε₁ 15)
    (hn : 60 ≤ Fintype.card V)
    (hp20 : 20 ≤ (20 / ε₁) * Real.log (Fintype.card V : ℝ))
    (hp5_ge3 : 3 ≤ ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5)
    (hp6_ge : ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 5 +
      6 * ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3 ≤
      ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 6)
    (hdiam : (40 / ε₁) * (Real.log (Fintype.card V : ℝ)) ^ 3 ≤
      ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 3)
    (hm₀_pos : 1 ≤ m₀) (hm₀_ge8 : 8 ≤ (m₀ : ℝ))
    (hm₀_le : (m₀ : ℝ) ≤ (Fintype.card V : ℝ) / 10)
    (hW_bound : (#W : ℝ) ≤ (Fintype.card V : ℝ) / ((20 / ε₁) * Real.log (Fintype.card V : ℝ)) ^ 4)
    (hclus_bound :
      let n : ℝ := Fintype.card V
      let p : ℝ := (20 / ε₁) * Real.log n
      (n / p ^ 4) + 2 * (m₀ : ℝ) + p ^ 5 + 2 ≤ ε₁ * n / (20 * (Real.log n) ^ 2))
    (hpath_bound :
      let n : ℝ := Fintype.card V
      let p : ℝ := (20 / ε₁) * Real.log n
      (n / p ^ 4) + p ^ 5 + 2 * p ^ 3 + 2 ≤
        (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ)) :
    let p : ℝ := (20 / ε₁) * Real.log (Fintype.card V : ℝ)
    ∃ (u : V) (C : H.Walk u u),
      C.IsCycle ∧ p ^ 5 ≤ (C.length : ℝ) ∧ (C.length : ℝ) ≤ p ^ 6 ∧
      ∀ z ∈ C.support, z ∉ W := by
  classical
  intro p
  let n : ℝ := Fintype.card V
  let L : ℕ := ⌊p ^ 3⌋₊
  have hp_pos : 0 < p := by linarith
  have hL_le : (L : ℝ) ≤ p ^ 3 := Nat.floor_le (by positivity)
  obtain ⟨S₀, hS₀_len⟩ := exists_initial_bridgeState hε₀ hε₁ hexp hn hm₀_pos hm₀_ge8 hm₀_le
    hdiam hW_bound hclus_bound hpath_bound
  let target : ℕ := ⌈p ^ 5⌉₊
  have hloop : ∀ (fuel : ℕ) (S : BridgeState H W m₀ L),
      target - S.P.length ≤ fuel →
      (S.P.length : ℝ) ≤ p ^ 5 + 2 * p ^ 3 →
      ∃ S₁ : BridgeState H W m₀ L,
        p ^ 5 ≤ (S₁.P.length : ℝ) ∧ (S₁.P.length : ℝ) ≤ p ^ 5 + 2 * p ^ 3 := by
    intro fuel
    induction fuel with
    | zero =>
      intro S hfuel hhi
      have hge_target : target ≤ S.P.length := by omega
      have hge_p5 : p ^ 5 ≤ (S.P.length : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hge_target)
      exact ⟨S, hge_p5, hhi⟩
    | succ fuel' ih =>
      intro S hfuel hhi
      by_cases hge : p ^ 5 ≤ (S.P.length : ℝ)
      · exact ⟨S, hge, hhi⟩
      · push Not at hge
        have hlt_target : S.P.length < target := by
          by_contra! hge_t
          exact hge.not_ge ((Nat.le_ceil _).trans (Nat.cast_le.mpr hge_t))
        obtain ⟨S', hstep_lo, hstep_hi⟩ :=
          exists_step_bridgeState hε₀ hε₁ hexp hn hm₀_pos hm₀_ge8 hm₀_le hdiam
            hW_bound hclus_bound hpath_bound S hge
        have hS'_hi : (S'.P.length : ℝ) ≤ p ^ 5 + 2 * p ^ 3 := by
          have hcast : (S'.P.length : ℝ) ≤ (S.P.length : ℝ) + 2 * (L : ℝ) := by
            exact_mod_cast hstep_hi
          linarith
        exact ih S' (by omega) hS'_hi
  have hS₀_hi : (S₀.P.length : ℝ) ≤ p ^ 5 + 2 * p ^ 3 := by
    have hcast : (S₀.P.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hS₀_len
    have hp3_nonneg : 0 ≤ p ^ 3 := by positivity
    have hp5_nonneg : 0 ≤ p ^ 5 := by positivity
    linarith
  obtain ⟨S₁, hS₁_lo, hS₁_hi⟩ := hloop target S₀ (Nat.sub_le _ _) hS₀_hi
  -- Close S₁ into a cycle via a second avoidant minimal path P₂ between S₁.D and S₁.D'.
  let U_close : Finset V := W ∪ S₁.P.support.toFinset
  have hP₁_card : (#(S₁.P.support.toFinset) : ℝ) ≤ (S₁.P.length : ℝ) + 1 := by
    have hnat : #(S₁.P.support.toFinset) ≤ S₁.P.length + 1 :=
      (List.toFinset_card_le S₁.P.support).trans_eq S₁.P.length_support
    exact_mod_cast hnat
  have hU_close_card : (#U_close : ℝ) ≤ (1 / 4) * sublinearEps (m₀ : ℝ) ε₁ 15 * (m₀ : ℝ) := by
    have hnat : #U_close ≤ #W + #(S₁.P.support.toFinset) := Finset.card_union_le _ _
    have hcast : (#U_close : ℝ) ≤ (#W : ℝ) + (#(S₁.P.support.toFinset) : ℝ) := by
      exact_mod_cast hnat
    change (#W : ℝ) ≤ n / p ^ 4 at hW_bound
    linarith [hpath_bound]
  obtain ⟨u, u', P₂, huD, hu'D', hP₂_path, _, hP₂_leL, hP₂_avoidU, hP₂_onlyD, hP₂_onlyD'⟩ :=
    exists_minimal_short_path_avoiding hε₀ hε₁ hexp hn hm₀_ge8 S₁.clusterD.1.symm.le
      S₁.clusterD'.1.symm.le S₁.disjDD' hU_close_card hdiam
  change P₂.length ≤ L at hP₂_leL
  have hP₂_avoidW : ∀ z ∈ P₂.support, z ∉ W := fun z hz hzW ↦
    hP₂_avoidU z hz (Finset.mem_union_left _ hzW)
  have hP₂_avoidP₁ : ∀ z ∈ P₂.support, z ∉ S₁.P.support := fun z hz hzP₁ ↦
    hP₂_avoidU z hz (Finset.mem_union_right _ (List.mem_toFinset.mpr hzP₁))
  obtain ⟨R_D, hRD_path, hRD_len, hRD_inD⟩ := S₁.clusterD.2 u huD S₁.v S₁.v_mem
  obtain ⟨R_D', hRD'_path, hRD'_len, hRD'_inD'⟩ := S₁.clusterD'.2 S₁.v' S₁.v'_mem u' hu'D'
  have hRP₁_path : (R_D.append S₁.P).IsPath :=
    isPath_append_of_unique_common hRD_path S₁.isPath
      (fun z hzRD hzP₁ ↦ S₁.onlyD z hzP₁ (hRD_inD z hzRD))
  let Q₁ : H.Walk u u' := (R_D.append S₁.P).append R_D'
  have hQ₁_path : Q₁.IsPath := by
    refine isPath_append_of_unique_common hRP₁_path hRD'_path (fun z hzRP₁ hzRD' ↦ ?_)
    rcases mem_support_append.mp hzRP₁ with hzRD | hzP₁
    · exact absurd (hRD'_inD' z hzRD') (Finset.disjoint_left.mp S₁.disjDD' (hRD_inD z hzRD))
    · exact S₁.onlyD' z hzP₁ (hRD'_inD' z hzRD')
  have hQ₁_mem : ∀ z ∈ Q₁.support, z ∈ R_D.support ∨ z ∈ S₁.P.support ∨ z ∈ R_D'.support := by
    intro z hz
    rcases mem_support_append.mp hz with hzRP₁ | hzRD'
    · rcases mem_support_append.mp hzRP₁ with hzRD | hzP₁
      · exact Or.inl hzRD
      · exact Or.inr (Or.inl hzP₁)
    · exact Or.inr (Or.inr hzRD')
  have hP₁_len_ge3 : 3 ≤ S₁.P.length := by
    by_contra! hlt3
    have hle2 : (S₁.P.length : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hlt3
    linarith
  have hQ₁_len_gt1 : 1 < Q₁.length := by
    simp only [Q₁, Walk.length_append]
    omega
  let C : H.Walk u u := Q₁.append P₂.reverse
  have hC_cycle : C.IsCycle := by
    refine isCycle_append_reverse_of_internally_disjoint hQ₁_path hP₂_path hQ₁_len_gt1
      (fun z hzQ₁ hzP₂ ↦ ?_)
    rcases hQ₁_mem z hzQ₁ with hzRD | hzP₁ | hzRD'
    · exact Or.inl (hP₂_onlyD z hzP₂ (hRD_inD z hzRD))
    · exact absurd hzP₁ (hP₂_avoidP₁ z hzP₂)
    · exact Or.inr (hP₂_onlyD' z hzP₂ (hRD'_inD' z hzRD'))
  have hC_len_eq : C.length = R_D.length + S₁.P.length + R_D'.length + P₂.length := by
    simp only [C, Q₁, Walk.length_append, Walk.length_reverse]
  have hC_lo : p ^ 5 ≤ (C.length : ℝ) := by
    have hge : S₁.P.length ≤ C.length := by omega
    exact hS₁_lo.trans (Nat.cast_le.mpr hge)
  have hC_hi : (C.length : ℝ) ≤ p ^ 6 := by
    have hle_nat : C.length ≤ S₁.P.length + 3 * L := by omega
    have hcast : (C.length : ℝ) ≤ (S₁.P.length : ℝ) + 3 * (L : ℝ) := by exact_mod_cast hle_nat
    have hp3_nonneg : 0 ≤ p ^ 3 := by positivity
    linarith
  have hC_avoidW : ∀ z ∈ C.support, z ∉ W := fun z hz ↦ by
    rcases mem_support_append.mp hz with hzQ₁ | hzP₂rev
    · rcases hQ₁_mem z hzQ₁ with hzRD | hzP₁ | hzRD'
      · exact Finset.disjoint_left.mp S₁.disjDW (hRD_inD z hzRD)
      · exact S₁.avoidW z hzP₁
      · exact Finset.disjoint_left.mp S₁.disjD'W (hRD'_inD' z hzRD')
    · exact hP₂_avoidW z (mem_support_reverse_iff.mp hzP₂rev)
  exact ⟨u, C, hC_cycle, hC_lo, hC_hi, hC_avoidW⟩

end BridgeLengtheningAndCycleClosure

/-! ### 5. Main Theorems: Many Vertex-Disjoint Cycles -/

section MainDisjointCycles

/-- Explicit `Fin ⌈t⌉₊`-indexed family of pairwise vertex-disjoint simple cycles of length in
`[p ^ 5, p ^ 6]` in any sufficiently large `(ε₁, 15)`-sublinear expander with `0 < ε₁ < 1`. -/
theorem exists_disjoint_cycles_ceil {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      let n : ℝ := Fintype.card V
      let p : ℝ := (20 / ε₁) * Real.log n
      let t : ℝ := n / p ^ 10
      1 ≤ t ∧
      ∃ (verts : Fin ⌈t⌉₊ → V) (cycles : ∀ i : Fin ⌈t⌉₊, H.Walk (verts i) (verts i)),
        Function.Injective verts ∧
        (∀ i : Fin ⌈t⌉₊, (cycles i).IsCycle ∧
          p ^ 5 ≤ ((cycles i).length : ℝ) ∧ ((cycles i).length : ℝ) ≤ p ^ 6) ∧
        (∀ i j : Fin ⌈t⌉₊, i ≠ j → List.Disjoint (cycles i).support (cycles j).support) := by
  obtain ⟨N₀, hN₀_ge60, hthresh⟩ := exists_disjointCycles_threshold hε₀ hε₁
  refine ⟨N₀, fun {V} _ H hN hexp ↦ ?_⟩
  classical
  obtain ⟨ht_ge1, hp20, hp5_ge3, hp6_ge, hdiam, hm₀_pos, hm₀_ge8, hm₀_le, hclus_b, hpath_b⟩ :=
    hthresh (Fintype.card V) hN
  intro n p t
  let m₀ : ℕ := ⌈n / p ^ 2⌉₊
  have hn60 : 60 ≤ Fintype.card V := hN₀_ge60.trans hN
  have hp_pos : 0 < p := by linarith
  -- Build a family of k pairwise vertex-disjoint cycles by induction for every k ≤ ⌈t⌉₊.
  have hind : ∀ k ≤ ⌈t⌉₊,
      ∃ fam : Fin k → Σ v : V, H.Walk v v,
        (∀ i : Fin k, (fam i).2.IsCycle ∧
          p ^ 5 ≤ ((fam i).2.length : ℝ) ∧ ((fam i).2.length : ℝ) ≤ p ^ 6) ∧
        (∀ i j : Fin k, i ≠ j → List.Disjoint (fam i).2.support (fam j).2.support) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      intro hk_succ
      obtain ⟨fam, hcyc, hdisj⟩ := ih (Nat.le_of_succ_le hk_succ)
      have hk_lt_t : (k : ℝ) < t := by
        by_contra! hge
        have hceil_le : ⌈t⌉₊ ≤ k := Nat.ceil_le.mpr hge
        omega
      let W : Finset V := Finset.univ.biUnion fun i : Fin k ↦ (fam i).2.support.toFinset
      have hW_bound : (#W : ℝ) ≤ n / p ^ 4 := by
        have hW_sum_nat : #W ≤ ∑ i : Fin k, #((fam i).2.support.toFinset) :=
          Finset.card_biUnion_le
        have hW_sum_real : (#W : ℝ) ≤ ∑ i : Fin k, (#((fam i).2.support.toFinset) : ℝ) := by
          exact_mod_cast hW_sum_nat
        have hterm_le : ∀ i : Fin k, (#((fam i).2.support.toFinset) : ℝ) ≤ p ^ 6 := fun i ↦ by
          have h1 : #((fam i).2.support.toFinset) ≤ (fam i).2.length :=
            card_toFinset_support_le_length_of_isCycle (hcyc i).1
          exact (Nat.cast_le.mpr h1).trans (hcyc i).2.2
        have hsum_le : ∑ i : Fin k, (#((fam i).2.support.toFinset) : ℝ) ≤
            (k : ℝ) * p ^ 6 := by
          calc ∑ i : Fin k, (#((fam i).2.support.toFinset) : ℝ)
              ≤ ∑ _ : Fin k, p ^ 6 := Finset.sum_le_sum (fun i _ ↦ hterm_le i)
            _ = (k : ℝ) * p ^ 6 := by simp
        have hkp6_le : (k : ℝ) * p ^ 6 ≤ n / p ^ 4 := by
          calc (k : ℝ) * p ^ 6 ≤ t * p ^ 6 :=
                mul_le_mul_of_nonneg_right hk_lt_t.le (by positivity)
            _ = n / p ^ 4 := by dsimp [t]; field_simp [hp_pos.ne']
        exact hW_sum_real.trans (hsum_le.trans hkp6_le)
      obtain ⟨u_new, C_new, hC_cyc, hC_lo, hC_hi, hC_avoidW⟩ :=
        exists_single_cycle_avoiding hε₀ hε₁.le hexp hn60 hp20 hp5_ge3 hp6_ge hdiam
          hm₀_pos hm₀_ge8 hm₀_le hW_bound hclus_b hpath_b
      let fam' : Fin (k + 1) → Σ v : V, H.Walk v v := Fin.cons ⟨u_new, C_new⟩ fam
      refine ⟨fam', ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact ⟨hC_cyc, hC_lo, hC_hi⟩
        · exact hcyc j
      · intro i j
        refine Fin.cases ?_ (fun i₀ ↦ ?_) i
        · refine Fin.cases (fun h ↦ absurd rfl h) (fun j₀ _ ↦ ?_) j
          intro z hz_new hz_old
          exact hC_avoidW z hz_new
            (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, List.mem_toFinset.mpr hz_old⟩)
        · refine Fin.cases (fun _ ↦ ?_) (fun j₀ hij' ↦ ?_) j
          · intro z hz_old hz_new
            exact hC_avoidW z hz_new
              (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, List.mem_toFinset.mpr hz_old⟩)
          · exact hdisj i₀ j₀ (fun heq ↦ hij' (congrArg Fin.succ heq))
  obtain ⟨fam, hcyc, hdisj⟩ := hind ⌈t⌉₊ le_rfl
  let verts : Fin ⌈t⌉₊ → V := fun i ↦ (fam i).1
  let cycles : ∀ i : Fin ⌈t⌉₊, H.Walk (verts i) (verts i) := fun i ↦ (fam i).2
  have hinj : Function.Injective verts := fun i j hij_eq ↦ by
    by_contra hij_ne
    let sj : List V := (cycles j).support
    have hmem_i : verts i ∈ (cycles i).support := Walk.start_mem_support (cycles i)
    have hmem_j : verts i ∈ sj := hij_eq.symm ▸ (Walk.start_mem_support (cycles j) : verts j ∈ sj)
    exact hdisj i j hij_ne hmem_i hmem_j
  exact ⟨ht_ge1, verts, cycles, hinj, hcyc, hdisj⟩

/-- Every `(ε₁, 15)`-sublinear expander `H` with `0 < ε₁ < 1` on `n ≥ N₀(ε₁)` vertices contains
at least `t = n / p ^ 10` pairwise vertex-disjoint simple cycles whose lengths all lie in
`[p ^ 5, p ^ 6]`, where `p = (20 / ε₁) * log n`. -/
theorem exists_many_disjoint_cycles {ε₁ : ℝ} (hε₀ : 0 < ε₁) (hε₁ : ε₁ < 1) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V),
      N₀ ≤ Fintype.card V → IsSublinearExpander H ε₁ 15 →
      let n : ℝ := Fintype.card V
      let p : ℝ := (20 / ε₁) * Real.log n
      let t : ℝ := n / p ^ 10
      ∃ (m : ℕ) (verts : Fin m → V) (cycles : ∀ i : Fin m, H.Walk (verts i) (verts i)),
        t ≤ (m : ℝ) ∧
        (∀ i : Fin m, (cycles i).IsCycle ∧
          p ^ 5 ≤ ((cycles i).length : ℝ) ∧ ((cycles i).length : ℝ) ≤ p ^ 6) ∧
        (∀ i j : Fin m, i ≠ j → List.Disjoint (cycles i).support (cycles j).support) := by
  obtain ⟨N₀, hN₀⟩ := exists_disjoint_cycles_ceil hε₀ hε₁
  refine ⟨N₀, fun {V} _ H hN hexp ↦ ?_⟩
  obtain ⟨_, verts, cycles, _, hcyc, hdisj⟩ := hN₀ H hN hexp
  exact ⟨_, verts, cycles, Nat.le_ceil _, hcyc, hdisj⟩

end MainDisjointCycles

end Papers.arxiv_2301_07467
