module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_04378.GeneralLineLowerProb

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Asymmetric Line-Growth Lower Bound

This module completes the asymmetric line-growth lower bound ($2 \le s < r$,
$\gamma = (r - 1) s / r$) under standard Lean axioms:

1. **Shared FKG history and sum helpers**: `lineLowerHistSpace` and `fkg_sum_bound_of_inner_outer`,
   packaging the finite history ambient space and factorized inner–outer FKG exponent bound.
2. **Inductive clump-count upper-power bounds**:
   `lemma_asym_lower_ind` proves by induction on $\ell \ge 1$ that
   $V^{(\ell)}_m \le_{\mathrm{p}} \beta(m)$, $H^{(\ell)}_m \le_{\mathrm{p}} \alpha(m)$,
   $\Delta V^{(\ell)}_m \le_{\mathrm{p}} \beta'(\ell, m)$,
   $\Delta H^{(\ell)}_m \le_{\mathrm{p}} \alpha'(\ell, m)$ for all $m \in \mathbb{N}$, and
   $V^{(\ell)}_{r - 1} = 0$ with high probability.
3. **Asymmetric periodic density and lower-power theorem**:
   `lemma_line_asym_lower` proves $|\xi_\infty| = o(n^2)$ in probability on $B_n$ with periodic
   boundary when $p^{-(\gamma - \delta)} \ll n \ll p^{-\gamma}$ ($0 < \delta \le s / r$), yielding
   the critical-scale stochastic lower bound $T \gtrsim p^{-\gamma}$
   (`stochGe_crossOriginHitTime_lineGrowthZeroSet_asym`) and
   `isLowerPower_lineGrowthZeroSet_asym`.

## Main declarations

- `Papers.arxiv_2305_04378.lineLowerHistSpace`,
  `Papers.arxiv_2305_04378.fkg_sum_bound_of_inner_outer`.
- `Papers.arxiv_2305_04378.lemma_asym_lower_ind`.
- `Papers.arxiv_2305_04378.lemma_line_asym_lower`,
  `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_lineGrowthZeroSet_asym`,
  `Papers.arxiv_2305_04378.isLowerPower_lineGrowthZeroSet_asym`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-line-asym-lower}` (lines 2212–2332):
  - `\label{lemma-asym-lower-ind}` (lines 2234–2324): `lemma_asym_lower_ind`.
  - `\label{lemma-line-asym-lower}` (lines 2216–2220, 2326–2332): `lemma_line_asym_lower`,
    `stochGe_crossOriginHitTime_lineGrowthZeroSet_asym`, `isLowerPower_lineGrowthZeroSet_asym`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics BigOperators ENNReal Finset unitInterval

/-! ### 1. Finite history ambient space and factorized FKG sum bound -/

section SharedFKGHelpers

/-- Finite ambient space of all $(k + 1)$-step row/column histories inside $[0, n - 1]$. -/
noncomputable def lineLowerHistSpace (n k : ℕ) :
    Finset (Fin (k + 1) → Finset ℤ × Finset ℤ) :=
  let _ := Classical.decEq (Finset ℤ × Finset ℤ)
  Fintype.piFinset fun (_ : Fin (k + 1)) ↦
    (Finset.Ico (0 : ℤ) n).powerset ×ˢ (Finset.Ico (0 : ℤ) n).powerset

theorem mem_lineLowerHistSpace {n k : ℕ} {h : Fin (k + 1) → Finset ℤ × Finset ℤ} :
    h ∈ lineLowerHistSpace n k ↔
      ∀ j : Fin (k + 1), (h j).1 ⊆ Finset.Ico (0 : ℤ) n ∧ (h j).2 ⊆ Finset.Ico (0 : ℤ) n := by
  classical
  simp [lineLowerHistSpace, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_powerset]

/-- Factorized inner–outer algebraic bound for the FKG expectation sums in
`powerUpper_fkg_vert_step` and `powerUpper_fkg_horiz_step`. -/
theorem fkg_sum_bound_of_inner_outer {ρ thresh m a_min a_max n : ℕ}
    {baseCnt availCnt : ℕ → ℕ} {baseExp availExp : ℕ → ℝ} {α_inner α_out η : ℝ}
    {p : unitInterval} (hp : 0 < (p : ℝ)) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hbase : ∀ b ∈ Finset.range m,
      ((if b = 0 then n else baseCnt b : ℕ) : ℝ) ≤ η * (p : ℝ) ^ (-baseExp b))
    (havail : ∀ a ∈ Finset.Icc a_min a_max,
      ((if a = 0 then n else availCnt a : ℕ) : ℝ) ≤ η * (p : ℝ) ^ (-availExp a))
    (hinner : ∀ a ∈ Finset.Icc a_min a_max,
      availExp a - ((thresh - a : ℕ) : ℝ) ≤ α_inner)
    (houter : ∀ b ∈ Finset.range m,
      baseExp b + ((m - b : ℕ) : ℝ) * α_inner ≤ α_out) :
    ∑ b ∈ Finset.range m,
      (((2 * (3 * ρ) + 1) ^ m * (if b = 0 then n else baseCnt b) : ℕ) : ℝ) *
        (∑ a ∈ Finset.Icc a_min a_max,
          (((if a = 0 then n else availCnt a) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
            (p : ℝ) ^ (thresh - a)) ^ (m - b) ≤
      ((m : ℝ) * ((2 * (3 * ρ) + 1) ^ m : ℝ) *
        ((((#(Finset.Icc a_min a_max) : ℕ) : ℝ) * ((2 * ρ + 1) ^ (thresh + 1) : ℝ) + 1) ^ m)) *
        η * (p : ℝ) ^ (-α_out) := by
  let K_in : ℝ := ((#(Finset.Icc a_min a_max) : ℕ) : ℝ) * ((2 * ρ + 1) ^ (thresh + 1) : ℝ)
  have hKin_nn : 0 ≤ K_in := by positivity
  let innerSum : ℝ := ∑ a ∈ Finset.Icc a_min a_max,
    (((if a = 0 then n else availCnt a) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
      (p : ℝ) ^ (thresh - a)
  have hinner_nn : 0 ≤ innerSum := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) _)
  have hinner_le : innerSum ≤ K_in * η * (p : ℝ) ^ (-α_inner) := by
    have hterm : ∀ a ∈ Finset.Icc a_min a_max,
        (((if a = 0 then n else availCnt a) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
          (p : ℝ) ^ (thresh - a) ≤
          ((2 * ρ + 1) ^ (thresh + 1) : ℝ) * η * (p : ℝ) ^ (-α_inner) := by
      intro a ha
      have ha_le := havail a ha
      have hcast_r : (((2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) = ((2 * ρ + 1) ^ (thresh + 1) : ℝ) := by
        push_cast; rfl
      have h1 : (((if a = 0 then n else availCnt a) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
          (p : ℝ) ^ (thresh - a) ≤
          (η * (p : ℝ) ^ (-availExp a)) * ((2 * ρ + 1) ^ (thresh + 1) : ℝ) *
            (p : ℝ) ^ (thresh - a) := by
        rw [Nat.cast_mul, hcast_r]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ha_le (by positivity))
          (pow_nonneg (unitInterval.nonneg p) _)
      have hpow_eq : (p : ℝ) ^ (-availExp a) * (p : ℝ) ^ (thresh - a) =
          (p : ℝ) ^ (-(availExp a - ((thresh - a : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (p : ℝ) (thresh - a), ← Real.rpow_add hp]
        congr 1; ring
      have hpow_le : (p : ℝ) ^ (-(availExp a - ((thresh - a : ℕ) : ℝ))) ≤ (p : ℝ) ^ (-α_inner) :=
        Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (neg_le_neg (hinner a ha))
      calc
        (((if a = 0 then n else availCnt a) * (2 * ρ + 1) ^ (thresh + 1) : ℕ) : ℝ) *
            (p : ℝ) ^ (thresh - a)
          ≤ ((2 * ρ + 1) ^ (thresh + 1) : ℝ) * η *
              ((p : ℝ) ^ (-availExp a) * (p : ℝ) ^ (thresh - a)) := by linarith
        _ = ((2 * ρ + 1) ^ (thresh + 1) : ℝ) * η *
              (p : ℝ) ^ (-(availExp a - ((thresh - a : ℕ) : ℝ))) := by rw [hpow_eq]
        _ ≤ ((2 * ρ + 1) ^ (thresh + 1) : ℝ) * η * (p : ℝ) ^ (-α_inner) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc
      innerSum ≤ ∑ _a ∈ Finset.Icc a_min a_max,
          ((2 * ρ + 1) ^ (thresh + 1) : ℝ) * η * (p : ℝ) ^ (-α_inner) :=
        Finset.sum_le_sum hterm
      _ = K_in * η * (p : ℝ) ^ (-α_inner) := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [K_in]; ring
  have houter_term : ∀ b ∈ Finset.range m,
      (((2 * (3 * ρ) + 1) ^ m * (if b = 0 then n else baseCnt b) : ℕ) : ℝ) *
        innerSum ^ (m - b) ≤
        ((2 * (3 * ρ) + 1) ^ m : ℝ) * (K_in + 1) ^ m * η * (p : ℝ) ^ (-α_out) := by
    intro b hb
    have hpow_in : innerSum ^ (m - b) ≤
        (K_in + 1) ^ m * (p : ℝ) ^ (-(((m - b : ℕ) : ℝ) * α_inner)) := by
      have h1 : innerSum ^ (m - b) ≤ (K_in * η * (p : ℝ) ^ (-α_inner)) ^ (m - b) :=
        pow_le_pow_left₀ hinner_nn hinner_le (m - b)
      have h2 : (K_in * η * (p : ℝ) ^ (-α_inner)) ^ (m - b) =
          K_in ^ (m - b) * η ^ (m - b) * ((p : ℝ) ^ (-α_inner)) ^ (m - b) := by
        rw [mul_pow, mul_pow]
      have h3 : ((p : ℝ) ^ (-α_inner)) ^ (m - b) =
          (p : ℝ) ^ (-(((m - b : ℕ) : ℝ) * α_inner)) := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ (-α_inner)) (m - b), ← Real.rpow_mul hp.le]
        congr 1; ring
      have hK_le : K_in ^ (m - b) ≤ (K_in + 1) ^ m :=
        (pow_le_pow_left₀ hKin_nn (by linarith : K_in ≤ K_in + 1) (m - b)).trans
          (pow_le_pow_right₀ (by linarith : 1 ≤ K_in + 1) (Nat.sub_le m b))
      have hη_pow : η ^ (m - b) ≤ 1 := pow_le_one₀ hη0.le hη1
      have hKη : K_in ^ (m - b) * η ^ (m - b) ≤ (K_in + 1) ^ m := by
        calc
          K_in ^ (m - b) * η ^ (m - b) ≤ (K_in + 1) ^ m * 1 :=
            mul_le_mul hK_le hη_pow (pow_nonneg hη0.le _) (by positivity)
          _ = (K_in + 1) ^ m := mul_one _
      calc
        innerSum ^ (m - b)
          ≤ K_in ^ (m - b) * η ^ (m - b) * (p : ℝ) ^ (-(((m - b : ℕ) : ℝ) * α_inner)) := by
            rw [← h3, ← h2]; exact h1
        _ ≤ (K_in + 1) ^ m * (p : ℝ) ^ (-(((m - b : ℕ) : ℝ) * α_inner)) :=
            mul_le_mul_of_nonneg_right hKη (Real.rpow_pos_of_pos hp _).le
    have hcast_d : (((2 * (3 * ρ) + 1) ^ m : ℕ) : ℝ) = ((2 * (3 * ρ) + 1) ^ m : ℝ) := by
      push_cast; rfl
    have hbase_le : (((2 * (3 * ρ) + 1) ^ m * (if b = 0 then n else baseCnt b) : ℕ) : ℝ) ≤
        ((2 * (3 * ρ) + 1) ^ m : ℝ) * (η * (p : ℝ) ^ (-baseExp b)) := by
      rw [Nat.cast_mul, hcast_d]
      exact mul_le_mul_of_nonneg_left (hbase b hb) (by positivity)
    have hpow_comb : (p : ℝ) ^ (-baseExp b) * (p : ℝ) ^ (-(((m - b : ℕ) : ℝ) * α_inner)) =
        (p : ℝ) ^ (-(baseExp b + ((m - b : ℕ) : ℝ) * α_inner)) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    have hpow_out : (p : ℝ) ^ (-(baseExp b + ((m - b : ℕ) : ℝ) * α_inner)) ≤ (p : ℝ) ^ (-α_out) :=
      Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (neg_le_neg (houter b hb))
    calc
      (((2 * (3 * ρ) + 1) ^ m * (if b = 0 then n else baseCnt b) : ℕ) : ℝ) * innerSum ^ (m - b)
        ≤ (((2 * (3 * ρ) + 1) ^ m : ℝ) * (η * (p : ℝ) ^ (-baseExp b))) *
            ((K_in + 1) ^ m * (p : ℝ) ^ (-(((m - b : ℕ) : ℝ) * α_inner))) :=
          mul_le_mul hbase_le hpow_in (pow_nonneg hinner_nn _) (by positivity)
      _ = ((2 * (3 * ρ) + 1) ^ m : ℝ) * (K_in + 1) ^ m * η *
            ((p : ℝ) ^ (-baseExp b) * (p : ℝ) ^ (-(((m - b : ℕ) : ℝ) * α_inner))) := by ring
      _ = ((2 * (3 * ρ) + 1) ^ m : ℝ) * (K_in + 1) ^ m * η *
            (p : ℝ) ^ (-(baseExp b + ((m - b : ℕ) : ℝ) * α_inner)) := by rw [hpow_comb]
      _ ≤ ((2 * (3 * ρ) + 1) ^ m : ℝ) * (K_in + 1) ^ m * η * (p : ℝ) ^ (-α_out) :=
          mul_le_mul_of_nonneg_left hpow_out (by positivity)
  calc
    ∑ b ∈ Finset.range m,
        (((2 * (3 * ρ) + 1) ^ m * (if b = 0 then n else baseCnt b) : ℕ) : ℝ) * innerSum ^ (m - b)
      ≤ ∑ _b ∈ Finset.range m,
          ((2 * (3 * ρ) + 1) ^ m : ℝ) * (K_in + 1) ^ m * η * (p : ℝ) ^ (-α_out) :=
        Finset.sum_le_sum houter_term
    _ = ((m : ℝ) * ((2 * (3 * ρ) + 1) ^ m : ℝ) * (K_in + 1) ^ m) * η * (p : ℝ) ^ (-α_out) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end SharedFKGHelpers

/-! ### 2. Asymmetric clump-count induction -/

section AsymmetricInduction

private lemma asymLowerVertCount_congr_box {r s ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (ℓ m : ℕ) :
    asymLowerVertCount r s ρ n ξ₀ ℓ m = asymLowerVertCount r s ρ n ξ₀' ℓ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [asymLowerVertCount_zero_m]
  · rw [asymLowerVertCount_pos_m hm, asymLowerVertCount_pos_m hm, asymLowerState_def,
      asymLowerState_def, asymLowerHalfState_congr_box heq]

private lemma asymLowerHorizCount_congr_box {r s ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (ℓ m : ℕ) :
    asymLowerHorizCount r s ρ n ξ₀ ℓ m = asymLowerHorizCount r s ρ n ξ₀' ℓ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [asymLowerHorizCount_zero_m]
  · rw [asymLowerHorizCount_pos_m hm, asymLowerHorizCount_pos_m hm, asymLowerState_def,
      asymLowerState_def, asymLowerHalfState_congr_box heq]

private lemma asymLowerDeltaVertCount_congr_box {r s ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (ℓ m : ℕ) :
    asymLowerDeltaVertCount r s ρ n ξ₀ ℓ m = asymLowerDeltaVertCount r s ρ n ξ₀' ℓ m := by
  rw [asymLowerDeltaVertCount_def, asymLowerDeltaVertCount_def,
    asymLowerVertCount_congr_box heq, asymLowerVertCount_congr_box heq]

private lemma asymLowerDeltaHorizCount_congr_box {r s ρ n : ℕ} {ξ₀ ξ₀' : Set (ℤ × ℤ)}
    (heq : ξ₀ ∩ (latticeBox2D n : Set (ℤ × ℤ)) = ξ₀' ∩ (latticeBox2D n : Set (ℤ × ℤ)))
    (ℓ m : ℕ) :
    asymLowerDeltaHorizCount r s ρ n ξ₀ ℓ m = asymLowerDeltaHorizCount r s ρ n ξ₀' ℓ m := by
  rw [asymLowerDeltaHorizCount_def, asymLowerDeltaHorizCount_def,
    asymLowerHorizCount_congr_box heq, asymLowerHorizCount_congr_box heq]

/-- Base vertical step ($\ell = 1$): $V^{(1)}_m = \Delta V^{(1)}_m \le_{\mathrm{p}} \beta(m)$. -/
private lemma asymLower_base_vert {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s < r) {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-asymLineGamma r s))
    (m : ℕ) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerVertCount r s ρ (n p) ξ₀ 1 m : ℝ≥0∞)) (asymLowerBeta r s m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp_rw [asymLowerVertCount_zero_m, asymLowerBeta_zero]
    exact powerUpper_of_isLittleO_natCast hn
  let C_const : ℝ := (m : ℝ) * ((2 * (3 * ρ) + 1) ^ m : ℝ) *
    ((((#(Finset.Icc 0 0) : ℕ) : ℝ) * ((2 * ρ + 1) ^ (s + 1) : ℝ) + 1) ^ m)
  refine powerUpper_fkg_vert_step (H := Fin 1 → Finset ℤ × Finset ℤ)
    (thresh := s) (ρ := ρ) (m := m) (a_min := 0) (a_max := 0) (n := n)
    (hist := fun p ξ₀ ↦ asymLowerHistory r s ρ (n p) ξ₀ 0)
    (R := fun _ h ↦ (h (Fin.last 0)).1) (C_fn := fun _ h ↦ (h (Fin.last 0)).2)
    (avail := fun _ _ _ ↦ ∅) (C_const := C_const) (by positivity)
    (fun p _ _ heq ↦ asymLowerVertCount_congr_box heq 1 m) ?_
  intro η hη0 hη1
  let h0 : Fin 1 → Finset ℤ × Finset ℤ := fun _ ↦ (∅, ∅)
  let G : unitInterval → Finset (Fin 1 → Finset ℤ × Finset ℤ) := fun _ ↦ {h0}
  have hhist_eq : ∀ p ξ₀, asymLowerHistory r s ρ (n p) ξ₀ 0 = h0 := fun p ξ₀ ↦ by
    funext j; fin_cases j; simp [asymLowerHistory_apply, asymLowerHalfState_zero, h0]
  refine ⟨G, ?_, ?_⟩
  · rw [withHighProb_def]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun p ↦ ?_)
    have huniv : {ξ₀ : Set (ℤ × ℤ) | asymLowerHistory r s ρ (n p) ξ₀ 0 ∈ G p} = Set.univ := by
      ext ξ₀; simp [G, hhist_eq]
    dsimp only; rw [huniv, probReal_univ]
  · filter_upwards [eventually_pos_smallProbFilter,
      eventually_natCast_le_mul_rpow_of_isLittleO hη0 hn] with p hp hnp
    refine ⟨fun h _ ↦ measurableSet_asymLowerHistory_eq r s ρ (n p) 0 h,
      fun _ _ _ _ heqL hsubLc hξ' ↦
        asymLowerHistory_eq_of_eq_on_blue_of_subset_compl heqL hsubLc hξ',
      fun ξ₀ _ ↦ ?_, fun h hh ξ₀ _ c hc ↦ ?_, fun h hh ↦ ?_⟩
    · rw [asymLowerVertCount_pos_m hm, asymLowerState_def, show 2 * 1 = 2 * (0 + 1) by omega,
        asymLowerHalfState_two_mul_succ, asymLowerHalfState_two_mul_add_one]
      have h1 : asymLowerHistory r s ρ (n p) ξ₀ 0 (Fin.last 0) = (∅, ∅) := by
        rw [hhist_eq]
      rw [h1, periodicClumpsIn_empty_of_pos hm, Finset.sdiff_empty]
      simp [asymLowerHalfState_zero]
    · have hh0 : h = h0 := Finset.mem_singleton.mp hh
      subst hh0
      rcases Nat.eq_zero_or_pos (n p) with hn0 | hn1
      · have hsub := lineLowerVertSat_subset_Ico (thresh := s) (ρ := ρ) (n := 0)
          (R := ∅) (C := ∅) (by simp) ξ₀
        have hcI : c ∈ Finset.Ico (0 : ℤ) 0 :=
          hsub (by simpa [hn0, h0] using (Finset.mem_sdiff.mp hc).1)
        simp at hcI
      · have hno : periodicClumpsIn (n p) (3 * ρ) 1 (∅ : Finset ℤ) = ∅ :=
          periodicClumpsIn_empty_of_pos le_rfl
        obtain ⟨y, hyI, A, _, hAle, _, K, hKsub, hKcard, hKξ⟩ :=
          exists_vert_sat_witness_bounded (R_prev := ∅) (a_max := 0) hn1 hno hc
        have hA0 : #A = 0 := by omega
        exact ⟨0, by simp, y, hyI, Or.inl rfl, K, hKsub, by rwa [hA0] at hKcard, hKξ⟩
    · have hh0 : h = h0 := Finset.mem_singleton.mp hh
      subst hh0
      have h0_eq : (h0 (Fin.last 0)).2 = ∅ := rfl
      refine fkg_sum_bound_of_inner_outer (baseExp := asymLowerBeta r s)
        (availExp := fun _ ↦ asymLineGamma r s) (α_inner := -((s : ℝ) / (r : ℝ)))
        (α_out := asymLowerBeta r s m) hp hη0 hη1 ?_ ?_ ?_ ?_
      · intro b _; split_ifs with hb0
        · subst hb0; rwa [asymLowerBeta_zero]
        · rw [h0_eq, periodicClumpsIn_empty_of_pos (by omega), Finset.card_empty, Nat.cast_zero]
          positivity
      · intro a ha; have ha0 : a = 0 := by simp at ha; omega
        subst ha0; simpa using hnp
      · intro a ha; have ha0 : a = 0 := by simp at ha; omega
        subst ha0; rw [Nat.sub_zero, asymLineGamma_eq_sub (by omega)]; linarith
      · intro b hb; have hbm : b < m := Finset.mem_range.mp hb
        rw [asymLowerBeta_def, asymLowerBeta_def, Nat.cast_sub hbm.le]; ring_nf; exact le_rfl

/-- Base horizontal step ($\ell = 1$): $H^{(1)}_m \le_{\mathrm{p}} \alpha(m)$. -/
private lemma asymLower_base_horiz {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s < r) {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-asymLineGamma r s))
    (hV1 : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerVertCount r s ρ (n p) ξ₀ 1 m : ℝ≥0∞)) (asymLowerBeta r s m))
    (m : ℕ) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerHorizCount r s ρ (n p) ξ₀ 1 m : ℝ≥0∞)) (asymLowerAlpha r s m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp_rw [asymLowerHorizCount_zero_m, asymLowerAlpha_zero]
    exact powerUpper_of_isLittleO_natCast hn
  let C_const : ℝ := (m : ℝ) * ((2 * (3 * ρ) + 1) ^ m : ℝ) *
    ((((#(Finset.Icc 0 (r - 2)) : ℕ) : ℝ) * ((2 * ρ + 1) ^ (r + 1) : ℝ) + 1) ^ m)
  refine powerUpper_fkg_horiz_step (H := Fin 2 → Finset ℤ × Finset ℤ)
    (thresh := r) (ρ := ρ) (m := m) (a_min := 0) (a_max := r - 2) (n := n)
    (hist := fun p ξ₀ ↦ asymLowerHistory r s ρ (n p) ξ₀ 1)
    (R := fun _ h ↦ (h (Fin.last 1)).1) (C_fn := fun _ h ↦ (h (Fin.last 1)).2)
    (avail := fun p h a ↦ periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last 1)).2)
    (C_const := C_const) (by positivity)
    (fun p _ _ heq ↦ asymLowerHorizCount_congr_box heq 1 m) ?_
  intro η hη0 hη1
  let G : unitInterval → Finset (Fin 2 → Finset ℤ × Finset ℤ) := fun p ↦
    (lineLowerHistSpace (n p) 1).filter fun h ↦
      (h (Fin.last 1)).1 = ∅ ∧
      periodicClumpsIn (n p) (3 * ρ) (r - 1) (h (Fin.last 1)).2 = ∅ ∧
      ∀ a ∈ Finset.Icc 1 (r - 2),
        (#(periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last 1)).2) : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerBeta r s a)
  have hC1_eq : ∀ p ξ₀, (asymLowerHistory r s ρ (n p) ξ₀ 1 (Fin.last 1)).2 =
      (asymLowerState r s ρ (n p) ξ₀ 1).2 := fun p ξ₀ ↦ by
    rw [asymLowerHistory_apply, asymLowerState_def, show 2 * 1 = 2 * (0 + 1) by omega,
      asymLowerHalfState_two_mul_succ]; rfl
  have hR1_eq : ∀ p ξ₀, (asymLowerHistory r s ρ (n p) ξ₀ 1 (Fin.last 1)).1 = ∅ := fun p ξ₀ ↦ by
    rw [asymLowerHistory_apply, show (Fin.last 1 : Fin 2).1 = 2 * 0 + 1 by rfl,
      asymLowerHalfState_two_mul_add_one]
    simp [asymLowerHalfState_zero]
  have hwhp_no : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | periodicClumpsIn (n p) (3 * ρ) (r - 1)
        (asymLowerState r s ρ (n p) ξ₀ 1).2 = ∅}) := by
    have hpu0 := hV1 (r - 1)
    rw [asymLowerBeta_pred (by omega : 1 ≤ r)] at hpu0
    have h0 := (powerUpper_natCast_iff_of_nonpos le_rfl).mp hpu0
    have hm_set : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (asymLowerState r s ρ (n p) ξ₀ 1).2 = ∅} :=
      fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerState_def, asymLowerHalfState_congr_box heq]
    rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_set)]
    refine tendsto_measureReal_zero_of_eventually_subset h0 (Eventually.of_forall fun p ξ₀ hne ↦ ?_)
    rw [Set.mem_ofPred_eq, asymLowerVertCount_pos_m (by omega : 1 ≤ r - 1)]
    exact Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hwhp_a : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ ⋂ a ∈ Finset.Icc 1 (r - 2), {ξ₀ : Set (ℤ × ℤ) |
        (asymLowerVertCount r s ρ (n p) ξ₀ 1 a : ℝ) ≤ η * (p : ℝ) ^ (-asymLowerBeta r s a)}) := by
    refine withHighProb_biInter_finset (Finset.Icc 1 (r - 2)) (fun a _ ↦ Eventually.of_forall
      fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerVertCount_congr_box heq]) (fun a _ ↦ ?_)
    exact withHighProb_le_eta_rpow_of_powerUpper hη0
      (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerVertCount_congr_box heq]) (hV1 a)
  have hwhpG : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | asymLowerHistory r s ρ (n p) ξ₀ 1 ∈ G p}) := by
    have hm_no : ∀ᶠ p in smallProbFilter, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (asymLowerState r s ρ (n p) ξ₀ 1).2 = ∅} :=
      Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerState_def, asymLowerHalfState_congr_box heq]
    have hm_a : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ a ∈ Finset.Icc 1 (r - 2),
        {ξ₀ : Set (ℤ × ℤ) | (asymLowerVertCount r s ρ (n p) ξ₀ 1 a : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerBeta r s a)}) :=
      Eventually.of_forall fun p ↦ (Finset.Icc 1 (r - 2)).measurableSet_biInter fun a _ ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerVertCount_congr_box heq]
    refine (hwhp_no.inter hwhp_a hm_no hm_a).mono (Eventually.of_forall fun p ξ₀ ⟨hno, ha⟩ ↦ ?_)
    simp only [G, Set.mem_ofPred_eq, Finset.mem_filter, mem_lineLowerHistSpace]
    refine ⟨fun j ↦ by
        rw [asymLowerHistory_apply]
        exact asymLowerHalfState_subset_Ico r s ρ (n p) ξ₀ j.1,
      hR1_eq p ξ₀, by rwa [hC1_eq], fun a haI ↦ ?_⟩
    have hmem := Set.mem_iInter₂.mp ha a haI
    rw [Set.mem_ofPred_eq, asymLowerVertCount_pos_m (Finset.mem_Icc.mp haI).1, ← hC1_eq] at hmem
    exact hmem
  refine ⟨G, hwhpG, ?_⟩
  filter_upwards [eventually_pos_smallProbFilter,
    eventually_natCast_le_mul_rpow_of_isLittleO hη0 hn] with p hp hnp
  refine ⟨fun h _ ↦ measurableSet_asymLowerHistory_eq r s ρ (n p) 1 h,
    fun _ _ _ _ heqL hsubLc hξ' ↦
      asymLowerHistory_eq_of_eq_on_blue_of_subset_compl heqL hsubLc hξ',
    fun ξ₀ _ ↦ ?_, fun h hh ξ₀ _ y hy ↦ ?_, fun h hh ↦ ?_⟩
  · rw [asymLowerHorizCount_pos_m hm, asymLowerState_def, show 2 * 1 = 2 * (0 + 1) by omega,
      asymLowerHalfState_two_mul_succ, hR1_eq, periodicClumpsIn_empty_of_pos hm, Finset.sdiff_empty]
    have hR1' : (asymLowerHalfState r s ρ (n p) ξ₀ 1).1 = ∅ := by
      simpa [asymLowerHistory_apply] using hR1_eq p ξ₀
    have hC1' : (asymLowerHistory r s ρ (n p) ξ₀ 1 (Fin.last 1)).2 =
        (asymLowerHalfState r s ρ (n p) ξ₀ 1).2 := by
      simp [asymLowerHistory_apply]
    rw [hR1', hC1']
  · simp only [G, Finset.mem_filter] at hh
    obtain ⟨_, hR0, hno, _⟩ := hh
    rcases Nat.eq_zero_or_pos (n p) with hn0 | hn1
    · have hsub := lineLowerHorizSat_subset_Ico (thresh := r) (ρ := ρ) (n := 0)
        (R := (h (Fin.last 1)).1) (C := (h (Fin.last 1)).2) (by rw [hR0]; simp) ξ₀
      have hyI : y ∈ Finset.Ico (0 : ℤ) 0 := hsub (by simpa [hn0] using (Finset.mem_sdiff.mp hy).1)
      simp at hyI
    · have hno' : periodicClumpsIn (n p) (3 * ρ) (r - 2 + 1) (h (Fin.last 1)).2 = ∅ := by
        simpa [show r - 2 + 1 = r - 1 by omega] using hno
      obtain ⟨x, hxI, A, hAsub, hAle, _, K, hKsub, hKcard, hKξ⟩ :=
        exists_horiz_sat_witness_bounded (C_prev := ∅) hn1 hno' hy
      refine ⟨#A, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hAle⟩, x, hxI, ?_, K, hKsub, hKcard, hKξ⟩
      rcases Nat.eq_zero_or_pos #A with hA0 | hApos
      · exact Or.inl hA0
      · refine Or.inr ⟨A, ?_, Finset.card_pos.mp hApos, ?_⟩
        · rw [mem_periodicClumpsIn]
          exact ⟨fun u hu ↦ (Finset.mem_filter.mp (hAsub hu)).2,
            isPeriodicClump_of_subset_periodicBall hn1 (hAsub.trans (Finset.filter_subset _ _))⟩
        · rw [periodicDist_symm]
          exact (mem_periodicBall.mp (Finset.filter_subset _ _ (hAsub (Finset.min'_mem A _)))).2
  · simp only [G, Finset.mem_filter] at hh
    obtain ⟨_, hR0, _, hba⟩ := hh
    refine fkg_sum_bound_of_inner_outer (baseExp := asymLowerAlpha r s)
      (availExp := asymLowerBeta r s) (α_inner := (s : ℝ) / (r : ℝ) - 2)
      (α_out := asymLowerAlpha r s m) hp hη0 hη1 ?_ ?_ ?_ ?_
    · intro b _; split_ifs with hb0
      · subst hb0; rwa [asymLowerAlpha_zero]
      · rw [hR0, periodicClumpsIn_empty_of_pos (by omega), Finset.card_empty, Nat.cast_zero]
        positivity
    · intro a ha; split_ifs with ha0
      · subst ha0; rwa [asymLowerBeta_zero]
      · exact hba a (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp ha).2⟩)
    · intro a ha
      exact asymLowerHoriz_base_inner_le hsr (Finset.mem_Icc.mp ha).2 (by omega)
    · intro b hb; have hbm : b < m := Finset.mem_range.mp hb
      rw [asymLowerAlpha_def, asymLowerAlpha_def, Nat.cast_sub hbm.le]; ring_nf; exact le_rfl

/-- Inductive vertical step ($k + 1 \to k + 2$):
$\Delta V^{(k + 2)}_m \le_{\mathrm{p}} \beta'(k + 2, m)$. -/
private lemma asymLower_step_vert {r s ρ k : ℕ} (hsr : s < r) {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-asymLineGamma r s))
    (hV : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerVertCount r s ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞)) (asymLowerBeta r s m))
    (hDH : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
      (asymLowerAlphaPrime r s (k + 1) m))
    (m : ℕ) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerDeltaVertCount r s ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
      (asymLowerBetaPrime r s (k + 2) m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : ∀ p ξ₀, asymLowerDeltaVertCount r s ρ (n p) ξ₀ (k + 2) 0 = 0 := fun p ξ₀ ↦ by
      rw [asymLowerDeltaVertCount_def, asymLowerVertCount_zero_m, asymLowerVertCount_zero_m,
        Nat.sub_self]
    simp_rw [hzero]; exact powerUpper_zero_natCast _
  let step : ℕ := 2 * (k + 1)
  let prevIdx : Fin (step + 1) := ⟨2 * k, by omega⟩
  let C_const : ℝ := (m : ℝ) * ((2 * (3 * ρ) + 1) ^ m : ℝ) *
    ((((#(Finset.Icc 1 s) : ℕ) : ℝ) * ((2 * ρ + 1) ^ (s + 1) : ℝ) + 1) ^ m)
  refine powerUpper_fkg_vert_step (H := Fin (step + 1) → Finset ℤ × Finset ℤ)
    (thresh := s) (ρ := ρ) (m := m) (a_min := 1) (a_max := s) (n := n)
    (hist := fun p ξ₀ ↦ asymLowerHistory r s ρ (n p) ξ₀ step)
    (R := fun _ h ↦ (h (Fin.last step)).1) (C_fn := fun _ h ↦ (h (Fin.last step)).2)
    (avail := fun p h a ↦
      periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last step)).1 \
        periodicClumpsIn (n p) (3 * ρ) a (h prevIdx).1)
    (C_const := C_const) (by positivity)
    (fun p _ _ heq ↦ asymLowerDeltaVertCount_congr_box heq (k + 2) m) ?_
  intro η hη0 hη1
  let G : unitInterval → Finset (Fin (step + 1) → Finset ℤ × Finset ℤ) := fun p ↦
    (lineLowerHistSpace (n p) step).filter fun h ↦
      (∀ b ∈ Finset.Icc 1 (m - 1),
        (#(periodicClumpsIn (n p) (3 * ρ) b (h (Fin.last step)).2) : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerBeta r s b)) ∧
      (∀ a ∈ Finset.Icc 1 s,
        (#(periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last step)).1 \
            periodicClumpsIn (n p) (3 * ρ) a (h prevIdx).1) : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerAlphaPrime r s (k + 1) a))
  have hwhp_b : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ ⋂ b ∈ Finset.Icc 1 (m - 1), {ξ₀ : Set (ℤ × ℤ) |
        (asymLowerVertCount r s ρ (n p) ξ₀ (k + 1) b : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerBeta r s b)}) :=
    withHighProb_biInter_finset (Finset.Icc 1 (m - 1))
      (fun b _ ↦ Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerVertCount_congr_box heq])
      (fun b _ ↦ withHighProb_le_eta_rpow_of_powerUpper hη0
        (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerVertCount_congr_box heq]) (hV b))
  have hwhp_a : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ ⋂ a ∈ Finset.Icc 1 s, {ξ₀ : Set (ℤ × ℤ) |
        (asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (k + 1) a : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerAlphaPrime r s (k + 1) a)}) :=
    withHighProb_biInter_finset (Finset.Icc 1 s)
      (fun a _ ↦ Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerDeltaHorizCount_congr_box heq])
      (fun a _ ↦ withHighProb_le_eta_rpow_of_powerUpper hη0
        (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerDeltaHorizCount_congr_box heq]) (hDH a))
  have hwhpG : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | asymLowerHistory r s ρ (n p) ξ₀ step ∈ G p}) := by
    have hm_b : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ b ∈ Finset.Icc 1 (m - 1),
        {ξ₀ : Set (ℤ × ℤ) | (asymLowerVertCount r s ρ (n p) ξ₀ (k + 1) b : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerBeta r s b)}) :=
      Eventually.of_forall fun p ↦ (Finset.Icc 1 (m - 1)).measurableSet_biInter fun b _ ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerVertCount_congr_box heq]
    have hm_a : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ a ∈ Finset.Icc 1 s,
        {ξ₀ : Set (ℤ × ℤ) | (asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (k + 1) a : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerAlphaPrime r s (k + 1) a)}) :=
      Eventually.of_forall fun p ↦ (Finset.Icc 1 s).measurableSet_biInter fun a _ ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerDeltaHorizCount_congr_box heq]
    refine (hwhp_b.inter hwhp_a hm_b hm_a).mono (Eventually.of_forall fun p ξ₀ ⟨hb, ha⟩ ↦ ?_)
    simp only [G, Set.mem_ofPred_eq, Finset.mem_filter, mem_lineLowerHistSpace]
    refine ⟨fun j ↦ by
        rw [asymLowerHistory_apply]
        exact asymLowerHalfState_subset_Ico r s ρ (n p) ξ₀ j.1,
      fun b hbI ↦ ?_, fun a haI ↦ ?_⟩
    · have hmem := Set.mem_iInter₂.mp hb b hbI
      rw [Set.mem_ofPred_eq, asymLowerVertCount_pos_m (Finset.mem_Icc.mp hbI).1,
        asymLowerState_def] at hmem
      simpa [asymLowerHistory_apply, step] using hmem
    · have hmem := Set.mem_iInter₂.mp ha a haI
      rw [Set.mem_ofPred_eq, asymLowerDeltaHorizCount_succ_eq_sdiff (Finset.mem_Icc.mp haI).1,
        asymLowerState_def, asymLowerState_def] at hmem
      simpa [asymLowerHistory_apply, step, prevIdx] using hmem
  refine ⟨G, hwhpG, ?_⟩
  filter_upwards [eventually_pos_smallProbFilter,
    eventually_natCast_le_mul_rpow_of_isLittleO hη0 hn] with p hp hnp
  refine ⟨fun h _ ↦ measurableSet_asymLowerHistory_eq r s ρ (n p) step h,
    fun _ _ _ _ heqL hsubLc hξ' ↦
      asymLowerHistory_eq_of_eq_on_blue_of_subset_compl heqL hsubLc hξ',
    fun ξ₀ _ ↦ ?_, fun h hh ξ₀ hξh c hc ↦ ?_, fun h hh ↦ ?_⟩
  · rw [asymLowerDeltaVertCount_succ_eq_sdiff hm ξ₀ (k + 1)]
    have hC_next : (asymLowerState r s ρ (n p) ξ₀ (k + 2)).2 =
        lineLowerVertSat s ρ (n p)
          (asymLowerHistory r s ρ (n p) ξ₀ step (Fin.last step)).1
          (asymLowerHistory r s ρ (n p) ξ₀ step (Fin.last step)).2 ξ₀ := by
      rw [asymLowerState_def, show 2 * (k + 2) = 2 * ((k + 1) + 1) by omega,
        asymLowerHalfState_two_mul_succ, asymLowerHalfState_two_mul_add_one]
      simp [asymLowerHistory_apply, step]
    rw [hC_next, asymLowerState_def]
    simp [asymLowerHistory_apply, step]
  · simp only [G, Finset.mem_filter] at hh
    rcases Nat.eq_zero_or_pos (n p) with hn0 | hn1
    · have hsp := (mem_lineLowerHistSpace.mp hh.1 (Fin.last step)).2
      have hsub := lineLowerVertSat_subset_Ico (thresh := s) (ρ := ρ) (n := 0)
        (R := (h (Fin.last step)).1) (C := (h (Fin.last step)).2) (by simpa [hn0] using hsp) ξ₀
      have hcI : c ∈ Finset.Ico (0 : ℤ) 0 := hsub (by simpa [hn0] using (Finset.mem_sdiff.mp hc).1)
      simp at hcI
    · obtain ⟨y, hyI, A, hAsub, hAle, hnew, K, hKsub, hKcard, hKξ⟩ :=
        exists_vert_sat_witness_capped (R_prev := (h prevIdx).1) hn1 hc
      have hRp_sub : (h prevIdx).1 ⊆ (h (Fin.last step)).1 := by
        rw [← hξh, asymLowerHistory_apply, asymLowerHistory_apply]
        exact asymLowerHalfState_mono_rows r s ρ (n p) ξ₀ (by dsimp [prevIdx, step]; omega)
      have hc_not_prev : c ∉ lineLowerVertSat s ρ (n p) (h prevIdx).1 (h (Fin.last step)).2 ξ₀ := by
        have hc_notC : c ∉ (h (Fin.last step)).2 := (Finset.mem_sdiff.mp hc).2
        have hCeq : (h (Fin.last step)).2 =
            lineLowerVertSat s ρ (n p) (h prevIdx).1 (asymLowerHalfState r s ρ (n p) ξ₀ (2 * k)).2
              ξ₀ := by
          rw [← hξh, asymLowerHistory_apply, asymLowerHistory_apply]
          change (asymLowerHalfState r s ρ (n p) ξ₀ (2 * (k + 1))).2 = _
          rw [asymLowerHalfState_two_mul_succ, asymLowerHalfState_two_mul_add_one]
        have hc_not1 : c ∉ lineLowerVertSat s ρ (n p) (h prevIdx).1
            (asymLowerHalfState r s ρ (n p) ξ₀ (2 * k)).2 ξ₀ := by
          rwa [← hCeq]
        have hC_sub : (asymLowerHalfState r s ρ (n p) ξ₀ (2 * k)).2 ⊆ (h (Fin.last step)).2 := by
          rw [← hξh, asymLowerHistory_apply]
          exact asymLowerHalfState_mono_cols r s ρ (n p) ξ₀ (by dsimp [step]; omega)
        exact notMem_lineLowerVertSat_of_subset hn1 hC_sub hc_notC hc_not1
      obtain ⟨hA1, hAnot⟩ := hnew hRp_sub hc_not_prev
      refine ⟨#A, Finset.mem_Icc.mpr ⟨hA1, hAle⟩, y, hyI,
        Or.inr ⟨A, ?_, Finset.card_pos.mp hA1, ?_⟩, K, hKsub, hKcard, hKξ⟩
      · rw [Finset.mem_sdiff, mem_periodicClumpsIn, mem_periodicClumpsIn]
        exact ⟨⟨fun u hu ↦ (Finset.mem_filter.mp (hAsub hu)).2,
          isPeriodicClump_of_subset_periodicBall hn1 (hAsub.trans (Finset.filter_subset _ _))⟩,
          fun hmem ↦ hAnot hmem.1⟩
      · rw [periodicDist_symm]
        exact (mem_periodicBall.mp (Finset.filter_subset _ _ (hAsub (Finset.min'_mem A _)))).2
  · simp only [G, Finset.mem_filter] at hh
    obtain ⟨_, hbb, hba⟩ := hh
    refine fkg_sum_bound_of_inner_outer (baseExp := asymLowerBeta r s)
      (availExp := asymLowerAlphaPrime r s (k + 1))
      (α_inner := ((k + 1 : ℕ) : ℝ) * ((s : ℝ) / (r : ℝ) - 1) - (s : ℝ) / (r : ℝ))
      (α_out := asymLowerBetaPrime r s (k + 2) m) hp hη0 hη1 ?_ ?_ ?_ ?_
    · intro b hb; split_ifs with hb0
      · subst hb0; rwa [asymLowerBeta_zero]
      · exact hbb b (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩)
    · intro a ha
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
      simp only [ha0, ↓reduceIte]; exact hba a ha
    · intro a ha
      exact asymLowerVert_step_inner_le hsr (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
    · intro b hb
      exact asymLowerVert_step_outer_le hsr (Finset.mem_range.mp hb)

/-- Inductive horizontal step ($k + 1 \to k + 2$):
$\Delta H^{(k + 2)}_m \le_{\mathrm{p}} \alpha'(k + 2, m)$. -/
private lemma asymLower_step_horiz {r s ρ k : ℕ} (hs : 2 ≤ s) (hsr : s < r) {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-asymLineGamma r s))
    (hH : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerHorizCount r s ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞)) (asymLowerAlpha r s m))
    (hV_next : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerVertCount r s ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞)) (asymLowerBeta r s m))
    (hDV_next : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerDeltaVertCount r s ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
      (asymLowerBetaPrime r s (k + 2) m))
    (m : ℕ) :
    PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
      (asymLowerAlphaPrime r s (k + 2) m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hzero : ∀ p ξ₀, asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (k + 2) 0 = 0 := fun p ξ₀ ↦ by
      rw [asymLowerDeltaHorizCount_def, asymLowerHorizCount_zero_m, asymLowerHorizCount_zero_m,
        Nat.sub_self]
    simp_rw [hzero]; exact powerUpper_zero_natCast _
  let step : ℕ := 2 * (k + 1) + 1
  let prevIdx : Fin (step + 1) := ⟨2 * (k + 1), by omega⟩
  let C_const : ℝ := (m : ℝ) * ((2 * (3 * ρ) + 1) ^ m : ℝ) *
    ((((#(Finset.Icc 1 (r - 2)) : ℕ) : ℝ) * ((2 * ρ + 1) ^ (r + 1) : ℝ) + 1) ^ m)
  refine powerUpper_fkg_horiz_step (H := Fin (step + 1) → Finset ℤ × Finset ℤ)
    (thresh := r) (ρ := ρ) (m := m) (a_min := 1) (a_max := r - 2) (n := n)
    (hist := fun p ξ₀ ↦ asymLowerHistory r s ρ (n p) ξ₀ step)
    (R := fun _ h ↦ (h (Fin.last step)).1) (C_fn := fun _ h ↦ (h (Fin.last step)).2)
    (avail := fun p h a ↦
      periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last step)).2 \
        periodicClumpsIn (n p) (3 * ρ) a (h prevIdx).2)
    (C_const := C_const) (by positivity)
    (fun p _ _ heq ↦ asymLowerDeltaHorizCount_congr_box heq (k + 2) m) ?_
  intro η hη0 hη1
  let G : unitInterval → Finset (Fin (step + 1) → Finset ℤ × Finset ℤ) := fun p ↦
    (lineLowerHistSpace (n p) step).filter fun h ↦
      periodicClumpsIn (n p) (3 * ρ) (r - 1) (h (Fin.last step)).2 = ∅ ∧
      (∀ b ∈ Finset.Icc 1 (m - 1),
        (#(periodicClumpsIn (n p) (3 * ρ) b (h (Fin.last step)).1) : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerAlpha r s b)) ∧
      (∀ a ∈ Finset.Icc 1 (r - 2),
        (#(periodicClumpsIn (n p) (3 * ρ) a (h (Fin.last step)).2 \
            periodicClumpsIn (n p) (3 * ρ) a (h prevIdx).2) : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerBetaPrime r s (k + 2) a))
  have hCnext_eq : ∀ p ξ₀, (asymLowerHistory r s ρ (n p) ξ₀ step (Fin.last step)).2 =
      (asymLowerState r s ρ (n p) ξ₀ (k + 2)).2 := fun p ξ₀ ↦ by
    rw [asymLowerHistory_apply, asymLowerState_def, show 2 * (k + 2) = 2 * ((k + 1) + 1) by omega,
      asymLowerHalfState_two_mul_succ]; rfl
  have hRcur_eq : ∀ p ξ₀, (asymLowerHistory r s ρ (n p) ξ₀ step (Fin.last step)).1 =
      (asymLowerState r s ρ (n p) ξ₀ (k + 1)).1 := fun p ξ₀ ↦ by
    rw [asymLowerHistory_apply, asymLowerState_def]
    change (asymLowerHalfState r s ρ (n p) ξ₀ (2 * (k + 1) + 1)).1 = _
    rw [asymLowerHalfState_two_mul_add_one]
  have hwhp_no : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | periodicClumpsIn (n p) (3 * ρ) (r - 1)
        (asymLowerState r s ρ (n p) ξ₀ (k + 2)).2 = ∅}) := by
    have hpu0 := hV_next (r - 1)
    rw [asymLowerBeta_pred (by omega : 1 ≤ r)] at hpu0
    have h0 := (powerUpper_natCast_iff_of_nonpos le_rfl).mp hpu0
    have hm_set : ∀ p, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (asymLowerState r s ρ (n p) ξ₀ (k + 2)).2 = ∅} :=
      fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerState_def, asymLowerHalfState_congr_box heq]
    rw [withHighProb_iff_tendsto_compl_zero (Eventually.of_forall hm_set)]
    refine tendsto_measureReal_zero_of_eventually_subset h0 (Eventually.of_forall fun p ξ₀ hne ↦ ?_)
    rw [Set.mem_ofPred_eq, asymLowerVertCount_pos_m (by omega : 1 ≤ r - 1)]
    exact Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hwhp_b : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ ⋂ b ∈ Finset.Icc 1 (m - 1), {ξ₀ : Set (ℤ × ℤ) |
        (asymLowerHorizCount r s ρ (n p) ξ₀ (k + 1) b : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerAlpha r s b)}) :=
    withHighProb_biInter_finset (Finset.Icc 1 (m - 1))
      (fun b _ ↦ Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerHorizCount_congr_box heq])
      (fun b _ ↦ withHighProb_le_eta_rpow_of_powerUpper hη0
        (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerHorizCount_congr_box heq]) (hH b))
  have hwhp_a : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ ⋂ a ∈ Finset.Icc 1 (r - 2), {ξ₀ : Set (ℤ × ℤ) |
        (asymLowerDeltaVertCount r s ρ (n p) ξ₀ (k + 2) a : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerBetaPrime r s (k + 2) a)}) :=
    withHighProb_biInter_finset (Finset.Icc 1 (r - 2))
      (fun a _ ↦ Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerDeltaVertCount_congr_box heq])
      (fun a _ ↦ withHighProb_le_eta_rpow_of_powerUpper hη0
        (fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerDeltaVertCount_congr_box heq]) (hDV_next a))
  have hwhpG : WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | asymLowerHistory r s ρ (n p) ξ₀ step ∈ G p}) := by
    have hm_no : ∀ᶠ p in smallProbFilter, MeasurableSet {ξ₀ : Set (ℤ × ℤ) |
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (asymLowerState r s ρ (n p) ξ₀ (k + 2)).2 = ∅} :=
      Eventually.of_forall fun p ↦ measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
        simp [asymLowerState_def, asymLowerHalfState_congr_box heq]
    have hm_b : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ b ∈ Finset.Icc 1 (m - 1),
        {ξ₀ : Set (ℤ × ℤ) | (asymLowerHorizCount r s ρ (n p) ξ₀ (k + 1) b : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerAlpha r s b)}) :=
      Eventually.of_forall fun p ↦ (Finset.Icc 1 (m - 1)).measurableSet_biInter fun b _ ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerHorizCount_congr_box heq]
    have hm_a : ∀ᶠ p in smallProbFilter, MeasurableSet (⋂ a ∈ Finset.Icc 1 (r - 2),
        {ξ₀ : Set (ℤ × ℤ) | (asymLowerDeltaVertCount r s ρ (n p) ξ₀ (k + 2) a : ℝ) ≤
          η * (p : ℝ) ^ (-asymLowerBetaPrime r s (k + 2) a)}) :=
      Eventually.of_forall fun p ↦ (Finset.Icc 1 (r - 2)).measurableSet_biInter fun a _ ↦
        measurableSet_of_congr_box (n := n p) fun _ _ heq ↦ by
          simp [asymLowerDeltaVertCount_congr_box heq]
    have h12 := hwhp_no.inter hwhp_b hm_no hm_b
    have hm12 : ∀ᶠ p in smallProbFilter, MeasurableSet ({ξ₀ : Set (ℤ × ℤ) |
        periodicClumpsIn (n p) (3 * ρ) (r - 1) (asymLowerState r s ρ (n p) ξ₀ (k + 2)).2 = ∅} ∩
        ⋂ b ∈ Finset.Icc 1 (m - 1), {ξ₀ : Set (ℤ × ℤ) |
          (asymLowerHorizCount r s ρ (n p) ξ₀ (k + 1) b : ℝ) ≤
            η * (p : ℝ) ^ (-asymLowerAlpha r s b)}) := by
      filter_upwards [hm_no, hm_b] with p h1 h2; exact h1.inter h2
    refine (h12.inter hwhp_a hm12 hm_a).mono (Eventually.of_forall fun p ξ₀ ⟨⟨hno, hb⟩, ha⟩ ↦ ?_)
    simp only [G, Set.mem_ofPred_eq, Finset.mem_filter, mem_lineLowerHistSpace]
    refine ⟨fun j ↦ by
        rw [asymLowerHistory_apply]
        exact asymLowerHalfState_subset_Ico r s ρ (n p) ξ₀ j.1,
      by rwa [hCnext_eq], fun b hbI ↦ ?_, fun a haI ↦ ?_⟩
    · have hmem := Set.mem_iInter₂.mp hb b hbI
      rw [Set.mem_ofPred_eq, asymLowerHorizCount_pos_m (Finset.mem_Icc.mp hbI).1,
        ← hRcur_eq] at hmem
      exact hmem
    · have hmem := Set.mem_iInter₂.mp ha a haI
      rw [Set.mem_ofPred_eq, asymLowerDeltaVertCount_succ_eq_sdiff (Finset.mem_Icc.mp haI).1,
        ← hCnext_eq, asymLowerState_def] at hmem
      simpa [asymLowerHistory_apply, prevIdx] using hmem
  refine ⟨G, hwhpG, ?_⟩
  filter_upwards [eventually_pos_smallProbFilter,
    eventually_natCast_le_mul_rpow_of_isLittleO hη0 hn] with p hp hnp
  refine ⟨fun h _ ↦ measurableSet_asymLowerHistory_eq r s ρ (n p) step h,
    fun _ _ _ _ heqL hsubLc hξ' ↦
      asymLowerHistory_eq_of_eq_on_blue_of_subset_compl heqL hsubLc hξ',
    fun ξ₀ _ ↦ ?_, fun h hh ξ₀ hξh y hy ↦ ?_, fun h hh ↦ ?_⟩
  · rw [asymLowerDeltaHorizCount_succ_eq_sdiff hm ξ₀ (k + 1), ← hRcur_eq]
    have hR_next : (asymLowerState r s ρ (n p) ξ₀ (k + 2)).1 =
        lineLowerHorizSat r ρ (n p)
          (asymLowerHistory r s ρ (n p) ξ₀ step (Fin.last step)).1
          (asymLowerHistory r s ρ (n p) ξ₀ step (Fin.last step)).2 ξ₀ := by
      rw [asymLowerState_def, show 2 * (k + 2) = 2 * ((k + 1) + 1) by omega,
        asymLowerHalfState_two_mul_succ]
      simp [asymLowerHistory_apply, step]
    rw [hR_next]
  · simp only [G, Finset.mem_filter] at hh
    obtain ⟨hsp, hno, _, _⟩ := hh
    rcases Nat.eq_zero_or_pos (n p) with hn0 | hn1
    · have hsubR := (mem_lineLowerHistSpace.mp hsp (Fin.last step)).1
      have hsub := lineLowerHorizSat_subset_Ico (thresh := r) (ρ := ρ) (n := 0)
        (R := (h (Fin.last step)).1) (C := (h (Fin.last step)).2) (by simpa [hn0] using hsubR) ξ₀
      have hyI : y ∈ Finset.Ico (0 : ℤ) 0 := hsub (by simpa [hn0] using (Finset.mem_sdiff.mp hy).1)
      simp at hyI
    · have hno' : periodicClumpsIn (n p) (3 * ρ) (r - 2 + 1) (h (Fin.last step)).2 = ∅ := by
        simpa [show r - 2 + 1 = r - 1 by omega] using hno
      obtain ⟨x, hxI, A, hAsub, hAle, hnew, K, hKsub, hKcard, hKξ⟩ :=
        exists_horiz_sat_witness_bounded (C_prev := (h prevIdx).2) hn1 hno' hy
      have hCp_sub : (h prevIdx).2 ⊆ (h (Fin.last step)).2 := by
        rw [← hξh, asymLowerHistory_apply, asymLowerHistory_apply]
        exact asymLowerHalfState_mono_cols r s ρ (n p) ξ₀ (by dsimp [prevIdx, step]; omega)
      have hy_not_prev :
          y ∉ lineLowerHorizSat r ρ (n p) (h (Fin.last step)).1 (h prevIdx).2 ξ₀ := by
        have hy_notR : y ∉ (h (Fin.last step)).1 := (Finset.mem_sdiff.mp hy).2
        have hReq : (h (Fin.last step)).1 =
            lineLowerHorizSat r ρ (n p) (asymLowerHalfState r s ρ (n p) ξ₀ (2 * k + 1)).1
              (h prevIdx).2 ξ₀ := by
          rw [← hξh, hRcur_eq, asymLowerState_def, asymLowerHalfState_two_mul_succ]
          have hCprev : (asymLowerHalfState r s ρ (n p) ξ₀ (2 * k + 1)).2 =
              (asymLowerHistory r s ρ (n p) ξ₀ step prevIdx).2 := by
            rw [asymLowerHistory_apply]
            change _ = (asymLowerHalfState r s ρ (n p) ξ₀ (2 * (k + 1))).2
            rw [asymLowerHalfState_two_mul_succ]
          rw [hCprev]
        have hy_not1 : y ∉ lineLowerHorizSat r ρ (n p)
            (asymLowerHalfState r s ρ (n p) ξ₀ (2 * k + 1)).1 (h prevIdx).2 ξ₀ := by
          rwa [← hReq]
        have hR_sub :
            (asymLowerHalfState r s ρ (n p) ξ₀ (2 * k + 1)).1 ⊆ (h (Fin.last step)).1 := by
          rw [← hξh, asymLowerHistory_apply]
          exact asymLowerHalfState_mono_rows r s ρ (n p) ξ₀ (by dsimp [step]; omega)
        exact notMem_lineLowerHorizSat_of_subset hn1 hR_sub hy_notR hy_not1
      obtain ⟨hA1, hAnot⟩ := hnew hCp_sub hy_not_prev
      refine ⟨#A, Finset.mem_Icc.mpr ⟨hA1, hAle⟩, x, hxI,
        Or.inr ⟨A, ?_, Finset.card_pos.mp hA1, ?_⟩, K, hKsub, hKcard, hKξ⟩
      · rw [Finset.mem_sdiff, mem_periodicClumpsIn, mem_periodicClumpsIn]
        exact ⟨⟨fun u hu ↦ (Finset.mem_filter.mp (hAsub hu)).2,
          isPeriodicClump_of_subset_periodicBall hn1 (hAsub.trans (Finset.filter_subset _ _))⟩,
          fun hmem ↦ hAnot hmem.1⟩
      · rw [periodicDist_symm]
        exact (mem_periodicBall.mp (Finset.filter_subset _ _ (hAsub (Finset.min'_mem A _)))).2
  · simp only [G, Finset.mem_filter] at hh
    obtain ⟨_, _, hbb, hba⟩ := hh
    refine fkg_sum_bound_of_inner_outer (baseExp := asymLowerAlpha r s)
      (availExp := asymLowerBetaPrime r s (k + 2))
      (α_inner := ((s : ℝ) / (r : ℝ) - 2) + ((k + 1 : ℕ) : ℝ) * ((s : ℝ) / (r : ℝ) - 1))
      (α_out := asymLowerAlphaPrime r s (k + 2) m) hp hη0 hη1 ?_ ?_ ?_ ?_
    · intro b hb; split_ifs with hb0
      · subst hb0; rwa [asymLowerAlpha_zero]
      · exact hbb b (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hb; omega⟩)
    · intro a ha
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha).1; omega
      simp only [ha0, ↓reduceIte]; exact hba a ha
    · intro a ha
      exact asymLowerHoriz_step_inner_le hsr (by omega) (Finset.mem_Icc.mp ha).2
    · intro b hb
      exact asymLowerHoriz_step_outer_le hsr (Finset.mem_range.mp hb)

/-- **`\label{lemma-asym-lower-ind}`**: For $2 \le s < r$ and $n(p) \ll p^{-\gamma}$
($\gamma = (r - 1) s / r$), every round $\ell \ge 1$ of the asymmetric comparison dynamics
satisfies the clump-count upper-power bounds $V^{(\ell)}_m \le_{\mathrm{p}} \beta(m)$,
$H^{(\ell)}_m \le_{\mathrm{p}} \alpha(m)$,
$\Delta V^{(\ell)}_m \le_{\mathrm{p}} \beta'(\ell, m)$,
$\Delta H^{(\ell)}_m \le_{\mathrm{p}} \alpha'(\ell, m)$ for all $m \in \mathbb{N}$, and
$V^{(\ell)}_{r - 1} = 0$ with high probability. -/
theorem lemma_asym_lower_ind {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s < r) {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-asymLineGamma r s))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerVertCount r s ρ (n p) ξ₀ ℓ m : ℝ≥0∞)) (asymLowerBeta r s m)) ∧
    (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerHorizCount r s ρ (n p) ξ₀ ℓ m : ℝ≥0∞)) (asymLowerAlpha r s m)) ∧
    (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerDeltaVertCount r s ρ (n p) ξ₀ ℓ m : ℝ≥0∞))
      (asymLowerBetaPrime r s ℓ m)) ∧
    (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (asymLowerDeltaHorizCount r s ρ (n p) ξ₀ ℓ m : ℝ≥0∞))
      (asymLowerAlphaPrime r s ℓ m)) ∧
    Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | asymLowerVertCount r s ρ (n p) ξ₀ ℓ (r - 1) ≠ 0})
      smallProbFilter (nhds 0) := by
  have hind : ∀ k : ℕ,
      (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (asymLowerVertCount r s ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
        (asymLowerBeta r s m)) ∧
      (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (asymLowerHorizCount r s ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
        (asymLowerAlpha r s m)) ∧
      (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (asymLowerDeltaVertCount r s ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
        (asymLowerBetaPrime r s (k + 1) m)) ∧
      (∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
        (fun p ξ₀ ↦ (asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (k + 1) m : ℝ≥0∞))
        (asymLowerAlphaPrime r s (k + 1) m)) := by
    intro k; induction k with
    | zero =>
      have hV1 : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (asymLowerVertCount r s ρ (n p) ξ₀ 1 m : ℝ≥0∞)) (asymLowerBeta r s m) :=
        asymLower_base_vert hs hsr hn
      have hH1 : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (asymLowerHorizCount r s ρ (n p) ξ₀ 1 m : ℝ≥0∞)) (asymLowerAlpha r s m) :=
        asymLower_base_horiz hs hsr hn hV1
      refine ⟨hV1, hH1, fun m ↦ ?_, fun m ↦ ?_⟩
      · rw [asymLowerBetaPrime_one]
        exact (hV1 m).mono (Eventually.of_forall fun p ξ₀ ↦ by
          rw [asymLowerDeltaVertCount_def]
          exact_mod_cast Nat.sub_le (asymLowerVertCount r s ρ (n p) ξ₀ 1 m) _)
      · rw [asymLowerAlphaPrime_one]
        exact (hH1 m).mono (Eventually.of_forall fun p ξ₀ ↦ by
          rw [asymLowerDeltaHorizCount_def]
          exact_mod_cast Nat.sub_le (asymLowerHorizCount r s ρ (n p) ξ₀ 1 m) _)
    | succ k ih =>
      obtain ⟨hVk, hHk, _, hDHk⟩ := ih
      have hDV_next := asymLower_step_vert hsr hn hVk hDHk
      have hV_next : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (asymLowerVertCount r s ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
          (asymLowerBeta r s m) := fun m ↦ by
        have hadd := powerUpper_add_natCast (hVk m)
          ((hDV_next m).mono_exponent (asymLowerBetaPrime_le_beta hsr (by omega)))
        refine hadd.mono (Eventually.of_forall fun p ξ₀ ↦ ?_)
        have hmono : asymLowerVertCount r s ρ (n p) ξ₀ (k + 1) m ≤
            asymLowerVertCount r s ρ (n p) ξ₀ (k + 2) m :=
          asymLowerVertCount_mono r s ρ (n p) ξ₀ m (by omega)
        have heq : asymLowerVertCount r s ρ (n p) ξ₀ (k + 2) m =
            asymLowerVertCount r s ρ (n p) ξ₀ (k + 1) m +
              asymLowerDeltaVertCount r s ρ (n p) ξ₀ (k + 2) m := by
          rw [asymLowerDeltaVertCount_def, show k + 2 - 1 = k + 1 by omega]; omega
        exact_mod_cast heq.le
      have hDH_next := asymLower_step_horiz hs hsr hn hHk hV_next hDV_next
      have hH_next : ∀ m, PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
          (fun p ξ₀ ↦ (asymLowerHorizCount r s ρ (n p) ξ₀ (k + 2) m : ℝ≥0∞))
          (asymLowerAlpha r s m) := fun m ↦ by
        have hadd := powerUpper_add_natCast (hHk m)
          ((hDH_next m).mono_exponent (asymLowerAlphaPrime_le_alpha hsr (by omega)))
        refine hadd.mono (Eventually.of_forall fun p ξ₀ ↦ ?_)
        have hmono : asymLowerHorizCount r s ρ (n p) ξ₀ (k + 1) m ≤
            asymLowerHorizCount r s ρ (n p) ξ₀ (k + 2) m :=
          asymLowerHorizCount_mono r s ρ (n p) ξ₀ m (by omega)
        have heq : asymLowerHorizCount r s ρ (n p) ξ₀ (k + 2) m =
            asymLowerHorizCount r s ρ (n p) ξ₀ (k + 1) m +
              asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (k + 2) m := by
          rw [asymLowerDeltaHorizCount_def, show k + 2 - 1 = k + 1 by omega]; omega
        exact_mod_cast heq.le
      exact ⟨hV_next, hH_next, hDV_next, hDH_next⟩
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨hV, hH, hDV, hDH⟩ := hind k
  refine ⟨hV, hH, hDV, hDH, ?_⟩
  have hpu0 := hV (r - 1)
  rw [asymLowerBeta_pred (by omega : 1 ≤ r)] at hpu0
  exact (powerUpper_natCast_iff_of_nonpos le_rfl).mp hpu0

end AsymmetricInduction

/-! ### 3. Asymmetric periodic density and lower bound -/

section AsymmetricLowerBound

/-- **`\label{lemma-line-asym-lower}`**: For $2 \le s < r$, $0 < \delta \le s / r$, and
$p^{-(\gamma - \delta)} \ll n(p) \ll p^{-\gamma}$ where $\gamma = (r - 1) s / r$, the periodic
dynamics on $B_{n(p)}$ occupies $o(n(p)^2)$ sites in probability. -/
theorem lemma_line_asym_lower {r s ρ : ℕ} (hs : 2 ≤ s) (hsr : s < r)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ (s : ℝ) / (r : ℝ)) {n : unitInterval → ℕ}
    (hn_lb : (fun p : unitInterval ↦ (p : ℝ) ^ (-(asymLineGamma r s - δ))) =o[smallProbFilter]
      fun p ↦ (n p : ℝ))
    (hn_ub : (fun p : unitInterval ↦ (n p : ℝ)) =o[smallProbFilter]
      fun p ↦ (p : ℝ) ^ (-asymLineGamma r s)) :
    ∀ ε > 0, Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ε * (n p : ℝ) ^ 2 ≤
          ((crossGrowthPeriodicInf (lineGrowthZeroSet r s) ρ (n p) ξ₀).ncard : ℝ)})
      smallProbFilter (nhds 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsr_lt : (s : ℝ) / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by exact_mod_cast hsr)
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_nat_gt (asymLowerBeta r s 1 / (1 - (s : ℝ) / (r : ℝ)))
  let ℓ : ℕ := max 1 ℓ₀
  have hℓ1 : 1 ≤ ℓ := le_max_left _ _
  have hβ'_nonpos : asymLowerBetaPrime r s (ℓ + 1) 1 ≤ 0 := by
    have hℓ_gt : asymLowerBeta r s 1 / (1 - (s : ℝ) / (r : ℝ)) < (ℓ : ℝ) :=
      hℓ₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    have hmul : asymLowerBeta r s 1 < (ℓ : ℝ) * (1 - (s : ℝ) / (r : ℝ)) :=
      (div_lt_iff₀ (by linarith)).mp hℓ_gt
    rw [asymLowerBetaPrime_def, Nat.cast_add, Nat.cast_one]; linarith
  have hα'_nonpos : asymLowerAlphaPrime r s (ℓ + 1) 1 ≤ 0 := by
    have hlt := asymLowerAlpha_one_lt_beta_one hsr
    rw [asymLowerAlphaPrime_def]; rw [asymLowerBetaPrime_def] at hβ'_nonpos; linarith
  obtain ⟨hVℓ, hHℓ, _, _, _⟩ := lemma_asym_lower_ind (ρ := ρ) hs hsr hn_ub hℓ1
  obtain ⟨_, _, hDV, hDH, _⟩ := lemma_asym_lower_ind (ρ := ρ) hs hsr hn_ub (by omega : 1 ≤ ℓ + 1)
  have hDV0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | asymLowerDeltaVertCount r s ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos hβ'_nonpos).mp (hDV 1)
  have hDH0 : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0})
      smallProbFilter (nhds 0) :=
    (powerUpper_natCast_iff_of_nonpos hα'_nonpos).mp (hDH 1)
  have hdom : Tendsto (fun p ↦ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ¬ crossGrowthPeriodicInf (lineGrowthZeroSet r s) ρ (n p) ξ₀ ⊆
        lineLowerOcc (n p) (asymLowerState r s ρ (n p) ξ₀ ℓ).1
          (asymLowerState r s ρ (n p) ξ₀ ℓ).2 ξ₀})
      smallProbFilter (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hDV0.add hDH0) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun p ↦ ?_)
    have hsub : {ξ₀ : Set (ℤ × ℤ) | ¬ crossGrowthPeriodicInf (lineGrowthZeroSet r s) ρ (n p) ξ₀ ⊆
        lineLowerOcc (n p) (asymLowerState r s ρ (n p) ξ₀ ℓ).1
          (asymLowerState r s ρ (n p) ξ₀ ℓ).2 ξ₀} ⊆
        {ξ₀ | asymLowerDeltaVertCount r s ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0} ∪
        {ξ₀ | asymLowerDeltaHorizCount r s ρ (n p) ξ₀ (ℓ + 1) 1 ≠ 0} := by
      intro ξ₀ hnot; by_contra hboth
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hboth
      obtain ⟨hVf, hHf⟩ := asymLowerState_fixed_of_delta_zero hboth.1 hboth.2
      exact hnot (crossGrowthPeriodicInf_lineGrowthZeroSet_subset_of_fixed hVf hHf)
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (measureReal_union_le _ _)
  have hβ1_pos : 0 < asymLowerBeta r s 1 := by
    rw [asymLowerBeta_def, asymLineGamma_eq_sub (by omega)]
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
    have hsr_le : 2 * ((s : ℝ) / (r : ℝ)) < (s : ℝ) := by
      rw [mul_div_assoc', div_lt_iff₀ hr_pos]; nlinarith
    push_cast; linarith
  have hβ1_le : asymLowerBeta r s 1 ≤ asymLineGamma r s - δ := by
    rw [asymLowerBeta_def]; push_cast; linarith
  have hn_lb' : (fun p : unitInterval ↦ (p : ℝ) ^ (-asymLowerBeta r s 1)) =o[smallProbFilter]
      fun p ↦ (n p : ℝ) := by
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    filter_upwards [eventually_pos_smallProbFilter, hn_lb.bound hc] with p hp hb
    rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      Real.norm_of_nonneg (Nat.cast_nonneg _)] at hb ⊢
    exact (Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p)
      (neg_le_neg hβ1_le)).trans hb
  have hn1 := eventually_one_le_of_rpow_pos_isLittleO hβ1_pos hn_lb'
  have hR_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(asymLowerState r s ρ (n p) ξ₀ ℓ).1 : ℝ≥0∞)) (asymLowerBeta r s 1) := by
    have h1 := (hHℓ 1).mono_exponent (asymLowerAlpha_one_lt_beta_one hsr).le
    simpa [asymLowerHorizCount_one] using h1
  have hC_pu : PowerUpper (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ξ₀ ↦ (#(asymLowerState r s ρ (n p) ξ₀ ℓ).2 : ℝ≥0∞)) (asymLowerBeta r s 1) := by
    simpa [asymLowerVertCount_one] using hVℓ 1
  exact periodic_density_tendsto_zero_of_fixed_and_counts hn1 hn_lb' hdom hR_pu hC_pu

/-- **Critical-scale stochastic lower bound** for asymmetric line growth ($2 \le s < r$,
$1 \le \rho$): $T \gtrsim p^{-\gamma}$ with $\gamma = (r - 1) s / r$. -/
theorem stochGe_crossOriginHitTime_lineGrowthZeroSet_asym {r s ρ : ℕ}
    (hs : 2 ≤ s) (hsr : s < r) (hρ : 1 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime (lineGrowthZeroSet r s) ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-asymLineGamma r s)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hδ_pos : 0 < (s : ℝ) / (r : ℝ) := div_pos hs_pos hr_pos
  have hδ_lt : (s : ℝ) / (r : ℝ) < asymLineGamma r s := by
    rw [asymLineGamma_eq_sub (by omega)]
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 3 ≤ r by omega)
    have : 2 * ((s : ℝ) / (r : ℝ)) < (s : ℝ) := by
      rw [mul_div_assoc', div_lt_iff₀ hr_pos]; nlinarith
    linarith
  exact stochGe_rpow_of_periodic_density_range hρ hδ_pos hδ_lt fun hn_lb hn_ub ↦
    lemma_line_asym_lower hs hsr hδ_pos le_rfl hn_lb hn_ub

/-- **Asymmetric line-growth lower power**: for $2 \le s < r$ and $1 \le \rho$,
$\gamma = (r - 1) s / r$ (`asymLineGamma r s`) is a lower power for `lineGrowthZeroSet r s`. -/
theorem isLowerPower_lineGrowthZeroSet_asym {r s ρ : ℕ}
    (hs : 2 ≤ s) (hsr : s < r) (hρ : 1 ≤ ρ) :
    IsLowerPower (lineGrowthZeroSet r s) ρ (asymLineGamma r s) := by
  rw [isLowerPower_def]
  refine ⟨asymLineGamma_pos hs hsr, fun ε hε ↦ ?_⟩
  refine (stochGe_crossOriginHitTime_lineGrowthZeroSet_asym hs hsr hρ).mono_scale ?_
  filter_upwards [eventually_pos_smallProbFilter] with p hp
  exact Real.rpow_le_rpow_of_exponent_ge hp (unitInterval.le_one p) (by linarith)

end AsymmetricLowerBound

end Papers.arxiv_2305_04378
