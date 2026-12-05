module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daylen K. Thimm, "Most Iterations of
   Projections Converge", arXiv:2311.04663, https://arxiv.org/abs/2311.04663. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.LowerPorosity
public import Papers.arxiv_2311_04663.Defs
public import Papers.arxiv_2311_04663.GreedyPartition

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Gap-Bounded Partitions, Weighted Quasi-Normality, and Finite Symbol Occurrence

This module formalizes the extension results and finite-occurrence porosity analysis for
projection orderings in `SeqSpace N`:

- **Linear gap-bound sufficiency**: any sequence admitting an admissible $L$-partition of full
  blocks with linearly bounded cumulative gaps is quasi-normal.
- **Meagreness of gap-bounded sets $\mathcal{N}_{L, c}$ and $\mathcal{N}_0$**: for every
  monotone bound $p : \mathbb{N} \to \mathbb{R}$, the set $\mathcal{N}_{L, c}$ is nowhere dense,
  and any countable union $\mathcal{N}_0$ over $L \in \mathbb{N}$ and $c \in C$ is meagre.
- **Residuality of weighted quasi-normal sets $\mathcal{N}_f$**: for every divergent weight
  family $f = (f^L_r)$, $\mathcal{N}_f \subseteq \mathcal{N}$ has meagre complement and
  contains a dense $G_\delta$ subset of `SeqSpace N`.
- **Finite symbol occurrence**: the set $\mathcal{F}$ of sequences in which some symbol occurs
  only finitely many times is $\sigma$-lower porous; consequently its complement $\mathcal{F}^c$
  (sequences where every symbol appears infinitely often) is co-$\sigma$-lower porous, whereas
  $\mathcal{F}$ itself is not co-$\sigma$-lower porous.

## Main declarations

- `isQuasiNormal_of_hasBlockBound_linear`: linear cumulative gap growth implies `IsQuasiNormal`.
- `disjoint_ball_boundedGapSet`, `isNowhereDense_boundedGapSet`, `isMeagre_unionBoundedGapSet`:
  nowhere-denseness of $\mathcal{N}_{L, c}$ and meagreness of $\mathcal{N}_0$.
- `isNowhereDense_weightedSmallSumSet`, `isNowhereDense_shortGreedySet`,
  `weightedQuasiNormalSet_subset_quasiNormalSet`, `isMeagre_compl_weightedQuasiNormalSet`,
  `exists_isGδ_dense_weightedQuasiNormalSet`: category theory for $\mathcal{N}_f$.
- `isLowerPorous_finiteOccSetAt`, `isSigmaLowerPorous_finiteOccSet`,
  `isCoSigmaLowerPorous_compl_finiteOccSet`, `not_isCoSigmaLowerPorous_finiteOccSet`:
  $\sigma$-lower porosity of $\mathcal{F}$, co-$\sigma$-lower porosity of $\mathcal{F}^c$, and
  refutation of co-$\sigma$-lower porosity of $\mathcal{F}$.

## Source correspondence

- `arXiv:2311.04663v1` (`MostIterationsOfProjectionsConverge.tex`), Section 1, Section 3.1,
  Section 3.2, and Section 4.

## Formalization Notes

- Section 4 proves that $\mathcal{F}$ is a countable union
  of porous sets ($\sigma$-lower porous) and then states that $\mathcal{F}$ is
  co-$\sigma$-porous, while the surrounding text explains that sequences with infinite index
  occurrence ($\mathcal{F}^c$) form a co-$\sigma$-porous subset. By the Baire category theorem on
  `SeqSpace N` ($N \ge 2$), $\mathcal{F}$ and $\mathcal{F}^c$ cannot both be meagre, so
  $\mathcal{F}$ is not co-$\sigma$-lower porous (`not_isCoSigmaLowerPorous_finiteOccSet`) while
  $\mathcal{F}^c$ is co-$\sigma$-lower porous (`isCoSigmaLowerPorous_compl_finiteOccSet`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2311_04663

/-! ### Linear Gap Bounds and Quasi-Normality -/

private lemma log_nat_add_two_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 2) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact Real.log_pos (by linarith)

private lemma not_summable_one_div_mul_log :
    ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) := by
  let g : ℕ → ℝ := fun n ↦ (1 : ℝ) / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 2))
  have hg_nonneg : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    have hlog := log_nat_add_two_pos n
    simp only [g]
    positivity
  have hg_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → g n ≤ g m := by
    intro m n _ hmn
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog_m : 0 < Real.log ((m : ℝ) + 2) := log_nat_add_two_pos m
    have hle1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hle2 : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hlog_le : Real.log ((m : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) hle2
    have hprod_le :
        ((m : ℝ) + 1) * Real.log ((m : ℝ) + 2) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 2) :=
      mul_le_mul hle1 hlog_le hlog_m.le (hm1.le.trans hle1)
    exact one_div_le_one_div_of_le (mul_pos hm1 hlog_m) hprod_le
  intro hsum
  have hcond : Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * g (2 ^ k)) :=
    (summable_condensed_iff_of_nonneg hg_nonneg hg_anti).mpr hsum
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c₀ : ℝ := 1 / (2 * Real.log 2)
  have hterm_ge : ∀ k : ℕ, c₀ * ((1 : ℝ) / ((k : ℝ) + 2)) ≤ (2 : ℝ) ^ k * g (2 ^ k) := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    have h1_le : ((2 ^ k : ℕ) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ k := by linarith
    have h2_le : ((2 ^ k : ℕ) : ℝ) + 2 ≤ (2 : ℝ) ^ (k + 2) := by
      have hpow : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by
        rw [pow_add]
        ring
      linarith
    have hlog_le : Real.log (((2 ^ k : ℕ) : ℝ) + 2) ≤ ((k : ℝ) + 2) * Real.log 2 := by
      calc
        Real.log (((2 ^ k : ℕ) : ℝ) + 2) ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
          Real.log_le_log (by positivity) h2_le
        _ = ((k + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 2)
        _ = ((k : ℝ) + 2) * Real.log 2 := by push_cast; ring
    have hlog_pos : 0 < Real.log (((2 ^ k : ℕ) : ℝ) + 2) := log_nat_add_two_pos (2 ^ k)
    have hden_pos :
        (0 : ℝ) < (((2 ^ k : ℕ) : ℝ) + 1) * Real.log (((2 ^ k : ℕ) : ℝ) + 2) := by
      positivity
    have hden_le :
        (((2 ^ k : ℕ) : ℝ) + 1) * Real.log (((2 ^ k : ℕ) : ℝ) + 2) ≤
          (2 : ℝ) ^ k * ((2 * Real.log 2) * ((k : ℝ) + 2)) := by
      calc
        (((2 ^ k : ℕ) : ℝ) + 1) * Real.log (((2 ^ k : ℕ) : ℝ) + 2) ≤
            (2 * (2 : ℝ) ^ k) * (((k : ℝ) + 2) * Real.log 2) :=
          mul_le_mul h1_le hlog_le hlog_pos.le (by positivity)
        _ = (2 : ℝ) ^ k * ((2 * Real.log 2) * ((k : ℝ) + 2)) := by ring
    have hdiv_ge :
        (1 : ℝ) / ((2 : ℝ) ^ k * ((2 * Real.log 2) * ((k : ℝ) + 2))) ≤ g (2 ^ k) :=
      one_div_le_one_div_of_le hden_pos hden_le
    calc
      c₀ * ((1 : ℝ) / ((k : ℝ) + 2)) =
          (2 : ℝ) ^ k * ((1 : ℝ) / ((2 : ℝ) ^ k * ((2 * Real.log 2) * ((k : ℝ) + 2)))) := by
        dsimp [c₀]
        field_simp [h2k_pos.ne', hlog2.ne']
      _ ≤ (2 : ℝ) ^ k * g (2 ^ k) := mul_le_mul_of_nonneg_left hdiv_ge h2k_pos.le
  have hsum_scaled : Summable (fun k : ℕ ↦ c₀ * ((1 : ℝ) / ((k : ℝ) + 2))) :=
    Summable.of_nonneg_of_le (fun _ ↦ by dsimp [c₀]; positivity) hterm_ge hcond
  have hsum_shift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) := by
    have hmul := hsum_scaled.mul_left (2 * Real.log 2)
    refine hmul.congr fun k ↦ ?_
    dsimp [c₀]
    field_simp [hlog2.ne']
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 2]
    refine hsum_shift.congr fun k ↦ ?_
    push_cast
    ring
  exact Real.not_summable_one_div_natCast hnat

/-- Every sequence admitting an admissible $L$-partition of full blocks with linearly bounded
cumulative gaps is quasi-normal. -/
theorem isQuasiNormal_of_hasBlockBound_linear {N L : ℕ} {c : ℝ} {x : SeqSpace N}
    (hc : 0 < c) (h : HasBlockBound (fun k : ℕ ↦ c * ((k : ℝ) + 1)) L x) :
    IsQuasiNormal x := by
  obtain ⟨r, hL, hr, hfull, hbound⟩ := h
  let f : ℕ → ℝ := fun t ↦ Real.log ((t : ℝ) + 2)
  have hf_pos : ∀ n : ℕ, 0 < f n := log_nat_add_two_pos
  have hf_tendsto : Tendsto f atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  refine ⟨L, r, f, hL, hr, hfull, hf_pos, hf_tendsto, fun hsum ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₁ : ℝ := (L : ℝ) + c + 2
  have hC₁_ge : 2 ≤ C₁ := by
    have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    dsimp [C₁]
    linarith
  have hC₁_pos : 0 < C₁ := by linarith
  have hlogC₁_pos : 0 < Real.log C₁ := Real.log_pos (by linarith)
  let C₂ : ℝ := ((L : ℝ) + c + 1) * (1 + Real.log C₁ / Real.log 2)
  have hC₂_pos : 0 < C₂ := by
    have : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    dsimp [C₂]
    positivity
  have hterm_ge :
      ∀ k : ℕ,
        (1 / C₂) * ((1 : ℝ) / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) ≤
          1 / (((r k : ℝ) + 1) * f (r k)) := by
    intro k
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
    have hrk_le : (r k : ℝ) ≤ ((L : ℝ) + c) * ((k : ℝ) + 1) := by
      calc
        (r k : ℝ) ≤ (k : ℝ) * L + c * ((k : ℝ) + 1) := hbound k
        _ ≤ ((k : ℝ) + 1) * L + c * ((k : ℝ) + 1) := by nlinarith
        _ = ((L : ℝ) + c) * ((k : ℝ) + 1) := by ring
    have hrk1_le : (r k : ℝ) + 1 ≤ ((L : ℝ) + c + 1) * ((k : ℝ) + 1) := by nlinarith
    have hrk2_le : (r k : ℝ) + 2 ≤ C₁ * ((k : ℝ) + 2) := by
      dsimp [C₁]
      nlinarith
    have hlog_k2_ge : Real.log 2 ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlogC₁_le : Real.log C₁ ≤ (Real.log C₁ / Real.log 2) * Real.log ((k : ℝ) + 2) := by
      calc
        Real.log C₁ = (Real.log C₁ / Real.log 2) * Real.log 2 :=
          (div_mul_cancel₀ _ hlog2.ne').symm
        _ ≤ (Real.log C₁ / Real.log 2) * Real.log ((k : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hlog_k2_ge (by positivity)
    have hfrk_le : f (r k) ≤ (1 + Real.log C₁ / Real.log 2) * Real.log ((k : ℝ) + 2) := by
      calc
        f (r k) = Real.log ((r k : ℝ) + 2) := rfl
        _ ≤ Real.log (C₁ * ((k : ℝ) + 2)) := Real.log_le_log (by positivity) hrk2_le
        _ = Real.log C₁ + Real.log ((k : ℝ) + 2) := Real.log_mul hC₁_pos.ne' (by positivity)
        _ ≤ (Real.log C₁ / Real.log 2) * Real.log ((k : ℝ) + 2) + Real.log ((k : ℝ) + 2) := by
          linarith
        _ = (1 + Real.log C₁ / Real.log 2) * Real.log ((k : ℝ) + 2) := by ring
    have hprod_le :
        ((r k : ℝ) + 1) * f (r k) ≤ C₂ * (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) := by
      calc
        ((r k : ℝ) + 1) * f (r k) ≤
            (((L : ℝ) + c + 1) * ((k : ℝ) + 1)) *
              ((1 + Real.log C₁ / Real.log 2) * Real.log ((k : ℝ) + 2)) :=
          mul_le_mul hrk1_le hfrk_le (hf_pos (r k)).le (by positivity)
        _ = C₂ * (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)) := by
          dsimp [C₂]
          ring
    have hden_pos : (0 : ℝ) < ((r k : ℝ) + 1) * f (r k) := by
      have := hf_pos (r k)
      positivity
    have hdiv_ge :
        (1 : ℝ) / (C₂ * (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) ≤
          1 / (((r k : ℝ) + 1) * f (r k)) :=
      one_div_le_one_div_of_le hden_pos hprod_le
    calc
      (1 / C₂) * ((1 : ℝ) / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) =
          (1 : ℝ) / (C₂ * (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) := by
        rw [one_div_mul_one_div]
      _ ≤ 1 / (((r k : ℝ) + 1) * f (r k)) := hdiv_ge
  have hsum_scaled :
      Summable (fun k : ℕ ↦ (1 / C₂) * ((1 : ℝ) / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2)))) :=
    Summable.of_nonneg_of_le (fun k ↦ by
      have := log_nat_add_two_pos k
      positivity) hterm_ge hsum
  have hsum_target :
      Summable (fun k : ℕ ↦ (1 : ℝ) / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 2))) := by
    have hmul := hsum_scaled.mul_left C₂
    refine hmul.congr fun k ↦ ?_
    field_simp [hC₂_pos.ne']
  exact not_summable_one_div_mul_log hsum_target

/-! ### Nowhere-Denseness of $\mathcal{N}_{L, c}$ and Meagreness of $\mathcal{N}_0$ -/

/-- Inserting a sufficiently long constant run of `0`s after position `n` produces an open ball
disjoint from `boundedGapSet N p L`. -/
theorem disjoint_ball_boundedGapSet {N L : ℕ} (hN : 2 ≤ N) {p : ℕ → ℝ} (_hp : Monotone p)
    (x : SeqSpace N) (n : ℕ) :
    let y : SeqSpace N := fun i ↦ if i < n then x i else ⟨0, by omega⟩
    let m : ℕ := max 0 (Nat.ceil (p (n / L + 1))) + 2 * L + 2
    Disjoint (Metric.ball y ((1 / 2 : ℝ) ^ (n + m))) (boundedGapSet N p L) := by
  intro y m
  rw [Set.disjoint_left]
  intro z hz_ball hz_gap
  obtain ⟨r, hL, hr, hfull, hbound⟩ := hz_gap
  have hz_eq : ∀ i ≤ n + m, z i = y i := mem_ball_piNat_iff.mp hz_ball
  let k : ℕ := n / L + 1
  have hk_sub : k - 1 = n / L := Nat.add_sub_cancel (n / L) 1
  have hk_succ : (k - 1) + 1 = k := by omega
  have hdiv_gt : n < (k - 1) * L + L := by
    have hmod : n % L < L := Nat.mod_lt n hL
    have hdm : L * (n / L) + n % L = n := Nat.div_add_mod n L
    have hcomm : (n / L) * L = L * (n / L) := Nat.mul_comm (n / L) L
    rw [hk_sub]
    omega
  have hr_prev_ge : (k - 1) * L ≤ r (k - 1) := by
    have hlin := hr.le_add_mul (k - 1)
    omega
  have hr_step : r (k - 1) + L ≤ r k := by
    rw [← hk_succ]
    exact hr (k - 1)
  have hn_lt_rk : n < r k := by omega
  obtain ⟨s, hs, hzs⟩ := hfull k ⟨1, by omega⟩
  have hns_ge : n ≤ r k + s := by omega
  have hns_gt : n + m < r k + s := by
    by_contra! hle
    have hzy : z (r k + s) = y (r k + s) := hz_eq (r k + s) hle
    have hnot_lt : ¬ (r k + s < n) := by omega
    simp only [y, hnot_lt, ↓reduceIte] at hzy
    rw [hzs, Fin.mk.injEq] at hzy
    omega
  have hmul_le : (k : ℝ) * (L : ℝ) ≤ (n : ℝ) + (L : ℝ) := by
    have hnat : k * L ≤ n + L := by
      have hdm : L * (n / L) + n % L = n := Nat.div_add_mod n L
      have hcomm : (n / L) * L = L * (n / L) := Nat.mul_comm (n / L) L
      have hsucc_mul : (n / L + 1) * L = n / L * L + L := Nat.succ_mul (n / L) L
      dsimp [k]
      omega
    exact_mod_cast hnat
  have hrk_real : (n : ℝ) + (m : ℝ) + 2 ≤ (r k : ℝ) + (L : ℝ) := by
    exact_mod_cast (show n + m + 2 ≤ r k + L by omega)
  have hceil_ge : p k ≤ (max 0 (Nat.ceil (p k)) : ℝ) := by
    have h1 : p k ≤ (Nat.ceil (p k) : ℝ) := Nat.le_ceil (p k)
    have h2 : (Nat.ceil (p k) : ℝ) ≤ (max 0 (Nat.ceil (p k)) : ℝ) := by
      exact_mod_cast le_max_right 0 (Nat.ceil (p k))
    exact h1.trans h2
  have hm_real : (m : ℝ) = (max 0 (Nat.ceil (p k)) : ℝ) + 2 * (L : ℝ) + 2 := by
    dsimp [m, k]
    push_cast
    ring
  have hbound_k := hbound k
  linarith

/-- For every `2 ≤ N`, `L : ℕ`, and monotone `p : ℕ → ℝ`, `boundedGapSet N p L` is nowhere
dense in `SeqSpace N`. -/
theorem isNowhereDense_boundedGapSet {N L : ℕ} (hN : 2 ≤ N) {p : ℕ → ℝ} (hp : Monotone p) :
    IsNowhereDense (boundedGapSet N p L) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀) with ⟨δ, hδ, hball⟩
  have hx₀_cl : x₀ ∈ closure (boundedGapSet N p L) := hball (Metric.mem_ball_self hδ)
  rcases Metric.mem_closure_iff.1 hx₀_cl (δ / 2) (half_pos hδ) with ⟨x, _, hx₀x⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  let y : SeqSpace N := fun i ↦ if i < n + 1 then x i else ⟨0, by omega⟩
  let m : ℕ := max 0 (Nat.ceil (p ((n + 1) / L + 1))) + 2 * L + 2
  have hyx : dist y x < δ / 2 := by
    have hy_ball : y ∈ Metric.ball x ((1 / 2 : ℝ) ^ n) := by
      rw [mem_ball_piNat_iff]
      intro i hi
      have hilt : i < n + 1 := Nat.lt_succ_of_le hi
      simp only [y, hilt, ↓reduceIte]
    exact (Metric.mem_ball.1 hy_ball).trans hn
  have hyx₀ : dist y x₀ < δ := by
    have hxx₀ : dist x x₀ < δ / 2 := by
      rw [dist_comm]
      exact hx₀x
    linarith [dist_triangle y x x₀]
  have hy_cl : y ∈ closure (boundedGapSet N p L) := hball (Metric.mem_ball.2 hyx₀)
  have hr_pos : 0 < (1 / 2 : ℝ) ^ (n + 1 + m) := by positivity
  rcases Metric.mem_closure_iff.1 hy_cl ((1 / 2 : ℝ) ^ (n + 1 + m)) hr_pos with ⟨z, hzB, hyz⟩
  have hz_ball : z ∈ Metric.ball y ((1 / 2 : ℝ) ^ (n + 1 + m)) := by
    rw [Metric.mem_ball, dist_comm]
    exact hyz
  exact Set.disjoint_left.mp (disjoint_ball_boundedGapSet hN hp x (n + 1)) hz_ball hzB

/-- Any countable union `unionBoundedGapSet N p` over `L : ℕ` and `c : C` of gap-bounded sets is
meagre in `SeqSpace N` for `2 ≤ N`. -/
theorem isMeagre_unionBoundedGapSet {N : ℕ} (hN : 2 ≤ N) {C : Type*} [Countable C]
    (p : C → ℕ → ℝ) (hp : ∀ c : C, Monotone (p c)) :
    IsMeagre (unionBoundedGapSet N p) :=
  isMeagre_iUnion fun _ ↦
    isMeagre_iUnion fun c ↦ (isNowhereDense_boundedGapSet hN (hp c)).isMeagre

/-! ### Category Results for Weighted Quasi-Normal Sets $\mathcal{N}_f$ -/

private lemma exists_greedyPart_all_cycle {N : ℕ} (hN : 2 ≤ N) (x : SeqSpace N) (j : ℕ) :
    ∃ k₀ : ℕ, ∀ t : ℕ,
      (greedyIndex N (fillWithZeroAndCycle (by omega) x j) (k₀ + t)).isSome ∧
        greedyPart N (fillWithZeroAndCycle (by omega) x j) (k₀ + t) = j + N + t * N := by
  let y : SeqSpace N := fillWithZeroAndCycle (by omega) x j
  obtain ⟨k₀, hk₀⟩ := exists_greedyPart_offset_eq_cycle hN (x := x) (z := y) (j := j) (K := 1)
    (by omega) (fun _ _ ↦ rfl)
  obtain ⟨hk₀_some, hk₀_eq⟩ := hk₀ 0 zero_lt_one
  simp only [Nat.add_zero, Nat.zero_mul] at hk₀_some hk₀_eq
  refine ⟨k₀, fun t ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := exists_greedyPart_offset_eq_cycle hN (x := x) (z := y) (j := j) (K := t + 1)
    (by omega) (fun _ _ ↦ rfl)
  obtain ⟨hk₁_some, hk₁_eq⟩ := hk₁ 0 (Nat.zero_lt_succ t)
  simp only [Nat.add_zero, Nat.zero_mul] at hk₁_some hk₁_eq
  have hk_eq : k₁ = k₀ := by
    rcases lt_trichotomy k₁ k₀ with hlt | heq | hgt
    · have hle : greedyPart N y (k₁ + 1) ≤ greedyPart N y k₀ :=
        greedyPart_mono_of_le hk₀_some (Nat.succ_le_of_lt hlt)
      have hstep : greedyPart N y k₁ + N ≤ greedyPart N y (k₁ + 1) :=
        greedyPart_step (greedyIndex_isSome_mono (Nat.succ_le_of_lt hlt) hk₀_some)
      omega
    · exact heq
    · have hle : greedyPart N y (k₀ + 1) ≤ greedyPart N y k₁ :=
        greedyPart_mono_of_le hk₁_some (Nat.succ_le_of_lt hgt)
      have hstep : greedyPart N y k₀ + N ≤ greedyPart N y (k₀ + 1) :=
        greedyPart_step (greedyIndex_isSome_mono (Nat.succ_le_of_lt hgt) hk₁_some)
      omega
  rw [← hk_eq]
  exact hk₁ t (Nat.lt_succ_self t)

/-- For every divergent weight family `f` and `M : ℕ`, `weightedSmallSumSet N f N M` is nowhere
dense in `SeqSpace N` when `2 ≤ N`. -/
theorem isNowhereDense_weightedSmallSumSet {N : ℕ} (hN : 2 ≤ N)
    {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} (hf : IsDivergentWeightFamily N f) (M : ℕ) :
    IsNowhereDense (weightedSmallSumSet N f N M) := by
  have hNpos : 0 < N := by omega
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  rcases Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx₀) with ⟨δ, hδ, hball⟩
  have hx₀_cl : x₀ ∈ closure (weightedSmallSumSet N f N M) := hball (Metric.mem_ball_self hδ)
  rcases Metric.mem_closure_iff.1 hx₀_cl (δ / 2) (half_pos hδ) with ⟨x, _, hx₀x⟩
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (by norm_num : (1 / 2 : ℝ) < 1)
  let y : SeqSpace N := fillWithZeroAndCycle hNpos x j
  have hyx₀ : dist y x₀ < δ := by
    have hyx : dist y x < δ / 2 := (dist_fillWithZeroAndCycle_le hNpos x j).trans_lt hj
    have hxx₀ : dist x x₀ < δ / 2 := by
      rw [dist_comm]
      exact hx₀x
    linarith [dist_triangle y x x₀]
  have hy_cl : y ∈ closure (weightedSmallSumSet N f N M) := hball (Metric.mem_ball.2 hyx₀)
  obtain ⟨k₀, hk₀⟩ := exists_greedyPart_all_cycle hN x j
  have hy_greedy : HasGreedyPartition N y := fun k ↦
    greedyIndex_isSome_mono (Nat.le_add_left k k₀) (hk₀ k).1
  let ry : ℕ → ℕ := greedyPart N y
  have hadm_y : IsAdmissiblePartition N ry := greedyPart_isAdmissiblePartition hy_greedy
  obtain ⟨hf_pos, _, hf_mono⟩ := hf.1 N le_rfl
  let uy : ℕ → ℝ := fun k ↦ (1 : ℝ) / (((ry k : ℝ) + 1) * f N ry (ry k))
  have huy_nonneg : ∀ k : ℕ, 0 ≤ uy k := by
    intro k
    have : 0 < f N ry (ry k) := hf_pos ry hadm_y (ry k)
    simp only [uy]
    positivity
  have huy_not_summable : ¬ Summable uy := by
    intro hsum
    have hshift : Summable (fun t : ℕ ↦ uy (k₀ + t)) := by
      simpa only [Nat.add_comm k₀] using (summable_nat_add_iff k₀).mpr hsum
    have hcongr :
        Summable (fun t : ℕ ↦
          (1 : ℝ) / (((((j + N : ℕ) : ℝ) + (t : ℝ) * (N : ℝ)) + 1) *
            f N ry ((j + N) + t * N))) := by
      refine hshift.congr fun t ↦ ?_
      have hrt : ry (k₀ + t) = (j + N) + t * N := (hk₀ t).2
      simp only [uy, hrt]
      push_cast
      ring
    exact hf.2 ry hadm_y (j + N) hcongr
  have htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, uy k) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg huy_nonneg).mp huy_not_summable
  obtain ⟨n, hn⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (M : ℝ))
  have hn_gt : (M : ℝ) < ∑ k ∈ Finset.range n, uy k := hn n le_rfl
  let m : ℕ := ry n + N
  have hr_pos : 0 < (1 / 2 : ℝ) ^ m := by positivity
  rcases Metric.mem_closure_iff.1 hy_cl ((1 / 2 : ℝ) ^ m) hr_pos with ⟨z, hzA, hyz⟩
  have hz_ball : z ∈ Metric.ball y ((1 / 2 : ℝ) ^ m) := by
    rw [Metric.mem_ball, dist_comm]
    exact hyz
  have hz_eq : ∀ i ≤ m, z i = y i := mem_ball_piNat_iff.mp hz_ball
  obtain ⟨hz_greedy, hz_sum, hz_lt⟩ := mem_weightedSmallSumSet_iff.mp hzA
  let rz : ℕ → ℕ := greedyPart N z
  have hadm_z : IsAdmissiblePartition N rz := greedyPart_isAdmissiblePartition hz_greedy
  have hpref : ∀ i < greedyPart N y n + N, z i = y i := fun i hi ↦ hz_eq i hi.le
  have hpart_eq : ∀ k ≤ n, rz k = ry k := fun k hk ↦
    greedyPart_eq_of_prefix_eq (hy_greedy n) hpref hk
  have hsum_eq :
      ∑ k ∈ Finset.range n, uy k =
        ∑ k ∈ Finset.range n, (1 : ℝ) / (((rz k : ℝ) + 1) * f N rz (rz k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := (Finset.mem_range.mp hk).le
    have hrk : rz k = ry k := hpart_eq k hkn
    have hfk : f N rz (rz k) = f N ry (ry k) :=
      le_antisymm (hf_mono rz ry hadm_z hadm_y k hrk.le) (hf_mono ry rz hadm_y hadm_z k hrk.ge)
    simp only [uy]
    rw [hfk, hrk]
  have hle_tsum :
      ∑ k ∈ Finset.range n, (1 : ℝ) / (((rz k : ℝ) + 1) * f N rz (rz k)) ≤
        ∑' k : ℕ, (1 : ℝ) / (((rz k : ℝ) + 1) * f N rz (rz k)) :=
    hz_sum.sum_le_tsum (Finset.range n) fun k _ ↦ by
      have : 0 < f N rz (rz k) := hf_pos rz hadm_z (rz k)
      positivity
  linarith

/-- For `2 ≤ N` and every `k : ℕ`, the short-greedy set `shortGreedySet N N k` is nowhere dense
in `SeqSpace N`. -/
theorem isNowhereDense_shortGreedySet {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    IsNowhereDense (shortGreedySet N N k) :=
  (isLowerPorous_shortGreedySet hN k).isNowhereDense

/-- Every sequence in `weightedQuasiNormalSet N f` is quasi-normal when `1 ≤ N` and `f` is a
weight family. -/
theorem weightedQuasiNormalSet_subset_quasiNormalSet {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} (hf : IsWeightFamily N f) :
    weightedQuasiNormalSet N f ⊆ quasiNormalSet N := by
  intro x hx
  rw [mem_quasiNormalSet_iff, isQuasiNormal_iff_greedy_ge hN]
  obtain ⟨L, hNL, hdiv⟩ := mem_weightedQuasiNormalSet_iff.mp hx
  obtain ⟨hgreedy, hns⟩ := (hasWeightedDiv_iff_greedy hf hNL hN).mp hdiv
  refine ⟨L, hNL, hgreedy, fun hsum ↦ hns ?_⟩
  let r : ℕ → ℕ := greedyPart L x
  have hadm : IsAdmissiblePartition L r := greedyPart_isAdmissiblePartition hgreedy
  obtain ⟨hf_pos, hf_tendsto, _⟩ := hf L hNL
  have hr_tendsto : Tendsto r atTop atTop := (greedyPart_strictMono hgreedy).tendsto_atTop
  have hfr_tendsto : Tendsto (fun k : ℕ ↦ f L r (r k)) atTop atTop :=
    (hf_tendsto r hadm).comp hr_tendsto
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hfr_tendsto.eventually_ge_atTop 1)
  rw [← summable_nat_add_iff k₀] at hsum ⊢
  refine Summable.of_nonneg_of_le (fun m ↦ by
    have : 0 < f L r (r (m + k₀)) := hf_pos r hadm _
    positivity) (fun m ↦ ?_) hsum
  have hfr_ge : 1 ≤ f L r (r (m + k₀)) := hk₀ (m + k₀) (Nat.le_add_left k₀ m)
  have hr_pos : (0 : ℝ) < (r (m + k₀) : ℝ) + 1 := by positivity
  have hden_le : (r (m + k₀) : ℝ) + 1 ≤ ((r (m + k₀) : ℝ) + 1) * f L r (r (m + k₀)) :=
    le_mul_of_one_le_right hr_pos.le hfr_ge
  exact one_div_le_one_div_of_le hr_pos hden_le

/-- The complement of `weightedQuasiNormalSet N f` is meagre in `SeqSpace N` for every divergent
weight family `f` when `2 ≤ N`. -/
theorem isMeagre_compl_weightedQuasiNormalSet {N : ℕ} (hN : 2 ≤ N)
    {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} (hf : IsDivergentWeightFamily N f) :
    IsMeagre (weightedQuasiNormalSet N f)ᶜ := by
  have hsub := compl_weightedQuasiNormalSet_subset_top (by omega : 1 ≤ N) hf.1
  have hm1 : IsMeagre (⋃ M : ℕ, weightedSmallSumSet N f N M) :=
    isMeagre_iUnion fun M ↦ (isNowhereDense_weightedSmallSumSet hN hf M).isMeagre
  have hm2 : IsMeagre (⋃ k : ℕ, shortGreedySet N N k) :=
    isMeagre_iUnion fun k ↦ (isNowhereDense_shortGreedySet hN k).isMeagre
  exact (hm1.union hm2).mono hsub

/-- Every weighted quasi-normal set `weightedQuasiNormalSet N f` associated to a divergent weight
family `f` contains a dense $G_\delta$ subset of `SeqSpace N` when `2 ≤ N`. -/
theorem exists_isGδ_dense_weightedQuasiNormalSet {N : ℕ} (hN : 2 ≤ N)
    {f : ℕ → (ℕ → ℕ) → ℕ → ℝ} (hf : IsDivergentWeightFamily N f) :
    ∃ G ⊆ weightedQuasiNormalSet N f, IsGδ G ∧ Dense G := by
  have : BaireSpace (SeqSpace N) := baireSpace_seqSpace N
  exact Metric.isGδ_dense_of_isMeagre_compl (isMeagre_compl_weightedQuasiNormalSet hN hf)

/-! ### Finite Symbol Occurrence and Lower Porosity -/

/-- For `2 ≤ N`, `n : Fin N`, and `M : ℕ`, the set `finiteOccSetAt N n M` of sequences with
fewer than `M` occurrences of `n` is lower porous in `SeqSpace N`. -/
theorem isLowerPorous_finiteOccSetAt {N : ℕ} (_hN : 2 ≤ N) (n : Fin N) (M : ℕ) :
    Metric.IsLowerPorous (finiteOccSetAt N n M) := by
  intro x _
  let α : ℝ := (1 / 2 : ℝ) ^ (M + 2)
  have hα : 0 < α := by positivity
  refine ⟨1, zero_lt_one, α, hα, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  have hlog_neg : Real.logb 2 ε < 0 := Real.logb_neg (by norm_num) hε0 hε1
  have hneg_pos : 0 < -Real.logb 2 ε := by linarith
  let j : ℕ := Nat.floor (-Real.logb 2 ε) + 1
  have hj_gt : -Real.logb 2 ε < (j : ℝ) := by
    push_cast [j]
    exact Nat.lt_floor_add_one _
  have hj_le : (j : ℝ) ≤ -Real.logb 2 ε + 1 := by
    push_cast [j]
    linarith [Nat.floor_le hneg_pos.le]
  have hpow_lt_ε : (1 / 2 : ℝ) ^ j < ε := by
    have h1 : (2 : ℝ) ^ (-(j : ℝ)) < (2 : ℝ) ^ (Real.logb 2 ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_logb (by norm_num) (by norm_num) hε0,
      Real.rpow_neg (by norm_num), Real.rpow_natCast] at h1
    simpa only [one_div, inv_pow] using h1
  have hε_le_pow : ε ≤ (1 / 2 : ℝ) ^ (j - 1) := by
    have h1 : (2 : ℝ) ^ (Real.logb 2 ε) ≤ (2 : ℝ) ^ (-((j : ℝ) - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_logb (by norm_num) (by norm_num) hε0] at h1
    have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simp [j]
    rw [← hcast, Real.rpow_neg (by norm_num), Real.rpow_natCast] at h1
    simpa only [one_div, inv_pow] using h1
  let y : SeqSpace N := fun i ↦ if i < j then x i else n
  have hball_sub : Metric.ball y (α * ε) ⊆ Metric.ball y ((1 / 2 : ℝ) ^ (j + M)) := by
    refine Metric.ball_subset_ball ?_
    have hmul_le : α * ε ≤ (1 / 2 : ℝ) ^ (M + 2) * (1 / 2 : ℝ) ^ (j - 1) :=
      mul_le_mul_of_nonneg_left hε_le_pow hα.le
    rw [← pow_add] at hmul_le
    have hexp : M + 2 + (j - 1) = j + M + 1 := by omega
    rw [hexp] at hmul_le
    exact hmul_le.trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ (j + M)))
  have hdisj : Disjoint (Metric.ball y (α * ε)) (finiteOccSetAt N n M) := by
    rw [Set.disjoint_left]
    intro z hz hzF
    have hz_eq : ∀ i ≤ j + M, z i = y i := mem_ball_piNat_iff.mp (hball_sub hz)
    obtain ⟨S, hScard, hSmem⟩ := mem_finiteOccSetAt_iff.mp hzF
    let idxSet : Finset ℕ := (Finset.range (M + 1)).image (fun t ↦ j + t)
    have hidx_sub : idxSet ⊆ S := by
      intro k hk
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
      have ht_le : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      refine hSmem (j + t) ?_
      rw [hz_eq (j + t) (by omega)]
      have hnot_lt : ¬ (j + t < j) := by omega
      simp only [y, hnot_lt, ↓reduceIte]
    have hidx_card : idxSet.card = M + 1 := by
      rw [Finset.card_image_of_injective _ (add_right_injective j), Finset.card_range]
    have hcard_le : M + 1 ≤ S.card := by
      rw [← hidx_card]
      exact Finset.card_le_card hidx_sub
    omega
  have hy_compl : y ∈ (finiteOccSetAt N n M)ᶜ := fun hyF ↦
    Set.disjoint_left.mp hdisj (Metric.mem_ball_self (mul_pos hα hε0)) hyF
  have hdist_xy : dist x y < ε := by
    rw [dist_comm]
    have hcyl : y ∈ PiNat.cylinder x j := by
      rw [PiNat.mem_cylinder_iff]
      intro i hi
      simp only [y, hi, ↓reduceIte]
    exact (PiNat.mem_cylinder_iff_dist_le.mp hcyl).trans_lt hpow_lt_ε
  exact ⟨y, hy_compl, hdist_xy, hdisj⟩

/-- For `2 ≤ N`, the set `finiteOccSet N` of sequences in which some symbol occurs only finitely
many times is $\sigma$-lower porous in `SeqSpace N`. -/
theorem isSigmaLowerPorous_finiteOccSet {N : ℕ} (hN : 2 ≤ N) :
    Metric.IsSigmaLowerPorous (finiteOccSet N) := by
  let S : ℕ → Set (SeqSpace N) := fun k ↦
    if h : (Nat.unpair k).1 < N then
      finiteOccSetAt N ⟨(Nat.unpair k).1, h⟩ (Nat.unpair k).2
    else ∅
  refine ⟨S, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [S]
    split_ifs with hk
    · exact isLowerPorous_finiteOccSetAt hN ⟨(Nat.unpair k).1, hk⟩ (Nat.unpair k).2
    · exact Metric.isLowerPorous_empty
  · obtain ⟨n, M, hxn⟩ := mem_finiteOccSet_iff.mp hx
    refine Set.mem_iUnion.mpr ⟨Nat.pair n.val M, ?_⟩
    dsimp only [S]
    have hunpair : Nat.unpair (Nat.pair n.val M) = (n.val, M) := Nat.unpair_pair n.val M
    have hlt : (Nat.unpair (Nat.pair n.val M)).1 < N := by
      rw [hunpair]
      exact n.isLt
    rw [dite_eq_left hlt]
    simpa only [hunpair] using hxn

/-- For `2 ≤ N`, the complement `(finiteOccSet N)ᶜ` (sequences in which every symbol occurs
infinitely often) is co-$\sigma$-lower porous in `SeqSpace N`. -/
theorem isCoSigmaLowerPorous_compl_finiteOccSet {N : ℕ} (hN : 2 ≤ N) :
    Metric.IsCoSigmaLowerPorous (finiteOccSet N)ᶜ := by
  rw [Metric.isCoSigmaLowerPorous_iff, compl_compl]
  exact isSigmaLowerPorous_finiteOccSet hN

/-- For `2 ≤ N`, `finiteOccSet N` itself is not co-$\sigma$-lower porous in `SeqSpace N`:
otherwise both `finiteOccSet N` and `(finiteOccSet N)ᶜ` would be meagre, contradicting the Baire
category theorem on `SeqSpace N`. -/
theorem not_isCoSigmaLowerPorous_finiteOccSet {N : ℕ} (hN : 2 ≤ N) :
    ¬ Metric.IsCoSigmaLowerPorous (finiteOccSet N) := by
  intro hco
  have : BaireSpace (SeqSpace N) := baireSpace_seqSpace N
  have hm1 : IsMeagre (finiteOccSet N) := (isSigmaLowerPorous_finiteOccSet hN).isMeagre
  have hm2 : IsMeagre (finiteOccSet N)ᶜ := hco.isMeagre
  have huniv : IsMeagre (Set.univ : Set (SeqSpace N)) := by
    rw [← Set.union_compl_self (finiteOccSet N)]
    exact hm1.union hm2
  have hne : (Set.univ : Set (SeqSpace N)).Nonempty :=
    ⟨fun _ : ℕ ↦ ⟨0, by omega⟩, trivial⟩
  exact not_isMeagre_of_isOpen isOpen_univ hne huniv

end Papers.arxiv_2311_04663
