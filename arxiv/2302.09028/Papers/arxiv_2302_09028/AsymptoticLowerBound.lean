module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Fractional colorings of
   partial t-trees with no large clique", arXiv:2302.09028, https://arxiv.org/abs/2302.09028,
   DOI: https://doi.org/10.1016/j.disc.2025.114495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_09028/README.md.
-/

public import Papers.arxiv_2302_09028.UpperBound
public import Papers.arxiv_2302_09028.RecursiveLowerBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Harmonic Growth and Asymptotic Lower Bounds (`arXiv:2302.09028`)

This module formalizes the extremal upper bound and $\omega = t$ tightness for $f(t, \omega)$,
the fixed-$r$ lower bound at $\omega = t - r$, the harmonic growth bound
$f(t, \omega) > t - \log t = (1 + o(1)) t$, the asymptotic lower bound
$f(t, \lfloor (1 - c) t \rfloor) \ge t + 1 + \frac{1}{2} \log (1 - 2 c) - o(1)$, and the main
introductory graph-existence lower bound from Peter Bradshaw, *Fractional colorings of partial
$t$-trees with no large clique* (`Fractional.tex`,
`arXiv:2302.09028`), under standard Lean axioms.

## Main declarations

- **Extremal upper bound and tightness at $\omega = t$**:
  `Papers.arxiv_2302_09028.maxFracChrom_le_upperBound`,
  `Papers.arxiv_2302_09028.maxFracChrom_lt_of_floor`,
  `Papers.arxiv_2302_09028.exists_graph_treewidth_eq_cliqueNum_eq_self`,
  `Papers.arxiv_2302_09028.maxFracChrom_self`.
- **Fixed-$r$ lower bound ($\omega = t - r$)**:
  `Papers.arxiv_2302_09028.exists_graph_cliqueNum_sub_const_ge`,
  `Papers.arxiv_2302_09028.exists_tendsto_fixed_r_lowerBound`.
- **Harmonic growth bound**:
  `Papers.arxiv_2302_09028.maxFracChrom_gt_sub_log`,
  `Papers.arxiv_2302_09028.maxFracChrom_gt_sub_log_of_div_le`,
  `Papers.arxiv_2302_09028.tendsto_maxFracChrom_div_atTop`.
- **Asymptotic lower bounds**:
  `Papers.arxiv_2302_09028.exists_tendsto_cor_asy`,
  `Papers.arxiv_2302_09028.eventually_maxFracChrom_ge_log`,
  `Papers.arxiv_2302_09028.exists_tendsto_graph_intro_LB`,
  `Papers.arxiv_2302_09028.eventually_exists_graph_intro_LB`.

## Source correspondence

Corresponds to `Fractional.tex`:
- Section 1.3 and Section 4 upper bounds on $f(t, \omega)$ and tightness at
  $\omega = t$ (`maxFracChrom_le_upperBound`, `maxFracChrom_lt_of_floor`,
  `exists_graph_treewidth_eq_cliqueNum_eq_self`, `maxFracChrom_self`)
- Section 4 fixed-$r$ lower bound for $\omega = t - r$ (`exists_graph_cliqueNum_sub_const_ge`,
  `exists_tendsto_fixed_r_lowerBound`)
- `\label{eqn:t}` (`maxFracChrom_gt_sub_log`, `maxFracChrom_gt_sub_log_of_div_le`,
  `tendsto_maxFracChrom_div_atTop`)
- `\label{cor:asy}` (`exists_tendsto_cor_asy`, `eventually_maxFracChrom_ge_log`)
- `\label{thm:intro_LB}` (`exists_tendsto_graph_intro_LB`, `eventually_exists_graph_intro_LB`)

## Formalization Notes

In `\label{eqn:t}` (`Fractional.tex`, lines 428–432), the strict inequality
$f(t, \omega) > t - \log t$ requires $2 \le t$ — equivalently $2 \le \omega$ under
$\frac{t + 1}{2} \le \omega \le t$ — because at $(t, \omega) = (1, 1)$ the class
$\mathcal{G}_{1, 1}$ of graphs of treewidth $1$ and clique number at most $1$ is empty whereas
$1 - \log 1 = 1$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_09028

/-! ### 1. Extremal Upper Bound and Tightness at $\omega = t$ -/

/-- For `1 ≤ t` and `2 ≤ ω ≤ t`, the extremal fractional chromatic number `maxFracChrom t ω` is at
most `t + (ω - 1) / t`. -/
theorem maxFracChrom_le_upperBound {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (hωt : ω ≤ t) :
    maxFracChrom t ω ≤ (t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ) :=
  (maxFracChrom_le_iff (Or.inr ⟨ht, hω⟩)).mpr fun _ G htw hcl ↦
    fractionalChromaticNumber_le_of_treewidth_eq G ht hω hωt htw hcl

/-- Linear-gap upper bound on `maxFracChrom`: when `0 < c < 1 / 2` and `1 ≤ t`, we have
`maxFracChrom t ⌊(1 - c) * t⌋₊ < t + 1 - c`. -/
theorem maxFracChrom_lt_of_floor {t : ℕ} {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) (ht : 1 ≤ t) :
    maxFracChrom t ⌊(1 - c) * (t : ℝ)⌋₊ < (t : ℝ) + 1 - c := by
  let ω : ℕ := ⌊(1 - c) * (t : ℝ)⌋₊
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  by_cases hfloor : 2 ≤ ω
  · have hωt : ω ≤ t := Nat.floor_le_of_le (by nlinarith)
    have hω_le : (ω : ℝ) ≤ (1 - c) * (t : ℝ) := Nat.floor_le (mul_nonneg (by linarith) ht_pos.le)
    have hdiv_lt : ((ω : ℝ) - 1) / (t : ℝ) < 1 - c := (div_lt_iff₀ ht_pos).mpr (by linarith)
    exact (maxFracChrom_le_upperBound ht hfloor hωt).trans_lt (by linarith)
  · have hemp : {x : ℝ | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.treewidth = t ∧ G.cliqueNum ≤ ω ∧ G.fractionalChromaticNumber = x} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨n, G, htw, hcl, _⟩ ↦ ?_
      have hclω : G.cliqueNum ≤ ω := hcl
      have hbot : G = ⊥ := by
        ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
        have hcard : ({u, v} : Finset (Fin n)).card = 2 := Finset.card_pair (G.ne_of_adj hadj)
        have hcl2 : G.IsClique (({u, v} : Finset (Fin n)) : Set (Fin n)) := by
          simp [SimpleGraph.isClique_iff, Set.Pairwise, hadj, hadj.symm]
        have := hcl2.card_le_cliqueNum
        omega
      rw [hbot, SimpleGraph.treewidth_bot] at htw
      omega
    rw [maxFracChrom_def, hemp, Real.sSup_empty]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith

/-- For every `t ≥ 2`, there exists a finite simple graph of treewidth `t`, clique number `t`, and
fractional chromatic number equal to `t + 1 - 1 / t`, witnessing tightness of the upper bound at
`ω = t`. -/
theorem exists_graph_treewidth_eq_cliqueNum_eq_self {t : ℕ} (ht : 2 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.treewidth = t ∧ G.cliqueNum = t ∧
      G.fractionalChromaticNumber = (t : ℝ) + 1 - 1 / (t : ℝ) := by
  obtain ⟨n, G, htw, hcl, hge⟩ :=
    exists_graph_fractionalChromaticNumber_ge_harmonic ht le_rfl (by omega)
  refine ⟨n, G, htw, hcl, le_antisymm ?_ (by simpa [Nat.sub_self, Nat.add_sub_cancel] using hge)⟩
  exact fractionalChromaticNumber_le_of_cliqueNum_le_treewidth G ht htw.le hcl.le

/-- Exact value of the extremal function at `ω = t`: for `2 ≤ t`,
`maxFracChrom t t = t + 1 - 1 / t`. -/
theorem maxFracChrom_self {t : ℕ} (ht : 2 ≤ t) :
    maxFracChrom t t = (t : ℝ) + 1 - 1 / (t : ℝ) := by
  obtain ⟨_, G, htw, hcl, hχ⟩ := exists_graph_treewidth_eq_cliqueNum_eq_self ht
  refine le_antisymm ?_ (hχ ▸ fractionalChromaticNumber_le_maxFracChrom htw hcl.le)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (maxFracChrom_le_upperBound (by omega) ht le_rfl).trans_eq (by field_simp; ring)

/-! ### 2. Fixed-$r$ Lower Bound ($\omega = t - r$) -/

/-- Explicit finite-`t` lower bound for clique number `ω = t - r`: whenever `2 * r + 1 ≤ t` and
`r + 2 ≤ t`, there exists a finite simple graph of treewidth `t` and clique number `t - r` whose
fractional chromatic number is at least `t + 1 - (r + 1) / (t - 2 * r)`. -/
theorem exists_graph_cliqueNum_sub_const_ge {r t : ℕ} (ht1 : 2 * r + 1 ≤ t) (ht2 : r + 2 ≤ t) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.treewidth = t ∧ G.cliqueNum = t - r ∧
      (t : ℝ) + 1 - ((r : ℝ) + 1) / ((t - 2 * r : ℕ) : ℝ) ≤ G.fractionalChromaticNumber := by
  obtain ⟨n, G, htw, hcl, hge⟩ :=
    exists_graph_fractionalChromaticNumber_ge_harmonic (t := t) (ω := t - r) (by omega)
      (by omega) (by omega)
  refine ⟨n, G, htw, hcl, ?_⟩
  rw [show t - (t - r) + 1 = r + 1 by omega] at hge
  have hden_pos : (0 : ℝ) < ((t - 2 * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_le : ∑ i ∈ Finset.Icc 1 (r + 1), 1 / ((t - r + 1 - i : ℕ) : ℝ) ≤
      ((r : ℝ) + 1) / ((t - 2 * r : ℕ) : ℝ) := by
    calc ∑ i ∈ Finset.Icc 1 (r + 1), 1 / ((t - r + 1 - i : ℕ) : ℝ)
        ≤ ∑ _i ∈ Finset.Icc 1 (r + 1), 1 / ((t - 2 * r : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i hi ↦ one_div_le_one_div_of_le hden_pos <| by
            have := Finset.mem_Icc.mp hi; exact_mod_cast (by omega : t - 2 * r ≤ t - r + 1 - i)
      _ = ((r : ℝ) + 1) / ((t - 2 * r : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show r + 1 + 1 - 1 = r + 1 by omega, nsmul_eq_mul]
          push_cast; ring
  linarith

/-- Asymptotic fixed-$r$ lower bound: for every `r : ℕ`, there exists `δ : ℕ → ℝ` tending to `0`
as `t → ∞` such that for all `t ≥ max (2 * r + 1) (r + 2)`, some finite simple graph `G` has
treewidth `t`, clique number `t - r`, and fractional chromatic number at least
`t + 1 - (1 + δ t) * (r + 1) / t`. -/
theorem exists_tendsto_fixed_r_lowerBound (r : ℕ) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ t : ℕ, max (2 * r + 1) (r + 2) ≤ t →
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.treewidth = t ∧ G.cliqueNum = t - r ∧
          (t : ℝ) + 1 - (1 + δ t) * ((r : ℝ) + 1) / (t : ℝ) ≤ G.fractionalChromaticNumber := by
  let δ : ℕ → ℝ := fun t ↦ if 2 * r + 1 ≤ t then (t : ℝ) / ((t - 2 * r : ℕ) : ℝ) - 1 else 0
  have hshift : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) + -(2 * (r : ℝ)))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-(2 * (r : ℝ))) tendsto_natCast_atTop_atTop
  have hlim_aux : Filter.Tendsto
      (fun t : ℕ ↦ (2 * (r : ℝ)) * ((t : ℝ) + -(2 * (r : ℝ)))⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hshift)
  have hδ : Filter.Tendsto δ Filter.atTop (nhds 0) := by
    refine hlim_aux.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * r + 1)] with t ht
    have hsub_cast : ((t - 2 * r : ℕ) : ℝ) = (t : ℝ) - 2 * (r : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * r ≤ t), Nat.cast_mul, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (t : ℝ) - 2 * (r : ℝ) :=
      hsub_cast ▸ Nat.cast_pos.mpr (by omega)
    simp only [δ, ht, ↓reduceIte, hsub_cast]
    field_simp [hpos.ne', (show (t : ℝ) + -(2 * (r : ℝ)) ≠ 0 by linarith)]; ring
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have ht1 : 2 * r + 1 ≤ t := (le_max_left _ _).trans ht
  have ht2 : r + 2 ≤ t := (le_max_right _ _).trans ht
  obtain ⟨n, G, htw, hcl, hge⟩ := exists_graph_cliqueNum_sub_const_ge ht1 ht2
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((t - 2 * r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : (1 + δ t) * ((r : ℝ) + 1) / (t : ℝ) = ((r : ℝ) + 1) / ((t - 2 * r : ℕ) : ℝ) := by
    simp only [δ, ht1, ↓reduceIte]; field_simp [ht_pos.ne', hden_pos.ne']; ring
  exact ⟨n, G, htw, hcl, by linarith⟩

/-! ### 3. Harmonic Growth Bound -/

private lemma harmonic_sum_lt_one_add_log {ω : ℕ} (hω : 2 ≤ ω) :
    ∑ k ∈ Finset.Icc 1 ω, 1 / (k : ℝ) < 1 + Real.log (ω : ℝ) := by
  induction ω, hω using Nat.le_induction with
  | base =>
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    have hlog := Real.log_lt_sub_one_of_pos (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)
    rw [one_div, Real.log_inv] at hlog; norm_num at hlog ⊢; linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hlog := Real.log_lt_sub_one_of_pos (x := (m : ℝ) / ((m : ℝ) + 1))
      (div_pos hm_pos hm1_pos) (div_ne_one_of_ne (by linarith))
    rw [Real.log_div hm_pos.ne' hm1_pos.ne',
      show (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) by field_simp; ring] at hlog
    push_cast; linarith

/-- Harmonic growth lower bound: for `2 ≤ t`, `t + 1 ≤ 2 * ω`, and `ω ≤ t`, the extremal
fractional chromatic number satisfies `t - Real.log t < maxFracChrom t ω`. -/
theorem maxFracChrom_gt_sub_log {t ω : ℕ} (ht : 2 ≤ t) (htω : t + 1 ≤ 2 * ω) (hωt : ω ≤ t) :
    (t : ℝ) - Real.log (t : ℝ) < maxFracChrom t ω := by
  have hω2 : 2 ≤ ω := by omega
  have hrec := maxFracChrom_ge_harmonic hω2 hωt htω
  let rev : ℕ → ℕ := fun i ↦ ω + 1 - i
  have hinj : Set.InjOn rev (Finset.Icc 1 (t - ω + 1) : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; dsimp [rev] at heq; omega
  have hsub : (Finset.Icc 1 (t - ω + 1)).image rev ⊆ Finset.Icc 1 ω := fun k hk ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    have := Finset.mem_Icc.mp hi; dsimp [rev]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_le : ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / ((ω + 1 - i : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 ω, 1 / (k : ℝ) := by
    rw [← Finset.sum_image (f := fun k : ℕ ↦ 1 / (k : ℝ)) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hlog_mono : Real.log (ω : ℝ) ≤ Real.log (t : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hωt)
  linarith [harmonic_sum_lt_one_add_log hω2]

/-- Real-inequality formulation of `maxFracChrom_gt_sub_log` assuming `2 ≤ t`,
`((t : ℝ) + 1) / 2 ≤ (ω : ℝ)`, and `ω ≤ t`. -/
theorem maxFracChrom_gt_sub_log_of_div_le {t ω : ℕ} (ht : 2 ≤ t)
    (htω : ((t : ℝ) + 1) / 2 ≤ (ω : ℝ)) (hωt : ω ≤ t) :
    (t : ℝ) - Real.log (t : ℝ) < maxFracChrom t ω :=
  maxFracChrom_gt_sub_log ht (by exact_mod_cast (show (t : ℝ) + 1 ≤ 2 * (ω : ℝ) by linarith)) hωt

/-- Asymptotic growth rate `maxFracChrom t (ω t) = (1 + o(1)) t`: for any sequence `ω : ℕ → ℕ`
eventually satisfying `t + 1 ≤ 2 * ω t` and `ω t ≤ t`, the ratio `maxFracChrom t (ω t) / t`
tends to `1` as `t → ∞`. -/
theorem tendsto_maxFracChrom_div_atTop {ω : ℕ → ℕ}
    (hω : ∀ᶠ t in Filter.atTop, t + 1 ≤ 2 * ω t ∧ ω t ≤ t) :
    Filter.Tendsto (fun t : ℕ ↦ maxFracChrom t (ω t) / (t : ℝ)) Filter.atTop (nhds 1) := by
  have hlog_div : Filter.Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have h_inv : Filter.Tendsto (fun t : ℕ ↦ 1 / (t : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, one_div] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow : Filter.Tendsto (fun t : ℕ ↦ 1 - Real.log (t : ℝ) / (t : ℝ))
      Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub hlog_div
  have hhigh : Filter.Tendsto (fun t : ℕ ↦ 1 + 1 / (t : ℝ)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add h_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [hω, Filter.eventually_ge_atTop 2] with t ⟨htω, hωt⟩ ht2
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    calc 1 - Real.log (t : ℝ) / (t : ℝ)
        = ((t : ℝ) - Real.log (t : ℝ)) / (t : ℝ) := by field_simp [ht_pos.ne']
      _ ≤ maxFracChrom t (ω t) / (t : ℝ) :=
          div_le_div_of_nonneg_right (maxFracChrom_gt_sub_log ht2 htω hωt).le ht_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht1
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    calc maxFracChrom t (ω t) / (t : ℝ)
        ≤ ((t : ℝ) + 1) / (t : ℝ) :=
          div_le_div_of_nonneg_right (maxFracChrom_le_add_one t (ω t)) ht_pos.le
      _ = 1 + 1 / (t : ℝ) := by field_simp [ht_pos.ne']

/-! ### 4. Asymptotic Lower Bound -/

private lemma one_div_le_half_log_sub {d : ℝ} (hd : 2 < d) :
    1 / d ≤ (1 / 2 : ℝ) * (Real.log d - Real.log (d - 2)) := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hd2 hd0)
  rw [Real.log_div hd2.ne' hd0.ne',
    show (d - 2) / d - 1 = -(2 * (1 / d)) by field_simp [hd0.ne']; ring] at hlog
  linarith

private lemma sum_Icc_sub_succ (g : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, (g i - g (i + 1)) = g 1 - g (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

private lemma odd_harmonic_sum_le_neg_half_log {t ω : ℕ} (hωt : ω ≤ t) (htω : t + 4 ≤ 2 * ω) :
    ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / ((t + 1 - 2 * i : ℕ) : ℝ) ≤
      -(1 / 2 : ℝ) * Real.log ((2 * (ω : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1)) := by
  let k : ℕ := t - ω + 1
  let g : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) * Real.log ((t : ℝ) + 1 - 2 * (i : ℝ))
  have hk : 1 ≤ k := by omega
  have hstep : ∀ i ∈ Finset.Icc 1 k, 1 / ((t + 1 - 2 * i : ℕ) : ℝ) ≤ g i - g (i + 1) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have hcast : ((t + 1 - 2 * i : ℕ) : ℝ) = (t : ℝ) + 1 - 2 * (i : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * i ≤ t + 1)]; push_cast; ring
    have hd : 2 < (t : ℝ) + 1 - 2 * (i : ℝ) :=
      hcast ▸ (by exact_mod_cast (by omega : 2 < t + 1 - 2 * i))
    have hnext : (t : ℝ) + 1 - 2 * (i : ℝ) - 2 = (t : ℝ) + 1 - 2 * ((i + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast]; simpa [g, hnext, mul_sub] using one_div_le_half_log_sub hd
  have hsum := (Finset.sum_le_sum hstep).trans_eq (sum_Icc_sub_succ g hk)
  have ht1_pos : 0 < (t : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 4 ≤ t)
    linarith
  have hnum_pos : 0 < 2 * (ω : ℝ) - (t : ℝ) - 3 := by
    have : (t : ℝ) + 4 ≤ 2 * (ω : ℝ) := by exact_mod_cast htω
    linarith
  have hk_cast : ((k + 1 : ℕ) : ℝ) = (t : ℝ) - (ω : ℝ) + 2 := by
    dsimp [k]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hωt, Nat.cast_one]; ring
  have htel : g 1 - g (k + 1) =
      -(1 / 2 : ℝ) * Real.log ((2 * (ω : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1)) := by
    dsimp [g]
    rw [Nat.cast_one, hk_cast, show (t : ℝ) + 1 - 2 * 1 = (t : ℝ) - 1 by ring,
      show (t : ℝ) + 1 - 2 * ((t : ℝ) - (ω : ℝ) + 2) = 2 * (ω : ℝ) - (t : ℝ) - 3 by ring,
      Real.log_div hnum_pos.ne' ht1_pos.ne']
    ring
  exact hsum.trans_eq htel

private lemma maxFracChrom_ge_explicit_log {t ω : ℕ} (hωt : ω ≤ t) (htω : t + 4 ≤ 2 * ω)
    (hlog : Real.log (t : ℝ) < ((2 * ω - t - 1 : ℕ) : ℝ)) :
    (t : ℝ) + 1 +
        (1 - Real.log (t : ℝ) / ((2 * ω - t - 1 : ℕ) : ℝ))⁻¹ *
          ((1 / 2 : ℝ) * Real.log ((2 * (ω : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1))) ≤
      maxFracChrom t ω := by
  let m : ℕ := 2 * ω - t - 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_t_nonneg : 0 ≤ Real.log (t : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hfac_pos : 0 < 1 - Real.log (t : ℝ) / (m : ℝ) := by
    linarith [(div_lt_one hm_pos).mpr hlog]
  have hrec := maxFracChrom_ge_recursion (by omega) hωt (by omega)
  have hterm : ∀ i ∈ Finset.Icc 1 (t - ω + 1),
      1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i) ≤
        (1 - Real.log (t : ℝ) / (m : ℝ))⁻¹ * (1 / ((t + 1 - 2 * i : ℕ) : ℝ)) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    let ti : ℕ := t + 1 - 2 * i
    let ωi : ℕ := ω + 1 - i
    have hti_pos : (0 : ℝ) < (ti : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_ge : (ti : ℝ) - Real.log (ti : ℝ) ≤ maxFracChrom ti ωi := by
      by_cases hlt : i ≤ t - ω
      · exact (maxFracChrom_gt_sub_log (by omega) (by omega) (by omega)).le
      · rw [show ωi = ti + 1 by omega, maxFracChrom_succ_self]
        linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ti) : (1 : ℝ) ≤ (ti : ℝ))]
    have hdiv_le : Real.log (ti : ℝ) / (ti : ℝ) ≤ Real.log (t : ℝ) / (m : ℝ) :=
      (div_le_div_of_nonneg_right
        (Real.log_le_log hti_pos (Nat.cast_le.mpr (by omega : ti ≤ t))) hti_pos.le).trans
        (div_le_div_of_nonneg_left hlog_t_nonneg hm_pos (Nat.cast_le.mpr (by omega : m ≤ ti)))
    have hprod_le : (ti : ℝ) * (1 - Real.log (t : ℝ) / (m : ℝ)) ≤ maxFracChrom ti ωi := by
      nlinarith [mul_le_mul_of_nonneg_left hdiv_le hti_pos.le,
        mul_div_cancel₀ (Real.log (ti : ℝ)) hti_pos.ne']
    calc 1 / maxFracChrom ti ωi
        ≤ 1 / ((ti : ℝ) * (1 - Real.log (t : ℝ) / (m : ℝ))) :=
          one_div_le_one_div_of_le (mul_pos hti_pos hfac_pos) hprod_le
      _ = (1 - Real.log (t : ℝ) / (m : ℝ))⁻¹ * (1 / (ti : ℝ)) := by
          field_simp [hti_pos.ne', hfac_pos.ne']
  have hsum_le : ∑ i ∈ Finset.Icc 1 (t - ω + 1),
        1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i) ≤
      (1 - Real.log (t : ℝ) / (m : ℝ))⁻¹ *
        (-(1 / 2 : ℝ) * Real.log ((2 * (ω : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1))) := by
    calc ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / maxFracChrom (t + 1 - 2 * i) (ω + 1 - i)
        ≤ ∑ i ∈ Finset.Icc 1 (t - ω + 1),
            (1 - Real.log (t : ℝ) / (m : ℝ))⁻¹ * (1 / ((t + 1 - 2 * i : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (1 - Real.log (t : ℝ) / (m : ℝ))⁻¹ *
            ∑ i ∈ Finset.Icc 1 (t - ω + 1), 1 / ((t + 1 - 2 * i : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 - Real.log (t : ℝ) / (m : ℝ))⁻¹ *
            (-(1 / 2 : ℝ) * Real.log ((2 * (ω : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left (odd_harmonic_sum_le_neg_half_log hωt htω)
            (inv_nonneg.mpr hfac_pos.le)
  linarith

private lemma tendsto_ratio_floor_atTop {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto
      (fun t : ℕ ↦ (2 * (⌊(1 - c) * (t : ℝ)⌋₊ : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1))
      Filter.atTop (nhds (1 - 2 * c)) := by
  have hshift : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) + (-1 : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) - 1)⁻¹) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, sub_eq_add_neg] using tendsto_inv_atTop_zero.comp hshift
  have hlow : Filter.Tendsto
      (fun t : ℕ ↦ (1 - 2 * c) + ((1 - 2 * c) - 5) * ((t : ℝ) - 1)⁻¹)
      Filter.atTop (nhds (1 - 2 * c)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hhigh : Filter.Tendsto
      (fun t : ℕ ↦ (1 - 2 * c) + ((1 - 2 * c) - 3) * ((t : ℝ) - 1)⁻¹)
      Filter.atTop (nhds (1 - 2 * c)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with t ht2
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      linarith
    have hgt : (1 - c) * (t : ℝ) - 1 < (⌊(1 - c) * (t : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - c) * (t : ℝ))]
    calc (1 - 2 * c) + ((1 - 2 * c) - 5) * ((t : ℝ) - 1)⁻¹
        = ((1 - 2 * c) * (t : ℝ) - 5) / ((t : ℝ) - 1) := by field_simp [ht1_pos.ne']; ring
      _ ≤ (2 * (⌊(1 - c) * (t : ℝ)⌋₊ : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) ht1_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 2] with t ht2
    have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
      linarith
    have hle : (⌊(1 - c) * (t : ℝ)⌋₊ : ℝ) ≤ (1 - c) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg t))
    calc (2 * (⌊(1 - c) * (t : ℝ)⌋₊ : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1)
        ≤ ((1 - 2 * c) * (t : ℝ) - 3) / ((t : ℝ) - 1) :=
          div_le_div_of_nonneg_right (by linarith) ht1_pos.le
      _ = (1 - 2 * c) + ((1 - 2 * c) - 3) * ((t : ℝ) - 1)⁻¹ := by
          field_simp [ht1_pos.ne']; ring

private lemma tendsto_log_div_bottom_atTop {c : ℝ} (hc1 : c < 1 / 2) :
    Filter.Tendsto
      (fun t : ℕ ↦ Real.log (t : ℝ) / ((2 * ⌊(1 - c) * (t : ℝ)⌋₊ - t - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have ha_pos : 0 < (1 - 2 * c) / 2 := by linarith
  have hupper : Filter.Tendsto
      (fun t : ℕ ↦ Real.log (t : ℝ) / (((1 - 2 * c) / 2) * (t : ℝ))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop ((1 - 2 * c) / 2) 0 1 ha_pos.ne').comp
        tendsto_natCast_atTop_atTop
  have hev_large : ∀ᶠ t : ℕ in Filter.atTop, 6 ≤ (1 - 2 * c) * (t : ℝ) :=
    (Filter.Tendsto.const_mul_atTop (by linarith : 0 < 1 - 2 * c)
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with t ht1
    have hlog_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht1)
    positivity
  · filter_upwards [hev_large, Filter.eventually_ge_atTop 1] with t ht6 ht1
    have hlog_nonneg : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht1)
    have hgt_floor : (1 - c) * (t : ℝ) - 1 < (⌊(1 - c) * (t : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - c) * (t : ℝ))]
    have ht_le_nat : t + 1 ≤ 2 * ⌊(1 - c) * (t : ℝ)⌋₊ := by
      have : t + 4 < 2 * ⌊(1 - c) * (t : ℝ)⌋₊ :=
        by exact_mod_cast (show (t : ℝ) + 4 < 2 * (⌊(1 - c) * (t : ℝ)⌋₊ : ℝ) by linarith)
      omega
    have hm_cast : ((2 * ⌊(1 - c) * (t : ℝ)⌋₊ - t - 1 : ℕ) : ℝ) =
        2 * (⌊(1 - c) * (t : ℝ)⌋₊ : ℝ) - (t : ℝ) - 1 := by
      rw [Nat.sub_sub, Nat.cast_sub ht_le_nat]; push_cast; ring
    have hlin_pos : 0 < ((1 - 2 * c) / 2) * (t : ℝ) :=
      mul_pos ha_pos (Nat.cast_pos.mpr ht1)
    exact div_le_div_of_nonneg_left hlog_nonneg hlin_pos (by rw [hm_cast]; linarith)

/-- Asymptotic lower bound on `maxFracChrom t ⌊(1 - c) * t⌋₊`: for `0 < c < 1 / 2`, there exist
an error sequence `e : ℕ → ℝ` tending to `0` at infinity and a threshold `T₀ : ℕ` such that for
all `t ≥ T₀`, `t + 1 + (1 / 2) * Real.log (1 - 2 * c) - e t ≤ maxFracChrom t ⌊(1 - c) * t⌋₊`. -/
theorem exists_tendsto_cor_asy {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃ (e : ℕ → ℝ) (T₀ : ℕ), Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ t ≥ T₀,
        (t : ℝ) + 1 + (1 / 2 : ℝ) * Real.log (1 - 2 * c) - e t ≤
          maxFracChrom t ⌊(1 - c) * (t : ℝ)⌋₊ := by
  let ω : ℕ → ℕ := fun t ↦ ⌊(1 - c) * (t : ℝ)⌋₊
  let m : ℕ → ℕ := fun t ↦ 2 * ω t - t - 1
  let F : ℕ → ℝ := fun t ↦
    (1 - Real.log (t : ℝ) / (m t : ℝ))⁻¹ *
      ((1 / 2 : ℝ) * Real.log ((2 * (ω t : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1)))
  have h12c : 0 < 1 - 2 * c := by linarith
  have hL : Filter.Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (m t : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_log_div_bottom_atTop hc1
  have hlogR : Filter.Tendsto
      (fun t : ℕ ↦ Real.log ((2 * (ω t : ℝ) - (t : ℝ) - 3) / ((t : ℝ) - 1)))
      Filter.atTop (nhds (Real.log (1 - 2 * c))) :=
    (Real.continuousAt_log h12c.ne').tendsto.comp (tendsto_ratio_floor_atTop hc0 hc1)
  have hinvL : Filter.Tendsto (fun t : ℕ ↦ (1 - Real.log (t : ℝ) / (m t : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun t : ℕ ↦ 1 - Real.log (t : ℝ) / (m t : ℝ))
        Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.sub hL
    simpa using hsub.inv₀ one_ne_zero
  have hF : Filter.Tendsto F Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log (1 - 2 * c))) := by
    simpa [F] using hinvL.mul (tendsto_const_nhds.mul hlogR)
  have hev_tω : ∀ᶠ t : ℕ in Filter.atTop, t + 4 ≤ 2 * ω t := by
    filter_upwards [(Filter.Tendsto.const_mul_atTop h12c
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 6] with t ht6
    have hgt : (1 - c) * (t : ℝ) - 1 < (ω t : ℝ) := by
      linarith [Nat.lt_floor_add_one ((1 - c) * (t : ℝ))]
    exact (by exact_mod_cast (show (t : ℝ) + 4 < 2 * (ω t : ℝ) by linarith) : t + 4 < 2 * ω t).le
  have hev_log : ∀ᶠ t : ℕ in Filter.atTop, Real.log (t : ℝ) < (m t : ℝ) := by
    filter_upwards [hev_tω, hL.eventually (Iio_mem_nhds zero_lt_one)] with t htω hlt1
    exact (div_lt_one (Nat.cast_pos.mpr (by dsimp [m]; omega))).mp hlt1
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hev_tω.and hev_log)
  let e : ℕ → ℝ := fun t ↦
    if T₀ ≤ t then (1 / 2 : ℝ) * Real.log (1 - 2 * c) - F t else 0
  have he_lim : Filter.Tendsto e Filter.atTop (nhds 0) := by
    have hdiff : Filter.Tendsto
        (fun t : ℕ ↦ (1 / 2 : ℝ) * Real.log (1 - 2 * c) - F t) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log (1 - 2 * c))).sub hF
    refine hdiff.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop T₀] with t ht; simp [e, ht]
  refine ⟨e, T₀, he_lim, fun t ht ↦ ?_⟩
  obtain ⟨htω, hlog⟩ := hT₀ t ht
  have hωt : ω t ≤ t := Nat.floor_le_of_le (by have := Nat.cast_nonneg (α := ℝ) t; nlinarith)
  have hexp := maxFracChrom_ge_explicit_log hωt htω hlog
  have he_eq : (t : ℝ) + 1 + (1 / 2 : ℝ) * Real.log (1 - 2 * c) - e t = (t : ℝ) + 1 + F t := by
    simp only [e, ht, ↓reduceIte]; ring
  dsimp only [F, m, ω] at he_eq hexp ⊢; linarith

/-- Neighborhood-filter formulation of `exists_tendsto_cor_asy`: for `0 < c < 1 / 2` and every
`ε > 0`, eventually as `t → ∞` we have
`t + 1 + (1 / 2) * Real.log (1 - 2 * c) - ε ≤ maxFracChrom t ⌊(1 - c) * t⌋₊`. -/
theorem eventually_maxFracChrom_ge_log {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∀ ε > 0, ∀ᶠ t : ℕ in Filter.atTop,
      (t : ℝ) + 1 + (1 / 2 : ℝ) * Real.log (1 - 2 * c) - ε ≤
        maxFracChrom t ⌊(1 - c) * (t : ℝ)⌋₊ := by
  obtain ⟨e, T₀, he, hbound⟩ := exists_tendsto_cor_asy hc0 hc1
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop T₀, he.eventually (Iio_mem_nhds hε)] with t ht het
  have het' : e t < ε := het
  linarith [hbound t ht]

/-- Graph-existence asymptotic lower bound: for `0 < c < 1 / 2`, there exist an error sequence
`e : ℕ → ℝ` tending to `0` at infinity and a threshold `T₀ : ℕ` such that for every `t ≥ T₀`,
there exists a finite simple graph `G` of treewidth `t` and clique number `⌊(1 - c) * t⌋₊`
satisfying `t + 1 + (1 / 2) * Real.log (1 - 2 * c) - e t ≤ G.fractionalChromaticNumber`. -/
theorem exists_tendsto_graph_intro_LB {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∃ (e : ℕ → ℝ) (T₀ : ℕ), Filter.Tendsto e Filter.atTop (nhds 0) ∧
      ∀ t ≥ T₀, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.treewidth = t ∧ G.cliqueNum = ⌊(1 - c) * (t : ℝ)⌋₊ ∧
          (t : ℝ) + 1 + (1 / 2 : ℝ) * Real.log (1 - 2 * c) - e t ≤
            G.fractionalChromaticNumber := by
  obtain ⟨e₀, T₀, he₀, hbound₀⟩ := exists_tendsto_cor_asy hc0 hc1
  let e : ℕ → ℝ := fun t ↦ e₀ t + 1 / ((t : ℝ) + 1)
  have hshift : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) + (1 : ℝ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hshift
  have he : Filter.Tendsto e Filter.atTop (nhds 0) := by simpa [e] using he₀.add hinv
  refine ⟨e, max T₀ 4, he, fun t ht ↦ ?_⟩
  have htT₀ : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht4 : 4 ≤ t := (le_max_right _ _).trans ht
  let ω : ℕ := ⌊(1 - c) * (t : ℝ)⌋₊
  have hω2 : 2 ≤ ω := Nat.le_floor <| by
    have : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4
    push_cast; nlinarith
  have hωt : ω ≤ t + 1 :=
    (Nat.floor_le_of_le (by have := Nat.cast_nonneg (α := ℝ) t; nlinarith)).trans (Nat.le_succ t)
  obtain ⟨n, G, htw, hcl, hgt⟩ :=
    exists_graph_treewidth_eq_cliqueNum_eq_gt (by omega) hω2 hωt
      (by positivity : 0 < 1 / ((t : ℝ) + 1))
  exact ⟨n, G, htw, hcl, by dsimp [e]; linarith [hbound₀ t htT₀]⟩

/-- Filter-`atTop` formulation of `exists_tendsto_graph_intro_LB`: for `0 < c < 1 / 2` and every
`ε > 0`, eventually as `t → ∞` there exists a finite simple graph `G` of treewidth `t` and clique
number `⌊(1 - c) * t⌋₊` satisfying
`t + 1 + (1 / 2) * Real.log (1 - 2 * c) - ε ≤ G.fractionalChromaticNumber`. -/
theorem eventually_exists_graph_intro_LB {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    ∀ ε > 0, ∀ᶠ t : ℕ in Filter.atTop, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.treewidth = t ∧ G.cliqueNum = ⌊(1 - c) * (t : ℝ)⌋₊ ∧
        (t : ℝ) + 1 + (1 / 2 : ℝ) * Real.log (1 - 2 * c) - ε ≤
          G.fractionalChromaticNumber := by
  obtain ⟨e, T₀, he, hbound⟩ := exists_tendsto_graph_intro_LB hc0 hc1
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop T₀, he.eventually (Iio_mem_nhds hε)] with t ht het
  obtain ⟨n, G, htw, hcl, hG⟩ := hbound t ht
  have het' : e t < ε := het
  exact ⟨n, G, htw, hcl, by linarith⟩

end Papers.arxiv_2302_09028
