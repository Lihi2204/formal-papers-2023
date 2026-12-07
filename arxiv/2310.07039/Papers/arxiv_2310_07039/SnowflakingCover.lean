module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07039.Defs
public import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Order.Lattice
import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Snowflaked `PiLp` Covering Numbers and Concentration Bounds

Covering-number, measurability, Chernoff lower-tail, and independent sample-noise union bounds
supporting the convergence rate analysis in Section 4 of the paper.

## Main declarations

- `Papers.arxiv_2310_07039.exists_finset_cover_piLp_of_isCompact`,
  `Papers.arxiv_2310_07039.exists_finset_cover_snowflaking_of_isCompact`: explicit polynomial
  covering bound $|\mathcal{B}_n| \le C_{\mathrm{cov}} r^{-d/\alpha}$ on bounded/compact subsets
  of `Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁`.
- `Papers.arxiv_2310_07039.prob_badHit_le`: multiplicative Chernoff lower-tail bound for sample
  counts in each covering ball.
- `Papers.arxiv_2310_07039.prob_goodHit_badNoise_le`: independent-noise failure probability
  bound over well-sampled covering balls without conditioning dependencies across balls.
- `Papers.arxiv_2310_07039.aemeasurable_sSup_abs_sub_on`,
  `Papers.arxiv_2310_07039.aemeasurable_lipschitzCeiling_snowflaked`,
  `Papers.arxiv_2310_07039.aemeasurable_lipschitzFloor_snowflaked`: `AEMeasurable` reduction
  for uniform error suprema over compact subsets via countable dense subsets.

## Source correspondence

- Covering number bound (Wu 2017, Theorem 14.2) in Appendix B (`autosam.tex`):
  `exists_finset_cover_snowflaking_of_isCompact`.
- Chernoff hit-count and independent-noise concentration bounds in Appendix B (`autosam.tex`):
  `prob_badHit_le`, `prob_goodHit_badNoise_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Metric.Snowflaking (toSnowflaking dist_toSnowflaking_toSnowflaking continuous_toSnowflaking)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Grid Covering Bounds on `PiLp` and `Metric.Snowflaking` -/

section SnowflakingCover

lemma norm_piLp_le_sum_abs {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (v : PiLp p (fun _ : Fin d ↦ ℝ)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  rcases isEmpty_or_nonempty (Fin d) with hem | _
  · have hv0 : v = 0 := PiLp.ext fun i ↦ hem.elim i
    simp [hv0]
  · set S : ℝ := ∑ i : Fin d, |v i|
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    by_cases hp : p = ⊤
    · subst hp
      rw [PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).mpr (Fact.out : 1 ≤ p)
      have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp1
      rw [PiLp.norm_eq_sum hp0]
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · have hv0 : ∀ i : Fin d, |v i| = 0 := fun i ↦
          le_antisymm
            (hS0 ▸ Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i))
            (abs_nonneg _)
        simp [Real.norm_eq_abs, hv0, Real.zero_rpow hp0.ne',
          Real.zero_rpow (inv_ne_zero hp0.ne'), ← hS0]
      · have hsum_le : ∑ i : Fin d, ‖v i‖ ^ p.toReal ≤ S ^ p.toReal := by
          have h1 : ∑ i : Fin d, (|v i| / S) ^ p.toReal ≤ ∑ i : Fin d, (|v i| / S) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle1 : |v i| / S ≤ 1 := (div_le_one hS_pos).mpr
              (Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i))
            exact Real.rpow_le_self_of_le_one (div_nonneg (abs_nonneg _) hS_pos.le) hle1 hp1
          have hsum_u : ∑ i : Fin d, (|v i| / S) = 1 := by
            rw [← Finset.sum_div, div_self hS_pos.ne']
          rw [hsum_u] at h1
          have h2 : ∑ i : Fin d, (|v i| / S) ^ p.toReal =
              (∑ i : Fin d, |v i| ^ p.toReal) / S ^ p.toReal := by
            simp_rw [Real.div_rpow (abs_nonneg _) hS_pos.le, Finset.sum_div]
          rw [h2, div_le_one (Real.rpow_pos_of_pos hS_pos _)] at h1
          simpa [Real.norm_eq_abs] using h1
        calc
          (∑ i : Fin d, ‖v i‖ ^ p.toReal) ^ (1 / p.toReal)
              ≤ (S ^ p.toReal) ^ (1 / p.toReal) :=
                Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
                  hsum_le (one_div_pos.mpr hp0).le
          _ = S := by
                rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

lemma exists_finset_cover_piLp_of_isCompact {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (hcomp : IsCompact 𝓧) :
    ∃ C_cov > 0, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ∃ C_fin : Finset (PiLp p (fun _ : Fin d ↦ ℝ)),
        (↑C_fin : Set (PiLp p (fun _ : Fin d ↦ ℝ))) ⊆ 𝓧 ∧
        (∀ x ∈ 𝓧, ∃ b ∈ C_fin, dist x b < r) ∧
        (C_fin.card : ℝ) ≤ C_cov * r ^ (-((d : ℝ))) := by
  classical
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : PiLp p (fun _ : Fin d ↦ ℝ))
  set R : ℝ := max R₀ 3
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_right R₀ 3)
  have hR_ge_three : 3 ≤ R := le_max_right R₀ 3
  have hR_norm : ∀ x ∈ 𝓧, ‖x‖ ≤ R := fun x hx ↦ by
    have h1 : dist x 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hx)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R₀ 3)
  set A : ℝ := 5 * R * ((d : ℝ) + 1)
  have hA_pos : 0 < A := by positivity
  refine ⟨A ^ d, pow_pos hA_pos d, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_le : r ≤ 1 := hr.2
  set step : ℝ := r / (2 * ((d : ℝ) + 1))
  have hstep_pos : 0 < step := by positivity
  set M : ℕ := Nat.ceil (R / step)
  have hM_le : (M : ℝ) < R / step + 1 := Nat.ceil_lt_add_one (div_nonneg hR_pos.le hstep_pos.le)
  let box : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let grid : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ box
  let hasCell : (Fin d → ℤ) → Prop := fun k ↦ ∃ x ∈ 𝓧, ∀ i : Fin d, Int.floor (x i / step) = k i
  let active : Finset (Fin d → ℤ) := grid.filter hasCell
  let rep : (Fin d → ℤ) → PiLp p (fun _ : Fin d ↦ ℝ) := fun k ↦
    if hk : hasCell k then Classical.choose hk else 0
  refine ⟨active.image rep, ?_, ?_, ?_⟩
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_image] at hb
    obtain ⟨k, hk, rfl⟩ := hb
    have hk_cell : hasCell k := (Finset.mem_filter.mp hk).2
    dsimp [rep]
    split_ifs
    exact (Classical.choose_spec hk_cell).1
  · intro x hx
    let k : Fin d → ℤ := fun i ↦ Int.floor (x i / step)
    have hk_grid : k ∈ grid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hxi_norm : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have hxi : |x i| ≤ R := hxi_norm.trans (hR_norm x hx)
      have hdiv_le : x i / step ≤ (M : ℝ) := by
        calc
          x i / step ≤ R / step := div_le_div_of_nonneg_right (abs_le.mp hxi).2 hstep_pos.le
          _ ≤ (M : ℝ) := Nat.le_ceil _
      have hdiv_ge : -((M : ℝ)) ≤ x i / step := by
        have h1 : -(R / step) ≤ x i / step := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (abs_le.mp hxi).1 hstep_pos.le
        have h2 : -((M : ℝ)) ≤ -(R / step) := neg_le_neg (Nat.le_ceil _)
        exact h2.trans h1
      exact ⟨Int.le_floor.mpr (by exact_mod_cast hdiv_ge),
        Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by
          calc
            x i / step ≤ (M : ℝ) := hdiv_le
            _ < ((M : ℤ) + 1 : ℤ) := by exact_mod_cast (lt_add_one (M : ℤ))))⟩
    have hk_cell : hasCell k := ⟨x, hx, fun _ ↦ rfl⟩
    have hk_act : k ∈ active := Finset.mem_filter.mpr ⟨hk_grid, hk_cell⟩
    refine ⟨rep k, Finset.mem_image_of_mem rep hk_act, ?_⟩
    have hrep_spec := Classical.choose_spec hk_cell
    have hrep_eq : rep k = Classical.choose hk_cell := by
      dsimp [rep]
      split_ifs
      rfl
    rw [hrep_eq, dist_eq_norm]
    have hcoord : ∀ i : Fin d, |x i - (Classical.choose hk_cell) i| < step := by
      intro i
      have h1 : (k i : ℝ) ≤ x i / step := Int.floor_le (x i / step)
      have h2 : x i / step < (k i : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (k i : ℝ) ≤ (Classical.choose hk_cell) i / step := by
        rw [← hrep_spec.2 i]
        exact Int.floor_le _
      have h4 : (Classical.choose hk_cell) i / step < (k i : ℝ) + 1 := by
        rw [← hrep_spec.2 i]
        exact Int.lt_floor_add_one _
      have habs_div : |x i / step - (Classical.choose hk_cell) i / step| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      have heq : x i - (Classical.choose hk_cell) i =
          step * (x i / step - (Classical.choose hk_cell) i / step) := by
        field_simp [hstep_pos.ne']
      rw [heq, abs_mul, abs_of_pos hstep_pos]
      simpa using mul_lt_mul_of_pos_left habs_div hstep_pos
    have hnorm_le : ‖x - Classical.choose hk_cell‖ ≤ ∑ _ : Fin d, step := by
      refine (norm_piLp_le_sum_abs _).trans ?_
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [PiLp.sub_apply] using (hcoord i).le
    have hsum_lt : (∑ _ : Fin d, step) < r := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      dsimp [step]
      have hd_lt : (d : ℝ) / ((d : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have heq : (d : ℝ) * (r / (2 * ((d : ℝ) + 1))) = ((d : ℝ) / ((d : ℝ) + 1)) * (r / 2) := by
        field_simp
      rw [heq]
      nlinarith
    exact hnorm_le.trans_lt hsum_lt
  · have hcard1 : (active.image rep).card ≤ active.card := Finset.card_image_le
    have hcard2 : active.card ≤ grid.card := Finset.card_filter_le _ _
    have hgrid_card : grid.card = (2 * M + 1) ^ d := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      dsimp [box]
      rw [Int.card_Icc]
      omega
    have hcard_le : ((active.image rep).card : ℝ) ≤ ((2 * (M : ℝ) + 1) ^ d) := by
      exact_mod_cast (hcard1.trans (hcard2.trans_eq hgrid_card))
    have hline_le : 2 * (M : ℝ) + 1 ≤ A / r := by
      have h1 : 2 * (M : ℝ) + 1 ≤ 2 * (R / step + 1) + 1 := by linarith
      have h2 : R / step = 2 * R * ((d : ℝ) + 1) / r := by
        dsimp [step]
        field_simp [hr_pos.ne']
      have h3 : 3 ≤ R * ((d : ℝ) + 1) / r := by
        have hnum : 3 ≤ R * ((d : ℝ) + 1) := by
          have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
          nlinarith
        calc
          (3 : ℝ) ≤ R * ((d : ℝ) + 1) := hnum
          _ = (R * ((d : ℝ) + 1)) / 1 := (div_one _).symm
          _ ≤ R * ((d : ℝ) + 1) / r := div_le_div_of_nonneg_left (by positivity) hr_pos hr_le
      have h4 : 2 * (R / step + 1) + 1 = 4 * R * ((d : ℝ) + 1) / r + 3 := by
        rw [h2]
        ring
      have h5 : 4 * R * ((d : ℝ) + 1) / r + 3 ≤ 5 * R * ((d : ℝ) + 1) / r := by
        have hsub : 4 * (R * ((d : ℝ) + 1) / r) + 3 ≤ 5 * (R * ((d : ℝ) + 1) / r) := by linarith
        linarith [show 4 * R * ((d : ℝ) + 1) / r = 4 * (R * ((d : ℝ) + 1) / r) by ring,
          show 5 * R * ((d : ℝ) + 1) / r = 5 * (R * ((d : ℝ) + 1) / r) by ring]
      exact h1.trans (h4.trans_le h5)
    calc
      ((active.image rep).card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ d := hcard_le
      _ ≤ (A / r) ^ d := pow_le_pow_left₀ (by positivity) hline_le d
      _ = A ^ d * r ^ (-((d : ℝ))) := by
        rw [div_pow, div_eq_mul_inv, Real.rpow_neg hr_pos.le, Real.rpow_natCast]

lemma exists_finset_cover_snowflaking_of_isCompact {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (hcomp : IsCompact 𝓧) :
    ∃ C_cov > 0, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      ∃ C_fin : Finset (PiLp p (fun _ : Fin d ↦ ℝ)),
        (↑C_fin : Set (PiLp p (fun _ : Fin d ↦ ℝ))) ⊆ 𝓧 ∧
        (∀ x ∈ 𝓧, ∃ b ∈ C_fin,
          dist (toSnowflaking x : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking b) < r) ∧
        (C_fin.card : ℝ) ≤ C_cov * r ^ (-((d : ℝ) / α)) := by
  obtain ⟨C_cov, hC_cov, hcov⟩ := exists_finset_cover_piLp_of_isCompact hcomp
  refine ⟨C_cov, hC_cov, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  have hr_le : r ≤ 1 := hr.2
  have hrp_pos : 0 < r ^ (1 / α) := Real.rpow_pos_of_pos hr_pos _
  have hrp_le : r ^ (1 / α) ≤ 1 := Real.rpow_le_one hr_pos.le hr_le (by positivity)
  obtain ⟨C_fin, hC_sub, hC_ball, hC_card⟩ := hcov (r ^ (1 / α)) ⟨hrp_pos, hrp_le⟩
  refine ⟨C_fin, hC_sub, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨b, hb, hxb⟩ := hC_ball x hx
    refine ⟨b, hb, ?_⟩
    rw [dist_toSnowflaking_toSnowflaking]
    calc
      dist x b ^ α < (r ^ (1 / α)) ^ α := Real.rpow_lt_rpow dist_nonneg hxb hα₀
      _ = r := by
        rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hα₀.ne', Real.rpow_one]
  · refine hC_card.trans_eq ?_
    rw [← Real.rpow_mul hr_pos.le]
    congr 2
    field_simp [hα₀.ne']

end SnowflakingCover

/-! ### Countable Dense Reduction for Uniform Error Suprema and Concentration Bounds -/

section ConcentrationAndMeasurability

private lemma sSup_continuousOn_eq_iSup_dense {X : Type*} [PseudoMetricSpace X] {𝓧 D₀ : Set X}
    (h𝓧 : 𝓧.Nonempty) (hD_sub : D₀ ⊆ 𝓧) (hD_clos : 𝓧 ⊆ closure D₀)
    {g : X → ℝ} (hg : ContinuousOn g 𝓧) (hbdd : BddAbove (g '' 𝓧)) :
    sSup (g '' 𝓧) = ⨆ y : D₀, g y.1 := by
  have hD_ne : D₀.Nonempty := by
    obtain ⟨x, hx⟩ := h𝓧
    have hcl := hD_clos hx
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty.mp h0, closure_empty] at hcl
    exact hcl
  have : Nonempty D₀ := hD_ne.to_subtype
  have hbdd_D : BddAbove (range fun y : D₀ ↦ g y.1) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨y, rfl⟩; exact hM ⟨y.1, hD_sub y.2, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (h𝓧.image g) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_cl : x ∈ closure D₀ := hD_clos hx
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
    have hgx : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g x)) :=
      (hg x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall fun k ↦
        hD_sub (hu_mem k)⟩)
    refine le_of_tendsto hgx (Eventually.of_forall fun k ↦ ?_)
    exact le_ciSup hbdd_D ⟨u k, hu_mem k⟩
  · refine ciSup_le fun y ↦ le_csSup hbdd ⟨y.1, hD_sub y.2, rfl⟩

lemma aemeasurable_sSup_abs_sub_on {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ))} (hcomp : IsCompact 𝓧) (h𝓧 : 𝓧.Nonempty)
    {I : Finset ℕ} (hI : I.Nonempty)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)}
    (hs_ae : ∀ i ∈ I, ∀ᵐ ω ∂P, s i ω ∈ 𝓧)
    {e : ℕ → Ω → ℝ}
    {f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ} (hf_cont : ContinuousOn f 𝓧)
    (L : ℝ)
    (pred : (I : Finset ℕ) → I.Nonempty →
      (ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁) → (ℕ → ℝ) → ℝ →
      Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁ → ℝ)
    (hpred_meas : ∀ (y : PiLp p (fun _ : Fin d ↦ ℝ)) (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
      Measurable f_ext →
      AEMeasurable (fun ω ↦ pred I hI (fun i ↦ toSnowflaking (s i ω))
        (fun i ↦ f_ext (s i ω) + e i ω) L (toSnowflaking y)) P)
    (hpred_cont : ∀ ω, Continuous
      (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦
        pred I hI (fun i ↦ toSnowflaking (s i ω))
          (fun i ↦ f (s i ω) + e i ω) L (toSnowflaking x)))
    (hpred_ext : ∀ (s₀ : ℕ → Metric.Snowflaking (PiLp p (fun _ : Fin d ↦ ℝ)) α hα₀ hα₁)
      (y₁ y₂ : ℕ → ℝ), (∀ i ∈ I, y₁ i = y₂ i) → ∀ x, pred I hI s₀ y₁ L x = pred I hI s₀ y₂ L x) :
    AEMeasurable (fun ω ↦ sSup ((fun x ↦
      |pred I hI (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L
        (toSnowflaking x) - f x|) '' 𝓧)) P := by
  classical
  obtain ⟨D₀, hD_count, hD_sub, hD_clos⟩ := TopologicalSpace.exists_countable_dense_subset 𝓧
  have : Countable D₀ := hD_count.to_subtype
  let f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ := 𝓧.piecewise f (fun _ ↦ 0)
  have hf_ext_meas : Measurable f_ext :=
    hf_cont.measurable_piecewise continuousOn_const hcomp.isClosed.measurableSet
  have hsup_meas : AEMeasurable (fun ω ↦ ⨆ y : D₀,
      |pred I hI (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f_ext (s i ω) + e i ω) L
        (toSnowflaking y.1) - f y.1|) P := by
    refine AEMeasurable.iSup fun y ↦ ?_
    exact continuous_abs.measurable.comp_aemeasurable
      ((hpred_meas y.1 f_ext hf_ext_meas).sub aemeasurable_const)
  have hae_eq : (fun ω ↦ ⨆ y : D₀,
      |pred I hI (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f_ext (s i ω) + e i ω) L
        (toSnowflaking y.1) - f y.1|) =ᵐ[P]
      (fun ω ↦ sSup ((fun x ↦
        |pred I hI (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L
          (toSnowflaking x) - f x|) '' 𝓧)) := by
    have hae_s : ∀ᵐ ω ∂P, ∀ i ∈ I, s i ω ∈ 𝓧 := (Filter.eventually_all_finset I).mpr hs_ae
    filter_upwards [hae_s] with ω hω
    have hcont_g : ContinuousOn (fun x ↦
        |pred I hI (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L
          (toSnowflaking x) - f x|) 𝓧 :=
      (((hpred_cont ω).continuousOn).sub hf_cont).abs
    have hbdd : BddAbove ((fun x ↦
        |pred I hI (fun i ↦ toSnowflaking (s i ω)) (fun i ↦ f (s i ω) + e i ω) L
          (toSnowflaking x) - f x|) '' 𝓧) :=
      (hcomp.image_of_continuousOn hcont_g).bddAbove
    rw [sSup_continuousOn_eq_iSup_dense h𝓧 hD_sub hD_clos hcont_g hbdd]
    refine iSup_congr fun y ↦ ?_
    congr 2
    refine hpred_ext _ _ _ (fun i hi ↦ ?_) _
    simp [f_ext, Set.piecewise_eq_of_mem _ _ _ (hω i hi)]
  exact hsup_meas.congr hae_eq

lemma aemeasurable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (I : Finset ι) (hI : I.Nonempty) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ I, AEMeasurable (g i) P) :
    AEMeasurable (fun ω ↦ I.inf' hI fun i ↦ g i ω) P := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert a I ha ih =>
    by_cases hIne : I.Nonempty
    · have heq : (fun ω ↦ (insert a I).inf' hI fun i ↦ g i ω) =
          (g a) ⊓ (fun ω ↦ I.inf' hIne fun i ↦ g i ω) := by
        ext ω
        exact Finset.inf'_insert hIne (f := fun i ↦ g i ω)
      rw [heq]
      exact (hg a (Finset.mem_insert_self a I)).inf
        (ih hIne fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIne
      have heq : (fun ω ↦ (insert a I).inf' hI fun i ↦ g i ω) = g a := by
        ext ω
        simp [hI0]
      rw [heq]
      exact hg a (Finset.mem_insert_self a I)

lemma aemeasurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (I : Finset ι) (hI : I.Nonempty) (g : ι → Ω → ℝ)
    (hg : ∀ i ∈ I, AEMeasurable (g i) P) :
    AEMeasurable (fun ω ↦ I.sup' hI fun i ↦ g i ω) P := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hI
  | @insert a I ha ih =>
    by_cases hIne : I.Nonempty
    · have heq : (fun ω ↦ (insert a I).sup' hI fun i ↦ g i ω) =
          (g a) ⊔ (fun ω ↦ I.sup' hIne fun i ↦ g i ω) := by
        ext ω
        exact Finset.sup'_insert hIne (f := fun i ↦ g i ω)
      rw [heq]
      exact (hg a (Finset.mem_insert_self a I)).sup
        (ih hIne fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    · have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIne
      have heq : (fun ω ↦ (insert a I).sup' hI fun i ↦ g i ω) = g a := by
        ext ω
        simp [hI0]
      rw [heq]
      exact hg a (Finset.mem_insert_self a I)

lemma aemeasurable_lipschitzCeiling_snowflaked {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {I : Finset ℕ} (hI : I.Nonempty)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs_meas : ∀ i ∈ I, AEMeasurable (s i) P)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ i ∈ I, AEMeasurable (e i) P)
    (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) (hf_meas : Measurable f_ext)
    (L : ℝ) (y : PiLp p (fun _ : Fin d ↦ ℝ)) :
    AEMeasurable (fun ω ↦ lipschitzCeiling I hI
      (fun i ↦ (toSnowflaking (s i ω) : Metric.Snowflaking _ α hα₀ hα₁))
      (fun i ↦ f_ext (s i ω) + e i ω) L
      (toSnowflaking y : Metric.Snowflaking _ α hα₀ hα₁)) P := by
  simp only [lipschitzCeiling_def]
  refine aemeasurable_finset_inf' I hI _ fun i hi ↦ ?_
  have h1 : AEMeasurable (fun ω ↦ f_ext (s i ω) + e i ω) P :=
    (hf_meas.comp_aemeasurable (hs_meas i hi)).add (he_meas i hi)
  have h2 : AEMeasurable (fun ω ↦ L * dist (toSnowflaking y :
      Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s i ω))) P := by
    have hcont : Continuous (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦
        L * dist (toSnowflaking y : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking x)) :=
      continuous_const.mul (continuous_const.dist continuous_toSnowflaking)
    exact hcont.measurable.comp_aemeasurable (hs_meas i hi)
  exact h1.add h2

lemma aemeasurable_lipschitzFloor_snowflaked {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {I : Finset ℕ} (hI : I.Nonempty)
    {s : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)} (hs_meas : ∀ i ∈ I, AEMeasurable (s i) P)
    {e : ℕ → Ω → ℝ} (he_meas : ∀ i ∈ I, AEMeasurable (e i) P)
    (f_ext : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ) (hf_meas : Measurable f_ext)
    (L : ℝ) (y : PiLp p (fun _ : Fin d ↦ ℝ)) :
    AEMeasurable (fun ω ↦ lipschitzFloor I hI
      (fun i ↦ (toSnowflaking (s i ω) : Metric.Snowflaking _ α hα₀ hα₁))
      (fun i ↦ f_ext (s i ω) + e i ω) L
      (toSnowflaking y : Metric.Snowflaking _ α hα₀ hα₁)) P := by
  simp only [lipschitzFloor_def]
  refine aemeasurable_finset_sup' I hI _ fun i hi ↦ ?_
  have h1 : AEMeasurable (fun ω ↦ f_ext (s i ω) + e i ω) P :=
    (hf_meas.comp_aemeasurable (hs_meas i hi)).add (he_meas i hi)
  have h2 : AEMeasurable (fun ω ↦ L * dist (toSnowflaking y :
      Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking (s i ω))) P := by
    have hcont : Continuous (fun x : PiLp p (fun _ : Fin d ↦ ℝ) ↦
        L * dist (toSnowflaking y : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking x)) :=
      continuous_const.mul (continuous_const.dist continuous_toSnowflaking)
    exact hcont.measurable.comp_aemeasurable (hs_meas i hi)
  exact h1.sub h2

lemma prob_badHit_le {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {s : ℕ → Ω → β} (hindep : iIndepFun s P)
    (hidist : ∀ k₁ k₂, IdentDistrib (s k₁) (s k₂) P P)
    {U : Set β} (hU : MeasurableSet U) [DecidablePred (· ∈ U)]
    {p_hit : ℝ} (hp_le : p_hit ≤ P.real {ω | s 0 ω ∈ U})
    (n K : ℕ) (hK : (K : ℝ) ≤ p_hit * (n : ℝ) / 2) :
    P.real {ω | ((Finset.range n).filter fun i ↦ s i ω ∈ U).card < K} ≤
      Real.exp (-(p_hit * (n : ℝ)) / 8) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · have h0 : {ω | ((Finset.range n).filter fun i ↦ s i ω ∈ U).card < 0} = ∅ := by
      ext ω; simp
    rw [h0, measureReal_empty]
    exact (Real.exp_pos _).le
  · let ind : β → ℝ := U.indicator fun _ ↦ (1 : ℝ)
    have hind_meas : Measurable ind := measurable_const.indicator hU
    let X : ℕ → Ω → ℝ := fun i ω ↦ ind (s i ω)
    have hX_indep : iIndepFun X P := hindep.comp (fun _ ↦ ind) (fun _ ↦ hind_meas)
    have hX_meas : ∀ i ∈ Finset.range n, AEMeasurable (X i) P := fun i _ ↦
      hind_meas.comp_aemeasurable (hidist i 0).aemeasurable_fst
    have hX_01 : ∀ i ∈ Finset.range n, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro i _
      refine ae_of_all _ fun ω ↦ ?_
      dsimp [X, ind]
      by_cases hmem : s i ω ∈ U
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    have hX_int : ∀ i, p_hit ≤ P[X i] := fun i ↦ by
      obtain ⟨s', hs'_meas, hs'_ae⟩ := (hidist i 0).aemeasurable_fst
      have hpre_meas : MeasurableSet (s' ⁻¹' U) := hs'_meas hU
      have hX_ae : X i =ᵐ[P] (s' ⁻¹' U).indicator fun _ ↦ (1 : ℝ) := by
        filter_upwards [hs'_ae] with ω hω
        by_cases hm : s' ω ∈ U
        · have hm' : s i ω ∈ U := hω ▸ hm
          simp [X, ind, hm, hm']
        · have hm' : s i ω ∉ U := hω ▸ hm
          simp [X, ind, hm, hm']
      have heq_int : P[X i] = P.real (s' ⁻¹' U) := by
        rw [integral_congr_ae hX_ae, integral_indicator hpre_meas, setIntegral_const,
          smul_eq_mul, mul_one]
      have heq_prob : P.real (s' ⁻¹' U) = P.real {ω | s i ω ∈ U} := by
        unfold Measure.real
        congr 1
        refine measure_congr ?_
        filter_upwards [hs'_ae] with ω hω
        simp [hω]
      have hid_prob : P.real {ω | s i ω ∈ U} = P.real {ω | s 0 ω ∈ U} := by
        unfold Measure.real
        congr 1
        exact (hidist i 0).measure_mem_eq hU
      rw [heq_int, heq_prob, hid_prob]
      exact hp_le
    let m : ℝ := ∑ i ∈ Finset.range n, P[X i]
    have hm_ge : p_hit * (n : ℝ) ≤ m := by
      calc
        p_hit * (n : ℝ) = ∑ _i ∈ Finset.range n, p_hit := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ i ∈ Finset.range n, P[X i] := Finset.sum_le_sum fun i _ ↦ hX_int i
    have hsub : {ω | ((Finset.range n).filter fun i ↦ s i ω ∈ U).card < K} ⊆
        {ω | ∑ i ∈ Finset.range n, X i ω ≤ (1 - 1 / 2 : ℝ) * m} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hsum_eq : (∑ i ∈ Finset.range n, X i ω) =
          (((Finset.range n).filter fun i ↦ s i ω ∈ U).card : ℝ) := by
        have hstep : ∀ i : ℕ, X i ω = if s i ω ∈ U then (1 : ℝ) else 0 := fun i ↦ by
          dsimp [X, ind]
          rw [Set.indicator_apply]
        simp_rw [hstep, Finset.sum_boole]
      rw [hsum_eq]
      have hle_K : (((Finset.range n).filter fun i ↦ s i ω ∈ U).card : ℝ) ≤ K := by
        exact_mod_cast hω.le
      have hhalf : p_hit * (n : ℝ) / 2 ≤ (1 - 1 / 2 : ℝ) * m := by linarith
      exact hle_K.trans (hK.trans hhalf)
    have hchernoff := hX_indep.measureReal_sum_le_one_sub_mul_le_exp (s := Finset.range n)
      (δ := 1 / 2) hX_meas hX_01 (by norm_num)
    refine (measureReal_mono hsub (measure_ne_top P _)).trans (hchernoff.trans ?_)
    refine Real.exp_le_exp.mpr ?_
    nlinarith

private def pickK : ℕ → Finset ℕ → Finset ℕ
  | 0, _ => ∅
  | K + 1, S =>
    if h : S.Nonempty then
      let m := S.min' h
      insert m (pickK K (S.erase m))
    else ∅

private lemma pickK_subset : ∀ (K : ℕ) (S : Finset ℕ), pickK K S ⊆ S
  | 0, _ => Finset.empty_subset _
  | K + 1, S => by
    dsimp [pickK]
    split_ifs with h
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.min'_mem S h
      · exact Finset.erase_subset _ _ (pickK_subset K _ hx)
    · exact Finset.empty_subset _

private lemma pickK_card : ∀ (K : ℕ) (S : Finset ℕ), K ≤ S.card → (pickK K S).card = K
  | 0, _, _ => rfl
  | K + 1, S, hKS => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hpick : pickK (K + 1) S =
        insert (S.min' hne) (pickK K (S.erase (S.min' hne))) := by
      dsimp [pickK]
      split_ifs
      rfl
    rw [hpick]
    set m := S.min' hne
    have hnot : m ∉ pickK K (S.erase m) := fun hm ↦
      (Finset.notMem_erase m S) (pickK_subset K (S.erase m) hm)
    have hcard_er : K ≤ (S.erase m).card := by
      rw [Finset.card_erase_of_mem (Finset.min'_mem S hne)]
      omega
    rw [Finset.card_insert_of_notMem hnot, pickK_card K (S.erase m) hcard_er]

private lemma measureReal_biUnion_pairwise_disjoint_le_one {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (F : Finset α) (A : α → Set Ω)
    (hA_meas : ∀ a ∈ F, NullMeasurableSet (A a) P)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (A a) (A b)) :
    ∑ a ∈ F, P.real (A a) ≤ 1 := by
  classical
  have hsum : ∑ a ∈ F, P.real (A a) = P.real (⋃ a ∈ F, A a) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert, ih]
      · have hU_null : NullMeasurableSet (⋃ b ∈ F, A b) P :=
          NullMeasurableSet.biUnion (Finset.countable_toSet F) fun b hb ↦
            hA_meas b (Finset.mem_insert_of_mem hb)
        have hdisj_U : Disjoint (A a) (⋃ b ∈ F, A b) := by
          rw [Set.disjoint_iUnion₂_right]
          intro b hb
          exact hdisj a (Finset.mem_insert_self a F) b (Finset.mem_insert_of_mem hb)
            (fun heq ↦ ha (heq ▸ hb))
        rw [measureReal_union₀ hU_null hdisj_U.aedisjoint (measure_ne_top P _) (measure_ne_top P _)]
      · exact fun b hb ↦ hA_meas b (Finset.mem_insert_of_mem hb)
      · exact fun b hb c hc hbc ↦
          hdisj b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
  rw [hsum]
  exact measureReal_le_one

lemma prob_goodHit_badNoise_le {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} {s : ℕ → Ω → β} {e : ℕ → Ω → ℝ}
    (hindep_se : IndepFun (fun ω i ↦ s i ω) (fun ω i ↦ e i ω) P)
    (hindep_e : iIndepFun e P)
    (hidist_e : ∀ k₁ k₂, IdentDistrib (e k₁) (e k₂) P P)
    (hs_meas : ∀ i, AEMeasurable (s i) P)
    {U : Set β} (hU : MeasurableSet U) [DecidablePred (· ∈ U)]
    {T : Set ℝ} (hT : MeasurableSet T)
    {q : ℝ} (hq : q ≤ P.real {ω | e 0 ω ∈ T})
    (n K : ℕ) :
    P.real {ω | K ≤ ((Finset.range n).filter fun i ↦ s i ω ∈ U).card ∧
        ∀ i ∈ (Finset.range n).filter fun i ↦ s i ω ∈ U, e i ω ∉ T} ≤
      (1 - q) ^ K := by
  classical
  have : IsProbabilityMeasure P := hindep_e.isProbabilityMeasure
  let hit : Ω → Finset ℕ := fun ω ↦ (Finset.range n).filter fun i ↦ s i ω ∈ U
  let hitV : (ℕ → β) → Finset ℕ := fun v ↦ (Finset.range n).filter fun i ↦ v i ∈ U
  let cellV : Finset ℕ → Set (ℕ → β) := fun S ↦
    (⋂ i ∈ S, (fun v : ℕ → β ↦ v i) ⁻¹' U) ∩
      (⋂ i ∈ (Finset.range n \ S), (fun v : ℕ → β ↦ v i) ⁻¹' Uᶜ)
  have hcellV_meas : ∀ S : Finset ℕ, MeasurableSet (cellV S) := fun S ↦
    (MeasurableSet.biInter S.countable_toSet fun i _ ↦ (measurable_pi_apply i) hU).inter
      (MeasurableSet.biInter (Finset.range n \ S).countable_toSet fun i _ ↦
        (measurable_pi_apply i) hU.compl)
  have hcellV_eq : ∀ S : Finset ℕ, S ⊆ Finset.range n → {v : ℕ → β | hitV v = S} = cellV S := by
    intro S hSn
    ext v
    simp only [Set.mem_ofPred_eq, cellV, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_compl_iff, Finset.mem_sdiff, hitV]
    constructor
    · intro heq
      refine ⟨fun i hi ↦ ?_, fun i ⟨hin, hiS⟩ ↦ ?_⟩
      · have hiv : i ∈ (Finset.range n).filter fun j ↦ v j ∈ U := heq.symm ▸ hi
        exact (Finset.mem_filter.mp hiv).2
      · intro hvu
        have hiv : i ∈ (Finset.range n).filter fun j ↦ v j ∈ U :=
          Finset.mem_filter.mpr ⟨hin, hvu⟩
        exact hiS (heq ▸ hiv)
    · rintro ⟨h1, h2⟩
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hin, hvu⟩
        by_contra hiS
        exact h2 i ⟨hin, hiS⟩ hvu
      · intro hiS
        exact ⟨hSn hiS, h1 i hiS⟩
  let P_K : Finset (Finset ℕ) := (Finset.range n).powersetCard K
  let matchFinset : Finset ℕ → Finset (Finset ℕ) := fun J ↦
    (Finset.range n).powerset.filter fun S ↦ K ≤ S.card ∧ pickK K S = J
  let U_K : Finset ℕ → Set (ℕ → β) := fun J ↦ ⋃ S ∈ matchFinset J, cellV S
  have hU_K_meas : ∀ J : Finset ℕ, MeasurableSet (U_K J) := fun J ↦
    MeasurableSet.biUnion (matchFinset J).countable_toSet fun S _ ↦ hcellV_meas S
  let A : Finset ℕ → Set Ω := fun J ↦ (fun ω i ↦ s i ω) ⁻¹' U_K J
  let B : Finset ℕ → Set Ω := fun J ↦ {ω | ∀ i ∈ J, e i ω ∉ T}
  have hA_eq : ∀ J : Finset ℕ, A J = {ω | K ≤ (hit ω).card ∧ pickK K (hit ω) = J} := fun J ↦ by
    ext ω
    simp only [A, Set.mem_preimage, U_K, matchFinset, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_powerset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, ⟨hSn, hKS, rfl⟩, hv⟩
      have hhit : hit ω = S := by
        change hitV (fun i ↦ s i ω) = S
        rw [← hcellV_eq S hSn] at hv
        exact hv
      exact ⟨hhit ▸ hKS, hhit ▸ rfl⟩
    · rintro ⟨hK, rfl⟩
      refine ⟨hit ω, ⟨Finset.filter_subset _ _, hK, rfl⟩, ?_⟩
      rw [← hcellV_eq (hit ω) (Finset.filter_subset _ _)]
      rfl
  have hsub : {ω | K ≤ (hit ω).card ∧ ∀ i ∈ hit ω, e i ω ∉ T} ⊆ ⋃ J ∈ P_K, A J ∩ B J := by
    intro ω ⟨hK, hnoT⟩
    refine Set.mem_iUnion₂.mpr ⟨pickK K (hit ω), ?_, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, pickK_card K (hit ω) hK⟩
      exact (pickK_subset K (hit ω)).trans (Finset.filter_subset _ _)
    · rw [hA_eq]
      exact ⟨hK, rfl⟩
    · intro i hi
      exact hnoT i (pickK_subset K (hit ω) hi)
  have hA_null : ∀ J ∈ P_K, NullMeasurableSet (A J) P := fun J _ ↦
    (aemeasurable_pi_iff.mpr hs_meas).nullMeasurable (hU_K_meas J)
  have hA_disj : ∀ J₁ ∈ P_K, ∀ J₂ ∈ P_K, J₁ ≠ J₂ → Disjoint (A J₁) (A J₂) := by
    intro J₁ _ J₂ _ hne
    rw [hA_eq J₁, hA_eq J₂, Set.disjoint_left]
    rintro ω ⟨_, rfl⟩ ⟨_, h2⟩
    exact hne h2
  have hA_sum_le : ∑ J ∈ P_K, P.real (A J) ≤ 1 :=
    measureReal_biUnion_pairwise_disjoint_le_one P_K A hA_null hA_disj
  have hB_prob : ∀ J ∈ P_K, P.real (B J) ≤ (1 - q) ^ K := by
    intro J hJP
    have hJK : J.card = K := (Finset.mem_powersetCard.mp hJP).2
    have hBeq : B J = ⋂ i ∈ J, e i ⁻¹' Tᶜ := by
      ext ω
      simp [B]
    have hm_comap : ∀ i ∈ J, MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (e i)]
        (e i ⁻¹' Tᶜ) := fun i _ ↦ ⟨Tᶜ, hT.compl, rfl⟩
    have hmeas_prod := hindep_e.meas_biInter (S := J) (s := fun i ↦ e i ⁻¹' Tᶜ) hm_comap
    have hident : ∀ i, P (e i ⁻¹' Tᶜ) = P (e 0 ⁻¹' Tᶜ) := fun i ↦
      (hidist_e i 0).measure_mem_eq hT.compl
    have hP_compl : P.real (e 0 ⁻¹' Tᶜ) = 1 - P.real {ω | e 0 ω ∈ T} := by
      have hdisj_c : Disjoint (e 0 ⁻¹' Tᶜ) {ω | e 0 ω ∈ T} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2
      have hunion_c : (e 0 ⁻¹' Tᶜ) ∪ {ω | e 0 ω ∈ T} = Set.univ := by
        ext ω
        simp [or_comm, em]
      have hm_null : NullMeasurableSet {ω | e 0 ω ∈ T} P :=
        (hidist_e 0 0).aemeasurable_fst.nullMeasurable hT
      have hsum_c : P.real (e 0 ⁻¹' Tᶜ) + P.real {ω | e 0 ω ∈ T} = 1 := by
        rw [← measureReal_union₀ hm_null hdisj_c.aedisjoint
          (measure_ne_top P _) (measure_ne_top P _), hunion_c, probReal_univ]
      linarith
    have hreal_eq : P.real (B J) = (1 - P.real {ω | e 0 ω ∈ T}) ^ K := by
      rw [Measure.real, hBeq, hmeas_prod, ENNReal.toReal_prod]
      simp_rw [hident]
      rw [Finset.prod_const, hJK]
      simpa [Measure.real] using congrArg (· ^ K) hP_compl
    rw [hreal_eq]
    have h1 : 0 ≤ 1 - P.real {ω | e 0 ω ∈ T} := sub_nonneg.mpr measureReal_le_one
    exact pow_le_pow_left₀ h1 (by linarith) K
  have hAB_prob : ∀ J ∈ P_K, P.real (A J ∩ B J) = P.real (A J) * P.real (B J) := by
    intro J _
    have hmA : MeasurableSet[(MeasurableSpace.pi).comap (fun ω i ↦ s i ω)] (A J) :=
      ⟨U_K J, hU_K_meas J, rfl⟩
    let V_J : Set (ℕ → ℝ) := ⋂ i ∈ J, (fun w : ℕ → ℝ ↦ w i) ⁻¹' Tᶜ
    have hV_J_meas : MeasurableSet V_J :=
      MeasurableSet.biInter J.countable_toSet fun i _ ↦ (measurable_pi_apply i) hT.compl
    have hB_eq : B J = (fun ω i ↦ e i ω) ⁻¹' V_J := by
      ext ω
      simp [B, V_J]
    have hmB : MeasurableSet[(MeasurableSpace.pi).comap (fun ω i ↦ e i ω)] (B J) :=
      ⟨V_J, hV_J_meas, hB_eq.symm⟩
    rw [Measure.real, hindep_se.meas_inter hmA hmB, ENNReal.toReal_mul]
    rfl
  calc
    P.real {ω | K ≤ (hit ω).card ∧ ∀ i ∈ hit ω, e i ω ∉ T}
        ≤ P.real (⋃ J ∈ P_K, A J ∩ B J) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ J ∈ P_K, P.real (A J ∩ B J) := measureReal_biUnion_finset_le P_K fun J ↦ A J ∩ B J
    _ = ∑ J ∈ P_K, P.real (A J) * P.real (B J) :=
          Finset.sum_congr rfl fun J hJ ↦ hAB_prob J hJ
    _ ≤ ∑ J ∈ P_K, P.real (A J) * (1 - q) ^ K := by
          refine Finset.sum_le_sum fun J hJ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hB_prob J hJ) measureReal_nonneg
    _ = (∑ J ∈ P_K, P.real (A J)) * (1 - q) ^ K := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (1 - q) ^ K := by
          have hpow_nn : 0 ≤ (1 - q) ^ K := by
            have hq1 : q ≤ 1 := hq.trans measureReal_le_one
            exact pow_nonneg (sub_nonneg.mpr hq1) K
          exact mul_le_mul_of_nonneg_right hA_sum_le hpow_nn
    _ = (1 - q) ^ K := one_mul _

end ConcentrationAndMeasurability

end Papers.arxiv_2310_07039
