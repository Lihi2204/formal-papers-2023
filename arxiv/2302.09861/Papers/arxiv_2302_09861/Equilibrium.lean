module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Sun, Jin Xu, Junjie Zhou, "Effort
   Discrimination and Curvature of Contest Technology in Conflict Networks", arXiv:2302.09861
   (v2), https://arxiv.org/abs/2302.09861. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09861.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence and Uniqueness of Discriminatory-Effort Equilibria and Prize Realization

This module proves existence, uniqueness, and first-order characterization of pure Nash equilibria
under discriminatory effort (DE) for weak semi-symmetric conflict networks in Lean with standard
axioms, together with the inverse prize-realization construction for interior semi-symmetric
profiles.

## Main declarations

- **Discriminatory-effort equilibrium**: `existsUnique_deEqm_system`, `deEqmTotalEffort`,
  `deEqmEffort`, `deEqmMarginalCost`, `deEqmProfile`, `deEqmTotalEffort_pos`, `deEqmEffort_pos`,
  `deEqmTotalEffort_eq`, `deTotalEffort_deEqmProfile`, `isSemiSymmetricProfile_deEqmProfile`,
  `deEqmEffort_foc`, `deEqmEffort_invSemiElast_foc`, `deEqmMarginalCost_pos`, `deEqmPayoff_eq`,
  `isDENashEquilibrium_deEqmProfile`, `eq_deEqmProfile_of_isDENashEquilibrium`,
  `isDENashEquilibrium_iff_eq_deEqmProfile`, `existsUnique_isDENashEquilibrium`,
  `deEqmEffort_unique`.
- **Prize realization for interior semi-symmetric profiles**: `realizePrizes`,
  `realizePrizes_pos`, `isWeakSemiSymmetricNetwork_with_realizePrizes`,
  `isSemiSymmetricNetwork_with_realizePrizes`, `deEqmEffort_with_realizePrizes`,
  `isDENashEquilibrium_with_realizePrizes`, `isDENashEquilibrium_with_realizePrizes_iff`.

## Source correspondence

Anchored to `2023_0219_DeUe.tex` (`arXiv:2302.09861v2`):

- `\label{prop:de-eqm}`, `\label{eq:de-MC}`: `deEqmTotalEffort`,
  `deEqmEffort`, `deEqmMarginalCost`, `deEqmProfile`, `deEqmEffort_foc`, `deEqmPayoff_eq`,
  `isDENashEquilibrium_deEqmProfile`, `eq_deEqmProfile_of_isDENashEquilibrium`,
  `existsUnique_isDENashEquilibrium`.
- `\label{rmd:de-eqm}`: `realizePrizes`, `realizePrizes_pos`, `deEqmEffort_with_realizePrizes`,
  `isDENashEquilibrium_with_realizePrizes`, `isDENashEquilibrium_with_realizePrizes_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_09861

section AnalyticPreliminaries

/-- Global tangent upper bound for a weak contest production function $f$: for every $x_0 > 0$
and $z \ge 0$, concavity gives $f(z) - f(x_0) \le f'(x_0) (z - x_0)$. -/
private lemma sub_le_deriv_mul_sub_of_isWeakContestProdFn {f : ℝ → ℝ}
    [hf : IsWeakContestProdFn f] {x₀ z : ℝ} (hx₀ : 0 < x₀) (hz : 0 ≤ z) :
    f z - f x₀ ≤ deriv f x₀ * (z - x₀) := by
  have hconc := concaveOn_Ici_of_isWeakContestProdFn (f := f)
  rcases lt_trichotomy z x₀ with hlt | rfl | hgt
  · have h := hconc.deriv_le_slope (Set.mem_Ici.mpr hz) (Set.mem_Ici.mpr hx₀.le) hlt
      (hf.differentiableAt_pos hx₀)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h; linarith
  · simp only [sub_self, mul_zero, le_refl]
  · have h := hconc.slope_le_deriv (Set.mem_Ici.mpr hx₀.le) (Set.mem_Ici.mpr hz) hgt
      (hf.differentiableAt_pos hx₀)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h; linarith

private lemma deriv_mul_sub_le_sub_of_isCostFn {C : ℝ → ℝ} [hC : IsCostFn C]
    {x₀ y : ℝ} (hx₀ : 0 < x₀) (hy : 0 ≤ y) :
    deriv C x₀ * (y - x₀) ≤ C y - C x₀ := by
  have hdiff : DifferentiableAt ℝ C x₀ :=
    (differentiableOn_cost x₀ hx₀.le).differentiableAt (Ici_mem_nhds hx₀)
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · have h := hC.convexOn.slope_le_deriv (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr hx₀.le) hlt hdiff
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at h; linarith
  · simp only [sub_self, mul_zero, le_refl]
  · have h := hC.convexOn.deriv_le_slope (Set.mem_Ici.mpr hx₀.le) (Set.mem_Ici.mpr hy) hgt hdiff
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at h; linarith

private lemma logit_ratio_sub_le {u uStar : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hu : 0 ≤ u) (huStar : 0 < uStar) :
    u / (u + ((k : ℝ) - 1) * uStar) - uStar / (uStar + ((k : ℝ) - 1) * uStar) ≤
      (((k : ℝ) - 1) / ((k : ℝ) ^ 2 * uStar)) * (u - uStar) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hden1 : 0 < u + ((k : ℝ) - 1) * uStar := by positivity
  have hden2 : 0 < uStar + ((k : ℝ) - 1) * uStar := by positivity
  have hdiff : u / (u + ((k : ℝ) - 1) * uStar) - uStar / (uStar + ((k : ℝ) - 1) * uStar) -
      (((k : ℝ) - 1) / ((k : ℝ) ^ 2 * uStar)) * (u - uStar) =
      -(((k : ℝ) - 1) * (u - uStar) ^ 2 /
        ((u + ((k : ℝ) - 1) * uStar) * ((k : ℝ) ^ 2 * uStar))) := by
    field_simp; ring
  have hnonpos : -(((k : ℝ) - 1) * (u - uStar) ^ 2 /
      ((u + ((k : ℝ) - 1) * uStar) * ((k : ℝ) ^ 2 * uStar))) ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity))
  linarith

private lemma sum_battle_variational_eq {ι : Type*} (s : Finset ι) {y : ι → ℝ} {yStar : ℝ}
    (hk : s.card ≥ 2) (hS_pos : 0 < ∑ i ∈ s, y i) (hyStar_pos : 0 < yStar) :
    let S := ∑ i ∈ s, y i; let SStar := (s.card : ℝ) * yStar
    ∑ i ∈ s, (((S - y i) / S ^ 2) * (yStar - y i) +
        ((SStar - yStar) / SStar ^ 2) * (y i - yStar)) =
      ((S - SStar) ^ 2 / (S * SStar)) * (1 - 1 / (s.card : ℝ)) +
        ∑ i ∈ s, (y i / S - 1 / (s.card : ℝ)) ^ 2 := by
  intro S SStar
  have hk2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hk
  have hk_ne : (s.card : ℝ) ≠ 0 := by linarith
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hSStar_ne : SStar ≠ 0 := (mul_pos (by linarith) hyStar_pos).ne'
  have hL1 : ∑ i ∈ s, ((S - y i) / S ^ 2) * (yStar - y i) =
      ((s.card : ℝ) * S * yStar - S ^ 2 - S * yStar + ∑ i ∈ s, y i ^ 2) / S ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ show ((S - y i) / S ^ 2) * (yStar - y i) =
        (S * yStar - S * y i - yStar * y i + y i ^ 2) / S ^ 2 by ring, ← Finset.sum_div]
    congr 1
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      show ∑ i ∈ s, y i = S from rfl, Finset.sum_const, nsmul_eq_mul]
    ring
  have hL2 : ∑ i ∈ s, ((SStar - yStar) / SStar ^ 2) * (y i - yStar) =
      ((SStar - yStar) / SStar ^ 2) * (S - SStar) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, show ∑ i ∈ s, y i = S from rfl,
      Finset.sum_const, nsmul_eq_mul]
  have hR2 : ∑ i ∈ s, (y i / S - 1 / (s.card : ℝ)) ^ 2 =
      (∑ i ∈ s, y i ^ 2) / S ^ 2 - 1 / (s.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ show (y i / S - 1 / (s.card : ℝ)) ^ 2 =
        y i ^ 2 / S ^ 2 - (2 / (S * (s.card : ℝ))) * y i + 1 / (s.card : ℝ) ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      show ∑ i ∈ s, y i = S from rfl, Finset.sum_const, nsmul_eq_mul]
    field_simp; ring
  rw [Finset.sum_add_distrib, hL1, hL2, hR2]; dsimp only [SStar] at *; field_simp; ring

/-- Existence and uniqueness of solutions on $(0, \infty)$ for a strictly decreasing, continuous
function $\psi$ blowing up at $0^+$ and vanishing at $+\infty$. -/
private lemma existsUnique_eq_of_strictAnti {ψ : ℝ → ℝ} (hanti : StrictAntiOn ψ (Set.Ioi 0))
    (hcont : ContinuousOn ψ (Set.Ioi 0))
    (htend0 : Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htendTop : Filter.Tendsto ψ Filter.atTop (nhds 0)) {y : ℝ} (hy : 0 < y) :
    ∃! x : ℝ, 0 < x ∧ ψ x = y := by
  obtain ⟨a, hya, ha_pos⟩ :=
    ((htend0.eventually (Filter.eventually_gt_atTop y)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hab, hby⟩ :=
    ((Filter.eventually_gt_atTop a).and (htendTop.eventually (Iio_mem_nhds hy))).exists
  obtain ⟨x, hx_mem, hxy⟩ := intermediate_value_Icc' hab.le
    (hcont.mono fun _ hz ↦ lt_of_lt_of_le ha_pos hz.1) ⟨hby.le, hya.le⟩
  exact ⟨x, ⟨lt_of_lt_of_le ha_pos hx_mem.1, hxy⟩, fun z ⟨hz_pos, hzy⟩ ↦
    hanti.injOn hz_pos (lt_of_lt_of_le ha_pos hx_mem.1) (hzy.trans hxy.symm)⟩

/-- Inverse of a strictly decreasing, continuous, positive function $\psi$ on $(0, \infty)$ blowing
up at $0^+$ and vanishing at $+\infty$, extended by $0$ on $(-\infty, 0]$. -/
private noncomputable def strictAntiInv (ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  let _ := Classical.propDecidable (∃ x : ℝ, 0 < x ∧ ψ x = y)
  if h : ∃ x : ℝ, 0 < x ∧ ψ x = y then Classical.choose h else 0

private lemma strictAntiInv_spec {ψ : ℝ → ℝ} (hanti : StrictAntiOn ψ (Set.Ioi 0))
    (hcont : ContinuousOn ψ (Set.Ioi 0))
    (htend0 : Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htendTop : Filter.Tendsto ψ Filter.atTop (nhds 0)) {y : ℝ} (hy : 0 < y) :
    0 < strictAntiInv ψ y ∧ ψ (strictAntiInv ψ y) = y := by
  classical
  obtain ⟨x, hx, _⟩ := existsUnique_eq_of_strictAnti hanti hcont htend0 htendTop hy
  rw [strictAntiInv]; split_ifs with h
  · exact Classical.choose_spec h
  · exact False.elim (h ⟨x, hx⟩)

private lemma strictAntiInv_eq_of_eq {ψ : ℝ → ℝ} (hanti : StrictAntiOn ψ (Set.Ioi 0))
    (hcont : ContinuousOn ψ (Set.Ioi 0)) (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < ψ x)
    (htend0 : Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htendTop : Filter.Tendsto ψ Filter.atTop (nhds 0))
    {x y : ℝ} (hx : 0 < x) (hxy : ψ x = y) :
    strictAntiInv ψ y = x := by
  have hsp := strictAntiInv_spec hanti hcont htend0 htendTop (hxy ▸ hpos hx)
  exact hanti.injOn hsp.1 hx (hsp.2.trans hxy.symm)

private lemma strictAntiOn_strictAntiInv {ψ : ℝ → ℝ} (hanti : StrictAntiOn ψ (Set.Ioi 0))
    (hcont : ContinuousOn ψ (Set.Ioi 0))
    (htend0 : Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htendTop : Filter.Tendsto ψ Filter.atTop (nhds 0)) :
    StrictAntiOn (strictAntiInv ψ) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have h1 := strictAntiInv_spec hanti hcont htend0 htendTop hy₁
  have h2 := strictAntiInv_spec hanti hcont htend0 htendTop hy₂
  by_contra hnot
  rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hlt_x
  · rw [heq, h2.2] at h1; linarith
  · have := hanti h1.1 h2.1 hlt_x; linarith

private lemma continuousOn_strictAntiInv {ψ : ℝ → ℝ} (hanti : StrictAntiOn ψ (Set.Ioi 0))
    (hcont : ContinuousOn ψ (Set.Ioi 0)) (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < ψ x)
    (htend0 : Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htendTop : Filter.Tendsto ψ Filter.atTop (nhds 0)) :
    ContinuousOn (strictAntiInv ψ) (Set.Ioi 0) := fun y₀ hy₀ ↦ by
  rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hy₀), Metric.continuousAt_iff]
  intro ε hε
  set x₀ := strictAntiInv ψ y₀
  have hsp₀ := strictAntiInv_spec hanti hcont htend0 htendTop hy₀
  set ε' := min (ε / 2) (x₀ / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos hsp₀.1)
  have hx_lo : 0 < x₀ - ε' := by have : ε' ≤ x₀ / 2 := min_le_right _ _; linarith
  have hx_hi : 0 < x₀ + ε' := by linarith
  set δ := min (y₀ - ψ (x₀ + ε')) (ψ (x₀ - ε') - y₀)
  refine ⟨δ, lt_min (sub_pos.mpr <| by rw [← hsp₀.2]; exact hanti hsp₀.1 hx_hi (by linarith))
    (sub_pos.mpr <| by rw [← hsp₀.2]; exact hanti hx_lo hsp₀.1 (by linarith)), fun {y} hy_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hy_dist
  have h_low : ψ (x₀ + ε') < y := by have : δ ≤ y₀ - ψ (x₀ + ε') := min_le_left _ _; linarith
  have h_high : y < ψ (x₀ - ε') := by have : δ ≤ ψ (x₀ - ε') - y₀ := min_le_right _ _; linarith
  have hsp := strictAntiInv_spec hanti hcont htend0 htendTop ((hpos hx_hi).trans h_low)
  have hx_lt : strictAntiInv ψ y < x₀ + ε' := by_contra fun hnot ↦
    (le_of_not_gt hnot).lt_or_eq.elim (fun hgt ↦ by have := hanti hx_hi hsp.1 hgt; linarith)
      (fun heq ↦ by rw [heq, hsp.2] at h_low; exact lt_irrefl _ h_low)
  have hx_gt : x₀ - ε' < strictAntiInv ψ y := by_contra fun hnot ↦
    (le_of_not_gt hnot).lt_or_eq.elim (fun hgt ↦ by have := hanti hsp.1 hx_lo hgt; linarith)
      (fun heq ↦ by rw [← heq, hsp.2] at h_high; exact lt_irrefl _ h_high)
  rw [Real.dist_eq, abs_lt]; have : ε' ≤ ε / 2 := min_le_left _ _; exact ⟨by linarith, by linarith⟩

/-- Any positive, continuous, antitone function on $(0, \infty)$ admits a unique fixed point on
$(0, \infty)$. -/
private lemma existsUnique_fixedPoint_antitone {G : ℝ → ℝ}
    (hanti : AntitoneOn G (Set.Ioi 0)) (hcont : ContinuousOn G (Set.Ioi 0))
    (hpos : ∀ ⦃μ : ℝ⦄, 0 < μ → 0 < G μ) : ∃! μ : ℝ, 0 < μ ∧ G μ = μ := by
  have hG1 : 0 < G 1 := hpos zero_lt_one
  let a : ℝ := min 1 (G 1) / 2; let b : ℝ := max 1 (G 1) + 1
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_lt1 : a < 1 := by have : min 1 (G 1) ≤ 1 := min_le_left _ _; dsimp only [a]; linarith
  have hb_ge1 : 1 ≤ b := by have : 1 ≤ max 1 (G 1) := le_max_left _ _; dsimp only [b]; linarith
  have hGa := hanti ha_pos (Set.mem_Ioi.mpr zero_lt_one) ha_lt1.le
  have hGb := hanti (Set.mem_Ioi.mpr zero_lt_one) (by linarith : (0 : ℝ) < b) hb_ge1
  have ha_lt_Ga : a - G a < 0 := by
    have : a ≤ G 1 / 2 := by have : min 1 (G 1) ≤ G 1 := min_le_right _ _; dsimp only [a]; linarith
    linarith
  have hb_gt_Gb : 0 < b - G b := by
    have : G 1 ≤ max 1 (G 1) := le_max_right _ _; dsimp only [b]; linarith
  obtain ⟨μStar, hμStar_mem, hμStar_eq⟩ := intermediate_value_Icc (by linarith : a ≤ b)
    (continuousOn_id.sub (hcont.mono fun μ hμ ↦ lt_of_lt_of_le ha_pos hμ.1))
    ⟨ha_lt_Ga.le, hb_gt_Gb.le⟩
  have hμStar_fp : μStar - G μStar = 0 := hμStar_eq
  refine ⟨μStar, ⟨lt_of_lt_of_le ha_pos hμStar_mem.1, by linarith⟩, fun μ ⟨hμ_pos, hμ_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy μ μStar with hlt | rfl | hgt
  · have := hanti hμ_pos (lt_of_lt_of_le ha_pos hμStar_mem.1) hlt.le; linarith
  · rfl
  · have := hanti (lt_of_lt_of_le ha_pos hμStar_mem.1) hμ_pos hgt.le; linarith

private lemma scaled_inv_invSemiElast_props {f : ℝ → ℝ} [hf : IsWeakContestProdFn f]
    {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (fun x ↦ c / invSemiElast f x) (Set.Ioi 0) ∧
    ContinuousOn (fun x ↦ c / invSemiElast f x) (Set.Ioi 0) ∧
    (∀ ⦃x : ℝ⦄, 0 < x → 0 < c / invSemiElast f x) ∧
    Filter.Tendsto (fun x ↦ c / invSemiElast f x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
    Filter.Tendsto (fun x ↦ c / invSemiElast f x) Filter.atTop (nhds 0) := by
  refine ⟨fun x hx y hy hxy ↦ div_lt_div_of_pos_left hc (invSemiElast_pos hx)
      (strictMonoOn_invSemiElast hx hy hxy),
    continuousOn_const.div continuousOn_invSemiElast fun x hx ↦ (invSemiElast_pos hx).ne',
    fun x hx ↦ div_pos hc (invSemiElast_pos hx), ?_, ?_⟩
  · have h_nhds : Filter.Tendsto (invSemiElast f)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_invSemiElast_nhdsWithin_zero, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx using invSemiElast_pos hx
    simpa only [Function.comp_apply, div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp h_nhds).const_mul_atTop hc
  · simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_invSemiElast_atTop).const_mul c

private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {l : Filter ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | cons i s his ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma sum_continuousOn_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | cons i s his ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma monotoneOn_deriv_cost_Ioi {C : ℝ → ℝ} [hC : IsCostFn C] :
    MonotoneOn (deriv C) (Set.Ioi 0) := fun μ₁ hμ₁ μ₂ hμ₂ hle ↦ by
  rw [← derivWithin_cost_eq_deriv hμ₁, ← derivWithin_cost_eq_deriv hμ₂]
  exact monotoneOn_derivWithin_cost (Set.Ioi_subset_Ici_self hμ₁)
    (Set.Ioi_subset_Ici_self hμ₂) hle

private lemma continuousOn_deriv_cost_Ioi {C : ℝ → ℝ} [hC : IsCostFn C] :
    ContinuousOn (deriv C) (Set.Ioi 0) :=
  ((continuousOn_derivWithin_cost (C := C)).mono Set.Ioi_subset_Ici_self).congr
    fun _ hμ ↦ (derivWithin_cost_eq_deriv hμ).symm

private lemma strictAntiInv_comp_cost_props {C : ℝ → ℝ} [hC : IsCostFn C] {ψ : ℝ → ℝ}
    (hanti : StrictAntiOn ψ (Set.Ioi 0)) (hcont : ContinuousOn ψ (Set.Ioi 0))
    (hpos : ∀ ⦃x : ℝ⦄, 0 < x → 0 < ψ x)
    (htend0 : Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (htendTop : Filter.Tendsto ψ Filter.atTop (nhds 0)) {α : ℝ} (hα : 0 < α) :
    let g : ℝ → ℝ := fun μ ↦ strictAntiInv ψ (α * deriv C μ)
    (∀ ⦃μ : ℝ⦄, 0 < μ → 0 < g μ) ∧
    AntitoneOn g (Set.Ioi 0) ∧ ContinuousOn g (Set.Ioi 0) := by
  have hmaps : Set.MapsTo (fun μ ↦ α * deriv C μ) (Set.Ioi 0) (Set.Ioi 0) :=
    fun μ hμ ↦ mul_pos hα (deriv_cost_pos hμ)
  refine ⟨fun μ hμ ↦ (strictAntiInv_spec hanti hcont htend0 htendTop (hmaps hμ)).1,
    fun μ₁ hμ₁ μ₂ hμ₂ hle ↦ (strictAntiOn_strictAntiInv hanti hcont htend0 htendTop).antitoneOn
      (hmaps hμ₁) (hmaps hμ₂) (mul_le_mul_of_nonneg_left
        (monotoneOn_deriv_cost_Ioi hμ₁ hμ₂ hle) hα.le),
    (continuousOn_strictAntiInv hanti hcont hpos htend0 htendTop).comp
      (continuousOn_const.mul continuousOn_deriv_cost_Ioi) hmaps⟩

end AnalyticPreliminaries

section DiscriminatoryEffortEquilibrium

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- Existence and uniqueness of the positive fixed-point total effort $\mu^*$ and size-indexed
efforts satisfying the discriminatory-effort first-order system. -/
theorem existsUnique_deEqm_system (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] :
    ∃! μ : ℝ, 0 < μ ∧ ∃ x : ℕ → ℝ,
      (∀ k ∈ net.toConflictStructure.battleSizes,
        0 < x k ∧ invSemiElast (net.prodFn k) (x k) =
          net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / deriv net.cost μ) ∧
      (∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * x k) = μ := by
  have hsemi := hnet.semiRegular
  have hcost := hnet.cost_valid
  let cs := net.toConflictStructure
  let c : ℕ → ℝ := fun k ↦ net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2)
  let ψ : ℕ → ℝ → ℝ := fun k x ↦ c k / invSemiElast (net.prodFn k) x
  have hc_pos : ∀ k ∈ cs.battleSizes, 0 < c k := fun k hk ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk
    exact mul_pos (hnet.prize_pos k hk) (div_pos (by linarith) (sq_pos_of_pos (by linarith)))
  have hψ_props : ∀ k ∈ cs.battleSizes,
      StrictAntiOn (ψ k) (Set.Ioi 0) ∧ ContinuousOn (ψ k) (Set.Ioi 0) ∧
      (∀ ⦃x : ℝ⦄, 0 < x → 0 < ψ k x) ∧
      Filter.Tendsto (ψ k) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      Filter.Tendsto (ψ k) Filter.atTop (nhds 0) := fun k hk ↦
    have := hnet.prodFn_weak k hk
    scaled_inv_invSemiElast_props (hc_pos k hk)
  let g : ℕ → ℝ → ℝ := fun k μ ↦ strictAntiInv (ψ k) (1 * deriv net.cost μ)
  let G : ℝ → ℝ := fun μ ↦ ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) * g k μ
  have hg_props : ∀ k ∈ cs.battleSizes,
      (∀ ⦃μ : ℝ⦄, 0 < μ → 0 < g k μ) ∧
      AntitoneOn (g k) (Set.Ioi 0) ∧ ContinuousOn (g k) (Set.Ioi 0) := fun k hk ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hψ_props k hk
    exact strictAntiInv_comp_cost_props (C := net.cost) h1 h2 h3 h4 h5 one_pos
  have hG_anti : AntitoneOn G (Set.Ioi 0) := fun μ₁ hμ₁ μ₂ hμ₂ hle ↦
    Finset.sum_le_sum fun k hk ↦
      mul_le_mul_of_nonneg_left ((hg_props k hk).2.1 hμ₁ hμ₂ hle) (Nat.cast_nonneg _)
  have hG_cont : ContinuousOn G (Set.Ioi 0) :=
    sum_continuousOn_aux cs.battleSizes fun k hk ↦ continuousOn_const.mul (hg_props k hk).2.2
  have hG_pos : ∀ ⦃μ : ℝ⦄, 0 < μ → 0 < G μ := fun μ hμ ↦ by
    obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
    have hdeg : (1 : ℝ) ≤ (cs.deg k₀ : ℝ) := by
      exact_mod_cast mem_battleSizes_iff_deg_pos.mp hk₀
    exact lt_of_lt_of_le (mul_pos (by linarith) ((hg_props k₀ hk₀).1 hμ))
      (Finset.single_le_sum (f := fun k ↦ (cs.deg k : ℝ) * g k μ)
        (fun k hk ↦ mul_nonneg (Nat.cast_nonneg _) ((hg_props k hk).1 hμ).le) hk₀)
  obtain ⟨μStar, ⟨hμStar_pos, hμStar_fp⟩, hμStar_uniq⟩ :=
    existsUnique_fixedPoint_antitone hG_anti hG_cont hG_pos
  refine ⟨μStar, ⟨hμStar_pos, fun k ↦ g k μStar, fun k hk ↦ ?_, hμStar_fp⟩, ?_⟩
  · obtain ⟨h1, h2, _, h4, h5⟩ := hψ_props k hk
    have hψ_app := (strictAntiInv_spec h1 h2 h4 h5
      (mul_pos one_pos (deriv_cost_pos (C := net.cost) hμStar_pos))).2
    have hd_ne : deriv net.cost μStar ≠ 0 := (deriv_cost_pos (C := net.cost) hμStar_pos).ne'
    have hf := hnet.prodFn_weak k hk
    have hh_ne : invSemiElast (net.prodFn k) (g k μStar) ≠ 0 :=
      (@invSemiElast_pos _ hf _ ((hg_props k hk).1 hμStar_pos)).ne'
    refine ⟨(hg_props k hk).1 hμStar_pos, ?_⟩
    dsimp only [g, ψ] at hψ_app hh_ne ⊢
    rw [one_mul] at hψ_app hh_ne ⊢
    rw [eq_div_iff hd_ne]
    rw [div_eq_iff hh_ne] at hψ_app
    linarith
  · rintro μ ⟨hμ_pos, x, hx, hsum⟩
    refine hμStar_uniq μ ⟨hμ_pos, ?_⟩
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans hsum
    obtain ⟨h1, h2, h3, h4, h5⟩ := hψ_props k hk
    have hψ_eq : ψ k (x k) = 1 * deriv net.cost μ := by
      have hc_ne : c k ≠ 0 := (hc_pos k hk).ne'
      dsimp only [ψ]; change c k / invSemiElast (net.prodFn k) (x k) = _
      rw [(hx k hk).2, show net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) = c k from rfl,
        div_div_eq_mul_div, mul_div_cancel_left₀ _ hc_ne, one_mul]
    rw [(strictAntiInv_eq_of_eq h1 h2 h3 h4 h5 (hx k hk).1 hψ_eq).symm]

/-- Equilibrium total effort $\mu^*$ of each player in discriminatory effort (DE), defined as the
unique positive fixed point solving $\mu = \sum_{k \in \mathcal{K}} d_k g_k(\mu)$ when the
network is a valid weak semi-symmetric conflict network, and $0$ otherwise. -/
noncomputable def deEqmTotalEffort (net : SemiSymmetricNetwork ι τ) : ℝ :=
  let _ := Classical.propDecidable (IsWeakSemiSymmetricNetwork net)
  if h : IsWeakSemiSymmetricNetwork net then
    Classical.choose (@existsUnique_deEqm_system ι τ _ _ net h).exists else 0

/-- Definitional equality for `deEqmTotalEffort`. -/
theorem deEqmTotalEffort_def (net : SemiSymmetricNetwork ι τ) : deEqmTotalEffort net =
    let _ := Classical.propDecidable (IsWeakSemiSymmetricNetwork net)
    if h : IsWeakSemiSymmetricNetwork net then
      Classical.choose (@existsUnique_deEqm_system ι τ _ _ net h).exists else 0 := rfl

/-- Characterization of `deEqmTotalEffort` under `IsWeakSemiSymmetricNetwork`. -/
theorem deEqmTotalEffort_spec (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] :
    0 < deEqmTotalEffort net ∧ ∃ x : ℕ → ℝ,
      (∀ k ∈ net.toConflictStructure.battleSizes, 0 < x k ∧ invSemiElast (net.prodFn k) (x k) =
        net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / deriv net.cost (deEqmTotalEffort net)) ∧
      (∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * x k) = deEqmTotalEffort net := by
  rw [deEqmTotalEffort_def]; split_ifs
  exact Classical.choose_spec (@existsUnique_deEqm_system ι τ _ _ net hnet).exists

/-- Positivity of discriminatory-effort equilibrium total effort $\mu^* > 0$. -/
theorem deEqmTotalEffort_pos (net : SemiSymmetricNetwork ι τ)
    [IsWeakSemiSymmetricNetwork net] : 0 < deEqmTotalEffort net :=
  (deEqmTotalEffort_spec net).1

/-- Equilibrium effort $x_k^* = g_k(\mu^*)$ exerted in each size-$k$ battle ($k \in \mathcal{K}$)
under discriminatory effort, extended by $0$ outside $\mathcal{K}$ or on invalid networks. -/
noncomputable def deEqmEffort (net : SemiSymmetricNetwork ι τ) (k : ℕ) : ℝ :=
  let _ := Classical.propDecidable (IsWeakSemiSymmetricNetwork net)
  if hnet : IsWeakSemiSymmetricNetwork net then
    if hk : k ∈ net.toConflictStructure.battleSizes then
      let y := net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
        deriv net.cost (deEqmTotalEffort net)
      let _ := Classical.propDecidable (0 < y)
      if hy : 0 < y then Classical.choose (@existsUnique_invSemiElast_eq (net.prodFn k)
        (hnet.prodFn_weak k hk) y hy).exists else 0 else 0 else 0

/-- Definitional equality for `deEqmEffort`. -/
theorem deEqmEffort_def (net : SemiSymmetricNetwork ι τ) (k : ℕ) : deEqmEffort net k =
    let _ := Classical.propDecidable (IsWeakSemiSymmetricNetwork net)
    if hnet : IsWeakSemiSymmetricNetwork net then
      if hk : k ∈ net.toConflictStructure.battleSizes then
        let y := net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
          deriv net.cost (deEqmTotalEffort net)
        let _ := Classical.propDecidable (0 < y)
        if hy : 0 < y then Classical.choose (@existsUnique_invSemiElast_eq (net.prodFn k)
          (hnet.prodFn_weak k hk) y hy).exists else 0 else 0 else 0 := rfl

/-- Equilibrium marginal cost $\lambda^* = C'(\mu^*)$ under discriminatory effort. -/
noncomputable def deEqmMarginalCost (net : SemiSymmetricNetwork ι τ) : ℝ :=
  deriv net.cost (deEqmTotalEffort net)

/-- Definitional equality for `deEqmMarginalCost`. -/
theorem deEqmMarginalCost_def (net : SemiSymmetricNetwork ι τ) :
    deEqmMarginalCost net = deriv net.cost (deEqmTotalEffort net) :=
  rfl

/-- Evaluation lemma for `deEqmMarginalCost`. -/
@[simp, grind =]
theorem deEqmMarginalCost_apply {net : SemiSymmetricNetwork ι τ} :
    deEqmMarginalCost net = deriv net.cost (deEqmTotalEffort net) :=
  rfl

/-- Semi-symmetric discriminatory-effort equilibrium strategy profile $\bm{x}^*$. -/
noncomputable def deEqmProfile (net : SemiSymmetricNetwork ι τ) :
    DEProfile net.toConflictStructure :=
  semiSymmProfile net.toConflictStructure (deEqmEffort net)

/-- Definitional equality for `deEqmProfile`. -/
theorem deEqmProfile_def (net : SemiSymmetricNetwork ι τ) :
    deEqmProfile net = semiSymmProfile net.toConflictStructure (deEqmEffort net) :=
  rfl

/-- Pointwise evaluation of `deEqmProfile`. -/
@[simp, grind =]
theorem deEqmProfile_apply {net : SemiSymmetricNetwork ι τ} {i : ι}
    {t : {t : τ // net.toConflictStructure.participates i t = true}} :
    deEqmProfile net i t = deEqmEffort net (net.toConflictStructure.battleSize t.1) :=
  rfl

section DEProperties

variable (net : SemiSymmetricNetwork ι τ) [hnet : IsWeakSemiSymmetricNetwork net]

/-- Positivity of discriminatory-effort equilibrium marginal cost $\lambda^* > 0$. -/
theorem deEqmMarginalCost_pos : 0 < deEqmMarginalCost net := by
  have hcost := hnet.cost_valid
  rw [deEqmMarginalCost_apply]; exact deriv_cost_pos (deEqmTotalEffort_pos net)

private lemma deEqmEffort_spec_aux ⦃k : ℕ⦄ (hk : k ∈ net.toConflictStructure.battleSizes) :
    0 < deEqmEffort net k ∧ invSemiElast (net.prodFn k) (deEqmEffort net k) =
      net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / deEqmMarginalCost net := by
  have hsemi := hnet.semiRegular; have hcost := hnet.cost_valid
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk
  have hy_pos : 0 < net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
      deriv net.cost (deEqmTotalEffort net) :=
    div_pos (mul_pos (hnet.prize_pos k hk) (div_pos (by linarith) (sq_pos_of_pos (by linarith))))
      (deriv_cost_pos (deEqmTotalEffort_pos net))
  rw [deEqmEffort_def, deEqmMarginalCost_apply]; dsimp only; split_ifs
  exact Classical.choose_spec (@existsUnique_invSemiElast_eq (net.prodFn k)
    (hnet.prodFn_weak k hk) _ hy_pos).exists

/-- Positivity of equilibrium effort $x_k^* > 0$ in every realized battle size
$k \in \mathcal{K}$. -/
theorem deEqmEffort_pos ⦃k : ℕ⦄ (hk : k ∈ net.toConflictStructure.battleSizes) :
    0 < deEqmEffort net k :=
  (deEqmEffort_spec_aux net hk).1

/-- Inverse semi-elasticity first-order condition for discriminatory-effort equilibrium:
$v_k \frac{k - 1}{k^2} / \lambda^* = h_k(x_k^*)$ for all $k \in \mathcal{K}$. -/
theorem deEqmEffort_invSemiElast_foc ⦃k : ℕ⦄ (hk : k ∈ net.toConflictStructure.battleSizes) :
    net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / deEqmMarginalCost net =
      invSemiElast (net.prodFn k) (deEqmEffort net k) :=
  (deEqmEffort_spec_aux net hk).2.symm

/-- First-order condition for discriminatory-effort equilibrium:
$v_k \frac{k - 1}{k^2} \frac{f_k'(x_k^*)}{f_k(x_k^*)} = \lambda^*$ for all
$k \in \mathcal{K}$. -/
theorem deEqmEffort_foc ⦃k : ℕ⦄ (hk : k ∈ net.toConflictStructure.battleSizes) :
    net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) *
      (deriv (net.prodFn k) (deEqmEffort net k) / net.prodFn k (deEqmEffort net k)) =
      deEqmMarginalCost net := by
  have hf := hnet.prodFn_weak k hk
  have hx_pos := deEqmEffort_pos net hk
  have hf_ne : net.prodFn k (deEqmEffort net k) ≠ 0 :=
    (@pos_of_pos_of_isWeakContestProdFn _ hf _ hx_pos).ne'
  have hf'_ne : deriv (net.prodFn k) (deEqmEffort net k) ≠ 0 := (hf.deriv_pos hx_pos).ne'
  have hmc_ne : deEqmMarginalCost net ≠ 0 := (deEqmMarginalCost_pos net).ne'
  have hfoc := deEqmEffort_invSemiElast_foc net hk
  rw [invSemiElast_apply, div_eq_div_iff hmc_ne hf'_ne] at hfoc
  field_simp at hfoc ⊢; linarith

/-- Decomposition of discriminatory-effort equilibrium total effort:
$\mu^* = \sum_{k \in \mathcal{K}} d_k x_k^*$. -/
theorem deEqmTotalEffort_eq :
    deEqmTotalEffort net = ∑ k ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg k : ℝ) * deEqmEffort net k := by
  obtain ⟨_, x, hx, hsum⟩ := deEqmTotalEffort_spec net
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hf := hnet.prodFn_weak k hk
  have hde_eq : invSemiElast (net.prodFn k) (deEqmEffort net k) =
      net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / deriv net.cost (deEqmTotalEffort net) := by
    simpa only [deEqmMarginalCost_apply] using (deEqmEffort_spec_aux net hk).2
  rw [(@strictMonoOn_invSemiElast _ hf).injOn (deEqmEffort_pos net hk) (hx k hk).1
    (hde_eq.trans (hx k hk).2.symm)]

/-- Total effort of every player $i$ under `deEqmProfile net` equals `deEqmTotalEffort net`. -/
theorem deTotalEffort_deEqmProfile (i : ι) :
    deTotalEffort net.toConflictStructure (deEqmProfile net) i = deEqmTotalEffort net := by
  have hsemi := hnet.semiRegular
  rw [deEqmProfile_def, deTotalEffort_semiSymmProfile, ← deEqmTotalEffort_eq net]

omit hnet in
/-- The discriminatory-effort equilibrium profile `deEqmProfile net` is semi-symmetric. -/
theorem isSemiSymmetricProfile_deEqmProfile :
    IsSemiSymmetricProfile net.toConflictStructure (deEqmProfile net) :=
  ⟨deEqmEffort net, fun _ _ ↦ rfl⟩

/-- Equilibrium payoff of each player under discriminatory effort:
$\Pi_i(\bm{x}^*) = \sum_{k \in \mathcal{K}} \frac{d_k v_k}{k} - C(\mu^*)$. -/
theorem deEqmPayoff_eq (i : ι) :
    dePayoff net i (deEqmProfile net) =
      (∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k / k) -
          net.cost (deEqmTotalEffort net) := by
  rw [deEqmProfile_def,
    dePayoff_semiSymmProfile_of_pos net (fun k hk ↦ deEqmEffort_pos net hk) i,
    ← deEqmTotalEffort_eq net]

/-- Uniqueness of solutions to the discriminatory-effort first-order condition system: any
positive size-indexed vector $(v_k)_{k \in \mathcal{K}}$ solving the DE FOC system coincides with
`deEqmEffort net` on $\mathcal{K}$. -/
theorem deEqmEffort_unique {v : ℕ → ℝ}
    (hv : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < v k)
    (hfoc : ∀ k ∈ net.toConflictStructure.battleSizes,
      net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / invSemiElast (net.prodFn k) (v k) =
        deriv net.cost (∑ l ∈ net.toConflictStructure.battleSizes,
          (net.toConflictStructure.deg l : ℝ) * v l)) :
    ∀ k ∈ net.toConflictStructure.battleSizes, v k = deEqmEffort net k := by
  have hsemi := hnet.semiRegular; have hcost := hnet.cost_valid; let cs := net.toConflictStructure
  let μ : ℝ := ∑ l ∈ cs.battleSizes, (cs.deg l : ℝ) * v l
  have hμ_pos : 0 < μ := by
    obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
    have hdeg : (1 : ℝ) ≤ (cs.deg k₀ : ℝ) := by
      exact_mod_cast mem_battleSizes_iff_deg_pos.mp hk₀
    exact lt_of_lt_of_le (mul_pos (by linarith) (hv k₀ hk₀))
      (Finset.single_le_sum (f := fun l ↦ (cs.deg l : ℝ) * v l)
        (fun l hl ↦ mul_nonneg (Nat.cast_nonneg _) (hv l hl).le) hk₀)
  have hμ_eq : ∀ k ∈ cs.battleSizes, 0 < v k ∧ invSemiElast (net.prodFn k) (v k) =
      net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) / deriv net.cost μ := fun k hk ↦ by
    have hf := hnet.prodFn_weak k hk
    have hh_ne : invSemiElast (net.prodFn k) (v k) ≠ 0 :=
      (@invSemiElast_pos _ hf _ (hv k hk)).ne'
    have hd_ne : deriv net.cost μ ≠ 0 := (deriv_cost_pos hμ_pos).ne'
    have hfk := hfoc k hk
    change net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
      invSemiElast (net.prodFn k) (v k) = deriv net.cost μ at hfk
    rw [div_eq_iff hh_ne] at hfk
    exact ⟨hv k hk, (eq_div_iff hd_ne).mpr (by linarith)⟩
  have huniq := (existsUnique_deEqm_system net).unique
    ⟨hμ_pos, v, hμ_eq, rfl⟩ (deEqmTotalEffort_spec net)
  intro k hk
  have h1 := (hμ_eq k hk).2; rw [huniq] at h1
  have h2 := (deEqmEffort_invSemiElast_foc net hk).symm; rw [deEqmMarginalCost_apply] at h2
  have hf := hnet.prodFn_weak k hk
  exact (@strictMonoOn_invSemiElast _ hf).injOn (hv k hk) (deEqmEffort_pos net hk)
    (h1.trans h2.symm)

omit [Fintype τ] in
private lemma deBattleSum_update [DecidableEq ι] (net : SemiSymmetricNetwork ι τ)
    (x : DEProfile net.toConflictStructure) (i : ι)
    (y : DEStrategy net.toConflictStructure i)
    (t : {t : τ // net.toConflictStructure.participates i t = true}) :
    deBattleSum net (Function.update x i y) t.1 =
      net.prodFn (net.toConflictStructure.battleSize t.1) (y t) +
        (deBattleSum net x t.1 - net.prodFn (net.toConflictStructure.battleSize t.1) (x i t)) := by
  let cs := net.toConflictStructure
  rw [deBattleSum_apply, deBattleSum_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_upd : (if h : cs.participates i t.1 = true then
      net.prodFn (cs.battleSize t.1) (Function.update x i y i ⟨t.1, h⟩) else 0) =
      net.prodFn (cs.battleSize t.1) (y t) := by
    split_ifs with h
    · rw [Function.update_self]
    · exact False.elim (h t.2)
  have hi_x : (if h : cs.participates i t.1 = true then
      net.prodFn (cs.battleSize t.1) (x i ⟨t.1, h⟩) else 0) =
      net.prodFn (cs.battleSize t.1) (x i t) := by
    split_ifs with h
    · congr 1
    · exact False.elim (h t.2)
  have hsum_rest : (∑ j ∈ Finset.univ.erase i, if h : cs.participates j t.1 = true then
      net.prodFn (cs.battleSize t.1) (Function.update x i y j ⟨t.1, h⟩) else 0) =
      ∑ j ∈ Finset.univ.erase i, if h : cs.participates j t.1 = true then
        net.prodFn (cs.battleSize t.1) (x j ⟨t.1, h⟩) else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    split_ifs
    · rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    · rfl
  rw [hi_upd, hi_x, hsum_rest]; ring

private lemma sum_csf_sub_le_of_semiSymmProfile [DecidableEq ι]
    {v : ℕ → ℝ} (hv : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < v k)
    (i : ι) {y : DEStrategy net.toConflictStructure i} (hy : ∀ t, 0 ≤ y t) :
    let cs := net.toConflictStructure; let xStar := semiSymmProfile cs v
    (∑ t : {t : τ // cs.participates i t = true},
      net.prize (cs.battleSize t.1) *
        (csf net (Function.update xStar i y) i t.1 t.2 - csf net xStar i t.1 t.2)) ≤
      ∑ t : {t : τ // cs.participates i t = true}, net.prize (cs.battleSize t.1) *
        (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
        (deriv (net.prodFn (cs.battleSize t.1)) (v (cs.battleSize t.1)) /
          net.prodFn (cs.battleSize t.1) (v (cs.battleSize t.1))) *
        (y t - v (cs.battleSize t.1)) := by
  have hsemi := hnet.semiRegular; let cs := net.toConflictStructure
  let xStar := semiSymmProfile cs v
  refine Finset.sum_le_sum fun t _ ↦ ?_
  let k := cs.battleSize t.1
  have hk_mem : k ∈ cs.battleSizes := ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩
  have hk2 : 2 ≤ k := two_le_of_mem_battleSizes hk_mem
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hf := hnet.prodFn_weak k hk_mem
  have hv_pos : 0 < v k := hv k hk_mem
  have huStar_pos : 0 < net.prodFn k (v k) := @pos_of_pos_of_isWeakContestProdFn _ hf _ hv_pos
  have hu_nonneg : 0 ≤ net.prodFn k (y t) := by
    rw [← hf.map_zero]
    exact (@strictMonoOn_Ici_of_isWeakContestProdFn _ hf).monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hy t)) (hy t)
  have hstar_sum : deBattleSum net xStar t.1 =
      net.prodFn k (v k) + ((k : ℝ) - 1) * net.prodFn k (v k) := by
    rw [deBattleSum_semiSymmProfile]; ring
  have hupd_sum : deBattleSum net (Function.update xStar i y) t.1 =
      net.prodFn k (y t) + ((k : ℝ) - 1) * net.prodFn k (v k) := by
    rw [deBattleSum_update, deBattleSum_semiSymmProfile]; dsimp only [xStar, k]
    rw [semiSymmProfile_apply]; ring
  have hother_pos : 0 < ((k : ℝ) - 1) * net.prodFn k (v k) := mul_pos (by linarith) huStar_pos
  have hupd_pos : 0 < deBattleSum net (Function.update xStar i y) t.1 := by rw [hupd_sum]; linarith
  have hstar_pos : 0 < deBattleSum net xStar t.1 := by rw [hstar_sum]; linarith
  rw [csf_of_deBattleSum_ne_zero t.2 hupd_pos.ne',
    csf_of_deBattleSum_ne_zero t.2 hstar_pos.ne', hupd_sum, hstar_sum, Function.update_self]
  have hy_eq : y ⟨t.1, t.2⟩ = y t := rfl
  have hxstar_eq : xStar i ⟨t.1, t.2⟩ = v k := rfl
  rw [hy_eq, hxstar_eq]
  have h3 := mul_le_mul_of_nonneg_left (logit_ratio_sub_le hk2 hu_nonneg huStar_pos)
    (hnet.prize_pos k hk_mem).le
  have hcoeff : 0 ≤ net.prize k * (((k : ℝ) - 1) / ((k : ℝ) ^ 2 * net.prodFn k (v k))) :=
    mul_nonneg (hnet.prize_pos k hk_mem).le (div_nonneg (by linarith) (by positivity))
  have h4 := mul_le_mul_of_nonneg_left
    (sub_le_deriv_mul_sub_of_isWeakContestProdFn (f := net.prodFn k) hv_pos (hy t)) hcoeff
  have hcomb : net.prize k * ((((k : ℝ) - 1) / ((k : ℝ) ^ 2 * net.prodFn k (v k))) *
      (deriv (net.prodFn k) (v k) * (y t - v k))) =
      net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) *
        (deriv (net.prodFn k) (v k) / net.prodFn k (v k)) * (y t - v k) := by
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    have hu_ne : net.prodFn k (v k) ≠ 0 := huStar_pos.ne'
    field_simp
  dsimp only [k] at h3 h4 hcomb; linarith

private lemma tendsto_cost_add_nhdsGT {C : ℝ → ℝ} [hC : IsCostFn C] {X₀ : ℝ} (hX₀ : 0 ≤ X₀)
    {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun ε : ℝ ↦ C (X₀ + α * ε) - C X₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have htend_arg : Filter.Tendsto (fun ε : ℝ ↦ X₀ + α * ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin X₀ (Set.Ici 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ε : ℝ ↦ X₀ + α * ε) 0 :=
        continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      simpa only [mul_zero, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε using
        Set.mem_Ici.mpr (by nlinarith [Set.mem_Ioi.mp hε])
  have hc := (continuousOn_cost (C := C) X₀ (Set.mem_Ici.mpr hX₀)).tendsto.comp htend_arg
  simpa only [Function.comp_apply, sub_self] using hc.sub_const (C X₀)

private lemma tendsto_cost_slope_nhdsGT {C : ℝ → ℝ} [hC : IsCostFn C] {X₀ X₁ : ℝ}
    (hX₀ : 0 ≤ X₀) (hX₁ : 0 < X₁) :
    Filter.Tendsto (fun s : ℝ ↦ (C (X₀ + s * (X₁ - X₀)) - C X₀) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (derivWithin C (Set.Ici 0) X₀ * (X₁ - X₀))) := by
  let g : ℝ → ℝ := fun s ↦ X₀ + s * (X₁ - X₀)
  have hg_deriv : HasDerivAt g (X₁ - X₀) 0 := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const (X₁ - X₀)).const_add X₀
  have hC0 : HasDerivWithinAt C (derivWithin C (Set.Ici 0) X₀) (Set.Ici 0) (g 0) := by
    simpa only [g, zero_mul, add_zero] using
      (@differentiableOn_cost _ hC X₀ (Set.mem_Ici.mpr hX₀)).hasDerivWithinAt
  have hg_maps : Set.MapsTo g (Set.Ioc 0 1) (Set.Ici 0) := fun s hs ↦ by
    change X₀ + s * (X₁ - X₀) ∈ Set.Ici 0
    rw [Set.mem_Ici, show X₀ + s * (X₁ - X₀) = (1 - s) * X₀ + s * X₁ by ring]
    exact add_nonneg (mul_nonneg (by linarith [hs.2]) hX₀) (mul_nonneg hs.1.le hX₁.le)
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
    (hC0.comp 0 (hg_deriv.hasDerivWithinAt (s := Set.Ioc 0 1)) hg_maps)
  have hnhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) (Set.Ioc 0 1 \ {0}) := by
    refine nhdsWithin_le_of_mem ?_
    filter_upwards [inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)] with s hs
    exact ⟨hs, fun h0 ↦ absurd h0 hs.1.ne'⟩
  refine (hslope.mono_left hnhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  have hg0 : g 0 = X₀ := by simp only [g, zero_mul, add_zero]
  rw [slope_def_field]
  change (C (g s) - C (g 0)) / (s - 0) = (C (X₀ + s * (X₁ - X₀)) - C X₀) / s
  rw [hg0, sub_zero]

private lemma csf_convex_comb_quotient_lower {f : ℝ → ℝ} [hf : IsWeakContestProdFn f]
    {x₀ xStar B s : ℝ} (hx₀ : 0 ≤ x₀) (hxStar : 0 < xStar) (hB : 0 ≤ B)
    (hS : 0 < f x₀ + B) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    let u₀ := f x₀; let uStar := f xStar; let S := u₀ + B; let uTilde := u₀ + s * (uStar - u₀)
    0 < f ((1 - s) * x₀ + s * xStar) + B ∧ 0 < uTilde + B ∧
    (B / ((uTilde + B) * S)) * (uStar - u₀) ≤
      (f ((1 - s) * x₀ + s * xStar) / (f ((1 - s) * x₀ + s * xStar) + B) - u₀ / S) / s := by
  intro u₀ uStar S uTilde
  have h1s : 0 ≤ 1 - s := by linarith [hs.2]
  have huStar_pos : 0 < uStar := @pos_of_pos_of_isWeakContestProdFn _ hf _ hxStar
  have hconc : uTilde ≤ f ((1 - s) * x₀ + s * xStar) := by
    have h := (@concaveOn_Ici_of_isWeakContestProdFn _ hf).2 (Set.mem_Ici.mpr hx₀)
      (Set.mem_Ici.mpr hxStar.le) h1s hs.1.le (by ring)
    simp only [smul_eq_mul] at h
    have heq : uTilde = (1 - s) * u₀ + s * uStar := by dsimp only [uTilde]; ring
    linarith
  have hdenTilde : 0 < uTilde + B := by
    rw [show uTilde + B = (1 - s) * S + s * (uStar + B) by dsimp only [uTilde, S]; ring]
    linarith [mul_nonneg h1s hS.le, mul_pos hs.1 (by linarith : 0 < uStar + B)]
  have hden_s : 0 < f ((1 - s) * x₀ + s * xStar) + B := by linarith
  refine ⟨hden_s, hdenTilde, ?_⟩
  set us := f ((1 - s) * x₀ + s * xStar)
  have hmono : uTilde / (uTilde + B) ≤ us / (us + B) := by
    have hdiff : us / (us + B) - uTilde / (uTilde + B) =
        B * (us - uTilde) / ((us + B) * (uTilde + B)) := by
      have h1 : us + B ≠ 0 := hden_s.ne'; have h2 : uTilde + B ≠ 0 := hdenTilde.ne'
      field_simp; ring
    have hnn : 0 ≤ B * (us - uTilde) / ((us + B) * (uTilde + B)) :=
      div_nonneg (mul_nonneg hB (by linarith)) (mul_pos hden_s hdenTilde).le
    linarith
  have htilde : (uTilde / (uTilde + B) - u₀ / S) / s = (B / ((uTilde + B) * S)) * (uStar - u₀) := by
    have hs_ne : s ≠ 0 := hs.1.ne'; have hS_ne : S ≠ 0 := hS.ne'
    have hden_ne : uTilde + B ≠ 0 := hdenTilde.ne'; dsimp only [uTilde, S] at *; field_simp; ring
  have hdiv := div_le_div_of_nonneg_right (sub_le_sub_right hmono (u₀ / S)) hs.1.le
  rwa [htilde] at hdiv

omit [Fintype ι] [Fintype τ] in
private noncomputable def battleGradTerm (net : SemiSymmetricNetwork ι τ)
    (x : DEProfile net.toConflictStructure) (i : ι)
    (t : {t : τ // net.toConflictStructure.participates i t = true}) : ℝ :=
  let cs := net.toConflictStructure
  net.prize (cs.battleSize t.1) *
    ((deBattleSum net x t.1 - net.prodFn (cs.battleSize t.1) (x i t)) /
      (deBattleSum net x t.1) ^ 2)

private lemma battle_variational_ineq_of_convex_comb [DecidableEq ι]
    {x xStar : DEProfile net.toConflictStructure} (hx_nonneg : ∀ i t, 0 ≤ x i t)
    (hxStar_pos : ∀ i (t : {t : τ // net.toConflictStructure.participates i t = true}),
      0 < xStar i t)
    (hS_pos : ∀ t : τ, 0 < deBattleSum net x t) (i : ι)
    (hdecr : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      dePayoff net i (Function.update x i (fun t ↦ (1 - s) * x i t + s * xStar i t)) ≤
        dePayoff net i x) :
    let cs := net.toConflictStructure
    (∑ t : {t : τ // cs.participates i t = true}, battleGradTerm net x i t *
        (net.prodFn (cs.battleSize t.1) (xStar i t) - net.prodFn (cs.battleSize t.1) (x i t))) -
      derivWithin net.cost (Set.Ici 0) (deTotalEffort cs x i) *
        (deTotalEffort cs xStar i - deTotalEffort cs x i) ≤ 0 := by
  classical
  have hsemi := hnet.semiRegular
  have hcost := hnet.cost_valid
  let cs := net.toConflictStructure
  let X_i := deTotalEffort cs x i
  let XStar := deTotalEffort cs xStar i
  have hXi_nonneg : 0 ≤ X_i := Finset.sum_nonneg fun t _ ↦ hx_nonneg i t
  have hXStar_pos : 0 < XStar := by
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide)
      (hsemi.one_le_playerBattleCount i))
    have ht₀_p : cs.participates i t₀ = true := ConflictStructure.mem_playerBattles_iff.mp ht₀
    exact lt_of_lt_of_le (hxStar_pos i ⟨t₀, ht₀_p⟩)
      (Finset.single_le_sum (f := fun t ↦ xStar i t) (fun t _ ↦ (hxStar_pos i t).le)
        (Finset.mem_univ (⟨t₀, ht₀_p⟩ : {t : τ // cs.participates i t = true})))
  let zs : ℝ → DEStrategy cs i := fun s t ↦ (1 - s) * x i t + s * xStar i t
  let btFn : {t : τ // cs.participates i t = true} → ℝ → ℝ := fun t s ↦
    let a := net.prodFn (cs.battleSize t.1) (x i t)
    let b := net.prodFn (cs.battleSize t.1) (xStar i t) - a
    let d := deBattleSum net x t.1
    net.prize (cs.battleSize t.1) * ((d - a) / ((a + s * b + (d - a)) * d)) * b
  have h_lower : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∑ t : {t : τ // cs.participates i t = true}, btFn t s) -
        (net.cost (X_i + s * (XStar - X_i)) - net.cost X_i) / s ≤ 0 := by
    filter_upwards [inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)] with s hs
    have hdiv0 : (dePayoff net i (Function.update x i (zs s)) - dePayoff net i x) / s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hdecr s hs)) hs.1.le
    have htot_eq : deTotalEffort cs (Function.update x i (zs s)) i = X_i + s * (XStar - X_i) := by
      rw [deTotalEffort_apply, Finset.sum_congr rfl fun t _ ↦ by rw [Function.update_self]]
      simp_rw [show ∀ t, zs s t = (1 - s) * x i t + s * xStar i t from fun _ ↦ rfl,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      change (1 - s) * X_i + s * XStar = X_i + s * (XStar - X_i); ring
    have hcsf_sum : (∑ t, btFn t s) ≤
        ((∑ t : {t : τ // cs.participates i t = true},
          net.prize (cs.battleSize t.1) * csf net (Function.update x i (zs s)) i t.1 t.2) -
         (∑ t : {t : τ // cs.participates i t = true},
          net.prize (cs.battleSize t.1) * csf net x i t.1 t.2)) / s := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hk_mem : cs.battleSize t.1 ∈ cs.battleSizes :=
        ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩
      have hf := hnet.prodFn_weak _ hk_mem
      set u0 := net.prodFn (cs.battleSize t.1) (x i t)
      set St := deBattleSum net x t.1
      have hB_nonneg : 0 ≤ St - u0 := by
        have hsplit : St = u0 + ∑ j ∈ Finset.univ.erase i,
            if h : cs.participates j t.1 = true then
              net.prodFn (cs.battleSize t.1) (x j ⟨t.1, h⟩) else 0 := by
          dsimp only [St, u0]
          rw [deBattleSum_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1; split_ifs with h
          · congr 1
          · exact False.elim (h t.2)
        rw [hsplit, add_sub_cancel_left]
        refine Finset.sum_nonneg fun j _ ↦ ?_
        split_ifs with h
        · rw [← hf.map_zero]
          exact (@strictMonoOn_Ici_of_isWeakContestProdFn _ hf).monotoneOn
            (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hx_nonneg j ⟨t.1, h⟩))
            (hx_nonneg j ⟨t.1, h⟩)
        · exact le_rfl
      have hS_eq : u0 + (St - u0) = St := by ring
      obtain ⟨hden_s, _, hquot⟩ := @csf_convex_comb_quotient_lower _ hf
        (x i t) (xStar i t) (St - u0) s (hx_nonneg i t) (hxStar_pos i t) hB_nonneg
        (by rw [hS_eq]; exact hS_pos t.1) hs
      have hupd_sum : deBattleSum net (Function.update x i (zs s)) t.1 =
          net.prodFn (cs.battleSize t.1) (zs s t) + (St - u0) :=
        deBattleSum_update net x i (zs s) t
      rw [csf_of_deBattleSum_ne_zero t.2 (by rw [hupd_sum]; exact hden_s.ne'),
        csf_of_deBattleSum_ne_zero t.2 (hS_pos t.1).ne', hupd_sum,
        show Function.update x i (zs s) i ⟨t.1, t.2⟩ = zs s t by rw [Function.update_self]]
      have hmul := mul_le_mul_of_nonneg_left hquot (hnet.prize_pos _ hk_mem).le
      dsimp only [btFn, zs] at hmul ⊢; rw [hS_eq] at hmul
      linarith [mul_assoc (net.prize (cs.battleSize t.1))
          ((St - u0) / ((u0 + s * (net.prodFn (cs.battleSize t.1) (xStar i t) - u0) +
            (St - u0)) * St))
          (net.prodFn (cs.battleSize t.1) (xStar i t) - u0),
        show (net.prize (cs.battleSize t.1) *
            (net.prodFn (cs.battleSize t.1) ((1 - s) * x i t + s * xStar i t) /
              (net.prodFn (cs.battleSize t.1) ((1 - s) * x i t + s * xStar i t) + (St - u0))) -
            net.prize (cs.battleSize t.1) * (u0 / St)) / s =
            net.prize (cs.battleSize t.1) *
              ((net.prodFn (cs.battleSize t.1) ((1 - s) * x i t + s * xStar i t) /
                (net.prodFn (cs.battleSize t.1) ((1 - s) * x i t + s * xStar i t) + (St - u0)) -
                u0 / St) / s) by ring]
    rw [dePayoff_apply, dePayoff_apply, htot_eq] at hdiv0
    dsimp only [X_i] at hdiv0 ⊢
    rw [show ((∑ t : {t : τ // cs.participates i t = true},
          net.prize (cs.battleSize t.1) * csf net (Function.update x i (zs s)) i t.1 t.2 -
          net.cost (deTotalEffort cs x i + s * (XStar - deTotalEffort cs x i))) -
        (∑ t : {t : τ // cs.participates i t = true},
          net.prize (cs.battleSize t.1) * csf net x i t.1 t.2 -
          net.cost (deTotalEffort cs x i))) / s =
        ((∑ t : {t : τ // cs.participates i t = true},
          net.prize (cs.battleSize t.1) * csf net (Function.update x i (zs s)) i t.1 t.2) -
         (∑ t : {t : τ // cs.participates i t = true},
          net.prize (cs.battleSize t.1) * csf net x i t.1 t.2)) / s -
        (net.cost (deTotalEffort cs x i + s * (XStar - deTotalEffort cs x i)) -
          net.cost (deTotalEffort cs x i)) / s by ring] at hdiv0
    linarith
  have htend_bt : ∀ t ∈ (Finset.univ : Finset {t : τ // cs.participates i t = true}),
      Filter.Tendsto (btFn t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (battleGradTerm net x i t *
          (net.prodFn (cs.battleSize t.1) (xStar i t) - net.prodFn (cs.battleSize t.1) (x i t)))) :=
    fun t _ ↦ by
      let a := net.prodFn (cs.battleSize t.1) (x i t)
      let b := net.prodFn (cs.battleSize t.1) (xStar i t) - a
      let d := deBattleSum net x t.1
      have hc_den : ContinuousAt (fun s : ℝ ↦ (a + s * b + (d - a)) * d) 0 :=
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add
          continuousAt_const).mul continuousAt_const
      have hden_tend : Filter.Tendsto (fun s : ℝ ↦ (a + s * b + (d - a)) * d)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (d ^ 2)) := by
        simpa only [show (a + 0 * b + (d - a)) * d = d ^ 2 by ring] using
          hc_den.tendsto.mono_left nhdsWithin_le_nhds
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.div hden_tend
        (sq_pos_of_pos (hS_pos t.1)).ne')).mul tendsto_const_nhds
  exact le_of_tendsto ((tendsto_finset_sum_aux Finset.univ htend_bt).sub
    (@tendsto_cost_slope_nhdsGT net.cost hcost X_i XStar hXi_nonneg hXStar_pos)) h_lower

private lemma deProfile_eq_of_battle_variational_le
    {x : DEProfile net.toConflictStructure} {v : ℕ → ℝ} (hx_nonneg : ∀ i t, 0 ≤ x i t)
    (hv_pos : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < v k)
    (hS_pos : ∀ t : τ, 0 < deBattleSum net x t)
    (hVI_x : ∀ i : ι,
      let cs := net.toConflictStructure; let xStar := semiSymmProfile cs v
      (∑ t : {t : τ // cs.participates i t = true}, battleGradTerm net x i t *
          (net.prodFn (cs.battleSize t.1) (xStar i t) - net.prodFn (cs.battleSize t.1) (x i t))) -
        derivWithin net.cost (Set.Ici 0) (deTotalEffort cs x i) *
          (deTotalEffort cs xStar i - deTotalEffort cs x i) ≤ 0)
    (hVI_xStar : ∀ i : ι,
      let cs := net.toConflictStructure; let xStar := semiSymmProfile cs v
      (∑ t : {t : τ // cs.participates i t = true}, battleGradTerm net xStar i t *
          (net.prodFn (cs.battleSize t.1) (x i t) - net.prodFn (cs.battleSize t.1) (xStar i t))) -
        derivWithin net.cost (Set.Ici 0) (deTotalEffort cs xStar i) *
          (deTotalEffort cs x i - deTotalEffort cs xStar i) ≤ 0) :
    x = semiSymmProfile net.toConflictStructure v := by
  have hsemi := hnet.semiRegular
  have hcost := hnet.cost_valid
  let cs := net.toConflictStructure
  let xStar := semiSymmProfile cs v
  let g : ι → τ → ℝ := fun i t ↦
    if h : cs.participates i t = true then
      battleGradTerm net x i ⟨t, h⟩ *
        (net.prodFn (cs.battleSize t) (xStar i ⟨t, h⟩) -
          net.prodFn (cs.battleSize t) (x i ⟨t, h⟩)) +
      battleGradTerm net xStar i ⟨t, h⟩ *
        (net.prodFn (cs.battleSize t) (x i ⟨t, h⟩) -
          net.prodFn (cs.battleSize t) (xStar i ⟨t, h⟩))
    else 0
  have hsum_nonpos : (∑ i : ι, ∑ t ∈ cs.playerBattles i, g i t) +
      (∑ i : ι, (derivWithin net.cost (Set.Ici 0) (deTotalEffort cs xStar i) -
          derivWithin net.cost (Set.Ici 0) (deTotalEffort cs x i)) *
        (deTotalEffort cs xStar i - deTotalEffort cs x i)) ≤ 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have ha := hVI_x i; have hb := hVI_xStar i
    have hsub : ∑ t ∈ cs.playerBattles i, g i t =
        ∑ t : {t : τ // cs.participates i t = true}, g i t.1 :=
      Finset.sum_subtype (cs.playerBattles i)
        (fun _ ↦ ConflictStructure.mem_playerBattles_iff) (g i)
    have hsplit : (∑ t : {t : τ // cs.participates i t = true}, g i t.1) =
        (∑ t : {t : τ // cs.participates i t = true}, battleGradTerm net x i t *
          (net.prodFn (cs.battleSize t.1) (xStar i t) - net.prodFn (cs.battleSize t.1) (x i t))) +
        (∑ t : {t : τ // cs.participates i t = true}, battleGradTerm net xStar i t *
          (net.prodFn (cs.battleSize t.1) (x i t) -
            net.prodFn (cs.battleSize t.1) (xStar i t))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp only [g]; split_ifs with h
      · have heq : (⟨t.1, h⟩ : {t : τ // cs.participates i t = true}) = t := rfl; rw [heq]
      · exact False.elim (h t.2)
    rw [hsub, hsplit]; linarith
  have hcost_nonneg : 0 ≤ ∑ i : ι,
      (derivWithin net.cost (Set.Ici 0) (deTotalEffort cs xStar i) -
        derivWithin net.cost (Set.Ici 0) (deTotalEffort cs x i)) *
        (deTotalEffort cs xStar i - deTotalEffort cs x i) := Finset.sum_nonneg fun i _ ↦ by
    have hXi : deTotalEffort cs x i ∈ Set.Ici (0 : ℝ) :=
      Set.mem_Ici.mpr (Finset.sum_nonneg fun t _ ↦ hx_nonneg i t)
    have hXStar : deTotalEffort cs xStar i ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (Finset.sum_nonneg
      fun t _ ↦ (hv_pos _ (ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩)).le)
    have hmono := @monotoneOn_derivWithin_cost _ hcost
    rcases le_total (deTotalEffort cs x i) (deTotalEffort cs xStar i) with hle | hge
    · exact mul_nonneg (sub_nonneg.mpr (hmono hXi hXStar hle)) (sub_nonneg.mpr hle)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hmono hXStar hXi hge)) (sub_nonpos.mpr hge)
  rw [← sum_battles_participants_eq] at hsum_nonpos
  let battleObj : τ → ℝ := fun t ↦ net.prize (cs.battleSize t) *
    (((deBattleSum net x t - (cs.battleSize t : ℝ) *
        net.prodFn (cs.battleSize t) (v (cs.battleSize t))) ^ 2 /
      (deBattleSum net x t * ((cs.battleSize t : ℝ) *
        net.prodFn (cs.battleSize t) (v (cs.battleSize t))))) * (1 - 1 / (cs.battleSize t : ℝ)) +
     ∑ i ∈ cs.participants t, ((if h : cs.participates i t = true then
        net.prodFn (cs.battleSize t) (x i ⟨t, h⟩) else 0) /
      deBattleSum net x t - 1 / (cs.battleSize t : ℝ)) ^ 2)
  have hbattle_eq : (∑ t : τ, ∑ i ∈ cs.participants t, g i t) = ∑ t : τ, battleObj t :=
    Finset.sum_congr rfl fun t _ ↦ by
      let y : ι → ℝ := fun i ↦
        if h : cs.participates i t = true then net.prodFn (cs.battleSize t) (x i ⟨t, h⟩) else 0
      let yStar := net.prodFn (cs.battleSize t) (v (cs.battleSize t))
      have hk_mem : cs.battleSize t ∈ cs.battleSizes :=
        ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩
      have hf := hnet.prodFn_weak _ hk_mem
      have hyStar_pos : 0 < yStar := @pos_of_pos_of_isWeakContestProdFn _ hf _ (hv_pos _ hk_mem)
      have hk2 : (cs.participants t).card ≥ 2 := by
        rw [← ConflictStructure.battleSize_apply]; exact two_le_of_mem_battleSizes hk_mem
      have hS_eq : ∑ i ∈ cs.participants t, y i = deBattleSum net x t := by
        rw [deBattleSum_apply, ConflictStructure.participants_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only [y]; split_ifs <;> rfl
      have hSStar_eq : deBattleSum net xStar t = (cs.battleSize t : ℝ) * yStar := by
        dsimp only [xStar, yStar]; rw [deBattleSum_semiSymmProfile]
      have hinner : ∑ i ∈ cs.participants t, g i t = net.prize (cs.battleSize t) *
          ∑ i ∈ cs.participants t,
            (((deBattleSum net x t - y i) / (deBattleSum net x t) ^ 2) * (yStar - y i) +
              ((deBattleSum net xStar t - yStar) /
                (deBattleSum net xStar t) ^ 2) * (y i - yStar)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hit : cs.participates i t = true := ConflictStructure.mem_participants_iff.mp hi
        dsimp only [g, battleGradTerm, xStar, y, yStar]; split_ifs
        rw [semiSymmProfile_apply]; ring
      rw [hinner]; dsimp only [battleObj]; congr 1
      have hbid := sum_battle_variational_eq (cs.participants t) hk2
        (by rw [hS_eq]; exact hS_pos t) hyStar_pos
      simp only [hS_eq, ← ConflictStructure.battleSize_apply] at hbid
      rw [hSStar_eq]; exact hbid
  have hobj_nonneg : ∀ t : τ, 0 ≤ battleObj t := fun t ↦ by
    have hk_mem : cs.battleSize t ∈ cs.battleSizes :=
      ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩
    have hk2_r : (2 : ℝ) ≤ (cs.battleSize t : ℝ) := by
      exact_mod_cast two_le_of_mem_battleSizes hk_mem
    have hf := hnet.prodFn_weak _ hk_mem
    have hyStar_pos : 0 < net.prodFn (cs.battleSize t) (v (cs.battleSize t)) :=
      @pos_of_pos_of_isWeakContestProdFn _ hf _ (hv_pos _ hk_mem)
    have h1 : 0 ≤ 1 - 1 / (cs.battleSize t : ℝ) := by
      have : 1 / (cs.battleSize t : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2_r
      linarith
    exact mul_nonneg (hnet.prize_pos _ hk_mem).le (add_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
      (mul_pos (hS_pos t) (mul_pos (by linarith) hyStar_pos)).le) h1)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [hbattle_eq] at hsum_nonpos
  have hsum0 : ∑ t : τ, battleObj t = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun t _ ↦ hobj_nonneg t)
  ext i t
  have hz : battleObj t.1 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ hobj_nonneg s) |>.mp hsum0 t.1 (Finset.mem_univ _)
  have hk_mem : cs.battleSize t.1 ∈ cs.battleSizes :=
    ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩
  have hk2_r : (2 : ℝ) ≤ (cs.battleSize t.1 : ℝ) := by
    exact_mod_cast two_le_of_mem_battleSizes hk_mem
  have hf := hnet.prodFn_weak _ hk_mem
  have hyStar_pos : 0 < net.prodFn (cs.battleSize t.1) (v (cs.battleSize t.1)) :=
    @pos_of_pos_of_isWeakContestProdFn _ hf _ (hv_pos _ hk_mem)
  set St := deBattleSum net x t.1; set kt := (cs.battleSize t.1 : ℝ)
  set yt := net.prodFn (cs.battleSize t.1) (v (cs.battleSize t.1))
  set A := ((St - kt * yt) ^ 2 / (St * (kt * yt))) * (1 - 1 / kt)
  set B := ∑ j ∈ cs.participants t.1, ((if h : cs.participates j t.1 = true then
      net.prodFn (cs.battleSize t.1) (x j ⟨t.1, h⟩) else 0) / St - 1 / kt) ^ 2
  have hinner0 : A + B = 0 := (mul_eq_zero.mp hz).resolve_left (hnet.prize_pos _ hk_mem).ne'
  have h1_pos : 0 < 1 - 1 / kt := by
    have : 1 / kt ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2_r; linarith
  have hA_nn : 0 ≤ A := mul_nonneg (div_nonneg (sq_nonneg _)
    (mul_pos (hS_pos t.1) (mul_pos (by linarith) hyStar_pos)).le) h1_pos.le
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA_zero : A = 0 := by linarith
  have hB_zero : B = 0 := by linarith
  have hden_pos : 0 < St * (kt * yt) := mul_pos (hS_pos t.1) (mul_pos (by linarith) hyStar_pos)
  have hS_eq : St = kt * yt := sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp
    ((mul_eq_zero.mp hA_zero).resolve_right h1_pos.ne')).resolve_right hden_pos.ne'))
  have hi_eq := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hB_zero i
      (ConflictStructure.mem_participants_iff.mpr t.2)))
  rw [hS_eq] at hi_eq
  split_ifs at hi_eq with h
  · have hf_eq : net.prodFn (cs.battleSize t.1) (x i t) = yt := by
      have hk_ne : kt ≠ 0 := by linarith
      have hu_ne : yt ≠ 0 := hyStar_pos.ne'
      field_simp at hi_eq; linarith
    exact (@strictMonoOn_Ici_of_isWeakContestProdFn _ hf).injOn
      (Set.mem_Ici.mpr (hx_nonneg i t)) (Set.mem_Ici.mpr (hv_pos _ hk_mem).le) hf_eq
  · exact False.elim (h t.2)

/-- The semi-symmetric profile `deEqmProfile net` is a Nash equilibrium under discriminatory
effort. -/
theorem isDENashEquilibrium_deEqmProfile [DecidableEq ι] :
    IsDENashEquilibrium net (deEqmProfile net) := by
  have hsemi := hnet.semiRegular
  have hcost := hnet.cost_valid
  let cs := net.toConflictStructure
  rw [isDENashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ mem_deStrategySet_iff.mpr fun t ↦ by
    rw [deEqmProfile_apply]
    exact (deEqmEffort_pos net (ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩)).le,
    fun i y hy ↦ ?_⟩
  have hy_nonneg : ∀ t, 0 ≤ y t := mem_deStrategySet_iff.mp hy
  have hcsf := sum_csf_sub_le_of_semiSymmProfile net
    (fun k hk ↦ deEqmEffort_pos net hk) i hy_nonneg
  dsimp only at hcsf; rw [← deEqmProfile_def] at hcsf
  have hrhs :
      (∑ t : {t : τ // cs.participates i t = true},
        net.prize (cs.battleSize t.1) *
          (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
          (deriv (net.prodFn (cs.battleSize t.1)) (deEqmEffort net (cs.battleSize t.1)) /
            net.prodFn (cs.battleSize t.1) (deEqmEffort net (cs.battleSize t.1))) *
          (y t - deEqmEffort net (cs.battleSize t.1))) =
      deEqmMarginalCost net *
        (deTotalEffort cs (Function.update (deEqmProfile net) i y) i -
          deTotalEffort cs (deEqmProfile net) i) := by
    have hcongr :
        (∑ t : {t : τ // cs.participates i t = true},
          net.prize (cs.battleSize t.1) *
            (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
            (deriv (net.prodFn (cs.battleSize t.1)) (deEqmEffort net (cs.battleSize t.1)) /
              net.prodFn (cs.battleSize t.1) (deEqmEffort net (cs.battleSize t.1))) *
            (y t - deEqmEffort net (cs.battleSize t.1))) =
        ∑ t : {t : τ // cs.participates i t = true},
          deEqmMarginalCost net * (y t - deEqmProfile net i t) :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [deEqmEffort_foc net (ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩),
          deEqmProfile_apply]
    rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, deTotalEffort_apply, deTotalEffort_apply]
    congr 2; exact Finset.sum_congr rfl fun t _ ↦ by rw [Function.update_self]
  have hY_nonneg : 0 ≤ deTotalEffort cs (Function.update (deEqmProfile net) i y) i := by
    rw [deTotalEffort_apply]
    exact Finset.sum_nonneg fun t _ ↦ by rw [Function.update_self]; exact hy_nonneg t
  have hcost_le :
      deEqmMarginalCost net *
        (deTotalEffort cs (Function.update (deEqmProfile net) i y) i -
          deTotalEffort cs (deEqmProfile net) i) ≤
      net.cost (deTotalEffort cs (Function.update (deEqmProfile net) i y) i) -
        net.cost (deEqmProfile net |> fun x ↦ deTotalEffort cs x i) := by
    dsimp only
    rw [deEqmMarginalCost_apply, deTotalEffort_deEqmProfile net]
    exact deriv_mul_sub_le_sub_of_isCostFn (deEqmTotalEffort_pos net) hY_nonneg
  rw [dePayoff_apply, dePayoff_apply]
  have hdiff_sum :
      (∑ t : {t : τ // cs.participates i t = true},
        net.prize (cs.battleSize t.1) *
          csf net (Function.update (deEqmProfile net) i y) i t.1 t.2) -
      (∑ t : {t : τ // cs.participates i t = true},
        net.prize (cs.battleSize t.1) * csf net (deEqmProfile net) i t.1 t.2) =
      ∑ t : {t : τ // cs.participates i t = true},
        net.prize (cs.battleSize t.1) *
          (csf net (Function.update (deEqmProfile net) i y) i t.1 t.2 -
            csf net (deEqmProfile net) i t.1 t.2) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

private lemma battle_variational_upper_of_semiSymmProfile
    {x : DEProfile net.toConflictStructure} {v : ℕ → ℝ} (hx_nonneg : ∀ i t, 0 ≤ x i t)
    (hv_pos : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < v k) (i : ι) :
    let cs := net.toConflictStructure
    let xStar := semiSymmProfile cs v
    ∑ t : {t : τ // cs.participates i t = true}, battleGradTerm net xStar i t *
        (net.prodFn (cs.battleSize t.1) (x i t) - net.prodFn (cs.battleSize t.1) (xStar i t)) ≤
      ∑ t : {t : τ // cs.participates i t = true}, net.prize (cs.battleSize t.1) *
        (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
        (deriv (net.prodFn (cs.battleSize t.1)) (v (cs.battleSize t.1)) /
          net.prodFn (cs.battleSize t.1) (v (cs.battleSize t.1))) *
        (x i t - v (cs.battleSize t.1)) := by
  have hsemi := hnet.semiRegular
  let cs := net.toConflictStructure
  refine Finset.sum_le_sum (s := Finset.univ) fun t _ ↦ ?_
  let k := cs.battleSize t.1
  have hk_mem : k ∈ cs.battleSizes := ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩
  have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk_mem
  have hf := hnet.prodFn_weak k hk_mem
  have hvk_pos : 0 < v k := hv_pos k hk_mem
  have hu_pos : 0 < net.prodFn k (v k) := @pos_of_pos_of_isWeakContestProdFn _ hf _ hvk_pos
  have hSStar : deBattleSum net (semiSymmProfile cs v) t.1 = (k : ℝ) * net.prodFn k (v k) := by
    dsimp only [k]; rw [deBattleSum_semiSymmProfile]
  have hcoeff_eq : battleGradTerm net (semiSymmProfile cs v) i t =
      net.prize k * (((k : ℝ) - 1) / ((k : ℝ) ^ 2 * net.prodFn k (v k))) := by
    dsimp only [battleGradTerm]
    rw [hSStar, semiSymmProfile_apply]
    have hu_ne : net.prodFn k (v k) ≠ 0 := hu_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hcoeff_nn : 0 ≤ battleGradTerm net (semiSymmProfile cs v) i t := by
    rw [hcoeff_eq]
    exact mul_nonneg (hnet.prize_pos k hk_mem).le (div_nonneg (by linarith) (by positivity))
  have hmul := mul_le_mul_of_nonneg_left
    (sub_le_deriv_mul_sub_of_isWeakContestProdFn (f := net.prodFn k) hvk_pos (hx_nonneg i t))
    hcoeff_nn
  have hrhs : battleGradTerm net (semiSymmProfile cs v) i t *
        (deriv (net.prodFn k) (v k) * (x i t - v k)) =
      net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) *
        (deriv (net.prodFn k) (v k) / net.prodFn k (v k)) * (x i t - v k) := by
    rw [hcoeff_eq]
    have hu_ne : net.prodFn k (v k) ≠ 0 := hu_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    field_simp
  dsimp only [battleGradTerm] at hmul hrhs ⊢
  rw [semiSymmProfile_apply] at hmul hrhs ⊢
  exact le_trans hmul hrhs.le

private lemma deBattleSum_pos_of_ne_zero {x : DEProfile net.toConflictStructure}
    (hx_nonneg : ∀ i t, 0 ≤ x i t) (hne : ∀ t : τ, deBattleSum net x t ≠ 0) (t : τ) :
    0 < deBattleSum net x t := by
  have hsemi := hnet.semiRegular
  have hf := hnet.prodFn_weak _ (ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩)
  refine lt_of_le_of_ne ?_ (hne t).symm
  rw [deBattleSum_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with h
  · rw [← hf.map_zero]
    exact (@strictMonoOn_Ici_of_isWeakContestProdFn _ hf).monotoneOn
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hx_nonneg j ⟨t, h⟩)) (hx_nonneg j ⟨t, h⟩)
  · exact le_rfl

private lemma deBattleSum_ne_zero_of_isDENashEquilibrium [DecidableEq ι]
    {x : DEProfile net.toConflictStructure} (hx : IsDENashEquilibrium net x) (t : τ) :
    deBattleSum net x t ≠ 0 := by
  classical
  intro hzero
  have hsemi := hnet.semiRegular
  have hcost := hnet.cost_valid
  let cs := net.toConflictStructure
  have hk_mem : cs.battleSize t ∈ cs.battleSizes :=
    ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩
  have hk2 : 2 ≤ cs.battleSize t := two_le_of_mem_battleSizes hk_mem
  have hne : (cs.participants t).Nonempty := by
    rw [← Finset.card_pos, ← ConflictStructure.battleSize_apply]; omega
  obtain ⟨i, hi_mem⟩ := hne
  have ht : cs.participates i t = true := ConflictStructure.mem_participants_iff.mp hi_mem
  have hx_nonneg : ∀ j s, 0 ≤ x j s := fun j s ↦ mem_deStrategySet_iff.mp (hx.mem j) s
  have hf := hnet.prodFn_weak _ hk_mem
  have hnn : ∀ l : ι, 0 ≤ if h : cs.participates l t = true then
      net.prodFn (cs.battleSize t) (x l ⟨t, h⟩) else 0 := fun l ↦ by
    split_ifs with h
    · rw [← hf.map_zero]
      exact (@strictMonoOn_Ici_of_isWeakContestProdFn _ hf).monotoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hx_nonneg l ⟨t, h⟩)) (hx_nonneg l ⟨t, h⟩)
    · exact le_rfl
  have hall_zero : net.prodFn (cs.battleSize t) (x i ⟨t, ht⟩) = 0 := by
    rw [deBattleSum_apply] at hzero
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hnn l) |>.mp hzero i (Finset.mem_univ i)
    split_ifs at h0; exact h0
  have hxit0 : x i ⟨t, ht⟩ = 0 :=
    (@eq_zero_iff_eq_zero_of_isWeakContestProdFn _ hf _ (hx_nonneg i ⟨t, ht⟩)).mp hall_zero
  let X_i := deTotalEffort cs x i
  have hXi_nonneg : 0 ≤ X_i := Finset.sum_nonneg fun s _ ↦ hx_nonneg i s
  let tsub : {s : τ // cs.participates i s = true} := ⟨t, ht⟩
  have hdev : ∀ ε : ℝ, 0 < ε → net.prize (cs.battleSize t) * (1 - (cs.battleSize t : ℝ)⁻¹) ≤
      net.cost (X_i + 1 * ε) - net.cost X_i := fun ε hε ↦ by
    let yε : DEStrategy cs i := Function.update (x i) tsub ε
    have hyε_mem : yε ∈ deStrategySet cs i := mem_deStrategySet_iff.mpr fun s ↦ by
      dsimp only [yε]; rw [Function.update_apply]; split_ifs
      · exact hε.le
      · exact hx_nonneg i s
    have hle := hx.le hyε_mem
    rw [dePayoff_apply, dePayoff_apply] at hle
    have htot : deTotalEffort cs (Function.update x i yε) i = X_i + 1 * ε := by
      rw [deTotalEffort_apply, Finset.sum_congr rfl fun s _ ↦ by rw [Function.update_self]]
      dsimp only [yε, X_i]
      rw [deTotalEffort_apply, Finset.sum_update_of_mem (Finset.mem_univ tsub),
        ← Finset.add_sum_erase Finset.univ (x i) (Finset.mem_univ tsub), hxit0, zero_add,
        Finset.sdiff_singleton_eq_erase]; ring
    have hfε_pos : 0 < net.prodFn (cs.battleSize t) ε :=
      @pos_of_pos_of_isWeakContestProdFn _ hf _ hε
    have ht_sum : deBattleSum net (Function.update x i yε) t = net.prodFn (cs.battleSize t) ε := by
      rw [deBattleSum_update net x i yε tsub]
      dsimp only [yε]; rw [Function.update_self, hall_zero, hzero, sub_zero, add_zero]
    have hcsf_t : csf net (Function.update x i yε) i t ht = 1 := by
      rw [csf_of_deBattleSum_ne_zero ht (by rw [ht_sum]; exact hfε_pos.ne'), ht_sum,
        Function.update_self]
      dsimp only [yε]; rw [Function.update_self, div_self hfε_pos.ne']
    have hrest0 : ∑ s ∈ Finset.univ.erase tsub,
        (net.prize (cs.battleSize s.1) * csf net (Function.update x i yε) i s.1 s.2 -
          net.prize (cs.battleSize s.1) * csf net x i s.1 s.2) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hys : yε s = x i s := Function.update_of_ne (Finset.ne_of_mem_erase hs) ε (x i)
        have hbs : deBattleSum net (Function.update x i yε) s.1 = deBattleSum net x s.1 := by
          rw [deBattleSum_update net x i yε s, hys]; ring
        have hcsf_eq : csf net (Function.update x i yε) i s.1 s.2 = csf net x i s.1 s.2 := by
          rw [csf_apply, csf_apply, hbs]; split_ifs
          · rfl
          · congr 1; rw [Function.update_self]; exact congrArg (net.prodFn _) hys
        rw [hcsf_eq, sub_self]
    have hsum_diff :
        (∑ s : {s : τ // cs.participates i s = true},
          net.prize (cs.battleSize s.1) * csf net (Function.update x i yε) i s.1 s.2) -
        (∑ s : {s : τ // cs.participates i s = true},
          net.prize (cs.battleSize s.1) * csf net x i s.1 s.2) =
        net.prize (cs.battleSize t) * (1 - (cs.battleSize t : ℝ)⁻¹) := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tsub),
        hrest0, add_zero, hcsf_t, csf_of_deBattleSum_eq_zero ht hzero]; ring
    rw [htot] at hle; linarith
  have hle0 : net.prize (cs.battleSize t) * (1 - (cs.battleSize t : ℝ)⁻¹) ≤ 0 :=
    ge_of_tendsto (@tendsto_cost_add_nhdsGT net.cost hcost X_i hXi_nonneg 1 one_pos)
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hdev ε hε)
  have hk2_r : (2 : ℝ) ≤ (cs.battleSize t : ℝ) := by exact_mod_cast hk2
  have hfac_pos : 0 < 1 - (cs.battleSize t : ℝ)⁻¹ := by
    have : (cs.battleSize t : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk2_r
    linarith
  linarith [mul_pos (hnet.prize_pos _ hk_mem) hfac_pos]

/-- Uniqueness of the discriminatory-effort Nash equilibrium: every DE Nash equilibrium coincides
with `deEqmProfile net`. -/
theorem eq_deEqmProfile_of_isDENashEquilibrium [DecidableEq ι]
    {x : DEProfile net.toConflictStructure} (hx : IsDENashEquilibrium net x) :
    x = deEqmProfile net := by
  have hsemi := hnet.semiRegular
  let cs := net.toConflictStructure
  have hx_nonneg : ∀ i t, 0 ≤ x i t := fun i t ↦ mem_deStrategySet_iff.mp (hx.mem i) t
  have hS_pos : ∀ t : τ, 0 < deBattleSum net x t :=
    deBattleSum_pos_of_ne_zero net hx_nonneg
      (deBattleSum_ne_zero_of_isDENashEquilibrium net hx)
  have hxStar_pos : ∀ i (t : {t : τ // cs.participates i t = true}),
      0 < deEqmProfile net i t := fun i t ↦ by
    rw [deEqmProfile_apply]
    exact deEqmEffort_pos net (ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩)
  refine deProfile_eq_of_battle_variational_le net hx_nonneg (fun k hk ↦ deEqmEffort_pos net hk)
    hS_pos (fun i ↦ battle_variational_ineq_of_convex_comb net hx_nonneg hxStar_pos hS_pos i
      fun s hs ↦ hx.le (mem_deStrategySet_iff.mpr fun t ↦
        add_nonneg (mul_nonneg (by linarith [hs.2]) (hx_nonneg i t))
          (mul_nonneg hs.1.le (hxStar_pos i t).le)))
    (fun i ↦ ?_)
  have hup := battle_variational_upper_of_semiSymmProfile net hx_nonneg
    (fun k hk ↦ deEqmEffort_pos net hk) i
  dsimp only at hup
  rw [← deEqmProfile_def] at hup
  have hrhs_sum :
      (∑ t : {t : τ // cs.participates i t = true},
        net.prize (cs.battleSize t.1) *
          (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
          (deriv (net.prodFn (cs.battleSize t.1)) (deEqmEffort net (cs.battleSize t.1)) /
            net.prodFn (cs.battleSize t.1) (deEqmEffort net (cs.battleSize t.1))) *
          (x i t - deEqmEffort net (cs.battleSize t.1))) =
      derivWithin net.cost (Set.Ici 0) (deTotalEffort cs (deEqmProfile net) i) *
        (deTotalEffort cs x i - deTotalEffort cs (deEqmProfile net) i) := by
    have hcongr :
        (∑ t : {t : τ // cs.participates i t = true},
          net.prize (cs.battleSize t.1) *
            (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
            (deriv (net.prodFn (cs.battleSize t.1)) (deEqmEffort net (cs.battleSize t.1)) /
              net.prodFn (cs.battleSize t.1) (deEqmEffort net (cs.battleSize t.1))) *
            (x i t - deEqmEffort net (cs.battleSize t.1))) =
        ∑ t : {t : τ // cs.participates i t = true},
          deEqmMarginalCost net * (x i t - deEqmProfile net i t) :=
      Finset.sum_congr rfl fun t _ ↦ by
        rw [deEqmEffort_foc net (ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩),
          deEqmProfile_apply]
    rw [hcongr, ← Finset.mul_sum, Finset.sum_sub_distrib, ← deTotalEffort_apply,
      ← deTotalEffort_apply, deTotalEffort_deEqmProfile net, deEqmMarginalCost_apply,
      derivWithin_cost_eq_deriv (deEqmTotalEffort_pos net)]
  dsimp only; rw [← deEqmProfile_def]; linarith

/-- Equivalence characterization of discriminatory-effort Nash equilibria: a profile $\bm{x}$ is
a DE Nash equilibrium if and only if $\bm{x} = \bm{x}^*$. -/
theorem isDENashEquilibrium_iff_eq_deEqmProfile [DecidableEq ι]
    {x : DEProfile net.toConflictStructure} : IsDENashEquilibrium net x ↔ x = deEqmProfile net :=
  ⟨eq_deEqmProfile_of_isDENashEquilibrium net, fun h ↦ h ▸ isDENashEquilibrium_deEqmProfile net⟩

/-- Existence and uniqueness of the discriminatory-effort Nash equilibrium. -/
theorem existsUnique_isDENashEquilibrium [DecidableEq ι] :
    ∃! x : DEProfile net.toConflictStructure, IsDENashEquilibrium net x :=
  ⟨deEqmProfile net, isDENashEquilibrium_deEqmProfile net,
    fun _ hx ↦ eq_deEqmProfile_of_isDENashEquilibrium net hx⟩

end DEProperties

end DiscriminatoryEffortEquilibrium

section PrizeRealization

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- Inverse prize vector $(\hat{v}_k)$ realizing an interior semi-symmetric effort vector
$(\hat{x}_k)_{k \in \mathcal{K}}$ as the unique discriminatory-effort equilibrium:
$\hat{v}_k = \frac{k^2}{k-1} h_k(\hat{x}_k) C'(\sum_\ell d_\ell \hat{x}_\ell)$. -/
noncomputable def realizePrizes (net : SemiSymmetricNetwork ι τ) (xHat : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) * invSemiElast (net.prodFn k) (xHat k) *
    deriv net.cost (∑ l ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg l : ℝ) * xHat l)

/-- Definitional equality for `realizePrizes`. -/
theorem realizePrizes_def (net : SemiSymmetricNetwork ι τ) (xHat : ℕ → ℝ) (k : ℕ) :
    realizePrizes net xHat k = ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
      invSemiElast (net.prodFn k) (xHat k) * deriv net.cost
        (∑ l ∈ net.toConflictStructure.battleSizes, (net.toConflictStructure.deg l : ℝ) * xHat l) :=
  rfl

/-- Evaluation lemma for `realizePrizes`. -/
@[simp, grind =]
theorem realizePrizes_apply {net : SemiSymmetricNetwork ι τ} {xHat : ℕ → ℝ} {k : ℕ} :
    realizePrizes net xHat k = ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
      invSemiElast (net.prodFn k) (xHat k) * deriv net.cost
        (∑ l ∈ net.toConflictStructure.battleSizes, (net.toConflictStructure.deg l : ℝ) * xHat l) :=
  rfl

/-- Positivity of the realized prizes $\hat{v}_k > 0$ on $k \in \mathcal{K}$ whenever
$\hat{x}_k > 0$ for all $k \in \mathcal{K}$. -/
theorem realizePrizes_pos (net : SemiSymmetricNetwork ι τ) [hnet : IsWeakSemiSymmetricNetwork net]
    {xHat : ℕ → ℝ} (hxHat : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < xHat k) :
    ∀ k ∈ net.toConflictStructure.battleSizes, 0 < realizePrizes net xHat k := fun k hk ↦ by
  have hsemi := hnet.semiRegular; have hcost := hnet.cost_valid
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk
  have hf := hnet.prodFn_weak k hk
  obtain ⟨l₀, hl₀⟩ := battleSizes_nonempty (cs := net.toConflictStructure)
  have hdeg : (1 : ℝ) ≤ (net.toConflictStructure.deg l₀ : ℝ) := by
    exact_mod_cast mem_battleSizes_iff_deg_pos.mp hl₀
  have htot_pos : 0 < ∑ l ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg l : ℝ) * xHat l :=
    lt_of_lt_of_le (mul_pos (by linarith) (hxHat l₀ hl₀))
      (Finset.single_le_sum (f := fun l ↦ (net.toConflictStructure.deg l : ℝ) * xHat l)
        (fun l hl ↦ mul_nonneg (Nat.cast_nonneg _) (hxHat l hl).le) hl₀)
  rw [realizePrizes_apply]
  exact mul_pos (mul_pos (div_pos (sq_pos_of_pos (by linarith)) (by linarith))
    (@invSemiElast_pos _ hf _ (hxHat k hk))) (deriv_cost_pos htot_pos)

/-- Replacing the prizes of a weak semi-symmetric network with `realizePrizes net xHat` yields a
valid weak semi-symmetric network. -/
theorem isWeakSemiSymmetricNetwork_with_realizePrizes (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] {xHat : ℕ → ℝ}
    (hxHat : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < xHat k) :
    IsWeakSemiSymmetricNetwork { net with prize := realizePrizes net xHat } where
  semiRegular := hnet.semiRegular; prodFn_weak := hnet.prodFn_weak
  prize_pos := realizePrizes_pos net hxHat; cost_valid := hnet.cost_valid

/-- Replacing the prizes of a semi-symmetric network with `realizePrizes net xHat` yields a valid
semi-symmetric network. -/
theorem isSemiSymmetricNetwork_with_realizePrizes (net : SemiSymmetricNetwork ι τ)
    [hnet : IsSemiSymmetricNetwork net] {xHat : ℕ → ℝ}
    (hxHat : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < xHat k) :
    IsSemiSymmetricNetwork { net with prize := realizePrizes net xHat } where
  semiRegular := hnet.semiRegular; prodFn_valid := hnet.prodFn_valid
  prize_pos := realizePrizes_pos net hxHat; cost_valid := hnet.cost_valid

/-- Under the realized prizes `realizePrizes net xHat`, the discriminatory-effort equilibrium effort
for every realized battle size $k \in \mathcal{K}$ is $\hat{x}_k$. -/
theorem deEqmEffort_with_realizePrizes (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] {xHat : ℕ → ℝ}
    (hxHat : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < xHat k) :
    ∀ ⦃k : ℕ⦄, k ∈ net.toConflictStructure.battleSizes →
      deEqmEffort { net with prize := realizePrizes net xHat } k = xHat k := fun k hk ↦ by
  have hsemi := hnet.semiRegular
  refine (@deEqmEffort_unique ι τ _ _ { net with prize := realizePrizes net xHat }
    (isWeakSemiSymmetricNetwork_with_realizePrizes net hxHat) xHat hxHat (fun l hl ↦ ?_) k hk).symm
  change realizePrizes net xHat l * (((l : ℝ) - 1) / (l : ℝ) ^ 2) /
      invSemiElast (net.prodFn l) (xHat l) =
    deriv net.cost (∑ m ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg m : ℝ) * xHat m)
  have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hl
  have hf := hnet.prodFn_weak l hl
  have hh_ne : invSemiElast (net.prodFn l) (xHat l) ≠ 0 :=
    (@invSemiElast_pos _ hf _ (hxHat l hl)).ne'
  have hl_ne : (l : ℝ) ≠ 0 := by linarith
  have hlm1_ne : (l : ℝ) - 1 ≠ 0 := by linarith
  rw [realizePrizes_apply]; field_simp

/-- Under the realized prizes `realizePrizes net xHat`, the semi-symmetric profile induced by
$\hat{x}$ is a discriminatory-effort Nash equilibrium. -/
theorem isDENashEquilibrium_with_realizePrizes (net : SemiSymmetricNetwork ι τ)
    [IsWeakSemiSymmetricNetwork net] [DecidableEq ι] {xHat : ℕ → ℝ}
    (hxHat : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < xHat k) :
    IsDENashEquilibrium { net with prize := realizePrizes net xHat }
      (semiSymmProfile net.toConflictStructure xHat) := by
  have := isWeakSemiSymmetricNetwork_with_realizePrizes net hxHat
  rw [isDENashEquilibrium_iff_eq_deEqmProfile]; ext i t
  rw [semiSymmProfile_apply, deEqmProfile_apply]
  exact (deEqmEffort_with_realizePrizes net hxHat
    (ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩)).symm

/-- Under the realized prizes `realizePrizes net xHat`, the semi-symmetric profile induced by
$\hat{x}$ is the unique discriminatory-effort Nash equilibrium. -/
theorem isDENashEquilibrium_with_realizePrizes_iff (net : SemiSymmetricNetwork ι τ)
    [IsWeakSemiSymmetricNetwork net] [DecidableEq ι] {xHat : ℕ → ℝ}
    (hxHat : ∀ k ∈ net.toConflictStructure.battleSizes, 0 < xHat k)
    {x : DEProfile net.toConflictStructure} :
    IsDENashEquilibrium { net with prize := realizePrizes net xHat } x ↔
      x = semiSymmProfile net.toConflictStructure xHat := by
  have := isWeakSemiSymmetricNetwork_with_realizePrizes net hxHat
  rw [isDENashEquilibrium_iff_eq_deEqmProfile]; refine iff_of_eq (congrArg (x = ·) ?_)
  ext i t; rw [deEqmProfile_apply, semiSymmProfile_apply]
  exact deEqmEffort_with_realizePrizes net hxHat
    (ConflictStructure.mem_battleSizes_iff.mpr ⟨t.1, rfl⟩)

end PrizeRealization

end Papers.arxiv_2302_09861
