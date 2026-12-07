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
# Existence and Uniqueness of Uniform-Effort Equilibria

This module proves existence, uniqueness, and first-order characterization of pure Nash equilibria
under uniform effort (UE) for weak semi-symmetric conflict networks in Lean with standard axioms.

## Main declarations

- **Aggregate degree and weighted prize sum**: `totalDeg`, `totalDeg_pos`, `ueWeightedPrizeSum`,
  `ueWeightedPrizeSum_pos`.
- **Uniform-effort equilibrium**: `existsUnique_ueEqm_effort`, `ueEqmEffort`, `ueEqmEffort_spec`,
  `ueEqmEffort_pos`, `ueEqmTotalEffort`, `ueEqmTotalEffort_pos`, `ueEqmTotalEffort_eq`,
  `ueEqmMarginalCost`, `ueEqmMarginalCost_pos`, `ueEqmProfile`, `ueEqmEffort_invSemiElast_foc`,
  `ueEqmEffort_foc`, `ueEqmEffort_foc_common`, `ueEqmEffort_invSemiElast_foc_common`,
  `ueEqmEffort_unique`, `ueEqmPayoff_eq`, `deTotalEffort_ueEmbed`,
  `isUENashEquilibrium_ueEqmProfile`, `eq_ueEqmProfile_of_isUENashEquilibrium`,
  `isUENashEquilibrium_iff_eq_ueEqmProfile`, `existsUnique_isUENashEquilibrium`.

## Source correspondence

Anchored to `2023_0219_DeUe.tex` (`arXiv:2302.09861v2`):

- `\label{prop:ue-eqm}`, `\label{eq:ue-MC}`: `existsUnique_ueEqm_effort`,
  `ueEqmEffort`, `ueEqmTotalEffort`, `ueEqmMarginalCost`, `ueEqmProfile`, `ueEqmEffort_foc`,
  `ueEqmEffort_foc_common`, `ueEqmEffort_invSemiElast_foc_common`, `ueEqmPayoff_eq`,
  `isUENashEquilibrium_ueEqmProfile`, `eq_ueEqmProfile_of_isUENashEquilibrium`,
  `existsUnique_isUENashEquilibrium`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_09861

section NetworkAggregates

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- Total degree $\sum_{k \in \mathcal{K}} d_k$ of battles attended by each player in a
semi-regular conflict structure. -/
noncomputable def totalDeg (cs : ConflictStructure ι τ) : ℝ :=
  ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ)

/-- Definitional equality for `totalDeg`. -/
theorem totalDeg_def (cs : ConflictStructure ι τ) :
    totalDeg cs = ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) :=
  rfl

/-- Evaluation lemma for `totalDeg`. -/
@[simp, grind =]
theorem totalDeg_apply {cs : ConflictStructure ι τ} :
    totalDeg cs = ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) :=
  rfl

/-- Positivity of total degree $\sum_{k \in \mathcal{K}} d_k > 0$ for any semi-regular conflict
structure. -/
theorem totalDeg_pos (cs : ConflictStructure ι τ) [IsSemiRegular cs] :
    0 < totalDeg cs := by
  have h1 : (1 : ℝ) ≤ ∑ k ∈ cs.battleSizes, (cs.deg k : ℝ) := by
    exact_mod_cast one_le_sum_deg (cs := cs)
  rw [totalDeg_apply]
  linarith

/-- Degree-weighted prize factor $\sum_{k \in \mathcal{K}} d_k v_k \frac{k - 1}{k^2}$ appearing
in the uniform-effort first-order condition. -/
noncomputable def ueWeightedPrizeSum (net : SemiSymmetricNetwork ι τ) : ℝ :=
  ∑ k ∈ net.toConflictStructure.battleSizes,
    (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2)

/-- Definitional equality for `ueWeightedPrizeSum`. -/
theorem ueWeightedPrizeSum_def (net : SemiSymmetricNetwork ι τ) :
    ueWeightedPrizeSum net =
      ∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) :=
  rfl

/-- Evaluation lemma for `ueWeightedPrizeSum`. -/
@[simp, grind =]
theorem ueWeightedPrizeSum_apply {net : SemiSymmetricNetwork ι τ} :
    ueWeightedPrizeSum net =
      ∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) :=
  rfl

/-- Positivity of `ueWeightedPrizeSum net` for any weak semi-symmetric conflict network. -/
theorem ueWeightedPrizeSum_pos (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] :
    0 < ueWeightedPrizeSum net := by
  have hsemi := hnet.semiRegular
  let cs := net.toConflictStructure
  have hterm_nonneg : ∀ k ∈ cs.battleSizes,
      0 ≤ (cs.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) := fun k hk ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hnet.prize_pos k hk).le)
      (div_nonneg (by linarith) (sq_nonneg _))
  obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
  have hdeg : (1 : ℝ) ≤ (cs.deg k₀ : ℝ) := by exact_mod_cast mem_battleSizes_iff_deg_pos.mp hk₀
  have hk0_2 : (2 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk₀
  have hk0_pos : 0 < (cs.deg k₀ : ℝ) * net.prize k₀ * (((k₀ : ℝ) - 1) / (k₀ : ℝ) ^ 2) :=
    mul_pos (mul_pos (by linarith) (hnet.prize_pos k₀ hk₀))
      (div_pos (by linarith) (sq_pos_of_pos (by linarith)))
  rw [ueWeightedPrizeSum_apply]
  exact lt_of_lt_of_le hk0_pos (Finset.single_le_sum hterm_nonneg hk₀)

end NetworkAggregates

section AnalyticPreliminaries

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

private lemma monotoneOn_deriv_cost_Ioi {C : ℝ → ℝ} [hC : IsCostFn C] :
    MonotoneOn (deriv C) (Set.Ioi 0) := fun μ₁ hμ₁ μ₂ hμ₂ hle ↦ by
  rw [← derivWithin_cost_eq_deriv hμ₁, ← derivWithin_cost_eq_deriv hμ₂]
  exact monotoneOn_derivWithin_cost (Set.Ioi_subset_Ici_self hμ₁)
    (Set.Ioi_subset_Ici_self hμ₂) hle

private lemma continuousOn_deriv_cost_Ioi {C : ℝ → ℝ} [hC : IsCostFn C] :
    ContinuousOn (deriv C) (Set.Ioi 0) :=
  ((continuousOn_derivWithin_cost (C := C)).mono Set.Ioi_subset_Ici_self).congr
    fun _ hμ ↦ (derivWithin_cost_eq_deriv hμ).symm

private lemma sum_continuousOn_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | cons i s his ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {l : Filter ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.cons_induction with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | cons i s his ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_scaled_inv_invSemiElast_zero {f : ℝ → ℝ} [IsWeakContestProdFn f]
    {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x ↦ c / invSemiElast f x) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have h_nhds : Filter.Tendsto (invSemiElast f)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_invSemiElast_nhdsWithin_zero, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using invSemiElast_pos hx
  simpa only [Function.comp_apply, div_eq_mul_inv] using
    (tendsto_inv_nhdsGT_zero.comp h_nhds).const_mul_atTop hc

private lemma tendsto_scaled_inv_invSemiElast_atTop {f : ℝ → ℝ} [IsWeakContestProdFn f]
    {c : ℝ} :
    Filter.Tendsto (fun x ↦ c / invSemiElast f x) Filter.atTop (nhds 0) := by
  simpa only [Function.comp_apply, mul_zero, div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp tendsto_invSemiElast_atTop).const_mul c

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

end AnalyticPreliminaries

section UniformEffortEquilibrium

variable {ι τ : Type*} [Fintype ι] [Fintype τ]

/-- Existence and uniqueness of the positive scalar effort $x^u > 0$ solving the uniform-effort
first-order condition. -/
theorem existsUnique_ueEqm_effort (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] :
    ∃! x : ℝ, 0 < x ∧
      (∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
          invSemiElast (net.prodFn k) x) =
        deriv net.cost (totalDeg net.toConflictStructure * x) *
          totalDeg net.toConflictStructure := by
  have hsemi := hnet.semiRegular
  have hcost := hnet.cost_valid
  let cs := net.toConflictStructure
  let D := totalDeg cs
  have hD_pos : 0 < D := totalDeg_pos cs
  let c : ℕ → ℝ := fun k ↦ (cs.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2)
  have hc_pos : ∀ k ∈ cs.battleSizes, 0 < c k := fun k hk ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast two_le_of_mem_battleSizes hk
    have hdeg : (1 : ℝ) ≤ (cs.deg k : ℝ) := by exact_mod_cast mem_battleSizes_iff_deg_pos.mp hk
    exact mul_pos (mul_pos (by linarith) (hnet.prize_pos k hk))
      (div_pos (by linarith) (sq_pos_of_pos (by linarith)))
  let lhs : ℝ → ℝ := fun x ↦ ∑ k ∈ cs.battleSizes, c k / invSemiElast (net.prodFn k) x
  let rhs : ℝ → ℝ := fun x ↦ deriv net.cost (D * x) * D
  let φ : ℝ → ℝ := fun x ↦ lhs x - rhs x
  have hlhs_anti : StrictAntiOn lhs (Set.Ioi 0) := fun x hx y hy hxy ↦
    Finset.sum_lt_sum_of_nonempty battleSizes_nonempty fun k hk ↦
      have := hnet.prodFn_weak k hk
      div_lt_div_of_pos_left (hc_pos k hk) (invSemiElast_pos hx)
        (strictMonoOn_invSemiElast hx hy hxy)
  have hrhs_mono : MonotoneOn rhs (Set.Ioi 0) := fun x hx y hy hle ↦
    mul_le_mul_of_nonneg_right
      (monotoneOn_deriv_cost_Ioi (mul_pos hD_pos hx) (mul_pos hD_pos hy)
        (mul_le_mul_of_nonneg_left hle hD_pos.le)) hD_pos.le
  have hφ_anti : StrictAntiOn φ (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have h1 := hlhs_anti hx hy hxy
    have h2 := hrhs_mono hx hy hxy.le
    dsimp only [φ]; linarith
  have hlhs_cont : ContinuousOn lhs (Set.Ioi 0) :=
    sum_continuousOn_aux cs.battleSizes fun k hk ↦
      have := hnet.prodFn_weak k hk
      continuousOn_const.div continuousOn_invSemiElast fun x hx ↦ (invSemiElast_pos hx).ne'
  have hrhs_cont : ContinuousOn rhs (Set.Ioi 0) :=
    (continuousOn_deriv_cost_Ioi.comp (continuousOn_const.mul continuousOn_id)
      fun x hx ↦ mul_pos hD_pos hx).mul continuousOn_const
  have hφ_cont : ContinuousOn φ (Set.Ioi 0) := hlhs_cont.sub hrhs_cont
  obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
  have htend0_k0 : Filter.Tendsto (fun x ↦ c k₀ / invSemiElast (net.prodFn k₀) x)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    have := hnet.prodFn_weak k₀ hk₀
    tendsto_scaled_inv_invSemiElast_zero (hc_pos k₀ hk₀)
  obtain ⟨a, ⟨ha_gt, ha_lt1⟩, ha_pos⟩ :=
    (((htend0_k0.eventually (Filter.eventually_gt_atTop (rhs 1))).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))).and self_mem_nhdsWithin).exists
  have hφa_pos : 0 < φ a := by
    have hk0_le_lhs : c k₀ / invSemiElast (net.prodFn k₀) a ≤ lhs a :=
      Finset.single_le_sum (f := fun k ↦ c k / invSemiElast (net.prodFn k) a)
        (fun k hk ↦ have := hnet.prodFn_weak k hk
          div_nonneg (hc_pos k hk).le (invSemiElast_pos ha_pos).le) hk₀
    have hrhs_le : rhs a ≤ rhs 1 :=
      hrhs_mono ha_pos (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Iio.mp ha_lt1).le
    dsimp only [φ]; linarith
  have htendTop_lhs : Filter.Tendsto lhs Filter.atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum_aux cs.battleSizes fun k hk ↦
        have := hnet.prodFn_weak k hk
        tendsto_scaled_inv_invSemiElast_atTop
  have hrhs1_pos : 0 < rhs 1 :=
    mul_pos (deriv_cost_pos (mul_pos hD_pos zero_lt_one)) hD_pos
  obtain ⟨b, hb_gt, hb_lt⟩ :=
    ((Filter.eventually_gt_atTop (max a 1)).and
      (htendTop_lhs.eventually (Iio_mem_nhds hrhs1_pos))).exists
  have hab : a < b := lt_of_le_of_lt (le_max_left a 1) hb_gt
  have hb_gt1 : (1 : ℝ) < b := lt_of_le_of_lt (le_max_right a 1) hb_gt
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hφb_neg : φ b < 0 := by
    have hrhs_ge : rhs 1 ≤ rhs b := hrhs_mono (Set.mem_Ioi.mpr zero_lt_one) hb_pos hb_gt1.le
    dsimp only [φ]; linarith
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab.le
    (hφ_cont.mono fun z hz ↦ lt_of_lt_of_le ha_pos hz.1) ⟨hφb_neg.le, hφa_pos.le⟩
  have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx_mem.1
  have hxfoc : lhs x = rhs x := sub_eq_zero.mp hx_eq
  exact ⟨x, ⟨hx_pos, hxfoc⟩, fun z ⟨hz_pos, hzfoc⟩ ↦
    hφ_anti.injOn hz_pos hx_pos ((sub_eq_zero.mpr hzfoc).trans hx_eq.symm)⟩

/-- Unique positive uniform-effort equilibrium effort level $x^u > 0$ when `net` is a valid weak
semi-symmetric conflict network, and $0$ otherwise. -/
noncomputable def ueEqmEffort (net : SemiSymmetricNetwork ι τ) : ℝ :=
  let _ := Classical.propDecidable (IsWeakSemiSymmetricNetwork net)
  if h : IsWeakSemiSymmetricNetwork net then
    Classical.choose (@existsUnique_ueEqm_effort ι τ _ _ net h).exists else 0

/-- Definitional equality for `ueEqmEffort`. -/
theorem ueEqmEffort_def (net : SemiSymmetricNetwork ι τ) :
    ueEqmEffort net =
      let _ := Classical.propDecidable (IsWeakSemiSymmetricNetwork net)
      if h : IsWeakSemiSymmetricNetwork net then
        Classical.choose (@existsUnique_ueEqm_effort ι τ _ _ net h).exists else 0 :=
  rfl

/-- Characterization of `ueEqmEffort` under `IsWeakSemiSymmetricNetwork`. -/
theorem ueEqmEffort_spec (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] :
    0 < ueEqmEffort net ∧
      (∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
          invSemiElast (net.prodFn k) (ueEqmEffort net)) =
        deriv net.cost (totalDeg net.toConflictStructure * ueEqmEffort net) *
          totalDeg net.toConflictStructure := by
  rw [ueEqmEffort_def]; split_ifs
  exact Classical.choose_spec (@existsUnique_ueEqm_effort ι τ _ _ net hnet).exists

/-- Positivity of the uniform-effort equilibrium effort $x^u > 0$. -/
theorem ueEqmEffort_pos (net : SemiSymmetricNetwork ι τ) [IsWeakSemiSymmetricNetwork net] :
    0 < ueEqmEffort net :=
  (ueEqmEffort_spec net).1

/-- Equilibrium total effort $\mu^u = \left(\sum_{\ell \in \mathcal{K}} d_\ell\right) x^u$ of each
player under uniform effort. -/
noncomputable def ueEqmTotalEffort (net : SemiSymmetricNetwork ι τ) : ℝ :=
  totalDeg net.toConflictStructure * ueEqmEffort net

/-- Definitional equality for `ueEqmTotalEffort`. -/
theorem ueEqmTotalEffort_def (net : SemiSymmetricNetwork ι τ) :
    ueEqmTotalEffort net = totalDeg net.toConflictStructure * ueEqmEffort net :=
  rfl

/-- Evaluation lemma for `ueEqmTotalEffort`. -/
@[simp, grind =]
theorem ueEqmTotalEffort_apply {net : SemiSymmetricNetwork ι τ} :
    ueEqmTotalEffort net = totalDeg net.toConflictStructure * ueEqmEffort net :=
  rfl

/-- Positivity of uniform-effort equilibrium total effort $\mu^u > 0$. -/
theorem ueEqmTotalEffort_pos (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] :
    0 < ueEqmTotalEffort net := by
  have hsemi := hnet.semiRegular
  rw [ueEqmTotalEffort_apply]
  exact mul_pos (totalDeg_pos net.toConflictStructure) (ueEqmEffort_pos net)

/-- Decomposition of uniform-effort equilibrium total effort as
$\mu^u = \sum_{k \in \mathcal{K}} d_k x^u$. -/
theorem ueEqmTotalEffort_eq (net : SemiSymmetricNetwork ι τ) :
    ueEqmTotalEffort net =
      ∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * ueEqmEffort net := by
  rw [ueEqmTotalEffort_apply, totalDeg_apply, Finset.sum_mul]

/-- Equilibrium marginal cost
$\lambda^u = C'(\mu^u) \sum_{\ell \in \mathcal{K}} d_\ell$ under uniform effort. -/
noncomputable def ueEqmMarginalCost (net : SemiSymmetricNetwork ι τ) : ℝ :=
  deriv net.cost (ueEqmTotalEffort net) * totalDeg net.toConflictStructure

/-- Definitional equality for `ueEqmMarginalCost`. -/
theorem ueEqmMarginalCost_def (net : SemiSymmetricNetwork ι τ) :
    ueEqmMarginalCost net =
      deriv net.cost (ueEqmTotalEffort net) * totalDeg net.toConflictStructure :=
  rfl

/-- Evaluation lemma for `ueEqmMarginalCost`. -/
@[simp, grind =]
theorem ueEqmMarginalCost_apply {net : SemiSymmetricNetwork ι τ} :
    ueEqmMarginalCost net =
      deriv net.cost (ueEqmTotalEffort net) * totalDeg net.toConflictStructure :=
  rfl

/-- Positivity of uniform-effort equilibrium marginal cost $\lambda^u > 0$. -/
theorem ueEqmMarginalCost_pos (net : SemiSymmetricNetwork ι τ)
    [hnet : IsWeakSemiSymmetricNetwork net] :
    0 < ueEqmMarginalCost net := by
  have hsemi := hnet.semiRegular; have hcost := hnet.cost_valid
  rw [ueEqmMarginalCost_apply]
  exact mul_pos (deriv_cost_pos (ueEqmTotalEffort_pos net)) (totalDeg_pos net.toConflictStructure)

/-- Symmetric uniform-effort equilibrium strategy profile $\bm{x}^u = (x^u, \dots, x^u)$. -/
noncomputable def ueEqmProfile (net : SemiSymmetricNetwork ι τ) : ι → ℝ :=
  fun _ ↦ ueEqmEffort net

/-- Definitional equality for `ueEqmProfile`. -/
theorem ueEqmProfile_def (net : SemiSymmetricNetwork ι τ) :
    ueEqmProfile net = fun _ ↦ ueEqmEffort net :=
  rfl

/-- Pointwise evaluation of `ueEqmProfile`. -/
@[simp, grind =]
theorem ueEqmProfile_apply {net : SemiSymmetricNetwork ι τ} {i : ι} :
    ueEqmProfile net i = ueEqmEffort net :=
  rfl

section UEProperties

variable (net : SemiSymmetricNetwork ι τ) [hnet : IsWeakSemiSymmetricNetwork net]

/-- Inverse semi-elasticity first-order condition for uniform-effort equilibrium:
$\sum_{k \in \mathcal{K}} d_k v_k \frac{k - 1}{k^2} / h_k(x^u) = \lambda^u$. -/
theorem ueEqmEffort_invSemiElast_foc :
    (∑ k ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
        invSemiElast (net.prodFn k) (ueEqmEffort net)) =
      ueEqmMarginalCost net := by
  rw [ueEqmMarginalCost_apply, ueEqmTotalEffort_apply]
  exact (ueEqmEffort_spec net).2

/-- First-order condition for uniform-effort equilibrium:
$\sum_{k \in \mathcal{K}} d_k v_k \frac{k - 1}{k^2} \frac{f_k'(x^u)}{f_k(x^u)} = \lambda^u$. -/
theorem ueEqmEffort_foc :
    (∑ k ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) *
        (deriv (net.prodFn k) (ueEqmEffort net) / net.prodFn k (ueEqmEffort net))) =
      ueEqmMarginalCost net := by
  rw [← ueEqmEffort_invSemiElast_foc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [invSemiElast_apply, div_div_eq_mul_div, mul_div_assoc']

/-- First-order condition for uniform-effort equilibrium under a common contest production
function $f$. -/
theorem ueEqmEffort_foc_common (cs : ConflictStructure ι τ) (f : ℝ → ℝ) (v : ℕ → ℝ) (C : ℝ → ℝ)
    [IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)] :
    ueWeightedPrizeSum (SemiSymmetricNetwork.ofCommon cs f v C) *
        (deriv f (ueEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C)) /
          f (ueEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C))) =
      ueEqmMarginalCost (SemiSymmetricNetwork.ofCommon cs f v C) := by
  have hfoc := ueEqmEffort_foc (net := SemiSymmetricNetwork.ofCommon cs f v C)
  simpa only [SemiSymmetricNetwork.ofCommon_prodFn, ueWeightedPrizeSum_apply,
    Finset.sum_mul] using hfoc

/-- Inverse semi-elasticity first-order condition for uniform-effort equilibrium under a common
contest production function $f$. -/
theorem ueEqmEffort_invSemiElast_foc_common (cs : ConflictStructure ι τ) (f : ℝ → ℝ)
    (v : ℕ → ℝ) (C : ℝ → ℝ)
    [hnet : IsWeakSemiSymmetricNetwork (SemiSymmetricNetwork.ofCommon cs f v C)] :
    ueWeightedPrizeSum (SemiSymmetricNetwork.ofCommon cs f v C) /
        ueEqmMarginalCost (SemiSymmetricNetwork.ofCommon cs f v C) =
      invSemiElast f (ueEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C)) := by
  have hsemi : IsSemiRegular cs := hnet.semiRegular
  obtain ⟨k₀, hk₀⟩ := battleSizes_nonempty (cs := cs)
  have hf : IsWeakContestProdFn f := by
    simpa only [SemiSymmetricNetwork.ofCommon_prodFn] using hnet.prodFn_weak k₀ hk₀
  have hh_pos : 0 < invSemiElast f (ueEqmEffort (SemiSymmetricNetwork.ofCommon cs f v C)) :=
    @invSemiElast_pos _ hf _ (ueEqmEffort_pos _)
  have hmc_pos : 0 < ueEqmMarginalCost (SemiSymmetricNetwork.ofCommon cs f v C) :=
    ueEqmMarginalCost_pos _
  have hfoc := ueEqmEffort_invSemiElast_foc (net := SemiSymmetricNetwork.ofCommon cs f v C)
  simp only [SemiSymmetricNetwork.ofCommon_prodFn, ← Finset.sum_div,
    ← ueWeightedPrizeSum_apply] at hfoc
  rw [div_eq_iff hh_pos.ne'] at hfoc
  rw [div_eq_iff hmc_pos.ne']
  linarith

/-- Uniqueness of positive solutions to the uniform-effort first-order condition: any $x > 0$
solving the UE FOC equals `ueEqmEffort net`. -/
theorem ueEqmEffort_unique {x : ℝ} (hx : 0 < x)
    (hfoc : (∑ k ∈ net.toConflictStructure.battleSizes,
      (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) /
        invSemiElast (net.prodFn k) x) =
      deriv net.cost (totalDeg net.toConflictStructure * x) *
        totalDeg net.toConflictStructure) :
    x = ueEqmEffort net :=
  (existsUnique_ueEqm_effort net).unique ⟨hx, hfoc⟩ (ueEqmEffort_spec net)

/-- Equilibrium payoff of each player under uniform effort:
$\Pi_i^u(\bm{x}^u) = \sum_{k \in \mathcal{K}} \frac{d_k v_k}{k} - C(\mu^u)$. -/
theorem ueEqmPayoff_eq (i : ι) :
    uePayoff net i (ueEqmProfile net) =
      (∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k / k) -
          net.cost (ueEqmTotalEffort net) := by
  have heq : ueEqmProfile net = fun _ ↦ ueEqmEffort net := rfl
  rw [heq, uePayoff_const_of_pos net i (ueEqmEffort_pos net), ← totalDeg_apply,
    ← ueEqmTotalEffort_apply]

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

private lemma sum_playerBattles_ue_grad (i : ι) (z : ℝ) :
    let cs := net.toConflictStructure
    (∑ t : {t : τ // cs.participates i t = true}, net.prize (cs.battleSize t.1) *
      (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
      (deriv (net.prodFn (cs.battleSize t.1)) (ueEqmEffort net) /
        net.prodFn (cs.battleSize t.1) (ueEqmEffort net)) *
      (z - ueEqmEffort net)) =
    ueEqmMarginalCost net * (z - ueEqmEffort net) := by
  have hsemi := hnet.semiRegular
  dsimp only
  let cs := net.toConflictStructure
  rw [← Finset.sum_mul]
  congr 1
  rw [← Finset.sum_subtype (net.toConflictStructure.playerBattles i)
    (fun _ ↦ ConflictStructure.mem_playerBattles_iff)
    (fun t ↦ net.prize (net.toConflictStructure.battleSize t) *
      (((net.toConflictStructure.battleSize t : ℝ) - 1) /
        (net.toConflictStructure.battleSize t : ℝ) ^ 2) *
      (deriv (net.prodFn (net.toConflictStructure.battleSize t)) (ueEqmEffort net) /
        net.prodFn (net.toConflictStructure.battleSize t) (ueEqmEffort net)))]
  rw [sum_playerBattles_size i fun k ↦ net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) *
    (deriv (net.prodFn k) (ueEqmEffort net) / net.prodFn k (ueEqmEffort net))]
  have hcongr : (∑ k ∈ net.toConflictStructure.battleSizes, (net.toConflictStructure.deg k : ℝ) *
      (net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) *
        (deriv (net.prodFn k) (ueEqmEffort net) / net.prodFn k (ueEqmEffort net)))) =
      ∑ k ∈ net.toConflictStructure.battleSizes,
        (net.toConflictStructure.deg k : ℝ) * net.prize k * (((k : ℝ) - 1) / (k : ℝ) ^ 2) *
          (deriv (net.prodFn k) (ueEqmEffort net) / net.prodFn k (ueEqmEffort net)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hcongr]
  exact ueEqmEffort_foc net

omit hnet in
/-- Total effort of player $i$ under a uniform-effort profile `ueEmbed net.toConflictStructure x`
equals `totalDeg net.toConflictStructure * x i`. -/
theorem deTotalEffort_ueEmbed [IsSemiRegular net.toConflictStructure]
    (x : ι → ℝ) (i : ι) :
    deTotalEffort net.toConflictStructure (ueEmbed net.toConflictStructure x) i =
      totalDeg net.toConflictStructure * x i := by
  rw [deTotalEffort_apply, Finset.sum_congr rfl fun _ _ ↦ ueEmbed_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_subtype, ← ConflictStructure.playerBattles_def,
    ← ConflictStructure.playerBattleCount_def, ← sum_deg_eq_playerBattleCount i,
    nsmul_eq_mul, Nat.cast_sum, totalDeg_apply, Finset.sum_mul]

/-- The symmetric profile `ueEqmProfile net` is a Nash equilibrium under uniform effort. -/
theorem isUENashEquilibrium_ueEqmProfile [DecidableEq ι] :
    IsUENashEquilibrium net (ueEqmProfile net) := by
  have hsemi := hnet.semiRegular
  have hcost := hnet.cost_valid
  let cs := net.toConflictStructure
  rw [isUENashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ Set.mem_Ici.mpr (ueEqmEffort_pos net).le, fun i y hy ↦ ?_⟩
  have hy_nonneg : 0 ≤ y := Set.mem_Ici.mp hy
  let xStar : DEProfile cs := semiSymmProfile cs (fun _ ↦ ueEqmEffort net)
  let yVec : DEStrategy cs i := fun _ ↦ y
  have hupd_eq : ueEmbed cs (Function.update (ueEqmProfile net) i y) =
      Function.update xStar i yVec := by
    ext j t
    by_cases hji : j = i
    · subst hji; simp only [ueEmbed_apply, Function.update_self, yVec]
    · simp only [ueEmbed_apply, Function.update_of_ne hji, ueEqmProfile_apply, xStar,
        semiSymmProfile_apply]
  have hstar_eq : ueEmbed cs (ueEqmProfile net) = xStar := rfl
  have hcsf := sum_csf_sub_le_of_semiSymmProfile net (fun _ _ ↦ ueEqmEffort_pos net) i
    (y := yVec) (fun _ ↦ hy_nonneg)
  dsimp only at hcsf
  rw [sum_playerBattles_ue_grad net i y] at hcsf
  have htot_upd : deTotalEffort cs (Function.update xStar i yVec) i = totalDeg cs * y := by
    rw [← hupd_eq, deTotalEffort_ueEmbed net, Function.update_self]
  have htot_star : deTotalEffort cs xStar i = ueEqmTotalEffort net := by
    rw [← hstar_eq, deTotalEffort_ueEmbed net, ueEqmProfile_apply, ueEqmTotalEffort_apply]
  have hcost_le :
      ueEqmMarginalCost net * (y - ueEqmEffort net) ≤
        net.cost (deTotalEffort cs (Function.update xStar i yVec) i) -
          net.cost (deTotalEffort cs xStar i) := by
    rw [htot_upd, htot_star, ueEqmMarginalCost_apply]
    have hmul : deriv net.cost (ueEqmTotalEffort net) * totalDeg cs * (y - ueEqmEffort net) =
        deriv net.cost (ueEqmTotalEffort net) * (totalDeg cs * y - ueEqmTotalEffort net) := by
      rw [ueEqmTotalEffort_apply]; ring
    rw [hmul]
    exact deriv_mul_sub_le_sub_of_isCostFn (ueEqmTotalEffort_pos net)
      (mul_nonneg (totalDeg_pos cs).le hy_nonneg)
  rw [uePayoff_apply, uePayoff_apply, hupd_eq, hstar_eq, dePayoff_apply, dePayoff_apply]
  have hdiff_sum :
      (∑ t : {t : τ // cs.participates i t = true},
        net.prize (cs.battleSize t.1) * csf net (Function.update xStar i yVec) i t.1 t.2) -
      (∑ t : {t : τ // cs.participates i t = true},
        net.prize (cs.battleSize t.1) * csf net xStar i t.1 t.2) =
      ∑ t : {t : τ // cs.participates i t = true},
        net.prize (cs.battleSize t.1) *
          (csf net (Function.update xStar i yVec) i t.1 t.2 - csf net xStar i t.1 t.2) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith

omit [Fintype τ] in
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

private lemma deBattleSum_ne_zero_of_isUENashEquilibrium [DecidableEq ι]
    {x : ι → ℝ} (hx : IsUENashEquilibrium net x) (t : τ) :
    deBattleSum net (ueEmbed net.toConflictStructure x) t ≠ 0 := by
  classical
  intro hzero
  have hsemi := hnet.semiRegular
  have hcost := hnet.cost_valid
  let cs := net.toConflictStructure
  let X := ueEmbed cs x
  have hk_mem : cs.battleSize t ∈ cs.battleSizes :=
    ConflictStructure.mem_battleSizes_iff.mpr ⟨t, rfl⟩
  have hk2 : 2 ≤ cs.battleSize t := two_le_of_mem_battleSizes hk_mem
  have hne : (cs.participants t).Nonempty := by
    rw [← Finset.card_pos, ← ConflictStructure.battleSize_apply]; omega
  obtain ⟨i, hi_mem⟩ := hne
  have ht : cs.participates i t = true := ConflictStructure.mem_participants_iff.mp hi_mem
  have hx_nonneg : ∀ j : ι, 0 ≤ x j := fun j ↦ Set.mem_Ici.mp (hx.mem j)
  have hf := hnet.prodFn_weak _ hk_mem
  have hnn : ∀ l : ι, 0 ≤ if h : cs.participates l t = true then
      net.prodFn (cs.battleSize t) (X l ⟨t, h⟩) else 0 := fun l ↦ by
    split_ifs with h
    · dsimp only [X]
      rw [← hf.map_zero, ueEmbed_apply]
      exact (@strictMonoOn_Ici_of_isWeakContestProdFn _ hf).monotoneOn
        (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hx_nonneg l)) (hx_nonneg l)
    · exact le_rfl
  have hall_zero : net.prodFn (cs.battleSize t) (x i) = 0 := by
    rw [deBattleSum_apply] at hzero
    have h0 := Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hnn l) |>.mp hzero i (Finset.mem_univ i)
    split_ifs at h0; exact h0
  have hxi0 : x i = 0 :=
    (@eq_zero_iff_eq_zero_of_isWeakContestProdFn _ hf _ (hx_nonneg i)).mp hall_zero
  have hXi0 : deTotalEffort cs X i = 0 := by
    rw [deTotalEffort_ueEmbed, hxi0, mul_zero]
  let tsub : {s : τ // cs.participates i s = true} := ⟨t, ht⟩
  have hdev : ∀ ε : ℝ, 0 < ε → net.prize (cs.battleSize t) * (1 - (cs.battleSize t : ℝ)⁻¹) ≤
      net.cost (0 + totalDeg cs * ε) - net.cost 0 := fun ε hε ↦ by
    have hle := hx.le (i := i) (Set.mem_Ici.mpr hε.le)
    rw [uePayoff_apply, uePayoff_apply] at hle
    let Xε := ueEmbed cs (Function.update x i ε)
    have hXε_eq : Xε = Function.update X i (fun _ ↦ ε) := by
      ext j s
      by_cases hji : j = i
      · subst hji; simp only [Xε, ueEmbed_apply, Function.update_self]
      · simp only [Xε, X, ueEmbed_apply, Function.update_of_ne hji]
    have htot : deTotalEffort cs Xε i = 0 + totalDeg cs * ε := by
      rw [deTotalEffort_ueEmbed, Function.update_self, zero_add]
    have hfε_pos : 0 < net.prodFn (cs.battleSize t) ε :=
      @pos_of_pos_of_isWeakContestProdFn _ hf _ hε
    have ht_sum : deBattleSum net Xε t = net.prodFn (cs.battleSize t) ε := by
      rw [hXε_eq, deBattleSum_update net X i (fun _ ↦ ε) tsub]
      dsimp only [X]; rw [ueEmbed_apply, hall_zero, hzero, sub_zero, add_zero]
    have hcsf_t : csf net Xε i t ht = 1 := by
      rw [csf_of_deBattleSum_ne_zero ht (by rw [ht_sum]; exact hfε_pos.ne'), ht_sum]
      simp only [Xε, ueEmbed_apply, Function.update_self]
      dsimp only [cs]
      exact div_self hfε_pos.ne'
    have hrest_nonneg : 0 ≤ ∑ s ∈ Finset.univ.erase tsub,
        (net.prize (cs.battleSize s.1) * csf net Xε i s.1 s.2 -
          net.prize (cs.battleSize s.1) * csf net X i s.1 s.2) := by
      refine Finset.sum_nonneg fun s _ ↦ ?_
      have hks_mem : cs.battleSize s.1 ∈ cs.battleSizes :=
        ConflictStructure.mem_battleSizes_iff.mpr ⟨s.1, rfl⟩
      have hks2_r : (2 : ℝ) ≤ (cs.battleSize s.1 : ℝ) := by
        exact_mod_cast two_le_of_mem_battleSizes hks_mem
      have hfs := hnet.prodFn_weak _ hks_mem
      have hfsε_pos : 0 < net.prodFn (cs.battleSize s.1) ε :=
        @pos_of_pos_of_isWeakContestProdFn _ hfs _ hε
      have hB_nonneg : 0 ≤ deBattleSum net X s.1 := by
        rw [deBattleSum_apply]
        refine Finset.sum_nonneg fun j _ ↦ ?_
        split_ifs with h
        · dsimp only [X]
          rw [← hfs.map_zero, ueEmbed_apply]
          exact (@strictMonoOn_Ici_of_isWeakContestProdFn _ hfs).monotoneOn
            (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (hx_nonneg j)) (hx_nonneg j)
        · exact le_rfl
      have hs_sum : deBattleSum net Xε s.1 =
          net.prodFn (cs.battleSize s.1) ε + deBattleSum net X s.1 := by
        rw [hXε_eq, deBattleSum_update net X i (fun _ ↦ ε) s]
        dsimp only [X]; rw [ueEmbed_apply, hxi0, hfs.map_zero, sub_zero]
      have hs_sum_pos : 0 < deBattleSum net Xε s.1 := by linarith
      have hcsf_le : csf net X i s.1 s.2 ≤ csf net Xε i s.1 s.2 := by
        rw [csf_of_deBattleSum_ne_zero s.2 hs_sum_pos.ne']
        simp only [Xε, ueEmbed_apply, Function.update_self]
        by_cases hs0 : deBattleSum net X s.1 = 0
        · rw [csf_of_deBattleSum_eq_zero s.2 hs0, hs_sum, hs0, add_zero, div_self hfsε_pos.ne']
          have : (cs.battleSize s.1 : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hks2_r
          linarith
        · rw [csf_of_deBattleSum_ne_zero s.2 hs0]
          dsimp only [X]; rw [ueEmbed_apply, hxi0, hfs.map_zero, zero_div]
          exact div_nonneg hfsε_pos.le hs_sum_pos.le
      rw [← mul_sub]
      exact mul_nonneg (hnet.prize_pos _ hks_mem).le (sub_nonneg.mpr hcsf_le)
    have hsum_ge : net.prize (cs.battleSize t) * (1 - (cs.battleSize t : ℝ)⁻¹) ≤
        (∑ s : {s : τ // cs.participates i s = true},
          net.prize (cs.battleSize s.1) * csf net Xε i s.1 s.2) -
        (∑ s : {s : τ // cs.participates i s = true},
          net.prize (cs.battleSize s.1) * csf net X i s.1 s.2) := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tsub),
        hcsf_t, csf_of_deBattleSum_eq_zero ht hzero]
      linarith
    change dePayoff net i Xε ≤ dePayoff net i X at hle
    rw [dePayoff_apply, dePayoff_apply, htot, hXi0] at hle
    linarith
  have hle0 : net.prize (cs.battleSize t) * (1 - (cs.battleSize t : ℝ)⁻¹) ≤ 0 :=
    ge_of_tendsto (@tendsto_cost_add_nhdsGT net.cost hcost 0 le_rfl (totalDeg cs) (totalDeg_pos cs))
      (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact hdev ε hε)
  have hk2_r : (2 : ℝ) ≤ (cs.battleSize t : ℝ) := by exact_mod_cast hk2
  have hfac_pos : 0 < 1 - (cs.battleSize t : ℝ)⁻¹ := by
    have : (cs.battleSize t : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk2_r
    linarith
  linarith [mul_pos (hnet.prize_pos _ hk_mem) hfac_pos]

/-- Uniqueness of the uniform-effort Nash equilibrium: every UE Nash equilibrium coincides with
`ueEqmProfile net`. -/
theorem eq_ueEqmProfile_of_isUENashEquilibrium [DecidableEq ι]
    {x : ι → ℝ} (hx : IsUENashEquilibrium net x) :
    x = ueEqmProfile net := by
  have hsemi := hnet.semiRegular
  let cs := net.toConflictStructure
  let X : DEProfile cs := ueEmbed cs x
  let XStar : DEProfile cs := semiSymmProfile cs (fun _ ↦ ueEqmEffort net)
  have hx_nonneg : ∀ i t, 0 ≤ X i t := fun i _ ↦ Set.mem_Ici.mp (hx.mem i)
  have hS_pos : ∀ t : τ, 0 < deBattleSum net X t :=
    deBattleSum_pos_of_ne_zero net hx_nonneg
      (deBattleSum_ne_zero_of_isUENashEquilibrium net hx)
  have hxStar_pos : ∀ i (t : {t : τ // cs.participates i t = true}), 0 < XStar i t :=
    fun _ _ ↦ ueEqmEffort_pos net
  have hX_eq : X = XStar :=
    deProfile_eq_of_battle_variational_le net hx_nonneg (fun _ _ ↦ ueEqmEffort_pos net) hS_pos
      (fun i ↦ battle_variational_ineq_of_convex_comb net hx_nonneg hxStar_pos hS_pos i
        fun s hs ↦ by
        let ys : ℝ := (1 - s) * x i + s * ueEqmEffort net
        have hys_mem : ys ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr
          (add_nonneg (mul_nonneg (by linarith [hs.2]) (Set.mem_Ici.mp (hx.mem i)))
            (mul_nonneg hs.1.le (ueEqmEffort_pos net).le))
        have hupd : Function.update X i (fun t ↦ (1 - s) * X i t + s * XStar i t) =
            ueEmbed cs (Function.update x i ys) := by
          ext j t
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, X, XStar, ys, ueEmbed_apply,
              semiSymmProfile_apply]
          · simp only [Function.update_of_ne hji, X, ueEmbed_apply]
        rw [hupd]
        change uePayoff net i (Function.update x i ys) ≤ uePayoff net i x
        exact hx.le hys_mem)
      (fun i ↦ by
        have hup := battle_variational_upper_of_semiSymmProfile net hx_nonneg
          (fun _ _ ↦ ueEqmEffort_pos net) i
        dsimp only at hup
        have hcongr :
            (∑ t : {t : τ // cs.participates i t = true}, net.prize (cs.battleSize t.1) *
              (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
              (deriv (net.prodFn (cs.battleSize t.1)) (ueEqmEffort net) /
                net.prodFn (cs.battleSize t.1) (ueEqmEffort net)) *
              (X i t - ueEqmEffort net)) =
            ∑ t : {t : τ // cs.participates i t = true}, net.prize (cs.battleSize t.1) *
              (((cs.battleSize t.1 : ℝ) - 1) / (cs.battleSize t.1 : ℝ) ^ 2) *
              (deriv (net.prodFn (cs.battleSize t.1)) (ueEqmEffort net) /
                net.prodFn (cs.battleSize t.1) (ueEqmEffort net)) *
              (x i - ueEqmEffort net) := rfl
        rw [hcongr, sum_playerBattles_ue_grad net i (x i)] at hup
        have hrhs_eq : ueEqmMarginalCost net * (x i - ueEqmEffort net) =
            derivWithin net.cost (Set.Ici 0) (deTotalEffort cs XStar i) *
              (deTotalEffort cs X i - deTotalEffort cs XStar i) := by
          have hstar_eq : ueEmbed cs (ueEqmProfile net) = XStar := rfl
          have htot_eq : totalDeg net.toConflictStructure * ueEqmEffort net =
              ueEqmTotalEffort net := rfl
          dsimp only [cs]
          rw [← hstar_eq, deTotalEffort_ueEmbed, ueEqmProfile_apply, htot_eq,
            derivWithin_cost_eq_deriv (ueEqmTotalEffort_pos net),
            ueEqmMarginalCost_apply, deTotalEffort_ueEmbed, ← htot_eq]
          ring
        dsimp only; linarith)
  ext i
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide)
    (hsemi.one_le_playerBattleCount i))
  have ht₀_p : cs.participates i t₀ = true := ConflictStructure.mem_playerBattles_iff.mp ht₀
  have hpt := congrFun (congrFun hX_eq i) ⟨t₀, ht₀_p⟩
  simpa only [X, XStar, ueEmbed_apply, semiSymmProfile_apply, ueEqmProfile_apply] using hpt

/-- Equivalence characterization of uniform-effort Nash equilibria: a profile $\bm{x}$ is a UE
Nash equilibrium if and only if $\bm{x} = \bm{x}^u$. -/
theorem isUENashEquilibrium_iff_eq_ueEqmProfile [DecidableEq ι] {x : ι → ℝ} :
    IsUENashEquilibrium net x ↔ x = ueEqmProfile net :=
  ⟨eq_ueEqmProfile_of_isUENashEquilibrium net, fun h ↦ h ▸ isUENashEquilibrium_ueEqmProfile net⟩

/-- Existence and uniqueness of the uniform-effort Nash equilibrium. -/
theorem existsUnique_isUENashEquilibrium [DecidableEq ι] :
    ∃! x : ι → ℝ, IsUENashEquilibrium net x :=
  ⟨ueEqmProfile net, isUENashEquilibrium_ueEqmProfile net,
    fun _ hx ↦ eq_ueEqmProfile_of_isUENashEquilibrium net hx⟩

end UEProperties

end UniformEffortEquilibrium

end Papers.arxiv_2302_09861
