module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Elesedy, Marcus Hutter, "U-Clip:
   On-Average Unbiased Stochastic Gradient Clipping", arXiv:2302.02971 (v1),
   https://arxiv.org/abs/2302.02971. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02971.Defs

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Carry Bounds for Component-Wise and Adaptive U-Clip (`arXiv:2302.02971v1`)

Backward last-crossing identities, sub-Gaussian tail and expectation bounds for component-wise
U-Clip carry buffers, an explicit finite-space counterexample to a high-probability exponent typo,
adaptive variance-proxy carry bounds, and proportional adaptive clipping analysis for
*U-Clip: On-Average Unbiased Stochastic Gradient Clipping* by Bryn Elesedy and Marcus Hutter
(`arXiv:2302.02971v1`).

## Main declarations

- **Last-crossing identities**: `scalarUClipCarry_last_nonpos_crossing`, `carryCrossingEvent`,
  `pairwiseDisjoint_carryCrossingEvent`, `carry_ge_subset_biUnion_carryCrossingEvent`,
  `scalarUClipCarry_eq_on_carryCrossingEvent`.
- **Bounded-margin carry bounds**: `carry_zeroOffset_tail_le`, `prop_carry_bounded_tail`,
  `carry_zeroOffset_expectation_le`, `prop_carry_bounded_expectation`, `cor_carry_bounded_tail`,
  `cor_carry_bounded_highProb`, `exists_counterexample_cor25_alpha_sq`.
- **Adaptive and proportional clipping**: `adaptive_supermartingale_expectation_le`,
  `adaptive_carry_zeroOffset_tail_le`, `adaptive_carry_zeroOffset_expectation_le`,
  `adaptive_highProb_rhs_mono`, `prop_adaptive_clipping_highProb`,
  `prop_adaptive_clipping_highProb_loose`, `prop_adaptive_clipping_expectation`,
  `propAdaptiveClipRegion`, `propAdaptiveClip_margin_cube_le`,
  `propAdaptiveClip_no_uniform_margin_of_unbounded_carry`, `subgrad_linearization_gap_le`,
  `iInf_gap_eq_zero_of_iInf_subgrad_norm_eq_zero`.

## Source correspondence

- Backward last-crossing partition (`main.tex:1383-1410`, `1498-1525`):
  `scalarUClipCarry_last_nonpos_crossing`, `carryCrossingEvent`,
  `carry_ge_subset_biUnion_carryCrossingEvent`, `scalarUClipCarry_eq_on_carryCrossingEvent`.
- Bounded-margin carry bounds `\label{prop:carry-bounded}` (`main.tex:676-732`, `1378-1489`):
  `carry_zeroOffset_tail_le`, `prop_carry_bounded_tail`, `carry_zeroOffset_expectation_le`,
  `prop_carry_bounded_expectation`, `cor_carry_bounded_tail`, `cor_carry_bounded_highProb`,
  `exists_counterexample_cor25_alpha_sq`.
- Adaptive and proportional clipping `\label{prop:adaptive-clipping}`,
  `\label{remark:proportional-adaptive-clipping-noise}` (`main.tex:740-802`, `1491-1602`):
  `adaptive_carry_zeroOffset_expectation_le`, `prop_adaptive_clipping_highProb`,
  `prop_adaptive_clipping_expectation`, `propAdaptiveClipRegion`,
  `propAdaptiveClip_margin_cube_le`, `iInf_gap_eq_zero_of_iInf_subgrad_norm_eq_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_02971

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### 1. Pathwise backward last-crossing identities -/

private lemma scalarUClipCarry_congr {g g' γ γ' : ℕ → ℝ} {t : ℕ}
    (hg : ∀ s ∈ Finset.Ico 1 t, g s = g' s) (hγ : ∀ s ∈ Finset.Ico 1 t, γ s = γ' s) :
    scalarUClipCarry g γ t = scalarUClipCarry g' γ' t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have hsub : ∀ {s}, s ∈ Finset.Ico 1 t → s ∈ Finset.Ico 1 (t + 1) := fun hs ↦
        Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.trans (by omega)⟩
      have hmem : t ∈ Finset.Ico 1 (t + 1) := Finset.mem_Ico.mpr ⟨ht1, by omega⟩
      rw [scalarUClipCarry_succ g γ ht1, scalarUClipCarry_succ g' γ' ht1, scalarUClipUpdate_def,
        scalarUClipUpdate_def, ih (fun s hs ↦ hg s (hsub hs)) (fun s hs ↦ hγ s (hsub hs)),
        hg t hmem, hγ t hmem]

private lemma scalarUClipCarry_step_of_succ_pos {g γ : ℕ → ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hγ : 0 ≤ γ j) (hpos : 0 < scalarUClipCarry g γ (j + 1)) :
    scalarUClipCarry g γ (j + 1) = scalarUClipCarry g γ j + (g j - γ j) := by
  rw [scalarUClipCarry_succ g γ hj, scalarUClipUpdate_def] at hpos ⊢
  rw [(coordClip_eq_of_sub_pos hγ (by linarith)).1]; ring

private lemma scalarUClipCarry_telescope_of_pos {g γ : ℕ → ℝ} (hγ : ∀ s, 1 ≤ s → 0 ≤ γ s)
    {i t : ℕ} (hi1 : 1 ≤ i) (hit : i < t)
    (hpos : ∀ j ∈ Finset.Ico (i + 1) (t + 1), 0 < scalarUClipCarry g γ j) :
    scalarUClipCarry g γ t = scalarUClipCarry g γ i + ∑ j ∈ Finset.Ico i t, (g j - γ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hit
  induction k with
  | zero =>
    simpa using scalarUClipCarry_step_of_succ_pos hi1 (hγ i hi1)
      (hpos (i + 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
  | succ k ih =>
    have ih' := ih (by omega) fun j hj ↦ hpos j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hj).1, lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (by omega)⟩)
    have hlast := scalarUClipCarry_step_of_succ_pos (j := i + k + 1) (by omega)
      (hγ (i + k + 1) (by omega)) (hpos (i + k + 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    have hsum := Finset.sum_Ico_succ_top (a := i) (b := i + k + 1) (by omega) (fun j ↦ g j - γ j)
    rw [show i + (k + 1) + 1 = (i + k + 1) + 1 from by omega, hlast, ih', hsum]; ring

private lemma exists_last_in_Ico (P : ℕ → Prop) {t : ℕ} (ht2 : 2 ≤ t)
    (h1 : P 1) : ∃ i ∈ Finset.Ico 1 t, P i ∧ ∀ j ∈ Finset.Ico (i + 1) t, ¬ P j := by
  classical
  let S := (Finset.Ico 1 t).filter P
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, h1⟩
  obtain ⟨hi_Ico, hiP⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨1, h1S⟩)
  refine ⟨S.max' ⟨1, h1S⟩, hi_Ico, hiP, fun j hj hjP ↦ ?_⟩
  obtain ⟨hij, hjt⟩ := Finset.mem_Ico.mp hj
  have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjt⟩, hjP⟩)
  omega

/-- Zero-threshold backward last-crossing identity: whenever `1 ≤ t` and the scalar U-Clip carry
`Δ_t` is strictly positive (with `0 ≤ γ_s` for `1 ≤ s`), there is a largest index `i ∈ [1, t)` with
`Δ_i ≤ 0`, and across `[i, t)` every clip saturates at `+γ_j`, giving
`Δ_t = Δ_i + ∑_{j=i}^{t-1} (g_j - γ_j)`. -/
theorem scalarUClipCarry_last_nonpos_crossing {g γ : ℕ → ℝ} (hγ : ∀ s, 1 ≤ s → 0 ≤ γ s) {t : ℕ}
    (ht : 1 ≤ t) (hpos : 0 < scalarUClipCarry g γ t) :
    ∃ i ∈ Finset.Ico 1 t, scalarUClipCarry g γ i ≤ 0 ∧
      (∀ j ∈ Finset.Ico (i + 1) t, 0 < scalarUClipCarry g γ j) ∧
      scalarUClipCarry g γ t = scalarUClipCarry g γ i + ∑ j ∈ Finset.Ico i t, (g j - γ j) := by
  classical
  have ht2 : 2 ≤ t := by
    by_contra hlt; rw [show t = 1 from by omega, scalarUClipCarry_one] at hpos; linarith
  obtain ⟨i, hi_Ico, hi_le, hgt⟩ := exists_last_in_Ico (fun i ↦ scalarUClipCarry g γ i ≤ 0) ht2
    (scalarUClipCarry_one g γ).le
  have hgt' : ∀ j ∈ Finset.Ico (i + 1) t, 0 < scalarUClipCarry g γ j := fun j hj ↦
    not_le.mp (hgt j hj)
  obtain ⟨hi1, hit⟩ := Finset.mem_Ico.mp hi_Ico
  refine ⟨i, hi_Ico, hi_le, hgt', scalarUClipCarry_telescope_of_pos hγ hi1 hit fun j hj ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2) with rfl | hlt
  · exact hpos
  · exact hgt' j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩)

/-- Last-crossing event `K_i` for the upper threshold `G + γ_j`: step `i` satisfies
`Δ_i ≤ G + γ_i` while every subsequent step `j ∈ (i, t)` satisfies `Δ_j > G + γ_j`. -/
def carryCrossingEvent {Ω : Type*} (G : ℝ) (g γ : ℕ → Ω → ℝ) (t i : ℕ) : Set Ω :=
  {ω | scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) i ≤ G + γ i ω ∧
    ∀ j ∈ Finset.Ico (i + 1) t, G + γ j ω < scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) j}

/-- Definitional unfolding of `carryCrossingEvent`. -/
theorem carryCrossingEvent_def {Ω : Type*} (G : ℝ) (g γ : ℕ → Ω → ℝ) (t i : ℕ) :
    carryCrossingEvent G g γ t i =
      {ω | scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) i ≤ G + γ i ω ∧
        ∀ j ∈ Finset.Ico (i + 1) t,
          G + γ j ω < scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) j} := by rfl

/-- The last-crossing events `carryCrossingEvent G g γ t i` are pairwise disjoint across
`i ∈ [1, t)`. -/
theorem pairwiseDisjoint_carryCrossingEvent {Ω : Type*} (G : ℝ) (g γ : ℕ → Ω → ℝ) (t : ℕ) :
    (Finset.Ico 1 t : Set ℕ).PairwiseDisjoint (carryCrossingEvent G g γ t) := by
  intro i hi j hj hij; rw [Function.onFun, Set.disjoint_left]; intro ω hωi hωj
  rw [carryCrossingEvent_def, Set.mem_ofPred_eq] at hωi hωj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hωi.2 j (Finset.mem_Ico.mpr ⟨hlt, (Finset.mem_Ico.mp hj).2⟩), hωj.1]
  · linarith [hωj.2 i (Finset.mem_Ico.mpr ⟨hgt, (Finset.mem_Ico.mp hi).2⟩), hωi.1]

/-- When `0 ≤ G`, `0 ≤ γ_1`, and `L > 0`, every outcome with `L ≤ Δ_t(ω)` belongs to
`carryCrossingEvent G g γ t i` for some `i ∈ [1, t)`. -/
theorem carry_ge_subset_biUnion_carryCrossingEvent {Ω : Type*} {G L : ℝ} {g γ : ℕ → Ω → ℝ}
    {t : ℕ} (ht : 1 ≤ t) (hG : 0 ≤ G) (hγ1 : ∀ ω, 0 ≤ γ 1 ω) (hL : 0 < L) :
    {ω | L ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t} ⊆
      ⋃ i ∈ Finset.Ico 1 t, carryCrossingEvent G g γ t i := by
  classical
  intro ω hω
  have hpos : 0 < scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t := hL.trans_le hω
  have ht2 : 2 ≤ t := by
    by_contra hlt; rw [show t = 1 from by omega, scalarUClipCarry_one] at hpos; linarith
  obtain ⟨i, hi_Ico, hi_le, hgt⟩ := exists_last_in_Ico
    (fun i ↦ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) i ≤ G + γ i ω) ht2
    (by rw [scalarUClipCarry_one]; linarith [hγ1 ω])
  exact Set.mem_biUnion hi_Ico ⟨hi_le, fun j hj ↦ not_le.mp (hgt j hj)⟩

/-- On `carryCrossingEvent G g γ t i` intersected with `0 < Δ_t(ω)` (with `0 ≤ G` and `0 ≤ γ_s`
for `1 ≤ s`), the carry telescopes as `Δ_t(ω) = Δ_i(ω) + ∑_{j=i}^{t-1} (g_j(ω) - γ_j(ω))`. -/
theorem scalarUClipCarry_eq_on_carryCrossingEvent {Ω : Type*} {G : ℝ} {g γ : ℕ → Ω → ℝ}
    {t i : ℕ} {ω : Ω} (hG : 0 ≤ G) (hγ : ∀ s, 1 ≤ s → 0 ≤ γ s ω) (hi : i ∈ Finset.Ico 1 t)
    (hω : ω ∈ carryCrossingEvent G g γ t i)
    (hpos_t : 0 < scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t) :
    scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t =
      scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) i +
        ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω) := by
  rw [carryCrossingEvent_def, Set.mem_ofPred_eq] at hω
  obtain ⟨hi1, hit⟩ := Finset.mem_Ico.mp hi
  refine scalarUClipCarry_telescope_of_pos hγ hi1 hit fun j hj ↦ ?_
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2) with rfl | hlt
  · exact hpos_t
  · linarith [hω.2 j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, hlt⟩),
      hγ j (hi1.trans ((Nat.le_succ i).trans (Finset.mem_Ico.mp hj).1))]

/-! ### 2. Adaptedness, integrability, supermartingale Chernoff, and layer-cake helpers -/

private lemma ae_ball_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {p : ι → Ω → Prop} (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, p i ω) : ∀ᵐ ω ∂μ, ∀ i ∈ s, p i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hi ↦ (Finset.notMem_empty _ hi).elim
  | insert a s _ ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with ω haω hsω i hi
    exact (Finset.mem_insert.mp hi).elim (fun hia ↦ hia ▸ haω) (hsω i)

private lemma stronglyMeasurable_coordClip {Ω : Type*} {m : MeasurableSpace Ω} {x γ : Ω → ℝ}
    (hx : StronglyMeasurable[m] x) (hγ : StronglyMeasurable[m] γ) :
    StronglyMeasurable[m] (fun ω ↦ coordClip (x ω) (γ ω)) := by
  let : MeasurableSpace Ω := m
  have h1 : StronglyMeasurable fun ω ↦ min (x ω) (γ ω) := hx.inf hγ
  have h2 : StronglyMeasurable fun ω ↦ max (min (x ω) (γ ω)) (-γ ω) := h1.sup hγ.neg
  simpa only [coordClip_def] using h2

private lemma stronglyMeasurable_scalarUClipCarry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {g γ : ℕ → Ω → ℝ} (hg : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s)) :
    ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t)
  | 0 => by simpa using (@stronglyMeasurable_const Ω ℝ (ℱ 0) _ 0)
  | 1 => by simpa using (@stronglyMeasurable_const Ω ℝ (ℱ 1) _ 0)
  | t + 2 => by
    have ih := (stronglyMeasurable_scalarUClipCarry hg hγ (t + 1)).mono (ℱ.mono (Nat.le_succ _))
    have hγ1 := (hγ (t + 1) (by omega)).mono (ℱ.mono (Nat.le_succ _))
    let : MeasurableSpace Ω := ℱ (t + 2)
    have hsum := (hg (t + 1)).add ih
    have hstep : (fun ω ↦ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) (t + 2)) =
        fun ω ↦ (g (t + 1) ω + scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) (t + 1)) -
          coordClip (g (t + 1) ω + scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) (t + 1))
            (γ (t + 1) ω) := by
      ext ω; rw [scalarUClipCarry_succ _ _ (t := t + 1) (by omega), scalarUClipUpdate_def]
    rw [hstep]; exact hsum.sub (stronglyMeasurable_coordClip hsum hγ1)

private lemma abs_sub_coordClip_le {x d γ : ℝ} (hγ : 0 ≤ γ) :
    |x + d - coordClip (x + d) γ| ≤ |x| + |d| := by
  rcases le_or_gt |x + d| γ with hle | hgt
  · rw [coordClip_eq_self_of_abs_le hle, sub_self, abs_zero]; positivity
  · rcases le_or_gt 0 (x + d) with hnn | hneg
    · rw [coordClip_of_ge hγ (by rwa [abs_of_nonneg hnn] at hgt : γ < x + d).le,
        abs_of_nonneg (by rw [abs_of_nonneg hnn] at hgt; linarith)]
      linarith [le_abs_self x, le_abs_self d]
    · have hle' : x + d ≤ -γ := by rw [abs_of_neg hneg] at hgt; linarith
      rw [coordClip_of_le_neg hγ hle', abs_of_nonpos (by linarith)]
      linarith [neg_le_abs x, neg_le_abs d]

private lemma abs_scalarUClipCarry_le {g γ : ℕ → ℝ} {G : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hg : ∀ s ∈ Finset.Ico 1 t, |g s| ≤ G) (hγ : ∀ s ∈ Finset.Ico 1 t, 0 ≤ γ s) :
    |scalarUClipCarry g γ t| ≤ ((t - 1 : ℕ) : ℝ) * G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hsub : ∀ {s}, s ∈ Finset.Ico 1 (k + 1) → s ∈ Finset.Ico 1 (k + 1 + 1) := fun hs ↦
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.trans (by omega)⟩
    have hmem : k + 1 ∈ Finset.Ico 1 (k + 1 + 1) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, scalarUClipCarry_succ g γ hk1, scalarUClipUpdate_def]
    refine (abs_sub_coordClip_le (hγ (k + 1) hmem)).trans ((add_le_add (hg (k + 1) hmem)
      (ih hk1 (fun s hs ↦ hg s (hsub hs)) (fun s hs ↦ hγ s (hsub hs)))).trans_eq ?_)
    rw [show (k + 1 - 1 : ℕ) = k from by omega, show (k + 1 + 1 - 1 : ℕ) = k + 1 from by omega]
    push_cast; ring

private lemma integrable_abs_scalarUClipCarry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {g γ : ℕ → Ω → ℝ} {G : ℝ}
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|) μ := by
  have hsm := ((stronglyMeasurable_scalarUClipCarry hg_meas hγ_meas t).mono (ℱ.le t)).norm
  refine Integrable.of_bound hsm.aestronglyMeasurable (((t - 1 : ℕ) : ℝ) * G) ?_
  filter_upwards [ae_ball_finset (Finset.Ico 1 t) fun s hs ↦ hg_bdd s (Finset.mem_Ico.mp hs).1,
    ae_ball_finset (Finset.Ico 1 t) fun s hs ↦ hγ_nn s (Finset.mem_Ico.mp hs).1] with ω hgω hγω
  rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_scalarUClipCarry_le ht hgω hγω

private lemma ae_abs_condExp_le {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {f : Ω → ℝ} {G : ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hf_bdd : ∀ᵐ ω ∂μ, |f ω| ≤ G) :
    ∀ᵐ ω ∂μ, |(μ[f | m]) ω| ≤ G := by
  have hf_int : Integrable f μ := Integrable.of_bound hf_meas G
    (hf_bdd.mono fun _ hω ↦ by rwa [Real.norm_eq_abs])
  have hlo : (fun _ : Ω ↦ -G) ≤ᵐ[μ] μ[f | m] := by
    rw [← condExp_const (μ := μ) hm (-G)]
    exact condExp_mono (integrable_const _) hf_int (hf_bdd.mono fun _ h ↦ (abs_le.mp h).1)
  have hhi : μ[f | m] ≤ᵐ[μ] fun _ : Ω ↦ G := by
    rw [← condExp_const (μ := μ) hm G]
    exact condExp_mono hf_int (integrable_const _) (hf_bdd.mono fun _ h ↦ (abs_le.mp h).2)
  filter_upwards [hlo, hhi] with ω h1 h2 using abs_le.mpr ⟨h1, h2⟩

private lemma integral_exp_sum_sub_half_sq_le_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {g σ : ℕ → Ω → ℝ} {G : ℝ}
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (lam : ℝ) {i t : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ t) :
    Integrable (fun ω ↦ Real.exp (∑ j ∈ Finset.Ico i t,
      (lam * (g j ω - (μ[g j | ℱ j]) ω) - σ j ω ^ 2 * lam ^ 2 / 2))) μ ∧
    ∫ ω, Real.exp (∑ j ∈ Finset.Ico i t,
      (lam * (g j ω - (μ[g j | ℱ j]) ω) - σ j ω ^ 2 * lam ^ 2 / 2)) ∂μ ≤ 1 := by
  let ξ : ℕ → Ω → ℝ := fun j ω ↦ g j ω - (μ[g j | ℱ j]) ω
  let W : ℕ → Ω → ℝ := fun j ω ↦ Real.exp (lam * ξ j ω - σ j ω ^ 2 * lam ^ 2 / 2)
  have hW_sm : ∀ j, 1 ≤ j → StronglyMeasurable[ℱ (j + 1)] (W j) := fun j hj ↦ by
    obtain ⟨hσ_sm, _, _⟩ := isCondSubgaussian_iff.mp (hsub j hj)
    have hgb_sm : StronglyMeasurable[ℱ (j + 1)] (μ[g j | ℱ j]) :=
      stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ j))
    have hσ_sm' := hσ_sm.mono (ℱ.mono (Nat.le_succ j))
    let : MeasurableSpace Ω := ℱ (j + 1)
    rw [show W j = fun ω ↦ Real.exp (lam * ξ j ω - σ j ω ^ 2 * (lam ^ 2 / 2)) by
      ext ω; simp only [W]; ring_nf]
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((((hg_meas j).sub hgb_sm).const_mul lam).sub ((hσ_sm'.pow 2).mul_const (lam ^ 2 / 2)))
  have hW_bdd : ∀ j, 1 ≤ j → ∀ᵐ ω ∂μ, W j ω ≤ Real.exp (2 * |lam| * G) := fun j hj ↦ by
    have hg_aesm : AEStronglyMeasurable (g j) μ :=
      ((hg_meas j).mono (ℱ.le (j + 1))).aestronglyMeasurable
    filter_upwards [hg_bdd j hj, ae_abs_condExp_le (ℱ.le j) hg_aesm (hg_bdd j hj)] with ω hgω hgbω
    refine Real.exp_le_exp.mpr ?_
    have hξ_le : lam * ξ j ω ≤ 2 * |lam| * G := (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hgω hgbω))
        (abs_nonneg _)).trans_eq (by ring)))
    linarith [show 0 ≤ σ j ω ^ 2 * lam ^ 2 / 2 by positivity]
  rw [show (fun ω ↦ Real.exp (∑ j ∈ Finset.Ico i t, (lam * ξ j ω - σ j ω ^ 2 * lam ^ 2 / 2))) =
    fun ω ↦ ∏ j ∈ Finset.Ico i t, W j ω by ext ω; rw [Real.exp_sum]]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hit; clear hit
  induction d with
  | zero => exact ⟨by simp, by simp⟩
  | succ d ih =>
    obtain ⟨hP_int, ih'⟩ := ih
    set k := i + d; have hk1 : 1 ≤ k := by omega
    let P : Ω → ℝ := fun ω ↦ ∏ j ∈ Finset.Ico i k, W j ω
    have hP_sm : StronglyMeasurable[ℱ k] P := by
      let : MeasurableSpace Ω := ℱ k
      rw [show P = ∏ j ∈ Finset.Ico i k, W j by ext ω; simp [P]]
      exact Finset.stronglyMeasurable_prod (Finset.Ico i k) fun j hj ↦
        (hW_sm j (hi1.trans (Finset.mem_Ico.mp hj).1)).mono (ℱ.mono (Finset.mem_Ico.mp hj).2)
    have hP_bdd : ∀ᵐ ω ∂μ, P ω ≤ Real.exp (2 * |lam| * G) ^ d := by
      filter_upwards [ae_ball_finset (Finset.Ico i k) fun j hj ↦
        hW_bdd j (hi1.trans (Finset.mem_Ico.mp hj).1)] with ω hω
      calc
        ∏ j ∈ Finset.Ico i k, W j ω ≤ ∏ _j ∈ Finset.Ico i k, Real.exp (2 * |lam| * G) := by
          gcongr with j hj; exact hω j hj
        _ = Real.exp (2 * |lam| * G) ^ d := by simp [k]
    have hWk_int : Integrable (W k) μ := Integrable.of_bound
      (((hW_sm k hk1).mono (ℱ.le (k + 1))).aestronglyMeasurable) (Real.exp (2 * |lam| * G))
      ((hW_bdd k hk1).mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
    have hPW_int : Integrable (P * W k) μ := Integrable.of_bound
      (((hP_sm.mono (ℱ.le k)).aestronglyMeasurable).mul
        (((hW_sm k hk1).mono (ℱ.le (k + 1))).aestronglyMeasurable))
      (Real.exp (2 * |lam| * G) ^ d * Real.exp (2 * |lam| * G)) (by
        filter_upwards [hP_bdd, hW_bdd k hk1] with ω hPω hWω
        have hP0 : 0 ≤ P ω := Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
        rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg hP0 (Real.exp_pos _).le)]
        exact mul_le_mul hPω hWω (Real.exp_pos _).le (by positivity))
    obtain ⟨hσk_sm, hexp_int, hcond_le⟩ := isCondSubgaussian_iff.mp (hsub k hk1)
    have hW_cond : μ[W k | ℱ k] ≤ᵐ[μ] 1 := by
      let c : Ω → ℝ := fun ω ↦ Real.exp (-(σ k ω ^ 2 * (lam ^ 2 / 2)))
      have hc_sm : StronglyMeasurable[ℱ k] c := by
        let : MeasurableSpace Ω := ℱ k
        exact Real.continuous_exp.comp_stronglyMeasurable
          (((hσk_sm.pow 2).mul_const (lam ^ 2 / 2)).neg)
      have hW_split : W k = c * fun ω ↦ Real.exp (lam * ξ k ω) := by
        ext ω; simp only [W, c, Pi.mul_apply, ← Real.exp_add]; ring_nf
      filter_upwards [hW_split ▸ condExp_mul_of_stronglyMeasurable_left hc_sm
        (hW_split ▸ hWk_int) (hexp_int lam), hcond_le lam] with ω h1 h2
      rw [h1, Pi.mul_apply, Pi.one_apply]
      refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [show (fun ω ↦ ∏ j ∈ Finset.Ico i (i + (d + 1)), W j ω) = P * W k by
      ext ω; rw [show i + (d + 1) = k + 1 from by omega, Finset.prod_Ico_succ_top (by omega),
        Pi.mul_apply]]
    refine ⟨hPW_int, ?_⟩; rw [← integral_condExp (ℱ.le k)]
    refine (integral_mono_ae integrable_condExp hP_int ?_).trans ih'
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hP_sm hPW_int hWk_int, hW_cond]
      with ω h1 h2
    rw [h1, Pi.mul_apply]
    exact (mul_le_mul_of_nonneg_left h2
      (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans_eq (mul_one _)

private lemma measureReal_carry_ge_le_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (g γ : ℕ → Ω → ℝ)
    (hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω) {t : ℕ} (ht : 1 ≤ t) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | L ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t} ≤
      ∑ i ∈ Finset.Ico 1 t, μ.real {ω | L ≤ ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω)} := by
  let Good : Set Ω := {ω | ∀ s ∈ Finset.Ico 1 t, 0 ≤ γ s ω}
  have hGoodc_zero : μ Goodᶜ = 0 := mem_ae_iff.mp <|
    ae_ball_finset (Finset.Ico 1 t) fun s hs ↦ hγ_nn s (Finset.mem_Ico.mp hs).1
  let E : ℕ → Set Ω := fun i ↦ {ω | L ≤ ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω)}
  have hsub : {ω | L ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t} ⊆
      Goodᶜ ∪ ⋃ i ∈ Finset.Ico 1 t, E i := fun ω hω ↦ by
    by_cases hGω : ω ∈ Good
    · right
      let γ' : ℕ → ℝ := fun s ↦ if s ∈ Finset.Ico 1 t then γ s ω else 0
      have hγ'_nn : ∀ s, 1 ≤ s → 0 ≤ γ' s := fun s _ ↦ by
        simp only [γ']; split_ifs with hs; exacts [hGω s hs, le_rfl]
      have hcarry_eq : scalarUClipCarry (fun s ↦ g s ω) γ' t =
          scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t :=
        scalarUClipCarry_congr (fun _ _ ↦ rfl) fun s hs ↦ by simp only [γ', hs, ↓reduceIte]
      obtain ⟨i, hi_Ico, hi_le, _, htel⟩ := scalarUClipCarry_last_nonpos_crossing hγ'_nn ht
        (by rw [hcarry_eq]; exact hL.trans_le hω)
      refine Set.mem_biUnion hi_Ico ?_
      have hsum_eq : ∑ j ∈ Finset.Ico i t, (g j ω - γ' j) =
          ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj_in : j ∈ Finset.Ico 1 t := Finset.mem_Ico.mpr
            ⟨(Finset.mem_Ico.mp hi_Ico).1.trans (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2⟩
          simp only [γ', hj_in, ↓reduceIte]
      rw [hcarry_eq, hsum_eq] at htel
      have hL_le : L ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t := hω
      change L ≤ ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω); linarith
    · exact Or.inl hGω
  have h1 : μ {ω | L ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t} ≤
      ∑ i ∈ Finset.Ico 1 t, μ (E i) :=
    (measure_mono hsub).trans <| (measure_union_le _ _).trans <| by
      rw [hGoodc_zero, zero_add]; exact measure_biUnion_finset_le _ _
  have htr := ENNReal.toReal_mono
    ((ENNReal.sum_lt_top.mpr fun i _ ↦ measure_lt_top μ (E i)).ne) h1
  rwa [ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (E i)] at htr

private lemma measureReal_event_le_exp_of_subgaussian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {g σ : ℕ → Ω → ℝ} {G : ℝ}
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (lam c : ℝ) {i t : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ t) {A : Set Ω}
    (himp : ∀ᵐ ω ∂μ, ω ∈ A → c ≤ ∑ j ∈ Finset.Ico i t,
      (lam * (g j ω - (μ[g j | ℱ j]) ω) - σ j ω ^ 2 * lam ^ 2 / 2)) :
    μ.real A ≤ Real.exp (-c) := by
  obtain ⟨hf_int, hf_le⟩ := integral_exp_sum_sub_half_sq_le_one hg_meas hg_bdd hsub lam hi1 hit
  let B : Set Ω := {ω | Real.exp c ≤ Real.exp (∑ j ∈ Finset.Ico i t,
    (lam * (g j ω - (μ[g j | ℱ j]) ω) - σ j ω ^ 2 * lam ^ 2 / 2))}
  have hAB : μ.real A ≤ μ.real B := ENNReal.toReal_mono (measure_ne_top μ B) <|
    measure_mono_ae (by filter_upwards [himp] with ω hω hA; exact Real.exp_le_exp.mpr (hω hA))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hf_int (Real.exp c)
  have hle1 : Real.exp c * μ.real A ≤ 1 :=
    (mul_le_mul_of_nonneg_left hAB (Real.exp_pos c).le).trans (hmarkov.trans hf_le)
  calc
    μ.real A = (Real.exp c)⁻¹ * (Real.exp c * μ.real A) := by field_simp [(Real.exp_pos c).ne']
    _ ≤ (Real.exp c)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
    _ = Real.exp (-c) := by rw [mul_one, Real.exp_neg]

private lemma integral_le_of_tail_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (htail : ∀ ε : ℝ, 0 < ε → μ.real {ω | ε ≤ f ω} ≤ C * Real.exp (-a * ε)) :
    ∫ ω, f ω ∂μ ≤ C / a := by
  have hm_exp : Measurable fun ε : ℝ ↦ ENNReal.ofReal (Real.exp (-a * ε)) := by fun_prop
  have hof : ENNReal.ofReal (∫ ω, f ω ∂μ) ≤ ENNReal.ofReal (C / a) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
      lintegral_eq_lintegral_meas_le μ (Eventually.of_forall hf_nn)
        hf_int.aestronglyMeasurable.aemeasurable]
    have hmono : ∫⁻ ε in Set.Ioi (0 : ℝ), μ {ω | ε ≤ f ω} ≤
        ∫⁻ ε in Set.Ioi (0 : ℝ), ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-a * ε)) :=
      setLIntegral_mono (hm_exp.const_mul _) fun ε hε ↦ by
        rw [← ofReal_measureReal, ← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (htail ε hε)
    refine hmono.trans ?_
    rw [lintegral_const_mul _ hm_exp, TauCeti.lintegral_Ioi_ofReal_exp_neg_mul ha,
      ← ENNReal.ofReal_mul hC, div_eq_mul_inv]
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg hC ha.le)).mp hof

private lemma sum_Ico_exp_sub_nat_le {r : ℝ} (hr : 0 < r) :
    ∀ t : ℕ, ∑ i ∈ Finset.Ico 1 t, Real.exp (-(((t - i : ℕ) : ℝ) * r)) ≤ (Real.exp r - 1)⁻¹
  | 0 => by simp [inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp hr.le))]
  | t + 1 => by
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp hr.le))]
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have ih := sum_Ico_exp_sub_nat_le hr t
      rw [Finset.sum_Ico_succ_top ht1]
      have hfactor : ∑ i ∈ Finset.Ico 1 t, Real.exp (-(((t + 1 - i : ℕ) : ℝ) * r)) =
          Real.exp (-r) * ∑ i ∈ Finset.Ico 1 t, Real.exp (-(((t - i : ℕ) : ℝ) * r)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hit : i < t := (Finset.mem_Ico.mp hi).2
        rw [show (t + 1 - i : ℕ) = (t - i) + 1 from by omega, Nat.cast_add_one, ← Real.exp_add]
        ring_nf
      have hexp_gt : 0 < Real.exp r - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hr)
      have hexp_mul : Real.exp (-r) * Real.exp r = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hrhs : Real.exp (-r) * (Real.exp r - 1)⁻¹ + Real.exp (-r) = (Real.exp r - 1)⁻¹ := by
        field_simp [hexp_gt.ne']; linarith
      rw [hfactor, show Real.exp (-(((t + 1 - t : ℕ) : ℝ) * r)) = Real.exp (-r) by simp]
      linarith [mul_le_mul_of_nonneg_left ih (Real.exp_pos (-r)).le]

private lemma sum_Ico_exp_nat_eq_reflect (r : ℝ) (t : ℕ) :
    ∑ j ∈ Finset.Ico 1 t, Real.exp (-(j : ℝ) * r) =
      ∑ i ∈ Finset.Ico 1 t, Real.exp (-(((t - i : ℕ) : ℝ) * r)) := by
  refine Finset.sum_nbij' (fun j ↦ t - j) (fun i ↦ t - i)
    (fun j hj ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun i hi ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (fun j hj ↦ by have := (Finset.mem_Ico.mp hj).2; omega)
    (fun i hi ↦ by have := (Finset.mem_Ico.mp hi).2; omega) fun j hj ↦ ?_
  have hjt : j < t := (Finset.mem_Ico.mp hj).2
  rw [show t - (t - j) = j from by omega]; ring_nf

private lemma sum_Ico_exp_nat_le_inv {r : ℝ} (hr : 0 < r) (t : ℕ) :
    ∑ j ∈ Finset.Ico 1 t, Real.exp (-(j : ℝ) * r) ≤ r⁻¹ := by
  rw [sum_Ico_exp_nat_eq_reflect]
  exact (sum_Ico_exp_sub_nat_le hr t).trans (inv_anti₀ hr (by linarith [Real.add_one_le_exp r]))

private lemma measureReal_abs_carry_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g γ : ℕ → Ω → ℝ)
    (hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω) (t : ℕ) (L : ℝ) :
    μ.real {ω | L ≤ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|} ≤
      μ.real {ω | L ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t} +
        μ.real {ω | L ≤ scalarUClipCarry (fun s ↦ (-g s) ω) (fun s ↦ γ s ω) t} := by
  have hae_γ := ae_ball_finset (Finset.Ico 1 t) fun s hs ↦ hγ_nn s (Finset.mem_Ico.mp hs).1
  have hlo_congr : ({ω | scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t ≤ -L} : Set Ω) =ᵐ[μ]
      {ω | L ≤ scalarUClipCarry (fun s ↦ (-g s) ω) (fun s ↦ γ s ω) t} := by
    filter_upwards [hae_γ] with ω hγω
    let γ' : ℕ → ℝ := fun s ↦ if s ∈ Finset.Ico 1 t then γ s ω else 0
    have hγ'_nn : ∀ s, 0 ≤ γ' s := fun s ↦ by
      simp only [γ']; split_ifs with hs; exacts [hγω s hs, le_rfl]
    have hc1 := scalarUClipCarry_congr (g := fun s ↦ g s ω) (g' := fun s ↦ g s ω)
      (γ := fun s ↦ γ s ω) (γ' := γ') (t := t) (fun _ _ ↦ rfl)
      (fun s hs ↦ by simp only [γ', hs, ↓reduceIte])
    have hc2 := scalarUClipCarry_congr (g := fun s ↦ (-g s) ω) (g' := fun s ↦ -g s ω)
      (γ := fun s ↦ γ s ω) (γ' := γ') (t := t) (fun _ _ ↦ rfl)
      (fun s hs ↦ by simp only [γ', hs, ↓reduceIte])
    rw [hc1, hc2, scalarUClipCarry_neg _ γ' hγ'_nn t]
    constructor <;> intro h <;> linarith
  have hunion_eq : {ω | L ≤ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|} =
      {ω | L ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t} ∪
        {ω | scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t ≤ -L} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    exact ⟨fun h ↦ h.imp id fun h' ↦ by linarith, fun h ↦ h.imp id fun h' ↦ by linarith⟩
  rw [hunion_eq, ← measureReal_congr hlo_congr]; exact measureReal_union_le _ _

private lemma one_sub_le_measureReal_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Set Ω} {δ : ℝ} (h : μ.real Aᶜ ≤ δ) : 1 - δ ≤ μ.real A := by
  have huniv : 1 ≤ μ.real A + μ.real Aᶜ := by
    rw [← probReal_univ (μ := μ), ← Set.union_compl_self A]; exact measureReal_union_le A Aᶜ
  linarith

private lemma isCondSubgaussian_neg_grad {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} {g σ : Ω → ℝ}
    (h : IsCondSubgaussian m μ (fun ω ↦ g ω - (μ[g | m]) ω) σ) :
    IsCondSubgaussian m μ (fun ω ↦ (-g) ω - (μ[-g | m]) ω) σ := by
  obtain ⟨hσ_sm, hexp_int, hcond_le⟩ := isCondSubgaussian_iff.mp h
  rw [isCondSubgaussian_iff]
  have hcongr : ∀ lam : ℝ, (fun ω ↦ Real.exp (lam * ((-g) ω - (μ[-g | m]) ω))) =ᵐ[μ]
      fun ω ↦ Real.exp ((-lam) * (g ω - (μ[g | m]) ω)) := fun lam ↦
    (condExp_neg g m).mono fun ω hω ↦ by simp only [Pi.neg_apply] at hω ⊢; rw [hω]; congr 1; ring
  refine ⟨hσ_sm, fun lam ↦ (hexp_int (-lam)).congr (hcongr lam).symm, fun lam ↦ ?_⟩
  filter_upwards [condExp_congr_ae (hcongr lam), hcond_le (-lam)] with ω h1 h2
  rw [h1]; exact h2.trans_eq (by ring_nf)

/-! ### 3. Bounded-margin carry bounds and high-probability corollary -/

section BoundedMargin

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {g γ : ℕ → Ω → ℝ} {G α : ℝ}

private lemma carry_zeroOffset_upper_tail_le (hG : 0 < G) (hα : 0 < α)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hmargin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω|)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t} ≤
      carryConst α G * Real.exp (-(ε ^ 2 + 2 * α * ε * (t : ℝ)) / (2 * G ^ 2 * (t : ℝ))) := by
  have hsub : ∀ s, 1 ≤ s →
      IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (fun _ ↦ G) := fun s hs ↦
    isCondSubgaussian_of_abs_le (ℱ.le s)
      (((hg_meas s).mono (ℱ.le (s + 1))).aestronglyMeasurable) (hg_bdd s hs)
  have hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω := fun s hs ↦
    (hmargin s hs).mono fun ω hω ↦ by linarith [abs_nonneg ((μ[g s | ℱ s]) ω)]
  refine (measureReal_carry_ge_le_sum g γ hγ_nn ht hε).trans ?_
  have hstep : ∀ i ∈ Finset.Ico 1 t, μ.real {ω | ε ≤ ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω)} ≤
      Real.exp (-(ε + ((t - i : ℕ) : ℝ) * α) ^ 2 / (2 * G ^ 2 * ((t - i : ℕ) : ℝ))) := by
    intro i hi; obtain ⟨hi1, hit⟩ := Finset.mem_Ico.mp hi
    set m : ℝ := ((t - i : ℕ) : ℝ); have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
    set u : ℝ := ε + m * α; set lam : ℝ := u / (G ^ 2 * m); have hlam_pos : 0 < lam := by positivity
    refine (measureReal_event_le_exp_of_subgaussian hg_meas hg_bdd hsub lam
      (u ^ 2 / (2 * G ^ 2 * m)) hi1 hit.le ?_).trans_eq (by congr 1; ring)
    filter_upwards [ae_ball_finset (Finset.Ico i t) fun j hj ↦
      hmargin j (hi1.trans (Finset.mem_Ico.mp hj).1)] with ω hω hA
    have hdrift : u ≤ ∑ j ∈ Finset.Ico i t, (g j ω - (μ[g j | ℱ j]) ω) := by
      have h1 : m * α ≤ ∑ j ∈ Finset.Ico i t, (γ j ω - (μ[g j | ℱ j]) ω) := by
        rw [show m * α = ∑ _j ∈ Finset.Ico i t, α by simp [m, hit.le]]
        exact Finset.sum_le_sum fun j hj ↦ by linarith [hω j hj, le_abs_self ((μ[g j | ℱ j]) ω)]
      have h2 : ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω) =
          (∑ j ∈ Finset.Ico i t, (g j ω - (μ[g j | ℱ j]) ω)) -
            ∑ j ∈ Finset.Ico i t, (γ j ω - (μ[g j | ℱ j]) ω) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hA' : ε ≤ ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω) := hA; linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hdrift hlam_pos.le
    have hc_eq : u ^ 2 / (2 * G ^ 2 * m) = lam * u - m * (G ^ 2 * lam ^ 2 / 2) := by
      simp only [lam]; field_simp [hG.ne', hm_pos.ne']; ring
    linarith
  refine (Finset.sum_le_sum hstep).trans ?_
  calc
    ∑ i ∈ Finset.Ico 1 t,
        Real.exp (-(ε + ((t - i : ℕ) : ℝ) * α) ^ 2 / (2 * G ^ 2 * ((t - i : ℕ) : ℝ)))
      ≤ ∑ i ∈ Finset.Ico 1 t,
          Real.exp (-(ε ^ 2 + 2 * α * ε * (t : ℝ)) / (2 * G ^ 2 * (t : ℝ))) *
            Real.exp (-(((t - i : ℕ) : ℝ) * (α ^ 2 / (2 * G ^ 2)))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hit : i < t := (Finset.mem_Ico.mp hi).2
        set m : ℝ := ((t - i : ℕ) : ℝ); have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
        have hmt : m ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.sub_le t i)
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
        have hdiv : ε ^ 2 / (2 * G ^ 2 * (t : ℝ)) ≤ ε ^ 2 / (2 * G ^ 2 * m) :=
          div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by nlinarith)
        have hex1 : -(ε + m * α) ^ 2 / (2 * G ^ 2 * m) =
            -(ε ^ 2 / (2 * G ^ 2 * m)) - α * ε / G ^ 2 - m * (α ^ 2 / (2 * G ^ 2)) := by
          field_simp [hG.ne', hm_pos.ne']; ring
        have hex2 : -(ε ^ 2 + 2 * α * ε * (t : ℝ)) / (2 * G ^ 2 * (t : ℝ)) +
            -(m * (α ^ 2 / (2 * G ^ 2))) =
            -(ε ^ 2 / (2 * G ^ 2 * (t : ℝ))) - α * ε / G ^ 2 - m * (α ^ 2 / (2 * G ^ 2)) := by
          field_simp [hG.ne', ht_pos.ne']; ring
        linarith
    _ ≤ carryConst α G * Real.exp (-(ε ^ 2 + 2 * α * ε * (t : ℝ)) / (2 * G ^ 2 * (t : ℝ))) := by
        rw [← Finset.mul_sum, mul_comm, carryConst_def]
        exact mul_le_mul_of_nonneg_right (sum_Ico_exp_sub_nat_le (by positivity) t)
          (Real.exp_pos _).le

/-- Two-sided zero-offset tail bound for scalar U-Clip carry under bounded gradients `|g_s| ≤ G`
and positive clip margin `γ_s - |𝔼[g_s | ℱ_s]| ≥ α > 0`: for every `t ≥ 1` and `ε > 0`,
`ℙ(|Δ_t| ≥ ε) ≤ 2 c_α exp(-(ε² + 2 α ε t) / (2 G² t))`. -/
theorem carry_zeroOffset_tail_le (hG : 0 < G) (hα : 0 < α)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hmargin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω|)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|} ≤
      2 * carryConst α G * Real.exp (-(ε ^ 2 + 2 * α * ε * (t : ℝ)) / (2 * G ^ 2 * (t : ℝ))) := by
  have hup := carry_zeroOffset_upper_tail_le hG hα hg_meas hg_bdd hmargin ht hε
  have hneg_margin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[-g s | ℱ s]) ω| := fun s hs ↦ by
    filter_upwards [hmargin s hs, condExp_neg (g s) (ℱ s)] with ω h1 h2
    rw [h2, Pi.neg_apply, abs_neg]; exact h1
  have hneg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |(-g s) ω| ≤ G := fun s hs ↦
    (hg_bdd s hs).mono fun _ hω ↦ by simpa only [Pi.neg_apply, abs_neg] using hω
  have hlo := carry_zeroOffset_upper_tail_le (g := fun s ↦ -g s) hG hα
    (fun s ↦ (hg_meas s).neg) hneg_bdd hneg_margin ht hε
  have hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω := fun s hs ↦
    (hmargin s hs).mono fun ω hω ↦ by linarith [abs_nonneg ((μ[g s | ℱ s]) ω)]
  linarith [measureReal_abs_carry_ge_le g γ hγ_nn t ε]

/-- Component-wise U-Clip carry tail bound with `G + γMax` offset: for `0 < G`, `0 < α`,
`|g_s| ≤ G` a.s., `γ_s ≤ γMax` a.s., and `γ_s - |𝔼[g_s | ℱ_s]| ≥ α` a.s.,
`ℙ(|Δ_t| ≥ ε + G + γMax) ≤ 2 c_α exp(-(ε² + 2 α ε t) / (2 G² t))` for all `t ≥ 1` and `ε > 0`. -/
theorem prop_carry_bounded_tail {γMax : ℝ} (hG : 0 < G) (hα : 0 < α)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ γMax)
    (hmargin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω|)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε + G + γMax ≤ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|} ≤
      2 * carryConst α G * Real.exp (-(ε ^ 2 + 2 * α * ε * (t : ℝ)) / (2 * G ^ 2 * (t : ℝ))) := by
  obtain ⟨ω₀, h1, h2⟩ := ((hmargin 1 le_rfl).and (hγ_bdd 1 le_rfl)).exists
  have hγMax : 0 ≤ γMax := by linarith [abs_nonneg ((μ[g 1 | ℱ 1]) ω₀)]
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (carry_zeroOffset_tail_le hG hα hg_meas hg_bdd hmargin ht hε)
  rw [Set.mem_ofPred_eq] at hω ⊢; linarith

/-- Zero-offset expected magnitude bound for scalar U-Clip carry: for all `t ≥ 1`,
`𝔼[|Δ_t|] ≤ 2 c_α G² / α`. -/
theorem carry_zeroOffset_expectation_le (hG : 0 < G) (hα : 0 < α)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hmargin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω|) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ∂μ ≤
      2 * carryConst α G * G ^ 2 / α := by
  have hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω := fun s hs ↦
    (hmargin s hs).mono fun ω hω ↦ by linarith [abs_nonneg ((μ[g s | ℱ s]) ω)]
  have hint := integrable_abs_scalarUClipCarry hg_meas hγ_meas hg_bdd hγ_nn ht
  have hc_pos := carryConst_pos hα hG
  refine (integral_le_of_tail_exp_le (fun _ ↦ abs_nonneg _) hint (C := 2 * carryConst α G)
    (a := α / G ^ 2) (by positivity) (by positivity) fun ε hε ↦ ?_).trans_eq
    (by field_simp [hG.ne', hα.ne'])
  refine (carry_zeroOffset_tail_le hG hα hg_meas hg_bdd hmargin ht hε).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  rw [show -(α / G ^ 2) * ε = -(2 * α * ε * (t : ℝ)) / (2 * G ^ 2 * (t : ℝ)) by
    field_simp [hG.ne', ht_pos.ne']]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- Expected magnitude bound for component-wise U-Clip carry with `G + γMax` offset: for all
`t ≥ 1`, `𝔼[|Δ_t|] ≤ 2 c_α G² / α + G + γMax`. -/
theorem prop_carry_bounded_expectation {γMax : ℝ} (hG : 0 < G) (hα : 0 < α)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ γMax)
    (hmargin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω|) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ∂μ ≤
      2 * carryConst α G * G ^ 2 / α + G + γMax := by
  obtain ⟨ω₀, h1, h2⟩ := ((hmargin 1 le_rfl).and (hγ_bdd 1 le_rfl)).exists
  have hγMax : 0 ≤ γMax := by linarith [abs_nonneg ((μ[g 1 | ℱ 1]) ω₀)]
  linarith [carry_zeroOffset_expectation_le hG hα hg_meas hγ_meas hg_bdd hmargin ht]

/-- Simplified exponential tail bound for component-wise U-Clip carry using `c_α ≤ 2 G² α⁻²`:
`ℙ(|Δ_t| ≥ ε + G + γMax) ≤ 4 G² α⁻² exp(-α ε / G²)` for all `t ≥ 1` and `ε > 0`. -/
theorem cor_carry_bounded_tail {γMax : ℝ} (hG : 0 < G) (hα : 0 < α)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ γMax)
    (hmargin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω|)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε + G + γMax ≤ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|} ≤
      4 * G ^ 2 * α⁻¹ ^ 2 * Real.exp (-α * ε / G ^ 2) := by
  refine (prop_carry_bounded_tail hG hα hg_meas hg_bdd hγ_bdd hmargin ht hε).trans ?_
  have hc : 2 * carryConst α G ≤ 4 * G ^ 2 * α⁻¹ ^ 2 := by
    linarith [carryConst_le hα hG, show 2 * (2 * G ^ 2 / α ^ 2) = 4 * G ^ 2 * α⁻¹ ^ 2 by ring]
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  refine mul_le_mul hc (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [show -α * ε / G ^ 2 = -(2 * α * ε * (t : ℝ)) / (2 * G ^ 2 * (t : ℝ)) by
    field_simp [hG.ne', ht_pos.ne']]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- High-probability carry bound for component-wise U-Clip (with `γMax ≤ G` and `0 < δ`):
with probability at least `1 - δ`, `|Δ_t| ≤ (G² / α) log(4 G² / (α² δ)) + 2 G`. -/
theorem cor_carry_bounded_highProb {γMax δ : ℝ} (hG : 0 < G) (hα : 0 < α) (hγG : γMax ≤ G)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ γMax)
    (hmargin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω|)
    {t : ℕ} (ht : 1 ≤ t) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ≤
      (G ^ 2 / α) * Real.log (4 * G ^ 2 / (α ^ 2 * δ)) + 2 * G} := by
  set ε : ℝ := (G ^ 2 / α) * Real.log (4 * G ^ 2 / (α ^ 2 * δ))
  let A : Set Ω := {ω | |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ≤ ε + 2 * G}
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · linarith [measureReal_nonneg (μ := μ) (s := A)]
  · obtain ⟨ω₀, hω1, hω2⟩ := ((hmargin 1 le_rfl).and (hγ_bdd 1 le_rfl)).exists
    have hαG : α ≤ G := by linarith [abs_nonneg ((μ[g 1 | ℱ 1]) ω₀)]
    have hq_gt1 : 1 < 4 * G ^ 2 / (α ^ 2 * δ) := by
      rw [one_lt_div (by positivity)]; nlinarith [pow_le_pow_left₀ hα.le hαG 2]
    have hε_pos : 0 < ε := mul_pos (by positivity) (Real.log_pos hq_gt1)
    have hcompl_sub : Aᶜ ⊆
        {ω | ε + G + γMax ≤ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|} := fun ω hω ↦ by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω; rw [Set.mem_ofPred_eq]; linarith
    refine one_sub_le_measureReal_of_compl_le ((measureReal_mono hcompl_sub).trans
      ((cor_carry_bounded_tail hG hα hg_meas hg_bdd hγ_bdd hmargin ht hε_pos).trans_eq ?_))
    rw [show -α * ε / G ^ 2 = -Real.log (4 * G ^ 2 / (α ^ 2 * δ)) by
      simp only [ε]; field_simp [hG.ne', hα.ne'], Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hG.ne', hα.ne', hδ.ne']

end BoundedMargin

/-! ### 4. Counterexample to the `G² / α²` prefactor typo -/

/-- Explicit 6-coin probability space witness refuting the `G² / α²` prefactor in
`|Δ_t| ≤ (G² / α²) log(4 G² / (α² δ)) + 2 G`: all bounded-gradient and positive-margin hypotheses
hold with `G = 100`, `γ_s = γMax = 50`, `α = 50`, `t = 7`, and `δ = 1 / 64`, yet
`ℙ(|Δ_7| ≤ (G² / α²) log(4 G² / (α² δ)) + 2 G) ≤ 31 / 32 < 63 / 64 = 1 - δ`. -/
theorem exists_counterexample_cor25_alpha_sq :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (g γ : ℕ → Ω → ℝ) (G α γMax δ : ℝ) (t : ℕ),
      0 < G ∧ 0 < α ∧ 0 ≤ γMax ∧ γMax ≤ G ∧ 1 ≤ t ∧ 0 < δ ∧ δ < 1 ∧
      (∀ s, StronglyMeasurable[ℱ (s + 1)] (g s)) ∧
      (∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s)) ∧
      (∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G) ∧
      (∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ γMax) ∧
      (∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω|) ∧
      μ.real {ω | |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ≤
        (G ^ 2 / α ^ 2) * Real.log (4 * G ^ 2 / (α ^ 2 * δ)) + 2 * G} < 1 - δ := by
  let Ω := Fin 6 → Bool
  have hcard : Fintype.card Ω = 64 := by decide
  let μ : Measure Ω := (64 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, hcard, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq n :=
        { MeasurableSet' S :=
            ∀ ω ω' : Ω, (∀ k : Fin 6, k.1 + 1 < n → ω k = ω' k) → (ω ∈ S ↔ ω' ∈ S)
          measurableSet_empty := fun _ _ _ ↦ Iff.rfl
          measurableSet_compl := fun _ hS ω ω' h ↦ not_congr (hS ω ω' h)
          measurableSet_iUnion := fun _ hf ω ω' h ↦ by
            simp only [Set.mem_iUnion]; exact exists_congr fun i ↦ hf i ω ω' h }
      mono' := fun _ _ hnm _ hS ω ω' h ↦ hS ω ω' fun k hk ↦ h k (lt_of_lt_of_le hk hnm)
      le' := fun _ _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _ }
  let g : ℕ → Ω → ℝ := fun s ω ↦
    if hs : 1 ≤ s ∧ s ≤ 6 then (if ω ⟨s - 1, by omega⟩ then 100 else -100) else 0
  let γ : ℕ → Ω → ℝ := fun _ _ ↦ 50
  have hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s) := fun s ↦ by
    by_cases hs : 1 ≤ s ∧ s ≤ 6
    · let k : Fin 6 := ⟨s - 1, by omega⟩
      have hk_lt : k.1 + 1 < s + 1 := by simp [k]; omega
      have hT : MeasurableSet[ℱ (s + 1)] {ω : Ω | ω k = true} := fun ω ω' h ↦ by
        simp only [Set.mem_ofPred_eq, h k hk_lt]
      have hF : MeasurableSet[ℱ (s + 1)] {ω : Ω | ω k = false} := fun ω ω' h ↦ by
        simp only [Set.mem_ofPred_eq, h k hk_lt]
      let : MeasurableSpace Ω := ℱ (s + 1)
      rw [show g s = ({ω : Ω | ω k = true}).indicator (fun _ ↦ (100 : ℝ)) +
          ({ω : Ω | ω k = false}).indicator (fun _ ↦ (-100 : ℝ)) by
        ext ω; simp only [g, hs, Pi.add_apply, Set.indicator_apply, Set.mem_ofPred_eq]
        change (if ω k = true then (100 : ℝ) else -100) = _
        rcases Bool.dichotomy (ω k) with hk | hk <;> simp [hk]]
      exact (stronglyMeasurable_const.indicator hT).add (stronglyMeasurable_const.indicator hF)
    · rw [show g s = fun _ ↦ 0 by ext ω; simp [g, hs]]
      exact @stronglyMeasurable_const Ω ℝ (ℱ (s + 1)) _ 0
  have hce_zero : ∀ s, 1 ≤ s → μ[g s | ℱ s] =ᵐ[μ] 0 := fun s hs1 ↦ by
    symm; refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) Integrable.of_finite
      (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ ?_)
      (@stronglyMeasurable_const Ω ℝ (ℱ s) _ 0).aestronglyMeasurable
    simp only [Pi.zero_apply, integral_zero]; symm
    by_cases hs6 : s ≤ 6
    · have hs : 1 ≤ s ∧ s ≤ 6 := ⟨hs1, hs6⟩
      let k : Fin 6 := ⟨s - 1, by omega⟩
      let flip : Ω → Ω := fun ω ↦ Function.update ω k (!ω k)
      have hinv : Function.Involutive flip := fun ω ↦ by
        ext j; by_cases hjk : j = k <;> simp [flip, hjk]
      let e : Ω ≃ Ω := ⟨flip, flip, hinv, hinv⟩
      have hS_flip : ∀ ω, flip ω ∈ S ↔ ω ∈ S := fun ω ↦ (hS ω (flip ω) fun j hj ↦ by
        have hjk : j ≠ k := fun h ↦ by subst h; simp [k] at hj; omega
        simp [flip, hjk]).symm
      have hg_flip : ∀ ω, S.indicator (g s) (flip ω) = -S.indicator (g s) ω := fun ω ↦ by
        by_cases hωS : ω ∈ S
        · simp only [Set.indicator_of_mem hωS, Set.indicator_of_mem ((hS_flip ω).mpr hωS), g, hs]
          change (if flip ω k then (100 : ℝ) else -100) = -(if ω k then 100 else -100)
          simp only [flip, Function.update_self]
          rcases Bool.dichotomy (ω k) with hk | hk <;> simp [hk]
        · simp [Set.indicator_of_notMem hωS,
            Set.indicator_of_notMem (fun h ↦ hωS ((hS_flip ω).mp h))]
      rw [← integral_indicator (DiscreteMeasurableSpace.forall_measurableSet S),
        integral_smul_measure, integral_fintype Integrable.of_finite, smul_eq_mul]
      have h1 : ∑ ω : Ω, S.indicator (g s) (flip ω) = ∑ ω : Ω, S.indicator (g s) ω :=
        Equiv.sum_comp e (S.indicator (g s))
      simp only [hg_flip, Finset.sum_neg_distrib] at h1
      have hsum0 : ∑ ω : Ω, S.indicator (g s) ω = 0 := by linarith
      simp [Measure.real, hsum0]
    · simp [show g s = 0 by ext ω; simp [g, hs6]]
  refine ⟨Ω, inferInstance, μ, hprob, ℱ, g, γ, 100, 50, 50, 1 / 64, 7,
    by norm_num, by norm_num, by norm_num, by norm_num, by omega, by norm_num, by norm_num,
    hg_meas, fun s _ ↦ @stronglyMeasurable_const Ω ℝ (ℱ s) _ 50,
    fun s _ ↦ Eventually.of_forall fun ω ↦ by simp only [g]; split_ifs <;> norm_num,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl,
    fun s hs ↦ (hce_zero s hs).mono fun ω hω ↦ by rw [hω]; simp [γ], ?_⟩
  let ωPos : Ω := fun _ ↦ true; let ωNeg : Ω := fun _ ↦ false
  have hcarry_pos : ∀ k ≤ 6,
      scalarUClipCarry (fun s ↦ g s ωPos) (fun s ↦ γ s ωPos) (k + 1) = 50 * (k : ℝ) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hs : 1 ≤ k + 1 ∧ k + 1 ≤ 6 := ⟨hk1, hk⟩
      rw [show k + 1 + 1 = (k + 1) + 1 from rfl, scalarUClipCarry_succ _ _ hk1,
        scalarUClipUpdate_def, ih (by omega), show g (k + 1) ωPos = 100 by simp [g, hs, ωPos],
        coordClip_of_ge (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) k; simp [γ]; linarith)]
      push_cast; simp [γ]; ring
  have hpos7 : scalarUClipCarry (fun s ↦ g s ωPos) (fun s ↦ γ s ωPos) 7 = 300 := by
    rw [hcarry_pos 6 le_rfl]; norm_num
  have hneg_eq : (fun s ↦ g s ωNeg) = fun s ↦ -g s ωPos := by
    ext s; by_cases hs : 1 ≤ s ∧ s ≤ 6 <;> simp [g, hs, ωNeg, ωPos]
  have hneg7 : scalarUClipCarry (fun s ↦ g s ωNeg) (fun s ↦ γ s ωNeg) 7 = -300 := by
    change scalarUClipCarry (fun s ↦ g s ωNeg) (fun _ ↦ 50) 7 = -300
    rw [hneg_eq, scalarUClipCarry_neg _ _ (fun _ ↦ by norm_num) 7]; linarith
  set rhs := ((100 : ℝ) ^ 2 / 50 ^ 2) * Real.log (4 * 100 ^ 2 / (50 ^ 2 * (1 / 64))) + 2 * 100
  have hrhs_lt : rhs < 300 := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1024 : (1024 : ℝ) < Real.exp 25 := by
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) hexp1 10
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        _ < Real.exp 25 := Real.exp_lt_exp.mpr (by norm_num)
    have hlog : Real.log 1024 < 25 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr h1024
    simp only [rhs]
    rw [show (4 * (100 : ℝ) ^ 2 / (50 ^ 2 * (1 / 64))) = 1024 by norm_num]
    linarith
  let Good : Set Ω := {ω | |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) 7| ≤ rhs}
  have hne : ωPos ≠ ωNeg := fun h ↦ by have := congr_fun h 0; simp [ωPos, ωNeg] at this
  have hpair_sub : ({ωPos, ωNeg} : Set Ω) ⊆ Goodᶜ := fun ω hω ↦ by
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rcases Set.mem_insert_iff.mp hω with rfl | hω'
    · rw [hpos7, abs_of_nonneg (by norm_num)]; exact hrhs_lt
    · rw [Set.mem_singleton_iff.mp hω', hneg7, abs_of_neg (by norm_num)]; linarith
  have hmeas_pair : μ ({ωPos, ωNeg} : Set Ω) = (64 : ℝ≥0∞)⁻¹ * 2 := by
    rw [show ({ωPos, ωNeg} : Set Ω) = {ωPos} ∪ {ωNeg} by rfl, smul_apply,
      measure_union (Set.disjoint_singleton.mpr hne) (MeasurableSet.singleton _),
      Measure.count_singleton, Measure.count_singleton, smul_eq_mul]; norm_num
  have hle := ENNReal.toReal_mono (measure_ne_top μ Goodᶜ) (measure_mono hpair_sub)
  rw [hmeas_pair, ENNReal.toReal_mul, ← measureReal_def] at hle; norm_num at hle
  have : IsProbabilityMeasure μ := hprob
  have hsum1 : μ.real Good + μ.real Goodᶜ = 1 := by
    rw [measureReal_compl (DiscreteMeasurableSpace.forall_measurableSet _)]; simp [probReal_univ]
  linarith

/-! ### 5. Adaptive variance-proxy clipping carry bounds -/

section AdaptiveClipping

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {g σ γ : ℕ → Ω → ℝ} {G β σMin : ℝ}

/-- Supermartingale exponential moment bound for adaptive U-Clip: when centered gradient noise is
conditionally `σ_j`-sub-Gaussian with `σ_j ≥ σMin > 0` a.s., for all `β ∈ ℝ` and `1 ≤ i ≤ t`,
`𝔼[exp(∑_{j=i}^{t-1} (β ξ_j - β² σ_j²))] ≤ exp(-(t - i) β² σMin² / 2)`. -/
theorem adaptive_supermartingale_expectation_le (β : ℝ) (hσMin : 0 < σMin)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, σMin ≤ σ s ω) {i t : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ t) :
    ∫ ω, Real.exp (∑ j ∈ Finset.Ico i t,
      (β * (g j ω - (μ[g j | ℱ j]) ω) - β ^ 2 * σ j ω ^ 2)) ∂μ ≤
      Real.exp (-(((t - i : ℕ) : ℝ) * (β ^ 2 * σMin ^ 2 / 2))) := by
  obtain ⟨hf_int, hf_le⟩ := integral_exp_sum_sub_half_sq_le_one hg_meas hg_bdd hsub β hi1 hit
  set c := Real.exp (-(((t - i : ℕ) : ℝ) * (β ^ 2 * σMin ^ 2 / 2)))
  have hident : ∀ ω, Real.exp (∑ j ∈ Finset.Ico i t,
      (β * (g j ω - (μ[g j | ℱ j]) ω) - β ^ 2 * σ j ω ^ 2)) =
      Real.exp (∑ j ∈ Finset.Ico i t, (β * (g j ω - (μ[g j | ℱ j]) ω) - σ j ω ^ 2 * β ^ 2 / 2)) *
        ∏ j ∈ Finset.Ico i t, Real.exp (-(σ j ω ^ 2 * (β ^ 2 / 2))) := fun ω ↦ by
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hae_le : ∀ᵐ ω ∂μ, Real.exp (∑ j ∈ Finset.Ico i t,
      (β * (g j ω - (μ[g j | ℱ j]) ω) - β ^ 2 * σ j ω ^ 2)) ≤
      c * Real.exp (∑ j ∈ Finset.Ico i t,
        (β * (g j ω - (μ[g j | ℱ j]) ω) - σ j ω ^ 2 * β ^ 2 / 2)) := by
    filter_upwards [ae_ball_finset (Finset.Ico i t) fun j hj ↦
      hσ_lo j (hi1.trans (Finset.mem_Ico.mp hj).1)] with ω hω
    rw [hident ω, mul_comm c, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    rw [show -(((t - i : ℕ) : ℝ) * (β ^ 2 * σMin ^ 2 / 2)) =
      ∑ _j ∈ Finset.Ico i t, -(β ^ 2 * σMin ^ 2 / 2) by simp [hit]]
    exact Finset.sum_le_sum fun j hj ↦ by
      nlinarith [pow_le_pow_left₀ hσMin.le (hω j hj) 2, sq_nonneg β]
  have hprod_sm : StronglyMeasurable[ℱ t]
      (fun ω ↦ ∏ j ∈ Finset.Ico i t, Real.exp (-(σ j ω ^ 2 * (β ^ 2 / 2)))) := by
    have hfac : ∀ j ∈ Finset.Ico i t,
        StronglyMeasurable[ℱ t] (fun ω ↦ Real.exp (-(σ j ω ^ 2 * (β ^ 2 / 2)))) := fun j hj ↦ by
      have hσ_sm := ((isCondSubgaussian_iff.mp
        (hsub j (hi1.trans (Finset.mem_Ico.mp hj).1))).1).mono (ℱ.mono (Finset.mem_Ico.mp hj).2.le)
      let : MeasurableSpace Ω := ℱ t
      exact Real.continuous_exp.comp_stronglyMeasurable (((hσ_sm.pow 2).mul_const (β ^ 2 / 2)).neg)
    let : MeasurableSpace Ω := ℱ t
    rw [show (fun ω ↦ ∏ j ∈ Finset.Ico i t, Real.exp (-(σ j ω ^ 2 * (β ^ 2 / 2)))) =
      ∏ j ∈ Finset.Ico i t, fun ω ↦ Real.exp (-(σ j ω ^ 2 * (β ^ 2 / 2))) by ext ω; simp]
    exact Finset.stronglyMeasurable_prod (Finset.Ico i t) hfac
  have hint_lhs : Integrable (fun ω ↦ Real.exp (∑ j ∈ Finset.Ico i t,
      (β * (g j ω - (μ[g j | ℱ j]) ω) - β ^ 2 * σ j ω ^ 2))) μ :=
    (hf_int.const_mul c).mono' (by
      rw [funext hident]
      exact hf_int.aestronglyMeasurable.mul ((hprod_sm.mono (ℱ.le t)).aestronglyMeasurable))
      (hae_le.mono fun _ hω ↦ by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  refine (integral_mono_ae hint_lhs (hf_int.const_mul c) hae_le).trans ?_
  rw [integral_const_mul]; exact (mul_le_mul_of_nonneg_left hf_le (Real.exp_pos _).le).trans_eq
    (mul_one c)

private lemma adaptive_carry_zeroOffset_upper_tail_le (hβ : 0 < β) (hσMin : 0 < σMin)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, σMin ≤ σ s ω)
    (hγ_ge : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |(μ[g s | ℱ s]) ω| + β * σ s ω ^ 2 ≤ γ s ω)
    {t : ℕ} (ht : 1 ≤ t) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | L ≤ scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t} ≤
      Real.exp (-β * L) * ∑ j ∈ Finset.Ico 1 t, Real.exp (-(j : ℝ) * (β ^ 2 * σMin ^ 2 / 2)) := by
  have hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω := fun s hs ↦ (hγ_ge s hs).mono fun ω hω ↦ by
    linarith [abs_nonneg ((μ[g s | ℱ s]) ω), mul_nonneg hβ.le (sq_nonneg (σ s ω))]
  refine (measureReal_carry_ge_le_sum g γ hγ_nn ht hL).trans ?_
  have hstep : ∀ i ∈ Finset.Ico 1 t, μ.real {ω | L ≤ ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω)} ≤
      Real.exp (-β * L) * Real.exp (-(((t - i : ℕ) : ℝ) * (β ^ 2 * σMin ^ 2 / 2))) := by
    intro i hi; obtain ⟨hi1, hit⟩ := Finset.mem_Ico.mp hi; set r := β ^ 2 * σMin ^ 2 / 2
    refine (measureReal_event_le_exp_of_subgaussian hg_meas hg_bdd hsub β
      (β * L + ((t - i : ℕ) : ℝ) * r) hi1 hit.le ?_).trans_eq (by rw [← Real.exp_add]; ring_nf)
    filter_upwards [ae_ball_finset (Finset.Ico i t) fun j hj ↦
      (hσ_lo j (hi1.trans (Finset.mem_Ico.mp hj).1)).and
        (hγ_ge j (hi1.trans (Finset.mem_Ico.mp hj).1))] with ω hω hA
    have h1 : ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω) ≤
        ∑ j ∈ Finset.Ico i t, ((g j ω - (μ[g j | ℱ j]) ω) - β * σ j ω ^ 2) :=
      Finset.sum_le_sum fun j hj ↦ by linarith [(hω j hj).2, le_abs_self ((μ[g j | ℱ j]) ω)]
    have hA' : L ≤ ∑ j ∈ Finset.Ico i t, (g j ω - γ j ω) := hA
    have hmul := mul_le_mul_of_nonneg_left (hA'.trans h1) hβ.le; rw [Finset.mul_sum] at hmul
    have h2 : ((t - i : ℕ) : ℝ) * r ≤ ∑ j ∈ Finset.Ico i t, (σ j ω ^ 2 * β ^ 2 / 2) := by
      rw [show ((t - i : ℕ) : ℝ) * r = ∑ _j ∈ Finset.Ico i t, r by simp [hit.le]]
      refine Finset.sum_le_sum fun j hj ↦ ?_; simp only [r]
      nlinarith [pow_le_pow_left₀ hσMin.le (hω j hj).1 2, sq_nonneg β]
    have h3 : ∑ j ∈ Finset.Ico i t, (β * ((g j ω - (μ[g j | ℱ j]) ω) - β * σ j ω ^ 2)) +
        ∑ j ∈ Finset.Ico i t, (σ j ω ^ 2 * β ^ 2 / 2) =
        ∑ j ∈ Finset.Ico i t, (β * (g j ω - (μ[g j | ℱ j]) ω) - σ j ω ^ 2 * β ^ 2 / 2) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  rw [← Finset.mul_sum, sum_Ico_exp_nat_eq_reflect]

/-- Zero-offset two-sided tail bound for adaptive U-Clip with `γ_s = |𝔼[g_s | ℱ_s]| + β σ_s²`:
for every `t ≥ 1` and `L > 0`,
`ℙ(|Δ_t| ≥ L) ≤ 2 exp(-β L) ∑_{j=1}^{t-1} exp(-j β² σMin² / 2)`. -/
theorem adaptive_carry_zeroOffset_tail_le (hβ : 0 < β) (hσMin : 0 < σMin)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, σMin ≤ σ s ω)
    (hγ : ∀ s, 1 ≤ s → ∀ ω, γ s ω = |(μ[g s | ℱ s]) ω| + β * σ s ω ^ 2)
    {t : ℕ} (ht : 1 ≤ t) {L : ℝ} (hL : 0 < L) :
    μ.real {ω | L ≤ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|} ≤
      2 * Real.exp (-β * L) *
        ∑ j ∈ Finset.Ico 1 t, Real.exp (-(j : ℝ) * (β ^ 2 * σMin ^ 2 / 2)) := by
  have hγ_ge : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |(μ[g s | ℱ s]) ω| + β * σ s ω ^ 2 ≤ γ s ω :=
    fun s hs ↦ Eventually.of_forall fun ω ↦ (hγ s hs ω).symm.le
  have hup := adaptive_carry_zeroOffset_upper_tail_le hβ hσMin hg_meas hg_bdd hsub hσ_lo hγ_ge ht hL
  have hneg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |(-g s) ω| ≤ G := fun s hs ↦
    (hg_bdd s hs).mono fun _ hω ↦ by simpa only [Pi.neg_apply, abs_neg] using hω
  have hneg_γ : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |(μ[-g s | ℱ s]) ω| + β * σ s ω ^ 2 ≤ γ s ω :=
    fun s hs ↦ (condExp_neg (g s) (ℱ s)).mono fun ω hω ↦ by
      rw [hω, Pi.neg_apply, abs_neg, hγ s hs ω]
  have hlo := adaptive_carry_zeroOffset_upper_tail_le (g := fun s ↦ -g s) hβ hσMin
    (fun s ↦ (hg_meas s).neg) hneg_bdd (fun s hs ↦ isCondSubgaussian_neg_grad (hsub s hs))
    hσ_lo hneg_γ ht hL
  have hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω := fun s hs ↦
    Eventually.of_forall fun ω ↦ by rw [hγ s hs ω]; positivity
  linarith [measureReal_abs_carry_ge_le g γ hγ_nn t L]

/-- Zero-offset expected carry magnitude bound for adaptive U-Clip with
`γ_s = |𝔼[g_s | ℱ_s]| + β σ_s²`: for all `t ≥ 1`, `𝔼[|Δ_t|] ≤ 4 / (β³ σMin²)`. -/
theorem adaptive_carry_zeroOffset_expectation_le (hβ : 0 < β) (hσMin : 0 < σMin)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, σMin ≤ σ s ω)
    (hγ : ∀ s, 1 ≤ s → ∀ ω, γ s ω = |(μ[g s | ℱ s]) ω| + β * σ s ω ^ 2) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ∂μ ≤ 4 / (β ^ 3 * σMin ^ 2) := by
  have hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s) := fun s hs ↦ by
    obtain ⟨hσ_sm, _, _⟩ := isCondSubgaussian_iff.mp (hsub s hs)
    have hgb_sm : StronglyMeasurable[ℱ s] (μ[g s | ℱ s]) := stronglyMeasurable_condExp
    let : MeasurableSpace Ω := ℱ s
    rw [show γ s = fun ω ↦ |(μ[g s | ℱ s]) ω| + β * σ s ω ^ 2 from funext (hγ s hs)]
    exact hgb_sm.norm.add ((hσ_sm.pow 2).const_mul β)
  have hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω := fun s hs ↦
    Eventually.of_forall fun ω ↦ by rw [hγ s hs ω]; positivity
  have hint := integrable_abs_scalarUClipCarry hg_meas hγ_meas hg_bdd hγ_nn ht
  set r := β ^ 2 * σMin ^ 2 / 2; have hr : 0 < r := by positivity
  refine (integral_le_of_tail_exp_le (fun _ ↦ abs_nonneg _) hint (C := 2 * r⁻¹) (a := β)
    (by positivity) hβ fun ε hε ↦ ?_).trans_eq
    (by simp only [r]; field_simp [hβ.ne', hσMin.ne']; ring)
  exact (adaptive_carry_zeroOffset_tail_le hβ hσMin hg_meas hg_bdd hsub hσ_lo hγ ht hε).trans
    ((mul_le_mul_of_nonneg_left (sum_Ico_exp_nat_le_inv hr t) (by positivity)).trans_eq (by ring))

/-- Monotonicity of the adaptive U-Clip high-probability upper bound when replacing
`2 * adaptiveCarryMin β σMin t` by `β⁻² σMin⁻²`. -/
theorem adaptive_highProb_rhs_mono {δ : ℝ} (hβ : 0 < β) (hσMin : 0 < σMin) (hδ : 0 < δ)
    {t : ℕ} (ht : 1 ≤ t) :
    (2 / β) * Real.log (2 * adaptiveCarryMin β σMin t / δ) + (2 + β) * G ≤
      (2 / β) * Real.log (β⁻¹ ^ 2 * σMin⁻¹ ^ 2 / δ) + (2 + β) * G := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hm_pos : 0 < adaptiveCarryMin β σMin t := by
    rw [adaptiveCarryMin_def]; exact lt_min ht_pos (by positivity)
  have hm_le : 2 * adaptiveCarryMin β σMin t ≤ β⁻¹ ^ 2 * σMin⁻¹ ^ 2 := by
    rw [adaptiveCarryMin_def]; linarith [min_le_right (t : ℝ) (β⁻¹ ^ 2 * σMin⁻¹ ^ 2 / 2)]
  gcongr

private lemma scalarUClipCarry_eq_zero_of_abs_le {g γ : ℕ → ℝ} {t : ℕ}
    (hle : ∀ s ∈ Finset.Ico 1 t, |g s| ≤ γ s) : scalarUClipCarry g γ t = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
      have ih' := ih fun s hs ↦ hle s (Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.trans (by omega)⟩)
      rw [scalarUClipCarry_succ g γ ht1, scalarUClipUpdate_def, ih', add_zero,
        coordClip_eq_self_of_abs_le (hle t (Finset.mem_Ico.mpr ⟨ht1, by omega⟩)), sub_self]

/-- High-probability carry bound for adaptive U-Clip with
`γ_s = |𝔼[g_s | ℱ_s]| + β σ_s² ≤ (1 + β) G` and `σ_s ≥ σMin > 0`: for every `t ≥ 1` and `0 < δ`,
with probability at least `1 - δ`, `|Δ_t| ≤ (2 / β) log(2 m_t / δ) + (2 + β) G` where
`m_t = adaptiveCarryMin β σMin t`. -/
theorem prop_adaptive_clipping_highProb {δ : ℝ} (hG : 0 < G) (hβ : 0 < β) (hσMin : 0 < σMin)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, σMin ≤ σ s ω)
    (hγ : ∀ s, 1 ≤ s → ∀ ω, γ s ω = |(μ[g s | ℱ s]) ω| + β * σ s ω ^ 2)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ (1 + β) * G)
    {t : ℕ} (ht : 1 ≤ t) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ≤
      (2 / β) * Real.log (2 * adaptiveCarryMin β σMin t / δ) + (2 + β) * G} := by
  set mt := adaptiveCarryMin β σMin t
  set L := (2 / β) * Real.log (2 * mt / δ) + (2 + β) * G
  let A : Set Ω := {ω | |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ≤ L}
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · linarith [measureReal_nonneg (μ := μ) (s := A)]
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have ht_ge1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
    have hmt_pos : 0 < mt := by
      rw [show mt = adaptiveCarryMin β σMin t from rfl, adaptiveCarryMin_def]
      exact lt_min ht_pos (by positivity)
    have hL_pos : 0 < L := by
      rcases le_or_gt 1 (2 * mt / δ) with hge1 | hlt1
      · have : 0 ≤ (2 / β) * Real.log (2 * mt / δ) :=
          mul_nonneg (by positivity) (Real.log_nonneg hge1)
        linarith [show 0 < (2 + β) * G by positivity]
      · have hmt_eq : mt = β⁻¹ ^ 2 * σMin⁻¹ ^ 2 / 2 := by
          rw [show mt = adaptiveCarryMin β σMin t from rfl, adaptiveCarryMin_def]
          refine min_eq_right ?_; by_contra hlt; push Not at hlt
          have hmt_t : mt = (t : ℝ) := by
            rw [show mt = adaptiveCarryMin β σMin t from rfl, adaptiveCarryMin_def]
            exact min_eq_left hlt.le
          linarith [(one_lt_div hδ).mpr (by rw [hmt_t]; linarith : δ < 2 * mt)]
        obtain ⟨ω₀, hσ0, hγ0⟩ := ((hσ_lo 1 le_rfl).and (hγ_bdd 1 le_rfl)).exists
        have hβσ : β ^ 2 * σMin ^ 2 ≤ (1 + β) * (β * G) := by
          rw [hγ 1 le_rfl ω₀] at hγ0
          have h1 : β * σMin ^ 2 ≤ (1 + β) * G := by
            nlinarith [abs_nonneg ((μ[g 1 | ℱ 1]) ω₀), pow_le_pow_left₀ hσMin.le hσ0 2]
          nlinarith
        have hinv_le : ((1 + β) * (β * G))⁻¹ ≤ 2 * mt / δ :=
          (inv_anti₀ (by positivity) hβσ).trans ((by rw [hmt_eq]; field_simp [hβ.ne', hσMin.ne'] :
            (β ^ 2 * σMin ^ 2)⁻¹ = 2 * mt).trans_le (le_div_self (by positivity) hδ hδ1.le))
        have hlog_ge : -Real.log ((1 + β) * (β * G)) ≤ Real.log (2 * mt / δ) := by
          rw [← Real.log_inv]; exact Real.log_le_log (by positivity) hinv_le
        set y := (1 + β) * (β * G) / 2; have hy_pos : 0 < y := by positivity
        have hlog_le : Real.log ((1 + β) * (β * G)) ≤ y := by
          rw [show (1 + β) * (β * G) = 2 * y by ring, Real.log_mul (by norm_num) hy_pos.ne']
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.log_le_sub_one_of_pos hy_pos]
        have hmul := mul_le_mul_of_nonneg_left (by linarith : -y ≤ Real.log (2 * mt / δ))
          (by positivity : 0 ≤ 2 / β)
        have hsimp : (2 / β) * (-y) + (2 + β) * G = G := by
          simp only [y]; field_simp [hβ.ne']; ring
        linarith
    by_cases hall : ∀ j ∈ Finset.Ico 1 t, ∀ᵐ ω ∂μ, G ≤ γ j ω
    · have haeA : ∀ᵐ ω ∂μ, ω ∈ A := by
        filter_upwards [ae_ball_finset (Finset.Ico 1 t) fun j hj ↦
          (hg_bdd j (Finset.mem_Ico.mp hj).1).and (hall j hj)] with ω hω
        simp [A, scalarUClipCarry_eq_zero_of_abs_le fun j hj ↦ (hω j hj).1.trans (hω j hj).2,
          hL_pos.le]
      have h0 : μ Aᶜ = 0 := mem_ae_iff.mp haeA
      refine one_sub_le_measureReal_of_compl_le ?_
      rw [measureReal_def, show {ω | |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ≤ L}ᶜ =
        Aᶜ from rfl, h0]
      simpa using hδ.le
    · simp only [not_forall] at hall; obtain ⟨j₀, hj₀_in, hj₀_not⟩ := hall
      have hβσ_lt : β * σMin ^ 2 < G := by
        by_contra hge; push Not at hge
        exact hj₀_not ((hσ_lo j₀ (Finset.mem_Ico.mp hj₀_in).1).mono fun ω hσω ↦ by
          rw [hγ j₀ (Finset.mem_Ico.mp hj₀_in).1 ω]
          nlinarith [abs_nonneg ((μ[g j₀ | ℱ j₀]) ω), pow_le_pow_left₀ hσMin.le hσω 2])
      set r := β ^ 2 * σMin ^ 2 / 2; have hr : 0 < r := by positivity
      have h4r_lt : 4 * r < β * (2 + β) * G := by simp only [r]; nlinarith
      have hcompl_sub : Aᶜ ⊆
          {ω | L ≤ |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t|} := fun ω hω ↦ by
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω; exact hω.le
      refine one_sub_le_measureReal_of_compl_le ((measureReal_mono hcompl_sub).trans
        ((adaptive_carry_zeroOffset_tail_le hβ hσMin hg_meas hg_bdd hsub hσ_lo hγ ht
          hL_pos).trans ?_))
      have hexpL : Real.exp (-β * L) = (δ / (2 * mt)) ^ 2 * Real.exp (-β * (2 + β) * G) := by
        have hlin : -β * L = -(Real.log (2 * mt / δ) + Real.log (2 * mt / δ)) +
            (-β * (2 + β) * G) := by simp only [L]; field_simp [hβ.ne']; ring
        rw [hlin, Real.exp_add, Real.exp_neg, Real.exp_add, Real.exp_log (by positivity)]
        field_simp [hmt_pos.ne', hδ.ne']
      rw [hexpL, ← mul_assoc]
      rcases le_total (t : ℝ) (β⁻¹ ^ 2 * σMin⁻¹ ^ 2 / 2) with hmin | hmin
      · have hmt_t : mt = (t : ℝ) := by
          rw [show mt = adaptiveCarryMin β σMin t from rfl, adaptiveCarryMin_def]
          exact min_eq_left hmin
        rw [hmt_t]; rcases eq_or_lt_of_le ht with rfl | ht2
        · simp [hδ.le]
        · have hsum_t : ∑ j ∈ Finset.Ico 1 t, Real.exp (-(j : ℝ) * r) ≤ (t : ℝ) :=
            (Finset.sum_le_sum fun j _ ↦ Real.exp_le_one_iff.mpr
              (by have := Nat.cast_nonneg (α := ℝ) j; nlinarith)).trans
              (by simp [ht])
          have hexp_le1 : Real.exp (-β * (2 + β) * G) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          have hprod_le : 2 * (δ / (2 * (t : ℝ))) ^ 2 * Real.exp (-β * (2 + β) * G) *
              ∑ j ∈ Finset.Ico 1 t, Real.exp (-(j : ℝ) * r) ≤
              2 * (δ / (2 * (t : ℝ))) ^ 2 * 1 * (t : ℝ) := by gcongr
          refine hprod_le.trans ?_
          rw [show 2 * (δ / (2 * (t : ℝ))) ^ 2 * 1 * (t : ℝ) = δ * (δ / (2 * (t : ℝ))) by
            field_simp [ht_pos.ne']]
          exact mul_le_of_le_one_right hδ.le ((div_le_one (by positivity)).mpr (by linarith))
      · have hmt_r : mt = (4 * r)⁻¹ := by
          rw [show mt = adaptiveCarryMin β σMin t from rfl, adaptiveCarryMin_def, min_eq_right hmin]
          simp only [r]; field_simp [hβ.ne', hσMin.ne']; norm_num
        rw [hmt_r]
        have hsum_r := sum_Ico_exp_nat_le_inv hr t
        have hexp_4r : Real.exp (-β * (2 + β) * G) ≤ Real.exp (-(4 * r)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hprod_le : 2 * (δ / (2 * (4 * r)⁻¹)) ^ 2 * Real.exp (-β * (2 + β) * G) *
            ∑ j ∈ Finset.Ico 1 t, Real.exp (-(j : ℝ) * r) ≤
            2 * (δ / (2 * (4 * r)⁻¹)) ^ 2 * Real.exp (-(4 * r)) * r⁻¹ := by gcongr
        refine hprod_le.trans ?_
        rw [show 2 * (δ / (2 * (4 * r)⁻¹)) ^ 2 * Real.exp (-(4 * r)) * r⁻¹ =
          δ * (δ * (8 * r * Real.exp (-(4 * r)))) by field_simp [hr.ne']; ring]
        have h8r : 8 * r ≤ Real.exp (4 * r) := by
          have h1 : 4 * r ≤ Real.exp (4 * r - 1) := by linarith [Real.add_one_le_exp (4 * r - 1)]
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc 8 * r = 2 * (4 * r) := by ring
            _ ≤ Real.exp 1 * Real.exp (4 * r - 1) :=
              mul_le_mul h2 h1 (by positivity) (by positivity)
            _ = Real.exp (4 * r) := by rw [← Real.exp_add]; ring_nf
        have hfac1 : 8 * r * Real.exp (-(4 * r)) ≤ 1 := by
          rw [Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
        exact mul_le_of_le_one_right hδ.le (by nlinarith [Real.exp_pos (-(4 * r))])

/-- Horizon-independent high-probability carry bound for adaptive U-Clip: with probability at least
`1 - δ`, `|Δ_t| ≤ (2 / β) log(β⁻² σMin⁻² / δ) + (2 + β) G`. -/
theorem prop_adaptive_clipping_highProb_loose {δ : ℝ} (hG : 0 < G) (hβ : 0 < β) (hσMin : 0 < σMin)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, σMin ≤ σ s ω)
    (hγ : ∀ s, 1 ≤ s → ∀ ω, γ s ω = |(μ[g s | ℱ s]) ω| + β * σ s ω ^ 2)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ (1 + β) * G) {t : ℕ} (ht : 1 ≤ t) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ≤
      (2 / β) * Real.log (β⁻¹ ^ 2 * σMin⁻¹ ^ 2 / δ) + (2 + β) * G} :=
  (prop_adaptive_clipping_highProb hG hβ hσMin hg_meas hg_bdd hsub hσ_lo hγ hγ_bdd ht hδ).trans
    (measureReal_mono fun _ hω ↦ le_trans hω (adaptive_highProb_rhs_mono hβ hσMin hδ ht))

/-- Expected carry magnitude bound for adaptive U-Clip with `(2 + β) G` offset: for all `t ≥ 1`,
`𝔼[|Δ_t|] ≤ 8 / (β³ σMin²) + (2 + β) G`. -/
theorem prop_adaptive_clipping_expectation (hG : 0 < G) (hβ : 0 < β) (hσMin : 0 < σMin)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hsub : ∀ s, 1 ≤ s → IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω - (μ[g s | ℱ s]) ω) (σ s))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, σMin ≤ σ s ω)
    (hγ : ∀ s, 1 ≤ s → ∀ ω, γ s ω = |(μ[g s | ℱ s]) ω| + β * σ s ω ^ 2)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ (1 + β) * G) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ∂μ ≤
      8 / (β ^ 3 * σMin ^ 2) + (2 + β) * G := by
  obtain ⟨ω₀, hσ0, hγ0⟩ := ((hσ_lo 1 le_rfl).and (hγ_bdd 1 le_rfl)).exists
  have hγ_nn : 0 ≤ γ 1 ω₀ := by
    rw [hγ 1 le_rfl ω₀]; nlinarith [abs_nonneg ((μ[g 1 | ℱ 1]) ω₀), pow_le_pow_left₀ hσMin.le hσ0 2]
  have hzero := adaptive_carry_zeroOffset_expectation_le hβ hσMin hg_meas hg_bdd hsub hσ_lo hγ ht
  have h48 : 4 / (β ^ 3 * σMin ^ 2) ≤ 8 / (β ^ 3 * σMin ^ 2) := by gcongr; norm_num
  linarith

end AdaptiveClipping

/-! ### 6. Proportional adaptive clipping and convex linearization -/

/-- Proportional adaptive clipping threshold `c * |gbar|` scaling linearly with the conditional
mean gradient magnitude. -/
def propAdaptiveClipRegion (c gbar : ℝ) : ℝ := c * |gbar|

/-- Definitional unfolding of `propAdaptiveClipRegion`. -/
theorem propAdaptiveClipRegion_def (c gbar : ℝ) : propAdaptiveClipRegion c gbar = c * |gbar| := by
  rfl

/-- Quantitative margin bound for proportional adaptive clipping `γ_s = c |𝔼[g_s | ℱ_s]|`:
if `(c - 1) |𝔼[g_s | ℱ_s]| ≥ α > 0` a.s. and `𝔼[|Δ_t|] ≥ b > 0`, then `α³ ≤ 4 G⁴ / b`. -/
theorem propAdaptiveClip_margin_cube_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {g γ : ℕ → Ω → ℝ} {c G α b : ℝ} {t : ℕ}
    (hG : 0 < G) (hα : 0 < α) (hb : 0 < b) (ht : 1 ≤ t)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hγ : ∀ s, 1 ≤ s → ∀ ω, γ s ω = propAdaptiveClipRegion c ((μ[g s | ℱ s]) ω))
    (hmargin : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ (c - 1) * |(μ[g s | ℱ s]) ω|)
    (hcarry_lo : b ≤ ∫ ω, |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ∂μ) :
    α ^ 3 ≤ 4 * G ^ 4 / b := by
  have hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s) := fun s hs ↦ by
    have hgb_sm : StronglyMeasurable[ℱ s] (μ[g s | ℱ s]) := stronglyMeasurable_condExp
    let : MeasurableSpace Ω := ℱ s
    rw [show γ s = fun ω ↦ c * |(μ[g s | ℱ s]) ω| by
      ext ω; rw [hγ s hs ω, propAdaptiveClipRegion_def]]
    exact hgb_sm.norm.const_mul c
  have hmarg' : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω| := fun s hs ↦
    (hmargin s hs).mono fun ω hω ↦ by rw [hγ s hs ω, propAdaptiveClipRegion_def]; linarith
  have hexp := carry_zeroOffset_expectation_le hG hα hg_meas hγ_meas hg_bdd hmarg' ht
  have hcle := carryConst_le hα hG
  have hb_le : b ≤ 4 * G ^ 4 / α ^ 3 := hcarry_lo.trans (hexp.trans
    ((by gcongr : 2 * carryConst α G * G ^ 2 / α ≤ 2 * (2 * G ^ 2 / α ^ 2) * G ^ 2 / α).trans_eq
      (by field_simp [hα.ne']; ring)))
  rw [le_div_iff₀ hb]; linarith [(le_div_iff₀ (by positivity : 0 < α ^ 3)).mp hb_le]

/-- Under proportional adaptive clipping `γ_s = c |𝔼[g_s | ℱ_s]|` with bounded gradients,
unbounded expected carry `sup_t 𝔼[|Δ_t|] = ∞` precludes any uniform positive lower bound `α > 0`
on `(c - 1) |𝔼[g_s | ℱ_s]|`. -/
theorem propAdaptiveClip_no_uniform_margin_of_unbounded_carry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {g γ : ℕ → Ω → ℝ} {c G : ℝ}
    (hG : 0 < G) (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, |g s ω| ≤ G)
    (hγ : ∀ s, 1 ≤ s → ∀ ω, γ s ω = propAdaptiveClipRegion c ((μ[g s | ℱ s]) ω))
    (hunbdd : ∀ M : ℝ, ∃ t, 1 ≤ t ∧
      M < ∫ ω, |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ∂μ) :
    ¬ ∃ α > 0, ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ (c - 1) * |(μ[g s | ℱ s]) ω| := by
  rintro ⟨α, hα, hmargin⟩
  obtain ⟨t, ht, hgt⟩ := hunbdd (4 * G ^ 4 / α ^ 3)
  set b := ∫ ω, |scalarUClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t| ∂μ
  have hb_pos : 0 < b := lt_trans (by positivity) hgt
  have hcube := propAdaptiveClip_margin_cube_le hG hα hb_pos ht hg_meas hg_bdd hγ hmargin le_rfl
  have hlt : 4 * G ^ 4 / b < α ^ 3 := by
    rw [div_lt_iff₀ hb_pos]; linarith [(div_lt_iff₀ (by positivity : 0 < α ^ 3)).mp hgt]
  linarith

/-- Convex first-order linearization bound on a domain `X` around `xStar ∈ X`: if `x ∈ X`,
`‖x - xStar‖ ≤ R`, and `gbar ∈ Optimization.subdiffOn X f x`, then
`f x - f xStar ≤ R * ‖gbar‖`. -/
theorem subgrad_linearization_gap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {f : E → ℝ} {x xStar gbar : E} {R : ℝ} (hx : x ∈ X) (hxStar : xStar ∈ X)
    (hg : gbar ∈ Optimization.subdiffOn X f x) (hR : ‖x - xStar‖ ≤ R) :
    f x - f xStar ≤ R * ‖gbar‖ := by
  have hsub := (Optimization.mem_subdiffOn_iff hx).mp hg xStar hxStar
  have h1 : f x - f xStar ≤ ⟪gbar, x - xStar⟫_ℝ := by
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at hsub; linarith
  exact h1.trans ((real_inner_le_norm gbar (x - xStar)).trans
    ((mul_le_mul_of_nonneg_left hR (norm_nonneg gbar)).trans_eq (mul_comm _ _)))

/-- Qualitative best-iterate convergence on a bounded domain `X`: if `xStar ∈ X` minimizes `f` on
`X`, every iterate `x_t ∈ X` (`t ≥ 1`) satisfies `‖x_t - xStar‖ ≤ R` with subgradient
`gbar_t ∈ Optimization.subdiffOn X f (x_t)`, and `inf_{t ≥ 1} ‖gbar_t‖ = 0`, then
`inf_{t ≥ 1} (f(x_t) - f(xStar)) = 0`. -/
theorem iInf_gap_eq_zero_of_iInf_subgrad_norm_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {f : E → ℝ} {x gbar : ℕ → E} {xStar : E} {R : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn f X xStar) (hR : 0 ≤ R)
    (hx : ∀ t, 1 ≤ t → x t ∈ X ∧ ‖x t - xStar‖ ≤ R)
    (hg : ∀ t, 1 ≤ t → gbar t ∈ Optimization.subdiffOn X f (x t))
    (hinf : (⨅ t : {t : ℕ // 1 ≤ t}, ‖gbar t.1‖) = 0) :
    (⨅ t : {t : ℕ // 1 ≤ t}, (f (x t.1) - f xStar)) = 0 := by
  have : Nonempty {t : ℕ // 1 ≤ t} := ⟨⟨1, le_rfl⟩⟩
  have hbdd_gap : BddBelow (Set.range fun t : {t : ℕ // 1 ≤ t} ↦ f (x t.1) - f xStar) :=
    ⟨0, Set.forall_mem_range.mpr fun t ↦ sub_nonneg.mpr (hmin (hx t.1 t.2).1)⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_ciInf fun t ↦ sub_nonneg.mpr (hmin (hx t.1 t.2).1))
  rw [zero_add]; rcases eq_or_lt_of_le hR with rfl | hR_pos
  · refine (ciInf_le hbdd_gap ⟨1, le_rfl⟩).trans ?_
    linarith [subgrad_linearization_gap_le (hx 1 le_rfl).1 hxStar (hg 1 le_rfl) (hx 1 le_rfl).2]
  · obtain ⟨t₀, ht₀⟩ := (ciInf_lt_iff
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩).mp
      (by rw [hinf]; positivity : (⨅ t : {t : ℕ // 1 ≤ t}, ‖gbar t.1‖) < ε / R)
    refine (ciInf_le hbdd_gap t₀).trans ((subgrad_linearization_gap_le (hx t₀.1 t₀.2).1 hxStar
      (hg t₀.1 t₀.2) (hx t₀.1 t₀.2).2).trans ?_)
    exact ((mul_lt_mul_of_pos_left ht₀ hR_pos).trans_eq (mul_div_cancel₀ ε hR_pos.ne')).le

end Papers.arxiv_2302_02971
