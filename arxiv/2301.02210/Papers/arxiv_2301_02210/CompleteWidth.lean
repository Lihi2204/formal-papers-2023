module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kann and Michelle Feng, "A Repulsive
   Bounded-Confidence Model of Opinion Dynamics in Polarized Communities", arXiv:2301.02210 (v1),
   https://arxiv.org/abs/2301.02210v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Neighborhoods
public import Papers.arxiv_2301_02210.Defs
public import Papers.arxiv_2301_02210.SpreadMetrics
public import Papers.arxiv_2301_02210.StepAveraging
public import Papers.arxiv_2301_02210.StepComparison
public import Papers.arxiv_2301_02210.CompleteSpanBound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convergence and Exact Width on Complete Repulsive Networks

This module formalizes **Theorem `thm:width`** (`ex_article.tex:427–449`) of Claudia Kann and
Michelle Feng, *A Repulsive Bounded-Confidence Model of Opinion Dynamics in Polarized Communities*
(`arXiv:2301.02210v1`): on `SignedOpinionNetwork.completeRepulsive V`, whenever all initial
pairwise opinion distances satisfy `|x₀ i - x₀ j| < c`, the trajectory converges to a limiting
profile `xT : V → ℝ` whose opinion span equals `(|V| - 1) * c`.

## Main declarations

- `Papers.arxiv_2301_02210.completeRepulsive_converges_and_span`: convergence of
  `repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀` to a limit `xT` with
  `opinionSpan xT = (|V| - 1) * c`.

## Source correspondence

`ex_article.tex`:
- Section 4 (, lines 427–449, Theorem `thm:width`):
  `completeRepulsive_converges_and_span`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02210

open Filter
open scoped Topology

/-! ### Auxiliary order, sum, finset, and step helpers -/

section Helpers

private theorem ev_gt {f : ℕ → ℝ} {L a : ℝ} (ha : a < L)
    (hf : Tendsto f atTop (𝓝 L)) : ∀ᶠ t in atTop, a < f t :=
  hf (Ioi_mem_nhds ha)

private theorem ev_lt {f : ℕ → ℝ} {L b : ℝ} (hb : L < b)
    (hf : Tendsto f atTop (𝓝 L)) : ∀ᶠ t in atTop, f t < b :=
  hf (Iio_mem_nhds hb)

private theorem sum_const_le {α : Type*} {s : Finset α} {f : α → ℝ} {b : ℝ}
    (h : ∀ x ∈ s, b ≤ f x) : (s.card : ℝ) * b ≤ ∑ x ∈ s, f x := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

private theorem sum_le_const {α : Type*} {s : Finset α} {f : α → ℝ} {b : ℝ}
    (h : ∀ x ∈ s, f x ≤ b) : ∑ x ∈ s, f x ≤ (s.card : ℝ) * b := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

private theorem filter_notMem_range_nonempty {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k < Fintype.card V) (v : Fin k → V) :
    (Finset.univ.filter (fun m : V ↦ m ∉ Set.range v)).Nonempty := by
  have hlt : (Finset.univ.image v).card < (Finset.univ : Finset V).card := by
    calc (Finset.univ.image v).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
      _ < Fintype.card V := hk
      _ = (Finset.univ : Finset V).card := rfl
  obtain ⟨m, hm_univ, hm_nimg⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨m, Finset.mem_filter.mpr ⟨hm_univ, fun ⟨r, hr⟩ ↦
    hm_nimg (Finset.mem_image_of_mem v (Finset.mem_univ r) |> fun h ↦ hr ▸ h)⟩⟩

private theorem injective_snoc {V : Type*} {k : ℕ} {v : Fin k → V} (hinj : Function.Injective v)
    {w : V} (hw : w ∉ Set.range v) : Function.Injective (Fin.snoc v w) := by
  intro a b hab
  by_cases ha : a.val < k <;> by_cases hb : b.val < k
  · rw [show a = Fin.castSucc ⟨a.val, ha⟩ from Fin.ext rfl,
      show b = Fin.castSucc ⟨b.val, hb⟩ from Fin.ext rfl,
      Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
    exact Fin.ext (congrArg (fun z : Fin k ↦ z.val) (hinj hab))
  · have hb_eq : b = Fin.last k := Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
    rw [show a = Fin.castSucc ⟨a.val, ha⟩ from Fin.ext rfl, hb_eq,
      Fin.snoc_castSucc, Fin.snoc_last] at hab
    exact (hw ⟨⟨a.val, ha⟩, hab⟩).elim
  · have ha_eq : a = Fin.last k := Fin.ext (by have := a.isLt; simp only [Fin.val_last]; omega)
    rw [ha_eq, show b = Fin.castSucc ⟨b.val, hb⟩ from Fin.ext rfl,
      Fin.snoc_last, Fin.snoc_castSucc] at hab
    exact (hw ⟨⟨b.val, hb⟩, hab.symm⟩).elim
  · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)

private theorem denom_completeRepulsive_le_card {V : Type*} [LinearOrder V] [Fintype V]
    {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) :
    1 + ((upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i).card : ℝ) +
      ((lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i).card : ℝ) ≤
      (Fintype.card V : ℝ) := by
  let G := SignedOpinionNetwork.completeRepulsive V
  have hcard :
      1 + (upperRepNeighbors G c x i).card + (lowerRepNeighbors G c x i).card =
        (activeNeighbors G c x i).card := by
    rw [card_activeNeighbors, posNeighbors_completeRepulsive hc, Finset.card_singleton]
  have hle : (activeNeighbors G c x i).card ≤ Fintype.card V := Finset.card_le_univ _
  exact_mod_cast hcard.symm ▸ hle

private theorem mul_step_sub_eq {V : Type*} [LinearOrder V] [Fintype V] {c : ℝ} (hc : 0 < c)
    (x : V → ℝ) (i : V) (L : ℝ) :
    let G := SignedOpinionNetwork.completeRepulsive V
    let D : ℝ := 1 + ((upperRepNeighbors G c x i).card : ℝ) +
      ((lowerRepNeighbors G c x i).card : ℝ)
    D * (repulsiveStep G c x i - L) =
      (x i - L) +
        ∑ u ∈ upperRepNeighbors G c x i, (x u - c - L) +
        ∑ l ∈ lowerRepNeighbors G c x i, (x l + c - L) := by
  intro G D
  have hD_pos : 0 < D := by positivity
  rw [repulsiveStep_completeRepulsive_eq_average hc, mul_sub, mul_div_cancel₀ _ hD_pos.ne']
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, D]
  ring

end Helpers

/-! ### Extremal monotonicity and convergence of the highest opinion -/

section ExtremalConvergence

private theorem highest_step_ge_self {V : Type*} [LinearOrder V] [Fintype V] {c : ℝ} (hc : 0 < c)
    {y : V → ℝ} {i : V} (hmax : ∀ j ≠ i, y j < y i) :
    y i ≤ repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c y i := by
  let G := SignedOpinionNetwork.completeRepulsive V
  have hU_empty : upperRepNeighbors G c y i = ∅ := by
    ext k
    simp only [G, mem_upperRepNeighbors_completeRepulsive_iff, Finset.notMem_empty, iff_false]
    rintro (⟨hy, _⟩ | ⟨heq, hik⟩)
    · exact lt_irrefl _ ((hmax k fun h ↦ by subst h; exact lt_irrefl _ hy).trans hy)
    · exact (hmax k (ne_of_gt hik)).ne heq
  rw [repulsiveStep_completeRepulsive_eq_average hc, hU_empty, Finset.sum_empty,
    Finset.card_empty]
  simp only [CharP.cast_eq_zero, add_zero]
  rw [le_div_iff₀ (by positivity)]
  have hL := sum_const_le (s := lowerRepNeighbors G c y i) (f := fun k ↦ y k + c) (b := y i)
    fun k hk ↦ by linarith [(mem_lowerRep_completeRepulsive_bounds hc hk).1]
  linarith

private theorem lowest_step_le_self {V : Type*} [LinearOrder V] [Fintype V] {c : ℝ} (hc : 0 < c)
    {y : V → ℝ} {i : V} (hmin : ∀ j ≠ i, y i < y j) :
    repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c y i ≤ y i := by
  let G := SignedOpinionNetwork.completeRepulsive V
  have hL_empty : lowerRepNeighbors G c y i = ∅ := by
    ext k
    simp only [G, mem_lowerRepNeighbors_completeRepulsive_iff, Finset.notMem_empty, iff_false]
    rintro (⟨hy, _⟩ | ⟨heq, hki⟩)
    · exact lt_irrefl _ ((hmin k fun h ↦ by subst h; exact lt_irrefl _ hy).trans hy)
    · exact (hmin k (ne_of_lt hki)).ne heq.symm
  rw [repulsiveStep_completeRepulsive_eq_average hc, hL_empty, Finset.sum_empty,
    Finset.card_empty]
  simp only [CharP.cast_eq_zero, add_zero]
  rw [div_le_iff₀ (by positivity)]
  have hU := sum_le_const (s := upperRepNeighbors G c y i) (f := fun k ↦ y k - c) (b := y i)
    fun k hk ↦ by linarith [(mem_upperRep_completeRepulsive_bounds hc hk).2]
  linarith

private theorem extremal_top_converges {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
    {c : ℝ} {x₀ : V → ℝ} (hinit : ∀ i j : V, |x₀ i - x₀ j| < c) :
    let G := SignedOpinionNetwork.completeRepulsive V
    let v_top := (Finset.univ.filter (fun i ↦ ∀ k, x₀ k ≤ x₀ i)).max' (argmaxSet_nonempty x₀)
    ∃ L₀ : ℝ,
      Tendsto (fun t ↦ repulsiveTrajectory G c x₀ t v_top) atTop (𝓝 L₀) ∧
      ∀ t ≥ 1, ∀ j ≠ v_top,
        repulsiveTrajectory G c x₀ t j < repulsiveTrajectory G c x₀ t v_top := by
  intro G v_top
  have hc : 0 < c := pos_of_forall_abs_sub_lt hinit
  let x := repulsiveTrajectory G c x₀
  let v_bot := (Finset.univ.filter (fun i ↦ ∀ k, x₀ i ≤ x₀ k)).min' (argminSet_nonempty x₀)
  have htop_strict : ∀ t ≥ 1, ∀ j ≠ v_top, x t j < x t v_top := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; simpa [x] using completeRepulsive_step_argmax_strict hc x₀
      · rw [show x (t + 1) = repulsiveStep G c (x t) from repulsiveTrajectory_succ G c x₀ t]
        exact completeRepulsive_step_highest_strict hc (ih (by omega))
  have hbot_strict : ∀ t ≥ 1, ∀ j ≠ v_bot, x t v_bot < x t j := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; simpa [x] using completeRepulsive_step_argmin_strict hc x₀
      · rw [show x (t + 1) = repulsiveStep G c (x t) from repulsiveTrajectory_succ G c x₀ t]
        exact completeRepulsive_step_lowest_strict hc (ih (by omega))
  have htop_mono : Monotone (fun t ↦ x (t + 1) v_top) :=
    monotone_nat_of_le_succ fun t ↦ by
      rw [show x (t + 2) v_top = repulsiveStep G c (x (t + 1)) v_top from
        congrFun (repulsiveTrajectory_succ G c x₀ (t + 1)) v_top]
      exact highest_step_ge_self hc (htop_strict (t + 1) (by omega))
  have hbot_anti : Antitone (fun t ↦ x (t + 1) v_bot) :=
    antitone_nat_of_succ_le fun t ↦ by
      rw [show x (t + 2) v_bot = repulsiveStep G c (x (t + 1)) v_bot from
        congrFun (repulsiveTrajectory_succ G c x₀ (t + 1)) v_bot]
      exact lowest_step_le_self hc (hbot_strict (t + 1) (by omega))
  have hbdd : BddAbove (Set.range (fun t ↦ x (t + 1) v_top)) := by
    refine ⟨x 1 v_bot + ((Fintype.card V : ℝ) - 1) * c, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h1 := sub_le_opinionSpan (x (t + 1)) v_top v_bot
    have h2 := completeRepulsive_trajectory_opinionSpan_le hinit (t + 1)
    have h3 : x (t + 1) v_bot ≤ x 1 v_bot := hbot_anti (Nat.zero_le t)
    linarith
  have hL : Tendsto (fun t ↦ x (t + 1) v_top) atTop (𝓝 (⨆ t, x (t + 1) v_top)) :=
    tendsto_atTop_ciSup htop_mono hbdd
  exact ⟨⨆ t, x (t + 1) v_top, (tendsto_add_atTop_iff_nat 1).mp hL, htop_strict⟩

end ExtremalConvergence

/-! ### Top-down peeling induction (`ex_article.tex:437–448`) -/

section TopDownPeeling

private theorem max_remaining_tendsto {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
    {c : ℝ} {x₀ : V → ℝ} (hinit : ∀ i j : V, |x₀ i - x₀ j| < c)
    {L₀ : ℝ} {k : ℕ} (hk_pos : 1 ≤ k) (v : Fin k → V)
    (htend : ∀ r : Fin k, Tendsto (fun t ↦
      repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t (v r))
      atTop (𝓝 (L₀ - (r : ℝ) * c)))
    (hsep_rem : ∀ᶠ t in atTop, ∀ m : V, m ∉ Set.range v →
      repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t m <
        repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t
          (v ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩))
    (hR : (Finset.univ.filter (fun m : V ↦ m ∉ Set.range v)).Nonempty) :
    Tendsto (fun t ↦ (Finset.univ.filter (fun m : V ↦ m ∉ Set.range v)).sup' hR
      (repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t))
      atTop (𝓝 (L₀ - (k : ℝ) * c)) := by
  classical
  let G := SignedOpinionNetwork.completeRepulsive V
  let x := repulsiveTrajectory G c x₀
  have hc : 0 < c := pos_of_forall_abs_sub_lt hinit
  let R : Finset V := Finset.univ.filter (fun m : V ↦ m ∉ Set.range v)
  let S : Finset V := Finset.univ.filter (fun m : V ↦ m ∈ Set.range v)
  let M : ℕ → ℝ := fun t ↦ R.sup' hR (x t)
  let r_last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩
  let v_last : V := v r_last
  let L_last : ℝ := L₀ - ((k : ℝ) - 1) * c
  have hv_last_cast : (r_last : ℝ) = (k : ℝ) - 1 := by
    simp only [r_last]; rw [Nat.cast_sub hk_pos, Nat.cast_one]
  have hv_last_tend : Tendsto (fun t ↦ x t v_last) atTop (𝓝 L_last) := by
    simpa [L_last, hv_last_cast] using htend r_last
  have hS : S.Nonempty := ⟨v ⟨0, hk_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨0, hk_pos⟩, rfl⟩⟩⟩
  have huniv : R ∪ S = Finset.univ := by
    ext m
    simp only [R, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (Classical.em (m ∈ Set.range v)).symm
  have hr_gt_ev : ∀ r : Fin k, ∀ᶠ t in atTop,
      (r.val + 1 < k → x t v_last < x t (v r)) ∧
      (r.val + 2 < k → c < x t (v r) - x t v_last) := by
    intro r
    have hdiff_tend := Filter.Tendsto.sub (htend r) hv_last_tend
    have h1 : ∀ᶠ t in atTop, r.val + 1 < k → x t v_last < x t (v r) := by
      by_cases hlt : r.val + 1 < k
      · have hlim : 0 < L₀ - (r : ℝ) * c - L_last := by
          have h' : ((r.val + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : r.val + 1 ≤ k - 1)
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk_pos, Nat.cast_one] at h'
          dsimp only [L_last]; nlinarith
        filter_upwards [ev_gt hlim hdiff_tend] with t ht _; linarith
      · exact Eventually.of_forall fun _ h ↦ (hlt h).elim
    have h2 : ∀ᶠ t in atTop, r.val + 2 < k → c < x t (v r) - x t v_last := by
      by_cases hlt : r.val + 2 < k
      · have hlim : c < L₀ - (r : ℝ) * c - L_last := by
          have h' : ((r.val + 2 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : r.val + 2 ≤ k - 1)
          rw [Nat.cast_add, Nat.cast_two, Nat.cast_sub hk_pos, Nat.cast_one] at h'
          dsimp only [L_last]; nlinarith
        filter_upwards [ev_gt hlim hdiff_tend] with t ht _; exact ht
      · exact Eventually.of_forall fun _ h ↦ (hlt h).elim
    exact h1.and h2
  let err : ℕ → ℝ := fun t ↦
    if hk2 : 2 ≤ k then |x t (v ⟨k - 2, by omega⟩) - c - x t v_last| else 0
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    by_cases hk2 : 2 ≤ k
    · have hsub : Tendsto (fun t ↦ x t (v ⟨k - 2, by omega⟩) - c - x t v_last) atTop (𝓝 0) := by
        have hlim : (L₀ - ((⟨k - 2, by omega⟩ : Fin k) : ℝ) * c) - c - L_last = 0 := by
          have hk_cast : ((⟨k - 2, by omega⟩ : Fin k) : ℝ) = (k : ℝ) - 2 := by
            simp only; rw [Nat.cast_sub hk2, Nat.cast_two]
          rw [hk_cast]; dsimp only [L_last]; ring
        rw [← hlim]
        exact Filter.Tendsto.sub
          (Filter.Tendsto.sub (htend ⟨k - 2, by omega⟩) tendsto_const_nhds) hv_last_tend
      simpa [err, hk2] using hsub.abs
    · simp only [err, hk2, ↓reduceDIte]; exact tendsto_const_nhds
  have hstep_diff : Tendsto (fun t ↦ |x (t + 1) v_last - x t v_last|) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr hv_last_tend
    simpa using (Filter.Tendsto.sub h1 hv_last_tend).abs
  have hbounds : ∀ᶠ t in atTop,
      x t v_last - c ≤ M t ∧
      M t ≤ x t v_last - c + err t + (Fintype.card V : ℝ) * |x (t + 1) v_last - x t v_last| := by
    filter_upwards [hsep_rem, eventually_all.mpr hr_gt_ev] with t ht_rem ht_r
    have hm_lt : ∀ m ∈ R, x t m < x t v_last := fun m hm ↦
      ht_rem m (Finset.mem_filter.mp hm).2
    have hs_ge : ∀ s ∈ S, x t v_last ≤ x t s := fun s hs ↦ by
      obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hs).2
      by_cases hlast : r.val + 1 < k
      · exact ((ht_r r).1 hlast).le
      · have hr_lt := r.isLt
        have hr_eq : r = r_last := Fin.ext (by dsimp [r_last]; omega)
        rw [hr_eq]
    have hsep : ∀ m ∈ R, ∀ s ∈ S, x t m < x t s := fun m hm s hs ↦
      (hm_lt m hm).trans_le (hs_ge s hs)
    have hinf_sup := inf'_sub_sup'_le_of_noGapGt hR hS huniv hsep
      (noGapGt_repulsiveTrajectory_completeRepulsive hc (noGapGt_of_forall_abs_sub_lt hinit) t)
    have hlow : x t v_last - c ≤ M t := by
      have hS_le := Finset.le_inf' hS (x t) hs_ge
      dsimp only [M] at hinf_sup ⊢; linarith
    have hU_sub : ∀ u ∈ upperRepNeighbors G c (x t) v_last,
        ∃ hk2 : 2 ≤ k, u = v ⟨k - 2, by omega⟩ := by
      intro u hu
      have hbu := mem_upperRep_completeRepulsive_bounds hc hu
      have hu_nR : u ∉ R := fun huR ↦ absurd (hm_lt u huR) (not_lt.mpr hbu.1)
      have huS : u ∈ Set.range v := by simpa [R] using hu_nR
      obtain ⟨r, rfl⟩ := huS
      have hne_last : r ≠ r_last := by
        rintro rfl
        rw [mem_upperRepNeighbors_completeRepulsive_iff] at hu
        rcases hu with ⟨hlt, _⟩ | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt
      have hnot_far : ¬ r.val + 2 < k := fun hfar ↦ by linarith [(ht_r r).2 hfar]
      have hr_lt := r.isLt
      have hne_val : r.val ≠ k - 1 := fun h ↦ hne_last (Fin.ext (by dsimp [r_last]; exact h))
      refine ⟨by omega, congrArg v (Fin.ext (by simp only; omega))⟩
    have hU_sum : -err t ≤
        ∑ u ∈ upperRepNeighbors G c (x t) v_last, (x t u - c - x t v_last) := by
      by_cases hk2 : 2 ≤ k
      · let v2 := v ⟨k - 2, by omega⟩
        have hsub : upperRepNeighbors G c (x t) v_last ⊆ {v2} := fun u hu ↦ by
          obtain ⟨_, rfl⟩ := hU_sub u hu; simp [v2]
        rcases Finset.subset_singleton_iff.mp hsub with he | hs
        · simp [he, err, hk2]
        · rw [hs, Finset.sum_singleton]; simp only [err, hk2, ↓reduceDIte]; exact neg_abs_le _
      · have he : upperRepNeighbors G c (x t) v_last = ∅ := by
          ext u; simp only [Finset.notMem_empty, iff_false]
          exact fun hu ↦ hk2 (hU_sub u hu).1
        simp [he, err, hk2]
    have hL_sum : M t - (x t v_last - c) ≤
        ∑ l ∈ lowerRepNeighbors G c (x t) v_last, (x t l + c - x t v_last) := by
      have hL_nonneg : ∀ l ∈ lowerRepNeighbors G c (x t) v_last,
          0 ≤ x t l + c - x t v_last := fun l hl ↦ by
        linarith [(mem_lowerRep_completeRepulsive_bounds hc hl).1]
      rcases eq_or_lt_of_le hlow with heq | hlt
      · rw [← heq, sub_self]; exact Finset.sum_nonneg hL_nonneg
      · obtain ⟨m, hmR, hm_eq⟩ := Finset.exists_mem_eq_sup' hR (x t)
        have hm_L : m ∈ lowerRepNeighbors G c (x t) v_last :=
          mem_lowerRepNeighbors_completeRepulsive_iff.mpr
            (Or.inl ⟨hm_lt m hmR, by dsimp only [M] at hlt; linarith⟩)
        have hsingle := Finset.single_le_sum hL_nonneg hm_L
        dsimp only [M]; linarith
    let D : ℝ := 1 + ((upperRepNeighbors G c (x t) v_last).card : ℝ) +
      ((lowerRepNeighbors G c (x t) v_last).card : ℝ)
    have hD_pos : 0 < D := by positivity
    have hD_le : D ≤ (Fintype.card V : ℝ) := denom_completeRepulsive_le_card hc (x t) v_last
    have hstep_eq : D * (x (t + 1) v_last - x t v_last) =
        ∑ u ∈ upperRepNeighbors G c (x t) v_last, (x t u - c - x t v_last) +
        ∑ l ∈ lowerRepNeighbors G c (x t) v_last, (x t l + c - x t v_last) := by
      have hm := mul_step_sub_eq hc (x t) v_last (x t v_last)
      rw [show x (t + 1) v_last = repulsiveStep G c (x t) v_last from
        congrFun (repulsiveTrajectory_succ G c x₀ t) v_last]
      dsimp only at hm; linarith
    have hD_abs : D * (x (t + 1) v_last - x t v_last) ≤
        (Fintype.card V : ℝ) * |x (t + 1) v_last - x t v_last| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hD_pos.le).trans
        (mul_le_mul_of_nonneg_right hD_le (abs_nonneg _))
    exact ⟨hlow, by linarith⟩
  have hlim_eq : L_last - c = L₀ - (k : ℝ) * c := by dsimp only [L_last]; ring
  have hg_tend : Tendsto (fun t ↦ x t v_last - c) atTop (𝓝 (L₀ - (k : ℝ) * c)) := by
    simpa [hlim_eq] using Filter.Tendsto.sub hv_last_tend (tendsto_const_nhds (x := c))
  have hh_tend : Tendsto
      (fun t ↦ x t v_last - c + err t + (Fintype.card V : ℝ) * |x (t + 1) v_last - x t v_last|)
      atTop (𝓝 (L₀ - (k : ℝ) * c)) := by
    simpa using (hg_tend.add herr_tend).add (hstep_diff.const_mul (Fintype.card V : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg_tend hh_tend
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

private theorem peel_step_lex_bound {V : Type*} [LinearOrder V] [Fintype V]
    {c L_k δ : ℝ} (hc : 0 < c) (hδ_pos : 0 < δ) (hδ_lt : δ < c / 4)
    (h4nδ : 4 * (Fintype.card V : ℝ) * δ = c)
    {k : ℕ} (hk_pos : 1 ≤ k) (v : Fin k → V) (R : Finset V) (hR : R.Nonempty)
    (hR_iff : ∀ w : V, w ∈ R ↔ w ∉ Set.range v) (x : V → ℝ)
    (hv_last_gt : L_k + c - δ < x (v ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩))
    (hM_gt : L_k - δ < R.sup' hR x) (hM_lt : R.sup' hR x < L_k + δ)
    (hMs_lt : R.sup' hR (repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x) <
      L_k + c / (2 * (Fintype.card V : ℝ)))
    (hr_gt : ∀ r : Fin k, r.val + 1 < k → L_k + 7 * c / 4 < x (v r))
    {m_star : V} (hm_R : m_star ∈ R)
    (hm_max : ∀ w ∈ R, (toLex (x w, w) : ℝ ×ₗ V) ≤ toLex (x m_star, m_star)) :
    L_k - δ < repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x m_star ∧
      ∀ m' ∈ R, m' ≠ m_star → x m' ≤ L_k - c / 4 := by
  let G := SignedOpinionNetwork.completeRepulsive V
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < R.card := Finset.card_pos.mpr hR
    have : R.card ≤ n := Finset.card_le_univ _
    exact_mod_cast (by omega : 0 < n)
  let r_last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩
  let v_last : V := v r_last
  have hm_eq_M : x m_star = R.sup' hR x := by
    refine le_antisymm (Finset.le_sup' x hm_R) (Finset.sup'_le hR x fun w hw ↦ ?_)
    rcases Prod.Lex.toLex_le_toLex.mp (hm_max w hw) with h | ⟨h, _⟩ <;> linarith
  have hU_sub : ∀ u ∈ upperRepNeighbors G c x m_star, u = v_last := by
    intro u hu
    have hbu := mem_upperRep_completeRepulsive_bounds hc hu
    have hu_nR : u ∉ R := fun huR ↦ by
      have hle := Prod.Lex.toLex_le_toLex.mp (hm_max u huR)
      rw [mem_upperRepNeighbors_completeRepulsive_iff] at hu
      rcases hle with h | ⟨heq, hle_id⟩
      · linarith
      · rcases hu with ⟨_, _⟩ | ⟨_, hlt_id⟩
        · linarith
        · exact absurd hle_id (not_le.mpr hlt_id)
    obtain ⟨r, rfl⟩ := (hR_iff u).not_left.mp hu_nR
    by_cases hlt : r.val + 1 < k
    · have := hr_gt r hlt; linarith
    · have hr_lt := r.isLt; exact congrArg v (Fin.ext (by dsimp [r_last]; omega))
  have hU_ge : ∀ u ∈ upperRepNeighbors G c x m_star, L_k - δ < x u - c := fun u hu ↦ by
    rw [hU_sub u hu]; linarith
  have hL_ge : ∀ l ∈ lowerRepNeighbors G c x m_star, L_k - δ < x l + c := fun l hl ↦ by
    linarith [(mem_lowerRep_completeRepulsive_bounds hc hl).1]
  let D : ℝ := 1 + ((upperRepNeighbors G c x m_star).card : ℝ) +
    ((lowerRepNeighbors G c x m_star).card : ℝ)
  have hD_pos : 0 < D := by positivity
  have hD_le : D ≤ (n : ℝ) := denom_completeRepulsive_le_card hc x m_star
  have hstep_eq := mul_step_sub_eq hc x m_star L_k
  have hU_sum : ((upperRepNeighbors G c x m_star).card : ℝ) * (-δ) ≤
      ∑ u ∈ upperRepNeighbors G c x m_star, (x u - c - L_k) :=
    sum_const_le fun u hu ↦ by linarith [hU_ge u hu]
  constructor
  · have hL_sum : ((lowerRepNeighbors G c x m_star).card : ℝ) * (-δ) ≤
        ∑ l ∈ lowerRepNeighbors G c x m_star, (x l + c - L_k) :=
      sum_const_le fun l hl ↦ by linarith [hL_ge l hl]
    have hgt : D * (-δ) < D * (repulsiveStep G c x m_star - L_k) := by
      dsimp only [D] at hstep_eq ⊢; linarith
    linarith [lt_of_mul_lt_mul_left hgt hD_pos.le]
  · intro m' hm'R hne
    by_contra! hm'_gt
    have hm'_L : m' ∈ lowerRepNeighbors G c x m_star := by
      rw [mem_lowerRepNeighbors_completeRepulsive_iff]
      rcases Prod.Lex.toLex_le_toLex.mp (hm_max m' hm'R) with hlt | ⟨heq, hle_id⟩
      · exact Or.inl ⟨hlt, by linarith⟩
      · exact Or.inr ⟨heq, lt_of_le_of_ne hle_id hne⟩
    have hL_erase : (((lowerRepNeighbors G c x m_star).card : ℝ) - 1) * (-δ) ≤
        ∑ l ∈ (lowerRepNeighbors G c x m_star).erase m', (x l + c - L_k) := by
      have hcard1 : 1 ≤ (lowerRepNeighbors G c x m_star).card :=
        Finset.card_pos.mpr ⟨m', hm'_L⟩
      have hcast : (((lowerRepNeighbors G c x m_star).erase m').card : ℝ) =
          ((lowerRepNeighbors G c x m_star).card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hm'_L, Nat.cast_sub hcard1, Nat.cast_one]
      have hsum := sum_const_le (s := (lowerRepNeighbors G c x m_star).erase m')
        (f := fun l ↦ x l + c - L_k) (b := -δ)
        fun l hl ↦ by linarith [hL_ge l (Finset.mem_of_mem_erase hl)]
      rwa [hcast] at hsum
    have hL_split := (Finset.add_sum_erase (lowerRepNeighbors G c x m_star)
      (fun l ↦ x l + c - L_k) hm'_L).symm
    have hD_rhs : D * (c / (2 * (n : ℝ))) ≤ c / 2 := by
      calc D * (c / (2 * (n : ℝ))) ≤ (n : ℝ) * (c / (2 * (n : ℝ))) :=
            mul_le_mul_of_nonneg_right hD_le (by positivity)
        _ = c / 2 := by field_simp
    have hD_lhs : c / 2 < D * (repulsiveStep G c x m_star - L_k) := by
      have hD_sub : D - 1 < (n : ℝ) := by linarith
      have hdelta_bd : -(n : ℝ) * δ < -(D - 1) * δ := by nlinarith
      have hsum_gt : -(D - 1) * δ + 3 * c / 4 < D * (repulsiveStep G c x m_star - L_k) := by
        dsimp only [D] at hstep_eq ⊢; linarith
      linarith [h4nδ]
    have hstep_gt := lt_of_mul_lt_mul_left (hD_rhs.trans_lt hD_lhs) hD_pos.le
    have hle_Ms : repulsiveStep G c x m_star ≤ R.sup' hR (repulsiveStep G c x) :=
      Finset.le_sup' (repulsiveStep G c x) hm_R
    linarith

private theorem peel_induction {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
    (hcard : 2 ≤ Fintype.card V) {c : ℝ} {x₀ : V → ℝ} (hinit : ∀ i j : V, |x₀ i - x₀ j| < c)
    {v_top : V} {L₀ : ℝ}
    (htop_tend : Tendsto (fun t ↦
      repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t v_top)
      atTop (𝓝 L₀))
    (htop_strict : ∀ t ≥ 1, ∀ j ≠ v_top,
      repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t j <
        repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t v_top) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
      ∃ v : Fin k → V,
        Function.Injective v ∧
        (∀ r : Fin k, Tendsto (fun t ↦
          repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t (v r))
          atTop (𝓝 (L₀ - (r : ℝ) * c))) ∧
        ∃ T : ℕ, ∀ t ≥ T, ∀ m : V, m ∉ Set.range v →
          repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t m ≤
            L₀ - ((k : ℝ) - 1) * c - c / 4 := by
  classical
  let G := SignedOpinionNetwork.completeRepulsive V
  let x := repulsiveTrajectory G c x₀
  have hc : 0 < c := pos_of_forall_abs_sub_lt hinit
  intro k hk_pos hk_le
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      let v : Fin 1 → V := fun _ ↦ v_top
      have hinj : Function.Injective v := fun a b _ ↦ Subsingleton.elim a b
      have htend : ∀ r : Fin 1, Tendsto (fun t ↦ x t (v r)) atTop (𝓝 (L₀ - (r : ℝ) * c)) :=
        fun r ↦ by simpa [v, Fin.eq_zero r] using htop_tend
      let R : Finset V := Finset.univ.filter (fun m : V ↦ m ∉ Set.range v)
      have hR := filter_notMem_range_nonempty (by omega : 1 < Fintype.card V) v
      have hsep_rem : ∀ᶠ t in atTop, ∀ m : V, m ∉ Set.range v →
          x t m < x t (v ⟨0, zero_lt_one⟩) :=
        eventually_atTop.mpr ⟨1, fun t ht m hm ↦
          htop_strict t ht m fun heq ↦ hm ⟨⟨0, zero_lt_one⟩, heq.symm⟩⟩
      have hM := max_remaining_tendsto hinit le_rfl v htend hsep_rem hR
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
        (ev_lt (by linarith : L₀ - ((1 : ℕ) : ℝ) * c < L₀ - c / 4) hM)
      refine ⟨v, hinj, htend, T₁, fun t ht m hm ↦ ?_⟩
      have hmR : m ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
      simpa using (Finset.le_sup' (x t) hmR).trans (hT₁ t ht).le
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_lt : k < Fintype.card V := by omega
      obtain ⟨v, hinj, htend, T_ih, hT_ih⟩ := ih hk1 hk_lt.le
      let R : Finset V := Finset.univ.filter (fun m : V ↦ m ∉ Set.range v)
      have hR_iff : ∀ w : V, w ∈ R ↔ w ∉ Set.range v := fun w ↦ by simp [R]
      have hR := filter_notMem_range_nonempty hk_lt v
      let r_last : Fin k := ⟨k - 1, Nat.sub_lt hk1 zero_lt_one⟩
      let v_last : V := v r_last
      let L_k : ℝ := L₀ - (k : ℝ) * c
      let n : ℕ := Fintype.card V
      let δ : ℝ := c / (4 * (n : ℝ))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt : δ < c / 4 := by
        rw [show δ = c / (4 * (n : ℝ)) from rfl, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
        nlinarith
      have h4nδ : 4 * (n : ℝ) * δ = c := by dsimp only [δ]; field_simp
      have hv_last_tend : Tendsto (fun t ↦ x t v_last) atTop (𝓝 (L_k + c)) := by
        have hlim : L₀ - (r_last : ℝ) * c = L_k + c := by
          simp only [r_last]; rw [Nat.cast_sub hk1, Nat.cast_one]; dsimp only [L_k]; ring
        simpa [hlim] using htend r_last
      have hsep_rem : ∀ᶠ t in atTop, ∀ m : V, m ∉ Set.range v → x t m < x t v_last := by
        have hv_gt := ev_gt (by linarith : L_k + c - c / 4 < L_k + c) hv_last_tend
        filter_upwards [eventually_atTop.mpr ⟨T_ih, hT_ih⟩, hv_gt] with t ht_ih ht_last m hm
        have hle := ht_ih m hm
        have : L₀ - ((k : ℝ) - 1) * c - c / 4 = L_k + c - c / 4 := by dsimp only [L_k]; ring
        linarith
      let M : ℕ → ℝ := fun t ↦ R.sup' hR (x t)
      have hM_tend : Tendsto M atTop (𝓝 L_k) :=
        max_remaining_tendsto hinit hk1 v htend hsep_rem hR
      have hr_far : ∀ r : Fin k, ∀ᶠ t in atTop, r.val + 1 < k → L_k + 7 * c / 4 < x t (v r) := by
        intro r
        by_cases hlt : r.val + 1 < k
        · have hlim : L_k + 7 * c / 4 < L₀ - (r : ℝ) * c := by
            have hr_le : (r : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : r.val + 2 ≤ k)
            dsimp only [L_k]; nlinarith
          filter_upwards [ev_gt hlim (htend r)] with t ht _; exact ht
        · exact Eventually.of_forall fun _ h ↦ (hlt h).elim
      have hev : ∀ᶠ t in atTop,
          L_k + c - δ < x t v_last ∧ L_k - δ < M t ∧ M t < L_k + δ ∧
          M (t + 1) < L_k + c / (2 * (n : ℝ)) ∧
          (∀ r : Fin k, r.val + 1 < k → L_k + 7 * c / 4 < x t (v r)) := by
        have hM_succ : Tendsto (fun t ↦ M (t + 1)) atTop (𝓝 L_k) :=
          (tendsto_add_atTop_iff_nat 1).mpr hM_tend
        have hdiv_pos : 0 < c / (2 * (n : ℝ)) := by positivity
        filter_upwards [ev_gt (by linarith : L_k + c - δ < L_k + c) hv_last_tend,
          ev_gt (by linarith : L_k - δ < L_k) hM_tend,
          ev_lt (by linarith : L_k < L_k + δ) hM_tend,
          ev_lt (by linarith : L_k < L_k + c / (2 * (n : ℝ))) hM_succ,
          eventually_all.mpr hr_far] with t h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
      have hlex_step : ∀ t ≥ T₀, ∀ {m_star}, m_star ∈ R →
          (∀ w ∈ R, (toLex (x t w, w) : ℝ ×ₗ V) ≤ toLex (x t m_star, m_star)) →
          L_k - δ < x (t + 1) m_star ∧ ∀ m' ∈ R, m' ≠ m_star → x t m' ≤ L_k - c / 4 := by
        intro t ht m_star hm_R hm_max
        obtain ⟨hv_gt, hM_gt, hM_lt, hMs_lt, hr_gt⟩ := hT₀ t ht
        have hMs_lt' : R.sup' hR (repulsiveStep G c (x t)) < L_k + c / (2 * (n : ℝ)) := by
          simpa only [M, x, repulsiveTrajectory_succ] using hMs_lt
        rw [show x (t + 1) m_star = repulsiveStep G c (x t) m_star from
          congrFun (repulsiveTrajectory_succ G c x₀ t) m_star]
        exact peel_step_lex_bound hc hδ_pos hδ_lt h4nδ hk1 v R hR hR_iff (x t)
          hv_gt hM_gt hM_lt hMs_lt' hr_gt hm_R hm_max
      obtain ⟨v_new, hv_new_R, hv_new_max⟩ :=
        Finset.exists_max_image R (fun w ↦ (toLex (x T₀ w, w) : ℝ ×ₗ V)) hR
      have hv_new_unique : ∀ t ≥ T₀,
          x t v_new > L_k - c / 4 ∧ ∀ m' ∈ R, m' ≠ v_new → x t m' ≤ L_k - c / 4 := by
        intro t ht
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
        induction s with
        | zero =>
          simp only [Nat.zero_add]
          have hM_gt := (hT₀ T₀ le_rfl).2.1
          have hv_eq : x T₀ v_new = M T₀ := by
            refine le_antisymm (Finset.le_sup' (x T₀) hv_new_R)
              (Finset.sup'_le hR (x T₀) fun w hw ↦ ?_)
            rcases Prod.Lex.toLex_le_toLex.mp (hv_new_max w hw) with h | ⟨h, _⟩ <;> linarith
          exact ⟨by linarith, (hlex_step T₀ le_rfl hv_new_R hv_new_max).2⟩
        | succ s ih_s =>
          have hts : s + T₀ ≥ T₀ := by omega
          obtain ⟨_, ih_other⟩ := ih_s hts
          have hv_new_max_s : ∀ w ∈ R,
              (toLex (x (s + T₀) w, w) : ℝ ×ₗ V) ≤ toLex (x (s + T₀) v_new, v_new) := by
            intro w hw
            by_cases hweq : w = v_new
            · subst hweq; exact le_rfl
            · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl (by linarith [ih_other w hw hweq]))
          have hnext_gt := (hlex_step (s + T₀) hts hv_new_R hv_new_max_s).1
          have hnext_gt' : L_k - c / 4 < x (s + 1 + T₀) v_new := by
            rw [show s + 1 + T₀ = s + T₀ + 1 by omega]; linarith
          obtain ⟨m_star, hm_R, hm_max⟩ :=
            Finset.exists_max_image R (fun w ↦ (toLex (x (s + 1 + T₀) w, w) : ℝ ×ₗ V)) hR
          have hstep1 := hlex_step (s + 1 + T₀) (by omega) hm_R hm_max
          have hv_eq_m : v_new = m_star := by
            by_contra hne
            linarith [hstep1.2 v_new hv_new_R hne]
          subst hv_eq_m
          exact ⟨hnext_gt', hstep1.2⟩
      have hv_new_nrange : v_new ∉ Set.range v := (Finset.mem_filter.mp hv_new_R).2
      let v' : Fin (k + 1) → V := Fin.snoc v v_new
      have hv_new_eq_M : ∀ t ≥ T₀, x t v_new = M t := fun t ht ↦ by
        obtain ⟨hgt, hother⟩ := hv_new_unique t ht
        refine le_antisymm (Finset.le_sup' (x t) hv_new_R)
          (Finset.sup'_le hR (x t) fun w hw ↦ ?_)
        by_cases hweq : w = v_new
        · rw [hweq]
        · exact (hother w hw hweq).trans hgt.le
      have hv_new_tend : Tendsto (fun t ↦ x t v_new) atTop (𝓝 L_k) :=
        Filter.Tendsto.congr'
          (eventually_atTop.mpr ⟨T₀, fun t ht ↦ (hv_new_eq_M t ht).symm⟩) hM_tend
      have htend' : ∀ r : Fin (k + 1),
          Tendsto (fun t ↦ x t (v' r)) atTop (𝓝 (L₀ - (r : ℝ) * c)) := by
        intro r
        dsimp only [v']
        by_cases hr : r.val < k
        · have hreq : r = Fin.castSucc ⟨r.val, hr⟩ := Fin.ext rfl
          rw [hreq, Fin.snoc_castSucc]; simpa using htend ⟨r.val, hr⟩
        · have hreq : r = Fin.last k := Fin.ext (by
            have := r.isLt; simp only [Fin.val_last]; omega)
          rw [hreq, Fin.snoc_last]; simpa [L_k] using hv_new_tend
      refine ⟨v', injective_snoc hinj hv_new_nrange, htend', T₀, fun t ht m hm ↦ ?_⟩
      have hm_R : m ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ m, fun ⟨r, hr⟩ ↦
        hm ⟨r.castSucc, by simp [v', Fin.snoc_castSucc, hr]⟩⟩
      have hm_ne : m ≠ v_new := fun heq ↦
        hm ⟨Fin.last k, by simp [v', Fin.snoc_last, heq]⟩
      have hle := (hv_new_unique t ht).2 m hm_R hm_ne
      have hcast : L₀ - (((k + 1 : ℕ) : ℝ) - 1) * c - c / 4 = L_k - c / 4 := by
        dsimp only [L_k]; push_cast; ring
      linarith

end TopDownPeeling

/-! ### Main Theorem (`thm:width`, `ex_article.tex:427–449`) -/

section MainTheorem

/-- **Theorem `thm:width` (`ex_article.tex:427–449`)**: on
`SignedOpinionNetwork.completeRepulsive V` with `[Nonempty V]`, if all initial pairwise distances
satisfy `|x₀ i - x₀ j| < c`, then `repulsiveTrajectory` converges to a limit profile `xT`
satisfying `opinionSpan xT = (|V| - 1) * c`. -/
theorem completeRepulsive_converges_and_span {V : Type*} [LinearOrder V] [Fintype V] [Nonempty V]
    {c : ℝ} {x₀ : V → ℝ} (hinit : ∀ i j : V, |x₀ i - x₀ j| < c) :
    ∃ xT : V → ℝ,
      Tendsto (repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀) atTop
        (𝓝 xT) ∧
      opinionSpan xT = ((Fintype.card V : ℝ) - 1) * c := by
  let G := SignedOpinionNetwork.completeRepulsive V
  by_cases hcard1 : Fintype.card V = 1
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hfix : repulsiveStep G c x₀ = x₀ := by
      funext i
      exact repulsiveStep_eq_self_of_forall fun j hj ↦ (hj (Subsingleton.elim j i)).elim
    have htend : Tendsto (repulsiveTrajectory G c x₀) atTop (𝓝 x₀) :=
      tendsto_const_nhds.congr fun t ↦ (repulsiveTrajectory_eq_const_of_fixed hfix t).symm
    have hspan0 : opinionSpan x₀ = 0 :=
      opinionSpan_eq_zero_iff.mpr fun i j ↦ congrArg x₀ (Subsingleton.elim i j)
    refine ⟨x₀, htend, ?_⟩
    rw [hspan0, hcard1]; norm_num
  · have hcard2 : 2 ≤ Fintype.card V := by
      have := Fintype.card_pos (α := V); omega
    have hc : 0 < c := pos_of_forall_abs_sub_lt hinit
    obtain ⟨L₀, htop_tend, htop_strict⟩ := extremal_top_converges hinit
    obtain ⟨v, hinj, htend, _⟩ :=
      peel_induction hcard2 hinit htop_tend htop_strict (Fintype.card V) Fintype.card_pos le_rfl
    have hbij : Function.Bijective v :=
      (Fintype.bijective_iff_injective_and_card v).mpr ⟨hinj, by simp⟩
    let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective v hbij
    let xT : V → ℝ := fun j ↦ L₀ - ((e.symm j : Fin (Fintype.card V)) : ℝ) * c
    have hxT_tend : Tendsto (repulsiveTrajectory G c x₀) atTop (𝓝 xT) :=
      tendsto_pi_nhds.mpr fun j ↦ by
        have hj : v (e.symm j) = j := e.apply_symm_apply j
        simpa [xT, hj] using htend (e.symm j)
    have hpos1 : 1 ≤ Fintype.card V := Fintype.card_pos
    have hsup : Finset.univ.sup' Finset.univ_nonempty xT = L₀ := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty xT fun j _ ↦ ?_) ?_
      · have h0 : (0 : ℝ) ≤ ((e.symm j : Fin (Fintype.card V)) : ℝ) := Nat.cast_nonneg _
        dsimp only [xT]; nlinarith
      · have hle := Finset.le_sup' xT (Finset.mem_univ (e ⟨0, hpos1⟩))
        have hval : xT (e ⟨0, hpos1⟩) = L₀ := by simp [xT]
        linarith
    have hinf : Finset.univ.inf' Finset.univ_nonempty xT =
        L₀ - ((Fintype.card V : ℝ) - 1) * c := by
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty xT fun j _ ↦ ?_)
      · let r1 : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos1 zero_lt_one⟩
        have hle := Finset.inf'_le xT (Finset.mem_univ (e r1))
        have hval : xT (e r1) = L₀ - ((Fintype.card V : ℝ) - 1) * c := by
          simp only [xT, Equiv.symm_apply_apply, r1, Fin.val_mk]
          rw [Nat.cast_sub hpos1, Nat.cast_one]
        linarith
      · have hlt : (e.symm j).val ≤ Fintype.card V - 1 := by have := (e.symm j).isLt; omega
        have hr_le : ((e.symm j : Fin (Fintype.card V)) : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
          have h' : ((e.symm j).val : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
          rwa [Nat.cast_sub hpos1, Nat.cast_one] at h'
        dsimp only [xT]; nlinarith
    exact ⟨xT, hxT_tend, by rw [opinionSpan_def, hsup, hinf]; ring⟩

end MainTheorem

end Papers.arxiv_2301_02210
