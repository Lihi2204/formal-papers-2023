module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze-Chun Hu, Xue Peng, Renming Song, Yuan
   Tan, "The asymptotic behavior of rarely visited edges of the simple random walk",
   arXiv:2310.16657 (v2), https://arxiv.org/abs/2310.16657. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16657.PathLaw

import Mathlib.Probability.Independence.ZeroOne

/-!
# Zero-One Law for Scaled Rarely Visited Edge Counts

This module establishes the zero-one law for the upper limit of scaled rarely visited edge counts
of a one-dimensional simple symmetric random walk, formalizing Section 3.1 (Lemma 3.4) and the
Appendix proof of Ze-Chun Hu, Xue Peng, Renming Song, and Yuan Tan, *The asymptotic behavior of
rarely visited edges of the simple random walk* (`arXiv:2310.16657v2`).

To avoid real-valued unboundedness junk values when taking upper limits, the normalized upper limit
`limsup_{n → ∞} α(n) / f(n)` is formulated in `EReal`, faithfully representing constants
`C ∈ [0, ∞]`. Truncating the first `min n ⌊√(f n)⌋₊` steps alters the rarely visited edge count by
at most `2 * min n ⌊√(f n)⌋₊ = o(f(n))`, while rendering the scaled upper limit measurable with
respect to the tail `σ`-algebra of the walk increments so that Kolmogorov's zero-one law applies.

## Main declarations

- `Papers.arxiv_2310_16657.measurable_ereal_limsup_rarelyVisitedEdgeCount_div`: measurability of
  the `EReal`-valued upper limit `ω ↦ limsup_{n → ∞} (α(n)(ω) / f(n) : EReal)`.
- `Papers.arxiv_2310_16657.exists_nonneg_ereal_limsup_rarelyVisitedEdgeCount_div`: for any scaling
  `f : ℕ → ℝ` tending to `+∞`, there exists `C : EReal` with `0 ≤ C` such that
  `P {ω | limsup_{n → ∞} (α(n)(ω) / f(n) : EReal) = C} = 1`.
- `Papers.arxiv_2310_16657.exists_nonneg_ereal_ae_limsup_rarelyVisitedEdgeCount_div`: almost-sure
  version of `exists_nonneg_ereal_limsup_rarelyVisitedEdgeCount_div`.

## Source correspondence

`Rarely-visited-edges_2026-1-19.tex` (`arXiv:2310.16657v2`):
- Section 3.1, Lemma 3.4 (lines 739–743) and Appendix (lines 1022–1067):
  `measurable_ereal_limsup_rarelyVisitedEdgeCount_div`,
  `exists_nonneg_ereal_limsup_rarelyVisitedEdgeCount_div`, and
  `exists_nonneg_ereal_ae_limsup_rarelyVisitedEdgeCount_div` (generalized from `0 < f(n) < n` with
  `lim_{n → ∞} f(n) = +∞` to arbitrary `Filter.Tendsto f Filter.atTop Filter.atTop` so that scaling
  sequences such as `n ↦ (Real.log n) ^ 2` apply directly without modifying initial terms).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2310_16657

/-! ### Measurability of the `EReal` upper limit -/

/-- For any measurable integer-valued process `S : ℕ → Ω → ℤ` and any scaling sequence `f : ℕ → ℝ`,
the `EReal`-valued upper limit `ω ↦ limsup_{n → ∞} ((α(n)(ω) / f(n) : ℝ) : EReal)` is measurable. -/
theorem measurable_ereal_limsup_rarelyVisitedEdgeCount_div {Ω : Type*} [MeasurableSpace Ω]
    {S : ℕ → Ω → ℤ} (hS : ∀ n : ℕ, Measurable (S n)) (f : ℕ → ℝ) :
    Measurable (fun ω : Ω ↦
      Filter.limsup (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / f n : ℝ) : EReal))
        Filter.atTop) := by
  refine Measurable.limsup fun n ↦ measurable_coe_real_ereal.comp ?_
  exact ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
    (measurable_rarelyVisitedEdgeCount hS n)).div_const (f n)

/-! ### Deterministic prefix-truncation perturbation -/

private lemma edgeLocalTime_add {Ω : Type*} (S : ℕ → Ω → ℤ) (x : ℤ) (a b : ℕ) (ω : Ω) :
    edgeLocalTime S x (a + b) ω =
      edgeLocalTime S x a ω + edgeLocalTime (fun k ω' ↦ S (a + k) ω') x b ω := by
  induction b with
  | zero => simp [edgeLocalTime_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, edgeLocalTime_succ, ih, edgeLocalTime_succ]
    simp only [Nat.add_assoc]

private lemma rarelyVisitedEdgeCount_shift_sub_eq {Ω : Type*} (S : ℕ → Ω → ℤ) (a b : ℕ) (ω : Ω) :
    rarelyVisitedEdgeCount (fun k ω' ↦ S (a + k) ω' - S a ω') b ω =
      rarelyVisitedEdgeCount (fun k ω' ↦ S (a + k) ω') b ω := by
  have hcongr : rarelyVisitedEdgeCount (fun k ω' ↦ S (a + k) ω' - S a ω') b ω =
      rarelyVisitedEdgeCount (fun k ω' ↦ S (a + k) ω' + -S a ω) b ω :=
    rarelyVisitedEdgeCount_congr fun k _ ↦ sub_eq_add_neg (S (a + k) ω) (S a ω)
  exact hcongr.trans (rarelyVisitedEdgeCount_add_const (fun k ω' ↦ S (a + k) ω') (-S a ω) b ω)

private lemma mem_prefix_min_image_of_edgeLocalTime_ne_zero {Ω : Type*} (S : ℕ → Ω → ℤ)
    {x : ℤ} {a : ℕ} {ω : Ω} (hx : edgeLocalTime S x a ω ≠ 0) :
    x ∈ (Finset.range a).image (fun j ↦ min (S j ω) (S (j + 1) ω)) := by
  rw [edgeLocalTime_eq_card_range] at hx
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hx) with ⟨j, hj⟩
  rcases Finset.mem_filter.mp hj with ⟨hj_range, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
    exact Finset.mem_image.mpr ⟨j, hj_range, by omega⟩

private lemma rarelyVisitedEdgeCount_add_bounds {Ω : Type*} (S : ℕ → Ω → ℤ) (a b : ℕ) (ω : Ω) :
    rarelyVisitedEdgeCount S (a + b) ω ≤
        rarelyVisitedEdgeCount (fun k ω' ↦ S (a + k) ω' - S a ω') b ω + a ∧
      rarelyVisitedEdgeCount (fun k ω' ↦ S (a + k) ω' - S a ω') b ω ≤
        rarelyVisitedEdgeCount S (a + b) ω + a := by
  classical
  rw [rarelyVisitedEdgeCount_shift_sub_eq]
  set S' : ℕ → Ω → ℤ := fun k ω' ↦ S (a + k) ω'
  set A : Finset ℤ := rarelyVisitedEdgeSites S (a + b) ω
  set B : Finset ℤ := rarelyVisitedEdgeSites S' b ω
  set T : Finset ℤ := (Finset.range a).image (fun j ↦ min (S j ω) (S (j + 1) ω))
  have hT_card : T.card ≤ a := Finset.card_image_le.trans (Finset.card_range a).le
  have hAB : A ⊆ B ∪ T := fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_left T hxB
    · refine Finset.mem_union_right B (mem_prefix_min_image_of_edgeLocalTime_ne_zero S fun h0 ↦ ?_)
      have hA1 : edgeLocalTime S x (a + b) ω = 1 := (mem_rarelyVisitedEdgeSites S x (a + b) ω).mp hx
      have hB1 : edgeLocalTime S' x b ω ≠ 1 :=
        fun h1 ↦ hxB ((mem_rarelyVisitedEdgeSites S' x b ω).mpr h1)
      rw [edgeLocalTime_add S x a b ω, h0, zero_add] at hA1
      exact hB1 hA1
  have hBA : B ⊆ A ∪ T := fun x hx ↦ by
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left T hxA
    · refine Finset.mem_union_right A (mem_prefix_min_image_of_edgeLocalTime_ne_zero S fun h0 ↦ ?_)
      have hB1 : edgeLocalTime S' x b ω = 1 := (mem_rarelyVisitedEdgeSites S' x b ω).mp hx
      have hA1 : edgeLocalTime S x (a + b) ω ≠ 1 :=
        fun h1 ↦ hxA ((mem_rarelyVisitedEdgeSites S x (a + b) ω).mpr h1)
      rw [edgeLocalTime_add S x a b ω, h0, zero_add] at hA1
      exact hA1 hB1
  rw [rarelyVisitedEdgeCount_eq_card_sites, rarelyVisitedEdgeCount_eq_card_sites]
  exact ⟨(Finset.card_le_card hAB).trans ((Finset.card_union_le B T).trans (Nat.add_le_add_left
      hT_card B.card)),
    (Finset.card_le_card hBA).trans ((Finset.card_union_le A T).trans (Nat.add_le_add_left
      hT_card A.card))⟩

/-! ### Asymptotics of the truncation scale and `EReal` `limsup` invariance -/

private lemma limsup_ereal_coe_le_of_eventually_le_add {x y e : ℕ → ℝ}
    (hxy : ∀ᶠ n in Filter.atTop, x n ≤ y n + e n)
    (he : Filter.Tendsto e Filter.atTop (𝓝 0)) :
    Filter.limsup (fun n : ℕ ↦ (x n : EReal)) Filter.atTop ≤
      Filter.limsup (fun n : ℕ ↦ (y n : EReal)) Filter.atTop := by
  have hle : Filter.limsup (fun n : ℕ ↦ (x n : EReal)) Filter.atTop ≤
      Filter.limsup ((fun n : ℕ ↦ (y n : EReal)) + fun n : ℕ ↦ (e n : EReal)) Filter.atTop := by
    refine Filter.limsup_le_limsup ?_
    filter_upwards [hxy] with n hn
    simpa only [Pi.add_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] using hn
  have he_lim : Filter.limsup (fun n : ℕ ↦ (e n : EReal)) Filter.atTop = 0 := by
    have ht : Filter.Tendsto (fun n : ℕ ↦ (e n : EReal)) Filter.atTop (𝓝 (0 : EReal)) := by
      simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr he
    exact ht.limsup_eq
  calc
    Filter.limsup (fun n : ℕ ↦ (x n : EReal)) Filter.atTop
      ≤ Filter.limsup ((fun n : ℕ ↦ (y n : EReal)) + fun n : ℕ ↦ (e n : EReal)) Filter.atTop := hle
    _ ≤ Filter.limsup (fun n : ℕ ↦ (y n : EReal)) Filter.atTop +
          Filter.limsup (fun n : ℕ ↦ (e n : EReal)) Filter.atTop :=
        EReal.limsup_add_le (Or.inr (by rw [he_lim]; exact EReal.zero_ne_top))
          (Or.inr (by rw [he_lim]; exact EReal.zero_ne_bot))
    _ = Filter.limsup (fun n : ℕ ↦ (y n : EReal)) Filter.atTop := by rw [he_lim, add_zero]

private lemma tendsto_sqrt_comp_atTop {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (f n)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [hf.eventually (Filter.eventually_ge_atTop ((max b 0) ^ 2))] with n hn
  calc
    b ≤ max b 0 := le_max_left b 0
    _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
    _ ≤ Real.sqrt (f n) := Real.sqrt_le_sqrt hn

private lemma tendsto_min_floor_sqrt_atTop {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ min n ⌊Real.sqrt (f n)⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  have hsqrt := (tendsto_sqrt_comp_atTop hf).eventually (Filter.eventually_ge_atTop (N : ℝ))
  filter_upwards [Filter.eventually_ge_atTop N, hsqrt] with n hn hfn
  exact le_min hn (Nat.le_floor hfn)

private lemma tendsto_min_floor_sqrt_div_zero {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ ((min n ⌊Real.sqrt (f n)⌋₊ : ℕ) : ℝ) / f n) Filter.atTop (𝓝 0) := by
  have h_inv : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (f n))⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_comp_atTop hf)
  refine squeeze_zero' ?_ ?_ h_inv
  · filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with n hfn
    exact div_nonneg (Nat.cast_nonneg _) hfn.le
  · filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with n hfn
    have hmn : ((min n ⌊Real.sqrt (f n)⌋₊ : ℕ) : ℝ) ≤ Real.sqrt (f n) :=
      (Nat.cast_le.mpr (min_le_right n _)).trans (Nat.floor_le (Real.sqrt_nonneg (f n)))
    have hdiv : ((min n ⌊Real.sqrt (f n)⌋₊ : ℕ) : ℝ) / f n ≤ Real.sqrt (f n) / f n :=
      div_le_div_of_nonneg_right hmn hfn.le
    have hsq : Real.sqrt (f n) / f n = (Real.sqrt (f n))⁻¹ := by
      have hspos : 0 < Real.sqrt (f n) := Real.sqrt_pos.mpr hfn
      nth_rw 2 [← Real.mul_self_sqrt hfn.le]
      rw [div_mul_eq_div_div, div_self hspos.ne', one_div]
    exact hdiv.trans_eq hsq

private noncomputable def truncCount {Ω : Type*} (S : ℕ → Ω → ℤ) (f : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  let m := min n ⌊Real.sqrt (f n)⌋₊
  rarelyVisitedEdgeCount (fun k ω' ↦ S (m + k) ω' - S m ω') (n - m) ω

private lemma limsup_rarelyVisitedEdgeCount_div_eq_truncCount {Ω : Type*} (S : ℕ → Ω → ℤ)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) (ω : Ω) :
    Filter.limsup (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / f n : ℝ) : EReal))
        Filter.atTop =
      Filter.limsup (fun n : ℕ ↦ (((truncCount S f n ω : ℝ) / f n : ℝ) : EReal)) Filter.atTop := by
  have he := tendsto_min_floor_sqrt_div_zero hf
  have h1 : ∀ᶠ n in Filter.atTop,
      (rarelyVisitedEdgeCount S n ω : ℝ) / f n ≤
        (truncCount S f n ω : ℝ) / f n + ((min n ⌊Real.sqrt (f n)⌋₊ : ℕ) : ℝ) / f n := by
    filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with n hfn
    set m := min n ⌊Real.sqrt (f n)⌋₊
    have hm_add : m + (n - m) = n := Nat.add_sub_of_le (min_le_left n _)
    have hb := (rarelyVisitedEdgeCount_add_bounds S m (n - m) ω).1
    rw [hm_add] at hb
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hfn.le
  have h2 : ∀ᶠ n in Filter.atTop,
      (truncCount S f n ω : ℝ) / f n ≤
        (rarelyVisitedEdgeCount S n ω : ℝ) / f n + ((min n ⌊Real.sqrt (f n)⌋₊ : ℕ) : ℝ) / f n := by
    filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with n hfn
    set m := min n ⌊Real.sqrt (f n)⌋₊
    have hm_add : m + (n - m) = n := Nat.add_sub_of_le (min_le_left n _)
    have hb := (rarelyVisitedEdgeCount_add_bounds S m (n - m) ω).2
    rw [hm_add] at hb
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hfn.le
  exact le_antisymm (limsup_ereal_coe_le_of_eventually_le_add h1 he)
    (limsup_ereal_coe_le_of_eventually_le_add h2 he)

/-! ### Tail measurability and Kolmogorov's zero-one law -/

private lemma shift_sub_eq_sum_increments {Ω : Type*} (S : ℕ → Ω → ℤ) (a k : ℕ) (ω : Ω) :
    S (a + k) ω - S a ω = ∑ j ∈ Finset.range k, (S (a + j + 1) ω - S (a + j) ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← Nat.add_assoc]
    ring

private lemma measurable_truncCount_limsup_tail {Ω : Type*} (S : ℕ → Ω → ℤ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    @Measurable Ω EReal
      (Filter.limsup
        (fun k : ℕ ↦ MeasurableSpace.comap (fun ω : Ω ↦ S (k + 1) ω - S k ω) inferInstance)
        Filter.atTop) _
      (fun ω : Ω ↦ Filter.limsup (fun n : ℕ ↦ (((truncCount S f n ω : ℝ) / f n : ℝ) : EReal))
        Filter.atTop) := by
  let s : ℕ → MeasurableSpace Ω :=
    fun k ↦ MeasurableSpace.comap (fun ω : Ω ↦ S (k + 1) ω - S k ω) inferInstance
  set L' : Ω → EReal :=
    fun ω ↦ Filter.limsup (fun n : ℕ ↦ (((truncCount S f n ω : ℝ) / f n : ℝ) : EReal)) Filter.atTop
  rw [measurable_iff_comap_le, Filter.limsup_eq_iInf_iSup_of_nat, le_iInf_iff]
  intro N
  rw [← measurable_iff_comap_le]
  let mN : MeasurableSpace Ω := ⨆ k ≥ N, s k
  let _ : MeasurableSpace Ω := mN
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_min_floor_sqrt_atTop hf).eventually (Filter.eventually_ge_atTop N))
  have hL'_eq : L' = fun ω : Ω ↦ Filter.limsup
      (fun i : ℕ ↦ (((truncCount S f (i + n₀) ω : ℝ) / f (i + n₀) : ℝ) : EReal)) Filter.atTop := by
    ext ω
    exact (Filter.limsup_nat_add
      (fun n : ℕ ↦ (((truncCount S f n ω : ℝ) / f n : ℝ) : EReal)) n₀).symm
  rw [hL'_eq]
  refine Measurable.limsup fun i ↦ measurable_coe_real_ereal.comp ?_
  refine ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp ?_).div_const (f (i + n₀))
  set a := min (i + n₀) ⌊Real.sqrt (f (i + n₀))⌋₊
  have haN : N ≤ a := hn₀ (i + n₀) (Nat.le_add_left n₀ i)
  refine measurable_rarelyVisitedEdgeCount
    (S := fun k ω' ↦ S (a + k) ω' - S a ω') (fun k ↦ ?_) (i + n₀ - a)
  rw [show (fun ω' : Ω ↦ S (a + k) ω' - S a ω') =
      fun ω' : Ω ↦ ∑ j ∈ Finset.range k, (S (a + j + 1) ω' - S (a + j) ω') from
    funext (shift_sub_eq_sum_increments S a k)]
  refine Finset.measurable_sum (Finset.range k) fun j _ ↦ ?_
  have haj : N ≤ a + j := haN.trans (Nat.le_add_right a j)
  have hmeas_s : @Measurable Ω ℤ (s (a + j)) _ (fun ω' : Ω ↦ S (a + j + 1) ω' - S (a + j) ω') :=
    comap_measurable _
  exact hmeas_s.mono (le_iSup₂_of_le (a + j) haj le_rfl) le_rfl

private lemma exists_nonneg_ereal_eq_one_of_measurable_tail {Ω : Type*} [m0 : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ → MeasurableSpace Ω}
    (h_le : ∀ k : ℕ, s k ≤ m0) (h_indep : iIndep s P) {L : Ω → EReal}
    (hL_tail : @Measurable Ω EReal (Filter.limsup s Filter.atTop) _ L)
    (hL_nonneg : ∀ ω : Ω, 0 ≤ L ω) :
    ∃ C : EReal, 0 ≤ C ∧ P {ω | L ω = C} = 1 := by
  have htail_le : Filter.limsup s Filter.atTop ≤ m0 :=
    Filter.limsup_le_iSup.trans (iSup_le h_le)
  have hL_meas : Measurable L := hL_tail.mono htail_le le_rfl
  have h01 : ∀ c : EReal, P {ω | c ≤ L ω} = 0 ∨ P {ω | c ≤ L ω} = 1 := fun c ↦
    measure_zero_or_one_of_measurableSet_limsup_atTop h_le h_indep
      (hL_tail (measurableSet_Ici : MeasurableSet (Set.Ici c)))
  let S₁ : Set EReal := {c : EReal | P {ω | c ≤ L ω} = 1}
  let C : EReal := sSup S₁
  have h0_mem : (0 : EReal) ∈ S₁ := by
    change P {ω | 0 ≤ L ω} = 1
    rw [show {ω | 0 ≤ L ω} = Set.univ from Set.eq_univ_of_forall hL_nonneg, measure_univ]
  have hC0 : 0 ≤ C := le_sSup h0_mem
  have hgt_zero : P {ω | C < L ω} = 0 := by
    have hsub : {ω | C < L ω} ⊆ ⋃ (q : ℚ) (_ : C < ((q : ℝ) : EReal)),
        {ω | ((q : ℝ) : EReal) ≤ L ω} := fun ω hω ↦ by
      rcases EReal.exists_rat_btwn_of_lt hω with ⟨q, hCq, hqL⟩
      exact Set.mem_iUnion₂.mpr ⟨q, hCq, hqL.le⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q ↦ measure_iUnion_null fun hCq ↦ ?_)
    refine (h01 ((q : ℝ) : EReal)).resolve_right fun h1 ↦ ?_
    exact not_le_of_gt hCq (le_sSup h1)
  have hlt_zero : P {ω | L ω < C} = 0 := by
    have hsub : {ω | L ω < C} ⊆ ⋃ (q : ℚ) (_ : ((q : ℝ) : EReal) < C),
        {ω | L ω < ((q : ℝ) : EReal)} := fun ω hω ↦ by
      rcases EReal.exists_rat_btwn_of_lt hω with ⟨q, hLq, hqC⟩
      exact Set.mem_iUnion₂.mpr ⟨q, hqC, hLq⟩
    refine measure_mono_null hsub (measure_iUnion_null fun q ↦ measure_iUnion_null fun hqC ↦ ?_)
    rcases lt_sSup_iff.mp hqC with ⟨c, hc1, hqc⟩
    have hq_ge_one : P {ω | ((q : ℝ) : EReal) ≤ L ω} = 1 := by
      refine le_antisymm prob_le_one ?_
      rw [← hc1]
      exact measure_mono fun ω (hω : c ≤ L ω) ↦ hqc.le.trans hω
    have hmeas_ge : MeasurableSet {ω | ((q : ℝ) : EReal) ≤ L ω} := hL_meas measurableSet_Ici
    have hcompl : {ω | L ω < ((q : ℝ) : EReal)} = {ω | ((q : ℝ) : EReal) ≤ L ω}ᶜ := by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
    rw [hcompl]
    exact (prob_compl_eq_zero_iff hmeas_ge).mpr hq_ge_one
  refine ⟨C, hC0, ?_⟩
  have hmeas_eq : MeasurableSet {ω | L ω = C} := hL_meas (measurableSet_singleton C)
  rw [← prob_compl_eq_zero_iff hmeas_eq]
  have hcompl_eq : {ω | L ω = C}ᶜ = {ω | L ω < C} ∪ {ω | C < L ω} := by
    ext ω; exact ne_iff_lt_or_gt
  rw [hcompl_eq]
  exact measure_union_null hlt_zero hgt_zero

/-! ### Public zero-one limit theorems -/

/-- For a simple symmetric random walk `S` on `ℤ` and any scaling sequence `f : ℕ → ℝ` tending to
`+∞`, there exists a deterministic constant `C : EReal` with `0 ≤ C` such that the event
`{ω | limsup_{n → ∞} ((α(n)(ω) / f(n) : ℝ) : EReal) = C}` has probability `1`. -/
theorem exists_nonneg_ereal_limsup_rarelyVisitedEdgeCount_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ C : EReal, 0 ≤ C ∧
      P {ω | Filter.limsup
        (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / f n : ℝ) : EReal))
        Filter.atTop = C} = 1 := by
  have hS : ∀ k : ℕ, Measurable (S k) :=
    IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)
  let Δ : ℕ → Ω → ℤ := fun k ω ↦ S (k + 1) ω - S k ω
  let s : ℕ → MeasurableSpace Ω := fun k ↦ MeasurableSpace.comap (Δ k) inferInstance
  have h_le : ∀ k : ℕ, s k ≤ ‹MeasurableSpace Ω› := fun k ↦ ((hS (k + 1)).sub (hS k)).comap_le
  have h_indep : iIndep s P :=
    (IsSimpleSymmRandomWalkAt.indep_increments (P := P) (S := S) (x := 0)).iIndep
  let L' : Ω → EReal :=
    fun ω ↦ Filter.limsup (fun n : ℕ ↦ (((truncCount S f n ω : ℝ) / f n : ℝ) : EReal)) Filter.atTop
  have hL'_nonneg : ∀ ω : Ω, 0 ≤ L' ω := fun ω ↦ by
    refine Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
    filter_upwards [hf.eventually (Filter.eventually_gt_atTop 0)] with n hfn
    exact EReal.coe_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) hfn.le)
  obtain ⟨C, hC0, hC1⟩ := exists_nonneg_ereal_eq_one_of_measurable_tail h_le h_indep
    (measurable_truncCount_limsup_tail S hf) hL'_nonneg
  refine ⟨C, hC0, ?_⟩
  simpa only [limsup_rarelyVisitedEdgeCount_div_eq_truncCount S hf] using hC1

/-- Almost-sure formulation of `exists_nonneg_ereal_limsup_rarelyVisitedEdgeCount_div`: for a simple
symmetric random walk `S` on `ℤ` and any scaling sequence `f : ℕ → ℝ` tending to `+∞`, there exists
`C : EReal` with `0 ≤ C` such that `limsup_{n → ∞} ((α(n)(ω) / f(n) : ℝ) : EReal) = C` almost
surely. -/
theorem exists_nonneg_ereal_ae_limsup_rarelyVisitedEdgeCount_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℤ} [IsSimpleSymmRandomWalk P S]
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃ C : EReal, 0 ≤ C ∧
      ∀ᵐ ω ∂P, Filter.limsup
        (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / f n : ℝ) : EReal))
        Filter.atTop = C := by
  obtain ⟨C, hC0, hC1⟩ :=
    exists_nonneg_ereal_limsup_rarelyVisitedEdgeCount_div (P := P) (S := S) hf
  have hL_meas : Measurable (fun ω : Ω ↦
      Filter.limsup (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / f n : ℝ) : EReal))
        Filter.atTop) :=
    measurable_ereal_limsup_rarelyVisitedEdgeCount_div
      (IsSimpleSymmRandomWalkAt.measurable_step (P := P) (S := S) (x := 0)) f
  have hmeas_eq : MeasurableSet {ω : Ω |
      Filter.limsup (fun n : ℕ ↦ (((rarelyVisitedEdgeCount S n ω : ℝ) / f n : ℝ) : EReal))
        Filter.atTop = C} :=
    hL_meas (measurableSet_singleton C)
  exact ⟨C, hC0, ae_iff.mpr ((prob_compl_eq_zero_iff hmeas_eq).mpr hC1)⟩

end Papers.arxiv_2310_16657
