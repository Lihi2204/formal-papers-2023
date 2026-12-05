module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denys Slobodianiuk, "The set of limits of
   Riemann integral sums of a multifunction and Banach space geometry", arXiv:2308.03178,
   https://arxiv.org/abs/2308.03178. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03178.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Kadets's `L₁[0, 1]` Counterexample for Non-Convex Multifunction Limits

This module formalizes Kadets's counterexample in `L₁[0, 1]` (`L1Unit`), proving that there
exists a nonempty-valued bounded multifunction `F : [0, 1] → 2^X \ {∅}` whose Riemann integral
limit set `multiLimitSet F` contains a non-convex set `kadetsE 0 1` and therefore satisfies
`¬ (multiLimitSet F ⊆ multiLimitSet (convMultifunction F))`.

It also proves the branch collision in the literal prime-indexed piecewise formula from the
source (`kadets_prime_branch_collision` at `x = 1 / 2` for `p = 3, n = 2` versus `p = 5, n = 3`),
together with the sharp dyadic repair `kadetsDyadicF`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_03178

open Filter Finset MeasureTheory PaperLib
open scoped BigOperators Pointwise Topology ENNReal

section Carrier

/-- Lebesgue measure restricted to the unit interval `[0, 1]`. -/
def l1UnitMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Definitional expansion of `l1UnitMeasure`. -/
theorem l1UnitMeasure_def :
    l1UnitMeasure = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by rw [l1UnitMeasure]

instance instIsFiniteMeasureL1UnitMeasure : MeasureTheory.IsFiniteMeasure l1UnitMeasure := by
  rw [l1UnitMeasure_def]; infer_instance

/-- The unit interval `[0, 1]` has `l1UnitMeasure` equal to `1`. -/
@[simp]
theorem l1UnitMeasure_univ : l1UnitMeasure Set.univ = 1 := by
  rw [l1UnitMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

/-- The real-valued `l1UnitMeasure` of `Set.univ` equals `1`. -/
@[simp]
theorem l1UnitMeasure_real_univ : l1UnitMeasure.real Set.univ = 1 := by
  simp [measureReal_def]

instance instNeZeroL1UnitMeasure : NeZero l1UnitMeasure :=
  ⟨fun h ↦ by simpa [h] using l1UnitMeasure_univ⟩

private lemma l1UnitMeasure_singleton (c : ℝ) : l1UnitMeasure ({c} : Set ℝ) = 0 := by
  rw [l1UnitMeasure_def, Measure.restrict_apply (measurableSet_singleton c)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private lemma l1UnitMeasure_eq_volume_of_measurable {s : Set ℝ} (hm : MeasurableSet s)
    (hs : s ⊆ Set.Icc (0 : ℝ) 1) : l1UnitMeasure s = MeasureTheory.volume s := by
  rw [l1UnitMeasure_def, Measure.restrict_apply hm, Set.inter_eq_left.2 hs]

/-- The real Banach space `L₁[0, 1]`. -/
abbrev L1Unit : Type := MeasureTheory.Lp ℝ (1 : ℝ≥0∞) l1UnitMeasure

/-- The subset `E[a, b] ⊆ L₁[0, 1]` of `L₁`-classes of characteristic functions of measurable
subsets of `[a, b]`. -/
def kadetsE (a b : ℝ) : Set L1Unit :=
  {g : L1Unit | ∃ (s : Set ℝ) (hs : MeasurableSet s), s ⊆ Set.Icc a b ∧
    g = MeasureTheory.indicatorConstLp 1 hs
      (MeasureTheory.measure_ne_top l1UnitMeasure s) (1 : ℝ)}

/-- Definitional expansion of `kadetsE`. -/
theorem kadetsE_def :
    kadetsE = fun a b : ℝ ↦
      {g : L1Unit | ∃ (s : Set ℝ) (hs : MeasurableSet s), s ⊆ Set.Icc a b ∧
        g = MeasureTheory.indicatorConstLp 1 hs
          (MeasureTheory.measure_ne_top l1UnitMeasure s) (1 : ℝ)} := by
  funext a b; rw [kadetsE]

/-- Membership characterization for `kadetsE a b`. -/
@[simp]
theorem mem_kadetsE_iff {a b : ℝ} {g : L1Unit} :
    g ∈ kadetsE a b ↔ ∃ (s : Set ℝ) (hs : MeasurableSet s), s ⊆ Set.Icc a b ∧
      g = MeasureTheory.indicatorConstLp 1 hs
        (MeasureTheory.measure_ne_top l1UnitMeasure s) (1 : ℝ) := by
  rw [kadetsE_def]; rfl

/-- The zero function belongs to `kadetsE a b` for any `a, b : ℝ`. -/
theorem zero_mem_kadetsE (a b : ℝ) : (0 : L1Unit) ∈ kadetsE a b := by
  rw [mem_kadetsE_iff]
  exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, indicatorConstLp_empty.symm⟩

/-- Every `kadetsE a b` is nonempty. -/
theorem kadetsE_nonempty (a b : ℝ) : (kadetsE a b).Nonempty := ⟨0, zero_mem_kadetsE a b⟩

/-- The indicator of `[0, 1]` belongs to `kadetsE 0 1`. -/
theorem indicator_Icc_mem_kadetsE :
    MeasureTheory.indicatorConstLp (μ := l1UnitMeasure) 1
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      (MeasureTheory.measure_ne_top l1UnitMeasure _) (1 : ℝ) ∈ kadetsE 0 1 := by
  rw [mem_kadetsE_iff]
  exact ⟨Set.Icc 0 1, measurableSet_Icc, Set.Subset.rfl, rfl⟩

/-- Any element of `kadetsE a b` has norm at most `b - a` when `0 ≤ a ≤ b ≤ 1`. -/
theorem norm_le_sub_of_mem_kadetsE {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    {g : L1Unit} (hg : g ∈ kadetsE a b) : ‖g‖ ≤ b - a := by
  obtain ⟨s, hs, hsub, rfl⟩ := mem_kadetsE_iff.1 hg
  rw [norm_indicatorConstLp one_ne_zero ENNReal.coe_ne_top]
  simp only [norm_one, ENNReal.toReal_one, div_one, Real.rpow_one, one_mul]
  have hle : l1UnitMeasure.real s ≤ l1UnitMeasure.real (Set.Icc a b) :=
    measureReal_mono hsub (measure_ne_top l1UnitMeasure _)
  have hIcc_real : l1UnitMeasure.real (Set.Icc a b) = b - a := by
    rw [measureReal_def,
      l1UnitMeasure_eq_volume_of_measurable measurableSet_Icc (Set.Icc_subset_Icc ha hb),
      Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  exact hle.trans_eq hIcc_real

/-- Every element of `kadetsE a b` has norm at most `1`. -/
theorem norm_le_one_of_mem_kadetsE {a b : ℝ} {g : L1Unit} (hg : g ∈ kadetsE a b) :
    ‖g‖ ≤ 1 := by
  obtain ⟨s, hs, -, rfl⟩ := mem_kadetsE_iff.1 hg
  rw [norm_indicatorConstLp one_ne_zero ENNReal.coe_ne_top]
  simp only [norm_one, ENNReal.toReal_one, div_one, Real.rpow_one, one_mul]
  simpa using measureReal_mono (Set.subset_univ s) (measure_ne_top l1UnitMeasure _)

/-- Every set `kadetsE a b` is bounded in `L1Unit`. -/
theorem kadetsE_isBounded (a b : ℝ) : Bornology.IsBounded (kadetsE a b) :=
  isBounded_iff_forall_norm_le.2 ⟨1, fun _ hg ↦ norm_le_one_of_mem_kadetsE hg⟩

/-- Every set `kadetsE a b` is closed in `L1Unit`. -/
theorem kadetsE_isClosed (a b : ℝ) : IsClosed (kadetsE a b) := by
  refine IsSeqClosed.isClosed fun u g hu hg ↦ ?_
  have hspec : ∀ n, ∃ (s : Set ℝ) (hs : MeasurableSet s), s ⊆ Set.Icc a b ∧
      u n = indicatorConstLp 1 hs (measure_ne_top l1UnitMeasure s) (1 : ℝ) :=
    fun n ↦ mem_kadetsE_iff.1 (hu n)
  choose s hs hsub hu_eq using hspec
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hae_ind : ∀ᵐ x ∂l1UnitMeasure, ∀ n, u n x = (s n).indicator (fun _ ↦ (1 : ℝ)) x :=
    ae_all_iff.2 fun n ↦ by rw [hu_eq n]; exact indicatorConstLp_coeFn
  have h01_closed : IsClosed ({(0 : ℝ), 1} : Set ℝ) :=
    isClosed_singleton.union isClosed_singleton
  have hg_props : ∀ᵐ x ∂l1UnitMeasure,
      (g x = 0 ∨ g x = 1) ∧ (x ∉ Set.Icc a b → g x = 0) := by
    refine (hns.and hae_ind).mono fun x ⟨htend, hind⟩ ↦ ⟨?_, ?_⟩
    · have hmem : ∀ i, u (ns i) x ∈ ({(0 : ℝ), 1} : Set ℝ) := fun i ↦ by
        rw [hind (ns i)]; by_cases hx : x ∈ s (ns i) <;> simp [hx]
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
        h01_closed.mem_of_tendsto htend (Eventually.of_forall hmem)
    · intro hx_not
      have hzero : (fun i ↦ u (ns i) x) = fun _ ↦ (0 : ℝ) := funext fun i ↦ by
        have hxs : x ∉ s (ns i) := fun hmem ↦ hx_not (hsub (ns i) hmem)
        rw [hind (ns i)]; simp [hxs]
      rw [hzero] at htend; exact tendsto_nhds_unique htend tendsto_const_nhds
  let t : Set ℝ := Set.Icc a b ∩ {x : ℝ | g x = 1}
  have ht_meas : MeasurableSet t :=
    measurableSet_Icc.inter ((Lp.stronglyMeasurable g).measurable (measurableSet_singleton 1))
  rw [mem_kadetsE_iff]
  refine ⟨t, ht_meas, Set.inter_subset_left, Lp.ext ?_⟩
  filter_upwards [hg_props, indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := l1UnitMeasure)
    (hs := ht_meas) (hμs := measure_ne_top l1UnitMeasure t) (c := (1 : ℝ))] with x hx hind
  rw [hind]
  rcases hx.1 with hx0 | hx1
  · simp [t, hx0]
  · have hxIcc : x ∈ Set.Icc a b := by by_contra hnot; linarith [hx.2 hnot]
    simp [t, hx1, hxIcc]

/-- The set `kadetsE 0 1` is not convex in `L1Unit`. -/
theorem not_convex_kadetsE_zero_one : ¬ Convex ℝ (kadetsE 0 1) := by
  intro hconv
  let s₀ : Set ℝ := Set.Icc (0 : ℝ) 1
  let g₁ : L1Unit := indicatorConstLp 1 (measurableSet_Icc : MeasurableSet s₀)
    (measure_ne_top l1UnitMeasure s₀) (1 : ℝ)
  have hg_mem : (1 / 2 : ℝ) • (0 : L1Unit) + (1 / 2 : ℝ) • g₁ ∈ kadetsE 0 1 :=
    hconv (zero_mem_kadetsE 0 1) indicator_Icc_mem_kadetsE
      (by norm_num) (by norm_num) (by norm_num)
  rw [smul_zero, zero_add] at hg_mem
  obtain ⟨s, hs, -, heq⟩ := mem_kadetsE_iff.1 hg_mem
  have hae_eq : ∀ᵐ x ∂l1UnitMeasure,
      (1 / 2 : ℝ) * s₀.indicator (fun _ ↦ (1 : ℝ)) x =
        s.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) g₁,
      indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := l1UnitMeasure)
        (hs := (measurableSet_Icc : MeasurableSet s₀))
        (hμs := measure_ne_top l1UnitMeasure s₀) (c := (1 : ℝ)),
      indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := l1UnitMeasure)
        (hs := hs) (hμs := measure_ne_top l1UnitMeasure s) (c := (1 : ℝ))]
      with x hsmul hind1 hind2
    rw [← hind2, ← heq, hsmul, Pi.smul_apply, smul_eq_mul, hind1]
  have hae_Icc : ∀ᵐ x ∂l1UnitMeasure, x ∈ s₀ := by
    rw [l1UnitMeasure_def]; exact ae_restrict_mem measurableSet_Icc
  obtain ⟨x, hx_eq, hx_Icc⟩ := (hae_eq.and hae_Icc).exists
  rw [Set.indicator_of_mem hx_Icc, mul_one] at hx_eq
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs] at hx_eq; norm_num at hx_eq
  · rw [Set.indicator_of_notMem hxs] at hx_eq; norm_num at hx_eq

end Carrier

section PrimeBranchDisproof

/-- Branch collision in the literal prime-indexed piecewise formula: at `x = 1 / 2`, both
`(p = 3, n = 2)` and `(p = 5, n = 3)` match `x = (2 * n - 1) / (2 * p)`, yet their branches
`3 • E[1 / 3, 2 / 3]` and `5 • E[2 / 5, 3 / 5]` are distinct sets in `L1Unit`. -/
theorem kadets_prime_branch_collision :
    Nat.Prime 3 ∧ 1 ≤ 2 ∧ 2 ≤ 3 ∧ ((2 * (2 : ℝ) - 1) / (2 * 3) = 1 / 2) ∧
    Nat.Prime 5 ∧ 1 ≤ 3 ∧ 3 ≤ 5 ∧ ((2 * (3 : ℝ) - 1) / (2 * 5) = 1 / 2) ∧
    (3 : ℝ) • kadetsE (1 / 3) (2 / 3) ≠ (5 : ℝ) • kadetsE (2 / 5) (3 / 5) := by
  refine ⟨by decide, by decide, by decide, by norm_num,
    by decide, by decide, by decide, by norm_num, ?_⟩
  intro heq
  let s₁ : Set ℝ := Set.Icc (1 / 3 : ℝ) (2 / 3)
  let g₀ : L1Unit := indicatorConstLp 1 (measurableSet_Icc : MeasurableSet s₁)
    (measure_ne_top l1UnitMeasure s₁) (1 : ℝ)
  have hg₀ : g₀ ∈ kadetsE (1 / 3) (2 / 3) :=
    mem_kadetsE_iff.2 ⟨s₁, measurableSet_Icc, Set.Subset.rfl, rfl⟩
  have hmem : (3 : ℝ) • g₀ ∈ (5 : ℝ) • kadetsE (2 / 5) (3 / 5) := by
    rw [← heq]; exact Set.smul_mem_smul_set hg₀
  obtain ⟨h, hh, hh_eq⟩ := Set.mem_smul_set.1 hmem
  obtain ⟨s, hs, hsub, rfl⟩ := mem_kadetsE_iff.1 hh
  let u : Set ℝ := Set.Ico (1 / 3 : ℝ) (2 / 5)
  have hu_pos : l1UnitMeasure u ≠ 0 := by
    rw [l1UnitMeasure_eq_volume_of_measurable measurableSet_Ico
      (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc (by norm_num) (by norm_num))),
      Real.volume_Ico]
    norm_num
  have hnb : (ae (l1UnitMeasure.restrict u)).NeBot := ae_restrict_neBot.2 hu_pos
  have hae_eq : ∀ᵐ x ∂l1UnitMeasure,
      (5 : ℝ) * s.indicator (fun _ ↦ (1 : ℝ)) x =
        (3 : ℝ) * s₁.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [Lp.coeFn_smul (5 : ℝ) (indicatorConstLp 1 hs
        (measure_ne_top l1UnitMeasure s) (1 : ℝ)),
      indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := l1UnitMeasure)
        (hs := hs) (hμs := measure_ne_top l1UnitMeasure s) (c := (1 : ℝ)),
      Lp.coeFn_smul (3 : ℝ) g₀,
      indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := l1UnitMeasure)
        (hs := (measurableSet_Icc : MeasurableSet s₁))
        (hμs := measure_ne_top l1UnitMeasure s₁) (c := (1 : ℝ))]
      with x hsm5 hind5 hsm3 hind3
    rw [← hind5, ← hind3]
    simp only [Pi.smul_apply, smul_eq_mul] at hsm5 hsm3
    rw [← hsm5, ← hsm3, hh_eq]
  have hr := (ae_restrict_of_ae hae_eq).and
    (ae_restrict_mem (measurableSet_Ico : MeasurableSet u))
  obtain ⟨x, hx_eq, hx_u⟩ := hr.exists
  have hx_Icc : x ∈ s₁ := ⟨hx_u.1, hx_u.2.le.trans (by norm_num)⟩
  have hx_not_s : x ∉ s := fun hxs ↦ by linarith [hx_u.2, (hsub hxs).1]
  rw [Set.indicator_of_notMem hx_not_s, Set.indicator_of_mem hx_Icc] at hx_eq
  norm_num at hx_eq

end PrimeBranchDisproof

section DyadicRepair

/-- Predicate stating that `x` is the midpoint `(2 * n - 1) / 2 ^ (k + 1)` of the `n`-th dyadic
subinterval at level `k ≥ 1`. -/
def IsKadetsDyadicTag (x : ℝ) (k n : ℕ) : Prop :=
  1 ≤ k ∧ 1 ≤ n ∧ n ≤ 2 ^ k ∧
    x = ((2 * n - 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)

/-- Definitional expansion of `IsKadetsDyadicTag`. -/
theorem isKadetsDyadicTag_def (x : ℝ) (k n : ℕ) :
    IsKadetsDyadicTag x k n =
      (1 ≤ k ∧ 1 ≤ n ∧ n ≤ 2 ^ k ∧
        x = ((2 * n - 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
  rw [IsKadetsDyadicTag]

/-- Characterization of `IsKadetsDyadicTag`. -/
@[simp]
theorem isKadetsDyadicTag_iff {x : ℝ} {k n : ℕ} :
    IsKadetsDyadicTag x k n ↔
      1 ≤ k ∧ 1 ≤ n ∧ n ≤ 2 ^ k ∧
        x = ((2 * n - 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
  rw [isKadetsDyadicTag_def]

private lemma eq_of_odd_mul_two_pow_eq {a b p q : ℕ} (ha : ¬ 2 ∣ a) (hb : ¬ 2 ∣ b)
    (h : a * 2 ^ p = b * 2 ^ q) : p = q ∧ a = b := by
  wlog hpq : p ≤ q generalizing a b p q
  · obtain ⟨h1, h2⟩ := this hb ha h.symm (le_of_not_ge hpq)
    exact ⟨h1.symm, h2.symm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [pow_add, mul_comm (2 ^ p) (2 ^ d), ← mul_assoc] at h
  have hmul : a = b * 2 ^ d := Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) p) h
  rcases d with _ | d
  · simp only [pow_zero, mul_one] at hmul
    exact ⟨rfl, hmul⟩
  · exfalso
    apply ha
    rw [hmul, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left 2 _) b

/-- Uniqueness of the dyadic index `(k, n)` representing a dyadic midpoint. -/
theorem kadetsDyadic_index_unique {k₁ n₁ k₂ n₂ : ℕ}
    (_hk₁ : 1 ≤ k₁) (hn₁ : 1 ≤ n₁) (_hn₁' : n₁ ≤ 2 ^ k₁)
    (_hk₂ : 1 ≤ k₂) (hn₂ : 1 ≤ n₂) (_hn₂' : n₂ ≤ 2 ^ k₂)
    (heq : ((2 * n₁ - 1 : ℕ) : ℝ) / ((2 ^ (k₁ + 1) : ℕ) : ℝ) =
      ((2 * n₂ - 1 : ℕ) : ℝ) / ((2 ^ (k₂ + 1) : ℕ) : ℝ)) :
    k₁ = k₂ ∧ n₁ = n₂ := by
  have h1 : ((2 ^ (k₁ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((2 ^ (k₂ + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hcross : ((2 * n₁ - 1 : ℕ) : ℝ) * ((2 ^ (k₂ + 1) : ℕ) : ℝ) =
      ((2 * n₂ - 1 : ℕ) : ℝ) * ((2 ^ (k₁ + 1) : ℕ) : ℝ) := (div_eq_div_iff h1 h2).1 heq
  have hnat : (2 * n₁ - 1) * 2 ^ (k₂ + 1) = (2 * n₂ - 1) * 2 ^ (k₁ + 1) := by
    exact_mod_cast hcross
  obtain ⟨hk_eq, hn_eq⟩ :=
    eq_of_odd_mul_two_pow_eq (by omega) (by omega) hnat
  omega

/-- Sharp dyadic multifunction on `[0, 1]` taking
`2 ^ k • kadetsE ((2 * n - 2) / 2 ^ (k + 1)) (2 * n / 2 ^ (k + 1))` at each dyadic midpoint
`(2 * n - 1) / 2 ^ (k + 1)` (`1 ≤ k`, `1 ≤ n ≤ 2 ^ k`) and `{0}` elsewhere. -/
def kadetsDyadicF (x : ℝ) : Set L1Unit := by
  classical
  exact if h : ∃ p : ℕ × ℕ, IsKadetsDyadicTag x p.1 p.2 then
    let k := h.choose.1
    let n := h.choose.2
    ((2 ^ k : ℕ) : ℝ) • kadetsE
      (((2 * n - 2 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ))
      (((2 * n : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ))
  else
    {(0 : L1Unit)}

/-- Value of `kadetsDyadicF` at any dyadic midpoint `(2 * n - 1) / 2 ^ (k + 1)`. -/
theorem kadetsDyadicF_apply_of_tag {x : ℝ} {k n : ℕ} (hk : 1 ≤ k) (hn1 : 1 ≤ n)
    (hn2 : n ≤ 2 ^ k) (hx : x = ((2 * n - 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) :
    kadetsDyadicF x = ((2 ^ k : ℕ) : ℝ) • kadetsE
      (((2 * n - 2 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ))
      (((2 * n : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
  classical
  have hex : ∃ p : ℕ × ℕ, IsKadetsDyadicTag x p.1 p.2 := ⟨(k, n), hk, hn1, hn2, hx⟩
  rw [kadetsDyadicF]
  split_ifs
  dsimp only
  obtain ⟨hk', hn1', hn2', hx'⟩ := isKadetsDyadicTag_iff.1 hex.choose_spec
  obtain ⟨hk_eq, hn_eq⟩ :=
    kadetsDyadic_index_unique hk' hn1' hn2' hk hn1 hn2 (hx'.symm.trans hx)
  rw [hk_eq, hn_eq]

/-- Value of `kadetsDyadicF` outside the set of dyadic midpoints. -/
theorem kadetsDyadicF_apply_of_not_tag {x : ℝ}
    (hx : ¬ ∃ p : ℕ × ℕ, IsKadetsDyadicTag x p.1 p.2) :
    kadetsDyadicF x = {(0 : L1Unit)} := by
  classical
  rw [kadetsDyadicF]
  split_ifs
  rfl

/-- Membership characterization for `kadetsDyadicF`. -/
theorem mem_kadetsDyadicF_iff {x : ℝ} {g : L1Unit} :
    g ∈ kadetsDyadicF x ↔
      (∃ k n : ℕ, IsKadetsDyadicTag x k n ∧
        g ∈ ((2 ^ k : ℕ) : ℝ) • kadetsE
          (((2 * n - 2 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ))
          (((2 * n : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ))) ∨
      ((¬ ∃ p : ℕ × ℕ, IsKadetsDyadicTag x p.1 p.2) ∧ g = 0) := by
  classical
  by_cases h : ∃ p : ℕ × ℕ, IsKadetsDyadicTag x p.1 p.2
  · obtain ⟨⟨k, n⟩, hk, hn1, hn2, hx⟩ := h
    rw [kadetsDyadicF_apply_of_tag hk hn1 hn2 hx]
    constructor
    · exact fun hg ↦ Or.inl ⟨k, n, isKadetsDyadicTag_iff.2 ⟨hk, hn1, hn2, hx⟩, hg⟩
    · rintro (⟨k', n', htag', hg'⟩ | ⟨hnot, _⟩)
      · obtain ⟨hk', hn1', hn2', hx'⟩ := isKadetsDyadicTag_iff.1 htag'
        obtain ⟨rfl, rfl⟩ :=
          kadetsDyadic_index_unique hk hn1 hn2 hk' hn1' hn2' (hx.symm.trans hx')
        exact hg'
      · exact absurd ⟨(k, n), hk, hn1, hn2, hx⟩ hnot
  · rw [kadetsDyadicF_apply_of_not_tag h]
    constructor
    · exact fun hg ↦ Or.inr ⟨h, Set.mem_singleton_iff.1 hg⟩
    · rintro (⟨k, n, htag, _⟩ | ⟨_, rfl⟩)
      · exact absurd ⟨(k, n), htag⟩ h
      · exact Set.mem_singleton 0

/-- The dyadic multifunction `kadetsDyadicF` is nonempty-valued on `[0, 1]`. -/
theorem kadetsDyadicF_isNonemptyValued : IsNonemptyValued kadetsDyadicF := by
  rw [isNonemptyValued_iff]
  intro t _
  by_cases h : ∃ p : ℕ × ℕ, IsKadetsDyadicTag t p.1 p.2
  · obtain ⟨⟨k, n⟩, hk, hn1, hn2, ht⟩ := h
    rw [kadetsDyadicF_apply_of_tag hk hn1 hn2 ht]
    exact (kadetsE_nonempty _ _).smul_set
  · rw [kadetsDyadicF_apply_of_not_tag h]
    exact Set.singleton_nonempty 0

/-- Every element in any value `kadetsDyadicF t` has norm at most `1`. -/
theorem kadetsDyadicF_norm_le_one {t : ℝ} {g : L1Unit} (hg : g ∈ kadetsDyadicF t) :
    ‖g‖ ≤ 1 := by
  rcases mem_kadetsDyadicF_iff.1 hg with ⟨k, n, htag, hg'⟩ | ⟨-, rfl⟩
  · obtain ⟨-, hn1, hn2, -⟩ := isKadetsDyadicTag_iff.1 htag
    obtain ⟨f, hf, rfl⟩ := Set.mem_smul_set.1 hg'
    have h2pos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have hab : ((2 * n - 2 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        ((2 * n : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 * n) 2) h2pos.le
    have hb_le : ((2 * n : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one h2pos]
      exact_mod_cast (show 2 * n ≤ 2 ^ (k + 1) by rw [pow_succ]; omega)
    have hf_le := norm_le_sub_of_mem_kadetsE (by positivity) hb_le hab hf
    have hsub_eq : ((2 * n : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) -
        ((2 * n - 2 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) = 1 / ((2 ^ k : ℕ) : ℝ) := by
      have hcast : ((2 * n - 2 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * n)]; push_cast; ring
      rw [← sub_div, hcast]; push_cast [pow_succ]
      have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
      field_simp [h2k]; ring
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((2 ^ k : ℕ) : ℝ) * ‖f‖
        ≤ ((2 ^ k : ℕ) : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hf_le.trans_eq hsub_eq) (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  · simp

/-- The dyadic multifunction `kadetsDyadicF` is bounded on `[0, 1]` with norm bound `1`. -/
theorem kadetsDyadicF_isBounded : IsBoundedMultifunction kadetsDyadicF := by
  rw [isBoundedMultifunction_iff]
  exact ⟨1, fun _ _ _ hg ↦ kadetsDyadicF_norm_le_one hg⟩

/-- The uniform norm bound `multiNormBound kadetsDyadicF` is at most `1`. -/
theorem multiNormBound_kadetsDyadicF_le_one : multiNormBound kadetsDyadicF ≤ 1 :=
  multiNormBound_le kadetsDyadicF_isNonemptyValued fun _ _ _ hg ↦ kadetsDyadicF_norm_le_one hg

/-- The uniform dyadic tagged partition of `[0, 1]` into `2 ^ k` subintervals tagged at their
midpoints `(2 * i + 1) / 2 ^ (k + 1)`. -/
def kadetsPartition (k : ℕ) : RiemannSum.TaggedPartition where
  size := 2 ^ k
  size_pos := Nat.two_pow_pos k
  pts := fun j ↦ (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)
  pts_zero := by simp
  pts_last := by simp only [Fin.val_last]; exact div_self (by positivity)
  strictMono := fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.2 hij) (by positivity)
  tag := fun i ↦ ((2 * i.1 + 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)
  tag_mem := fun i ↦ by
    have hpos : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    constructor
    · rw [Fin.val_castSucc, show (i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) =
        ((2 * i.1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) by push_cast [pow_succ]; ring]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (2 * i.1)) hpos.le
    · rw [Fin.val_succ, show ((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) =
        ((2 * i.1 + 2 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) by push_cast [pow_succ]; ring]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (2 * i.1 + 1)) hpos.le

/-- Size of `kadetsPartition k`. -/
@[simp]
theorem kadetsPartition_size (k : ℕ) : (kadetsPartition k).size = 2 ^ k := by
  rw [kadetsPartition]

/-- Partition points of `kadetsPartition k`. -/
@[simp]
theorem kadetsPartition_pts (k : ℕ) (j : Fin ((kadetsPartition k).size + 1)) :
    (kadetsPartition k).pts j = (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  dsimp [kadetsPartition]

/-- Sample tags of `kadetsPartition k`. -/
@[simp]
theorem kadetsPartition_tag (k : ℕ) (i : Fin (kadetsPartition k).size) :
    (kadetsPartition k).tag i = ((2 * i.1 + 1 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
  dsimp [kadetsPartition]

/-- Every subinterval of `kadetsPartition k` has length `1 / 2 ^ k`. -/
theorem kadetsPartition_sub (k : ℕ) (i : Fin (kadetsPartition k).size) :
    (kadetsPartition k).pts i.succ - (kadetsPartition k).pts i.castSucc =
      1 / ((2 ^ k : ℕ) : ℝ) := by
  simp only [kadetsPartition_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- The mesh of `kadetsPartition k` equals `1 / 2 ^ k`. -/
theorem kadetsPartition_mesh (k : ℕ) :
    (kadetsPartition k).mesh = 1 / ((2 ^ k : ℕ) : ℝ) := by
  rw [RiemannSum.TaggedPartition.mesh_def]
  refine le_antisymm
    ((Finset.sup'_le_iff _ _).2 fun i _ ↦ (kadetsPartition_sub k i).le) ?_
  refine le_trans (le_of_eq (kadetsPartition_sub k ⟨0, (kadetsPartition k).size_pos⟩).symm) ?_
  exact Finset.le_sup' (fun j : Fin (kadetsPartition k).size ↦
    (kadetsPartition k).pts j.succ - (kadetsPartition k).pts j.castSucc) (Finset.mem_univ _)

/-- The mesh of `kadetsPartition k` tends to `0` as `k → ∞`. -/
theorem tendsto_kadetsPartition_mesh :
    Tendsto (fun k ↦ (kadetsPartition k).mesh) atTop (𝓝 0) := by
  have h_eq : (fun k ↦ (kadetsPartition k).mesh) = fun k ↦ (1 / 2 : ℝ) ^ k := funext fun k ↦ by
    rw [kadetsPartition_mesh, Nat.cast_pow, Nat.cast_ofNat, one_div, ← inv_pow, ← one_div]
  rw [h_eq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma sum_indicatorConstLp_dyadic_eq_iUnion (k : ℕ)
    (s : Fin (2 ^ k) → Set ℝ) (hs : ∀ i, MeasurableSet (s i))
    (hsub : ∀ i, s i ⊆ Set.Icc ((i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))
      (((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))) :
    ∑ i : Fin (2 ^ k), MeasureTheory.indicatorConstLp (μ := l1UnitMeasure) 1 (hs i)
        (MeasureTheory.measure_ne_top l1UnitMeasure _) (1 : ℝ) =
      MeasureTheory.indicatorConstLp (μ := l1UnitMeasure) 1 (MeasurableSet.iUnion hs)
        (MeasureTheory.measure_ne_top l1UnitMeasure _) (1 : ℝ) := by
  refine Lp.ext ?_
  have hae_pts : ∀ᵐ x ∂l1UnitMeasure, ∀ m : Fin (2 ^ k + 1),
      x ≠ (m.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
    ae_all_iff.2 fun m ↦ by
      rw [ae_iff]; simp only [ne_eq, Classical.not_not]; exact l1UnitMeasure_singleton _
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      (fun i : Fin (2 ^ k) ↦ indicatorConstLp (μ := l1UnitMeasure) 1 (hs i)
        (measure_ne_top l1UnitMeasure _) (1 : ℝ)),
    ae_all_iff.2 fun i ↦ indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := l1UnitMeasure)
      (hs := hs i) (hμs := measure_ne_top l1UnitMeasure _) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := l1UnitMeasure)
      (hs := MeasurableSet.iUnion hs) (hμs := measure_ne_top l1UnitMeasure _) (c := (1 : ℝ)),
    hae_pts] with x hx_sum hx_each hx_union hx_pts
  rw [hx_sum, hx_union]
  have huniq : ∀ i j : Fin (2 ^ k), x ∈ s i → x ∈ s j → i = j := by
    intro i j hxi hxj
    by_contra hne
    wlog hij : i < j generalizing i j
    · exact this j i hxj hxi (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hij) (Ne.symm hne))
    have hhi : x ≤ ((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := (hsub i hxi).2
    have hlo : (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ x := (hsub j hxj).1
    have hmid : ((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ (j.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (hij : i.1 + 1 ≤ j.1)) (by positivity)
    exact hx_pts ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ (le_antisymm (hhi.trans hmid) hlo)
  by_cases hex : ∃ i₀ : Fin (2 ^ k), x ∈ s i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Set.indicator_of_mem (Set.mem_iUnion.2 ⟨i₀, hi₀⟩), Finset.sum_eq_single i₀]
    · rw [hx_each i₀, Set.indicator_of_mem hi₀]
    · exact fun i _ hi_ne ↦ by
        rw [hx_each i, Set.indicator_of_notMem fun hxi ↦ hi_ne (huniq i i₀ hxi hi₀)]
    · exact fun hnot ↦ absurd (Finset.mem_univ i₀) hnot
  · push Not at hex
    rw [Set.indicator_of_notMem (by simpa [Set.mem_iUnion] using hex)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hx_each i, Set.indicator_of_notMem (hex i)]

private lemma mem_dyadic_Icc_of_mem_Icc_zero_one (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ i : Fin (2 ^ k),
      x ∈ Set.Icc ((i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))
        (((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · refine ⟨⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one⟩, ?_⟩
    have h1 : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    have hcast : ((2 ^ k - 1 : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_one]
    exact ⟨by rw [div_le_one hpos, hcast]; linarith,
      by rw [one_le_div hpos, Nat.sub_add_cancel h1]⟩
  · let m : ℕ := ⌊x * ((2 ^ k : ℕ) : ℝ)⌋₊
    have hm_lt : m < 2 ^ k := by
      rw [Nat.floor_lt (mul_nonneg hx.1 hpos.le)]; exact (mul_lt_iff_lt_one_left hpos).2 hlt
    refine ⟨⟨m, hm_lt⟩, (div_le_iff₀ hpos).2 (Nat.floor_le (mul_nonneg hx.1 hpos.le)),
      (le_div_iff₀ hpos).2 ?_⟩
    have hm_le : x * ((2 ^ k : ℕ) : ℝ) ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    simpa [Nat.cast_add, Nat.cast_one] using hm_le

/-- For every `k ≥ 1`, the multifunction Riemann integral sum `multiSum kadetsDyadicF` on the
uniform dyadic partition `kadetsPartition k` equals `kadetsE 0 1`. -/
theorem multiSum_kadetsDyadicF_eq (k : ℕ) (hk : 1 ≤ k) :
    multiSum kadetsDyadicF (kadetsPartition k) = kadetsE 0 1 := by
  have hsz : (kadetsPartition k).size = 2 ^ k := kadetsPartition_size k
  let e : Fin (kadetsPartition k).size ≃ Fin (2 ^ k) := (Fin.castOrderIso hsz).toEquiv
  have hbranch : ∀ i : Fin (kadetsPartition k).size,
      kadetsDyadicF ((kadetsPartition k).tag i) =
        ((2 ^ k : ℕ) : ℝ) • kadetsE
          ((i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
    intro i
    have htag := kadetsDyadicF_apply_of_tag (x := (kadetsPartition k).tag i)
      hk (Nat.succ_pos i.1) (hsz ▸ i.isLt) (n := i.1 + 1) (by
        rw [kadetsPartition_tag, show 2 * (i.1 + 1) - 1 = 2 * i.1 + 1 by omega])
    have ha : ((2 * (i.1 + 1) - 2 : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) =
        (i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      rw [show 2 * (i.1 + 1) - 2 = 2 * i.1 by omega]; push_cast [pow_succ]; ring
    have hb : ((2 * (i.1 + 1) : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) =
        ((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      push_cast [pow_succ]; ring
    rw [htag, ha, hb]
  ext x
  rw [mem_multiSum_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hmem_g : ∀ i : Fin (kadetsPartition k).size,
        ∃ g ∈ kadetsE ((i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))
          (((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)), ((2 ^ k : ℕ) : ℝ) • g = y i := fun i ↦ by
      have hyi := hy i; rw [hbranch i] at hyi; exact Set.mem_smul_set.1 hyi
    choose g hg_mem hg_eq using hmem_g
    have hsum_eq : ∑ i : Fin (kadetsPartition k).size,
          ((kadetsPartition k).pts i.succ - (kadetsPartition k).pts i.castSucc) • y i =
          ∑ i : Fin (2 ^ k), g (e.symm i) := by
      rw [← e.sum_comp (fun j ↦ g (e.symm j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Equiv.symm_apply_apply, kadetsPartition_sub k i, ← hg_eq i, smul_smul,
        one_div_mul_cancel (by positivity), one_smul]
    rw [hsum_eq]
    have hs_ex : ∀ i : Fin (2 ^ k), ∃ (s : Set ℝ) (hs : MeasurableSet s),
        s ⊆ Set.Icc ((i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))
          (((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) ∧
        g (e.symm i) = indicatorConstLp 1 hs (measure_ne_top l1UnitMeasure s) (1 : ℝ) :=
      fun i ↦ mem_kadetsE_iff.1 (by simpa [e] using hg_mem (e.symm i))
    choose s hs hsub hg_ind using hs_ex
    have hg_sum : ∑ i : Fin (2 ^ k), g (e.symm i) =
        indicatorConstLp 1 (MeasurableSet.iUnion hs)
          (measure_ne_top l1UnitMeasure _) (1 : ℝ) :=
      (Finset.sum_congr rfl fun i _ ↦ hg_ind i).trans
        (sum_indicatorConstLp_dyadic_eq_iUnion k s hs hsub)
    rw [hg_sum, mem_kadetsE_iff]
    refine ⟨⋃ i, s i, MeasurableSet.iUnion hs, Set.iUnion_subset fun i ↦ ?_, rfl⟩
    refine (hsub i).trans (Set.Icc_subset_Icc (by positivity) ?_)
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_le_of_lt i.isLt
  · intro hx
    obtain ⟨S, hS, hS_sub, rfl⟩ := mem_kadetsE_iff.1 hx
    let s : Fin (2 ^ k) → Set ℝ := fun i ↦
      S ∩ Set.Icc ((i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) (((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ))
    have hs : ∀ i, MeasurableSet (s i) := fun i ↦ hS.inter measurableSet_Icc
    have hsub : ∀ i, s i ⊆ Set.Icc ((i.1 : ℝ) / ((2 ^ k : ℕ) : ℝ))
        (((i.1 + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ)) := fun i ↦ Set.inter_subset_right
    have hUnion : (⋃ i, s i) = S := by
      ext t
      refine ⟨fun ht ↦ (Set.mem_iUnion.1 ht).choose_spec.1, fun ht ↦ ?_⟩
      obtain ⟨i, hi⟩ := mem_dyadic_Icc_of_mem_Icc_zero_one k (hS_sub ht)
      exact Set.mem_iUnion.2 ⟨i, ht, hi⟩
    let g : Fin (2 ^ k) → L1Unit := fun i ↦
      indicatorConstLp 1 (hs i) (measure_ne_top l1UnitMeasure _) (1 : ℝ)
    refine ⟨fun i ↦ ((2 ^ k : ℕ) : ℝ) • g (e i), fun i ↦ ?_, ?_⟩
    · rw [hbranch i]
      exact Set.smul_mem_smul_set
        (mem_kadetsE_iff.2 ⟨s (e i), hs _, by simpa [e] using hsub (e i), rfl⟩)
    · have hsum_y : ∑ i : Fin (kadetsPartition k).size,
          ((kadetsPartition k).pts i.succ - (kadetsPartition k).pts i.castSucc) •
            (((2 ^ k : ℕ) : ℝ) • g (e i)) = ∑ i : Fin (2 ^ k), g i := by
        rw [← e.sum_comp g]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [kadetsPartition_sub k i, smul_smul, one_div_mul_cancel (by positivity), one_smul]
      rw [hsum_y, sum_indicatorConstLp_dyadic_eq_iUnion k s hs hsub]
      refine (indicatorConstLp_inj hS (measure_ne_top l1UnitMeasure S)
        (MeasurableSet.iUnion hs) (measure_ne_top l1UnitMeasure _) one_ne_zero).2 ?_
      rw [hUnion]

/-- The non-convex closed bounded set `kadetsE 0 1` belongs to `multiLimitSet kadetsDyadicF`. -/
theorem kadetsE_mem_multiLimitSet_kadetsDyadicF :
    kadetsE 0 1 ∈ multiLimitSet kadetsDyadicF := by
  rw [mem_multiLimitSet_iff]
  refine ⟨kadetsE_isClosed 0 1, kadetsE_nonempty 0 1, kadetsE_isBounded 0 1,
    fun k ↦ kadetsPartition (k + 1), ?_, ?_⟩
  · exact tendsto_kadetsPartition_mesh.comp (tendsto_add_atTop_nat 1)
  · have hconst : (fun k ↦ Metric.hausdorffEDist
        (multiSum kadetsDyadicF (kadetsPartition (k + 1))) (kadetsE 0 1)) =
        fun _ ↦ 0 := funext fun k ↦ by
      rw [multiSum_kadetsDyadicF_eq (k + 1) (Nat.succ_pos k), Metric.hausdorffEDist_self]
    rw [hconst]
    exact tendsto_const_nhds

/-- `multiLimitSet kadetsDyadicF` contains a non-convex set (`kadetsE 0 1`). -/
theorem exists_not_convex_mem_multiLimitSet_kadetsDyadicF :
    ∃ A ∈ multiLimitSet kadetsDyadicF, ¬ Convex ℝ A :=
  ⟨kadetsE 0 1, kadetsE_mem_multiLimitSet_kadetsDyadicF, not_convex_kadetsE_zero_one⟩

/-- For the dyadic multifunction `kadetsDyadicF`, `I(F)` is not contained in `I(conv F)`. -/
theorem not_subset_conv_kadetsDyadicF :
    ¬ (multiLimitSet kadetsDyadicF ⊆ multiLimitSet (convMultifunction kadetsDyadicF)) := by
  intro hsub
  have hmem : kadetsE 0 1 ∈ multiLimitSet (convMultifunction kadetsDyadicF) :=
    hsub kadetsE_mem_multiLimitSet_kadetsDyadicF
  obtain ⟨hAcl, -, -, P, -, hED⟩ := mem_multiLimitSet_iff.1 hmem
  have hconv : Convex ℝ (kadetsE 0 1) :=
    convex_of_tendsto_hausdorffEDist
      (fun k ↦ multiSum_convex (isConvexValued_convMultifunction kadetsDyadicF) (P k)) hAcl hED
  exact not_convex_kadetsE_zero_one hconv

/-- For the dyadic multifunction `kadetsDyadicF`, `I(F) ≠ I(conv F)`. -/
theorem multiLimitSet_ne_conv_kadetsDyadicF :
    multiLimitSet kadetsDyadicF ≠ multiLimitSet (convMultifunction kadetsDyadicF) :=
  fun h ↦ not_subset_conv_kadetsDyadicF h.subset

end DyadicRepair

end Papers.arxiv_2308_03178

end
