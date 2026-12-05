module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo,
   Seok-Bae Yun, "Mathematical modeling of trend cycle: Fad, Fashion and Classic",
   arXiv:2304.10225 (v1), https://arxiv.org/abs/2304.10225. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2304_10225.Rates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Extinction Horizon, Peak Transition Time, and Piecewise Rejection Rate

This module formalizes the finite-time extinction horizon $T_*$, the active pre-extinction time
interval $[0, T_*)$, the peak transition time $t_* = \inf \{t \in (0, T_*) \mid I'(t) = 0\}$, and
the piecewise trend-rejection rate $\beta(t)$ from Section 2 of Hyeong-Ohk Bae, Seung Yeon Cho,
Jane Yoo, and Seok-Bae Yun, *"Mathematical modeling of trend cycle: Fad, Fashion and Classic"*
(`arXiv:2304.10225v1`).

## Main declarations

- `Papers.arxiv_2304_10225.extinctionSet`, `Papers.arxiv_2304_10225.extinctionTimeEReal`,
  `Papers.arxiv_2304_10225.extinctionTime`: positive zero set and extended/real extinction time
  $T_*$.
- `Papers.arxiv_2304_10225.horizonSet`: active pre-extinction interval $\{t \ge 0 \mid t < T_*\}$.
- `Papers.arxiv_2304_10225.transitionSetOn`, `Papers.arxiv_2304_10225.transitionSet`,
  `Papers.arxiv_2304_10225.transitionTimeEReal`, `Papers.arxiv_2304_10225.transitionTime`:
  positive critical-time set and peak transition time $t_*$.
- `Papers.arxiv_2304_10225.rejectionRate`: piecewise trend-rejection rate $\beta(t)$ switching
  continuously at $t = t_*$ from `preRejectionRate` to $C_* x(t)^p$.

## Source correspondence

- Source file: `fashion_modelling_mono_-_20230201.tex`
  (`arXiv:2304.10225v1`), Section 2:
  - Definition of $t_*$ and $\beta(t)$ (Eq. (2.4)): `transitionSetOn`,
    `transitionTimeEReal`, `rejectionRate`, `continuousAt_rejectionRate_coe`.
  - Finite-time extinction horizon $T_*$: `extinctionSet`, `extinctionTimeEReal`, `horizonSet`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2304_10225

private lemma nonneg_sInf_image_toEReal {s : Set ℝ} (h0 : ∀ t ∈ s, 0 ≤ t) :
    (0 : EReal) ≤ sInf (Real.toEReal '' s) := by
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact EReal.coe_nonneg.mpr (h0 t ht)

private lemma sInf_image_toEReal_eq_top_iff {s : Set ℝ} :
    sInf (Real.toEReal '' s) = ⊤ ↔ s = ∅ := by
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
    have hle : sInf (Real.toEReal '' s) ≤ (t : EReal) := sInf_le ⟨t, ht, rfl⟩
    rw [h] at hle
    exact (EReal.coe_lt_top t).not_ge hle
  · rintro rfl
    simp

private lemma coe_sInf_eq_sInf_image_toEReal {s : Set ℝ} (hs : s.Nonempty) (hb : BddBelow s) :
    ((sInf s : ℝ) : EReal) = sInf (Real.toEReal '' s) := by
  have hle : ((sInf s : ℝ) : EReal) ≤ sInf (Real.toEReal '' s) := by
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hb ht)
  refine le_antisymm hle ?_
  obtain ⟨t₀, ht₀⟩ := hs
  have hz_top : sInf (Real.toEReal '' s) ≠ ⊤ :=
    ((sInf_le (Set.mem_image_of_mem Real.toEReal ht₀)).trans_lt (EReal.coe_lt_top t₀)).ne
  have hz_bot : sInf (Real.toEReal '' s) ≠ ⊥ :=
    ((EReal.bot_lt_coe (sInf s)).trans_le hle).ne'
  cases hz_eq : sInf (Real.toEReal '' s) with
  | bot => exact absurd hz_eq hz_bot
  | top => exact absurd hz_eq hz_top
  | coe z =>
    exact EReal.coe_le_coe_iff.mpr
      (le_csInf ⟨t₀, ht₀⟩ fun t ht ↦
        EReal.coe_le_coe_iff.mp (hz_eq ▸ sInf_le (Set.mem_image_of_mem _ ht)))

/-- Set of strictly positive times at which $I$ vanishes: $\{t \in \mathbb{R} \mid 0 < t \land
I(t) = 0\}$. -/
def extinctionSet (I : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ I t = 0}

theorem extinctionSet_def (I : ℝ → ℝ) :
    extinctionSet I = {t : ℝ | 0 < t ∧ I t = 0} := rfl

@[simp, grind =] theorem mem_extinctionSet_iff {I : ℝ → ℝ} {t : ℝ} :
    t ∈ extinctionSet I ↔ 0 < t ∧ I t = 0 := Iff.rfl

/-- `extinctionSet I` is bounded below by $0$. -/
theorem bddBelow_extinctionSet (I : ℝ → ℝ) : BddBelow (extinctionSet I) :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- Extended-real extinction time $T_* \in [0, \infty]$ of a trajectory $I$, equal to $\top$ when
$I(t) \ne 0$ for all $t > 0$. -/
def extinctionTimeEReal (I : ℝ → ℝ) : EReal :=
  sInf (Real.toEReal '' extinctionSet I)

theorem extinctionTimeEReal_def (I : ℝ → ℝ) :
    extinctionTimeEReal I = sInf (Real.toEReal '' extinctionSet I) := rfl

/-- Real-valued extinction time $\inf \{t > 0 \mid I(t) = 0\}$ when finite. -/
def extinctionTime (I : ℝ → ℝ) : ℝ :=
  sInf (extinctionSet I)

theorem extinctionTime_def (I : ℝ → ℝ) :
    extinctionTime I = sInf (extinctionSet I) := rfl

/-- `extinctionTimeEReal I` is nonnegative. -/
theorem nonneg_extinctionTimeEReal (I : ℝ → ℝ) : 0 ≤ extinctionTimeEReal I :=
  nonneg_sInf_image_toEReal fun _ ht ↦ ht.1.le

/-- `extinctionTimeEReal I` is never $\bot$. -/
theorem extinctionTimeEReal_ne_bot (I : ℝ → ℝ) : extinctionTimeEReal I ≠ ⊥ :=
  ((EReal.bot_lt_coe 0).trans_le (nonneg_extinctionTimeEReal I)).ne'

/-- `extinctionTimeEReal I = ⊤` if and only if $I(t) \ne 0$ for every $t > 0$. -/
theorem extinctionTimeEReal_eq_top_iff {I : ℝ → ℝ} :
    extinctionTimeEReal I = ⊤ ↔ ∀ t > 0, I t ≠ 0 := by
  rw [extinctionTimeEReal_def, sInf_image_toEReal_eq_top_iff, Set.eq_empty_iff_forall_notMem]
  simp only [mem_extinctionSet_iff, not_and]

/-- For every $0 < t$ strictly before `extinctionTimeEReal I`, $I(t) \ne 0$. -/
theorem ne_zero_of_lt_extinctionTimeEReal {I : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hlt : (t : EReal) < extinctionTimeEReal I) :
    I t ≠ 0 := by
  intro h0
  exact hlt.not_ge (sInf_le ⟨t, ⟨ht, h0⟩, rfl⟩)

/-- Right-continuity at $0$ with $I(0) \ne 0$ implies `0 < extinctionTimeEReal I`. -/
theorem pos_extinctionTimeEReal_of_continuousWithinAt {I : ℝ → ℝ}
    (hcont : ContinuousWithinAt I (Set.Ici 0) 0) (h0 : I 0 ≠ 0) :
    0 < extinctionTimeEReal I := by
  have hmem : {t : ℝ | I t ≠ 0} ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
    hcont.tendsto.eventually (isOpen_ne.mem_nhds h0)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  have hle : (δ : EReal) ≤ extinctionTimeEReal I := by
    refine le_sInf ?_
    rintro _ ⟨t, ⟨ht0, hIt⟩, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    by_contra hlt
    push Not at hlt
    have hball : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ici 0 := by
      refine ⟨?_, ht0.le⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact hlt
    exact hsub hball hIt
  exact (EReal.coe_pos.mpr hδ).trans_le hle

/-- Coercion of `extinctionTime I` agrees with `extinctionTimeEReal I` whenever `extinctionSet I`
is nonempty. -/
theorem coe_extinctionTime_of_nonempty {I : ℝ → ℝ} (hne : (extinctionSet I).Nonempty) :
    (extinctionTime I : EReal) = extinctionTimeEReal I ∧ 0 ≤ extinctionTime I := by
  have hcoe : (extinctionTime I : EReal) = extinctionTimeEReal I :=
    coe_sInf_eq_sInf_image_toEReal hne (bddBelow_extinctionSet I)
  refine ⟨hcoe, EReal.coe_nonneg.mp ?_⟩
  rw [hcoe]
  exact nonneg_extinctionTimeEReal I

/-- Coercion of `extinctionTime I` agrees with `extinctionTimeEReal I` whenever
`extinctionTimeEReal I < ⊤`. -/
theorem coe_extinctionTime_of_lt_top {I : ℝ → ℝ} (h : extinctionTimeEReal I < ⊤) :
    (extinctionTime I : EReal) = extinctionTimeEReal I := by
  have hne_empty : extinctionSet I ≠ ∅ := by
    intro hemp
    exact h.ne (sInf_image_toEReal_eq_top_iff.mpr hemp)
  exact (coe_extinctionTime_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne_empty)).1

/-- Characterization of finite extinction time when $T > 0$ is the first positive zero of $I$. -/
theorem extinctionTimeEReal_eq_coe_of_isLeast {I : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hIT : I T = 0) (hpos : ∀ t ∈ Set.Ioo 0 T, I t ≠ 0) :
    extinctionTimeEReal I = (T : EReal) ∧ extinctionTime I = T := by
  have hmem : T ∈ extinctionSet I := ⟨hT, hIT⟩
  have hlb : ∀ t ∈ extinctionSet I, T ≤ t := by
    intro t ⟨ht0, hIt⟩
    by_contra hlt
    push Not at hlt
    exact hpos t ⟨ht0, hlt⟩ hIt
  have heq : extinctionTime I = T :=
    le_antisymm (csInf_le (bddBelow_extinctionSet I) hmem) (le_csInf ⟨T, hmem⟩ hlb)
  have hcoe := (coe_extinctionTime_of_nonempty ⟨T, hmem⟩).1
  rw [heq] at hcoe
  exact ⟨hcoe.symm, heq⟩

/-- Active pre-extinction time interval $\{t \in \mathbb{R} \mid 0 \le t \land t < T_*\}$, equal to
$[0, \infty)$ when $T_* = \top$ and $[0, T)$ when $T_* = T \in \mathbb{R}$. -/
def horizonSet (TStar : EReal) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ (t : EReal) < TStar}

theorem horizonSet_def (TStar : EReal) :
    horizonSet TStar = {t : ℝ | 0 ≤ t ∧ (t : EReal) < TStar} := rfl

@[simp, grind =] theorem mem_horizonSet_iff {TStar : EReal} {t : ℝ} :
    t ∈ horizonSet TStar ↔ 0 ≤ t ∧ (t : EReal) < TStar := Iff.rfl

/-- For infinite extinction horizon $T_* = \top$, `horizonSet ⊤ = Set.Ici 0`. -/
@[simp] theorem horizonSet_top : horizonSet ⊤ = Set.Ici 0 := by
  ext t
  simp [EReal.coe_lt_top]

/-- For finite horizon $T \in \mathbb{R}$, `horizonSet (T : EReal) = Set.Ico 0 T`. -/
@[simp] theorem horizonSet_coe (T : ℝ) : horizonSet (T : EReal) = Set.Ico 0 T := by
  ext t
  simp

/-- At $\bot$, `horizonSet ⊥` is empty. -/
@[simp] theorem horizonSet_bot : horizonSet ⊥ = ∅ := by
  ext t
  simp

/-- `horizonSet TStar` is convex for every $T_* \in \overline{\mathbb{R}}$. -/
theorem convex_horizonSet (TStar : EReal) : Convex ℝ (horizonSet TStar) := by
  induction TStar with
  | bot => simp [convex_empty]
  | coe T => simp [convex_Ico]
  | top => simp [convex_Ici]

/-- `UniqueDiffOn ℝ (horizonSet TStar)` holds for every $T_* \in \overline{\mathbb{R}}$. -/
theorem uniqueDiffOn_horizonSet (TStar : EReal) : UniqueDiffOn ℝ (horizonSet TStar) := by
  induction TStar with
  | bot =>
    rw [horizonSet_bot]
    exact uniqueDiffOn_empty
  | coe T =>
    rw [horizonSet_coe]
    exact uniqueDiffOn_Ico 0 T
  | top =>
    rw [horizonSet_top]
    exact uniqueDiffOn_Ici 0

/-- $0 \in \mathrm{horizonSet}(T_*)$ if and only if $0 < T_*$. -/
theorem zero_mem_horizonSet_iff {TStar : EReal} :
    0 ∈ horizonSet TStar ↔ 0 < TStar := by
  simp

/-- Right-neighborhood filter at $0$ within `horizonSet TStar` agrees with `𝓝[Set.Ici 0] 0`
whenever $0 < T_*$. -/
theorem nhdsWithin_horizonSet_zero {TStar : EReal} (h : 0 < TStar) :
    𝓝[horizonSet TStar] 0 = 𝓝[Set.Ici 0] 0 := by
  induction TStar with
  | bot => exact (not_lt_bot h).elim
  | coe T =>
    rw [horizonSet_coe]
    exact nhdsWithin_Ico_eq_nhdsGE (EReal.coe_pos.mp h)
  | top => rw [horizonSet_top]

/-- Every interior point $0 < t < T_*$ has `horizonSet TStar` as a full neighborhood in
$\mathbb{R}$. -/
theorem horizonSet_mem_nhds {TStar : EReal} {t : ℝ} (ht : 0 < t) (hT : (t : EReal) < TStar) :
    horizonSet TStar ∈ 𝓝 t := by
  induction TStar with
  | bot => exact (not_lt_bot hT).elim
  | coe T =>
    rw [horizonSet_coe]
    exact mem_nhds_iff.mpr
      ⟨Set.Ioo 0 T, Set.Ioo_subset_Ico_self, isOpen_Ioo, ht, EReal.coe_lt_coe_iff.mp hT⟩
  | top =>
    rw [horizonSet_top]
    exact Ici_mem_nhds ht

/-- Set of candidate transition times before $T_*$:
$\{t \in \mathbb{R} \mid 0 < t \land t < T_* \land I'(t) = 0\}$. -/
def transitionSetOn (I : ℝ → ℝ) (TStar : EReal) : Set ℝ :=
  {t : ℝ | 0 < t ∧ (t : EReal) < TStar ∧ deriv I t = 0}

theorem transitionSetOn_def (I : ℝ → ℝ) (TStar : EReal) :
    transitionSetOn I TStar = {t : ℝ | 0 < t ∧ (t : EReal) < TStar ∧ deriv I t = 0} := rfl

@[simp, grind =] theorem mem_transitionSetOn_iff {I : ℝ → ℝ} {TStar : EReal} {t : ℝ} :
    t ∈ transitionSetOn I TStar ↔ 0 < t ∧ (t : EReal) < TStar ∧ deriv I t = 0 := Iff.rfl

/-- `transitionSetOn I TStar` is bounded below by $0$. -/
theorem bddBelow_transitionSetOn (I : ℝ → ℝ) (TStar : EReal) :
    BddBelow (transitionSetOn I TStar) :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- Unbounded-horizon set of positive critical times $\{t \in \mathbb{R} \mid 0 < t \land
I'(t) = 0\}$. -/
def transitionSet (I : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ deriv I t = 0}

theorem transitionSet_def (I : ℝ → ℝ) :
    transitionSet I = {t : ℝ | 0 < t ∧ deriv I t = 0} := rfl

@[simp, grind =] theorem mem_transitionSet_iff {I : ℝ → ℝ} {t : ℝ} :
    t ∈ transitionSet I ↔ 0 < t ∧ deriv I t = 0 := Iff.rfl

/-- On an infinite horizon $T_* = \top$, `transitionSetOn I ⊤` coincides with `transitionSet I`. -/
@[simp] theorem transitionSetOn_top (I : ℝ → ℝ) :
    transitionSetOn I ⊤ = transitionSet I := by
  ext t
  simp [EReal.coe_lt_top]

/-- Extended-real peak transition time $t_* \in [0, \infty]$ on the active horizon $[0, T_*)$,
equal to $\top$ when $I'(t) \ne 0$ for all $0 < t < T_*$. -/
def transitionTimeEReal (I : ℝ → ℝ) (TStar : EReal) : EReal :=
  sInf (Real.toEReal '' transitionSetOn I TStar)

theorem transitionTimeEReal_def (I : ℝ → ℝ) (TStar : EReal) :
    transitionTimeEReal I TStar = sInf (Real.toEReal '' transitionSetOn I TStar) := rfl

/-- Real-valued peak transition time $\inf \{t \in (0, T_*) \mid I'(t) = 0\}$ when finite. -/
def transitionTime (I : ℝ → ℝ) (TStar : EReal) : ℝ :=
  sInf (transitionSetOn I TStar)

theorem transitionTime_def (I : ℝ → ℝ) (TStar : EReal) :
    transitionTime I TStar = sInf (transitionSetOn I TStar) := rfl

/-- `transitionTimeEReal I TStar` is nonnegative. -/
theorem nonneg_transitionTimeEReal (I : ℝ → ℝ) (TStar : EReal) :
    0 ≤ transitionTimeEReal I TStar :=
  nonneg_sInf_image_toEReal fun _ ht ↦ ht.1.le

/-- `transitionTimeEReal I TStar` is never $\bot$. -/
theorem transitionTimeEReal_ne_bot (I : ℝ → ℝ) (TStar : EReal) :
    transitionTimeEReal I TStar ≠ ⊥ :=
  ((EReal.bot_lt_coe 0).trans_le (nonneg_transitionTimeEReal I TStar)).ne'

/-- When `transitionSetOn I TStar` is nonempty, `transitionTimeEReal I TStar < TStar`. -/
theorem transitionTimeEReal_lt_horizon_of_nonempty {I : ℝ → ℝ} {TStar : EReal}
    (hne : (transitionSetOn I TStar).Nonempty) :
    transitionTimeEReal I TStar < TStar := by
  obtain ⟨t, ht⟩ := hne
  exact (sInf_le (Set.mem_image_of_mem Real.toEReal ht)).trans_lt ht.2.1

/-- When `transitionSetOn I TStar` is nonempty, `transitionTimeEReal I TStar ≤ TStar`. -/
theorem transitionTimeEReal_le_horizon {I : ℝ → ℝ} {TStar : EReal}
    (hne : (transitionSetOn I TStar).Nonempty) :
    transitionTimeEReal I TStar ≤ TStar :=
  (transitionTimeEReal_lt_horizon_of_nonempty hne).le

/-- `transitionTimeEReal I TStar = ⊤` if and only if `transitionSetOn I TStar = ∅`. -/
theorem transitionTimeEReal_eq_top_iff {I : ℝ → ℝ} {TStar : EReal} :
    transitionTimeEReal I TStar = ⊤ ↔ transitionSetOn I TStar = ∅ :=
  sInf_image_toEReal_eq_top_iff

/-- Coercion of `transitionTime I TStar` agrees with `transitionTimeEReal I TStar` whenever
`transitionSetOn I TStar` is nonempty. -/
theorem coe_transitionTime_of_nonempty {I : ℝ → ℝ} {TStar : EReal}
    (hne : (transitionSetOn I TStar).Nonempty) :
    (transitionTime I TStar : EReal) = transitionTimeEReal I TStar ∧
      0 ≤ transitionTime I TStar := by
  have hcoe : (transitionTime I TStar : EReal) = transitionTimeEReal I TStar :=
    coe_sInf_eq_sInf_image_toEReal hne (bddBelow_transitionSetOn I TStar)
  refine ⟨hcoe, EReal.coe_nonneg.mp ?_⟩
  rw [hcoe]
  exact nonneg_transitionTimeEReal I TStar

/-- Coercion of `transitionTime I TStar` agrees with `transitionTimeEReal I TStar` whenever
`transitionTimeEReal I TStar < ⊤`. -/
theorem coe_transitionTime_of_lt_top {I : ℝ → ℝ} {TStar : EReal}
    (h : transitionTimeEReal I TStar < ⊤) :
    (transitionTime I TStar : EReal) = transitionTimeEReal I TStar := by
  have hne_empty : transitionSetOn I TStar ≠ ∅ := by
    intro hemp
    exact h.ne (transitionTimeEReal_eq_top_iff.mpr hemp)
  exact (coe_transitionTime_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne_empty)).1

/-- Before the transition time $t_*$, the derivative $I'(t)$ cannot vanish on $(0, T_*)$. -/
theorem deriv_ne_zero_of_lt_transitionTimeEReal {I : ℝ → ℝ} {TStar : EReal} {t : ℝ}
    (ht0 : 0 < t) (htT : (t : EReal) < TStar) (hlt : (t : EReal) < transitionTimeEReal I TStar) :
    deriv I t ≠ 0 := by
  intro hd
  exact hlt.not_ge (sInf_le ⟨t, ⟨ht0, htT, hd⟩, rfl⟩)

/-- If `transitionTimeEReal I TStar = (ts : EReal)` and `deriv I` is continuous at `ts`, then
`deriv I ts = 0`. -/
theorem deriv_eq_zero_at_transitionTime {I : ℝ → ℝ} {TStar : EReal} {ts : ℝ}
    (heq : transitionTimeEReal I TStar = (ts : EReal))
    (hcont : ContinuousAt (deriv I) ts) :
    deriv I ts = 0 := by
  have hlt_top : transitionTimeEReal I TStar < ⊤ := by
    rw [heq]
    exact EReal.coe_lt_top ts
  have hne : (transitionSetOn I TStar).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hlt_top.ne (transitionTimeEReal_eq_top_iff.mpr hemp)
  have hts_eq : transitionTime I TStar = ts := by
    apply EReal.coe_injective
    rw [(coe_transitionTime_of_nonempty hne).1, heq]
  have hclos : ts ∈ closure (transitionSetOn I TStar) := by
    rw [← hts_eq]
    exact csInf_mem_closure hne (bddBelow_transitionSetOn I TStar)
  by_contra hne0
  have hopen : {t : ℝ | deriv I t ≠ 0} ∈ 𝓝 ts :=
    hcont.tendsto.eventually (isOpen_ne.mem_nhds hne0)
  obtain ⟨t, ht_ne, ht_mem⟩ := mem_closure_iff_nhds.mp hclos _ hopen
  exact ht_ne ht_mem.2.2

/-- Membership of finite positive transition time `ts` in `transitionSetOn I TStar` when `deriv I`
is continuous at `ts`. -/
theorem mem_transitionSetOn_of_transitionTimeEReal_eq_coe {I : ℝ → ℝ} {TStar : EReal} {ts : ℝ}
    (hts0 : 0 < ts) (htsT : (ts : EReal) < TStar)
    (heq : transitionTimeEReal I TStar = (ts : EReal))
    (hcont : ContinuousAt (deriv I) ts) :
    ts ∈ transitionSetOn I TStar :=
  ⟨hts0, htsT, deriv_eq_zero_at_transitionTime heq hcont⟩

/-- Characterization of finite transition time when `ts` is the first zero of `deriv I` in
$(0, T_*)$. -/
theorem transitionTimeEReal_eq_coe_of_isLeast {I : ℝ → ℝ} {TStar : EReal} {ts : ℝ}
    (hts0 : 0 < ts) (htsT : (ts : EReal) < TStar) (hd : deriv I ts = 0)
    (hpos : ∀ t ∈ Set.Ioo 0 ts, deriv I t ≠ 0) :
    transitionTimeEReal I TStar = (ts : EReal) ∧ transitionTime I TStar = ts := by
  have hmem : ts ∈ transitionSetOn I TStar := ⟨hts0, htsT, hd⟩
  have hlb : ∀ t ∈ transitionSetOn I TStar, ts ≤ t := by
    intro t ⟨ht0, _, hdt⟩
    by_contra hlt
    push Not at hlt
    exact hpos t ⟨ht0, hlt⟩ hdt
  have heq : transitionTime I TStar = ts :=
    le_antisymm (csInf_le (bddBelow_transitionSetOn I TStar) hmem) (le_csInf ⟨ts, hmem⟩ hlb)
  have hcoe := (coe_transitionTime_of_nonempty ⟨ts, hmem⟩).1
  rw [heq] at hcoe
  exact ⟨hcoe.symm, heq⟩

/-- Piecewise trend-rejection rate $\beta(t)$ along a normalized adopter trajectory $x(t)$,
equal to `preRejectionRate m₃ m₄ ℓβ (x t)` for $t \le t_*$ and switching continuously to the
power-law tail $C_* x(t)^p$ for $t > t_*$. -/
def rejectionRate (m₃ m₄ ℓβ p : ℝ) (x : ℝ → ℝ) (tStar : EReal) (t : ℝ) : ℝ :=
  if (t : EReal) ≤ tStar then
    preRejectionRate m₃ m₄ ℓβ (x t)
  else
    transitionConst m₃ m₄ ℓβ p (x tStar.toReal) * (x t) ^ p

theorem rejectionRate_def (m₃ m₄ ℓβ p : ℝ) (x : ℝ → ℝ) (tStar : EReal) :
    rejectionRate m₃ m₄ ℓβ p x tStar = fun t : ℝ ↦
      if (t : EReal) ≤ tStar then
        preRejectionRate m₃ m₄ ℓβ (x t)
      else
        transitionConst m₃ m₄ ℓβ p (x tStar.toReal) * (x t) ^ p := rfl

@[grind =] theorem rejectionRate_apply (m₃ m₄ ℓβ p : ℝ) (x : ℝ → ℝ) (tStar : EReal) (t : ℝ) :
    rejectionRate m₃ m₄ ℓβ p x tStar t =
      if (t : EReal) ≤ tStar then
        preRejectionRate m₃ m₄ ℓβ (x t)
      else
        transitionConst m₃ m₄ ℓβ p (x tStar.toReal) * (x t) ^ p := rfl

/-- On the pre-transition regime $(t : \mathrm{EReal}) \le t_*$, `rejectionRate` reduces to
`preRejectionRate`. -/
theorem rejectionRate_of_le {m₃ m₄ ℓβ p : ℝ} {x : ℝ → ℝ} {tStar : EReal} {t : ℝ}
    (ht : (t : EReal) ≤ tStar) :
    rejectionRate m₃ m₄ ℓβ p x tStar t = preRejectionRate m₃ m₄ ℓβ (x t) := by
  rw [rejectionRate_apply]
  split_ifs
  rfl

/-- Strictly after the transition time $t_* < (t : \mathrm{EReal})$, `rejectionRate` follows the
power-law branch $C_* x(t)^p$. -/
theorem rejectionRate_of_gt {m₃ m₄ ℓβ p : ℝ} {x : ℝ → ℝ} {tStar : EReal} {t : ℝ}
    (ht : tStar < (t : EReal)) :
    rejectionRate m₃ m₄ ℓβ p x tStar t =
      transitionConst m₃ m₄ ℓβ p (x tStar.toReal) * (x t) ^ p := by
  rw [rejectionRate_apply]
  split_ifs
  · exact absurd ‹_› ht.not_ge
  · rfl

/-- When $t_* = \top$ (no peak transition occurs), `rejectionRate` equals `preRejectionRate` at
every time $t$. -/
@[simp, grind =] theorem rejectionRate_top (m₃ m₄ ℓβ p : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    rejectionRate m₃ m₄ ℓβ p x ⊤ t = preRejectionRate m₃ m₄ ℓβ (x t) :=
  rejectionRate_of_le le_top

/-- For finite transition time $t_* = \mathrm{ts}$ and $t \le \mathrm{ts}$, `rejectionRate`
equals `preRejectionRate`. -/
theorem rejectionRate_of_le_coe {m₃ m₄ ℓβ p : ℝ} {x : ℝ → ℝ} {ts t : ℝ} (ht : t ≤ ts) :
    rejectionRate m₃ m₄ ℓβ p x (ts : EReal) t = preRejectionRate m₃ m₄ ℓβ (x t) :=
  rejectionRate_of_le (EReal.coe_le_coe_iff.mpr ht)

/-- For finite transition time $t_* = \mathrm{ts}$ and $\mathrm{ts} < t$, `rejectionRate` equals
`transitionConst m₃ m₄ ℓβ p (x ts) * (x t) ^ p`. -/
theorem rejectionRate_of_gt_coe {m₃ m₄ ℓβ p : ℝ} {x : ℝ → ℝ} {ts t : ℝ} (ht : ts < t) :
    rejectionRate m₃ m₄ ℓβ p x (ts : EReal) t =
      transitionConst m₃ m₄ ℓβ p (x ts) * (x t) ^ p := by
  rw [rejectionRate_of_gt (EReal.coe_lt_coe_iff.mpr ht), EReal.toReal_coe]

/-- At $t = \mathrm{ts}$, `rejectionRate` evaluates to `preRejectionRate m₃ m₄ ℓβ (x ts)`. -/
@[simp, grind =] theorem rejectionRate_coe_self (m₃ m₄ ℓβ p : ℝ) (x : ℝ → ℝ) (ts : ℝ) :
    rejectionRate m₃ m₄ ℓβ p x (ts : EReal) ts = preRejectionRate m₃ m₄ ℓβ (x ts) :=
  rejectionRate_of_le le_rfl

/-- Post-transition rejection flux identity $\beta(t) x(t) = C_* x(t)^{p + 1}$ for
$\mathrm{ts} < t$ and $0 < x(t)$. -/
theorem rejectionRate_mul_of_gt_coe {m₃ m₄ ℓβ p : ℝ} {x : ℝ → ℝ} {ts t : ℝ}
    (ht : ts < t) (hx : 0 < x t) :
    rejectionRate m₃ m₄ ℓβ p x (ts : EReal) t * x t =
      transitionConst m₃ m₄ ℓβ p (x ts) * (x t) ^ (p + 1) := by
  rw [rejectionRate_of_gt_coe ht, mul_assoc, Real.rpow_add hx p 1, Real.rpow_one]

/-- Continuity of `rejectionRate` across a finite transition time $t_* = \mathrm{ts}$ whenever $x$
is continuous at $\mathrm{ts}$ and $0 < x(\mathrm{ts})$. -/
theorem continuousAt_rejectionRate_coe {m₃ m₄ ℓβ p : ℝ} {x : ℝ → ℝ} {ts : ℝ}
    (hx : ContinuousAt x ts) (hx_pos : 0 < x ts) :
    ContinuousAt (rejectionRate m₃ m₄ ℓβ p x (ts : EReal)) ts := by
  refine continuousAt_iff_continuous_left_right.mpr ⟨?_, ?_⟩
  · have hleft : ContinuousAt (fun t ↦ preRejectionRate m₃ m₄ ℓβ (x t)) ts :=
      (continuous_preRejectionRate m₃ m₄ ℓβ).continuousAt.comp hx
    exact hleft.continuousWithinAt.congr
      (fun t ht ↦ rejectionRate_of_le_coe ht) (rejectionRate_coe_self m₃ m₄ ℓβ p x ts)
  · have hrpow : ContinuousAt (fun t ↦ (x t) ^ p) ts :=
      (Real.continuousAt_rpow_const (x ts) p (Or.inl hx_pos.ne')).comp hx
    have hright : ContinuousAt
        (fun t ↦ transitionConst m₃ m₄ ℓβ p (x ts) * (x t) ^ p) ts :=
      continuousAt_const.mul hrpow
    have hval : rejectionRate m₃ m₄ ℓβ p x (ts : EReal) ts =
        transitionConst m₃ m₄ ℓβ p (x ts) * (x ts) ^ p := by
      rw [rejectionRate_coe_self, transitionConst_mul_rpow hx_pos]
    refine hright.continuousWithinAt.congr (fun t ht ↦ ?_) hval
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hlt
    · exact hval
    · exact rejectionRate_of_gt_coe hlt

end Papers.arxiv_2304_10225
