module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.MrozikCylinder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Mrozik's Noncompact Approaching-Cylinder Counterexample

This module formalizes the noncompact piecewise-linear star counterexample from the Appendix of
Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*
(`arXiv:2311.11624`, `fSh_frac.tex:2238-2283`), building on
`Papers.arxiv_2311_11624.MrozikCylinder` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Piecewise-linear countable star `PlStar`**: $M = (\mathbb{N} \times [0, 1]) / (\mathbb{N}
   \times \{1\}) \subseteq \mathbb{R}^2$ (`PlStar`) is homeomorphic to the unit-ray star
   `banachStarSet` in $\mathbb{N} \to_b \mathbb{R}$ and hence is an absolute retract for
   metrizable spaces (`isAbsoluteRetractForMetrizable_plStar`), with closed additively
   deformation-negligible base $X = \mathbb{N} \times \{0\}$
   (`isAdditiveDeformationNegligible_plStarBase`).
2. **Oscillating approaching map $\varphi$**: on $N = \mathbb{R} \times [0, 1]$ with
   $Y = \mathbb{R} \times \{0\}$, $\varphi(k, s) = (k \sin(\pi / s), s)$
   (`mrozikCounterexamplePhi`) is continuous on $M \setminus X$ and $X$-$Y$-approaching
   (`isApproachingMap_mrozikCounterexamplePhi`).
3. **Failure of Mrozik's retraction in the noncompact case**: for **every** homotopy $H$ with
   $H_0 = \mathrm{id}_M$ and $H(M \times (0, 1]) \subseteq M \setminus X$, Mrozik's retraction
   on $D(\varphi, H) \setminus C(\varphi, H)$ admits a sequence converging to $(0, 0) \in Y$
   whose retraction values have no cluster point or convergent subsequence
   (`exists_seq_mrozikCounterexample_tendsto_no_clusterPt`,
   `mrozik_counterexample_not_approaching`).

## Main declarations

- `Papers.arxiv_2311_11624.PlStar`, `Papers.arxiv_2311_11624.plStarBase`,
  `Papers.arxiv_2311_11624.isAbsoluteRetractForMetrizable_plStar`,
  `Papers.arxiv_2311_11624.isAdditiveDeformationNegligible_plStarBase`,
  `Papers.arxiv_2311_11624.mrozikCounterexamplePhi`,
  `Papers.arxiv_2311_11624.isApproachingMap_mrozikCounterexamplePhi`,
  `Papers.arxiv_2311_11624.exists_seq_mrozikCounterexample_tendsto_no_clusterPt`,
  `Papers.arxiv_2311_11624.mrozik_counterexample_not_approaching`

## Source correspondence

- `fSh_frac.tex:2238-2283`: `PlStar`, `plStarBase`, `isAbsoluteRetractForMetrizable_plStar`,
  `isAdditiveDeformationNegligible_plStarBase`, `mrozikCounterexamplePhi`,
  `isApproachingMap_mrozikCounterexamplePhi`,
  `exists_seq_mrozikCounterexample_tendsto_no_clusterPt`, `mrozik_counterexample_not_approaching`
-/

public section

namespace Papers.arxiv_2311_11624

open Filter Set Topology TopologicalSpace
open scoped unitInterval BoundedContinuousFunction

/-! ### 1. The Piecewise-Linear Star $M \subseteq \mathbb{R}^2$ and Its Absolute Retract Property -/

/-- Point $((1 - s) k, s) \in \mathbb{R}^2$ on the $k$-th ray of the piecewise-linear star. -/
noncomputable def plStarRayPt (k : ℕ) (s : unitInterval) : ℝ × ℝ :=
  ((1 - (s : ℝ)) * (k : ℝ), (s : ℝ))

/-- First coordinate of `plStarRayPt`. -/
@[simp, grind =]
theorem plStarRayPt_fst (k : ℕ) (s : unitInterval) :
    (plStarRayPt k s).1 = (1 - (s : ℝ)) * (k : ℝ) := by rfl

/-- Second coordinate of `plStarRayPt`. -/
@[simp, grind =]
theorem plStarRayPt_snd (k : ℕ) (s : unitInterval) : (plStarRayPt k s).2 = (s : ℝ) := by rfl

/-- Subset of $\mathbb{R}^2$ realizing $(\mathbb{N} \times [0, 1]) / (\mathbb{N} \times \{1\})$. -/
def plStarSet : Set (ℝ × ℝ) := { p | ∃ (k : ℕ) (s : unitInterval), p = plStarRayPt k s }

/-- The piecewise-linear countable star $M \subseteq \mathbb{R}^2$. -/
abbrev PlStar : Type := ↥plStarSet

/-- Continuous parametrization of the $k$-th ray $[0, 1] \to M$. -/
noncomputable def plStarRay (k : ℕ) : C(unitInterval, PlStar) :=
  ⟨fun s ↦ ⟨plStarRayPt k s, k, s, rfl⟩,
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk
      continuous_subtype_val).subtype_mk _⟩

/-- Coercion of `plStarRay` to $\mathbb{R}^2$. -/
@[simp, grind =]
theorem coe_plStarRay (k : ℕ) (s : unitInterval) :
    (plStarRay k s : ℝ × ℝ) = plStarRayPt k s := by rfl

/-- The apex $(0, 1) \in M$ at which all rays meet at $s = 1$. -/
noncomputable def plStarApex : PlStar := plStarRay 0 1

/-- Coercion of `plStarApex` to $\mathbb{R}^2$. -/
@[simp, grind =]
theorem coe_plStarApex : (plStarApex : ℝ × ℝ) = (0, 1) := by
  ext <;> simp [plStarApex, plStarRayPt]

/-- Every ray reaches `plStarApex` at $s = 1$. -/
@[simp, grind =]
theorem plStarRay_one (k : ℕ) : plStarRay k 1 = plStarApex := by
  apply Subtype.ext; ext <;> simp [plStarRayPt]

/-- First coordinate of any point in `PlStar` is nonnegative. -/
theorem plStar_fst_nonneg (p : PlStar) : 0 ≤ p.1.1 := by
  rcases p.2 with ⟨k, s, hp⟩; rw [hp, plStarRayPt_fst]
  exact mul_nonneg (sub_nonneg.mpr s.2.2) (Nat.cast_nonneg k)

/-- Second coordinate of any point in `PlStar` lies in $[0, 1]$. -/
theorem plStar_snd_mem_Icc (p : PlStar) : p.1.2 ∈ Icc (0 : ℝ) 1 := by
  rcases p.2 with ⟨_, s, hp⟩; rw [hp, plStarRayPt_snd]; exact s.2

/-- Continuous height projection $M \to [0, 1]$ extracting the second coordinate $s$. -/
def plStarHeight : C(PlStar, unitInterval) :=
  ⟨fun p ↦ ⟨p.1.2, plStar_snd_mem_Icc p⟩,
    (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩

/-- Real coercion of `plStarHeight`. -/
@[simp, grind =]
theorem coe_plStarHeight (p : PlStar) : (plStarHeight p : ℝ) = p.1.2 := by rfl

/-- Height of `plStarRay k s` is $s$. -/
@[simp, grind =]
theorem plStarHeight_plStarRay (k : ℕ) (s : unitInterval) :
    plStarHeight (plStarRay k s) = s := by ext; rfl

/-- Characterization of `plStarApex` by height $1$. -/
theorem eq_plStarApex_iff (p : PlStar) : p = plStarApex ↔ p.1.2 = 1 := by
  refine ⟨fun h ↦ h ▸ rfl, fun hy ↦ ?_⟩
  rcases p with ⟨_, k, s, rfl⟩
  have hs : s = 1 := Subtype.ext hy; subst hs; exact plStarRay_one k

/-- The discrete base subset $X = \mathbb{N} \times \{0\} \subseteq M$. -/
def plStarBase : Set PlStar := { p | p.1.2 = 0 }

/-- Membership characterization for `plStarBase`. -/
@[simp, grind =]
theorem mem_plStarBase_iff {p : PlStar} : p ∈ plStarBase ↔ p.1.2 = 0 := by rfl

/-- Membership of `plStarRay k s` in `plStarBase`. -/
@[grind =]
theorem plStarRay_mem_plStarBase_iff (k : ℕ) (s : unitInterval) :
    plStarRay k s ∈ plStarBase ↔ s = 0 := by
  rw [mem_plStarBase_iff, Subtype.ext_iff]; rfl

/-- `plStarBase` is the range of the base vertices $k \mapsto (k, 0)$. -/
theorem plStarBase_eq_range : plStarBase = Set.range (fun k : ℕ ↦ plStarRay k 0) := by
  ext p; refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases p with ⟨_, k, s, rfl⟩; have hs : s = 0 := Subtype.ext hp; subst hs; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; simp

/-- `plStarBase` is closed in `PlStar`. -/
theorem isClosed_plStarBase : IsClosed plStarBase :=
  isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const

/-- The open $k$-th half-open ray $\{k\} \times [0, 1) \subseteq M$. -/
noncomputable def plStarOpenRay (k : ℕ) : Set PlStar :=
  { p | |p.1.1 - (1 - p.1.2) * (k : ℝ)| < (1 - p.1.2) / 2 }

/-- `plStarOpenRay k` is open in `PlStar`. -/
theorem isOpen_plStarOpenRay (k : ℕ) : IsOpen (plStarOpenRay k) :=
  isOpen_lt
    (((continuous_fst.comp continuous_subtype_val).sub
      ((continuous_const.sub (continuous_snd.comp continuous_subtype_val)).mul
        continuous_const)).abs)
    ((continuous_const.sub (continuous_snd.comp continuous_subtype_val)).div_const 2)

/-- Characterization of `plStarOpenRay k` as the points of height $< 1$ on the $k$-th ray. -/
theorem mem_plStarOpenRay_iff (k : ℕ) (p : PlStar) :
    p ∈ plStarOpenRay k ↔ p.1.2 < 1 ∧ p = plStarRay k (plStarHeight p) := by
  constructor
  · intro hp; dsimp [plStarOpenRay] at hp
    have hlt1 : p.1.2 < 1 := by linarith [abs_nonneg (p.1.1 - (1 - p.1.2) * (k : ℝ))]
    refine ⟨hlt1, ?_⟩
    rcases p with ⟨_, j, s, rfl⟩
    simp only [plStarRayPt_fst, plStarRayPt_snd] at hp hlt1 ⊢
    have hpos : 0 < 1 - (s : ℝ) := sub_pos.mpr hlt1
    have hmul : (1 - (s : ℝ)) * |(j : ℝ) - (k : ℝ)| < (1 - (s : ℝ)) * (1 / 2) := by
      have heq : (1 - (s : ℝ)) * (j : ℝ) - (1 - (s : ℝ)) * (k : ℝ) =
          (1 - (s : ℝ)) * ((j : ℝ) - (k : ℝ)) := by ring
      rw [heq, abs_mul, abs_of_pos hpos] at hp; linarith
    have hj_lt : |(j : ℝ) - (k : ℝ)| < 1 / 2 := lt_of_mul_lt_mul_left hmul hpos.le
    have hjk : j = k := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_lt] at hj_lt; linarith
      · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_lt] at hj_lt; linarith
    subst hjk; rfl
  · rintro ⟨hlt1, hp⟩; dsimp [plStarOpenRay]
    have hfst : p.1.1 = (1 - p.1.2) * (k : ℝ) := by
      conv_lhs => rw [hp]
      simp [coe_plStarRay, plStarRayPt_fst, coe_plStarHeight]
    rw [hfst, sub_self, abs_zero]; linarith

/-- For $s < 1$, `plStarRay j s` lies in `plStarOpenRay k` if and only if $j = k$. -/
theorem plStarRay_mem_plStarOpenRay_iff (j k : ℕ) {s : unitInterval} (hs : (s : ℝ) < 1) :
    plStarRay j s ∈ plStarOpenRay k ↔ j = k := by
  rw [mem_plStarOpenRay_iff, plStarHeight_plStarRay]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨hs, h ▸ rfl⟩⟩
  have hfst : (plStarRay j s : ℝ × ℝ).1 = (plStarRay k s : ℝ × ℝ).1 := congrArg (·.1.1) h
  simp only [coe_plStarRay, plStarRayPt_fst] at hfst
  exact Nat.cast_injective (mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hs)) hfst)

/-- Metric star subset of $\mathbb{N} \to_b \mathbb{R}$ formed by segments $[0, 1] \cdot e_k$. -/
def banachStarSet : Set (ℕ →ᵇ ℝ) :=
  { f | ∃ (k : ℕ) (r : unitInterval), ∀ j : ℕ, f j = if j = k then (r : ℝ) else 0 }

private lemma bddAbove_banachStarOther (f : ℕ →ᵇ ℝ) (k : ℕ) :
    BddAbove (Set.range fun j : {j : ℕ // j ≠ k} ↦ max (f j.1) 0) :=
  ⟨‖f‖, fun _ ⟨j, hj⟩ ↦
    hj ▸ max_le ((le_abs_self _).trans (f.norm_coe_le_norm j.1)) (norm_nonneg f)⟩

private noncomputable def banachStarSupOther (f : ℕ →ᵇ ℝ) (k : ℕ) : ℝ :=
  ⨆ j : {j : ℕ // j ≠ k}, max (f j.1) 0

private lemma banachStarSupOther_nonneg (f : ℕ →ᵇ ℝ) (k : ℕ) : 0 ≤ banachStarSupOther f k :=
  le_ciSup_of_le (bddAbove_banachStarOther f k) ⟨k + 1, Nat.succ_ne_self k⟩ (le_max_right _ _)

private lemma le_banachStarSupOther_of_ne (f : ℕ →ᵇ ℝ) {j k : ℕ} (hjk : j ≠ k) :
    max (f j) 0 ≤ banachStarSupOther f k :=
  le_ciSup (bddAbove_banachStarOther f k) ⟨j, hjk⟩

private lemma banachStarSupOther_sub_le (f g : ℕ →ᵇ ℝ) (k : ℕ) :
    |banachStarSupOther f k - banachStarSupOther g k| ≤ ‖f - g‖ := by
  have hle : ∀ u v : ℕ →ᵇ ℝ, banachStarSupOther u k ≤ banachStarSupOther v k + ‖u - v‖ := by
    intro u v; have : Nonempty {j : ℕ // j ≠ k} := ⟨⟨k + 1, Nat.succ_ne_self k⟩⟩
    refine ciSup_le fun j ↦ max_le ?_
      (by linarith [banachStarSupOther_nonneg v k, norm_nonneg (u - v)])
    linarith [(le_abs_self (u j.1 - v j.1)).trans ((u - v).norm_coe_le_norm j.1),
      (le_max_left (v j.1) 0).trans (le_banachStarSupOther_of_ne v j.2)]
  rw [abs_sub_le_iff]; have hgf := hle g f; rw [norm_sub_rev] at hgf
  exact ⟨by linarith [hle f g], by linarith⟩

private lemma abs_clampUnit_sub_le (a b : ℝ) :
    |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  rw [abs_le]; constructor <;> simp only [max_def, min_def] <;> split_ifs <;>
    linarith [le_abs_self (a - b), neg_abs_le (a - b)]

private noncomputable def banachStarRetractRaw (f : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k ↦ min 1 (max 0 (f k - banachStarSupOther f k))) 1 fun k ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]; exact min_le_left _ _

private lemma banachStarRetractRaw_apply (f : ℕ →ᵇ ℝ) (k : ℕ) :
    banachStarRetractRaw f k = min 1 (max 0 (f k - banachStarSupOther f k)) := by
  simp [banachStarRetractRaw]

private lemma banachStarRetractRaw_mem (f : ℕ →ᵇ ℝ) : banachStarRetractRaw f ∈ banachStarSet := by
  by_cases hex : ∃ k : ℕ, 0 < banachStarRetractRaw f k
  · obtain ⟨k, hk⟩ := hex
    have hk_le : banachStarRetractRaw f k ≤ 1 := by
      rw [banachStarRetractRaw_apply]; exact min_le_left _ _
    refine ⟨k, ⟨banachStarRetractRaw f k, hk.le, hk_le⟩, fun j ↦ ?_⟩
    split_ifs with hjk
    · simp [hjk]
    · rw [banachStarRetractRaw_apply] at hk ⊢
      have hpos : 0 < f k - banachStarSupOther f k := by
        by_contra hle; push Not at hle
        rw [max_eq_left hle, min_eq_right zero_le_one] at hk; exact lt_irrefl 0 hk
      have hfj_lt : f j < f k := by
        linarith [le_max_left (f j) 0, le_banachStarSupOther_of_ne f hjk]
      have hfk_le := (le_max_left (f k) 0).trans (le_banachStarSupOther_of_ne f (Ne.symm hjk))
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
  · push Not at hex; refine ⟨0, 0, fun j ↦ ?_⟩
    have h0 : 0 ≤ banachStarRetractRaw f j := by
      rw [banachStarRetractRaw_apply]; exact le_min zero_le_one (le_max_left _ _)
    simp [le_antisymm (hex j) h0]

private lemma banachStarRetractRaw_eq_self {f : ℕ →ᵇ ℝ} (hf : f ∈ banachStarSet) :
    banachStarRetractRaw f = f := by
  rcases hf with ⟨k, r, hr⟩; ext j; rw [banachStarRetractRaw_apply, hr j]
  split_ifs with hjk
  · subst hjk
    have hsup : banachStarSupOther f j = 0 := by
      have : Nonempty {i : ℕ // i ≠ j} := ⟨⟨j + 1, Nat.succ_ne_self j⟩⟩
      have hzero : (fun i : {i : ℕ // i ≠ j} ↦ max (f i.1) 0) = fun _ ↦ 0 := by
        ext i; simp [hr i.1, i.2]
      simp [banachStarSupOther, hzero]
    rw [hsup, sub_zero, max_eq_right r.2.1, min_eq_right r.2.2]
  · have h0 : 0 - banachStarSupOther f j ≤ 0 := by linarith [banachStarSupOther_nonneg f j]
    rw [max_eq_left h0, min_eq_right zero_le_one]

private lemma continuous_banachStarRetractRaw : Continuous banachStarRetractRaw := by
  rw [Metric.continuous_iff]
  intro f ε hε; refine ⟨ε / 3, by linarith, fun g hgf ↦ ?_⟩
  rw [dist_eq_norm] at hgf ⊢
  have hnorm : ‖banachStarRetractRaw g - banachStarRetractRaw f‖ ≤ 2 * ‖g - f‖ := by
    refine (BoundedContinuousFunction.norm_le (mul_nonneg zero_le_two (norm_nonneg _))).mpr
      fun k ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, banachStarRetractRaw_apply]
    have h1 := abs_clampUnit_sub_le (g k - banachStarSupOther g k) (f k - banachStarSupOther f k)
    have h2 : |(g k - banachStarSupOther g k) - (f k - banachStarSupOther f k)| ≤
        |g k - f k| + |banachStarSupOther g k - banachStarSupOther f k| := by
      have heq : (g k - banachStarSupOther g k) - (f k - banachStarSupOther f k) =
          (g k - f k) - (banachStarSupOther g k - banachStarSupOther f k) := by ring
      rw [heq]; exact abs_sub _ _
    have h3 : |g k - f k| ≤ ‖g - f‖ := by
      simpa [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs] using (g - f).norm_coe_le_norm k
    linarith [banachStarSupOther_sub_le g f k]
  linarith

/-- `banachStarSet` is a subset retract of $\mathbb{N} \to_b \mathbb{R}$. -/
theorem isSubsetRetract_banachStarSet : IsSubsetRetract banachStarSet := by
  rw [isSubsetRetract_iff]
  exact ⟨⟨fun f ↦ ⟨banachStarRetractRaw f, banachStarRetractRaw_mem f⟩,
    continuous_banachStarRetractRaw.subtype_mk _⟩,
    fun x ↦ Subtype.ext (banachStarRetractRaw_eq_self x.2)⟩

private noncomputable def plStarRadialScale (p : PlStar) : unitInterval :=
  ⟨(p.1.1 + 1 - p.1.2) / (1 + p.1.1),
    div_nonneg (by linarith [plStar_fst_nonneg p, (plStar_snd_mem_Icc p).2])
      (by linarith [plStar_fst_nonneg p]),
    by rw [div_le_one (by linarith [plStar_fst_nonneg p])]; linarith [(plStar_snd_mem_Icc p).1]⟩

private lemma continuous_plStarRadialScale : Continuous plStarRadialScale :=
  ((((continuous_fst.comp continuous_subtype_val).add continuous_const).sub
    (continuous_snd.comp continuous_subtype_val)).div
    (continuous_const.add (continuous_fst.comp continuous_subtype_val))
    (fun p ↦ by dsimp; linarith [plStar_fst_nonneg p])).subtype_mk _

private noncomputable def plStarToBanachRaw (p : PlStar) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j ↦ @ite _ (p ∈ plStarOpenRay j) (Classical.propDecidable _)
      (plStarRadialScale p : ℝ) 0) 1 fun j ↦ by
      split_ifs
      · rw [Real.norm_of_nonneg (plStarRadialScale p).2.1]; exact (plStarRadialScale p).2.2
      · simp

private lemma plStarToBanachRaw_apply (p : PlStar) (j : ℕ) :
    plStarToBanachRaw p j =
      @ite _ (p ∈ plStarOpenRay j) (Classical.propDecidable _) (plStarRadialScale p : ℝ) 0 := by
  simp [plStarToBanachRaw]

private lemma plStarToBanachRaw_plStarRay (k : ℕ) (s : unitInterval) (j : ℕ) :
    plStarToBanachRaw (plStarRay k s) j =
      if j = k then (plStarRadialScale (plStarRay k s) : ℝ) else 0 := by
  classical
  rw [plStarToBanachRaw_apply]
  by_cases hs : (s : ℝ) = 1
  · have hs1 : s = 1 := Subtype.ext hs; subst hs1
    rw [plStarRay_one]
    have hnot : plStarApex ∉ plStarOpenRay j := by rw [mem_plStarOpenRay_iff]; simp
    have hzero : (plStarRadialScale plStarApex : ℝ) = 0 := by simp [plStarRadialScale]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hzero]; split_ifs <;> rfl
  · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs
    rw [ite_congr (propext (plStarRay_mem_plStarOpenRay_iff k j hslt))
      (fun _ ↦ rfl) (fun _ ↦ rfl)]
    simp only [eq_comm]

private lemma plStarToBanachRaw_mem (p : PlStar) : plStarToBanachRaw p ∈ banachStarSet := by
  rcases p with ⟨_, k, s, rfl⟩
  exact ⟨k, plStarRadialScale (plStarRay k s), plStarToBanachRaw_plStarRay k s⟩

private noncomputable def banachRayPoint (k : ℕ) (r : unitInterval) : PlStar :=
  plStarRay k ⟨(((k : ℝ) + 1) * (1 - (r : ℝ))) / (1 + (k : ℝ) * (1 - (r : ℝ))), by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
    exact div_nonneg (mul_nonneg (by linarith) hr) (by nlinarith), by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr0 : 0 ≤ (r : ℝ) := r.2.1
    have hr1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
    rw [div_le_one (by nlinarith)]; nlinarith⟩

private lemma banachRayPoint_zero (k : ℕ) : banachRayPoint k 0 = plStarApex := by
  have hk : (1 : ℝ) + k ≠ 0 := by positivity
  have h1 : (((k : ℝ) + 1) * (1 - (0 : ℝ))) / (1 + (k : ℝ) * (1 - 0)) = 1 := by field_simp; ring
  simp only [banachRayPoint, Icc.coe_zero]
  rw [← plStarRay_one k]; congr 1; exact Subtype.ext h1

private lemma banachRayPoint_congr {f : ℕ →ᵇ ℝ} {k₁ k₂ : ℕ} {r₁ r₂ : unitInterval}
    (h₁ : ∀ j : ℕ, f j = if j = k₁ then (r₁ : ℝ) else 0)
    (h₂ : ∀ j : ℕ, f j = if j = k₂ then (r₂ : ℝ) else 0) :
    banachRayPoint k₁ r₁ = banachRayPoint k₂ r₂ := by
  by_cases hr₁ : (r₁ : ℝ) = 0
  · have hr₁_eq : r₁ = 0 := Subtype.ext hr₁; subst hr₁_eq
    have hf₂ : f k₂ = 0 := by simpa using h₁ k₂
    have hr₂_eq : r₂ = 0 := Subtype.ext (by simpa using (h₂ k₂).symm.trans hf₂)
    subst hr₂_eq; rw [banachRayPoint_zero, banachRayPoint_zero]
  · have hfk₁ : f k₁ ≠ 0 := by rw [h₁ k₁]; simpa using hr₁
    have hk₁₂ : k₁ = k₂ := by by_contra hne; exact hfk₁ (by simpa [hne] using h₂ k₁)
    subst hk₁₂
    have hr_eq : r₁ = r₂ := Subtype.ext (by simpa using (h₁ k₁).symm.trans (h₂ k₁))
    subst hr_eq; rfl

private noncomputable def banachToPlStar (f : ↥banachStarSet) : PlStar :=
  banachRayPoint f.2.choose f.2.choose_spec.choose

private lemma banachToPlStar_spec (f : ↥banachStarSet) {k : ℕ} {r : unitInterval}
    (h : ∀ j : ℕ, f.1 j = if j = k then (r : ℝ) else 0) :
    banachToPlStar f = banachRayPoint k r :=
  banachRayPoint_congr f.2.choose_spec.choose_spec h

private lemma invol_rayScale (k : ℝ) (hk : 0 ≤ k) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let v := ((k + 1) * (1 - u)) / (1 + k * (1 - u))
    ((k + 1) * (1 - v)) / (1 + k * (1 - v)) = u := by
  intro v
  have hd1 : 0 < 1 + k * (1 - u) := by nlinarith
  have h1v : 1 - v = u / (1 + k * (1 - u)) := by
    dsimp [v]; rw [one_sub_div hd1.ne']; congr 1; ring
  rw [h1v]
  have hd2 : 0 < 1 + k * (u / (1 + k * (1 - u))) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hk (div_nonneg hu0 hd1.le))
  rw [div_eq_iff hd2.ne']
  have hd1_ne : 1 + k * (1 - u) ≠ 0 := hd1.ne'
  field_simp [hd1_ne]; ring

private lemma plStarRadialScale_plStarRay (k : ℕ) (s : unitInterval) :
    (plStarRadialScale (plStarRay k s) : ℝ) =
      (((k : ℝ) + 1) * (1 - (s : ℝ))) / (1 + (k : ℝ) * (1 - (s : ℝ))) := by
  simp only [plStarRadialScale, coe_plStarRay, plStarRayPt_fst, plStarRayPt_snd]
  congr 1 <;> ring

private lemma banachToPlStar_left_inv (p : PlStar) :
    banachToPlStar ⟨plStarToBanachRaw p, plStarToBanachRaw_mem p⟩ = p := by
  rcases p with ⟨_, k, s, rfl⟩
  change banachToPlStar ⟨plStarToBanachRaw (plStarRay k s), _⟩ = plStarRay k s
  rw [banachToPlStar_spec _ (plStarToBanachRaw_plStarRay k s)]; simp only [banachRayPoint]
  congr 1; ext; dsimp only; rw [plStarRadialScale_plStarRay]
  exact invol_rayScale k (Nat.cast_nonneg k) s s.2.1 s.2.2

private lemma plStarRadialScale_banachRayPoint (k : ℕ) (r : unitInterval) :
    plStarRadialScale (banachRayPoint k r) = r := by
  ext; unfold banachRayPoint; rw [plStarRadialScale_plStarRay]
  exact invol_rayScale k (Nat.cast_nonneg k) r r.2.1 r.2.2

private lemma banachToPlStar_right_inv (f : ↥banachStarSet) :
    (⟨plStarToBanachRaw (banachToPlStar f), plStarToBanachRaw_mem _⟩ : ↥banachStarSet) = f := by
  rcases f with ⟨f₀, hf⟩; rcases hf with ⟨k, r, hr⟩
  rw [banachToPlStar_spec ⟨f₀, k, r, hr⟩ hr]; apply Subtype.ext; ext j
  change plStarToBanachRaw (banachRayPoint k r) j = f₀ j
  have hray : plStarToBanachRaw (banachRayPoint k r) j =
      if j = k then (plStarRadialScale (banachRayPoint k r) : ℝ) else 0 := by
    unfold banachRayPoint; exact plStarToBanachRaw_plStarRay k _ j
  rw [hray, plStarRadialScale_banachRayPoint, hr j]

private lemma continuous_plStarToBanach :
    Continuous (fun p : PlStar ↦
      (⟨plStarToBanachRaw p, plStarToBanachRaw_mem p⟩ : ↥banachStarSet)) := by
  refine Continuous.subtype_mk ?_ _; rw [continuous_iff_seqContinuous]
  intro u p hu; rw [tendsto_iff_norm_sub_tendsto_zero]
  by_cases hp : p = plStarApex
  · subst hp
    have hzero : plStarToBanachRaw plStarApex = 0 := by
      ext j; simpa [plStarRadialScale] using plStarToBanachRaw_plStarRay 0 1 j
    rw [hzero]; simp only [sub_zero]
    have hr_lim : Tendsto (fun n ↦ (plStarRadialScale (u n) : ℝ)) atTop (𝓝 0) := by
      have hscale : (plStarRadialScale plStarApex : ℝ) = 0 := by simp [plStarRadialScale]
      rw [← hscale]
      exact (continuous_subtype_val.comp continuous_plStarRadialScale).continuousAt.tendsto.comp hu
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hr_lim
    refine (BoundedContinuousFunction.norm_le (plStarRadialScale (u n)).2.1).mpr fun j ↦ ?_
    classical
    dsimp only [Function.comp_apply]; rw [plStarToBanachRaw_apply]
    split_ifs
    · rw [Real.norm_of_nonneg (plStarRadialScale (u n)).2.1]
    · rw [norm_zero]; exact (plStarRadialScale (u n)).2.1
  · have hlt1 : p.1.2 < 1 := lt_of_le_of_ne (plStar_snd_mem_Icc p).2
      (fun h ↦ hp ((eq_plStarApex_iff p).mpr h))
    rcases p with ⟨_, k, s, rfl⟩
    have hpr : (⟨plStarRayPt k s, k, s, rfl⟩ : PlStar) = plStarRay k s := rfl
    rw [hpr] at hu ⊢
    have h_ev : ∀ᶠ n in atTop, u n ∈ plStarOpenRay k :=
      hu.eventually ((isOpen_plStarOpenRay k).mem_nhds
        ((plStarRay_mem_plStarOpenRay_iff k k hlt1).mpr rfl))
    have hc : Tendsto (fun n ↦ (plStarRadialScale (u n) : ℝ)) atTop
        (𝓝 (plStarRadialScale (plStarRay k s) : ℝ)) :=
      (continuous_subtype_val.comp continuous_plStarRadialScale).continuousAt.tendsto.comp hu
    have hr_lim : Tendsto (fun n ↦ |(plStarRadialScale (u n) : ℝ) -
        (plStarRadialScale (plStarRay k s) : ℝ)|) atTop (𝓝 0) := by
      simpa [sub_self] using (hc.sub_const (plStarRadialScale (plStarRay k s) : ℝ)).abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr_lim
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (h_ev.mono fun n hn ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [mem_plStarOpenRay_iff] at hn
    refine (BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr fun j ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    conv_lhs => rw [hn.2, plStarToBanachRaw_plStarRay, plStarToBanachRaw_plStarRay]
    split_ifs
    · rw [← hn.2]
    · simp

private lemma continuous_banachToPlStar : Continuous banachToPlStar := by
  rw [continuous_iff_seqContinuous]
  intro u f hu
  have hu_val : Tendsto (fun n ↦ (u n : ℕ →ᵇ ℝ)) atTop (𝓝 f.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  by_cases hf0 : f.1 = 0
  · have hf_eq : banachToPlStar f = plStarApex := by
      have h0 : ∀ j : ℕ, f.1 j = if j = 0 then ((0 : unitInterval) : ℝ) else 0 :=
        fun j ↦ by simp [hf0]
      rw [banachToPlStar_spec f h0, banachRayPoint_zero]
    rw [hf_eq, coe_plStarApex, Prod.tendsto_iff]
    have hnorm_lim : Tendsto (fun n ↦ ‖(u n : ℕ →ᵇ ℝ)‖) atTop (𝓝 0) := by
      simpa [hf0] using hu_val.norm
    have h_small : ∀ᶠ n in atTop, ‖(u n : ℕ →ᵇ ℝ)‖ ≤ 1 / 2 :=
      hnorm_lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    constructor
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hnorm_lim.const_mul (2 : ℝ))
        (Filter.Eventually.of_forall fun n ↦ plStar_fst_nonneg (banachToPlStar (u n)))
        (h_small.mono fun n hn ↦ ?_)
      dsimp only [Function.comp_apply]
      rcases (u n).2 with ⟨k, r, hr⟩; rw [banachToPlStar_spec (u n) hr]
      have hr_le_norm : (r : ℝ) ≤ ‖(u n : ℕ →ᵇ ℝ)‖ := by
        have h := (u n).1.norm_coe_le_norm k
        rw [hr k] at h; simpa [Real.norm_of_nonneg r.2.1] using h
      simp only [banachRayPoint, coe_plStarRay, plStarRayPt_fst]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hr_half : 1 / 2 ≤ 1 - (r : ℝ) := by linarith
      have hd_pos : 0 < 1 + (k : ℝ) * (1 - (r : ℝ)) := by nlinarith
      have h_id : (1 - (((k : ℝ) + 1) * (1 - (r : ℝ))) / (1 + (k : ℝ) * (1 - (r : ℝ)))) *
          (k : ℝ) = ((r : ℝ) * (k : ℝ)) / (1 + (k : ℝ) * (1 - (r : ℝ))) := by
        have hd_ne : 1 + (k : ℝ) * (1 - (r : ℝ)) ≠ 0 := ne_of_gt hd_pos
        field_simp; ring
      rw [h_id, div_le_iff₀ hd_pos]
      have hm1 : (r : ℝ) * k ≤ ‖(u n : ℕ →ᵇ ℝ)‖ * k := mul_le_mul_of_nonneg_right hr_le_norm hk
      have hm2 : (k : ℝ) ≤ 2 * (1 + (k : ℝ) * (1 - (r : ℝ))) := by nlinarith
      nlinarith [norm_nonneg (u n : ℕ →ᵇ ℝ)]
    · have hsub_lim : Tendsto (fun n ↦ 1 - ‖(u n : ℕ →ᵇ ℝ)‖) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnorm_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub_lim tendsto_const_nhds
        (Filter.Eventually.of_forall fun n ↦ ?_)
        (Filter.Eventually.of_forall fun n ↦ (plStar_snd_mem_Icc (banachToPlStar (u n))).2)
      dsimp only [Function.comp_apply]
      rcases (u n).2 with ⟨k, r, hr⟩; rw [banachToPlStar_spec (u n) hr]
      have hr_le_norm : (r : ℝ) ≤ ‖(u n : ℕ →ᵇ ℝ)‖ := by
        have h := (u n).1.norm_coe_le_norm k
        rw [hr k] at h; simpa [Real.norm_of_nonneg r.2.1] using h
      simp only [banachRayPoint, coe_plStarRay, plStarRayPt_snd]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hr1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
      have hd_pos : 0 < 1 + (k : ℝ) * (1 - (r : ℝ)) := by nlinarith
      rw [le_div_iff₀ hd_pos]
      have h3 : 0 ≤ ‖(u n : ℕ →ᵇ ℝ)‖ * ((k : ℝ) * (1 - (r : ℝ))) :=
        mul_nonneg (norm_nonneg _) (mul_nonneg hk hr1)
      linarith
  · rcases f with ⟨f₀, hf⟩; rcases hf with ⟨k, r, hr⟩
    have hr_pos : 0 < (r : ℝ) := by
      refine lt_of_le_of_ne r.2.1 fun h0 ↦ hf0 ?_; ext j; rw [hr j]; split_ifs <;> simp [← h0]
    have hfk_lim : Tendsto (fun n ↦ (u n : ℕ →ᵇ ℝ) k) atTop (𝓝 (r : ℝ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hf₀k : f₀ k = (r : ℝ) := by simp [hr k]
      rw [← hf₀k]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ((u n : ℕ →ᵇ ℝ) - f₀).norm_coe_le_norm k)
        (tendsto_iff_norm_sub_tendsto_zero.mp hu_val)
    have h_same_ray : ∀ᶠ n in atTop,
        ∃ rn : unitInterval, (rn : ℝ) = (u n : ℕ →ᵇ ℝ) k ∧
          banachToPlStar (u n) = banachRayPoint k rn := by
      refine (hfk_lim.eventually (lt_mem_nhds hr_pos)).mono fun n hn ↦ ?_
      rcases (u n).2 with ⟨kn, rn, hrn⟩
      have hkn : kn = k := by
        by_contra hne; have h0 : (u n : ℕ →ᵇ ℝ) k = 0 := by simpa [Ne.symm hne] using hrn k
        linarith
      subst hkn
      exact ⟨rn, by simp [hrn kn], banachToPlStar_spec (u n) hrn⟩
    let sFun : ℝ → ℝ := fun x ↦ (((k : ℝ) + 1) * (1 - x)) / (1 + (k : ℝ) * (1 - x))
    have hs_lim : Tendsto (fun n ↦ sFun ((u n : ℕ →ᵇ ℝ) k)) atTop (𝓝 (sFun (r : ℝ))) := by
      have hd : 1 + (k : ℝ) * (1 - (r : ℝ)) ≠ 0 := by
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hr1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
        nlinarith
      exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add (continuousAt_const.mul
          (continuousAt_const.sub continuousAt_id))) hd).tendsto.comp hfk_lim
    have hpt_lim :=
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim).mul_const (k : ℝ)).prodMk_nhds hs_lim
    rw [banachToPlStar_spec ⟨f₀, k, r, hr⟩ hr]
    refine hpt_lim.congr' (h_same_ray.mono fun n ⟨rn, hrn_eq, hban_eq⟩ ↦ ?_)
    dsimp only [Function.comp_apply]; rw [hban_eq, ← hrn_eq]; rfl

/-- Homeomorphism between `PlStar` in $\mathbb{R}^2$ and `banachStarSet` in
$\mathbb{N} \to_b \mathbb{R}$. -/
noncomputable def plStarHomeomorphBanachStar : PlStar ≃ₜ ↥banachStarSet where
  toFun p := ⟨plStarToBanachRaw p, plStarToBanachRaw_mem p⟩
  invFun := banachToPlStar
  left_inv := banachToPlStar_left_inv
  right_inv := banachToPlStar_right_inv
  continuous_toFun := continuous_plStarToBanach
  continuous_invFun := continuous_banachToPlStar

/-- The piecewise-linear star $M \subseteq \mathbb{R}^2$ is an absolute retract for metrizable
spaces. -/
theorem isAbsoluteRetractForMetrizable_plStar : IsAbsoluteRetractForMetrizable PlStar :=
  ((isAbsoluteRetractForMetrizable_of_normedSpace (ℕ →ᵇ ℝ)).of_retract
    isSubsetRetract_banachStarSet.isRetract).of_homeomorph plStarHomeomorphBanachStar.symm

/-! ### 2. Additive Deformation Negligibility of `plStarBase` and the Approaching Map $\varphi$ -/

private noncomputable def plStarShiftFun : PlStar × unitInterval → PlStar
  | ⟨p, t⟩ => by
    classical
    exact if h : p = plStarApex then plStarApex
    else
      ⟨((1 - min (p.1.2 + (t : ℝ)) 1) * (p.1.1 / (1 - p.1.2)), min (p.1.2 + (t : ℝ)) 1), by
        rcases p with ⟨_, k, s, rfl⟩
        have hs_ne : (s : ℝ) ≠ 1 := fun hs1 ↦ h ((eq_plStarApex_iff _).mpr hs1)
        have h1s : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.mpr hs_ne.symm
        refine ⟨k, unitIntervalShiftHomotopy (s, t), Prod.ext ?_ ?_⟩
        · dsimp only [plStarRayPt]
          rw [coe_unitIntervalShiftHomotopy_apply]; field_simp
        · dsimp only [plStarRayPt]; rw [coe_unitIntervalShiftHomotopy_apply]⟩

private lemma plStarShiftFun_plStarRay (k : ℕ) (s t : unitInterval) :
    plStarShiftFun (plStarRay k s, t) = plStarRay k (unitIntervalShiftHomotopy (s, t)) := by
  classical
  by_cases hs : (s : ℝ) = 1
  · have hs1 : s = 1 := Subtype.ext hs; subst hs1
    have hshift : unitIntervalShiftHomotopy (1, t) = 1 := by
      ext; rw [coe_unitIntervalShiftHomotopy_apply]; simp [t.2.1]
    simp [plStarShiftFun, hshift]
  · have hnot : plStarRay k s ≠ plStarApex := fun h ↦ hs ((eq_plStarApex_iff _).mp h)
    have h1s : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    apply Subtype.ext; dsimp only [plStarShiftFun]
    split_ifs with h1
    · exact absurd h1 hnot
    · refine Prod.ext ?_ ?_
      · simp only [coe_plStarRay, plStarRayPt_fst, plStarRayPt_snd,
          coe_unitIntervalShiftHomotopy_apply]
        field_simp
      · simp only [coe_plStarRay, plStarRayPt_snd, coe_unitIntervalShiftHomotopy_apply]

private lemma continuous_plStarShiftFun : Continuous plStarShiftFun := by
  rw [continuous_iff_seqContinuous]
  intro u q hu
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.comp hu
  have hu2 : Tendsto (fun n ↦ ((u n).2 : ℝ)) atTop (𝓝 (q.2 : ℝ)) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hu
  have hx_lim : Tendsto (fun n ↦ (u n).1.1.1) atTop (𝓝 q.1.1.1) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hu1
  have hy_lim : Tendsto (fun n ↦ (u n).1.1.2) atTop (𝓝 q.1.1.2) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hu1
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  by_cases hq : q.1 = plStarApex
  · have hq_eq : plStarShiftFun q = plStarApex := by
      rcases q with ⟨p, t⟩; dsimp at hq; simp [plStarShiftFun, hq]
    have hqx : q.1.1.1 = 0 := by rw [hq]; simp
    have hqy : q.1.1.2 = 1 := by rw [hq]; simp
    rw [hqx] at hx_lim; rw [hqy] at hy_lim
    rw [hq_eq, coe_plStarApex, Prod.tendsto_iff]
    constructor
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx_lim
        (Filter.Eventually.of_forall fun n ↦ plStar_fst_nonneg (plStarShiftFun (u n)))
        (Filter.Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_apply]
      rcases h_un : u n with ⟨p, t⟩; rcases p with ⟨_, k, s, rfl⟩
      have hpr : (⟨plStarRayPt k s, k, s, rfl⟩ : PlStar) = plStarRay k s := rfl
      rw [hpr, plStarShiftFun_plStarRay]
      simp only [coe_plStarRay, plStarRayPt_fst, coe_unitIntervalShiftHomotopy_apply]
      have hle : (s : ℝ) ≤ min ((s : ℝ) + (t : ℝ)) 1 := le_min (le_add_of_nonneg_right t.2.1) s.2.2
      exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg k)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hy_lim tendsto_const_nhds
        (Filter.Eventually.of_forall fun n ↦ ?_)
        (Filter.Eventually.of_forall fun n ↦ (plStar_snd_mem_Icc (plStarShiftFun (u n))).2)
      dsimp only [Function.comp_apply]
      rcases u n with ⟨⟨_, k, s, rfl⟩, t⟩
      have hpr : (⟨plStarRayPt k s, k, s, rfl⟩ : PlStar) = plStarRay k s := rfl
      rw [hpr, plStarShiftFun_plStarRay]
      simp only [coe_plStarRay, plStarRayPt_snd, coe_unitIntervalShiftHomotopy_apply]
      exact le_min (le_add_of_nonneg_right t.2.1) s.2.2
  · have hlt1 : q.1.1.2 < 1 := lt_of_le_of_ne (plStar_snd_mem_Icc q.1).2
      (fun h ↦ hq ((eq_plStarApex_iff _).mpr h))
    have h_ev : ∀ᶠ n in atTop, (u n).1 ≠ plStarApex :=
      (hy_lim.eventually (gt_mem_nhds hlt1)).mono fun n hn h_ap ↦
        ne_of_lt hn ((eq_plStarApex_iff _).mp h_ap)
    have hy'_lim := (hy_lim.add hu2).min (tendsto_const_nhds (x := (1 : ℝ)))
    have hfst_lim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hy'_lim).mul
      (hx_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hy_lim)
        (sub_ne_zero.mpr (ne_of_gt hlt1)))
    have hq_val : (plStarShiftFun q : ℝ × ℝ) =
        ((1 - min (q.1.1.2 + (q.2 : ℝ)) 1) * (q.1.1.1 / (1 - q.1.1.2)),
          min (q.1.1.2 + (q.2 : ℝ)) 1) := by
      classical rcases q with ⟨p, t⟩; dsimp at hq; simp [plStarShiftFun, hq]
    rw [hq_val]
    refine (hfst_lim.prodMk_nhds hy'_lim).congr' (h_ev.mono fun n hn ↦ ?_)
    classical
    dsimp only [Function.comp_apply, Pi.div_apply]
    rcases h_un : u n with ⟨p, t⟩
    rw [h_un] at hn; dsimp at hn; simp [plStarShiftFun, hn]

/-- Canonical additive shift homotopy $M \times [0, 1] \to M$ pushing rays off `plStarBase`. -/
noncomputable def plStarShiftHomotopy : C(PlStar × unitInterval, PlStar) :=
  ⟨plStarShiftFun, continuous_plStarShiftFun⟩

/-- Action of `plStarShiftHomotopy` on `plStarRay k s`. -/
@[simp, grind =]
theorem plStarShiftHomotopy_plStarRay (k : ℕ) (s t : unitInterval) :
    plStarShiftHomotopy (plStarRay k s, t) =
      plStarRay k (unitIntervalShiftHomotopy (s, t)) := plStarShiftFun_plStarRay k s t

/-- `plStarShiftHomotopy` is the identity at $t = 0$. -/
@[simp, grind =]
theorem plStarShiftHomotopy_zero (p : PlStar) : plStarShiftHomotopy (p, 0) = p := by
  rcases p with ⟨_, k, s, rfl⟩
  change plStarShiftHomotopy (plStarRay k s, 0) = plStarRay k s
  rw [plStarShiftHomotopy_plStarRay]; congr 1; ext
  rw [coe_unitIntervalShiftHomotopy_apply]; simp [s.2.2]

/-- `plStarShiftHomotopy` avoids `plStarBase` for all $t > 0$. -/
theorem plStarShiftHomotopy_notMem_plStarBase (p : PlStar) (t : unitInterval)
    (ht : 0 < (t : ℝ)) : plStarShiftHomotopy (p, t) ∉ plStarBase := by
  rcases p with ⟨_, k, s, rfl⟩
  change plStarShiftHomotopy (plStarRay k s, t) ∉ plStarBase
  rw [plStarShiftHomotopy_plStarRay, mem_plStarBase_iff, coe_plStarRay, plStarRayPt_snd,
    coe_unitIntervalShiftHomotopy_apply]
  exact ne_of_gt (lt_min (by linarith [s.2.1]) zero_lt_one)

/-- `plStarShiftHomotopy` is an additive homotopy on `PlStar`. -/
theorem isAdditiveHomotopy_plStarShiftHomotopy : IsAdditiveHomotopy plStarShiftHomotopy := by
  rw [isAdditiveHomotopy_iff]
  intro p s t; rcases p with ⟨_, k, r, rfl⟩
  change plStarShiftHomotopy (plStarShiftHomotopy (plStarRay k r, t), s) =
    plStarShiftHomotopy (plStarRay k r, _)
  rw [plStarShiftHomotopy_plStarRay, plStarShiftHomotopy_plStarRay, plStarShiftHomotopy_plStarRay,
    (isAdditiveHomotopy_iff unitIntervalShiftHomotopy).mp
      isAdditiveHomotopy_unitIntervalShiftHomotopy r s t]

/-- `plStarBase` is closed and additively deformation-negligible in `PlStar`. -/
theorem isAdditiveDeformationNegligible_plStarBase :
    IsAdditiveDeformationNegligible plStarBase := by
  rw [isAdditiveDeformationNegligible_iff]
  exact ⟨isClosed_plStarBase, plStarShiftHomotopy, isAdditiveHomotopy_plStarShiftHomotopy,
    plStarShiftHomotopy_zero, plStarShiftHomotopy_notMem_plStarBase⟩

/-- The target space $N = \mathbb{R} \times [0, 1]$ is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_real_prod_unitInterval :
    IsAbsoluteRetractForMetrizable (ℝ × unitInterval) :=
  (isAbsoluteRetractForMetrizable_of_normedSpace ℝ).prod isAbsoluteRetractForMetrizable_unitInterval

/-- Closed subset $Y = \mathbb{R} \times \{0\} \subseteq \mathbb{R} \times [0, 1]$. -/
def mrozikTargetSub : Set (ℝ × unitInterval) :=
  (Set.univ : Set ℝ) ×ˢ ({(0 : unitInterval)} : Set unitInterval)

/-- Membership characterization for `mrozikTargetSub`. -/
@[simp, grind =]
theorem mem_mrozikTargetSub_iff {q : ℝ × unitInterval} :
    q ∈ mrozikTargetSub ↔ q.2 = 0 := by simp [mrozikTargetSub]

/-- `mrozikTargetSub` is closed and additively deformation-negligible in
$\mathbb{R} \times [0, 1]$. -/
theorem isAdditiveDeformationNegligible_mrozikTargetSub :
    IsAdditiveDeformationNegligible mrozikTargetSub :=
  IsAdditiveDeformationNegligible.isClosed_prod isClosed_univ
    isAdditiveDeformationNegligible_singleton_zero_unitInterval

private noncomputable def mrozikPhiFst (p : ↥(plStarBaseᶜ)) : ℝ := by
  classical
  exact if p.1 = plStarApex then 0
  else (p.1.1.1 / (1 - p.1.1.2)) * Real.sin (Real.pi / p.1.1.2)

private lemma mrozikPhiFst_plStarRay (k : ℕ) (s : unitInterval)
    (hs : plStarRay k s ∈ plStarBaseᶜ) :
    mrozikPhiFst ⟨plStarRay k s, hs⟩ = (k : ℝ) * Real.sin (Real.pi / (s : ℝ)) := by
  classical
  by_cases hs1 : (s : ℝ) = 1
  · have hs_eq : s = 1 := Subtype.ext hs1; subst hs_eq; simp [mrozikPhiFst]
  · have hnot : plStarRay k s ≠ plStarApex := fun h ↦ hs1 ((eq_plStarApex_iff _).mp h)
    have h1s : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    dsimp only [mrozikPhiFst]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    simp only [coe_plStarRay, plStarRayPt_fst, plStarRayPt_snd]; field_simp

private lemma abs_mrozikPhiFst_le (p : ↥(plStarBaseᶜ)) :
    |mrozikPhiFst p| ≤ Real.pi * p.1.1.1 / p.1.1.2 := by
  classical
  have hy_pos : 0 < p.1.1.2 := lt_of_le_of_ne (plStar_snd_mem_Icc p.1).1 (Ne.symm p.2)
  have hx_nonneg : 0 ≤ p.1.1.1 := plStar_fst_nonneg p.1
  dsimp only [mrozikPhiFst]; split_ifs with hp
  · rw [abs_zero]; exact div_nonneg (mul_nonneg Real.pi_pos.le hx_nonneg) hy_pos.le
  · have hlt1 : p.1.1.2 < 1 := lt_of_le_of_ne (plStar_snd_mem_Icc p.1).2
      (fun h ↦ hp ((eq_plStarApex_iff _).mpr h))
    have h1y_pos : 0 < 1 - p.1.1.2 := sub_pos.mpr hlt1
    rw [abs_mul, abs_of_nonneg (div_nonneg hx_nonneg h1y_pos.le)]
    have hsin_eq : |Real.sin (Real.pi / p.1.1.2)| ≤ Real.pi * (1 - p.1.1.2) / p.1.1.2 := by
      have hid : Real.pi / p.1.1.2 = Real.pi * (1 - p.1.1.2) / p.1.1.2 + Real.pi := by
        field_simp; ring
      rw [hid, Real.sin_add_pi, abs_neg]
      exact Real.abs_sin_le_abs.trans
        (le_of_eq (abs_of_pos (div_pos (mul_pos Real.pi_pos h1y_pos) hy_pos)))
    calc
      (p.1.1.1 / (1 - p.1.1.2)) * |Real.sin (Real.pi / p.1.1.2)| ≤
          (p.1.1.1 / (1 - p.1.1.2)) * (Real.pi * (1 - p.1.1.2) / p.1.1.2) :=
        mul_le_mul_of_nonneg_left hsin_eq (div_nonneg hx_nonneg h1y_pos.le)
      _ = Real.pi * p.1.1.1 / p.1.1.2 := by field_simp

private lemma continuous_mrozikPhiFst : Continuous mrozikPhiFst := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  have hu1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 p.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu
  have hx_lim : Tendsto (fun n ↦ (u n).1.1.1) atTop (𝓝 p.1.1.1) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hu1
  have hy_lim : Tendsto (fun n ↦ (u n).1.1.2) atTop (𝓝 p.1.1.2) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp hu1
  have hy_pos : 0 < p.1.1.2 := lt_of_le_of_ne (plStar_snd_mem_Icc p.1).1 (Ne.symm p.2)
  by_cases hp : p.1 = plStarApex
  · have hp0 : mrozikPhiFst p = 0 := by simp [mrozikPhiFst, hp]
    have hpx : p.1.1.1 = 0 := by rw [hp]; simp
    have hpy : p.1.1.2 = 1 := by rw [hp]; simp
    rw [hpx] at hx_lim; rw [hpy] at hy_lim; rw [hp0]
    have hbound_lim : Tendsto (fun n ↦ Real.pi * (u n).1.1.1 / (u n).1.1.2) atTop (𝓝 0) := by
      have h0 : Real.pi * 0 / 1 = (0 : ℝ) := by norm_num
      rw [← h0]; exact (hx_lim.const_mul Real.pi).div hy_lim one_ne_zero
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ abs_mrozikPhiFst_le (u n)) hbound_lim)
  · have hlt1 : p.1.1.2 < 1 := lt_of_le_of_ne (plStar_snd_mem_Icc p.1).2
      (fun h ↦ hp ((eq_plStarApex_iff _).mpr h))
    have h_ev : ∀ᶠ n in atTop, (u n).1 ≠ plStarApex :=
      (hy_lim.eventually (gt_mem_nhds hlt1)).mono fun n hn h_ap ↦
        ne_of_lt hn ((eq_plStarApex_iff _).mp h_ap)
    have hsin_lim := Real.continuous_sin.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := Real.pi)).div hy_lim (ne_of_gt hy_pos))
    have hmain_lim := (hx_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hy_lim)
      (sub_ne_zero.mpr (ne_of_gt hlt1))).mul hsin_lim
    have hp_val : mrozikPhiFst p =
        (p.1.1.1 / (1 - p.1.1.2)) * Real.sin (Real.pi / p.1.1.2) := by simp [mrozikPhiFst, hp]
    rw [hp_val]
    exact hmain_lim.congr' (h_ev.mono fun n hn ↦ by simp [mrozikPhiFst, hn])

/-- Zemlyanoy's continuous map $\varphi : M \setminus X \to N \setminus Y$ defined by
$\varphi(k, s) = (k \sin(\pi / s), s)$. -/
noncomputable def mrozikCounterexamplePhi : C(↥(plStarBaseᶜ), ↥(mrozikTargetSubᶜ)) :=
  ⟨fun p ↦ ⟨(mrozikPhiFst p, plStarHeight p.1), fun h0 ↦
      p.2 (congrArg Subtype.val ((mem_mrozikTargetSub_iff).mp h0))⟩,
    Continuous.subtype_mk
      (continuous_mrozikPhiFst.prodMk (plStarHeight.continuous.comp continuous_subtype_val)) _⟩

/-- Evaluation of `mrozikCounterexamplePhi` on `(k, s)` for $s > 0$. -/
@[simp, grind =]
theorem coe_mrozikCounterexamplePhi_plStarRay (k : ℕ) (s : unitInterval)
    (hs : plStarRay k s ∈ plStarBaseᶜ) :
    (mrozikCounterexamplePhi ⟨plStarRay k s, hs⟩ : ℝ × unitInterval) =
      ((k : ℝ) * Real.sin (Real.pi / (s : ℝ)), s) :=
  Prod.ext (mrozikPhiFst_plStarRay k s hs) (plStarHeight_plStarRay k s)

/-- `mrozikCounterexamplePhi` is an $X$-$Y$-approaching map. -/
theorem isApproachingMap_mrozikCounterexamplePhi :
    IsApproachingMap plStarBase mrozikTargetSub mrozikCounterexamplePhi := by
  rw [isApproachingMap_iff]
  intro u x hx hu_lim
  rw [plStarBase_eq_range] at hx; rcases hx with ⟨k, rfl⟩
  have h0_lt : ((0 : unitInterval) : ℝ) < 1 := by simp
  have h_ev : ∀ᶠ n in atTop, (u n).1 ∈ plStarOpenRay k :=
    hu_lim.eventually ((isOpen_plStarOpenRay k).mem_nhds
      ((plStarRay_mem_plStarOpenRay_iff k k h0_lt).mpr rfl))
  obtain ⟨c, _, ns, hns, hc_lim⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).tendsto_subseq
      (x := fun n ↦ Real.sin (Real.pi / (u n).1.1.2))
      (fun n ↦ ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  refine ⟨((k : ℝ) * c, 0), by simp, ns, hns, (Prod.tendsto_iff _ _).2 ?_⟩
  constructor
  · refine (hc_lim.const_mul (k : ℝ)).congr'
      ((hns.tendsto_atTop.eventually h_ev).mono fun j hj ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [mem_plStarOpenRay_iff] at hj
    have hs : plStarRay k (plStarHeight (u (ns j)).1) ∈ plStarBaseᶜ := by
      rw [← hj.2]; exact (u (ns j)).2
    have heq : u (ns j) = ⟨plStarRay k (plStarHeight (u (ns j)).1), hs⟩ := Subtype.ext hj.2
    rw [heq, coe_mrozikCounterexamplePhi_plStarRay]; simp
  · have h0 : plStarHeight (plStarRay k 0) = 0 := plStarHeight_plStarRay k 0
    rw [← h0]
    exact plStarHeight.continuous.continuousAt.tendsto.comp (hu_lim.comp hns.tendsto_atTop)

/-! ### 3. Failure of Mrozik's Retraction to Be Approaching for Every Homotopy $H$ -/

private noncomputable def mrozikPeakScale (l : ℕ) : unitInterval :=
  ⟨2 / (4 * ((l : ℝ) + 1) + 1), by positivity, by rw [div_le_one (by positivity)]; linarith⟩

private lemma mrozikPeakScale_pos (l : ℕ) : 0 < (mrozikPeakScale l : ℝ) := by
  dsimp [mrozikPeakScale]; positivity

private lemma sin_pi_div_mrozikPeakScale (l : ℕ) :
    Real.sin (Real.pi / (mrozikPeakScale l : ℝ)) = 1 := by
  dsimp [mrozikPeakScale]
  have hid : Real.pi / (2 / (4 * ((l : ℝ) + 1) + 1)) =
      Real.pi / 2 + ((l + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; field_simp; ring
  rw [hid, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

private lemma inv_mrozikPeakScale (l : ℕ) :
    (mrozikPeakScale l : ℝ)⁻¹ = 2 * ((l : ℝ) + 1) + 1 / 2 := by
  dsimp [mrozikPeakScale]; field_simp; ring

private lemma tendsto_mrozikPeakScale :
    Tendsto (fun l : ℕ ↦ (mrozikPeakScale l : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun l ↦ (mrozikPeakScale_pos l).le) (fun l ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  dsimp [mrozikPeakScale]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) l]

private lemma exists_ray_oscillation_pair
    (H : C(PlStar × unitInterval, PlStar))
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ plStarBase) (k : ℕ) :
    ∃ (s t : unitInterval),
      0 < (s : ℝ) ∧ (s : ℝ) ≤ 1 / ((k : ℝ) + 2) ∧
      0 < (t : ℝ) ∧ (t : ℝ) ≤ 1 / ((k : ℝ) + 2) ∧
      Real.sin (Real.pi / (s : ℝ)) = 1 ∧
      H (plStarRay k s, t) ∈ plStarOpenRay k ∧
      (plStarHeight (H (plStarRay k s, t)) : ℝ) < 1 / ((k : ℝ) + 1) ∧
      Real.sin (Real.pi / (plStarHeight (H (plStarRay k s, t)) : ℝ)) = 0 := by
  let F : C(unitInterval × unitInterval, PlStar) :=
    H.comp ((plStarRay k).prodMap (ContinuousMap.id unitInterval))
  let W : Set PlStar :=
    plStarOpenRay k ∩ { p : PlStar | (plStarHeight p : ℝ) < 1 / ((k : ℝ) + 1) }
  have hW_open : IsOpen W := (isOpen_plStarOpenRay k).inter
    (isOpen_lt (continuous_subtype_val.comp plStarHeight.continuous) continuous_const)
  have hF0_eq : F (0, 0) = plStarRay k 0 := hH₀ (plStarRay k 0)
  have hF0 : F (0, 0) ∈ W := by
    rw [mem_inter_iff, hF0_eq]
    have h0_lt : ((0 : unitInterval) : ℝ) < 1 := by simp
    refine ⟨(plStarRay_mem_plStarOpenRay_iff k k h0_lt).mpr rfl, ?_⟩
    change (plStarHeight (plStarRay k 0) : ℝ) < 1 / ((k : ℝ) + 1)
    rw [plStarHeight_plStarRay, Icc.coe_zero]; positivity
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp ((hW_open.preimage F.continuous).mem_nhds hF0)
  let δ : ℝ := min (ε / 2) (1 / ((k : ℝ) + 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (by positivity)
  have hδ_le_inv : δ ≤ 1 / ((k : ℝ) + 2) := min_le_right _ _
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt hδ_le_inv
    ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  let δI : unitInterval := ⟨δ, hδ_pos.le, hδ_lt_one.le⟩
  have h_in_W : ∀ s t : unitInterval, (s : ℝ) ≤ δ → (t : ℝ) ≤ δ → F (s, t) ∈ W := by
    intro s t hs ht; apply hball; rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist s (0 : unitInterval) < ε := by
      change |(s : ℝ) - 0| < ε; rw [sub_zero, abs_of_nonneg s.2.1]
      exact lt_of_le_of_lt (hs.trans (min_le_left _ _)) (half_lt_self hε_pos)
    have h2 : dist t (0 : unitInterval) < ε := by
      change |(t : ℝ) - 0| < ε; rw [sub_zero, abs_of_nonneg t.2.1]
      exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (half_lt_self hε_pos)
    exact max_lt h1 h2
  have h_height_pos : ∀ s t : unitInterval, 0 < (s : ℝ) →
      0 < (plStarHeight (F (s, t)) : ℝ) := by
    intro s t hs; by_cases ht : (t : ℝ) = 0
    · have ht0 : t = 0 := Subtype.ext ht; subst ht0
      change 0 < (plStarHeight (H (plStarRay k s, 0)) : ℝ); simpa [hH₀] using hs
    · exact lt_of_le_of_ne (plStarHeight (F (s, t))).2.1
        (Ne.symm (hH_pos (plStarRay k s) t (lt_of_le_of_ne t.2.1 (Ne.symm ht))))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    (tendsto_mrozikPeakScale.eventually (ge_mem_nhds hδ_pos))
  have hex : ∃ (l : ℕ), L₀ ≤ l ∧ ∃ (t : unitInterval), (t : ℝ) ≤ δ ∧
      Real.sin (Real.pi / (plStarHeight (F (mrozikPeakScale l, t)) : ℝ)) = 0 := by
    by_contra hnone; push Not at hnone
    have h_small : ∀ n : ℕ, (plStarHeight (F (mrozikPeakScale (n + L₀), δI)) : ℝ) <
        1 / (2 * (((n + L₀ : ℕ) : ℝ) + 1)) := by
      intro n; let l : ℕ := n + L₀
      let g : ℝ → ℝ := fun τ ↦
        (plStarHeight (F (mrozikPeakScale l, projIcc 0 1 zero_le_one τ)) : ℝ)⁻¹
      have hg_cont : ContinuousOn g (Icc 0 δ) :=
        (continuous_subtype_val.comp (plStarHeight.continuous.comp
          (F.continuous.comp (continuous_const.prodMk continuous_projIcc)))).continuousOn.inv₀
          fun τ _ ↦ ne_of_gt (h_height_pos (mrozikPeakScale l) _ (mrozikPeakScale_pos l))
      have hg0 : g 0 = 2 * ((l : ℝ) + 1) + 1 / 2 := by
        have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) :=
          projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩
        change (plStarHeight (H (plStarRay k (mrozikPeakScale l),
          projIcc 0 1 zero_le_one 0)) : ℝ)⁻¹ = _
        rw [hp0, hH₀, plStarHeight_plStarRay, inv_mrozikPeakScale]
      have hgδ_gt : 2 * ((l : ℝ) + 1) < g δ := by
        by_contra hle; push Not at hle
        obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc' hδ_pos.le hg_cont ⟨hle, by linarith [hg0]⟩
        let tτ : unitInterval := ⟨τ, hτ.1, hτ.2.trans hδ_lt_one.le⟩
        have hproj : projIcc (0 : ℝ) 1 zero_le_one τ = tτ :=
          projIcc_of_mem zero_le_one ⟨hτ.1, hτ.2.trans hδ_lt_one.le⟩
        have hgτ' : (plStarHeight (F (mrozikPeakScale l, tτ)) : ℝ)⁻¹ = 2 * ((l : ℝ) + 1) := by
          simpa [g, hproj] using hgτ
        have hinv : Real.pi / (plStarHeight (F (mrozikPeakScale l, tτ)) : ℝ) =
            ((2 * (l + 1) : ℕ) : ℝ) * Real.pi := by
          rw [div_eq_mul_inv, mul_comm, hgτ']; push_cast; ring
        exact hnone l (Nat.le_add_left L₀ n) tτ hτ.2 (by rw [hinv, Real.sin_nat_mul_pi])
      have hpδ : projIcc (0 : ℝ) 1 zero_le_one δ = δI :=
        projIcc_of_mem zero_le_one ⟨hδ_pos.le, hδ_lt_one.le⟩
      have hpos_h := h_height_pos (mrozikPeakScale l) δI (mrozikPeakScale_pos l)
      have hgδ_eq : g δ = 1 / (plStarHeight (F (mrozikPeakScale l, δI)) : ℝ) := by
        simp [g, hpδ, one_div]
      rw [hgδ_eq, lt_div_iff₀ hpos_h] at hgδ_gt
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    have hub : Tendsto (fun n : ℕ ↦ 1 / (2 * (((n + L₀ : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) L₀]
    have hlim_zero := squeeze_zero (fun _ ↦ (plStarHeight _).2.1) (fun n ↦ (h_small n).le) hub
    have hs_sub : Tendsto (fun n : ℕ ↦ mrozikPeakScale (n + L₀)) atTop (𝓝 (0 : unitInterval)) :=
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
        (tendsto_mrozikPeakScale.comp (tendsto_add_atTop_nat L₀))
    have hlim_cont : Tendsto (fun n : ℕ ↦
        (plStarHeight (F (mrozikPeakScale (n + L₀), δI)) : ℝ)) atTop
        (𝓝 (plStarHeight (F (0, δI)) : ℝ)) :=
      (continuous_subtype_val.comp (plStarHeight.continuous.comp
        F.continuous)).continuousAt.tendsto.comp (hs_sub.prodMk_nhds tendsto_const_nhds)
    exact hH_pos (plStarRay k 0) δI hδ_pos (tendsto_nhds_unique hlim_cont hlim_zero)
  obtain ⟨l, hl, t, ht_le, hsin_t⟩ := hex
  have hs_le_δ : (mrozikPeakScale l : ℝ) ≤ δ := hL₀ l hl
  have ht_pos : 0 < (t : ℝ) := by
    refine lt_of_le_of_ne t.2.1 fun ht0 ↦ ?_
    have ht_eq : t = 0 := Subtype.ext ht0.symm; subst ht_eq
    have h1 : Real.sin (Real.pi / (plStarHeight (F (mrozikPeakScale l, 0)) : ℝ)) = 1 := by
      change Real.sin (Real.pi / (plStarHeight (H (plStarRay k (mrozikPeakScale l), 0)) : ℝ)) = 1
      simpa [hH₀] using sin_pi_div_mrozikPeakScale l
    linarith
  have hFW := h_in_W (mrozikPeakScale l) t hs_le_δ ht_le
  exact ⟨mrozikPeakScale l, t, mrozikPeakScale_pos l, hs_le_δ.trans hδ_le_inv, ht_pos,
    ht_le.trans hδ_le_inv, sin_pi_div_mrozikPeakScale l, hFW.1, hFW.2, hsin_t⟩

private lemma tendsto_zero_of_le_inv_add_two {f : ℕ → ℝ} (h0 : ∀ k, 0 ≤ f k)
    (hle : ∀ k, f k ≤ 1 / ((k : ℝ) + 2)) : Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero h0 hle (squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- **Zemlyanoy's noncompact sequence theorem**: for **every** homotopy
$H : M \times [0, 1] \to M$ on `PlStar` satisfying $H_0 = \mathrm{id}_M$ and
$H(M \times (0, 1]) \subseteq M \setminus X$, there exists a sequence
$z_k \in D(\varphi, H) \setminus C(\varphi, H)$ converging in $D(\varphi, H)$ to
$\mathrm{right}(0, 0) \in C(\varphi, H)$ whose Mrozik retraction image is $(k, s_k)$ with
$s_k \to 0$ and therefore admits neither a cluster point nor a convergent subsequence in
$N = \mathbb{R} \times [0, 1]$. -/
theorem exists_seq_mrozikCounterexample_tendsto_no_clusterPt
    (H : C(PlStar × unitInterval, PlStar))
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ plStarBase) :
    ∃ (mSeq : ℕ → ↥(plStarBaseᶜ)) (tSeq : ℕ → Ioo (0 : ℝ) 1),
      let zSeq : ℕ → ↥((mrozikSubSet mrozikCounterexamplePhi H hH_pos)ᶜ) := fun k ↦
        mrozikComplMid mrozikCounterexamplePhi H hH_pos (mSeq k) (tSeq k)
      mrozikRight mrozikCounterexamplePhi H hH_pos (0, 0) ∈
        mrozikSubSet mrozikCounterexamplePhi H hH_pos ∧
      Tendsto (fun k ↦ (zSeq k : MrozikAmbientCylinder mrozikCounterexamplePhi H hH_pos))
        atTop (𝓝 (mrozikRight mrozikCounterexamplePhi H hH_pos (0, 0))) ∧
      (∀ k, (mrozikRetractionFun mrozikCounterexamplePhi H hH_pos (zSeq k) :
        ℝ × unitInterval).1 = (k : ℝ)) ∧
      Tendsto (fun k ↦ ((mrozikRetractionFun mrozikCounterexamplePhi H hH_pos (zSeq k) :
        ℝ × unitInterval).2 : ℝ)) atTop (𝓝 0) ∧
      (∀ q : ℝ × unitInterval, ¬ MapClusterPt q atTop
        (fun k ↦ (mrozikRetractionFun mrozikCounterexamplePhi H hH_pos (zSeq k) :
          ℝ × unitInterval))) ∧
      ¬ ∃ (q : ℝ × unitInterval) (ns : ℕ → ℕ), StrictMono ns ∧
          Tendsto (fun j ↦ (mrozikRetractionFun mrozikCounterexamplePhi H hH_pos (zSeq (ns j)) :
            ℝ × unitInterval)) atTop (𝓝 q) := by
  choose sSeq tUnit hs_pos hs_le ht_pos ht_le hsin_s hH_ray hH_lt hsin_H using
    exists_ray_oscillation_pair H hH₀ hH_pos
  have ht_lt_one : ∀ k : ℕ, (tUnit k : ℝ) < 1 := fun k ↦ lt_of_le_of_lt (ht_le k)
    ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  let mSeq : ℕ → ↥(plStarBaseᶜ) := fun k ↦
    ⟨plStarRay k (sSeq k), by
      rw [mem_compl_iff, plStarRay_mem_plStarBase_iff, Subtype.ext_iff]
      exact ne_of_gt (hs_pos k)⟩
  let tSeq : ℕ → Ioo (0 : ℝ) 1 := fun k ↦ ⟨(tUnit k : ℝ), ht_pos k, ht_lt_one k⟩
  refine ⟨mSeq, tSeq, ?_⟩; intro zSeq
  have hret_eq : ∀ k : ℕ,
      (mrozikRetractionFun mrozikCounterexamplePhi H hH_pos (zSeq k) : ℝ × unitInterval) =
        ((k : ℝ), sSeq k) := fun k ↦ by
    simp [zSeq, mSeq, coe_mrozikCounterexamplePhi_plStarRay, hsin_s k]
  have hs_tendsto := tendsto_zero_of_le_inv_add_two (fun k ↦ (hs_pos k).le) hs_le
  have ht_tendsto := tendsto_zero_of_le_inv_add_two (fun k ↦ (ht_pos k).le) ht_le
  have hz_tendsto : Tendsto
      (fun k ↦ (zSeq k : MrozikAmbientCylinder mrozikCounterexamplePhi H hH_pos))
      atTop (𝓝 (mrozikRight mrozikCounterexamplePhi H hH_pos (0, 0))) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, coe_mrozikRight,
      MetrizableJoin.tendsto_right_iff_seq]
    refine ⟨by simpa only [zSeq, tSeq, Function.comp_apply, coe_mrozikComplMid, coe_mrozikMid,
        MetrizableJoin.coord_mid, coe_mrozikToJoinCoord] using
      (by simpa using (ht_tendsto.const_mul 2).sub_const 1 :
        Tendsto (fun k ↦ 2 * (tUnit k : ℝ) - 1) atTop (𝓝 (-1))), ?_⟩
    rw [Prod.tendsto_iff]
    have hphi_H : ∀ k : ℕ,
        (mrozikCounterexamplePhi ⟨H (plStarRay k (sSeq k), tUnit k),
          hH_pos _ (tUnit k) (ht_pos k)⟩ : ℝ × unitInterval) =
          (0, plStarHeight (H (plStarRay k (sSeq k), tUnit k))) := by
      intro k; have hray_eq := (mem_plStarOpenRay_iff k _).mp (hH_ray k)
      have hnot_base : plStarRay k (plStarHeight (H (plStarRay k (sSeq k), tUnit k))) ∈
          plStarBaseᶜ := by rw [← hray_eq.2]; exact hH_pos _ (tUnit k) (ht_pos k)
      have hsub_eq : (⟨H (plStarRay k (sSeq k), tUnit k),
          hH_pos _ (tUnit k) (ht_pos k)⟩ : ↥(plStarBaseᶜ)) =
          ⟨plStarRay k (plStarHeight (H (plStarRay k (sSeq k), tUnit k))), hnot_base⟩ :=
        Subtype.ext hray_eq.2
      rw [hsub_eq, coe_mrozikCounterexamplePhi_plStarRay, hsin_H k, mul_zero]
    refine ⟨tendsto_const_nhds.congr fun k ↦ ?_,
      Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr ?_⟩
    · simpa [zSeq, mSeq, tSeq, MetrizableJoin.rightProj_mid] using
        (congrArg Prod.fst (hphi_H k)).symm
    · refine (squeeze_zero (fun _ ↦ (plStarHeight _).2.1) (fun k ↦ (hH_lt k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat).congr fun k ↦ ?_
      simpa [zSeq, mSeq, tSeq, MetrizableJoin.rightProj_mid] using
        (congrArg (fun p : ℝ × unitInterval ↦ (p.2 : ℝ)) (hphi_H k)).symm
  have hno_subseq : ¬ ∃ (q : ℝ × unitInterval) (ns : ℕ → ℕ), StrictMono ns ∧
      Tendsto (fun j ↦ (mrozikRetractionFun mrozikCounterexamplePhi H hH_pos (zSeq (ns j)) :
        ℝ × unitInterval)) atTop (𝓝 q) := by
    rintro ⟨q, ns, hns, hq_lim⟩
    have hfst_lim : Tendsto (fun j ↦ (ns j : ℝ)) atTop (𝓝 q.1) :=
      (continuous_fst.continuousAt.tendsto.comp hq_lim).congr fun j ↦ by
        dsimp only [Function.comp_apply]; rw [hret_eq (ns j)]
    have hlt_ev := hfst_lim.eventually (gt_mem_nhds (by linarith : q.1 < q.1 + 1))
    have hgt_ev := (tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop).eventually
      (Filter.eventually_gt_atTop (q.1 + 1))
    obtain ⟨_, hJ₁, hJ₂⟩ := (hlt_ev.and hgt_ev).exists
    dsimp only [Function.comp_apply] at hJ₂; linarith
  have hno_cluster : ∀ q : ℝ × unitInterval, ¬ MapClusterPt q atTop
      (fun k ↦ (mrozikRetractionFun mrozikCounterexamplePhi H hH_pos (zSeq k) :
        ℝ × unitInterval)) := fun q hcl ↦
    let ⟨ns, hns, hsub⟩ := hcl.tendsto_subseq; hno_subseq ⟨q, ns, hns, hsub⟩
  exact ⟨by simp, hz_tendsto, fun k ↦ by rw [hret_eq k],
    hs_tendsto.congr (fun k ↦ by rw [hret_eq k]), hno_cluster, hno_subseq⟩

/-- **Mrozik cylinder counterexample**: for **every** homotopy $H : M \times [0, 1] \to M$ on
`PlStar` with $H_0 = \mathrm{id}_M$ and $H(M \times (0, 1]) \subseteq M \setminus X$, no
continuous map $r : D(\varphi, H) \setminus C(\varphi, H) \to N \setminus Y$ sending interior
cylinder points $(m, s)$ to $\varphi(m)$ can be $C(\varphi, H)$-$Y$-approaching. -/
theorem mrozik_counterexample_not_approaching
    (H : C(PlStar × unitInterval, PlStar))
    (hH₀ : ∀ m, H (m, 0) = m)
    (hH_pos : ∀ m (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ plStarBase) :
    ¬ ∃ r : C(↥((mrozikSubSet mrozikCounterexamplePhi H hH_pos)ᶜ), ↥(mrozikTargetSubᶜ)),
        (∀ (m : ↥(plStarBaseᶜ)) (s : Ioo (0 : ℝ) 1),
          r (mrozikComplMid mrozikCounterexamplePhi H hH_pos m s) =
            mrozikCounterexamplePhi m) ∧
        IsApproachingMap (mrozikSubSet mrozikCounterexamplePhi H hH_pos) mrozikTargetSub r := by
  rintro ⟨r, hr_mid, hr_appr⟩
  obtain ⟨mSeq, tSeq, h0_mem, hz_lim, _, _, _, hno_sub⟩ :=
    exists_seq_mrozikCounterexample_tendsto_no_clusterPt H hH₀ hH_pos
  obtain ⟨y, _, ns, hns, hy_lim⟩ := (isApproachingMap_iff _ _ _).mp hr_appr
    (fun k ↦ mrozikComplMid mrozikCounterexamplePhi H hH_pos (mSeq k) (tSeq k))
    (mrozikRight mrozikCounterexamplePhi H hH_pos (0, 0)) h0_mem hz_lim
  exact hno_sub ⟨y, ns, hns, hy_lim.congr fun j ↦
    congrArg Subtype.val ((hr_mid _ _).trans (mrozikRetractionFun_complMid _ _ _ _ _).symm)⟩

end Papers.arxiv_2311_11624

end
