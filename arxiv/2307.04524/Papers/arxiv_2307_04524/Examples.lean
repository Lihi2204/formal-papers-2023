module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ovidiu Popescu, Cristina Maria Pacurar,
   "Some remarks on expansive mappings in metric spaces", arXiv:2307.04524,
   https://arxiv.org/abs/2307.04524, DOI: https://doi.org/10.37193/CJM.2024.03.11. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Expansive
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Illustrative Examples for Generalized $(\varphi, \eta)$-Expansive Fixed-Point Theory

This module formalizes the two illustrative examples from Ovidiu Popescu and Cristina Maria
Păcurar, *Some remarks on expansive mappings in metric spaces* (`arXiv:2307.04524`):

1. An ultrametric ordered space $Y = \{1 / (r + 1) \mid r \in \mathbb{N} \cup \{0\}\} \cup \{0\}$
   supporting a continuous surjective ordered $(\varphi, \eta)$-expansive mapping $U$ with monotone
   right inverse $U^*$ that is not Wang $q$-expansive for any $q > 1$.
2. A weakly compatible pair $(U, V)$ on $[0, 1]$ with $U(x) = x / 4$, $V(x) = x / 12$, and control
   function $\theta(t) = e^t \notin \Theta$ admitting the unique common fixed point $0$.

## Main declarations

- `Ex1Space`, `ex1Zero`, `ex1One`, `ex1Inv`: the discrete-plus-accumulation-point carrier space,
  endowed with its ultrametric `MetricSpace`, `CompleteSpace`, `PartialOrder`, and
  `IsRegularOrderedSpace` instances.
- `ex1U`, `ex1UStar`, `ex1Phi`: the self-map, monotone right inverse, and double-exponential
  control function $\varphi(t) = \exp(\exp(-1 / t))$.
- `isOrderedPhiExpansiveWith_ex1U`, `isOrderedPhiExpansive_ex1U`, `not_isExpansiveWith_ex1U`:
  verification of ordered $(\varphi, \eta)$-expansiveness for $1 < \eta < e$ and failure of Wang
  $q$-expansiveness for every $q > 1$.
- `ex1U_not_unique_fixedPt`, `not_existsUnique_fixedPt_ex1U`: explicit witnesses `ex1Zero` and
  `ex1One` showing that `ex1U` has multiple fixed points.
- `Ex2Space`, `ex2Zero`, `ex2U`, `ex2V`, `ex2Theta`: the interval $[0, 1]$ with $U(x) = x / 4$,
  $V(x) = x / 12$, and $\theta(t) = e^t$.
- `range_ex2V_subset_range_ex2U`, `isComplete_range_ex2U`, `weaklyCompatible_ex2U_ex2V`,
  `not_isJleliSametTheta_ex2Theta`, `isPhiExpansiveWrtWith_ex2U_ex2V`,
  `ex2_unique_commonFixedPt`: verification of the relative $(\varphi, \eta)$-expansive common
  fixed-point hypotheses for $1 < \eta < 3$ and uniqueness of the common fixed point `ex2Zero`.

## Source correspondence

- `main.tex`, Example 2.1 (lines 255–290): `Ex1Space`, `ex1U`, `ex1UStar`, `ex1Phi`,
  `isOrderedPhiExpansiveWith_ex1U`, `not_isExpansiveWith_ex1U`, `ex1U_not_unique_fixedPt`.
- `main.tex`, Example 2.2 (lines 428–433): `Ex2Space`, `ex2U`, `ex2V`, `ex2Theta`,
  `range_ex2V_subset_range_ex2U`, `isComplete_range_ex2U`, `weaklyCompatible_ex2U_ex2V`,
  `not_isJleliSametTheta_ex2Theta`, `isPhiExpansiveWrtWith_ex2U_ex2V`,
  `ex2_unique_commonFixedPt`.
-/

@[expose] public section

namespace Papers.arxiv_2307_04524

section Example1

open Filter Set
open scoped Topology

/-- Underlying carrier set $\{0\} \cup \{1 / (r + 1) \mid r \in \mathbb{N}\}$ in $\mathbb{R}$. -/
def Ex1Space : Type :=
  {x : ℝ // x = 0 ∨ ∃ r : ℕ, x = 1 / ((r : ℝ) + 1)}

/-- Extensionality for `Ex1Space`. -/
@[ext]
lemma Ex1Space.ext {x y : Ex1Space} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Decidable equality on `Ex1Space` inherited from `ℝ`. -/
noncomputable instance instDecidableEqEx1Space : DecidableEq Ex1Space :=
  fun x y ↦ decidable_of_iff (x.1 = y.1) Ex1Space.ext_iff.symm

/-- The point $0 \in \mathrm{Ex1Space}$. -/
def ex1Zero : Ex1Space :=
  ⟨0, Or.inl rfl⟩

/-- `Ex1Space` is nonempty, witnessed by `ex1Zero`. -/
instance instNonemptyEx1Space : Nonempty Ex1Space :=
  ⟨ex1Zero⟩

/-- The point $1 \in \mathrm{Ex1Space}$. -/
noncomputable def ex1One : Ex1Space :=
  ⟨1, Or.inr ⟨0, by norm_num⟩⟩

/-- The unit fraction $1 / (r + 1) \in \mathrm{Ex1Space}$ for $r \in \mathbb{N}$. -/
noncomputable def ex1Inv (r : ℕ) : Ex1Space :=
  ⟨1 / ((r : ℝ) + 1), Or.inr ⟨r, rfl⟩⟩

/-- Real value of `ex1Zero`. -/
@[simp]
lemma ex1Zero_val : ex1Zero.1 = 0 :=
  rfl

/-- Real value of `ex1One`. -/
@[simp]
lemma ex1One_val : ex1One.1 = 1 :=
  rfl

/-- Real value of `ex1Inv r`. -/
@[simp]
lemma ex1Inv_val (r : ℕ) : (ex1Inv r).1 = 1 / ((r : ℝ) + 1) :=
  rfl

/-- `ex1Inv 0` coincides with `ex1One`. -/
@[simp]
lemma ex1Inv_zero : ex1Inv 0 = ex1One := by
  ext
  norm_num

/-- Every element of `Ex1Space` has nonnegative real coordinate. -/
lemma ex1Space_nonneg (x : Ex1Space) : 0 ≤ x.1 := by
  rcases x.2 with h0 | ⟨r, hr⟩
  · exact h0.ge
  · rw [hr]
    positivity

/-- Every element of `Ex1Space` has real coordinate at most $1$. -/
lemma ex1Space_le_one (x : Ex1Space) : x.1 ≤ 1 := by
  rcases x.2 with h0 | ⟨r, hr⟩
  · linarith
  · rw [hr]
    have hden : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    exact div_le_one_of_le₀ hden (by positivity)

/-- Every element of `Ex1Space` is either `ex1Zero` or `ex1Inv r` for some $r \in \mathbb{N}$. -/
lemma ex1Space_cases (x : Ex1Space) : x = ex1Zero ∨ ∃ r : ℕ, x = ex1Inv r := by
  rcases x.2 with h0 | ⟨r, hr⟩
  · exact Or.inl (Ex1Space.ext h0)
  · exact Or.inr ⟨r, Ex1Space.ext hr⟩

/-- `ex1Inv` is injective. -/
lemma ex1Inv_injective : Function.Injective ex1Inv := by
  intro m n h
  have hv : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val h
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : (m : ℝ) = (n : ℝ) := by
    have hmul := (div_eq_div_iff hm.ne' hn.ne').mp hv
    linarith
  exact Nat.cast_injective hcast

/-- Equality characterization for `ex1Inv`. -/
@[simp]
lemma ex1Inv_inj {m n : ℕ} : ex1Inv m = ex1Inv n ↔ m = n :=
  ex1Inv_injective.eq_iff

/-- `ex1Zero` is distinct from `ex1One`. -/
@[simp]
lemma ex1Zero_ne_ex1One : ex1Zero ≠ ex1One := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num at hv

/-- `ex1One` is distinct from `ex1Zero`. -/
@[simp]
lemma ex1One_ne_ex1Zero : ex1One ≠ ex1Zero :=
  ex1Zero_ne_ex1One.symm

/-- `ex1Zero` is distinct from `ex1Inv r` for every $r \in \mathbb{N}$. -/
@[simp]
lemma ex1Zero_ne_ex1Inv (r : ℕ) : ex1Zero ≠ ex1Inv r := by
  intro h
  have hv := congrArg Subtype.val h
  simp only [ex1Zero_val, ex1Inv_val] at hv
  have hpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
  linarith

/-- `ex1Inv r` is distinct from `ex1Zero` for every $r \in \mathbb{N}$. -/
@[simp]
lemma ex1Inv_ne_ex1Zero (r : ℕ) : ex1Inv r ≠ ex1Zero :=
  (ex1Zero_ne_ex1Inv r).symm

/-- Monotonicity of the real coordinates of `ex1Inv` with reversed index order. -/
lemma ex1Inv_val_lt_iff {m n : ℕ} : (ex1Inv m).1 < (ex1Inv n).1 ↔ n < m := by
  simp only [ex1Inv_val]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [one_div_lt_one_div hm hn]
  constructor
  · intro h
    exact (Nat.cast_lt (α := ℝ)).mp (by linarith)
  · intro h
    have hc : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h
    linarith

/-- The ultrametric space structure on `Ex1Space` with distance
$d(x, y) = \max(x, y)$ for $x \neq y$. -/
noncomputable instance instMetricSpaceEx1Space : MetricSpace Ex1Space where
  dist x y := if x = y then 0 else max x.1 y.1
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · subst h
      simp
    · simp [h, Ne.symm h, max_comm]
  dist_triangle x y z := by
    have hnn : ∀ u v : Ex1Space, 0 ≤ if u = v then 0 else max u.1 v.1 := fun u v ↦ by
      by_cases huv : u = v
      · simp [huv]
      · simp [huv, le_max_of_le_left (ex1Space_nonneg u)]
    have hultra :
        (if x = z then 0 else max x.1 z.1) ≤
          max (if x = y then 0 else max x.1 y.1) (if y = z then 0 else max y.1 z.1) := by
      by_cases hxz : x = z
      · subst hxz
        simp only [↓reduceIte]
        exact le_max_of_le_left (hnn x y)
      · by_cases hxy : x = y
        · subst hxy
          simp only [hxz, ↓reduceIte]
          exact le_max_right _ _
        · by_cases hyz : y = z
          · subst hyz
            simp only [hxz, ↓reduceIte]
            exact le_max_left _ _
          · simp only [hxz, hxy, hyz, ↓reduceIte]
            exact max_le (le_max_of_le_left (le_max_left _ _))
              (le_max_of_le_right (le_max_right _ _))
    exact hultra.trans
      (max_le (le_add_of_nonneg_right (hnn y z)) (le_add_of_nonneg_left (hnn x y)))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h
    have hx0 : x.1 ≤ 0 := (le_max_left x.1 y.1).trans_eq h
    have hy0 : y.1 ≤ 0 := (le_max_right x.1 y.1).trans_eq h
    exact hne (Ex1Space.ext ((le_antisymm hx0 (ex1Space_nonneg x)).trans
      (le_antisymm hy0 (ex1Space_nonneg y)).symm))

/-- Unfolding formula for distance in `Ex1Space`. -/
lemma ex1Space_dist_def (x y : Ex1Space) :
    dist x y = if x = y then 0 else max x.1 y.1 :=
  rfl

/-- Distance between distinct points in `Ex1Space`. -/
lemma ex1Space_dist_of_ne {x y : Ex1Space} (hne : x ≠ y) :
    dist x y = max x.1 y.1 := by
  rw [ex1Space_dist_def]
  simp only [hne, ↓reduceIte]

/-- Distance from `ex1Zero` on the left equals the real coordinate. -/
@[simp]
lemma dist_ex1Zero_left (x : Ex1Space) : dist ex1Zero x = x.1 := by
  by_cases h : ex1Zero = x
  · rw [← h, dist_self, ex1Zero_val]
  · rw [ex1Space_dist_of_ne h, ex1Zero_val, max_eq_right (ex1Space_nonneg x)]

/-- Distance to `ex1Zero` on the right equals the real coordinate. -/
@[simp]
lemma dist_ex1Zero_right (x : Ex1Space) : dist x ex1Zero = x.1 := by
  rw [dist_comm, dist_ex1Zero_left]

/-- Distance between distinct points `ex1Inv m` and `ex1Inv n` with $m < n$. -/
lemma dist_ex1Inv_of_lt {m n : ℕ} (hmn : m < n) :
    dist (ex1Inv m) (ex1Inv n) = 1 / ((m : ℝ) + 1) := by
  have hne : ex1Inv m ≠ ex1Inv n := fun h ↦ hmn.ne (ex1Inv_inj.mp h)
  rw [ex1Space_dist_of_ne hne, max_eq_left (ex1Inv_val_lt_iff.mpr hmn).le, ex1Inv_val]

/-- Every Cauchy sequence in `Ex1Space` is either eventually constant or converges to
`ex1Zero`, so `Ex1Space` is complete. -/
noncomputable instance instCompleteSpaceEx1Space : CompleteSpace Ex1Space := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  by_cases hzero : Tendsto (fun n ↦ (x n).1) atTop (nhds 0)
  · refine ⟨ex1Zero, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    simpa only [dist_ex1Zero_right] using hzero
  · rw [Metric.tendsto_atTop] at hzero
    push Not at hzero
    obtain ⟨ε, hε, hfreq⟩ := hzero
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hx ε hε
    obtain ⟨n₀, hn₀, hxn₀⟩ := hfreq M
    have hge : ε ≤ (x n₀).1 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ex1Space_nonneg (x n₀))] using hxn₀
    refine ⟨x n₀, tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ ?_⟩
    by_contra hne
    have hlt : dist (x m) (x n₀) < ε := hM m hm n₀ hn₀
    rw [ex1Space_dist_of_ne hne] at hlt
    exact absurd hlt (not_lt.mpr (hge.trans (le_max_right _ _)))

/-- The partial order on `Ex1Space`: $x \le z \iff x = z \lor (x < z < 1)$. -/
instance instPartialOrderEx1Space : PartialOrder Ex1Space where
  le x z := x = z ∨ (x.1 < z.1 ∧ z.1 < 1)
  lt x z := x.1 < z.1 ∧ z.1 < 1
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hxy1, hy1⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hyz1, hz1⟩
      · exact Or.inr ⟨hxy1, hy1⟩
      · exact Or.inr ⟨hxy1.trans hyz1, hz1⟩
  lt_iff_le_not_ge x z := by
    constructor
    · rintro ⟨hxz, hz1⟩
      refine ⟨Or.inr ⟨hxz, hz1⟩, fun hzx ↦ ?_⟩
      rcases hzx with rfl | ⟨hzx, _⟩
      · exact lt_irrefl _ hxz
      · exact lt_asymm hxz hzx
    · rintro ⟨hxz, hzx⟩
      rcases hxz with rfl | ⟨h1, h2⟩
      · exact False.elim (hzx (Or.inl rfl))
      · exact ⟨h1, h2⟩
  le_antisymm x z hxz hzx := by
    rcases hxz with rfl | ⟨hxz1, _⟩
    · rfl
    · rcases hzx with rfl | ⟨hzx1, _⟩
      · rfl
      · exact False.elim (lt_asymm hxz1 hzx1)

/-- Unfolding identity for the partial order on `Ex1Space`. -/
lemma ex1Space_le_def (x z : Ex1Space) :
    (x ≤ z) = (x = z ∨ (x.1 < z.1 ∧ z.1 < 1)) :=
  rfl

/-- Characterization of the partial order on `Ex1Space`. -/
@[grind =]
lemma ex1Space_le_iff (x z : Ex1Space) :
    x ≤ z ↔ x = z ∨ (x.1 < z.1 ∧ z.1 < 1) :=
  Iff.rfl

private lemma val_le_val_of_le {x z : Ex1Space} (h : x ≤ z) : x.1 ≤ z.1 := by
  rcases h with rfl | ⟨hlt, _⟩
  · exact le_rfl
  · exact hlt.le

/-- `Ex1Space` is a regular ordered metric space: every monotone convergent sequence is bounded
above by its limit. -/
instance instIsRegularOrderedSpaceEx1Space : IsRegularOrderedSpace Ex1Space where
  le_of_monotone_tendsto {x a} hmono htend n := by
    by_cases ha : a = ex1Zero
    · subst ha
      have ht_val : Tendsto (fun k ↦ (x k).1) atTop (nhds 0) := by
        simpa only [dist_ex1Zero_right] using tendsto_iff_dist_tendsto_zero.mp htend
      have hmono_val : Monotone (fun k ↦ (x k).1) := fun _ _ hkl ↦ val_le_val_of_le (hmono hkl)
      have hle0 : (x n).1 ≤ 0 :=
        ge_of_tendsto ht_val (eventually_atTop.mpr ⟨n, fun _ hk ↦ hmono_val hk⟩)
      have hxeq : x n = ex1Zero := Ex1Space.ext (le_antisymm hle0 (ex1Space_nonneg (x n)))
      rw [hxeq]
    · have ha_pos : 0 < a.1 :=
        lt_of_le_of_ne (ex1Space_nonneg a) fun h0 ↦ ha (Ex1Space.ext h0.symm)
      have hev : ∀ᶠ k in atTop, dist (x k) a < a.1 :=
        (tendsto_iff_dist_tendsto_zero.mp htend).eventually (gt_mem_nhds ha_pos)
      obtain ⟨N, hN⟩ := (hev.and (eventually_ge_atTop n)).exists
      have hxN : x N = a := by
        by_contra hne
        have hlt := hN.1
        rw [ex1Space_dist_of_ne hne] at hlt
        exact absurd hlt (not_lt.mpr (le_max_right _ _))
      exact hxN ▸ hmono hN.2

/-- The expansive-type self-map $U$ on `Ex1Space`: $U(0) = 0$, $U(1) = 1$, and
$U(1 / (r + 2)) = 1 / (r + 1)$ for $r \in \mathbb{N}$. -/
noncomputable def ex1U (x : Ex1Space) : Ex1Space :=
  if hx0 : x.1 = 0 then ex1Zero
  else if hx1 : x.1 = 1 then ex1One
  else ⟨x.1 / (1 - x.1), by
    rcases x.2 with h0 | ⟨k, hk⟩
    · exact False.elim (hx0 h0)
    · cases k with
      | zero =>
        exfalso
        apply hx1
        rw [hk]
        norm_num
      | succ r =>
        refine Or.inr ⟨r, ?_⟩
        rw [hk]
        have hden : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
        have hden' : (r : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        push_cast
        ring⟩

/-- Real coordinate of `ex1U x` when $x \notin \{0, 1\}$. -/
lemma ex1U_val_of_ne {x : Ex1Space} (hx0 : x.1 ≠ 0) (hx1 : x.1 ≠ 1) :
    (ex1U x).1 = x.1 / (1 - x.1) := by
  dsimp [ex1U]
  simp only [hx0, hx1, ↓reduceDIte]

/-- `ex1U` fixes `ex1Zero`. -/
@[simp]
lemma ex1U_ex1Zero : ex1U ex1Zero = ex1Zero := by
  ext
  dsimp [ex1U]
  simp

/-- `ex1U` fixes `ex1One`. -/
@[simp]
lemma ex1U_ex1One : ex1U ex1One = ex1One := by
  ext
  dsimp [ex1U]
  simp

/-- `ex1U` maps $1 / (r + 2)$ to $1 / (r + 1)$. -/
@[simp]
lemma ex1U_ex1Inv_succ (r : ℕ) : ex1U (ex1Inv (r + 1)) = ex1Inv r := by
  have hx0 : (ex1Inv (r + 1)).1 ≠ 0 := by
    rw [ex1Inv_val]
    positivity
  have hx1 : (ex1Inv (r + 1)).1 ≠ 1 := by
    rw [ex1Inv_val]
    have hgt : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) r]
    exact ne_of_lt ((div_lt_one (by positivity)).mpr hgt)
  ext
  rw [ex1U_val_of_ne hx0 hx1]
  simp only [ex1Inv_val, Nat.cast_add, Nat.cast_one]
  have hden : (r : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hden' : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The monotone right inverse $U^*$ of $U$ on `Ex1Space`: $U^*(0) = 0$ and
$U^*(1 / (r + 1)) = 1 / (r + 2)$ for $r \in \mathbb{N}$. -/
noncomputable def ex1UStar (x : Ex1Space) : Ex1Space :=
  ⟨x.1 / (1 + x.1), by
    rcases x.2 with h0 | ⟨r, hr⟩
    · exact Or.inl (by simp [h0])
    · refine Or.inr ⟨r + 1, ?_⟩
      rw [hr]
      have hden : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      push_cast
      ring⟩

/-- Real coordinate of `ex1UStar x`. -/
@[simp]
lemma ex1UStar_val (x : Ex1Space) : (ex1UStar x).1 = x.1 / (1 + x.1) :=
  rfl

/-- `ex1UStar` fixes `ex1Zero`. -/
@[simp]
lemma ex1UStar_ex1Zero : ex1UStar ex1Zero = ex1Zero := by
  ext
  simp

/-- `ex1UStar` maps $1 / (r + 1)$ to $1 / (r + 2)$. -/
@[simp]
lemma ex1UStar_ex1Inv (r : ℕ) : ex1UStar (ex1Inv r) = ex1Inv (r + 1) := by
  ext
  simp only [ex1UStar_val, ex1Inv_val, Nat.cast_add, Nat.cast_one]
  have hden : (r : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- `ex1UStar` is a right inverse of `ex1U`. -/
theorem ex1U_ex1UStar (x : Ex1Space) : ex1U (ex1UStar x) = x := by
  rcases ex1Space_cases x with rfl | ⟨r, rfl⟩
  · simp
  · simp

/-- `ex1U` is surjective. -/
theorem surjective_ex1U : Function.Surjective ex1U :=
  fun x ↦ ⟨ex1UStar x, ex1U_ex1UStar x⟩

/-- `ex1UStar` is monotone with respect to the partial order on `Ex1Space`. -/
theorem monotone_ex1UStar : Monotone ex1UStar := by
  intro x y hxy
  rcases hxy with rfl | ⟨hlt, _⟩
  · exact le_rfl
  · refine Or.inr ⟨?_, ?_⟩
    · have hx : 0 < 1 + x.1 := by linarith [ex1Space_nonneg x]
      have hy : 0 < 1 + y.1 := by linarith [ex1Space_nonneg y]
      simp only [ex1UStar_val]
      rw [div_lt_div_iff₀ hx hy]
      linarith
    · have hy : 0 < 1 + y.1 := by linarith [ex1Space_nonneg y]
      simp only [ex1UStar_val]
      rw [div_lt_one hy]
      linarith

/-- The starting point `ex1Zero` satisfies `ex1Zero ≤ ex1UStar ex1Zero`. -/
theorem ex1Zero_le_ex1UStar : ex1Zero ≤ ex1UStar ex1Zero := by
  simp

/-- `ex1U` is continuous on `Ex1Space`. -/
theorem continuous_ex1U : Continuous ex1U := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = ex1Zero
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) (ε / 2), lt_min (by norm_num) (half_pos hε), fun {y} hy ↦ ?_⟩
    simp only [dist_ex1Zero_right, ex1U_ex1Zero] at hy ⊢
    have hy_half : y.1 < 1 / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hy_eps : y.1 < ε / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    by_cases hy0 : y.1 = 0
    · have hy_eq : y = ex1Zero := Ex1Space.ext hy0
      simpa [hy_eq] using hε
    · have hy1 : y.1 ≠ 1 := by linarith
      rw [ex1U_val_of_ne hy0 hy1]
      have hden : 1 / 2 < 1 - y.1 := by linarith
      calc y.1 / (1 - y.1)
          < y.1 / (1 / 2) :=
            div_lt_div_of_pos_left (lt_of_le_of_ne (ex1Space_nonneg y) (Ne.symm hy0))
              (by norm_num) hden
        _ = 2 * y.1 := by ring
        _ < ε := by linarith
  · have hx_pos : 0 < x.1 :=
      lt_of_le_of_ne (ex1Space_nonneg x) fun h0 ↦ hx (Ex1Space.ext h0.symm)
    have hball : Metric.ball x x.1 = {x} := by
      ext y
      simp only [Metric.mem_ball, mem_singleton_iff]
      constructor
      · intro hy
        by_contra hne
        rw [ex1Space_dist_of_ne hne] at hy
        exact absurd hy (not_lt.mpr (le_max_right _ _))
      · rintro rfl
        simpa only [dist_self] using hx_pos
    have hmem : {x} ∈ nhds x := hball ▸ Metric.ball_mem_nhds x hx_pos
    exact ContinuousAt.congr_of_eventuallyEq continuousAt_const
      (Filter.eventually_of_mem hmem fun y hy ↦ by rw [mem_singleton_iff.mp hy])

/-- The control function $\varphi(t) = \exp(\exp(-1 / t))$. -/
noncomputable def ex1Phi (t : ℝ) : ℝ :=
  Real.exp (Real.exp (-1 / t))

/-- Unfolding identity for `ex1Phi`. -/
lemma ex1Phi_def (t : ℝ) : ex1Phi t = Real.exp (Real.exp (-1 / t)) :=
  rfl

/-- `ex1Phi t > 1` for every real $t$. -/
lemma one_lt_ex1Phi (t : ℝ) : 1 < ex1Phi t :=
  Real.one_lt_exp_iff.mpr (Real.exp_pos _)

/-- `ex1Phi` is nondecreasing on $(0, \infty)$. -/
lemma monotoneOn_ex1Phi : MonotoneOn ex1Phi (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hinv : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs0 hst
  have hneg : -1 / s ≤ -1 / t := by simpa only [neg_div, neg_le_neg_iff] using hinv
  exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hneg)

/-- For any $\eta \in (1, e)$, `ex1U` is ordered $(\varphi, \eta)$-expansive on `Ex1Space` with
$\varphi(t) = \exp(\exp(-1 / t))$. -/
theorem isOrderedPhiExpansiveWith_ex1U {η : ℝ} (hη1 : 1 < η) (hηe : η < Real.exp 1) :
    IsOrderedPhiExpansiveWith ex1Phi η ex1U := by
  refine ⟨fun t _ ↦ one_lt_ex1Phi t, monotoneOn_ex1Phi, hη1, fun x y hxy hpos hUpos ↦ ?_⟩
  have hxy_ne : x ≠ y := by
    rintro rfl
    simp at hpos
  rcases hxy with rfl | ⟨hlt_xy, hy_lt1⟩
  · exact False.elim (hxy_ne rfl)
  rcases ex1Space_cases y with rfl | ⟨k, rfl⟩
  · have hx0 := ex1Space_nonneg x
    simp only [ex1Zero_val] at hlt_xy
    linarith
  rcases k with _ | r
  · simp at hy_lt1
  have hdist_xy : dist x (ex1Inv (r + 1)) = 1 / ((r : ℝ) + 2) := by
    rw [ex1Space_dist_of_ne hxy_ne, max_eq_right hlt_xy.le, ex1Inv_val]
    push_cast
    ring_nf
  have hUx_lt : (ex1U x).1 < (ex1U (ex1Inv (r + 1))).1 := by
    rw [ex1U_ex1Inv_succ]
    rcases ex1Space_cases x with rfl | ⟨m, rfl⟩
    · simp only [ex1U_ex1Zero, ex1Zero_val, ex1Inv_val]
      positivity
    · have hm_gt : r + 1 < m := ex1Inv_val_lt_iff.mp hlt_xy
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      subst hm'
      rw [ex1U_ex1Inv_succ]
      exact ex1Inv_val_lt_iff.mpr (by omega)
  have hUx_ne : ex1U x ≠ ex1U (ex1Inv (r + 1)) := dist_pos.mp hUpos
  have hdist_U : dist (ex1U x) (ex1U (ex1Inv (r + 1))) = 1 / ((r : ℝ) + 1) := by
    rw [ex1Space_dist_of_ne hUx_ne, max_eq_right hUx_lt.le, ex1U_ex1Inv_succ, ex1Inv_val]
  rw [hdist_xy, hdist_U]
  simp only [ex1Phi, neg_div, one_div, inv_inv]
  rw [← Real.exp_mul]
  refine Real.exp_le_exp.mpr ?_
  calc Real.exp (-((r : ℝ) + 2)) * η
      ≤ Real.exp (-((r : ℝ) + 2)) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hηe.le (Real.exp_pos _).le
    _ = Real.exp (-((r : ℝ) + 2) + 1) := (Real.exp_add _ _).symm
    _ = Real.exp (-((r : ℝ) + 1)) := by ring_nf

/-- `ex1U` is ordered $\varphi$-expansive on `Ex1Space`. -/
theorem isOrderedPhiExpansive_ex1U : IsOrderedPhiExpansive ex1U := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  exact ⟨ex1Phi, (1 + Real.exp 1) / 2,
    isOrderedPhiExpansiveWith_ex1U (by linarith) (by linarith)⟩

/-- `ex1U` admits a fixed point on `Ex1Space` by the ordered $(\varphi, \eta)$-expansive
fixed-point theorem. -/
theorem exists_fixedPt_ex1U : ∃ p : Ex1Space, Function.IsFixedPt ex1U p :=
  isOrderedPhiExpansive_ex1U.exists_fixedPt ex1UStar ex1U_ex1UStar monotone_ex1UStar
    ex1Zero ex1Zero_le_ex1UStar (Or.inl continuous_ex1U)

/-- Exact distance ratio for `ex1U` on successive points `ex1Inv (r + 1)` and
`ex1Inv (r + 2)`. -/
theorem dist_ex1U_ex1Inv_div (r : ℕ) :
    dist (ex1U (ex1Inv (r + 1))) (ex1U (ex1Inv (r + 2))) /
      dist (ex1Inv (r + 1)) (ex1Inv (r + 2)) = ((r : ℝ) + 2) / ((r : ℝ) + 1) := by
  rw [ex1U_ex1Inv_succ, ex1U_ex1Inv_succ]
  rw [dist_ex1Inv_of_lt (Nat.lt_succ_self r), dist_ex1Inv_of_lt (Nat.lt_succ_self (r + 1))]
  have h1 : (r : ℝ) + 1 ≠ 0 := by positivity
  have h2 : ((r + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The expansion ratio on `ex1Inv (r + 1)` and `ex1Inv (r + 2)` converges to $1$. -/
theorem tendsto_dist_ex1U_ex1Inv_div :
    Tendsto
      (fun r : ℕ ↦
        dist (ex1U (ex1Inv (r + 1))) (ex1U (ex1Inv (r + 2))) /
          dist (ex1Inv (r + 1)) (ex1Inv (r + 2)))
      atTop (nhds 1) := by
  simp_rw [dist_ex1U_ex1Inv_div]
  have hrewrite :
      (fun r : ℕ ↦ ((r : ℝ) + 2) / ((r : ℝ) + 1)) =
        fun r : ℕ ↦ 1 + 1 / ((r : ℝ) + 1) := by
    funext r
    have hden : (r : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hrewrite]
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat

/-- For every $q > 1$, `ex1U` is not $q$-expansive on `Ex1Space`. -/
theorem not_isExpansiveWith_ex1U (q : ℝ) (hq : 1 < q) : ¬ IsExpansiveWith q ex1U := by
  intro hU
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (q - 1))
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hr1 : 0 < (r : ℝ) + 1 := by positivity
  have hr_lt : 1 / ((r : ℝ) + 1) < q - 1 := by
    rw [one_div_lt hr1 hq1]
    linarith
  have hratio_lt : ((r : ℝ) + 2) / ((r : ℝ) + 1) < q := by
    have heq : ((r : ℝ) + 2) / ((r : ℝ) + 1) = 1 + 1 / ((r : ℝ) + 1) := by
      field_simp
      ring
    linarith
  have hmul := hU.2 (ex1Inv (r + 1)) (ex1Inv (r + 2))
  have hpos : 0 < dist (ex1Inv (r + 1)) (ex1Inv (r + 2)) :=
    dist_pos.mpr fun h ↦ by simp at h
  have hle : q ≤
      dist (ex1U (ex1Inv (r + 1))) (ex1U (ex1Inv (r + 2))) /
        dist (ex1Inv (r + 1)) (ex1Inv (r + 2)) :=
    (le_div_iff₀ hpos).mpr hmul
  rw [dist_ex1U_ex1Inv_div] at hle
  linarith

/-- Explicit fixed-point non-uniqueness for `ex1U`: both `ex1Zero` and `ex1One` are fixed by
`ex1U`, and `ex1Zero ≠ ex1One`. -/
theorem ex1U_not_unique_fixedPt :
    Function.IsFixedPt ex1U ex1Zero ∧ Function.IsFixedPt ex1U ex1One ∧ ex1Zero ≠ ex1One :=
  ⟨ex1U_ex1Zero, ex1U_ex1One, ex1Zero_ne_ex1One⟩

/-- Refutation of uniqueness: `ex1U` does not have a unique fixed point in `Ex1Space`. -/
theorem not_existsUnique_fixedPt_ex1U : ¬ ∃! p : Ex1Space, Function.IsFixedPt ex1U p := by
  rintro ⟨p, _, huniq⟩
  exact ex1Zero_ne_ex1One ((huniq ex1Zero ex1U_ex1Zero).trans (huniq ex1One ex1U_ex1One).symm)

end Example1

section Example2

open Set

/-- The closed unit interval $[0, 1] \subset \mathbb{R}$ as a metric space. -/
def Ex2Space : Type :=
  Set.Icc (0 : ℝ) 1

/-- Extensionality for `Ex2Space`. -/
@[ext]
lemma Ex2Space.ext {x y : Ex2Space} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Subtype metric space instance on `Ex2Space`. -/
noncomputable instance instMetricSpaceEx2Space : MetricSpace Ex2Space :=
  inferInstanceAs (MetricSpace (Set.Icc (0 : ℝ) 1))

/-- Completeness of the closed unit interval `Ex2Space`. -/
instance instCompleteSpaceEx2Space : CompleteSpace Ex2Space :=
  isClosed_Icc.completeSpace_coe

/-- The point $0 \in [0, 1]$. -/
def ex2Zero : Ex2Space :=
  ⟨0, le_rfl, zero_le_one⟩

/-- Real value of `ex2Zero`. -/
@[simp]
lemma ex2Zero_val : ex2Zero.1 = 0 :=
  rfl

/-- `Ex2Space` is nonempty, witnessed by `ex2Zero`. -/
instance instNonemptyEx2Space : Nonempty Ex2Space :=
  ⟨ex2Zero⟩

/-- Distance on `Ex2Space` coincides with $|x - y|$. -/
lemma ex2Space_dist_eq (x y : Ex2Space) : dist x y = |x.1 - y.1| :=
  Subtype.dist_eq x y

/-- The self-map $U(x) = x / 4$ on $[0, 1]$. -/
noncomputable def ex2U (x : Ex2Space) : Ex2Space :=
  ⟨x.1 / 4, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- Unfolding identity for `ex2U`. -/
lemma ex2U_def (x : Ex2Space) :
    ex2U x = ⟨x.1 / 4, by linarith [x.2.1], by linarith [x.2.2]⟩ :=
  rfl

/-- Real value of `ex2U x`. -/
@[simp]
lemma ex2U_val (x : Ex2Space) : (ex2U x).1 = x.1 / 4 :=
  rfl

/-- The self-map $V(x) = x / 12$ on $[0, 1]$. -/
noncomputable def ex2V (x : Ex2Space) : Ex2Space :=
  ⟨x.1 / 12, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- Unfolding identity for `ex2V`. -/
lemma ex2V_def (x : Ex2Space) :
    ex2V x = ⟨x.1 / 12, by linarith [x.2.1], by linarith [x.2.2]⟩ :=
  rfl

/-- Real value of `ex2V x`. -/
@[simp]
lemma ex2V_val (x : Ex2Space) : (ex2V x).1 = x.1 / 12 :=
  rfl

/-- The control function $\theta(t) = e^t$. -/
noncomputable def ex2Theta : ℝ → ℝ :=
  Real.exp

/-- Unfolding identity for `ex2Theta`. -/
lemma ex2Theta_def : ex2Theta = Real.exp :=
  rfl

/-- Pointwise evaluation of `ex2Theta`. -/
@[simp]
lemma ex2Theta_apply (t : ℝ) : ex2Theta t = Real.exp t :=
  rfl

/-- The range inclusion $V(Y) \subseteq U(Y)$ holds for `ex2U` and `ex2V`. -/
theorem range_ex2V_subset_range_ex2U : range ex2V ⊆ range ex2U := by
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨x.1 / 3, by linarith [x.2.1], by linarith [x.2.2]⟩, Ex2Space.ext ?_⟩
  change (x.1 / 3) / 4 = x.1 / 12
  ring

/-- The range of `ex2U` is $\{x \in [0, 1] \mid x \le 1 / 4\}$. -/
theorem range_ex2U_eq : range ex2U = {x : Ex2Space | x.1 ≤ 1 / 4} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    simp only [mem_ofPred_eq, ex2U_val]
    linarith [y.2.2]
  · intro hx
    rw [mem_ofPred_eq] at hx
    refine ⟨⟨4 * x.1, by linarith [x.2.1], by linarith⟩, Ex2Space.ext ?_⟩
    change (4 * x.1) / 4 = x.1
    ring

/-- The range $U(Y)$ is complete in `Ex2Space`. -/
theorem isComplete_range_ex2U : IsComplete (range ex2U) := by
  rw [range_ex2U_eq]
  exact (isClosed_le continuous_subtype_val continuous_const).isComplete

/-- `ex2U` and `ex2V` commute pointwise on `Ex2Space`. -/
theorem commute_ex2U_ex2V : Function.Commute ex2U ex2V := by
  intro x
  ext
  simp only [ex2U_val, ex2V_val]
  ring

/-- `ex2U` and `ex2V` are weakly compatible. -/
theorem weaklyCompatible_ex2U_ex2V : Function.WeaklyCompatible ex2U ex2V :=
  commute_ex2U_ex2V.weaklyCompatible

/-- `ex2Theta` does not satisfy the Jleli–Samet $\Theta$ conditions. -/
theorem not_isJleliSametTheta_ex2Theta : ¬ IsJleliSametTheta ex2Theta :=
  not_isJleliSametTheta_exp

/-- For every $\eta \in (1, 3)$, `ex2U` is $(\theta, \eta)$-expansive relative to `ex2V` with
$\theta(t) = e^t$. -/
theorem isPhiExpansiveWrtWith_ex2U_ex2V {η : ℝ} (hη1 : 1 < η) (hη3 : η < 3) :
    IsPhiExpansiveWrtWith ex2Theta η ex2U ex2V := by
  refine ⟨fun t ht ↦ Real.one_lt_exp_iff.mpr ht, Real.exp_monotone.monotoneOn _, hη1,
    fun x y hVpos ↦ ?_⟩
  have hV_ne : ex2V x ≠ ex2V y := dist_pos.mp hVpos
  have hxy_ne : x ≠ y := fun h ↦ hV_ne (congrArg ex2V h)
  have hval_ne : x.1 ≠ y.1 := fun h ↦ hxy_ne (Ex2Space.ext h)
  have habs_pos : 0 < |x.1 - y.1| := abs_pos.mpr (sub_ne_zero.mpr hval_ne)
  have hdistU : dist (ex2U x) (ex2U y) = |x.1 - y.1| / 4 := by
    rw [ex2Space_dist_eq, ex2U_val, ex2U_val,
      show x.1 / 4 - y.1 / 4 = (x.1 - y.1) / 4 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hdistV : dist (ex2V x) (ex2V y) = |x.1 - y.1| / 12 := by
    rw [ex2Space_dist_eq, ex2V_val, ex2V_val,
      show x.1 / 12 - y.1 / 12 = (x.1 - y.1) / 12 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  refine ⟨by rw [hdistU]; positivity, ?_⟩
  simp only [ex2Theta_apply, hdistU, hdistV]
  rw [← Real.exp_mul]
  refine Real.exp_le_exp.mpr ?_
  calc (|x.1 - y.1| / 12) * η
      ≤ (|x.1 - y.1| / 12) * 3 := mul_le_mul_of_nonneg_left hη3.le (by positivity)
    _ = |x.1 - y.1| / 4 := by ring

/-- `ex2U` is relatively $\varphi$-expansive with respect to `ex2V`. -/
theorem isPhiExpansiveWrt_ex2U_ex2V : IsPhiExpansiveWrt ex2U ex2V :=
  ⟨ex2Theta, 2, isPhiExpansiveWrtWith_ex2U_ex2V (by norm_num) (by norm_num)⟩

/-- `ex2U` and `ex2V` admit a unique common fixed point in `Ex2Space`. -/
theorem ex2_unique_commonFixedPt : ∃! p : Ex2Space, ex2U p = p ∧ ex2V p = p :=
  isPhiExpansiveWrt_ex2U_ex2V.existsUnique_commonFixedPt
    weaklyCompatible_ex2U_ex2V range_ex2V_subset_range_ex2U (Or.inl isComplete_range_ex2U)

/-- Characterization of common fixed points: `ex2Zero` is the unique common fixed point of
`ex2U` and `ex2V`. -/
theorem ex2_commonFixedPt_iff (p : Ex2Space) : ex2U p = p ∧ ex2V p = p ↔ p = ex2Zero := by
  constructor
  · rintro ⟨hpU, _⟩
    have hv := congrArg Subtype.val hpU
    simp only [ex2U_val] at hv
    exact Ex2Space.ext (by simp only [ex2Zero_val]; linarith)
  · rintro rfl
    constructor <;> ext <;> simp

end Example2

end Papers.arxiv_2307_04524
